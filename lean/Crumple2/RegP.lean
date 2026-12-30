import Crumple2.RegG
import Crumple2.RegC
/-! # The reference field of gradients on the cells -/
open Real Set Filter Topology MeasureTheory
open scoped InnerProductSpace
noncomputable section
namespace Crumple
open Crumple Crumple.Star Casc RL
lemma psi_pos {M φ : ℝ} (hM : 0 < M) (hdd : 0 ≤ Prof.dd M φ) {y : ℝ} (h : Prof.WW M φ ≤ y) : Prof.psi M φ y = -(φ/2) := by
  have : Prof.WW M φ = 8*M + Prof.dd M φ := rfl
  rw [Prof.psi_c hM hdd (by linarith), min_eq_left (by linarith), max_eq_right (by positivity)]; field_simp; ring
lemma psi_neg {M φ : ℝ} (hM : 0 < M) (hdd : 0 ≤ Prof.dd M φ) {y : ℝ} (h : y ≤ -Prof.WW M φ) : Prof.psi M φ y = φ/2 := by
  have : Prof.WW M φ = 8*M + Prof.dd M φ := rfl
  rw [Prof.psi_a hM hdd (by linarith), max_eq_left ((min_le_right _ _).trans (by linarith))]; ring
namespace Sys
variable {S : Star} {Y : Sys S} {θ l : ℝ} {M : ℕ} {c₀ c B lam : ℝ} {hS : S.Cls c θ l} {K : E2 → E3} {A F : Y.J → AI} {E : S.V → E2 → E2 → Prop}
open Classical in
/-- the reference gradient on a cell -/
def Ph (M : ℕ) (hS : S.Cls c θ l) (F : Y.J → AI) (i : Y.J × Fin 4) (x : E2) : E2 →L[ℝ] E3 :=
  if i.2 = 3 then (if i.1.2.1+1 < Y.n i.1.1 then Gam Y M i.1.1 (((Y.A i.1.1).z x) 1) else (hS.val.L i.1.1).toContinuousLinearMap) else Fl F i.1
lemma Ph_o (F : Y.J → AI) (j : Y.J) {m : Fin 4} (h : m ≠ 3) (x : E2) : Ph M hS F (j,m) x = Fl F j := by unfold Ph; rw [if_neg h]
lemma Ph_s (F : Y.J → AI) {j : Y.J} (h : j.2.1+1 < Y.n j.1) (x : E2) : Ph M hS F (j,3) x = Gam Y M j.1 (((Y.A j.1).z x) 1) := by unfold Ph; rw [if_pos rfl, if_pos h]
lemma Ph_g (F : Y.J → AI) {j : Y.J} (h : ¬ j.2.1+1 < Y.n j.1) (x : E2) : Ph M hS F (j,3) x = (hS.val.L j.1).toContinuousLinearMap := by unfold Ph; rw [if_pos rfl, if_neg h]
section
variable (H : Y.Ok M c₀ c B lam θ l hS) (hL : Big B lam) (Q : Glu H K A F)
include H
lemma rl {j : Y.J} (h : j.2.1+1 < Y.n j.1) : S.real j.1 := by
  by_contra c; have := (H.flat j.1 c).2.1; omega
lemma Ph_lip (i : Y.J × Fin 4) (x y : E2) : ‖Ph M hS F i x - Ph M hS F i y‖ ≤ 8*B^2*θ * ‖x - y‖ := by
  have t0 := hS.val.θ0; have B0 := H.B0
  unfold Ph
  split_ifs with a b
  · refine (Gam_lip H _ (rl H b) _ _).trans ?_
    have := mul_le_mul_of_nonneg_left (z1_lip H i.1.1 x y 1) (show 0 ≤ 8*B*θ by positivity)
    linarith
  all_goals rw [sub_self, norm_zero]; positivity
/-- neighbouring outer cells -/
lemma Ph_e3 (j : Y.J) {p : E2} (h1 : p ∈ CE H (j,3)) (h2 : p ∈ CE H (H.su j,3)) : Ph M hS F (j,3) p = Ph M hS F (H.su j,3) p := by
  by_cases hj : j.2.1+1 < Y.n j.1
  · have e := H.suj j hj
    have e1 : (H.su j).1 = j.1 := by rw [e]
    have rv := rl H hj
    obtain ⟨S0, s⟩ := H.rs' rv
    have M0 : (0:ℝ) < M := by linarith [s.P.M0]
    by_cases hi : (H.su j).2.1+1 < Y.n (H.su j).1
    · rw [Ph_s F hj, Ph_s F hi, e1]
    · rw [Ph_s F hj, Ph_g F hi, Lcj H]
      obtain ⟨n2, u0, u1⟩ := H.str rv
      have q : 0 ≤ cr (xH (H.su j)) (xH (H.su j) + hh (H.su j)) p := h2 0
      have ei : (H.su j).2.1 = Y.n (H.su j).1 - 1 := by have := (H.su j).2.isLt; omega
      rw [ed0 H, show U (H.su j) = (Y.R (H.su j).1).U (Y.n (H.su j).1 - 1) from congrArg (Y.R (H.su j).1).U ei] at q
      have := nonneg_of_mul_nonneg_right q (Y.A (H.su j).1).t0
      rw [e1] at this ⊢; rw [u1] at this
      unfold Gam; rw [psi_pos M0 (by linarith [s.P.d6]) (by linarith)]
  · have e := H.suj' j hj
    have e1 : (H.su j).1 = S.nx j.1 := by rw [e]
    have e2 : (H.su j).2.1 = 0 := by rw [e]
    have e3 : S.nx.symm (H.su j).1 = j.1 := by rw [e1]; exact S.nx.symm_apply_apply _
    by_cases hi : (H.su j).2.1+1 < Y.n (H.su j).1
    · have rv := rl H hi
      obtain ⟨S0, s⟩ := H.rs' rv
      have M0 : (0:ℝ) < M := by linarith [s.P.M0]
      obtain ⟨n2, u0, u1⟩ := H.str rv
      have q : 0 ≤ cr (xH (H.su j) + hh (H.su j)) (xH (H.su j)) p := h1 2
      rw [ed2 H, show U (H.su j) = (Y.R (H.su j).1).U 0 from congrArg (Y.R (H.su j).1).U e2, u0] at q
      have := nonneg_of_mul_nonneg_right q (Y.A (H.su j).1).t0
      rw [Ph_g F hj, Ph_s F hi]; unfold Gam; rw [psi_neg M0 (by linarith [s.P.d6]) (by linarith), ← e3]
      ext1 x; exact ((H.fr (H.su j).1).lm x).trans (congrArg (Y.A (H.su j).1).G (RJ_Pl _ _)).symm
    · rw [Ph_g F hj, Ph_g F hi, gp1 H hi e2, e3]
include hL Q
/-- the segment between two rungs, almost unfolded -/
lemma Ph_e1 (j : Y.J) {η : ℝ} (e0 : η * B ≤ 1) (e4 : η ≤ 1/4) {p : E2} {β γ : ℝ} (b : 0 ≤ β) (g : 0 ≤ γ) (s : β + γ = 1) (e : p = β • xH j + γ • xH (H.su j)) (r1 : rr j → β ≤ η) (r2 : rr (H.su j) → γ ≤ η) :
    Ph M hS F (j,3) p = Fl F j := by
  have B0 := H.B0
  by_cases hj : j.2.1+1 < Y.n j.1
  swap
  · rw [Ph_g F hj, H.gapF hL Q hj]
  have rv := rl H hj
  obtain ⟨S0, q⟩ := H.rs' rv
  have es := H.suj j hj
  have e1 : (H.su j).1 = j.1 := by rw [es]
  have R := (H.blk j.1).ok
  have g0 : 0 < (Y.R j.1).g j.2 := by
    have w := R.win _ hj 0 ⟨by norm_num, le_rfl⟩
    rw [zero_mul, add_zero] at w
    exact ps H.B0 (n := 1) (by rwa [pow_one])
  have gB := R.gB _ hj
  have nU : U (H.su j) = pp (U j) 0 (D j) ((Y.R j.1).g j.2) (N j) := by rw [es]; exact R.nU _ hj
  have b2 : (U (H.su j)).b = (U j).b + (Y.R j.1).g j.2 := by rw [nU, (pp0 _ _ _ _).2, show (N j).b = 1 from R.Nb _ (by omega)]; ring
  have z1 : ((Y.A j.1).z (xH j)) 1 = (U j).b := by show ((Y.A j.1).z ((Y.A j.1).zinv (ph (Y.k j.1) (U j)))) 1 = _; rw [Sim.z_zinv]; rfl
  have z2 : ((Y.A j.1).z (xH (H.su j))) 1 = (U (H.su j)).b := by
    have : xH (H.su j) = (Y.A j.1).zinv (ph (Y.k j.1) (U (H.su j))) := by show Y.xx (H.su j).1 _ = _; rw [e1]; rfl
    rw [this, Sim.z_zinv]; rfl
  have zp : ((Y.A j.1).z p) 1 = (U j).b + γ * (Y.R j.1).g j.2 := by
    have := zcomb (Y.A j.1) (α := 0) (β := β) (γ := γ) (by linarith) 0 (xH j) (xH (H.su j))
    rw [zero_smul, zero_add, ← e, zero_smul, zero_add] at this
    rw [this]; simp [z1, z2, b2]; obtain rfl : β = 1 - γ := by linarith
    ring
  rw [Ph_s F hj, zp]
  have hU : U j = (ZL M (Y.φ j.1) (Y.k j.1) S0).U j.2.1 := by show (Y.R j.1).U _ = _; rw [q.hR]
  have hU2 : U (H.su j) = (ZL M (Y.φ j.1) (Y.k j.1) S0).U (j.2.1+1) := by rw [es]; show (Y.R j.1).U _ = _; rw [q.hR]
  have gg0 : 0 ≤ γ * (Y.R j.1).g j.2 := by positivity
  by_cases a1 : rr j
  · have b1 := r1 a1
    have a2 : ¬ rr (H.su j) := fun h => by linarith [r2 h]
    have a2' : ¬ (ZL M (Y.φ j.1) (Y.k j.1) S0).r (j.2.1+1) := by
      rw [es] at a2; have h : ¬ (Y.R j.1).r (j.2.1+1) := a2; rwa [q.hR] at h
    obtain ⟨ψ, f⟩ := flt q.P q.L (by rw [← q.n]; exact hj) a2'
    have := H.FFl hL Q a2; rw [Equiv.symm_apply_apply] at this
    rw [this]
    have key : ∀ j' : Y.J, j' = ⟨j.1, ⟨j.2.1+1, hj⟩⟩ → Fl F j' = (Y.A j.1).cj (RJ ψ) := by
      rintro _ rfl; exact (H.PFF hL Q (j := ⟨j.1, ⟨j.2.1+1, hj⟩⟩) rv q f).1
    rw [key _ es]; unfold Gam
    rw [f.p _ ?_]
    rw [← hU2, b2]
    have : β * (Y.R j.1).g j.2 ≤ 1 := (mul_le_mul b1 gB g0.le (b.trans b1)).trans e0
    obtain rfl : γ = 1 - β := by linarith
    constructor <;> nlinarith
  · have a1' : ¬ (ZL M (Y.φ j.1) (Y.k j.1) S0).r j.2.1 := by rw [← q.hR]; exact a1
    obtain ⟨ψ, f⟩ := flt q.P q.L (by rw [← q.n]; exact j.2.isLt) a1'
    rw [(H.PFF hL Q rv q f).1]; unfold Gam
    by_cases a2 : rr (H.su j)
    · have c1 := r2 a2
      rw [f.p _ ?_]
      rw [← hU]
      have : γ * (Y.R j.1).g j.2 ≤ 1 := (mul_le_mul c1 gB g0.le (g.trans c1)).trans e0
      constructor <;> linarith
    · have a2' : ¬ (ZL M (Y.φ j.1) (Y.k j.1) S0).r (j.2.1+1) := by
        rw [es] at a2; have h : ¬ (Y.R j.1).r (j.2.1+1) := a2; rwa [q.hR] at h
      obtain ⟨ψ', -, h⟩ := flt2 q.P q.L (by rw [← q.n]; exact hj) a1' a2'
      rw [← hU, ← hU2] at h
      have p1 := h (U j).b ⟨le_rfl, by rw [b2]; linarith⟩
      have p2 := f.p (U j).b (by rw [← hU]; constructor <;> linarith)
      rw [h _ ⟨by linarith, by rw [b2]; nlinarith⟩, ← p1, p2]
end
end Sys
end Crumple
