import Crumple2.Wdir
/-! # The surface of a system -/
open Real Set Filter Topology MeasureTheory
open scoped InnerProductSpace
noncomputable section
namespace Crumple
open Crumple.Star Casc RL

lemma lin1 (A : Sim) (p d n : E2) (t g : ℝ) : A.zinv p + t • (A.zinv (p + (0:ℝ) • d + g • n) - A.zinv p) = A.zinv (p + (0:ℝ) • d + (t*g) • n) := by
  unfold Sim.zinv
  rw [zero_smul, add_zero, add_sub_add_left_eq_sub, ← map_sub, ← smul_sub, add_sub_cancel_left, ← map_smul, add_assoc, ← map_add]; congr 2; module
lemma lin2' (A : Sim) (p d n : E3) (t g : ℝ) : A.t • A.G p + t • (A.t • A.G (p + (0:ℝ) • d + g • n) - A.t • A.G p) = A.t • A.G (p + (0:ℝ) • d + (t*g) • n) := by
  rw [zero_smul, add_zero, ← smul_sub, ← map_sub, add_sub_cancel_left, map_smul, map_add, map_smul]; module
namespace Sys
variable {S : Star} {Y : Sys S} (θ l : ℝ)
/-- the map outside the ladder, between a rung and the next one -/
def Bm (Y : Sys S) (hS : S.Val θ l) (j : Y.J) : E2 → E3 := if j.2.1+1 < Y.n j.1 then (Y.A j.1).act (Y.K j.1) else hS.L j.1
namespace Ok
variable {θ l} {M : ℕ} {c₀ c B lam : ℝ} {hS : S.Cls c θ l} (H : Y.Ok M c₀ c B lam θ l hS)
include H
lemma act_xx (v : S.V) (P : L5) (h : Y.K v (ph (Y.k v) P) = Casc.sp (Y.b v) (Y.k v) P) : (Y.A v).act (Y.K v) (Y.xx v P) = Y.yy v P := by
  unfold Sim.act xx yy; rw [Sim.z_zinv, h, (H.fr v).b, zero_add]
lemma act_pl (v : S.V) (ψ : ℝ) {L : E2 →ₗᵢ[ℝ] E3} (hL : ∀ x, L x = (Y.A v).G (Pl ψ ((Y.A v).g x))) (z : E2) (h : Y.K v z = Pl ψ z) : (Y.A v).act (Y.K v) ((Y.A v).zinv z) = L ((Y.A v).zinv z) := by
  have t0 := (Y.A v).t0.ne'
  unfold Sim.act; rw [Sim.z_zinv, h, (H.fr v).b, zero_add, hL, Sim.zinv, (H.fr v).a, zero_add, LinearIsometryEquiv.apply_symm_apply, ← map_smul]
  congr 1; unfold Pl; ext i; fin_cases i <;> simp <;> ring
/-- the outer ray of a rung, in its frame -/
lemma ray_z (j : Y.J) (r : ℝ) : xH j + r • hh j = (Y.A j.1).zinv (ph (Y.k j.1) (U j) + pt (r/(Y.A j.1).t) 0) := by
  have t0 := (Y.A j.1).t0.ne'
  unfold xH xx Sim.zinv hh; rw [add_assoc, ← map_smul, ← map_add]; congr 2
  ext i; fin_cases i <;> simp [ph, pt]; field_simp
lemma ray_up (j : Y.J) (h : ¬ j.2.1+1 < Y.n j.1) {r : ℝ} (r0 : 0 ≤ r) : (Y.A j.1).act (Y.K j.1) (xH j + r • hh j) = hS.val.L j.1 (xH j + r • hh j) := by
  have R := H.blk j.1
  have e : j.2.1 = Y.n j.1 - 1 := by have := j.2.isLt; omega
  rw [H.ray_z]
  refine H.act_pl j.1 _ (H.fr j.1).lp _ ?_
  have := R.pn (r/(Y.A j.1).t) (div_nonneg r0 (Y.A j.1).t0.le)
  rwa [← e] at this
lemma ray_dn (j : Y.J) (h : j.2.1 = 0) {r : ℝ} (r0 : 0 ≤ r) : (Y.A j.1).act (Y.K j.1) (xH j + r • hh j) = hS.val.L (S.nx.symm j.1) (xH j + r • hh j) := by
  have R := H.blk j.1
  rw [H.ray_z]
  refine H.act_pl j.1 _ (H.fr j.1).lm _ ?_
  have := R.p0 (r/(Y.A j.1).t) (div_nonneg r0 (Y.A j.1).t0.le)
  have q : ∀ i, i = 0 → Y.K j.1 (ph (Y.k j.1) ((Y.R j.1).U i) + pt (r/(Y.A j.1).t) 0) = Pl (Y.φ j.1/2) (ph (Y.k j.1) ((Y.R j.1).U i) + pt (r/(Y.A j.1).t) 0) := by
    rintro _ rfl; exact this
  exact q _ h
/-- on the ray of a rung both neighbouring maps are the block map -/
lemma ray_B (j : Y.J) {r : ℝ} (r0 : 0 ≤ r) : Bm θ l Y hS.val j (xH j + r • hh j) = (Y.A j.1).act (Y.K j.1) (xH j + r • hh j) := by
  unfold Bm; split_ifs with h
  · rfl
  · exact (H.ray_up j h r0).symm
lemma ray_B' (j : Y.J) {r : ℝ} (r0 : 0 ≤ r) : Bm θ l Y hS.val j (xH (H.su j) + r • hh (H.su j)) = (Y.A (H.su j).1).act (Y.K (H.su j).1) (xH (H.su j) + r • hh (H.su j)) := by
  unfold Bm; split_ifs with h
  · have e := H.suj j h
    have : (H.su j).1 = j.1 := by rw [e]
    rw [this]
  · have e := H.suj' j h
    have e2 : (H.su j).2.1 = 0 := by rw [e]
    have e1 : (H.su j).1 = S.nx j.1 := by rw [e]
    rw [H.ray_dn _ e2 r0, e1, Equiv.symm_apply_apply]
lemma yH_act (j : Y.J) : (Y.A j.1).act (Y.K j.1) (xH j) = yH j := H.act_xx _ _ ((H.blk j.1).ok.kU _ j.2.isLt)
/-- values at the ends -/
lemma BH (j : Y.J) : Bm θ l Y hS.val j (xH j) = yH j ∧ Bm θ l Y hS.val j (xH (H.su j)) = yH (H.su j) := by
  have a := H.ray_B j (r := 0) le_rfl; have b := H.ray_B' j (r := 0) le_rfl
  rw [zero_smul, add_zero, yH_act H] at a b
  exact ⟨a, b⟩
/-- facets above the rungs -/
lemma F_ex (j : Y.J) : ∃ F : AI, ∀ s h x y, LI j (pp (U j) s (D j) h (N j)) x y → F x = y := by
  have R := (H.blk j.1).ok; have hi := j.2.isLt
  exact fac_ex (Y.A j.1) (H.k0 j.1) (R.Da _ hi) (R.Na _ (by omega)) (R.Nb _ (by omega)) (R.qD _ hi) (R.qN _ (by omega)) (R.DN' _ hi)
lemma LI_G (j : Y.J) (N : L5) : LI j (pp (U j) (tq θ l j) (D j) 0 N) (xG θ l j) (yG θ l j) := by
  have : g θ l j = pp (U j) (tq θ l j) (D j) 0 N := by
    show cb 1 (U j) (tq θ l j) (D j) = _; unfold cb pp; ext <;> simp
  rw [← this]; exact ⟨rfl, rfl⟩
lemma LI_H (j : Y.J) (N : L5) : LI j (pp (U j) 0 (D j) 0 N) (xH j) (yH j) := by rw [← pp_H]; exact ⟨rfl, rfl⟩
/-- the edge points have power zero -/
lemma nG (hL : Big B lam) (j : Y.J) : ‖yG θ l j - lam • Casc.sp θ l Y.C‖ = ‖xG θ l j‖ := by
  have h : LI j (g θ l j) (xG θ l j) (yG θ l j) := ⟨rfl, rfl⟩
  have := h.q (H.k0 j.1).ne' rfl rfl (H.fr j.1).a (H.oC j.1)
  have z : NN (Y.b j.1^2) (Y.b j.1^2/Y.k j.1^2) (g θ l j) (Y.o θ l j.1) = 0 := H.gg0 (H.hl3 ((H.pB (by norm_num)).trans hL.h)) j.1 j.2.isLt
  rw [z, mul_zero, sub_eq_zero] at this
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 this
/-- the segment between two rungs -/
lemma B_seg (j : Y.J) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : Bm θ l Y hS.val j (xH j + t • (xH (H.su j) - xH j)) = yH j + t • (yH (H.su j) - yH j) := by
  by_cases h : j.2.1+1 < Y.n j.1
  · have R := (H.blk j.1).ok
    have e := H.suj j h
    have nU : U (H.su j) = pp (U j) 0 (D j) ((Y.R j.1).g j.2) (N j) := by rw [e]; exact R.nU _ h
    have e1 : xH (H.su j) = Y.xx j.1 (pp (U j) 0 (D j) ((Y.R j.1).g j.2) (N j)) := by rw [← nU, e]; rfl
    have e2 : yH (H.su j) = Y.yy j.1 (pp (U j) 0 (D j) ((Y.R j.1).g j.2) (N j)) := by rw [← nU, e]; rfl
    have a1 : xH j + t • (Y.xx j.1 (pp (U j) 0 (D j) ((Y.R j.1).g j.2) (N j)) - xH j) = Y.xx j.1 (pp (U j) 0 (D j) (t*(Y.R j.1).g j.2) (N j)) := by
      unfold xH xx; rw [ph_pp, ph_pp]; exact lin1 _ _ _ _ _ _
    have a2 : yH j + t • (Y.yy j.1 (pp (U j) 0 (D j) ((Y.R j.1).g j.2) (N j)) - yH j) = Y.yy j.1 (pp (U j) 0 (D j) (t*(Y.R j.1).g j.2) (N j)) := by
      unfold yH yy; rw [sp_pp, sp_pp]; exact lin2' _ _ _ _ _ _
    rw [e1, e2, a1, a2]
    unfold Bm; rw [if_pos h]
    exact H.act_xx _ _ (R.kS _ h t ht)
  · obtain ⟨b1, b2⟩ := H.BH j
    unfold Bm at *; rw [if_neg h] at *
    rw [map_add, map_smul, map_sub, b1, b2]
lemma B_lip (j : Y.J) : ∀ x ∈ cell (Lad.ed H.su (xG θ l) xH hh (j, 3)), ∀ y ∈ cell (Lad.ed H.su (xG θ l) xH hh (j, 3)), ‖Bm θ l Y hS.val j x - Bm θ l Y hS.val j y‖ ≤ ‖x - y‖ := by
  by_cases h : j.2.1+1 < Y.n j.1
  · have R := (H.blk j.1).ok
    have e := H.suj j h
    have t0 := (Y.A j.1).t0
    have g0 : 0 < (Y.R j.1).g j.2 := by
      have w := R.win _ h 0 ⟨by norm_num, le_rfl⟩
      rw [zero_mul, add_zero] at w
      exact ps H.B0 (n := 1) (by rwa [pow_one])
    have key : ∀ x ∈ cell (Lad.ed H.su (xG θ l) xH hh (j, 3)), Y.k j.1/8 ≤ ((Y.A j.1).z x) 0 := fun x hx => by
      have c : 0 ≤ cr (xH (H.su j)) (xH j) x := hx 1
      have e1 : xH (H.su j) = (Y.A j.1).zinv (ph (Y.k j.1) (pp (U j) 0 (D j) ((Y.R j.1).g j.2) (N j))) := by
        have nU : U (H.su j) = pp (U j) 0 (D j) ((Y.R j.1).g j.2) (N j) := by rw [e]; exact R.nU _ h
        rw [← nU, e]; rfl
      have e2 : xH j = (Y.A j.1).zinv (ph (Y.k j.1) (U j)) := rfl
      have s : ∀ x y, (Y.A j.1).zinv x - (Y.A j.1).zinv y = (Y.A j.1).t • (Y.A j.1).g.symm (x - y) := fun x y => by
        unfold Sim.zinv; rw [add_sub_add_left_eq_sub, ← map_sub, ← smul_sub, map_smul]
      have d : ∀ x y, det2 ((Y.A j.1).g.symm x) ((Y.A j.1).g.symm y) = det2 x y := fun x y => by rw [← (H.fr j.1).or.det, LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.apply_symm_apply]
      have m : ∀ x y : E2, det2 ((Y.A j.1).t • x) ((Y.A j.1).t • y) = (Y.A j.1).t^2*det2 x y := fun x y => by simp [det2]; ring
      rw [e1, e2, ← (Y.A j.1).zinv_z x] at c
      unfold cr at c; rw [s, s, m, d] at c
      have c := nonneg_of_mul_nonneg_right c (by positivity)
      have a1 : (U j).a = 1/8 := R.Ua _ j.2.isLt
      have a3 : (N j).a = 0 := R.Na _ (by omega)
      have a4 : (N j).b = 1 := R.Nb _ (by omega)
      have q : det2 (ph (Y.k j.1) (U j) - ph (Y.k j.1) (pp (U j) 0 (D j) ((Y.R j.1).g j.2) (N j))) ((Y.A j.1).z x - ph (Y.k j.1) (pp (U j) 0 (D j) ((Y.R j.1).g j.2) (N j))) =
          (Y.R j.1).g j.2 * (((Y.A j.1).z x) 0 - Y.k j.1/8) := by
        rw [ph_pp]; simp only [det2, ph, pt, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul, a1, a3, a4]; ring
      rw [q] at c
      linarith [nonneg_of_mul_nonneg_right c g0]
    intro x hx y hy
    unfold Bm; rw [if_pos h]
    have := (H.blk j.1).lip _ _ (key x hx) (key y hy)
    unfold Sim.act
    rw [add_sub_add_left_eq_sub, ← smul_sub, ← map_sub, norm_smul, LinearIsometryEquiv.norm_map, Real.norm_eq_abs, abs_of_pos t0]
    rw [Sim.z_dist] at this
    calc _ ≤ (Y.A j.1).t*((Y.A j.1).t⁻¹*‖x-y‖) := by gcongr
      _ = _ := by field_simp
  · intro x _ y _
    unfold Bm; rw [if_neg h, ← map_sub, LinearIsometry.norm_map]
/-- the data of the glued surface -/
theorem ladF (hL : Big B lam) : ∃ A F : Y.J → AI, LadF H.su (xG θ l) xH hh A F (Bm θ l Y hS.val) ∧ (∀ j, A j 0 = lam • Casc.sp θ l Y.C ∧ A j (xG θ l j) = yG θ l j ∧ A j (xG θ l (H.su j)) = yG θ l (H.su j)) ∧
    ∀ j, F j (xG θ l j) = yG θ l j ∧ F j (xH j) = yH j ∧ F j (xH (H.su j)) = yH (H.su j) ∧ F j (xG θ l (H.su j)) = yG θ l (H.su j) := by
  have L := H.lad hL
  choose F hF using H.F_ex
  have F4 : ∀ j, F j (xG θ l j) = yG θ l j ∧ F j (xH j) = yH j ∧ F j (xH (H.su j)) = yH (H.su j) ∧ F j (xG θ l (H.su j)) = yG θ l (H.su j) := fun j => by
    obtain ⟨s1, h1, s2, h2, s3, h3, s4, h4, P⟩ := H.at_ex hL j
    exact ⟨hF j _ _ _ _ (H.LI_G j _), hF j _ _ _ _ (H.LI_H j _), hF j _ _ _ _ P.uH, hF j _ _ _ _ P.uG⟩
  have hA : ∀ j, ∃ A : AI, A 0 = lam • Casc.sp θ l Y.C ∧ A (xG θ l j) = yG θ l j ∧ A (xG θ l (H.su j)) = yG θ l (H.su j) := fun j => by
    have d := L.g1 j
    refine apx_ex (by unfold cr at d; rw [sub_zero, sub_zero] at d; exact d.ne') (H.nG hL j) (H.nG hL _) ?_
    rw [← (F4 j).1, ← (F4 j).2.2.2, AI.dist]
  choose A hA using hA
  refine ⟨A, F, ⟨fun j => ?_, fun j => ?_, fun j => ?_, fun j => ?_, fun j => ?_, fun j => ?_, fun j => ?_, fun j => ?_⟩, hA, F4⟩
  · rw [(hA _).1, (hA _).1]
  · rw [(hA j).2.1, (F4 j).1]
  · rw [(hA j).2.2, (F4 j).2.2.2]
  · rw [(F4 _).1, (F4 j).2.2.2]
  · rw [(F4 _).2.1, (F4 j).2.2.1]
  · intro t ht
    rw [AI.lin, (F4 j).2.1, (F4 j).2.2.1]; exact H.B_seg j ht
  · intro r r0
    rw [H.ray_B _ r0, H.ray_B' _ r0]
  · exact H.B_lip j
end Ok
end Sys
end Crumple
