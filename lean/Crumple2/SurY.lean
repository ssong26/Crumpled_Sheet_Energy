import Crumple2.SurS
import Crumple2.StripY
/-! # Where all hats vanish the surface is the cylinder or a plate: outer cells -/
open Real Set Filter Topology MeasureTheory
open scoped InnerProductSpace
noncomputable section
namespace Crumple
open Crumple Crumple.Star Casc RL
namespace Sys
variable {S : Star} {Y : Sys S} {θ l : ℝ} {M : ℕ} {c₀ c B lam : ℝ} {hS : S.Cls c θ l} {K : E2 → E3} {A F : Y.J → AI} {E : S.V → E2 → E2 → Prop}
/-- the cylinder at the ray `v` -/
def PFa (Y : Sys S) (M : ℕ) (v : S.V) : E2 → E3 := (Y.A v).act (PF M (Y.φ v))
section
variable (H : Y.Ok M c₀ c B lam θ l hS) (hL : Big B lam) (Q : Glu H K A F)
include H
lemma ed0 (j : Y.J) (y : E2) : cr (xH j) (xH j + hh j) y = (Y.A j.1).t * (((Y.A j.1).z y) 1 - (U j).b) := by
  have t0 := (Y.A j.1).t0
  have r1 : xH j + hh j = (Y.A j.1).zinv (ph (Y.k j.1) (U j) + pt (1/(Y.A j.1).t) 0) := by have := H.ray_z j 1; rwa [one_smul] at this
  rw [r1]; show cr ((Y.A j.1).zinv (ph (Y.k j.1) (U j))) _ y = _
  rw [crz _ (H.fr j.1).or]
  have : det2 (ph (Y.k j.1) (U j) + pt (1/(Y.A j.1).t) 0 - ph (Y.k j.1) (U j)) ((Y.A j.1).z y - ph (Y.k j.1) (U j)) = 1/(Y.A j.1).t * (((Y.A j.1).z y) 1 - (U j).b) := by
    simp [det2, ph, pt]
  rw [this]; field_simp
lemma ed2 (j : Y.J) (y : E2) : cr (xH j + hh j) (xH j) y = (Y.A j.1).t * ((U j).b - ((Y.A j.1).z y) 1) := by
  have := ed0 H j y
  have e : cr (xH j + hh j) (xH j) y = - cr (xH j) (xH j + hh j) y := by simp [cr, det2]; ring
  rw [e, this]; ring
lemma c3p {j : Y.J} (h : j.2.1+1 < Y.n j.1) : ∃ q > 0, ∀ p, cr (xH (H.su j)) (xH j) p = q * (((Y.A j.1).z p) 0 - Y.k j.1/8) := by
  have R := (H.blk j.1).ok
  have e := H.suj j h
  have t0 := (Y.A j.1).t0
  have hor := (H.fr j.1).or
  have g0 : 0 < (Y.R j.1).g j.2 := by
    have w := R.win _ h 0 ⟨by norm_num, le_rfl⟩
    rw [zero_mul, add_zero] at w
    exact ps H.B0 (n := 1) (by rwa [pow_one])
  have a1 : (U j).a = 1/8 := R.Ua _ j.2.isLt
  have a3 : (N j).a = 0 := R.Na _ (by omega)
  have a4 : (N j).b = 1 := R.Nb _ (by omega)
  have nU : U (H.su j) = pp (U j) 0 (D j) ((Y.R j.1).g j.2) (N j) := by rw [e]; exact R.nU _ h
  have a2 : (U (H.su j)).a = 1/8 := by rw [nU, (pp0 _ _ _ _).1, a1, a3]; ring
  have b2 : (U (H.su j)).b = (U j).b + (Y.R j.1).g j.2 := by rw [nU, (pp0 _ _ _ _).2, a4]; ring
  have e1 : xH (H.su j) = (Y.A j.1).zinv (ph (Y.k j.1) (U (H.su j))) := by
    show Y.xx (H.su j).1 _ = _; rw [show (H.su j).1 = j.1 by rw [e]]; rfl
  refine ⟨(Y.A j.1).t^2 * (Y.R j.1).g j.2, by positivity, fun p => ?_⟩
  rw [e1]; show cr _ ((Y.A j.1).zinv (ph (Y.k j.1) (U j))) p = _
  rw [crz _ hor, mul_assoc]; congr 1; simp only [det2, ph, pt, a1, a2, b2, PiLp.sub_apply, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
include hL in
/-- the cells through a point outside the ring -/
lemma out3 {j : Y.J} {x : E2} (hx : x ∈ CE H (j,3)) (c1 : 0 < cr (xH (H.su j)) (xH j) x) {i : Y.J × Fin 4} (hi : x ∈ CE H i) :
    i = (j,3) ∨ (i = (H.su.symm j,3)) ∨ i = (H.su j,3) := by
  by_cases ne : i = (j,3)
  · exact .inl ne
  rcases (H.lad hL).meet (H.ltile hL) ne hx hi with ⟨a, -⟩ | ⟨-, m, e', hm⟩
  · exfalso
    simp only [Lad.crn, Set.mem_insert_iff, Set.mem_singleton_iff] at a
    rcases a with rfl | rfl
    · rw [cr_r] at c1; exact lt_irrefl _ c1
    · rw [cr_l] at c1; exact lt_irrefl _ c1
  · fin_cases m
    · exact .inr (.inl e')
    · exact absurd hm c1.ne'
    · exact .inr (.inr e')
include Q in
lemma gapK {i : Y.J} (h : ¬ i.2.1+1 < Y.n i.1) {y : E2} (hy : y ∈ CE H (i,3)) : K y = hS.val.L i.1 y := by
  rw [Q.k3 i y hy]; unfold Bm; rw [if_neg h]
lemma act0 (v : S.V) (ψ : ℝ) (y : E2) (h : PF M (Y.φ v) ((Y.A v).z y) = Pl ψ ((Y.A v).z y)) : PFa Y M v y = (Y.A v).G (Pl ψ ((Y.A v).g y)) := by
  have fr := H.fr v
  have t0 := (Y.A v).t0.ne'
  show (Y.A v).b + (Y.A v).t • (Y.A v).G _ = _
  rw [h, fr.b, zero_add, ← map_smul]; congr 1
  unfold Sim.z; rw [fr.a, sub_zero]
  ext i; fin_cases i <;> simp [Pl] <;> field_simp
include Q in
/-- a gap beside a bend -/
lemma gapU {i : Y.J} (h : ¬ i.2.1+1 < Y.n i.1) (r : S.real i.1) {y : E2} (hy : y ∈ CE H (i,3)) : K y = PFa Y M i.1 y := by
  obtain ⟨n2, u0, u1⟩ := H.str r
  obtain ⟨S0, s⟩ := H.rs' r
  have M0 : (0:ℝ) < M := by linarith [s.P.M0]
  have t0 := (Y.A i.1).t0
  have e : i.2.1 = Y.n i.1 - 1 := by have := i.2.isLt; omega
  have q : 0 ≤ cr (xH i) (xH i + hh i) y := hy 0
  rw [ed0 H, show U i = (Y.R i.1).U (Y.n i.1 - 1) from congrArg (Y.R i.1).U e, u1] at q
  have := nonneg_of_mul_nonneg_right q t0
  rw [gapK H Q h hy, act0 H i.1 _ y ((PF_far M0 s.P.φ0 s.P.φ1 _).1 (by linarith))]
  exact (H.fr i.1).lp y
include Q in
lemma gapD {j : Y.J} (h : j.2.1 = 0) (r : S.real j.1) {y : E2} (hy : y ∈ CE H (H.su.symm j,3)) : K y = PFa Y M j.1 y := by
  obtain ⟨n2, u0, u1⟩ := H.str r
  obtain ⟨S0, s⟩ := H.rs' r
  have M0 : (0:ℝ) < M := by linarith [s.P.M0]
  have t0 := (Y.A j.1).t0
  have q : 0 ≤ cr (xH (H.su (H.su.symm j)) + hh (H.su (H.su.symm j))) (xH (H.su (H.su.symm j))) y := hy 2
  rw [Equiv.apply_symm_apply, ed2 H, show U j = (Y.R j.1).U 0 from congrArg (Y.R j.1).U h, u0] at q
  have := nonneg_of_mul_nonneg_right q t0
  have e1 : (H.su.symm j).1 = S.nx.symm j.1 ∧ ¬ (H.su.symm j).2.1+1 < Y.n (H.su.symm j).1 := by
    have e := H.su.apply_symm_apply j
    by_cases h' : (H.su.symm j).2.1+1 < Y.n (H.su.symm j).1
    · rw [H.suj _ h'] at e
      exfalso; rw [← e] at h; exact absurd h (Nat.succ_ne_zero _)
    · rw [H.suj' _ h'] at e
      exact ⟨by rw [← congrArg Sigma.fst e]; exact (S.nx.symm_apply_apply _).symm, h'⟩
  rw [gapK H Q e1.2 hy, act0 H j.1 _ y ((PF_far M0 s.P.φ0 s.P.φ1 _).2 (by linarith)), e1.1]
  exact (H.fr j.1).lm y
end
namespace Su
variable {H : Y.Ok M c₀ c B lam θ l hS} {S0 : ∀ v, Cas (Y.φ v/(8*M)) ((Y.φ v/(8*M))^2/Y.k v^2)} (U : Su H K A F E S0) {cc : ℝ} (h0 : 0 < cc) (h1 : cc ≤ cU c₀ B lam) (h2 : Cg B c₀ ≤ cc⁻¹)
include U in
lemma evb {x : E2} (hx : x ∉ Lam Y M) {r : ℝ} (hr : 0 < r) (h : ∀ w, (U.N h0 h1 h2).b w x < r) : ∀ᶠ y in 𝓝 x, ∀ w, (U.N h0 h1 h2).b w y < r := by
  obtain ⟨I, hI⟩ := U.r_fin h0 h1 h2 x hx
  have : ∀ᶠ y in 𝓝 x, ∀ w ∈ I, (U.N h0 h1 h2).b w y < r := by
    rw [Filter.eventually_all_finset]; intro w _
    exact ((U.N h0 h1 h2).b_cont h0 w).continuousAt.eventually_lt continuousAt_const (h w)
  filter_upwards [hI, this] with y h1' h2' w
  by_cases k : 0 < (U.N h0 h1 h2).b w y
  · exact h2' w (h1' w k)
  · linarith [not_lt.1 k]
include U in
/-- in a strip, away from the hole: the cylinder -/
theorem nStr {x : E2} (hx : x ∉ Lam Y M) (hz : ∀ w, (U.N h0 h1 h2).b w x ≤ 0) {j : Y.J} (hj : j.2.1+1 < Y.n j.1) (m : x ∈ CE H (j,3)) (c1 : 0 < cr (xH (H.su j)) (xH j) x) :
    ∀ᶠ y in 𝓝 x, K y = PFa Y M j.1 y := by
  have rv : S.real j.1 := by
    by_contra c; have := (H.flat j.1 c).2.1; omega
  have s := U.s _ rv
  have k0 := H.k0 j.1
  obtain ⟨q, q0, hq⟩ := c3p H hj
  have z0 : Y.k j.1/8 < ((Y.A j.1).z x) 0 := by rw [hq] at c1; linarith [(mul_pos_iff_of_pos_left q0).1 c1]
  set d := ((Y.A j.1).z x) 0 - Y.k j.1/8 with d_def
  have d0 : 0 < d := by linarith
  have zc : Continuous fun y => ((Y.A j.1).z y) 0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp (Y.A j.1).z_cont
  have ev1 : ∀ᶠ y in 𝓝 x, Y.k j.1/8 + d/2 < ((Y.A j.1).z y) 0 := continuousAt_const.eventually_lt zc.continuousAt (by linarith)
  have ε0 : 0 < d/(20*Y.k j.1) := by positivity
  -- the bend itself
  have strip : ∀ y, Y.k j.1/8 + d/2 < ((Y.A j.1).z y) 0 → (∀ w, (U.N h0 h1 h2).b w y < d/(20*Y.k j.1)) → (Y.A j.1).act (Y.K j.1) y = PFa Y M j.1 y := fun y y0 hy => by
    unfold PFa Sim.act; rw [s.hK]; congr 3
    rcases ZV s.P s.L (z := (Y.A j.1).z y) (by linarith) with e | ⟨p1, p2, p3, t, n1, n2, n3, α, β, γ, a, b, c0, su, e⟩
    · exact e
    exfalso
    have zz := (Y.A j.1).z_zinv
    have tr : ST H ((Y.A j.1).zinv p1) ((Y.A j.1).zinv p2) ((Y.A j.1).zinv p3) := .inr ⟨j.1, by rw [zz, zz, zz, s.hT]; exact t⟩
    have ey : y = α • (Y.A j.1).zinv p1 + β • (Y.A j.1).zinv p2 + γ • (Y.A j.1).zinv p3 := by
      rw [← (Y.A j.1).zinv_z y, e]
      unfold Sim.zinv; simp only [smul_add, map_add, map_smul]
      have : (Y.A j.1).a = α • (Y.A j.1).a + β • (Y.A j.1).a + γ • (Y.A j.1).a := by rw [← add_smul, ← add_smul, su, one_smul]
      conv_lhs => rw [this]
      module
    obtain ⟨w1, w2, w3⟩ := U.wt h0 h1 h2 tr a b c0 su ey
    have nd : ∀ p, (∃ q, EZ M (Y.φ j.1) (Y.k j.1) (S0 j.1) p q) → ∃ q, ES H E ((Y.A j.1).zinv p) q := fun p ⟨q, h⟩ =>
      ⟨(Y.A j.1).zinv q, .inr (.inr (.inr ⟨j.1, by rw [zz, zz, s.hE]; exact h⟩))⟩
    have key : ∀ (p : E2) (α : ℝ), 0 ≤ α → p 0 ≤ Y.k j.1*(69/32) → ((∃ q, EZ M (Y.φ j.1) (Y.k j.1) (S0 j.1) p q) ∨ p 0 ≤ Y.k j.1/8) →
        (∀ n : ∃ q, ES H E ((Y.A j.1).zinv p) q, α ≤ max 0 ((U.N h0 h1 h2).b (⟨(Y.A j.1).zinv p, n⟩ : Nd (ES H E)) y)) → α * p 0 ≤ α * (Y.k j.1/8) + 3/20*d := fun p α a pu n w => by
      rcases n with n | n
      · have i := (w (nd p n)).trans (max_le ε0.le (hy _).le)
        have : α * (p 0 - Y.k j.1/8) ≤ d/(20*Y.k j.1) * (3*Y.k j.1) := by
          rcases le_or_gt (p 0 - Y.k j.1/8) 0 with g | g
          · exact (mul_nonpos_of_nonneg_of_nonpos a g).trans (by positivity)
          · exact mul_le_mul i (by linarith) g.le ε0.le
        have e : d/(20*Y.k j.1) * (3*Y.k j.1) = 3/20*d := by field_simp
        linarith
      · nlinarith
    have t2 := TS_rot t; have t3 := TS_rot t2
    have k1 := key p1 α a (TS_u s.P U.hc t) n1 w1
    have k2 := key p2 β b (TS_u s.P U.hc t2) n2 w2
    have k3 := key p3 γ c0 (TS_u s.P U.hc t3) n3 w3
    have e0 : ((Y.A j.1).z y) 0 = α * p1 0 + β * p2 0 + γ * p3 0 := by rw [e]; simp
    have : α * (Y.k j.1/8) + β * (Y.k j.1/8) + γ * (Y.k j.1/8) = Y.k j.1/8 := by rw [← add_mul, ← add_mul, su, one_mul]
    linarith
  filter_upwards [(H.ltile U.hL).near x, ev1, U.evb h0 h1 h2 hx ε0 fun w => (hz w).trans_lt ε0] with y n y0 hy
  have B := strip y y0 hy
  obtain ⟨i, hi⟩ := (H.ltile U.hL).cov y
  have str : ∀ i : Y.J, i.1 = j.1 → i.2.1+1 < Y.n i.1 → y ∈ CE H (i,3) → K y = PFa Y M j.1 y := fun i e h m => by
    rw [U.Q.k3 i y m]; unfold Bm; rw [if_pos h, e]; exact B
  rcases out3 H U.hL m c1 (n i hi) with rfl | rfl | rfl
  · exact str j rfl hj hi
  · by_cases h : j.2.1 = 0
    · exact gapD H U.Q h rv hi
    · have hh : (H.su.symm j).2.1+1 < Y.n (H.su.symm j).1 := by
        by_contra h'
        have e := H.su.apply_symm_apply j
        rw [H.suj' _ h'] at e; exact h (by rw [← e])
      have e := H.suj _ hh; rw [Equiv.apply_symm_apply] at e
      exact str (H.su.symm j) (congrArg Sigma.fst e).symm hh hi
  · have e := H.suj _ hj
    have e1 : (H.su j).1 = j.1 := by rw [e]
    by_cases h : (H.su j).2.1+1 < Y.n (H.su j).1
    · exact str _ e1 h hi
    · have := gapU H U.Q h (by rw [e1]; exact rv) hi
      rwa [e1] at this
end Su
end Sys
end Crumple
