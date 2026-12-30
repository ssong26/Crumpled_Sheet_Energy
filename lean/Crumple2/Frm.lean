import Crumple2.Ray
/-! # The frame of a ray -/
open Real Set Filter Topology MeasureTheory
open scoped InnerProductSpace
noncomputable section
namespace Crumple
open Crumple.Star Casc

lemma inner3 (x y : E3) : ⟪x, y⟫_ℝ = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  simp [PiLp.inner_apply, Fin.sum_univ_three, mul_comm]
/-- an orthonormal frame -/
lemma mkG {E m k : E3} (h1 : ⟪E, E⟫_ℝ = 1) (h2 : ⟪m, m⟫_ℝ = 1) (h3 : ⟪k, k⟫_ℝ = 1) (h4 : ⟪E, m⟫_ℝ = 0) (h5 : ⟪E, k⟫_ℝ = 0) (h6 : ⟪m, k⟫_ℝ = 0) :
    ∃ G : E3 ≃ₗᵢ[ℝ] E3, ∀ x, G x = x 0 • E + (x 1 • m + x 2 • k) := by
  let f : E3 →ₗᵢ[ℝ] E3 :=
  { toFun := fun x => x 0 • E + (x 1 • m + x 2 • k)
    map_add' := fun x y => by simp only [PiLp.add_apply]; module
    map_smul' := fun r x => by simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; module
    norm_map' := fun x => by
      refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
      show ‖x 0 • E + (x 1 • m + x 2 • k)‖^2 = _
      have : ‖E‖ = 1 := by have := real_inner_self_eq_norm_sq E; rw [h1] at this; nlinarith [norm_nonneg E]
      rw [Fold.sq3 this h2 h3 h4 h5 h6, ← real_inner_self_eq_norm_sq, inner3]; ring }
  exact ⟨f.toLinearIsometryEquiv rfl, fun x => rfl⟩
lemma mkk {E m : E3} (h1 : ⟪E, E⟫_ℝ = 1) (h2 : ⟪m, m⟫_ℝ = 1) (h4 : ⟪E, m⟫_ℝ = 0) : ∃ k : E3, ⟪k, k⟫_ℝ = 1 ∧ ⟪E, k⟫_ℝ = 0 ∧ ⟪m, k⟫_ℝ = 0 := by
  refine ⟨!₂[E 1 * m 2 - E 2 * m 1, E 2 * m 0 - E 0 * m 2, E 0 * m 1 - E 1 * m 0], ?_, ?_, ?_⟩ <;> rw [inner3] <;> simp
  · rw [inner3] at h1 h2 h4; linear_combination (m 0 * m 0 + m 1 * m 1 + m 2 * m 2) * h1 + h2 - (E 0 * m 0 + E 1 * m 1 + E 2 * m 2) * h4
  · ring
  · ring
/-- the plane frame along `e` -/
def gf (e : E2) (he : ‖e‖ = 1) : E2 ≃ₗᵢ[ℝ] E2 :=
  (show E2 →ₗᵢ[ℝ] E2 from
  { toFun := fun x => pt ⟪x, e⟫_ℝ ⟪x, rot e⟫_ℝ
    map_add' := fun x y => by ext i; fin_cases i <;> simp [pt, inner_add_left]
    map_smul' := fun r x => by ext i; fin_cases i <;> simp [pt, real_inner_smul_left]
    norm_map' := fun x => by
      refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
      show ‖pt ⟪x, e⟫_ℝ ⟪x, rot e⟫_ℝ‖^2 = _
      have h : e 0 * e 0 + e 1 * e 1 = 1 := by rw [← inner2, real_inner_self_eq_norm_sq, he, one_pow]
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner2, inner2, inner2, inner2]; simp [pt, rot]
      linear_combination (x 0 * x 0 + x 1 * x 1) * h }).toLinearIsometryEquiv rfl
lemma gf_apply (e : E2) (he : ‖e‖ = 1) (x : E2) : gf e he x = pt ⟪x, e⟫_ℝ ⟪x, rot e⟫_ℝ := rfl
lemma gf_or (e : E2) (he : ‖e‖ = 1) (x : E2) : gf e he (rot x) = rot (gf e he x) := by
  rw [gf_apply, gf_apply, inner2, inner2, inner2, inner2]; ext i; fin_cases i <;> simp [pt, rot] <;> ring
/-- a plate with slope `ψ` -/
def Pl (ψ : ℝ) (x : E2) : E3 := !₂[x 0, cos ψ * x 1, sin ψ * x 1]
/-- the frame of a ray `q` between two plates, with the apex vector `C` -/
structure Frm (B θ l : ℝ) (Lm Lp : E2 →ₗᵢ[ℝ] E3) (q : E2) (C : E3) (A : Sim) (φ : ℝ) : Prop where
  B1 : 1 ≤ B
  a : A.a = 0
  b : A.b = 0
  t0 : 1 ≤ B * A.t
  t1 : A.t ≤ 1
  or : A.Or
  dir : ∃ p, l ≤ B * p ∧ p ≤ B * l ∧ A.g q = pt p 0
  lp : ∀ x, Lp x = A.G (Pl (-(φ/2)) (A.g x))
  lm : ∀ x, Lm x = A.G (Pl (φ/2) (A.g x))
  φ0 : 0 ≤ φ
  φB : φ ≤ B * θ
  φπ : φ < π
  c0 : θ^2 ≤ B * (l * (A.G.symm C) 0)
  c0' : l * (A.G.symm C) 0 ≤ B * θ^2
  c1 : |(A.G.symm C) 1| ≤ B * θ^2
  c2 : |(A.G.symm C) 2| ≤ B * θ
  z0 : |(A.G !₂[1,0,0]) 2| ≤ B * θ
  z1 : |(A.G !₂[0,1,0]) 2| ≤ B * θ
  e0 : B ≤ l → 1 ≤ B * |(A.G !₂[1,0,0]) 0|
lemma Pl1 (ψ : ℝ) (e : E2) (he : ‖e‖ = 1) {E m k : E3} {G : E3 ≃ₗᵢ[ℝ] E3} (hG : ∀ x, G x = x 0 • E + (x 1 • m + x 2 • k)) (x : E2) :
    G (Pl ψ (gf e he x)) = ⟪x, e⟫_ℝ • E + ⟪x, rot e⟫_ℝ • (cos ψ • m + sin ψ • k) := by
  rw [hG, gf_apply]; simp only [Pl, pt]; simp; module
lemma Gsym {E m k : E3} {G : E3 ≃ₗᵢ[ℝ] E3} (hG : ∀ x, G x = x 0 • E + (x 1 • m + x 2 • k)) (C : E3) : (G.symm C) 0 = ⟪E, C⟫_ℝ ∧ (G.symm C) 1 = ⟪m, C⟫_ℝ ∧ (G.symm C) 2 = ⟪k, C⟫_ℝ := by
  have e : ∀ x : E3, ⟪x, G.symm C⟫_ℝ = ⟪G x, C⟫_ℝ := fun x => by rw [← G.inner_map_map x, G.apply_symm_apply]
  have a := e !₂[1,0,0]; have b := e !₂[0,1,0]; have c := e !₂[0,0,1]
  rw [hG, inner3] at a b c; simp at a b c
  exact ⟨a, b, c⟩
set_option maxHeartbeats 1000000 in
theorem frm_of {B θ l κ : ℝ} {F : Fold} {q : E2} (B1 : 1 ≤ B) (θ0 : 0 < θ) (θ1 : θ ≤ 1) (l1 : 1 ≤ l) (κ0 : 1 ≤ B * κ) (κ1 : κ ≤ 1)
    {p : ℝ} (hp : q = p • F.e) (p0 : l ≤ B * p) (p1 : p ≤ B * l) (ze : |(F.Lp F.e) 2| ≤ B * θ) (zp : |(F.Lp F.n) 2| ≤ B * θ) (zm : |(F.Lm F.n) 2| ≤ B * θ)
    (hφ : ‖F.Lp F.n - F.Lm F.n‖ ≤ B * θ) (hc : 1 ≤ B * cos (F.φ/2)) (E0 : B ≤ l → 1 ≤ B * |(F.Lp F.e) 0|) (h : F.Ok ∨ F.Lp = F.Lm) :
    ∃ A : Sim, A.t = κ ∧ A.g = gf F.e F.he ∧ (F.Ok → ∀ x, A.G x = x 0 • F.Lp F.e + (x 1 • F.m + x 2 • F.k)) ∧
      ∀ C : E3, θ^2 ≤ B * (l * ⟪F.Lp F.e, C⟫_ℝ) → l * ⟪F.Lp F.e, C⟫_ℝ ≤ B * θ^2 → |⟪F.Lp F.n, C⟫_ℝ| ≤ B * θ^2 → |⟪F.Lm F.n, C⟫_ℝ| ≤ B * θ^2 → ‖C‖ ≤ B * θ →
        Frm (4*B^2) θ l F.Lm F.Lp q C A F.φ := by
  have B0 : 0 < B := by linarith
  have BB : B ≤ B^2 := by nlinarith
  have BB4 : B ≤ 4*B^2 := by nlinarith
  have κp : 0 < κ := by by_contra k; push Not at k; nlinarith
  have c20 : 0 < cos (F.φ/2) := by by_contra k; push Not at k; nlinarith
  have φ0 : 0 ≤ F.φ := arccos_nonneg _
  have φ1 : F.φ ≤ π := arccos_le_pi _
  have φπ : F.φ < π := by
    rcases lt_or_eq_of_le φ1 with h | h
    · exact h
    · rw [h, cos_pi_div_two] at c20; exact absurd c20 (lt_irrefl _)
  have ic : (2 * cos (F.φ/2))⁻¹ ≤ B/2 := by rw [inv_le_iff_one_le_mul₀ (by positivity)]; linarith
  have ic0 : 0 < (2 * cos (F.φ/2))⁻¹ := by positivity
  have hE1 : ⟪F.Lp F.e, F.Lp F.e⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, Fold.hE, one_pow]
  -- the third vector
  have key : ∃ k : E3, ⟪F.m, F.m⟫_ℝ = 1 ∧ ⟪k, k⟫_ℝ = 1 ∧ ⟪F.Lp F.e, F.m⟫_ℝ = 0 ∧ ⟪F.Lp F.e, k⟫_ℝ = 0 ∧ ⟪F.m, k⟫_ℝ = 0 ∧ F.Lp F.n = cos (-(F.φ/2)) • F.m + sin (-(F.φ/2)) • k ∧
      F.Lm F.n = cos (F.φ/2) • F.m + sin (F.φ/2) • k ∧ (F.Ok → k = F.k) := by
    rcases h with h | h
    · exact ⟨F.k, Fold.mm h, Fold.kk h, Fold.Em, Fold.Ek, Fold.mk0, by rw [Fold.Lp_n h, cos_neg, sin_neg]; module, Fold.Lm_n h, fun _ => rfl⟩
    · have e : F.φ = 0 := by unfold Fold.φ; rw [← h, Fold.n1, arccos_one]
      have em : F.m = F.Lp F.n := by unfold Fold.m; rw [e, ← h]; simp; module
      obtain ⟨k, k1, k2, k3⟩ := mkk hE1 (Fold.n1 (F := F)) Fold.Epn
      refine ⟨k, by rw [em, Fold.n1], k1, by rw [em, Fold.Epn], k2, by rw [em, k3], by rw [e, em]; simp, by rw [e, em, ← h]; simp, fun o => absurd o.pos (by rw [e]; exact lt_irrefl _)⟩
  obtain ⟨k, h2, h3, h4, h5, h6, np, nm, hk⟩ := key
  obtain ⟨G, hG⟩ := mkG hE1 h2 h3 h4 h5 h6
  have pl : ∀ (Lq : E2 →ₗᵢ[ℝ] E3) (ψ : ℝ), Lq F.e = F.Lp F.e → Lq F.n = cos ψ • F.m + sin ψ • k → ∀ x, Lq x = G (Pl ψ (gf F.e F.he x)) := fun Lq ψ a b x => by
    rw [Pl1 ψ F.e F.he hG]
    conv_lhs => rw [rot_decomp F.he x]
    rw [map_add, map_smul, map_smul, a]; congr 2
  have hee : ⟪F.e, F.e⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, F.he, one_pow]
  have nk : ‖k‖ = 1 := by have := real_inner_self_eq_norm_sq k; rw [h3] at this; nlinarith [norm_nonneg k]
  have θθ : 0 < θ^2 := by positivity
  let A : Sim := ⟨κ, κp, gf F.e F.he, 0, G, 0⟩
  have mz : ∀ f : E3 → ℝ, (∀ x y r, f (r • (x+y)) = r * (f x + f y)) → ∀ D, |f (F.Lp F.n)| ≤ D → |f (F.Lm F.n)| ≤ D → |f F.m| ≤ B * D := fun f hf D a b => by
    unfold Fold.m; rw [hf, abs_mul, abs_of_pos ic0]
    calc _ ≤ B/2 * (D + D) := by gcongr; exact (abs_add_le _ _).trans (add_le_add a b)
      _ = _ := by ring
  refine ⟨A, rfl, rfl, fun o => by rw [← hk o]; exact hG, fun C c0 c0' cp cm cC => ?_⟩
  obtain ⟨s0, s1, s2⟩ := Gsym hG C
  have lC : 0 < l * ⟪F.Lp F.e, C⟫_ℝ := by by_contra k; push Not at k; nlinarith
  exact
  { B1 := by nlinarith
    a := rfl
    b := rfl
    t0 := κ0.trans (mul_le_mul_of_nonneg_right BB4 κp.le)
    t1 := κ1
    or := fun v => gf_or F.e F.he v
    dir := ⟨p, p0.trans (mul_le_mul_of_nonneg_right BB4 (by by_contra k; push Not at k; nlinarith)), p1.trans (mul_le_mul_of_nonneg_right BB4 (by linarith)), by
      show gf F.e F.he q = _; rw [hp, map_smul, gf_apply, hee, rot_inner]; ext i; fin_cases i <;> simp [pt]⟩
    lp := pl _ _ rfl np
    lm := pl _ _ F.hL.symm nm
    φ0 := φ0
    φπ := φπ
    φB := by
      have e : F.Lp F.n - F.Lm F.n = (-(2 * sin (F.φ/2))) • k := by rw [np, nm, cos_neg, sin_neg]; module
      have s : 0 ≤ sin (F.φ/2) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
      rw [e, norm_smul, nk, mul_one, norm_neg, Real.norm_eq_abs, abs_of_nonneg (by linarith)] at hφ
      have := mul_le_sin (x := F.φ/2) (by linarith) (by linarith)
      have : F.φ ≤ π * sin (F.φ/2) := by
        have := mul_le_mul_of_nonneg_left this pi_pos.le
        calc F.φ = π * (2/π * (F.φ/2)) := by field_simp
          _ ≤ _ := this
      have : F.φ ≤ 4 * sin (F.φ/2) := this.trans (mul_le_mul_of_nonneg_right pi_le_four s)
      nlinarith
    c0 := by show _ ≤ _ * (l * (G.symm C) 0); rw [s0]; exact c0.trans (mul_le_mul_of_nonneg_right BB4 lC.le)
    c0' := by show (l * (G.symm C) 0) ≤ _; rw [s0]; exact c0'.trans (mul_le_mul_of_nonneg_right BB4 θθ.le)
    c1 := by
      show |(G.symm C) 1| ≤ _; rw [s1]
      have := mz (fun x => ⟪x, C⟫_ℝ) (fun x y r => by simp only [real_inner_smul_left, inner_add_left]) _ cp cm
      refine this.trans ?_; nlinarith [mul_pos (mul_pos B0 B0) θθ]
    c2 := by
      show |(G.symm C) 2| ≤ _; rw [s2]
      have := abs_real_inner_le_norm k C; rw [nk, one_mul] at this
      exact this.trans (cC.trans (mul_le_mul_of_nonneg_right BB4 θ0.le))
    z0 := by
      show |(G _) 2| ≤ _; rw [hG]; simp
      exact ze.trans (mul_le_mul_of_nonneg_right BB4 θ0.le)
    z1 := by
      show |(G _) 2| ≤ _; rw [hG]
      have := mz (fun x => x 2) (fun x y r => by simp; ring) _ zp zm
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, zero_mul, one_mul, zero_add, add_zero]
      refine this.trans ?_; nlinarith [mul_pos (mul_pos B0 B0) θ0]
    e0 := fun hl => by
      show 1 ≤ _ * |(G _) 0|; rw [hG]
      have := E0 (BB4.trans hl)
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, zero_mul, one_mul, zero_add, add_zero]
      exact this.trans (mul_le_mul_of_nonneg_right BB4 (abs_nonneg _)) }
end Crumple
