import Crumple.Glue
/-! # The energy density -/
open Real Set Filter Topology MeasureTheory
open scoped InnerProductSpace
noncomputable section
namespace Crumple

/-- standard basis vector -/
def ex (i : Fin 2) : E2 := EuclideanSpace.single i 1
lemma ex_norm (i) : ‖ex i‖ = 1 := by simp [ex]
lemma ex_inner (i j) : ⟪ex i, ex j⟫_ℝ = if i = j then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> simp [ex, EuclideanSpace.inner_single_left]

/-- `|DuᵀDu − I|² + h² |D²u|²` at `x`, with Frobenius norms, written in coordinates -/
def dens (h : ℝ) (u : E2 → E3) (x : E2) : ℝ :=
  (∑ i, ∑ j, (⟪fderiv ℝ u x (ex i), fderiv ℝ u x (ex j)⟫_ℝ - if i = j then 1 else 0) ^ 2)
    + h ^ 2 * ∑ i, ∑ j, ‖fderiv ℝ (fderiv ℝ u) x (ex i) (ex j)‖ ^ 2

lemma dens_nonneg (h u x) : 0 ≤ dens h u x := by unfold dens; positivity

lemma dens_congr {h : ℝ} {u v : E2 → E3} {x : E2} (e : u =ᶠ[𝓝 x] v) : dens h u x = dens h v x := by
  unfold dens; rw [e.fderiv_eq, e.fderiv.fderiv_eq]

lemma dens_affine (h : ℝ) (A : E2 →ₗᵢ[ℝ] E3) (b : E3) (x : E2) : dens h (fun y => A y + b) x = 0 := by
  have e : fderiv ℝ (fun y => A y + b) = fun _ => A.toContinuousLinearMap := by
    funext y; exact (A.toContinuousLinearMap.hasFDerivAt.add_const b).fderiv
  unfold dens; rw [e]
  simp [LinearIsometry.inner_map_map, ex_inner]

lemma dens_const (h : ℝ) (b : E3) (x : E2) : dens h (fun _ => b) x = 2 := by
  have e : fderiv ℝ (fun _ : E2 => b) = fun _ => 0 := by funext y; simp
  unfold dens; rw [e]
  simp

lemma dens_le {h δ H : ℝ} {u : E2 → E3} {x : E2}
    (h1 : ∀ a b, |⟪fderiv ℝ u x a, fderiv ℝ u x b⟫_ℝ - ⟪a, b⟫_ℝ| ≤ δ * ‖a‖ * ‖b‖)
    (h2 : ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ H) : dens h u x ≤ 4 * δ^2 + 4 * h^2 * H^2 := by
  have a1 : ∀ i j, (⟪fderiv ℝ u x (ex i), fderiv ℝ u x (ex j)⟫_ℝ - if i = j then 1 else 0) ^ 2 ≤ δ^2 := by
    intro i j
    have := h1 (ex i) (ex j)
    rw [ex_inner, ex_norm, ex_norm, mul_one, mul_one] at this
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) this 2
  have a2 : ∀ i j, ‖fderiv ℝ (fderiv ℝ u) x (ex i) (ex j)‖ ^ 2 ≤ H^2 := by
    intro i j
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    refine ((fderiv ℝ (fderiv ℝ u) x (ex i)).le_opNorm _).trans ?_
    rw [ex_norm, mul_one]
    refine ((fderiv ℝ (fderiv ℝ u) x).le_opNorm _).trans ?_
    rwa [ex_norm, mul_one]
  have b1 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => a1 i j
  have b2 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => a2 i j
  have e : ∀ z : ℝ, ∑ _i : Fin 2, ∑ _j : Fin 2, z = 4 * z := fun z => by simp [Fin.sum_univ_two]; ring
  rw [e] at b1 b2
  have := mul_le_mul_of_nonneg_left b2 (sq_nonneg h)
  unfold dens; linarith

/-- crude bound from the size of the first two derivatives -/
lemma dens_le_crude {h C H : ℝ} {u : E2 → E3} {x : E2} (h1 : ‖fderiv ℝ u x‖ ≤ C)
    (h2 : ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ H) : dens h u x ≤ 4 * (C^2+1)^2 + 4 * h^2 * H^2 := by
  refine dens_le (fun a b => ?_) h2
  have k : ∀ a, ‖fderiv ℝ u x a‖ ≤ C * ‖a‖ := fun a =>
    ((fderiv ℝ u x).le_opNorm a).trans (by gcongr)
  have hC : 0 ≤ C := (norm_nonneg _).trans h1
  calc _ ≤ |⟪fderiv ℝ u x a, fderiv ℝ u x b⟫_ℝ| + |⟪a, b⟫_ℝ| := abs_sub _ _
    _ ≤ (C*‖a‖)*(C*‖b‖) + ‖a‖*‖b‖ := add_le_add ((abs_real_inner_le_norm _ _).trans
        (mul_le_mul (k a) (k b) (norm_nonneg _) (by positivity))) (abs_real_inner_le_norm _ _)
    _ = _ := by ring

/-- energy on a set, as an extended nonnegative number -/
def En (h : ℝ) (u : E2 → E3) (S : Set E2) : ENNReal := ∫⁻ x in S, ENNReal.ofReal (dens h u x)

end Crumple
