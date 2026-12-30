import Crumple.Energy
/-! # Mollification of a Lipschitz isometric map: pointwise estimate at scale 1 -/
open Real Set Filter Topology MeasureTheory
open scoped InnerProductSpace Convolution
noncomputable section
namespace Crumple

/-- weakly isometric: 1-Lipschitz and the gradient is isometric almost everywhere -/
structure WIso (U : E2 → E3) : Prop where
  lip : LipschitzWith 1 U
  iso : ∀ᵐ x, ∀ a b, ⟪fderiv ℝ U x a, fderiv ℝ U x b⟫_ℝ = ⟪a, b⟫_ℝ

/-- the convolution `φ ⋆ g` -/
def cv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (φ : E2 → ℝ) (g : E2 → F) (x : E2) : F :=
  ∫ t, φ (x - t) • g t

section
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

lemma cv_eq (φ : E2 → ℝ) (g : E2 → F) : cv φ g = φ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g := by
  funext x
  rw [convolution_eq_swap]; rfl

lemma cv_hasFDerivAt {φ : E2 → ℝ} (hc : HasCompactSupport φ) (hφ : ContDiff ℝ (⊤:ℕ∞) φ) {g : E2 → F}
    (hg : LocallyIntegrable g) (x : E2) :
    HasFDerivAt (cv φ g) (∫ t, (fderiv ℝ φ (x - t)).smulRight (g t)) x := by
  have := hc.hasFDerivAt_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ) (hφ.of_le (by simp)) hg x
  rw [cv_eq]
  convert this using 1
  rw [convolution_eq_swap]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  ext v; simp [ContinuousLinearMap.precompL_apply]

lemma cv_contDiff {φ : E2 → ℝ} (hc : HasCompactSupport φ) (hφ : ContDiff ℝ (⊤:ℕ∞) φ) {g : E2 → F}
    (hg : LocallyIntegrable g) : ContDiff ℝ (⊤:ℕ∞) (cv φ g) := by
  rw [cv_eq]; exact hc.contDiff_convolution_left _ hφ hg

lemma cv_int {φ : E2 → ℝ} (hc : HasCompactSupport φ) (hφ : Continuous φ) {g : E2 → F}
    (hg : LocallyIntegrable g) (x : E2) : Integrable fun t => φ (x - t) • g t := by
  have h1 : HasCompactSupport fun t => φ (x - t) := hc.comp_homeomorph (Homeomorph.subLeft x)
  exact hg.integrable_smul_left_of_hasCompactSupport (hφ.comp (continuous_const.sub continuous_id)) h1

lemma cv_fderiv_apply {φ : E2 → ℝ} (hc : HasCompactSupport φ) (hφ : ContDiff ℝ (⊤:ℕ∞) φ) {g : E2 → F}
    (hg : LocallyIntegrable g) (x v : E2) :
    fderiv ℝ (cv φ g) x v = ∫ t, (fderiv ℝ φ (x - t) v) • g t := by
  rw [(cv_hasFDerivAt hc hφ hg x).fderiv]
  have hi : Integrable fun t => (fderiv ℝ φ (x - t)).smulRight (g t) := by
    have h1 : HasCompactSupport fun t => fderiv ℝ φ (x - t) :=
      (hc.fderiv ℝ).comp_homeomorph (Homeomorph.subLeft x)
    have h2 : Continuous fun t => fderiv ℝ φ (x - t) :=
      (hφ.continuous_fderiv (by simp)).comp (continuous_const.sub continuous_id)
    have := (hc.fderiv ℝ).convolutionExists_left ((ContinuousLinearMap.lsmul ℝ ℝ).precompL E2)
      (hφ.continuous_fderiv (by simp)) hg x
    have := this.integrable_swap
    refine this.congr (Eventually.of_forall fun t => ?_)
    ext v; simp [ContinuousLinearMap.precompL_apply]
  rw [ContinuousLinearMap.integral_apply hi]; rfl
end

lemma grad_le {U : E2 → E3} (hU : LipschitzWith 1 U) (t v : E2) : ‖fderiv ℝ U t v‖ ≤ ‖v‖ := by
  have := (fderiv ℝ U t).le_of_opNorm_le (norm_fderiv_le_of_lipschitz ℝ hU (x₀ := t)) v
  simpa using this

lemma grad_meas (U : E2 → E3) (v : E2) : Measurable fun t => fderiv ℝ U t v :=
  measurable_fderiv_apply_const ℝ U v

lemma grad_locInt {U : E2 → E3} (hU : LipschitzWith 1 U) (v : E2) : LocallyIntegrable fun t => fderiv ℝ U t v :=
  (memLp_top_of_bound (grad_meas U v).aestronglyMeasurable ‖v‖
    (Eventually.of_forall fun t => grad_le hU t v)).locallyIntegrable le_top

section
variable {φ : E2 → ℝ} (hc : HasCompactSupport φ) (hφ : ContDiff ℝ (⊤:ℕ∞) φ) {U : E2 → E3}
include hc hφ

/-- integration by parts for Lipschitz maps -/
lemma cv_parts (hU : LipschitzWith 1 U) (x v : E2) :
    ∫ t, (fderiv ℝ φ (x - t) v) • U t = ∫ t, φ (x - t) • fderiv ℝ U t v := by
  have hc' : HasCompactSupport fun t => φ (x - t) := hc.comp_homeomorph (Homeomorph.subLeft x)
  have hs : ContDiff ℝ (⊤:ℕ∞) fun t => φ (x - t) := hφ.comp (contDiff_const.sub contDiff_id)
  obtain ⟨D, hD⟩ := (hs.of_le (by simp : (1:WithTop ℕ∞) ≤ _)).lipschitzWith_of_hasCompactSupport hc' one_ne_zero
  have hli := grad_locInt hU v
  have i1 := cv_int (hc := hc) hφ.continuous hli x
  have hc2 : HasCompactSupport fun y => fderiv ℝ φ y v := by
    refine (hc.fderiv ℝ).mono fun y hy => ?_
    simp only [Function.mem_support] at hy ⊢
    exact fun h => hy (by simp [h])
  have i2 := cv_int (hc := hc2) ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const)
    hU.continuous.locallyIntegrable x
  refine ext_inner_left ℝ fun e => ?_
  rw [← integral_inner i2, ← integral_inner i1]
  have hf : LipschitzWith (‖e‖₊ * 1) fun t => ⟪e, U t⟫_ℝ :=
    (LipschitzWith.of_dist_le_mul (K := ‖e‖₊) fun a b => by
      rw [Real.dist_eq, ← inner_sub_right, dist_eq_norm]; exact abs_real_inner_le_norm _ _ :
      LipschitzWith ‖e‖₊ fun y : E3 => ⟪e, y⟫_ℝ).comp hU
  have key := hf.integral_lineDeriv_mul_eq (μ := volume) hD hc' v
  have e1 : ∀ᵐ t, lineDeriv ℝ (fun t => ⟪e, U t⟫_ℝ) t v = ⟪e, fderiv ℝ U t v⟫_ℝ := by
    filter_upwards [hU.ae_differentiableAt] with t ht
    have h1 : HasFDerivAt (fun t => ⟪e, U t⟫_ℝ) ((innerSL ℝ e).comp (fderiv ℝ U t)) t :=
      (innerSL ℝ e).hasFDerivAt.comp t ht.hasFDerivAt
    rw [h1.hasLineDerivAt v |>.lineDeriv]; rfl
  have e2 : ∀ t, lineDeriv ℝ (fun t => φ (x - t)) t (-v) = fderiv ℝ φ (x - t) v := by
    intro t
    have hd : HasFDerivAt φ (fderiv ℝ φ (x - t)) (x - t) := (hφ.differentiable (by simp) _).hasFDerivAt
    have h1 := hd.comp t ((hasFDerivAt_id t).const_sub x)
    have h2 := (h1.hasLineDerivAt (-v)).lineDeriv
    simpa [Function.comp_def] using h2
  calc ∫ t, ⟪e, (fderiv ℝ φ (x - t) v) • U t⟫_ℝ
      = ∫ t, lineDeriv ℝ (fun t => φ (x - t)) t (-v) * ⟪e, U t⟫_ℝ := by
        refine integral_congr_ae (Eventually.of_forall fun t => ?_)
        simp only [e2, real_inner_smul_right]
    _ = ∫ t, lineDeriv ℝ (fun t => ⟪e, U t⟫_ℝ) t v * φ (x - t) := key.symm
    _ = _ := by
        refine integral_congr_ae ?_
        filter_upwards [e1] with t ht
        rw [ht, real_inner_smul_right, mul_comm]
end
end Crumple
