import Crumple2.Point
/-! # Reduction: the energy of a mollified weakly isometric map is bounded by the oscillation of its gradient -/
open Real Set Filter Topology MeasureTheory
open scoped InnerProductSpace
noncomputable section
namespace Crumple

/-- mean square oscillation of the gradient at scale `h` -/
def oscs (h : ℝ) (U : E2 → E3) (x : E2) : ℝ :=
  (h ^ 2)⁻¹ * ∫ t in Metric.closedBall x h, ‖fderiv ℝ U t - fderiv ℝ U x‖ ^ 2

lemma oscs_nn (h : ℝ) (U : E2 → E3) (x : E2) : 0 ≤ oscs h U x :=
  mul_nonneg (by positivity) (integral_nonneg fun t => by positivity)

/-- `x ↦ h • v (h⁻¹ • x)` -/
def rs (h : ℝ) (v : E2 → E3) (x : E2) : E3 := h • v (h⁻¹ • x)

lemma rs_fderiv {h : ℝ} (hh : h ≠ 0) (v : E2 → E3) (x : E2) : fderiv ℝ (rs h v) x = fderiv ℝ v (h⁻¹ • x) := by
  have e : rs h v = h • fun x => v (h⁻¹ • x) := rfl
  rw [e, fderiv_const_smul_field, Pi.smul_apply, fderiv_comp_smul, smul_smul, mul_inv_cancel₀ hh, one_smul]

lemma rs_fderiv2 {h : ℝ} (hh : h ≠ 0) (v : E2 → E3) (x : E2) :
    fderiv ℝ (fderiv ℝ (rs h v)) x = h⁻¹ • fderiv ℝ (fderiv ℝ v) (h⁻¹ • x) := by
  have e : fderiv ℝ (rs h v) = fun x => fderiv ℝ v (h⁻¹ • x) := funext (rs_fderiv hh v)
  rw [e, fderiv_comp_smul]

lemma dens_rs {h : ℝ} (hh : h ≠ 0) (v : E2 → E3) (x : E2) : dens h (rs h v) x = dens 1 v (h⁻¹ • x) := by
  unfold dens
  rw [rs_fderiv hh, rs_fderiv2 hh]
  have : ∀ i j, ‖(h⁻¹ • fderiv ℝ (fderiv ℝ v) (h⁻¹ • x)) (ex i) (ex j)‖ ^ 2
      = (h ^ 2)⁻¹ * ‖fderiv ℝ (fderiv ℝ v) (h⁻¹ • x) (ex i) (ex j)‖ ^ 2 := by
    intro i j
    rw [show (h⁻¹ • fderiv ℝ (fderiv ℝ v) (h⁻¹ • x)) (ex i) (ex j) = h⁻¹ • (fderiv ℝ (fderiv ℝ v) (h⁻¹ • x) (ex i) (ex j)) from rfl]
    simp only [norm_smul, mul_pow, norm_inv, Real.norm_eq_abs, inv_pow, sq_abs]
  simp_rw [this, ← Finset.mul_sum]
  rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hh)]; ring

lemma wiso_rs {h : ℝ} (hh : 0 < h) {U : E2 → E3} (hU : WIso U) : WIso (rs h U) := by
  refine ⟨LipschitzWith.of_dist_le_mul fun a b => ?_, ?_⟩
  · have := hU.lip.dist_le_mul (h⁻¹ • a) (h⁻¹ • b)
    simp only [rs, dist_smul₀, NNReal.coe_one, one_mul, Real.norm_eq_abs, abs_inv, abs_of_pos hh] at this ⊢
    calc _ ≤ h * (h⁻¹ * dist a b) := by gcongr
      _ = _ := by field_simp
  · have q : MeasureTheory.QuasiMeasurePreserving (fun x : E2 => h⁻¹ • x) volume volume := by
      refine ⟨(measurable_const_smul _).aemeasurable, ?_⟩
      rw [Measure.map_addHaar_smul _ (inv_ne_zero hh.ne')]
      exact Measure.smul_absolutelyContinuous
    filter_upwards [q.ae hU.iso] with x hx a b
    rw [rs_fderiv hh.ne']; exact hx a b

lemma osc_rs {h : ℝ} (hh : 0 < h) (U : E2 → E3) (x : E2) : osc (rs h⁻¹ U) (h⁻¹ • x) = oscs h U x := by
  unfold osc oscs
  have hi : h⁻¹ ≠ 0 := inv_ne_zero hh.ne'
  simp_rw [rs_fderiv hi, inv_inv, smul_smul, mul_inv_cancel₀ hh.ne', one_smul]
  have := Measure.setIntegral_comp_smul_of_pos (volume : Measure E2)
    (fun t => ‖fderiv ℝ U t - fderiv ℝ U x‖ ^ 2) (Metric.closedBall (h⁻¹ • x) 1) hh
  rw [this, _root_.smul_closedBall' hh.ne', smul_smul, mul_inv_cancel₀ hh.ne', one_smul]
  simp [abs_of_pos hh]

lemma oscs_le_of {h m : ℝ} (hh : 0 < h) {U : E2 → E3} {x : E2}
    (H : ∀ᵐ t, t ∈ Metric.closedBall x h → ‖fderiv ℝ U t - fderiv ℝ U x‖ ≤ m) : oscs h U x ≤ V1 * m ^ 2 := by
  have v : volume.real (Metric.closedBall x h) = h ^ 2 * V1 := by
    unfold V1; rw [Measure.addHaar_real_closedBall' _ _ hh.le]; simp
  have hf : volume (Metric.closedBall x h) ≠ ⊤ := measure_closedBall_lt_top.ne
  have k : ∫ t in Metric.closedBall x h, ‖fderiv ℝ U t - fderiv ℝ U x‖ ^ 2 ≤ m ^ 2 * (h ^ 2 * V1) := by
    rw [← v]
    refine (le_abs_self _).trans ?_
    rw [← Real.norm_eq_abs]
    refine norm_setIntegral_le_of_norm_le_const_ae' hf.lt_top ?_
    filter_upwards [H] with t ht hm
    rw [norm_pow, norm_norm]; exact pow_le_pow_left₀ (norm_nonneg _) (ht hm) 2
  unfold oscs
  calc _ ≤ (h ^ 2)⁻¹ * (m ^ 2 * (h ^ 2 * V1)) := by gcongr
    _ = _ := by field_simp

/-- There is one constant such that every weakly isometric map can be mollified at every scale `h`
with energy bounded by the oscillation of its gradient at scale `h`. -/
theorem exists_mollified : ∃ C : ℝ, 0 < C ∧ ∀ U : E2 → E3, WIso U → ∀ h : ℝ, 0 < h →
    ∃ u : E2 → E3, ContDiff ℝ (⊤:ℕ∞) u ∧ (∀ x, ‖u x - U x‖ ≤ h) ∧
      (∀ᵐ x, dens h u x ≤ C * oscs h U x) := by
  obtain ⟨φ, K, M, H⟩ := exists_moll
  refine ⟨|CM K M| + 1, by positivity, fun U hU h hh => ?_⟩
  have hi : 0 < h⁻¹ := inv_pos.2 hh
  have hV := wiso_rs hi hU
  set V := rs h⁻¹ U
  have hs := cv_contDiff H.hc H.sm hV.lip.continuous.locallyIntegrable
  have rV : ∀ x, U x = h • V (h⁻¹ • x) := fun x => by
    simp [V, rs, smul_smul, mul_inv_cancel₀ hh.ne']
  refine ⟨rs h (cv φ V), (hs.comp (contDiff_const_smul _)).const_smul h, fun x => ?_, ?_⟩
  · rw [rV x, rs, ← smul_sub, norm_smul, Real.norm_of_nonneg hh.le]
    set y := h⁻¹ • x
    have hc : LocallyIntegrable (fun _ : E2 => V y) := continuous_const.locallyIntegrable
    have : cv φ V y - V y = ∫ t, φ (y - t) • (V t - V y) := by
      simp_rw [smul_sub]
      rw [integral_sub (cv_int H.hc H.sm.continuous hV.lip.continuous.locallyIntegrable y)
        (cv_int H.hc H.sm.continuous hc y), integral_smul_const, H.intx, one_smul]; rfl
    have i0 : Integrable fun t => φ (y - t) := by
      simpa using cv_int (g := fun _ : E2 => (1:ℝ)) H.hc H.sm.continuous (continuous_const.locallyIntegrable) y
    have k : ‖cv φ V y - V y‖ ≤ 1 := by
      rw [this, ← H.intx y]
      refine norm_integral_le_of_norm_le i0 (Eventually.of_forall fun t => ?_)
      rw [norm_smul, Real.norm_of_nonneg (H.nn _)]
      by_cases hy : 1 < ‖y - t‖
      · simp [H.z _ hy]
      · have := hV.lip.dist_le_mul t y
        rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul, norm_sub_rev t y] at this
        exact mul_le_of_le_one_right (H.nn _) (this.trans (not_lt.1 hy))
    calc _ ≤ h * 1 := by gcongr
      _ = h := mul_one h
  · have hiso := (wiso_rs hh hV).iso
    have q : ∀ x, rs h V x = U x := fun x => (rV x).symm
    filter_upwards [hU.iso] with x hx
    rw [dens_rs hh.ne', ← osc_rs hh]
    have hx' : ∀ a b, ⟪fderiv ℝ V (h⁻¹ • x) a, fderiv ℝ V (h⁻¹ • x) b⟫_ℝ = ⟪a, b⟫_ℝ := by
      intro a b
      rw [show V = rs h⁻¹ U from rfl, rs_fderiv hi.ne', inv_inv, smul_smul, mul_inv_cancel₀ hh.ne', one_smul]
      exact hx a b
    refine (dens_cv_le H hV _ hx').trans ?_
    have := osc_nn V (h⁻¹ • x)
    gcongr
    linarith [le_abs_self (CM K M)]
end Crumple
