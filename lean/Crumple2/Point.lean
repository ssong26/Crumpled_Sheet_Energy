import Crumple2.Mollify
/-! # Pointwise bound of the energy density of the mollified map by the oscillation of the gradient -/
open Real Set Filter Topology MeasureTheory
open scoped InnerProductSpace
noncomputable section
namespace Crumple

/-- local oscillation of the gradient at scale 1 -/
def osc (U : E2 → E3) (x : E2) : ℝ := ∫ t in Metric.closedBall x 1, ‖fderiv ℝ U t - fderiv ℝ U x‖ ^ 2

lemma sq_int_le {α : Type*} [MeasurableSpace α] {ν : Measure α} [IsFiniteMeasure ν] {f : α → ℝ}
    (h1 : Integrable f ν) (h2 : Integrable (fun t => f t ^ 2) ν) :
    (∫ t, f t ∂ν) ^ 2 ≤ ν.real univ * ∫ t, f t ^ 2 ∂ν := by
  set m := ∫ t, f t ∂ν
  set V := ν.real univ
  have hV : 0 ≤ V := measureReal_nonneg
  have k : 0 ≤ ∫ t, (V * f t - m) ^ 2 ∂ν := integral_nonneg fun t => sq_nonneg _
  have e : ∫ t, (V * f t - m) ^ 2 ∂ν = V ^ 2 * ∫ t, f t ^ 2 ∂ν - V * m ^ 2 := by
    have : (fun t => (V * f t - m) ^ 2) = fun t => (V ^ 2 * f t ^ 2 - (2 * V * m) * f t) + m ^ 2 := by
      funext t; ring
    have a1 : Integrable (fun t => V ^ 2 * f t ^ 2 - (2 * V * m) * f t) ν := (h2.const_mul _).sub (h1.const_mul _)
    rw [this, integral_add a1 (integrable_const _),
      integral_sub (h2.const_mul _) (h1.const_mul _), integral_const_mul, integral_const_mul, integral_const]
    simp only [smul_eq_mul]
    change _ - 2 * V * m * m + V * m ^ 2 = _; ring
  rw [e] at k
  rcases hV.eq_or_lt with h0 | h0
  · have : ν = 0 := by
      have : ν univ = 0 := by
        have := h0.symm; rwa [measureReal_eq_zero_iff] at this
      exact Measure.measure_univ_eq_zero.1 this
    simp [m, this]
  · have : 0 ≤ V * (V * ∫ t, f t ^ 2 ∂ν - m ^ 2) := by linarith
    have := nonneg_of_mul_nonneg_right this h0
    linarith

/-- the mollifiers used -/
structure Moll (φ : E2 → ℝ) (K M : ℝ) : Prop where
  hc : HasCompactSupport φ
  sm : ContDiff ℝ (⊤:ℕ∞) φ
  nn : ∀ y, 0 ≤ φ y
  le : ∀ y, φ y ≤ K
  dle : ∀ y, ‖fderiv ℝ φ y‖ ≤ M
  z : ∀ y, 1 < ‖y‖ → φ y = 0
  int : ∫ y, φ y = 1

lemma exists_moll : ∃ φ K M, Moll φ K M := by
  let f : ContDiffBump (0:E2) := ⟨1/2, 1, by norm_num, by norm_num⟩
  let φ : E2 → ℝ := f.normed volume
  have hc : HasCompactSupport φ := f.hasCompactSupport_normed
  have sm : ContDiff ℝ (⊤:ℕ∞) φ := f.contDiff_normed
  obtain ⟨K, hK⟩ := hc.exists_bound_of_continuous sm.continuous
  obtain ⟨M, hM⟩ := (hc.fderiv ℝ).exists_bound_of_continuous (sm.continuous_fderiv (by simp))
  refine ⟨φ, K, M, hc, sm, fun y => f.nonneg_normed y, fun y => (le_abs_self _).trans (hK y), hM, fun y hy => ?_,
    f.integral_normed⟩
  have : y ∉ Function.support φ := by
    rw [f.support_normed_eq]; simp [f]; exact hy.le
  simpa using this

variable {φ : E2 → ℝ} {K M : ℝ} {U : E2 → E3}

lemma Moll.K0 (h : Moll φ K M) : 0 ≤ K := (h.nn 0).trans (h.le 0)
lemma Moll.M0 (h : Moll φ K M) : 0 ≤ M := (norm_nonneg _).trans (h.dle 0)
lemma Moll.dz (h : Moll φ K M) (y : E2) (hy : 1 < ‖y‖) : fderiv ℝ φ y = 0 := by
  have : φ =ᶠ[𝓝 y] fun _ => 0 := by
    filter_upwards [(isOpen_lt (continuous_const (y := (1:ℝ))) (continuous_norm (E := E2))).mem_nhds (show y ∈ {z : E2 | 1 < ‖z‖} from hy)] with z hz using h.z z hz
  rw [this.fderiv_eq]; simp
lemma Moll.intx (h : Moll φ K M) (x : E2) : ∫ t, φ (x - t) = 1 := by
  rw [integral_sub_left_eq_self φ volume x, h.int]

lemma osc_bdd (hU : LipschitzWith 1 U) (x t : E2) : ‖fderiv ℝ U t - fderiv ℝ U x‖ ≤ 2 := by
  have h1 := norm_fderiv_le_of_lipschitz ℝ hU (x₀ := t)
  have h2 := norm_fderiv_le_of_lipschitz ℝ hU (x₀ := x)
  have := norm_sub_le (fderiv ℝ U t) (fderiv ℝ U x)
  simp at h1 h2; linarith

lemma osc_meas (U : E2 → E3) (x : E2) : Measurable fun t => ‖fderiv ℝ U t - fderiv ℝ U x‖ :=
  ((measurable_fderiv ℝ U).sub_const _).norm

lemma osc_i1 (hU : LipschitzWith 1 U) (x : E2) :
    IntegrableOn (fun t => ‖fderiv ℝ U t - fderiv ℝ U x‖) (Metric.closedBall x 1) :=
  Measure.integrableOn_of_bounded (M := 2) (measure_closedBall_lt_top.ne) (osc_meas U x).aestronglyMeasurable
    (Eventually.of_forall fun t => by rw [norm_norm]; exact osc_bdd hU x t)

lemma osc_i2 (hU : LipschitzWith 1 U) (x : E2) :
    IntegrableOn (fun t => ‖fderiv ℝ U t - fderiv ℝ U x‖ ^ 2) (Metric.closedBall x 1) :=
  Measure.integrableOn_of_bounded (M := 4) (measure_closedBall_lt_top.ne)
    ((osc_meas U x).pow_const 2).aestronglyMeasurable
    (Eventually.of_forall fun t => by
      rw [Real.norm_of_nonneg (by positivity)]
      nlinarith [osc_bdd hU x t, norm_nonneg (fderiv ℝ U t - fderiv ℝ U x)])

/-- volume of the unit disc -/
def V1 : ℝ := volume.real (Metric.closedBall (0:E2) 1)
lemma V1_eq (x : E2) : volume.real (Metric.closedBall x 1) = V1 := by
  unfold V1 Measure.real; rw [Measure.addHaar_closedBall_center]
lemma V1_nn : 0 ≤ V1 := measureReal_nonneg

lemma osc_nn (U x) : 0 ≤ osc U x := integral_nonneg fun t => by positivity
lemma osc_le (hU : LipschitzWith 1 U) (x : E2) : osc U x ≤ 4 * V1 := by
  have := setIntegral_mono_on (osc_i2 hU x) (integrableOn_const (measure_closedBall_lt_top.ne) (C := (4:ℝ)))
    measurableSet_closedBall fun t _ => by
      nlinarith [osc_bdd hU x t, norm_nonneg (fderiv ℝ U t - fderiv ℝ U x)]
  rw [setIntegral_const, V1_eq, smul_eq_mul] at this
  unfold osc; linarith
lemma osc1_sq (hU : LipschitzWith 1 U) (x : E2) :
    (∫ t in Metric.closedBall x 1, ‖fderiv ℝ U t - fderiv ℝ U x‖) ^ 2 ≤ V1 * osc U x := by
  haveI : IsFiniteMeasure (volume.restrict (Metric.closedBall x 1)) := ⟨by simp⟩
  have := sq_int_le (osc_i1 hU x) (osc_i2 hU x)
  rwa [measureReal_restrict_apply_univ, V1_eq] at this

/-- bound of a weighted integral -/
lemma weight_le {f : E2 → E3} {W : ℝ} {k : E2 → ℝ} (x : E2) {b : E2 → ℝ} (hb : IntegrableOn b (Metric.closedBall x 1))
    (hk : ∀ t, |k t| ≤ W) (hz : ∀ t, t ∉ Metric.closedBall x 1 → k t = 0) (hf : ∀ t, ‖f t‖ ≤ b t) :
    ‖∫ t, k t • f t‖ ≤ W * ∫ t in Metric.closedBall x 1, b t := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Metric.closedBall x 1) (fun t ht => by simp [hz t ht]),
    ← integral_const_mul]
  refine norm_integral_le_of_norm_le (hb.const_mul W) (Eventually.of_forall fun t => ?_)
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul (hk t) (hf t) (norm_nonneg _) ((abs_nonneg _).trans (hk t))

lemma nball {x t : E2} (h : t ∉ Metric.closedBall x 1) : 1 < ‖x - t‖ := by
  rwa [Metric.mem_closedBall, not_le, dist_comm, dist_eq_norm] at h

lemma du_eq (h : Moll φ K M) (hU : LipschitzWith 1 U) (x a : E2) :
    fderiv ℝ (cv φ U) x a = cv φ (fun t => fderiv ℝ U t a) x := by
  rw [cv_fderiv_apply h.hc h.sm hU.continuous.locallyIntegrable, cv_parts h.hc h.sm hU]; rfl

lemma ddu_eq (h : Moll φ K M) (hU : LipschitzWith 1 U) (x a b : E2) :
    fderiv ℝ (fderiv ℝ (cv φ U)) x b a = ∫ t, (fderiv ℝ φ (x - t) b) • (fderiv ℝ U t a - fderiv ℝ U x a) := by
  have hs := cv_contDiff h.hc h.sm hU.continuous.locallyIntegrable
  have h1 : DifferentiableAt ℝ (fderiv ℝ (cv φ U)) x :=
    ((hs.fderiv_right (m := (⊤:ℕ∞)) (by simp)).differentiable (by simp)) x
  have e1 : fderiv ℝ (fderiv ℝ (cv φ U)) x b a = fderiv ℝ (fun y => fderiv ℝ (cv φ U) y a) x b := by
    rw [fderiv_clm_apply h1 (differentiableAt_const _)]; simp
  have e2 : (fun y => fderiv ℝ (cv φ U) y a) = cv φ (fun t => fderiv ℝ U t a) := by
    funext y; exact du_eq h hU y a
  set A := fderiv ℝ U x a
  have hA : LocallyIntegrable (fun _ : E2 => A) := continuous_const.locallyIntegrable
  have e3 : cv φ (fun t => fderiv ℝ U t a) = fun y => cv φ (fun t => fderiv ℝ U t a - A) y + A := by
    funext y
    have : cv φ (fun t => fderiv ℝ U t a - A) y = cv φ (fun t => fderiv ℝ U t a) y - A := by
      unfold cv
      simp_rw [smul_sub]
      rw [integral_sub (cv_int h.hc h.sm.continuous (grad_locInt hU a) y) (cv_int h.hc h.sm.continuous hA y),
        integral_smul_const, h.intx, one_smul]
    rw [this, sub_add_cancel]
  have hd : LocallyIntegrable (fun t => fderiv ℝ U t a - A) := (grad_locInt hU a).sub hA
  rw [e1, e2, e3, fderiv_add_const, cv_fderiv_apply h.hc h.sm hd]

/-- constant in the pointwise bound -/
def CM (K M : ℝ) : ℝ := 16 * V1 * (K + K ^ 2 * V1) ^ 2 + 4 * (M ^ 2 * V1)

theorem dens_cv_le (h : Moll φ K M) (hU : WIso U) (x : E2)
    (hx : ∀ a b, ⟪fderiv ℝ U x a, fderiv ℝ U x b⟫_ℝ = ⟪a, b⟫_ℝ) :
    dens 1 (cv φ U) x ≤ CM K M * osc U x := by
  set J := osc U x with hJ
  have J0 : 0 ≤ J := osc_nn U x
  have V0 := V1_nn
  have K0 := h.K0
  have hD := osc1_sq hU.lip x
  set D := ∫ t in Metric.closedBall x 1, ‖fderiv ℝ U t - fderiv ℝ U x‖
  have D0 : 0 ≤ D := integral_nonneg fun t => norm_nonneg _
  have kz : ∀ t, t ∉ Metric.closedBall x 1 → φ (x - t) = 0 := fun t ht => h.z _ (nball ht)
  have kb : ∀ t, |φ (x - t)| ≤ K := fun t => by rw [abs_of_nonneg (h.nn _)]; exact h.le _
  have dif : ∀ i t, ‖fderiv ℝ U t (ex i) - fderiv ℝ U x (ex i)‖ ≤ ‖fderiv ℝ U t - fderiv ℝ U x‖ := fun i t => by
    have := (fderiv ℝ U t - fderiv ℝ U x).le_opNorm (ex i)
    rwa [ex_norm, mul_one] at this
  have hcst : ∀ A : E3, Integrable fun t => φ (x - t) • A := fun A =>
    cv_int h.hc h.sm.continuous (continuous_const.locallyIntegrable) x
  have hgi : ∀ i, Integrable fun t => φ (x - t) • fderiv ℝ U t (ex i) := fun i =>
    cv_int h.hc h.sm.continuous (grad_locInt hU.lip _) x
  have mean : ∀ i, fderiv ℝ (cv φ U) x (ex i) - fderiv ℝ U x (ex i)
      = ∫ t, φ (x - t) • (fderiv ℝ U t (ex i) - fderiv ℝ U x (ex i)) := fun i => by
    simp_rw [smul_sub]
    rw [integral_sub (hgi i) (hcst _), integral_smul_const, h.intx, one_smul, du_eq h hU.lip]; rfl
  have mb : ∀ i, ‖fderiv ℝ (cv φ U) x (ex i) - fderiv ℝ U x (ex i)‖ ≤ K * D := fun i => by
    rw [mean i]; exact weight_le x (osc_i1 hU.lip x) kb kz (dif i)
  have strain : ∀ i j, |⟪fderiv ℝ (cv φ U) x (ex i), fderiv ℝ (cv φ U) x (ex j)⟫_ℝ - (if i = j then 1 else 0)|
      ≤ (K + K ^ 2 * V1) * J := by
    intro i j
    rw [← ex_inner i j]
    have m1 := mean i
    have m2 := mean j
    have e1 : fderiv ℝ (cv φ U) x (ex i) = ∫ t, φ (x - t) • fderiv ℝ U t (ex i) := du_eq h hU.lip _ _
    have e2 : fderiv ℝ (cv φ U) x (ex j) = ∫ t, φ (x - t) • fderiv ℝ U t (ex j) := du_eq h hU.lip _ _
    have hij := hx (ex i) (ex j)
    set p := fderiv ℝ (cv φ U) x (ex i)
    set q := fderiv ℝ (cv φ U) x (ex j)
    set A := fderiv ℝ U x (ex i)
    set B := fderiv ℝ U x (ex j)
    have i1 : Integrable fun t => φ (x - t) * ⟪fderiv ℝ U t (ex i), B⟫_ℝ := by
      refine ((hgi i).inner_const B).congr (Eventually.of_forall fun t => ?_)
      simp [real_inner_smul_left]
    have i2 : Integrable fun t => φ (x - t) * ⟪A, fderiv ℝ U t (ex j)⟫_ℝ := by
      refine ((hgi j).const_inner A).congr (Eventually.of_forall fun t => ?_)
      simp [real_inner_smul_right]
    have i0 : Integrable fun t => φ (x - t) := by
      simpa using cv_int (g := fun _ : E2 => (1:ℝ)) h.hc h.sm.continuous (continuous_const.locallyIntegrable) x
    have f1 : ∫ t, φ (x - t) * ⟪fderiv ℝ U t (ex i), B⟫_ℝ = ⟪p, B⟫_ℝ := by
      rw [e1, real_inner_comm, ← integral_inner (hgi i)]
      refine integral_congr_ae (Eventually.of_forall fun t => ?_)
      simp [real_inner_smul_right, real_inner_comm]
    have f2 : ∫ t, φ (x - t) * ⟪A, fderiv ℝ U t (ex j)⟫_ℝ = ⟪A, q⟫_ℝ := by
      rw [e2, ← integral_inner (hgi j)]
      refine integral_congr_ae (Eventually.of_forall fun t => ?_)
      simp [real_inner_smul_right]
    have ident : ∫ t, φ (x - t) * ⟪fderiv ℝ U t (ex i) - A, fderiv ℝ U t (ex j) - B⟫_ℝ
        = 2 * ⟪ex i, ex j⟫_ℝ - ⟪p, B⟫_ℝ - ⟪A, q⟫_ℝ := by
      have : (fun t => φ (x - t) * ⟪fderiv ℝ U t (ex i) - A, fderiv ℝ U t (ex j) - B⟫_ℝ) =ᵐ[volume]
          fun t => (φ (x - t) * (2 * ⟪ex i, ex j⟫_ℝ) - φ (x - t) * ⟪fderiv ℝ U t (ex i), B⟫_ℝ)
            - φ (x - t) * ⟪A, fderiv ℝ U t (ex j)⟫_ℝ := by
        filter_upwards [hU.iso] with t ht
        rw [inner_sub_left, inner_sub_right, inner_sub_right, ht, hij]; ring
      have i3 : Integrable fun t => φ (x - t) * (2 * ⟪ex i, ex j⟫_ℝ) - φ (x - t) * ⟪fderiv ℝ U t (ex i), B⟫_ℝ :=
        (i0.mul_const _).sub i1
      rw [integral_congr_ae this, integral_sub i3 i2, integral_sub (i0.mul_const _) i1,
        integral_mul_const, h.intx, f1, f2]; ring
    have b1 : |∫ t, φ (x - t) * ⟪fderiv ℝ U t (ex i) - A, fderiv ℝ U t (ex j) - B⟫_ℝ| ≤ K * J := by
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Metric.closedBall x 1)
        (fun t ht => by simp [kz t ht]), hJ, osc, ← integral_const_mul]
      rw [← Real.norm_eq_abs]
      refine norm_integral_le_of_norm_le ((osc_i2 hU.lip x).const_mul K) (Eventually.of_forall fun t => ?_)
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      refine mul_le_mul (kb t) ?_ (abs_nonneg _) K0
      refine (abs_real_inner_le_norm _ _).trans ?_
      rw [sq]; exact mul_le_mul (dif i t) (dif j t) (norm_nonneg _) (norm_nonneg _)
    have b2 : |⟪p - A, q - B⟫_ℝ| ≤ K ^ 2 * (V1 * J) := by
      refine (abs_real_inner_le_norm _ _).trans ?_
      calc _ ≤ (K * D) * (K * D) := mul_le_mul (mb i) (mb j) (norm_nonneg _) (by positivity)
        _ = K ^ 2 * D ^ 2 := by ring
        _ ≤ _ := by gcongr
    have e : ⟪p, q⟫_ℝ - ⟪ex i, ex j⟫_ℝ = ⟪p - A, q - B⟫_ℝ
        - ∫ t, φ (x - t) * ⟪fderiv ℝ U t (ex i) - A, fderiv ℝ U t (ex j) - B⟫_ℝ := by
      rw [ident, inner_sub_left, inner_sub_right, inner_sub_right, hij]; ring
    rw [e]
    calc _ ≤ _ := abs_sub _ _
      _ ≤ K ^ 2 * (V1 * J) + K * J := add_le_add b2 b1
      _ = _ := by ring
  have bend : ∀ i j, ‖fderiv ℝ (fderiv ℝ (cv φ U)) x (ex i) (ex j)‖ ^ 2 ≤ M ^ 2 * V1 * J := by
    intro i j
    rw [ddu_eq h hU.lip]
    have := weight_le (W := M) (k := fun t => fderiv ℝ φ (x - t) (ex i)) x (osc_i1 hU.lip x)
      (fun t => by
        have := (fderiv ℝ φ (x - t)).le_opNorm (ex i)
        rw [ex_norm, mul_one, Real.norm_eq_abs] at this
        exact this.trans (h.dle _))
      (fun t ht => by simp [h.dz _ (nball ht)]) (dif j)
    calc _ ≤ (M * D) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) this 2
      _ = M ^ 2 * D ^ 2 := by ring
      _ ≤ M ^ 2 * (V1 * J) := by gcongr
      _ = _ := by ring
  have s1 : ∀ i j, (⟪fderiv ℝ (cv φ U) x (ex i), fderiv ℝ (cv φ U) x (ex j)⟫_ℝ - (if i = j then 1 else 0)) ^ 2
      ≤ 4 * V1 * (K + K ^ 2 * V1) ^ 2 * J := by
    intro i j
    rw [← sq_abs]
    calc _ ≤ ((K + K ^ 2 * V1) * J) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (strain i j) 2
      _ = (K + K ^ 2 * V1) ^ 2 * J * J := by ring
      _ ≤ (K + K ^ 2 * V1) ^ 2 * J * (4 * V1) := by gcongr; exact osc_le hU.lip x
      _ = _ := by ring
  have t1 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => s1 i j
  have t2 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => bend i j
  have e : ∀ z : ℝ, ∑ _i : Fin 2, ∑ _j : Fin 2, z = 4 * z := fun z => by simp [Fin.sum_univ_two]; ring
  rw [e] at t1 t2
  unfold dens CM; linarith
end Crumple
