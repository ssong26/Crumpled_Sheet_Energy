module

public import Mathlib

/-! # Cross-section of a smoothed crease

For every half angle `θ ∈ [0, π/2]` there is a smooth unit-speed plane curve `(β₁, β₂)` that equals the
sharp wedge `(s cos θ, |s| sin θ)` for `|s| ≥ 1`, with bounds proportional to `θ` and constants that do
not depend on `θ`. -/

open Real Set Filter Topology MeasureTheory
@[expose] public noncomputable section
namespace Crumple

local notation "st" => Real.smoothTransition

def a0 (s : ℝ) : ℝ := st (4 * s) - st (-(4 * s))
def B0 (s : ℝ) : ℝ := st (16 * (s - 1/4)) * st (16 * (1 - s))
def b0 (s : ℝ) : ℝ := B0 s - B0 (-s)

lemma contDiff_st : ContDiff ℝ (⊤:ℕ∞) (fun x => st x) := Real.smoothTransition.contDiff

lemma contDiff_a0 : ContDiff ℝ (⊤:ℕ∞) a0 := by
  unfold a0
  exact (contDiff_st.comp (by fun_prop)).sub (contDiff_st.comp (by fun_prop))
lemma contDiff_B0 : ContDiff ℝ (⊤:ℕ∞) B0 := by
  unfold B0
  exact (contDiff_st.comp (by fun_prop)).mul (contDiff_st.comp (by fun_prop))
lemma contDiff_b0 : ContDiff ℝ (⊤:ℕ∞) b0 := by
  unfold b0
  exact contDiff_B0.sub (contDiff_B0.comp (by fun_prop))

lemma a0_neg (s : ℝ) : a0 (-s) = - a0 s := by unfold a0; ring_nf
lemma b0_neg (s : ℝ) : b0 (-s) = - b0 s := by unfold b0; ring_nf

lemma a0_one {s : ℝ} (h : 1/4 ≤ s) : a0 s = 1 := by
  unfold a0
  rw [Real.smoothTransition.one_of_one_le (by linarith), Real.smoothTransition.zero_of_nonpos (by linarith)]
  simp
lemma a0_mem {s : ℝ} (h : 0 ≤ s) : 0 ≤ a0 s ∧ a0 s ≤ 1 := by
  unfold a0
  rw [Real.smoothTransition.zero_of_nonpos (x := -(4*s)) (by linarith)]
  simp [Real.smoothTransition.nonneg, Real.smoothTransition.le_one]
lemma B0_mem (s : ℝ) : 0 ≤ B0 s ∧ B0 s ≤ 1 := by
  unfold B0
  exact ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
    mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
      (Real.smoothTransition.le_one _)⟩
lemma B0_left {s : ℝ} (h : s ≤ 1/4) : B0 s = 0 := by
  unfold B0; rw [Real.smoothTransition.zero_of_nonpos (by linarith)]; simp
lemma B0_right {s : ℝ} (h : 1 ≤ s) : B0 s = 0 := by
  unfold B0; rw [Real.smoothTransition.zero_of_nonpos (x := 16*(1-s)) (by linarith)]; simp
lemma B0_mid {s : ℝ} (h : 5/16 ≤ s) (h' : s ≤ 15/16) : B0 s = 1 := by
  unfold B0
  rw [Real.smoothTransition.one_of_one_le (by linarith), Real.smoothTransition.one_of_one_le (by linarith)]
  simp
lemma b0_pos {s : ℝ} (h : 0 ≤ s) : b0 s = B0 s := by
  unfold b0; rw [B0_left (s := -s) (by linarith)]; simp

/-- the section angle -/
def alp (θ μ s : ℝ) : ℝ := θ * (a0 s + μ * b0 s)

lemma contDiff_alp (θ μ : ℝ) : ContDiff ℝ (⊤:ℕ∞) (alp θ μ) := by
  unfold alp
  exact contDiff_const.mul (contDiff_a0.add (contDiff_const.mul contDiff_b0))
lemma alp_neg (θ μ s : ℝ) : alp θ μ (-s) = - alp θ μ s := by
  unfold alp; rw [a0_neg, b0_neg]; ring
lemma alp_out {θ μ s : ℝ} (h : 1 ≤ s) : alp θ μ s = θ := by
  unfold alp; rw [a0_one (by linarith), b0_pos (by linarith), B0_right h]; ring
lemma alp_out' {θ μ s : ℝ} (h : s ≤ -1) : alp θ μ s = -θ := by
  have := alp_neg θ μ (-s); rw [neg_neg] at this; rw [this, alp_out (by linarith)]

lemma alp_abs {θ μ : ℝ} (hθ : 0 ≤ θ) (hμ : 0 ≤ μ) (hμ' : μ ≤ 1) (s : ℝ) : |alp θ μ s| ≤ 2 * θ := by
  wlog h : 0 ≤ s generalizing s with H
  · have := H (-s) (by linarith); rwa [alp_neg, abs_neg] at this
  have ha := a0_mem h
  have hb := B0_mem s
  unfold alp
  rw [b0_pos h, abs_of_nonneg (by have := mul_nonneg hμ hb.1; have := ha.1; positivity)]
  have : μ * B0 s ≤ 1 := by nlinarith [mul_nonneg hμ hb.1]
  nlinarith

/-- derivative bound of the section angle -/
lemma alp_deriv_bound : ∃ K : ℝ, 0 < K ∧ ∀ θ μ : ℝ, 0 ≤ θ → 0 ≤ μ → μ ≤ 1 → ∀ s, |deriv (alp θ μ) s| ≤ K * θ := by
  have ca : Continuous (deriv a0) := contDiff_a0.continuous_deriv (by simp)
  have cb : Continuous (deriv b0) := contDiff_b0.continuous_deriv (by simp)
  obtain ⟨K, hK⟩ := (isCompact_Icc (a := (-1:ℝ)) (b := 1)).exists_bound_of_continuousOn
    ((ca.abs.add cb.abs).continuousOn)
  refine ⟨max K 1, by positivity, fun θ μ hθ hμ hμ' s => ?_⟩
  by_cases hs : s ∈ Icc (-1:ℝ) 1
  · have h1 : deriv (alp θ μ) s = θ * (deriv a0 s + μ * deriv b0 s) := by
      have da : HasDerivAt a0 (deriv a0 s) s := (contDiff_a0.differentiable (by simp) s).hasDerivAt
      have db : HasDerivAt b0 (deriv b0 s) s := (contDiff_b0.differentiable (by simp) s).hasDerivAt
      exact ((da.add (db.const_mul μ)).const_mul θ).deriv
    have h2 := hK s hs
    rw [Real.norm_eq_abs, abs_of_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _))] at h2
    rw [h1, abs_mul, abs_of_nonneg hθ, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ hθ
    calc |deriv a0 s + μ * deriv b0 s| ≤ |deriv a0 s| + |μ * deriv b0 s| := abs_add_le _ _
      _ ≤ |deriv a0 s| + |deriv b0 s| := by
          rw [abs_mul, abs_of_nonneg hμ]; nlinarith [abs_nonneg (deriv b0 s)]
      _ ≤ max K 1 := h2.trans (le_max_left _ _)
  · have : deriv (alp θ μ) s = 0 := by
      simp only [mem_Icc, not_and_or, not_le] at hs
      rcases hs with hs | hs
      · have : alp θ μ =ᶠ[𝓝 s] fun _ => -θ := by
          filter_upwards [Iio_mem_nhds hs] with x hx using alp_out' (le_of_lt hx)
        rw [this.deriv_eq]; simp
      · have : alp θ μ =ᶠ[𝓝 s] fun _ => θ := by
          filter_upwards [Ioi_mem_nhds hs] with x hx using alp_out (le_of_lt hx)
        rw [this.deriv_eq]; simp
    rw [this, abs_zero]; positivity

/-- choice of `μ` -/
lemma exists_mu {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ π/2) :
    ∃ μ ∈ Icc (0:ℝ) 1, ∫ s in (0:ℝ)..1, cos (alp θ μ s) = cos θ := by
  have hc0 : 0 ≤ cos θ := cos_nonneg_of_mem_Icc ⟨by linarith, h1⟩
  have cont : Continuous fun μ => ∫ s in (0:ℝ)..1, cos (alp θ μ s) := by
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    unfold alp Function.uncurry
    have := contDiff_a0.continuous; have := contDiff_b0.continuous
    fun_prop
  have hci : ∀ μ a b, IntervalIntegrable (fun s => cos (alp θ μ s)) volume a b := fun μ a b =>
    ((Real.continuous_cos.comp (contDiff_alp θ μ).continuous)).intervalIntegrable a b
  have lower : cos θ ≤ ∫ s in (0:ℝ)..1, cos (alp θ 0 s) := by
    have : ∫ s in (0:ℝ)..1, cos θ = cos θ := by simp
    rw [← this]
    refine intervalIntegral.integral_mono_on (by norm_num) (by simp) (hci _ _ _) fun s hs => ?_
    have ha := a0_mem hs.1
    have : alp θ 0 s = θ * a0 s := by unfold alp; ring
    rw [this]
    exact cos_le_cos_of_nonneg_of_le_pi (mul_nonneg h0 ha.1) (by linarith [pi_pos])
      (by nlinarith [ha.2])
  have hmid : ∀ s ∈ Icc (1/4:ℝ) 1, cos (alp θ 1 s) ≤ cos θ := by
    intro s hs
    have hb := B0_mem s
    have : alp θ 1 s = θ + θ * B0 s := by
      unfold alp; rw [a0_one hs.1, b0_pos (by linarith [hs.1])]; ring
    rw [this]
    exact cos_le_cos_of_nonneg_of_le_pi h0 (by nlinarith) (by nlinarith [mul_nonneg h0 hb.1])
  have upper : ∫ s in (0:ℝ)..1, cos (alp θ 1 s) ≤ cos θ := by
    have e : ∫ s in (0:ℝ)..1, cos (alp θ 1 s) = (∫ s in (0:ℝ)..(5/16), cos (alp θ 1 s)) +
        (∫ s in (5/16:ℝ)..(15/16), cos (alp θ 1 s)) + ∫ s in (15/16:ℝ)..1, cos (alp θ 1 s) := by
      rw [intervalIntegral.integral_add_adjacent_intervals (hci _ _ _) (hci _ _ _),
        intervalIntegral.integral_add_adjacent_intervals (hci _ _ _) (hci _ _ _)]
    have e0 : ∫ s in (0:ℝ)..(5/16), cos (alp θ 1 s) ≤ 5/16 := by
      have : ∫ s in (0:ℝ)..(5/16), (1:ℝ) = 5/16 := by rw [intervalIntegral.integral_const]; norm_num
      refine le_trans ?_ this.le
      exact intervalIntegral.integral_mono_on (by norm_num) (hci _ _ _) (by simp) (fun s _ => cos_le_one _)
    have e1 : ∫ s in (5/16:ℝ)..(15/16), cos (alp θ 1 s) = 5/8 * cos (2*θ) := by
      rw [intervalIntegral.integral_congr (g := fun _ => cos (2*θ))]
      · rw [intervalIntegral.integral_const, smul_eq_mul]; ring
      · intro s hs
        rw [uIcc_of_le (by norm_num)] at hs
        have : alp θ 1 s = 2*θ := by
          unfold alp; rw [a0_one (by linarith [hs.1]), b0_pos (by linarith [hs.1]), B0_mid hs.1 hs.2]; ring
        simp [this]
    have e2 : ∫ s in (15/16:ℝ)..1, cos (alp θ 1 s) ≤ 1/16 * cos θ := by
      have : ∫ s in (15/16:ℝ)..1, cos θ = 1/16 * cos θ := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring
      rw [← this]
      exact intervalIntegral.integral_mono_on (by norm_num) (hci _ _ _) (by simp)
        fun s hs => hmid s ⟨by linarith [hs.1], hs.2⟩
    rw [e, e1, cos_two_mul]
    have := cos_le_one θ
    nlinarith
  obtain ⟨μ, hμ, h⟩ := intermediate_value_Icc' (zero_le_one' ℝ) cont.continuousOn ⟨upper, lower⟩
  exact ⟨μ, hμ, h⟩

/-- All that is used about the cross-section. -/
structure Section (C θ : ℝ) (β₁ β₂ : ℝ → ℝ) : Prop where
  smooth₁ : ContDiff ℝ (⊤:ℕ∞) β₁
  smooth₂ : ContDiff ℝ (⊤:ℕ∞) β₂
  unit : ∀ s, deriv β₁ s ^ 2 + deriv β₂ s ^ 2 = 1
  right₁ : ∀ s, 1 ≤ s → β₁ s = s * cos θ
  right₂ : ∀ s, 1 ≤ s → β₂ s = s * sin θ
  left₁ : ∀ s, s ≤ -1 → β₁ s = s * cos θ
  left₂ : ∀ s, s ≤ -1 → β₂ s = -(s * sin θ)
  bd₁ : ∀ s ∈ Icc (-1:ℝ) 1, |β₁ s| ≤ 1
  bd₂ : ∀ s ∈ Icc (-1:ℝ) 1, |β₂ s| ≤ C * θ
  dd₁ : ∀ s, |deriv (deriv β₁) s| ≤ C * θ ^ 2
  dd₂ : ∀ s, |deriv (deriv β₂) s| ≤ C * θ

theorem exists_section : ∃ C : ℝ, 0 < C ∧ ∀ θ : ℝ, 0 ≤ θ → θ ≤ π/2 →
    ∃ β₁ β₂ : ℝ → ℝ, Section C θ β₁ β₂ := by
  obtain ⟨K, hK, hα'⟩ := alp_deriv_bound
  refine ⟨2*K+5, by positivity, fun θ h0 h1 => ?_⟩
  obtain ⟨μ, hμ, hint⟩ := exists_mu h0 h1
  set α := alp θ μ with hα
  have sα : ContDiff ℝ (⊤:ℕ∞) α := contDiff_alp θ μ
  have cc : Continuous fun s => cos (α s) := Real.continuous_cos.comp sα.continuous
  have cs : Continuous fun s => sin (α s) := Real.continuous_sin.comp sα.continuous
  have bα : ∀ s, |α s| ≤ 2*θ := alp_abs h0 hμ.1 hμ.2
  have bα' : ∀ s, |deriv α s| ≤ K*θ := hα' θ μ h0 hμ.1 hμ.2
  let β₁ : ℝ → ℝ := fun s => ∫ t in (0:ℝ)..s, cos (α t)
  let β₂ : ℝ → ℝ := fun s => sin θ + ∫ t in (1:ℝ)..s, sin (α t)
  have d₁ : ∀ s, HasDerivAt β₁ (cos (α s)) s := fun s => cc.integral_hasStrictDerivAt 0 s |>.hasDerivAt
  have d₂ : ∀ s, HasDerivAt β₂ (sin (α s)) s := fun s =>
    (cs.integral_hasStrictDerivAt 1 s |>.hasDerivAt).const_add _
  have e₁ : deriv β₁ = fun s => cos (α s) := funext fun s => (d₁ s).deriv
  have e₂ : deriv β₂ = fun s => sin (α s) := funext fun s => (d₂ s).deriv
  have dα : ∀ s, HasDerivAt α (deriv α s) s := fun s => (sα.differentiable (by simp) s).hasDerivAt
  have ee₁ : ∀ s, deriv (deriv β₁) s = -sin (α s) * deriv α s := fun s => by
    rw [e₁]; exact (dα s).cos.deriv
  have ee₂ : ∀ s, deriv (deriv β₂) s = cos (α s) * deriv α s := fun s => by
    rw [e₂]; exact (dα s).sin.deriv
  have ic : ∀ a b, IntervalIntegrable (fun s => cos (α s)) volume a b := fun a b => cc.intervalIntegrable a b
  have is : ∀ a b, IntervalIntegrable (fun s => sin (α s)) volume a b := fun a b => cs.intervalIntegrable a b
  have odd : ∫ t in (1:ℝ)..(-1), sin (α t) = 0 := by
    have h := intervalIntegral.integral_comp_neg (a := 1) (b := -1) (fun s => sin (α s))
    simp only [hα, alp_neg, sin_neg, intervalIntegral.integral_neg, neg_neg] at h
    linarith
  have evn : ∫ t in (0:ℝ)..(-1), cos (α t) = - cos θ := by
    have h := intervalIntegral.integral_comp_neg (a := 0) (b := 1) (fun s => cos (α s))
    simp only [hα, alp_neg, cos_neg, neg_zero] at h
    rw [intervalIntegral.integral_symm, ← hint, h]
  have smooth_of : ∀ (β g : ℝ → ℝ), (∀ s, HasDerivAt β (g s) s) → ContDiff ℝ (⊤:ℕ∞) g → ContDiff ℝ (⊤:ℕ∞) β := by
    intro β g h hg
    rw [contDiff_infty_iff_deriv]
    exact ⟨fun s => (h s).differentiableAt, by rwa [show deriv β = g from funext fun s => (h s).deriv]⟩
  have sinb : ∀ s, |sin (α s)| ≤ 2*θ := fun s => (abs_sin_le_abs).trans (bα s)
  refine ⟨β₁, β₂, ⟨smooth_of _ _ d₁ (Real.contDiff_cos.comp sα), smooth_of _ _ d₂ (Real.contDiff_sin.comp sα),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro s; rw [e₁, e₂]; exact cos_sq_add_sin_sq _
  · intro s hs
    show ∫ t in (0:ℝ)..s, cos (α t) = _
    rw [← intervalIntegral.integral_add_adjacent_intervals (ic 0 1) (ic 1 s), hint,
      intervalIntegral.integral_congr (g := fun _ => cos θ)]
    · simp; ring
    · intro t ht; rw [uIcc_of_le hs] at ht; simp only [hα]; rw [alp_out ht.1]
  · intro s hs
    show sin θ + ∫ t in (1:ℝ)..s, sin (α t) = _
    rw [intervalIntegral.integral_congr (g := fun _ => sin θ)]
    · simp; ring
    · intro t ht; rw [uIcc_of_le hs] at ht; simp only [hα]; rw [alp_out ht.1]
  · intro s hs
    show ∫ t in (0:ℝ)..s, cos (α t) = _
    rw [← intervalIntegral.integral_add_adjacent_intervals (ic 0 (-1)) (ic (-1) s), evn,
      intervalIntegral.integral_congr (g := fun _ => cos θ)]
    · simp; ring
    · intro t ht; rw [uIcc_of_ge hs] at ht; simp only [hα]; rw [alp_out' ht.2, cos_neg]
  · intro s hs
    show sin θ + ∫ t in (1:ℝ)..s, sin (α t) = _
    rw [← intervalIntegral.integral_add_adjacent_intervals (is 1 (-1)) (is (-1) s), odd,
      intervalIntegral.integral_congr (g := fun _ => -sin θ)]
    · simp; ring
    · intro t ht; rw [uIcc_of_ge hs] at ht; simp only [hα]; rw [alp_out' ht.2, sin_neg]
  · intro s hs
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := s) (C := 1)
      (f := fun t => cos (α t)) fun t _ => by simpa using abs_cos_le_one _
    rw [Real.norm_eq_abs, one_mul, sub_zero] at this
    exact this.trans (abs_le.mpr hs)
  · intro s hs
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 1) (b := s) (C := 2*θ)
      (f := fun t => sin (α t)) fun t _ => by simpa using sinb t
    rw [Real.norm_eq_abs] at this
    have h3 : |s - 1| ≤ 2 := abs_le.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have h4 : |sin θ| ≤ θ := by simpa [abs_of_nonneg h0] using abs_sin_le_abs (x := θ)
    calc |sin θ + ∫ t in (1:ℝ)..s, sin (α t)| ≤ |sin θ| + |∫ t in (1:ℝ)..s, sin (α t)| := abs_add_le _ _
      _ ≤ θ + 2*θ*2 := add_le_add h4 (this.trans (by gcongr))
      _ ≤ _ := by nlinarith
  · intro s; rw [ee₁, abs_mul, abs_neg]
    calc _ ≤ (2*θ)*(K*θ) := mul_le_mul (sinb s) (bα' s) (abs_nonneg _) (by positivity)
      _ ≤ _ := by nlinarith [sq_nonneg θ]
  · intro s; rw [ee₂, abs_mul]
    calc _ ≤ 1*(K*θ) := mul_le_mul (abs_cos_le_one _) (bα' s) (abs_nonneg _) (by positivity)
      _ ≤ _ := by nlinarith

end Crumple
