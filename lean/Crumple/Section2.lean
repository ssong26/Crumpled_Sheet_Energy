import Crumple.Profile

/-! # Derived functions of the cross-section and their bounds -/

open Real Set Filter Topology
noncomputable section
namespace Crumple

variable (β₁ β₂ : ℝ → ℝ)

/-- in-plane correction -/
def psi (s : ℝ) : ℝ := (s^2 - β₁ s^2 - β₂ s^2) / 2
def psi1 (s : ℝ) : ℝ := s - β₁ s * deriv β₁ s - β₂ s * deriv β₂ s
def psi2 (s : ℝ) : ℝ := -(β₁ s * deriv (deriv β₁) s) - β₂ s * deriv (deriv β₂) s
def sig (s : ℝ) : ℝ := s * psi1 β₁ β₂ s
def sig1 (s : ℝ) : ℝ := psi1 β₁ β₂ s + s * psi2 β₁ β₂ s
def gam (β : ℝ → ℝ) (s : ℝ) : ℝ := β s - s * deriv β s
def gam1 (β : ℝ → ℝ) (s : ℝ) : ℝ := -(s * deriv (deriv β) s)

variable {β₁ β₂}

lemma hasDerivAt_d {β : ℝ → ℝ} (h : ContDiff ℝ (⊤:ℕ∞) β) (s : ℝ) : HasDerivAt β (deriv β s) s :=
  (h.differentiable (by simp) s).hasDerivAt
lemma smooth_deriv {β : ℝ → ℝ} (h : ContDiff ℝ (⊤:ℕ∞) β) : ContDiff ℝ (⊤:ℕ∞) (deriv β) :=
  (contDiff_infty_iff_deriv.mp h).2

lemma hasDerivAt_gam {β : ℝ → ℝ} (h : ContDiff ℝ (⊤:ℕ∞) β) (s : ℝ) : HasDerivAt (gam β) (gam1 β s) s := by
  have := (hasDerivAt_d h s).sub ((hasDerivAt_id s).mul (hasDerivAt_d (smooth_deriv h) s))
  refine this.congr_deriv ?_
  simp [gam1]

/-- a function with small derivative on `[-1,1]` vanishing at `1` is small -/
lemma small_of_deriv {g g' : ℝ → ℝ} {M : ℝ} (h : ∀ s, HasDerivAt g (g' s) s) (h1 : g 1 = 0)
    (hb : ∀ s ∈ Icc (-1:ℝ) 1, |g' s| ≤ M) : ∀ s ∈ Icc (-1:ℝ) 1, |g s| ≤ 2 * M := by
  intro s hs
  have := (convex_Icc (-1:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le (f := g) (f' := g') (C := M)
    (fun x _ => (h x).hasDerivWithinAt) (fun x hx => by simpa using hb x hx)
    (right_mem_Icc.mpr (by norm_num)) hs
  rw [h1, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at this
  have h3 : |s - 1| ≤ 2 := abs_le.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hM : 0 ≤ M := (abs_nonneg _).trans (hb s hs)
  nlinarith

lemma deriv2_zero_of_eq {β : ℝ → ℝ} {c s : ℝ} (h : ∀ᶠ t in 𝓝 s, β t = t * c) :
    deriv β s = c ∧ deriv (deriv β) s = 0 := by
  have h1 : ∀ᶠ t in 𝓝 s, deriv β t = c := by
    filter_upwards [h.eventually_nhds] with t ht
    have : β =ᶠ[𝓝 t] fun t => t * c := ht
    rw [this.deriv_eq]; simp
  refine ⟨h1.self_of_nhds, ?_⟩
  have : deriv β =ᶠ[𝓝 s] fun _ => c := h1
  rw [this.deriv_eq]; simp

namespace Section
variable {C θ : ℝ}

/-- outside `[-1,1]` the section is locally a line through the origin -/
lemma out (h : Section C θ β₁ β₂) {s : ℝ} (hs : s ∉ Icc (-1:ℝ) 1) : ∃ c₁ c₂ : ℝ, c₁^2 + c₂^2 = 1 ∧
    (∀ᶠ t in 𝓝 s, β₁ t = t * c₁) ∧ (∀ᶠ t in 𝓝 s, β₂ t = t * c₂) := by
  simp only [mem_Icc, not_and_or, not_le] at hs
  rcases hs with hs | hs
  · refine ⟨cos θ, -sin θ, by rw [neg_sq]; exact cos_sq_add_sin_sq _, ?_, ?_⟩
    · filter_upwards [Iio_mem_nhds hs] with t ht using h.left₁ t (le_of_lt ht)
    · filter_upwards [Iio_mem_nhds hs] with t ht
      rw [h.left₂ t (le_of_lt ht)]; ring
  · refine ⟨cos θ, sin θ, cos_sq_add_sin_sq _, ?_, ?_⟩
    · filter_upwards [Ioi_mem_nhds hs] with t ht using h.right₁ t (le_of_lt ht)
    · filter_upwards [Ioi_mem_nhds hs] with t ht using h.right₂ t (le_of_lt ht)

lemma dpsi (h : Section C θ β₁ β₂) (s : ℝ) : HasDerivAt (psi β₁ β₂) (psi1 β₁ β₂ s) s := by
  have a := hasDerivAt_d h.smooth₁ s
  have b := hasDerivAt_d h.smooth₂ s
  refine ((((hasDerivAt_id s).pow 2).sub (a.pow 2)).sub (b.pow 2) |>.div_const 2).congr_deriv ?_
  simp [psi1]; ring

lemma dpsi1 (h : Section C θ β₁ β₂) (s : ℝ) : HasDerivAt (psi1 β₁ β₂) (psi2 β₁ β₂ s) s := by
  have a := hasDerivAt_d h.smooth₁ s
  have b := hasDerivAt_d h.smooth₂ s
  have a' := hasDerivAt_d (smooth_deriv h.smooth₁) s
  have b' := hasDerivAt_d (smooth_deriv h.smooth₂) s
  refine (((hasDerivAt_id s).sub (a.mul a')).sub (b.mul b')).congr_deriv ?_
  simp only [psi2]; linear_combination -(h.unit s)

lemma dsig (h : Section C θ β₁ β₂) (s : ℝ) : HasDerivAt (sig β₁ β₂) (sig1 β₁ β₂ s) s := by
  refine ((hasDerivAt_id s).mul (h.dpsi1 s)).congr_deriv ?_
  simp [sig1]

/-- all bounds used later, valid for every `s` -/
structure Bds (K θ : ℝ) (β₁ β₂ : ℝ → ℝ) : Prop where
  b0 : ∀ s, |psi β₁ β₂ s| ≤ K * θ^2
  b1 : ∀ s, |psi1 β₁ β₂ s| ≤ K * θ^2
  b2 : ∀ s, |psi2 β₁ β₂ s| ≤ K * θ^2
  b3 : ∀ s, |sig β₁ β₂ s| ≤ K * θ^2
  b4 : ∀ s, |sig1 β₁ β₂ s| ≤ K * θ^2
  b4' : ∀ s, |s * sig1 β₁ β₂ s| ≤ K * θ^2
  b4'' : ∀ s, |s * psi2 β₁ β₂ s| ≤ K * θ^2
  g1 : ∀ s, |gam β₁ s| ≤ K * θ
  g2 : ∀ s, |gam β₂ s| ≤ K * θ
  g1' : ∀ s, |gam1 β₁ s| ≤ K * θ
  g2' : ∀ s, |gam1 β₂ s| ≤ K * θ
  g1'' : ∀ s, |s * gam1 β₁ s| ≤ K * θ
  g2'' : ∀ s, |s * gam1 β₂ s| ≤ K * θ
  e1 : ∀ s, |deriv (deriv β₁) s| ≤ K * θ
  e2 : ∀ s, |deriv (deriv β₂) s| ≤ K * θ

lemma abs_mul_le_of {s a M : ℝ} (hs : s ∈ Icc (-1:ℝ) 1) (h : |a| ≤ M) : |s * a| ≤ M := by
  rw [abs_mul]
  have : |s| ≤ 1 := abs_le.mpr hs
  nlinarith [abs_nonneg a, abs_nonneg s]

lemma bds (h : Section C θ β₁ β₂) (hC : 1 ≤ C) (h0 : 0 ≤ θ) (h2 : θ ≤ 2) : Bds (8*C^2) θ β₁ β₂ := by
  have hC2 : C ≤ C^2 := by nlinarith
  have hCθ : 0 ≤ C * θ := by positivity
  have hθθ : θ^2 ≤ 2*θ := by nlinarith
  have hc : C*θ^2 ≤ C^2*θ^2 := by gcongr
  have hc' : C*θ ≤ C^2*θ := by gcongr
  have p2 : ∀ s ∈ Icc (-1:ℝ) 1, |psi2 β₁ β₂ s| ≤ 2*C^2*θ^2 := by
    intro s hs
    have t1 : |β₁ s * deriv (deriv β₁) s| ≤ 1 * (C*θ^2) := by
      rw [abs_mul]; exact mul_le_mul (h.bd₁ s hs) (h.dd₁ s) (abs_nonneg _) (by norm_num)
    have t2 : |β₂ s * deriv (deriv β₂) s| ≤ (C*θ) * (C*θ) := by
      rw [abs_mul]; exact mul_le_mul (h.bd₂ s hs) (h.dd₂ s) (abs_nonneg _) hCθ
    unfold psi2
    rw [abs_le] at *
    constructor <;> nlinarith [t1.1, t1.2, t2.1, t2.2]
  have ev : ∀ s, 1 < s → s ∉ Icc (-1:ℝ) 1 := fun s hs h => absurd h.2 (not_le.mpr hs)
  have lim : ∀ g : ℝ → ℝ, Continuous g → (∀ s, s ∉ Icc (-1:ℝ) 1 → g s = 0) → g 1 = 0 := by
    intro g hg hz
    have h1 : Tendsto g (𝓝[>] 1) (𝓝 (g 1)) := hg.continuousWithinAt
    have h2 : Tendsto g (𝓝[>] 1) (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s hs using (hz s (ev s hs)).symm
    exact tendsto_nhds_unique h1 h2
  have z0 : ∀ s, s ∉ Icc (-1:ℝ) 1 → psi β₁ β₂ s = 0 ∧ psi1 β₁ β₂ s = 0 ∧ psi2 β₁ β₂ s = 0 ∧
      gam β₁ s = 0 ∧ gam β₂ s = 0 ∧ deriv (deriv β₁) s = 0 ∧ deriv (deriv β₂) s = 0 := by
    intro s hs
    obtain ⟨c₁, c₂, hc, e₁, e₂⟩ := h.out hs
    obtain ⟨a1, a2⟩ := deriv2_zero_of_eq e₁
    obtain ⟨b1, b2⟩ := deriv2_zero_of_eq e₂
    have v1 := e₁.self_of_nhds
    have v2 := e₂.self_of_nhds
    refine ⟨?_, ?_, ?_, ?_, ?_, a2, b2⟩
    · unfold psi; rw [v1, v2]; linear_combination -(s^2/2)*hc
    · unfold psi1; rw [v1, v2, a1, b1]; linear_combination -s*hc
    · unfold psi2; rw [a2, b2]; ring
    · unfold gam; rw [v1, a1]; ring
    · unfold gam; rw [v2, b1]; ring
  have cp : Continuous (psi β₁ β₂) := continuous_iff_continuousAt.mpr fun s => (h.dpsi s).continuousAt
  have cp1 : Continuous (psi1 β₁ β₂) := continuous_iff_continuousAt.mpr fun s => (h.dpsi1 s).continuousAt
  have cg1 : Continuous (gam β₁) := continuous_iff_continuousAt.mpr fun s => (hasDerivAt_gam h.smooth₁ s).continuousAt
  have cg2 : Continuous (gam β₂) := continuous_iff_continuousAt.mpr fun s => (hasDerivAt_gam h.smooth₂ s).continuousAt
  have p1 := small_of_deriv h.dpsi1 (lim _ cp1 fun s hs => (z0 s hs).2.1) p2
  have p0 := small_of_deriv h.dpsi (lim _ cp fun s hs => (z0 s hs).1) p1
  have ex1 : ∀ s, |deriv (deriv β₁) s| ≤ 2*C*θ := fun s => (h.dd₁ s).trans (by nlinarith)
  have ex2 : ∀ s, |deriv (deriv β₂) s| ≤ 2*C*θ := fun s => (h.dd₂ s).trans (by nlinarith)
  have q1 : ∀ s ∈ Icc (-1:ℝ) 1, |gam1 β₁ s| ≤ 2*C*θ := fun s hs => by
    unfold gam1; rw [abs_neg]; exact abs_mul_le_of hs (ex1 s)
  have q2 : ∀ s ∈ Icc (-1:ℝ) 1, |gam1 β₂ s| ≤ 2*C*θ := fun s hs => by
    unfold gam1; rw [abs_neg]; exact abs_mul_le_of hs (ex2 s)
  have r1 := small_of_deriv (hasDerivAt_gam h.smooth₁) (lim _ cg1 fun s hs => (z0 s hs).2.2.2.1) q1
  have r2 := small_of_deriv (hasDerivAt_gam h.smooth₂) (lim _ cg2 fun s hs => (z0 s hs).2.2.2.2.1) q2
  have nn : 0 ≤ C^2*θ^2 := by positivity
  have nn' : 0 ≤ C^2*θ := by positivity
  have s1 : ∀ s ∈ Icc (-1:ℝ) 1, |sig1 β₁ β₂ s| ≤ 6*C^2*θ^2 := fun s hs => by
    unfold sig1
    refine (abs_add_le _ _).trans ?_
    have := p1 s hs; have := abs_mul_le_of hs (p2 s hs); linarith
  constructor <;> intro s <;> by_cases hs : s ∈ Icc (-1:ℝ) 1
  · linarith [p0 s hs]
  · rw [(z0 s hs).1, abs_zero]; positivity
  · linarith [p1 s hs]
  · rw [(z0 s hs).2.1, abs_zero]; positivity
  · linarith [p2 s hs]
  · rw [(z0 s hs).2.2.1, abs_zero]; positivity
  · have := abs_mul_le_of hs (p1 s hs); unfold sig; linarith
  · unfold sig; rw [(z0 s hs).2.1, mul_zero, abs_zero]; positivity
  · linarith [s1 s hs]
  · unfold sig1; rw [(z0 s hs).2.1, (z0 s hs).2.2.1, mul_zero, add_zero, abs_zero]; positivity
  · linarith [abs_mul_le_of hs (s1 s hs)]
  · unfold sig1; rw [(z0 s hs).2.1, (z0 s hs).2.2.1, mul_zero, add_zero, mul_zero, abs_zero]; positivity
  · linarith [abs_mul_le_of hs (p2 s hs)]
  · rw [(z0 s hs).2.2.1, mul_zero, abs_zero]; positivity
  · linarith [r1 s hs]
  · rw [(z0 s hs).2.2.2.1, abs_zero]; positivity
  · linarith [r2 s hs]
  · rw [(z0 s hs).2.2.2.2.1, abs_zero]; positivity
  · linarith [q1 s hs]
  · unfold gam1; rw [(z0 s hs).2.2.2.2.2.1, mul_zero, neg_zero, abs_zero]; positivity
  · linarith [q2 s hs]
  · unfold gam1; rw [(z0 s hs).2.2.2.2.2.2, mul_zero, neg_zero, abs_zero]; positivity
  · linarith [abs_mul_le_of hs (q1 s hs)]
  · unfold gam1; rw [(z0 s hs).2.2.2.2.2.1, mul_zero, neg_zero, mul_zero, abs_zero]; positivity
  · linarith [abs_mul_le_of hs (q2 s hs)]
  · unfold gam1; rw [(z0 s hs).2.2.2.2.2.2, mul_zero, neg_zero, mul_zero, abs_zero]; positivity
  · linarith [ex1 s]
  · linarith [ex1 s]
  · linarith [ex2 s]
  · linarith [ex2 s]

end Section
end Crumple
