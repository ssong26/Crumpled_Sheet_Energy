import Crumple2.Bun
/-! # Bundles are weakly isometric; oscillation of their gradient -/
open Real Set Filter Topology MeasureTheory
open scoped InnerProductSpace ENNReal
noncomputable section
namespace Crumple
namespace Prof
variable {M φ : ℝ}
lemma abs_psi (hM : 0 < M) (h0 : 0 < φ) (y : ℝ) : |psi M φ y| ≤ φ := by
  have b : 0 < φ/(8*M) := by positivity
  have e : φ = φ/(8*M) * (8*M) := by field_simp
  unfold psi
  rw [abs_mul, abs_of_pos b]
  conv_rhs => rw [e]
  refine mul_le_mul_of_nonneg_left ?_ b.le
  rw [abs_le]
  constructor <;>
  · simp only [max_def, min_def]; split_ifs <;> linarith
lemma tri {a a' b b' c c' n : ℝ} (h1 : |a - a'| ≤ n) (h2 : |b - b'| ≤ n) (h3 : |c - c'| ≤ n) : |a + b - c - (a' + b' - c')| ≤ 8 * n := by
  have := (abs_nonneg _).trans h1
  rw [abs_le] at *; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]
lemma cl1 (a b x y : ℝ) : |max a (min b x) - max a (min b y)| ≤ |x - y| := by
  refine (abs_max_sub_max_le_max a (min b x) a (min b y)).trans ?_
  rw [sub_self, abs_zero]
  refine max_le (abs_nonneg _) ((abs_min_sub_min_le_max b x b y).trans ?_)
  rw [sub_self, abs_zero]; exact max_le (abs_nonneg _) le_rfl
lemma cl2 (a b x y : ℝ) : |min a (max b x) - min a (max b y)| ≤ |x - y| := by
  refine (abs_min_sub_min_le_max a (max b x) a (max b y)).trans ?_
  rw [sub_self, abs_zero]
  refine max_le (abs_nonneg _) ((abs_max_sub_max_le_max b x b y).trans ?_)
  rw [sub_self, abs_zero]; exact max_le (abs_nonneg _) le_rfl
lemma psi_lip (hM : 0 < M) (h0 : 0 < φ) (x y : ℝ) : |psi M φ x - psi M φ y| ≤ φ/M * |x - y| := by
  have b : 0 < φ/(8*M) := by positivity
  have a1 := cl1 0 (2*M) (x - 6*M - dd M φ) (y - 6*M - dd M φ)
  have a2 := cl2 0 (-(2*M)) (x + 6*M + dd M φ) (y + 6*M + dd M φ)
  have a3 := cl1 (-(6*M)) (6*M) x y
  have e1 : x - 6*M - dd M φ - (y - 6*M - dd M φ) = x - y := by ring
  have e2 : x + 6*M + dd M φ - (y + 6*M + dd M φ) = x - y := by ring
  rw [e1] at a1
  rw [e2] at a2
  have t := mul_le_mul_of_nonneg_left (tri a1 a2 a3) b.le
  have e : φ/M * |x - y| = φ/(8*M) * (8 * |x-y|) := by field_simp
  rw [e]
  refine le_trans (le_of_eq ?_) t
  unfold psi
  rw [← mul_sub, abs_mul, abs_of_pos b]
end Prof

namespace Fold
variable {F : Fold} {M w : ℝ}
lemma BE_lip (hM : 0 < M) (hw0 : 0 ≤ w) (h : F.Ok) : LipschitzWith 1 (F.BE M w) := by
  have pos : ∀ w > 0, LipschitzWith 1 (F.BE M w) := fun w hw0 => by
    refine lipschitzWith_of_nnNorm_fderiv_le (𝕜 := ℝ) (fun x => (BE_deriv hw0 x).differentiableAt) fun x => ?_
    rw [(BE_deriv hw0 x).fderiv, ← NNReal.coe_le_coe, coe_nnNorm]
    exact ContinuousLinearMap.opNorm_le_bound _ (by simp) fun v => by rw [D_iso h]; simp
  rcases hw0.eq_or_lt with rfl | h0
  · have lim : ∀ x, Tendsto (fun w => F.BE M w x) (𝓝[>] 0) (𝓝 (F.BE M 0 x)) := by
      intro x
      have e0 : F.BE M 0 x = F.corner x := by unfold BE; rw [ite_eq_left rfl]
      rw [e0]
      by_cases hy : F.y x = 0
      · have e : F.corner x = F.y0 + F.s x • F.Lp F.e := by rw [corner_p hy.ge, F.decomp x, hy, zero_smul, add_zero, map_smul]
        have t : Tendsto (fun w : ℝ => F.y0 + (F.s x • F.Lp F.e + ((w * Prof.gx M F.φ 0) • F.m + (w * Prof.gz M F.φ 0) • F.k))) (𝓝[>] 0) (𝓝 (F.corner x)) := by
          have : Continuous (fun w : ℝ => F.y0 + (F.s x • F.Lp F.e + ((w * Prof.gx M F.φ 0) • F.m + (w * Prof.gz M F.φ 0) • F.k))) := by fun_prop
          have := (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
          simpa [e] using this
        refine t.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with w hw
        unfold BE; rw [ite_eq_right (ne_of_gt hw), hy, zero_div]
      · refine tendsto_const_nhds.congr' ?_
        have wp := WW_pos hM h
        have : ∀ᶠ w : ℝ in 𝓝[>] 0, w < |F.y x| / Prof.WW M F.φ := nhdsWithin_le_nhds (gt_mem_nhds (by positivity))
        filter_upwards [this, self_mem_nhdsWithin] with w h1 h2
        exact (BE_far hM (le_of_lt h2) h ((lt_div_iff₀ wp).1 h1).le).symm
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    refine le_of_tendsto ((lim x).dist (lim y)) ?_
    filter_upwards [self_mem_nhdsWithin] with w hw using (pos w hw).dist_le_mul x y
  · exact pos w h0

lemma corner_deriv {x : E2} (hx : F.y x ≠ 0) : HasFDerivAt F.corner (if 0 < F.y x then F.Lp.toContinuousLinearMap else F.Lm.toContinuousLinearMap) x := by
  have c : Continuous F.y := continuous_iff_continuousAt.2 fun x => (y_deriv x).continuousAt
  have a : ∀ L : E2 →ₗᵢ[ℝ] E3, HasFDerivAt (fun x => F.y0 + L (x - F.x0)) L.toContinuousLinearMap x := fun L => by
    have := (L.toContinuousLinearMap.hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const F.x0)).const_add F.y0
    exact this.congr_fderiv (by ext; simp)
  rcases lt_or_gt_of_ne hx with h | h
  · rw [ite_eq_right (not_lt.2 h.le)]
    exact (a F.Lm).congr_of_eventuallyEq ((c.tendsto x).eventually (gt_mem_nhds h) |>.mono fun z hz => corner_m (le_of_lt hz))
  · rw [ite_eq_left h]
    exact (a F.Lp).congr_of_eventuallyEq ((c.tendsto x).eventually (lt_mem_nhds h) |>.mono fun z hz => corner_p (le_of_lt hz))
lemma BE_zero : F.BE M 0 = F.corner := by funext x; unfold BE; rw [ite_eq_left rfl]
/-- the tangent angle at a point (sharp fold: jumps) -/
def ang (F : Fold) (M w : ℝ) (x : E2) : ℝ := if w = 0 then (if 0 < F.y x then -(F.φ/2) else F.φ/2) else Prof.psi M F.φ (F.y x / w)
lemma BE_deriv' (h : F.Ok) (hw0 : 0 ≤ w) {x : E2} (hx : w ≠ 0 ∨ F.y x ≠ 0) : HasFDerivAt (F.BE M w) (D F (F.ang M w x)) x := by
  unfold ang
  split_ifs with h0 h1
  · subst h0; have := corner_deriv (hx.resolve_left (by simp)); rw [ite_eq_left h1, Lp_D h] at this; rw [BE_zero]; exact this
  · subst h0; have := corner_deriv (hx.resolve_left (by simp)); rw [ite_eq_right h1, Lm_D h] at this; rw [BE_zero]; exact this
  · exact BE_deriv (lt_of_le_of_ne hw0 (Ne.symm h0)) x
lemma abs_ang (hM : 0 < M) (h : F.Ok) (x : E2) : |F.ang M w x| ≤ F.φ := by
  have := h.pos
  unfold ang; split_ifs
  · rw [abs_neg, abs_of_pos (by linarith)]; linarith
  · rw [abs_of_pos (by linarith)]; linarith
  · exact Prof.abs_psi hM h.pos _
end Fold
end Crumple
