import Crumple2.Prof
/-! # A fold and the bundle that replaces it -/
open Real Set Filter Topology MeasureTheory
open scoped InnerProductSpace
noncomputable section
namespace Crumple

/-- rotation by a right angle -/
def rot (e : E2) : E2 := pt (-e 1) (e 0)
lemma rot_norm (e : E2) : ‖rot e‖ = ‖e‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]; simp [rot, pt, Fin.sum_univ_two, add_comm]
lemma inner2 (x y : E2) : ⟪x, y⟫_ℝ = x 0 * y 0 + x 1 * y 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]
lemma rot_inner (e : E2) : ⟪e, rot e⟫_ℝ = 0 := by rw [inner2]; simp [rot, pt]; ring
lemma rot_decomp {e : E2} (he : ‖e‖ = 1) (x : E2) : x = ⟪x, e⟫_ℝ • e + ⟪x, rot e⟫_ℝ • rot e := by
  have h : e 0 * e 0 + e 1 * e 1 = 1 := by rw [← inner2, real_inner_self_eq_norm_sq, he, one_pow]
  ext i; fin_cases i
  · simp [inner2, rot, pt]; linear_combination -(x 0) * h
  · simp [inner2, rot, pt]; linear_combination -(x 1) * h
lemma rot_neg (e : E2) : rot (-e) = - rot e := by ext i; fin_cases i <;> simp [rot, pt]

/-- two half planes meeting along a line -/
structure Fold where
  x0 : E2
  y0 : E3
  e : E2
  Lp : E2 →ₗᵢ[ℝ] E3
  Lm : E2 →ₗᵢ[ℝ] E3
  he : ‖e‖ = 1
  hL : Lp e = Lm e

namespace Fold
variable (F : Fold)
def n : E2 := rot F.e
lemma hn : ‖F.n‖ = 1 := (rot_norm _).trans F.he
lemma en : ⟪F.e, F.n⟫_ℝ = 0 := rot_inner _
/-- the angle of the fold -/
def φ : ℝ := arccos ⟪F.Lp F.n, F.Lm F.n⟫_ℝ
lemma cosφ : cos F.φ = ⟪F.Lp F.n, F.Lm F.n⟫_ℝ := by
  have := abs_real_inner_le_norm (F.Lp F.n) (F.Lm F.n)
  rw [F.Lp.norm_map, F.Lm.norm_map, F.hn, one_mul, abs_le] at this
  exact cos_arccos this.1 this.2
def s (x : E2) : ℝ := ⟪x - F.x0, F.e⟫_ℝ
def y (x : E2) : ℝ := ⟪x - F.x0, F.n⟫_ℝ
lemma decomp (x : E2) : x - F.x0 = F.s x • F.e + F.y x • F.n := rot_decomp F.he _
open Classical in
/-- the sharp fold -/
def corner (x : E2) : E3 := F.y0 + if 0 ≤ F.y x then F.Lp (x - F.x0) else F.Lm (x - F.x0)
def m : E3 := (2 * cos (F.φ/2))⁻¹ • (F.Lp F.n + F.Lm F.n)
def k : E3 := (2 * sin (F.φ/2))⁻¹ • (F.Lm F.n - F.Lp F.n)

/-- properly folded: neither flat nor folded back -/
structure Ok : Prop where
  pos : 0 < F.φ
  lt : F.φ < π

variable {F}
lemma c2 (h : F.Ok) : 0 < cos (F.φ/2) := cos_pos_of_mem_Ioo ⟨by linarith [h.pos, pi_pos], by linarith [h.lt]⟩
lemma s2 (h : F.Ok) : 0 < sin (F.φ/2) := sin_pos_of_pos_of_lt_pi (by linarith [h.pos]) (by linarith [h.lt, pi_pos])
lemma Lp_n (h : F.Ok) : F.Lp F.n = cos (F.φ/2) • F.m - sin (F.φ/2) • F.k := by
  have a := (c2 h).ne'; have b := (s2 h).ne'
  unfold m k; rw [smul_smul, smul_smul, show cos (F.φ/2) * (2 * cos (F.φ/2))⁻¹ = 1/2 by field_simp, show sin (F.φ/2) * (2 * sin (F.φ/2))⁻¹ = 1/2 by field_simp]
  module
lemma Lm_n (h : F.Ok) : F.Lm F.n = cos (F.φ/2) • F.m + sin (F.φ/2) • F.k := by
  have a := (c2 h).ne'; have b := (s2 h).ne'
  unfold m k; rw [smul_smul, smul_smul, show cos (F.φ/2) * (2 * cos (F.φ/2))⁻¹ = 1/2 by field_simp, show sin (F.φ/2) * (2 * sin (F.φ/2))⁻¹ = 1/2 by field_simp]
  module
lemma hE : ‖F.Lp F.e‖ = 1 := (F.Lp.norm_map _).trans F.he
lemma Epn : ⟪F.Lp F.e, F.Lp F.n⟫_ℝ = 0 := by rw [F.Lp.inner_map_map]; exact F.en
lemma Emn : ⟪F.Lp F.e, F.Lm F.n⟫_ℝ = 0 := by rw [F.hL, F.Lm.inner_map_map]; exact F.en
lemma Em : ⟪F.Lp F.e, F.m⟫_ℝ = 0 := by unfold m; rw [inner_smul_right, inner_add_right, Epn, Emn]; simp
lemma Ek : ⟪F.Lp F.e, F.k⟫_ℝ = 0 := by unfold k; rw [inner_smul_right, inner_sub_right, Epn, Emn]; simp
lemma n1 : ⟪F.Lp F.n, F.Lp F.n⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, F.Lp.norm_map, F.hn, one_pow]
lemma n2 : ⟪F.Lm F.n, F.Lm F.n⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, F.Lm.norm_map, F.hn, one_pow]
lemma mk0 : ⟪F.m, F.k⟫_ℝ = 0 := by
  unfold m k; rw [inner_smul_right, inner_smul_left, inner_add_left, inner_sub_right, inner_sub_right, n1, n2, real_inner_comm (F.Lp F.n) (F.Lm F.n)]; ring
lemma half (F : Fold) : cos F.φ = 2 * cos (F.φ/2)^2 - 1 := by rw [← cos_two_mul]; congr 1; ring
lemma mm (h : F.Ok) : ⟪F.m, F.m⟫_ℝ = 1 := by
  have a := (c2 h).ne'; have := half F; rw [cosφ] at this
  unfold m; rw [inner_smul_right, inner_smul_left, inner_add_left, inner_add_right, inner_add_right, n1, n2, real_inner_comm (F.Lp F.n) (F.Lm F.n), this]
  simp only [conj_trivial]; field_simp; ring
lemma kk (h : F.Ok) : ⟪F.k, F.k⟫_ℝ = 1 := by
  have a := (s2 h).ne'; have := half F; rw [cosφ, cos_sq'] at this
  unfold k; rw [inner_smul_right, inner_smul_left, inner_sub_left, inner_sub_right, inner_sub_right, n1, n2, real_inner_comm (F.Lp F.n) (F.Lm F.n), this]
  simp only [conj_trivial]; field_simp; ring

/-- the linear map with tangent angle `a` across the fold -/
def D (F : Fold) (a : ℝ) : E2 →L[ℝ] E3 :=
  (innerSL ℝ F.e).smulRight (F.Lp F.e) + (innerSL ℝ F.n).smulRight (cos a • F.m + sin a • F.k)
lemma D_apply (a : ℝ) (v : E2) : D F a v = ⟪v, F.e⟫_ℝ • F.Lp F.e + ⟪v, F.n⟫_ℝ • (cos a • F.m + sin a • F.k) := by
  simp [D, real_inner_comm]
lemma sq3 {E m k : E3} (h1 : ‖E‖ = 1) (h2 : ⟪m, m⟫_ℝ = 1) (h3 : ⟪k, k⟫_ℝ = 1) (h4 : ⟪E, m⟫_ℝ = 0) (h5 : ⟪E, k⟫_ℝ = 0) (h6 : ⟪m, k⟫_ℝ = 0) (a b c : ℝ) :
    ‖a • E + (b • m + c • k)‖^2 = a^2 + b^2 + c^2 := by
  have h1' : ⟪E, E⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, h1, one_pow]
  have h4' : ⟪m, E⟫_ℝ = 0 := by rw [real_inner_comm, h4]
  have h5' : ⟪k, E⟫_ℝ = 0 := by rw [real_inner_comm, h5]
  have h6' : ⟪k, m⟫_ℝ = 0 := by rw [real_inner_comm, h6]
  rw [← real_inner_self_eq_norm_sq]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, h1', h2, h3, h4, h5, h6, h4', h5', h6']; ring
lemma nsq (F : Fold) (v : E2) : ‖v‖^2 = ⟪v, F.e⟫_ℝ^2 + ⟪v, F.n⟫_ℝ^2 := by
  conv_lhs => rw [rot_decomp F.he v]
  rw [← real_inner_self_eq_norm_sq]
  have a : ⟪F.e, F.e⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, F.he, one_pow]
  have b : ⟪rot F.e, rot F.e⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, rot_norm, F.he, one_pow]
  have c := rot_inner F.e
  have d : ⟪rot F.e, F.e⟫_ℝ = 0 := by rw [real_inner_comm, c]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, a, b, c, d]; unfold n; ring
lemma D_iso (h : F.Ok) (a : ℝ) (v : E2) : ‖D F a v‖ = ‖v‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [D_apply, smul_add, smul_smul, smul_smul, sq3 hE (mm h) (kk h) Em Ek mk0, nsq F v]
  linear_combination ⟪v, F.n⟫_ℝ^2 * (sin_sq_add_cos_sq a)
lemma D_dist (h : F.Ok) (a b : ℝ) : ‖D F a - D F b‖ ≤ |a - b| := by
  refine ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg _) fun v => ?_
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
  have e : (D F a - D F b) v = (0:ℝ) • F.Lp F.e + ((⟪v, F.n⟫_ℝ * (cos a - cos b)) • F.m + (⟪v, F.n⟫_ℝ * (sin a - sin b)) • F.k) := by
    show D F a v - D F b v = _; rw [D_apply, D_apply]; module
  rw [e, sq3 hE (mm h) (kk h) Em Ek mk0]
  simp only [mul_pow, sq_abs]
  have h1 : (cos a - cos b)^2 + (sin a - sin b)^2 ≤ (a - b)^2 := by
    have := one_sub_sq_div_two_le_cos (x := a - b); rw [cos_sub] at this
    nlinarith [sin_sq_add_cos_sq a, sin_sq_add_cos_sq b]
  have h2 : ⟪v, F.n⟫_ℝ^2 ≤ ‖v‖^2 := by rw [nsq F v]; nlinarith [sq_nonneg ⟪v, F.e⟫_ℝ]
  have := mul_le_mul h2 h1 (by positivity) (by positivity)
  nlinarith
lemma Lp_D (h : F.Ok) : F.Lp.toContinuousLinearMap = D F (-(F.φ/2)) := by
  ext1 v; rw [D_apply, cos_neg, sin_neg]
  conv_lhs => rw [rot_decomp F.he v]
  show F.Lp (⟪v, F.e⟫_ℝ • F.e + ⟪v, F.n⟫_ℝ • F.n) = _
  rw [map_add, map_smul, map_smul, Lp_n h]; module
lemma Lm_D (h : F.Ok) : F.Lm.toContinuousLinearMap = D F (F.φ/2) := by
  ext1 v; rw [D_apply]
  conv_lhs => rw [rot_decomp F.he v]
  show F.Lm (⟪v, F.e⟫_ℝ • F.e + ⟪v, F.n⟫_ℝ • F.n) = _
  rw [map_add, map_smul, map_smul, Lm_n h, ← F.hL]

/-- the fold rounded to a bundle of scale `w`; `w = 0` is the sharp fold -/
def BE (F : Fold) (M w : ℝ) (x : E2) : E3 :=
  if w = 0 then F.corner x else F.y0 + (F.s x • F.Lp F.e + ((w * Prof.gx M F.φ (F.y x / w)) • F.m + (w * Prof.gz M F.φ (F.y x / w)) • F.k))
/-- half width of the bundle -/
def hw (F : Fold) (M w : ℝ) : ℝ := w * Prof.WW M F.φ
lemma WW_pos {M : ℝ} (hM : 0 < M) (h : F.Ok) : 0 < Prof.WW M F.φ := by
  have := Prof.dd_ge hM.le h.pos h.lt; unfold Prof.WW
  have : 0 ≤ 4*M/15 := by positivity
  linarith

variable {M w : ℝ}
lemma corner_p {x : E2} (h : 0 ≤ F.y x) : F.corner x = F.y0 + F.Lp (x - F.x0) := by unfold corner; rw [ite_eq_left h]
lemma corner_m {x : E2} (h : F.y x ≤ 0) : F.corner x = F.y0 + F.Lm (x - F.x0) := by
  unfold corner; split_ifs with h0
  · have : F.y x = 0 := le_antisymm h h0
    rw [F.decomp x, this, zero_smul, add_zero, map_smul, map_smul, F.hL]
  · rfl
/-- outside the strip nothing changes -/
lemma BE_far (hM : 0 < M) (hw0 : 0 ≤ w) (h : F.Ok) {x : E2} (hx : F.hw M w ≤ |F.y x|) : F.BE M w x = F.corner x := by
  unfold BE
  split_ifs with h0
  · rfl
  have w0 : 0 < w := lt_of_le_of_ne hw0 (Ne.symm h0)
  have wp := WW_pos hM h
  unfold hw at hx
  rcases le_total 0 (F.y x) with hy | hy
  · rw [abs_of_nonneg hy] at hx
    have hx' : Prof.WW M F.φ ≤ F.y x / w := by rw [le_div_iff₀ w0]; linarith
    rw [corner_p hy, Prof.gx_far hM h.pos h.lt hx', Prof.gz_far hM h.pos h.lt hx', F.decomp x, map_add, map_smul, map_smul, Lp_n h]
    have : ∀ c : ℝ, w * (c * (F.y x / w)) = F.y x * c := fun c => by field_simp
    rw [this, this]; module
  · rw [abs_of_nonpos hy] at hx
    have hx' : Prof.WW M F.φ ≤ -(F.y x / w) := by rw [← neg_div, le_div_iff₀ w0]; linarith
    have e1 : Prof.gx M F.φ (F.y x / w) = cos (F.φ/2) * (F.y x / w) := by
      have := Prof.gx_odd (φ := F.φ) hM.le (-(F.y x / w)); rw [neg_neg, Prof.gx_far hM h.pos h.lt hx'] at this; rw [this]; ring
    have e2 : Prof.gz M F.φ (F.y x / w) = sin (F.φ/2) * (F.y x / w) := by
      have := Prof.gz_even (φ := F.φ) hM.le (-(F.y x / w)); rw [neg_neg, Prof.gz_far hM h.pos h.lt hx'] at this; rw [this]; ring
    rw [corner_m hy, e1, e2, F.decomp x, map_add, map_smul, map_smul, Lm_n h, F.hL]
    have : ∀ c : ℝ, w * (c * (F.y x / w)) = F.y x * c := fun c => by field_simp
    rw [this, this]; module

lemma y_deriv (x : E2) : HasFDerivAt F.y (innerSL ℝ F.n) x := by
  have := (innerSL ℝ F.n).hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const F.x0)
  refine (this.congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)).congr_fderiv (by ext; simp)
  simp [y, real_inner_comm]
lemma s_deriv (x : E2) : HasFDerivAt F.s (innerSL ℝ F.e) x := by
  have := (innerSL ℝ F.e).hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const F.x0)
  refine (this.congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)).congr_fderiv (by ext; simp)
  simp [s, real_inner_comm]
/-- the derivative of the bundle -/
lemma BE_deriv (hw0 : 0 < w) (x : E2) : HasFDerivAt (F.BE M w) (D F (Prof.psi M F.φ (F.y x / w))) x := by
  have hy : HasFDerivAt (fun x => F.y x / w) (w⁻¹ • (innerSL ℝ F.n : E2 →L[ℝ] ℝ)) x := by
    refine ((y_deriv x).const_mul w⁻¹).congr_of_eventuallyEq (Eventually.of_forall fun z => ?_); show _ = _; ring
  have g : ∀ (f : ℝ → ℝ) (c : ℝ), HasDerivAt f c (F.y x / w) → HasFDerivAt (fun x => w * f (F.y x / w)) (c • (innerSL ℝ F.n : E2 →L[ℝ] ℝ)) x := by
    intro f c hf
    have h1 : HasFDerivAt (fun x => f (F.y x / w)) (c • (w⁻¹ • (innerSL ℝ F.n : E2 →L[ℝ] ℝ))) x := HasDerivAt.comp_hasFDerivAt (h₂ := f) x hf hy
    have h2 : HasFDerivAt (fun x => w * f (F.y x / w)) (w • (c • (w⁻¹ • (innerSL ℝ F.n : E2 →L[ℝ] ℝ)))) x := h1.const_mul w
    refine h2.congr_fderiv ?_
    rw [smul_smul, smul_smul, show w * c * w⁻¹ = c by field_simp]
  have a := g _ _ (Prof.gx_deriv (M := M) (φ := F.φ) (F.y x / w))
  have b := g _ _ (Prof.gz_deriv (M := M) (φ := F.φ) (F.y x / w))
  have e : F.BE M w = fun x => F.y0 + (F.s x • F.Lp F.e + ((w * Prof.gx M F.φ (F.y x / w)) • F.m + (w * Prof.gz M F.φ (F.y x / w)) • F.k)) := by
    funext x; unfold BE; rw [ite_eq_right hw0.ne']
  rw [e]
  have t := (((s_deriv (F := F) x).smul_const (F.Lp F.e)).add ((a.smul_const F.m).add (b.smul_const F.k))).const_add F.y0
  refine t.congr_fderiv ?_
  ext1 v
  rw [D_apply]
  show (innerSL ℝ F.e v) • F.Lp F.e + ((cos _ * innerSL ℝ F.n v) • F.m + (sin _ * innerSL ℝ F.n v) • F.k) = _
  rw [innerSL_apply_apply, innerSL_apply_apply, real_inner_comm, real_inner_comm F.n]; module
end Fold
end Crumple
