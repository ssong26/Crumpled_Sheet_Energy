import Crumple2.Fine
/-! # The gauge of the fan of a star -/
open Real Set Filter Topology MeasureTheory
open scoped InnerProductSpace ENNReal
noncomputable section
namespace Crumple
namespace Star
variable {S : Star} {θ l c : ℝ}

/-- sum of the coordinates in the sector -/
def lg (S : Star) (l : ℝ) (v : S.V) (x : E2) : ℝ := (det2 x (ph l (S.P (S.nx v))) + det2 (ph l (S.P v)) x) / det2 (ph l (S.P v)) (ph l (S.P (S.nx v)))
def Val.gau (h : S.Val θ l) (x : E2) : ℝ := S.lg l (h.sec x) x
lemma lg_comb (h : S.Val θ l) (v : S.V) (α β : ℝ) : S.lg l v (α • ph l (S.P v) + β • ph l (S.P (S.nx v))) = α + β := by
  have d := (det_pos h v).ne'
  unfold lg; rw [(det2_lin _ _ _ _).1, (det2_lin _ _ _ _).2]; field_simp
lemma lg_of (h : S.Val θ l) {v : S.V} {α β : ℝ} {x : E2} (e : x = α • ph l (S.P v) + β • ph l (S.P (S.nx v))) : S.lg l v x = α + β := by
  rw [e]; exact lg_comb h v α β
lemma Val.gau_eq (h : S.Val θ l) {v : S.V} {x : E2} (hx : x ∈ S.Sec l v) : h.gau x = S.lg l v x := by
  have hx' := h.sec_mem x
  unfold Val.gau
  obtain ⟨α, a, β, b, e⟩ := hx
  obtain ⟨α', a', β', b', e'⟩ := hx'
  have k := h.one v (h.sec x) α a β b α' a' β' b' (e.symm.trans e')
  have k' := congrArg (Finsupp.linearCombination ℝ fun _ : S.V => (1:ℝ)) k
  simp only [map_add, Finsupp.linearCombination_single, smul_eq_mul, mul_one] at k'
  rw [lg_of h e', lg_of h e]; exact k'.symm
lemma Val.gau_ray (h : S.Val θ l) (v : S.V) {α : ℝ} (ha : 0 ≤ α) : h.gau (α • ph l (S.P v)) = α := by
  have : α • ph l (S.P v) = α • ph l (S.P v) + (0:ℝ) • ph l (S.P (S.nx v)) := by simp
  rw [h.gau_eq (v := v) ⟨α, ha, 0, le_rfl, this⟩, this, lg_comb h, add_zero]
lemma Val.gau_zero (h : S.Val θ l) : h.gau 0 = 0 := by
  have := h.gau_ray (h.sec 0) (α := 0) le_rfl; rwa [zero_smul] at this

lemma CB.lg_lip (H : S.CB c θ l) (hc : 0 < c) (v : S.V) (x y : E2) : |S.lg l v x - S.lg l v y| ≤ 4 * c⁻¹ * c⁻¹ * ‖x - y‖ := by
  have l0 := H.val.l0
  have ic : 0 < c⁻¹ := by positivity
  have d0 : l * c ≤ det2 (ph l (S.P v)) (ph l (S.P (S.nx v))) := by rw [det_ph]; exact mul_le_mul_of_nonneg_left (H.ar v) l0.le
  set p := ph l (S.P v)
  set q := ph l (S.P (S.nx v))
  have dp : 0 < det2 p q := lt_of_lt_of_le (by positivity) d0
  have e : S.lg l v x - S.lg l v y = (det2 (x - y) q + det2 p (x - y)) / det2 p q := by
    unfold lg; rw [← sub_div]; congr 1; simp [det2]; ring
  rw [e, abs_div, abs_of_pos dp, div_le_iff₀ dp]
  have a1 := det_le (x - y) q
  have a2 := det_le p (x - y)
  have b1 := H.ph_le hc v
  have b2 := H.ph_le hc (S.nx v)
  have n0 := norm_nonneg (x - y)
  have a3 := mul_le_mul_of_nonneg_left b2 n0
  have a4 := mul_le_mul_of_nonneg_right b1 n0
  have a5 : 4 * c⁻¹ * c⁻¹ * ‖x - y‖ * (l * c) ≤ 4 * c⁻¹ * c⁻¹ * ‖x - y‖ * det2 p q := by gcongr
  have a6 : 4 * c⁻¹ * c⁻¹ * ‖x - y‖ * (l * c) = 4 * c⁻¹ * l * ‖x - y‖ := by field_simp
  refine (abs_add_le _ _).trans ?_
  linarith
lemma CB.gau_lip (H : S.CB c θ l) (hc : 0 < c) (x y : E2) : |H.val.gau x - H.val.gau y| ≤ 4 * c⁻¹ * c⁻¹ * ‖x - y‖ := by
  have ic : 0 < c⁻¹ := by positivity
  have := lipOn_of_cover (U := H.val.gau) (S := univ) convex_univ ((4 * c⁻¹ * c⁻¹) • ContinuousLinearMap.id ℝ E2) (T := S.Sec l) (sec_closed H.val)
    (fun v x hx y hy => by
      rw [H.val.gau_eq hx, H.val.gau_eq hy, Real.norm_eq_abs]
      refine (H.lg_lip hc v y x).trans (le_of_eq ?_)
      show _ = ‖(4 * c⁻¹ * c⁻¹) • (y - x)‖
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)])
    (fun x _ => ⟨Finset.univ, Eventually.of_forall fun y => ⟨H.val.sec y, Finset.mem_univ _, H.val.sec_mem y⟩⟩) y trivial x trivial
  rw [Real.norm_eq_abs] at this
  refine this.trans (le_of_eq ?_)
  show ‖(4 * c⁻¹ * c⁻¹) • (x - y)‖ = _
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
lemma CB.gau_cont (H : S.CB c θ l) (hc : 0 < c) : Continuous H.val.gau := by
  have ic : 0 < c⁻¹ := by positivity
  refine (LipschitzWith.of_dist_le_mul (K := ⟨4 * c⁻¹ * c⁻¹, by positivity⟩) fun x y => ?_).continuous
  rw [Real.dist_eq, dist_eq_norm]; exact H.gau_lip hc x y

/-- the center is where the gauge is small -/
lemma CB.gau_box (H : S.CB c θ l) (hc : 0 < c) {η : ℝ} (hη : 0 ≤ η) {x : E2} (hx : x ∈ box l η) : H.val.gau x ≤ 4 * c⁻¹ * c⁻¹ * η := by
  have l0 := H.val.l0
  have ic : 0 < c⁻¹ := by positivity
  set v := H.val.sec x
  have d0 : l * c ≤ det2 (ph l (S.P v)) (ph l (S.P (S.nx v))) := by rw [det_ph]; exact mul_le_mul_of_nonneg_left (H.ar v) l0.le
  have dp : 0 < det2 (ph l (S.P v)) (ph l (S.P (S.nx v))) := lt_of_lt_of_le (by positivity) d0
  show S.lg l v x ≤ _
  unfold lg
  rw [div_le_iff₀ dp]
  have key : ∀ w : S.V, |det2 x (ph l (S.P w))| ≤ 2 * l * η * c⁻¹ := fun w => by
    have e : det2 x (ph l (S.P w)) = x 0 * (S.P w).b - x 1 * (l * (S.P w).a) := rfl
    obtain ⟨a, b, -⟩ := H.bd w
    rw [e]; refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos l0]
    have u1 := mul_le_mul hx.1 b (abs_nonneg _) (by positivity)
    have u2 := mul_le_mul hx.2 (mul_le_mul_of_nonneg_left a l0.le) (by positivity) hη
    linarith
  have s1 := (abs_le.1 (key (S.nx v))).2
  have s2 := (abs_le.1 (key v)).1
  have e : det2 (ph l (S.P v)) x = - det2 x (ph l (S.P v)) := by unfold det2; ring
  rw [e]
  have a5 : 4 * c⁻¹ * c⁻¹ * η * (l * c) ≤ 4 * c⁻¹ * c⁻¹ * η * det2 (ph l (S.P v)) (ph l (S.P (S.nx v))) := by gcongr
  have a6 : 4 * c⁻¹ * c⁻¹ * η * (l * c) = 4 * c⁻¹ * l * η := by field_simp
  linarith
/-- the fan is contained in a box -/
lemma CB.fan_box (H : S.CB c θ l) {x : E2} (hx : H.val.gau x ≤ 1) : x ∈ box l c⁻¹ := by
  have l0 := H.val.l0
  have hv := H.val.sec_mem x
  generalize H.val.sec x = v at hv
  obtain ⟨α, a, β, b, e⟩ := hv
  have g : α + β ≤ 1 := by rwa [H.val.gau_eq ⟨α, a, β, b, e⟩, lg_of H.val e] at hx
  obtain ⟨u1, u2, -⟩ := H.bd v
  obtain ⟨w1, w2, -⟩ := H.bd (S.nx v)
  have two : ∀ s s' : ℝ, |s| ≤ c⁻¹ → |s'| ≤ c⁻¹ → |α * s + β * s'| ≤ c⁻¹ := fun s s' hs hs' => by
    have ic : 0 ≤ c⁻¹ := (abs_nonneg _).trans hs
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg a, abs_of_nonneg b]
    have := mul_le_mul_of_nonneg_left hs a
    have := mul_le_mul_of_nonneg_left hs' b
    nlinarith
  constructor
  · have : x 0 = l * (α * (S.P v).a + β * (S.P (S.nx v)).a) := by
      rw [e]; simp [ph, pt]; ring
    rw [this, abs_mul, abs_of_pos l0]; exact mul_le_mul_of_nonneg_left (two _ _ u1 w1) l0.le
  · have : x 1 = α * (S.P v).b + β * (S.P (S.nx v)).b := by
      rw [e]; simp [ph, pt]
    rw [this]; exact two _ _ u2 w2

/-- the projection of a point of a thin strip to the ray -/
lemma CB.strip_gau (H : S.CB c θ l) (hc : 0 < c) {v : S.V} {x : E2} {W : ℝ} (h1 : |(H.val.F v).y x| ≤ W)
    (hs : 0 ≤ (H.val.F v).s x) : ∃ α ≥ (0:ℝ), |H.val.gau x - α| ≤ 4 * c⁻¹ * c⁻¹ * W ∧ ‖x - α • ph l (S.P v)‖ ≤ W ∧
      (H.val.F v).s x • (H.val.F v).e = α • ph l (S.P v) := by
  have p0 : 0 < ‖ph l (S.P v)‖ := norm_pos_iff.2 (H.val.p0 v)
  have ic : 0 < c⁻¹ := by positivity
  have ee : (H.val.F v).s x • (H.val.F v).e = ((H.val.F v).s x * ‖ph l (S.P v)‖⁻¹) • ph l (S.P v) := by
    show _ • (‖ph l (S.P v)‖⁻¹ • ph l (S.P v)) = _; rw [smul_smul]
  have a0 : 0 ≤ (H.val.F v).s x * ‖ph l (S.P v)‖⁻¹ := by positivity
  have n : ‖x - ((H.val.F v).s x * ‖ph l (S.P v)‖⁻¹) • ph l (S.P v)‖ ≤ W := by
    rw [← ee]; conv_lhs => rw [F_dec H.val v x]
    have : (H.val.F v).s ((H.val.F v).s x • (H.val.F v).e + (H.val.F v).y x • (H.val.F v).n) = (H.val.F v).s x := by rw [← F_dec H.val v x]
    rw [this, add_sub_cancel_left, norm_smul, (H.val.F v).hn, mul_one]; exact h1
  refine ⟨_, a0, ?_, n, ee⟩
  have := H.gau_lip hc x (((H.val.F v).s x * ‖ph l (S.P v)‖⁻¹) • ph l (S.P v))
  rw [H.val.gau_ray v a0] at this
  exact this.trans (by gcongr)
end Star
end Crumple
