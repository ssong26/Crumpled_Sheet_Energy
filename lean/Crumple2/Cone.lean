import Crumple2.Star
/-! # The cone map of a star; the statement of the iteration for the exponent `1` (sharp folds) -/
open Real Set Filter Topology MeasureTheory
open scoped InnerProductSpace ENNReal
noncomputable section
namespace Crumple
namespace Star
variable {S : Star} {θ l : ℝ} (h : S.Val θ l)

lemma nx_ne (h : S.Val θ l) (v : S.V) : S.nx v ≠ v := by
  intro e; have := h.ar v; rw [e] at this; linarith [this, mul_comm (S.P v).a (S.P v).b]
lemma pv_nx (v : S.V) : S.pv (S.nx v) = v := by simp [pv]
lemma nx_pv (v : S.V) : S.nx (S.pv v) = v := by simp [pv]

lemma det_ph (l : ℝ) (P Q : Casc.L5) : det2 (ph l P) (ph l Q) = l * (P.a * Q.b - P.b * Q.a) := by simp [det2, ph, pt]; ring
include h in
lemma det_pos (v : S.V) : 0 < det2 (ph l (S.P v)) (ph l (S.P (S.nx v))) := by rw [det_ph]; exact mul_pos h.l0 (h.ar v)

lemma det2_lin (p q : E2) (α β : ℝ) : det2 p (α • p + β • q) = β * det2 p q ∧ det2 (α • p + β • q) q = α * det2 p q := by
  constructor <;> simp [det2] <;> ring
include h in
lemma sec_iff (v : S.V) (x : E2) : x ∈ S.Sec l v ↔ 0 ≤ det2 (ph l (S.P v)) x ∧ 0 ≤ det2 x (ph l (S.P (S.nx v))) := by
  have d := det_pos h v
  constructor
  · rintro ⟨α, a, β, b, rfl⟩
    obtain ⟨e1, e2⟩ := det2_lin (ph l (S.P v)) (ph l (S.P (S.nx v))) α β
    rw [e1, e2]; exact ⟨mul_nonneg b d.le, mul_nonneg a d.le⟩
  · rintro ⟨a, b⟩
    exact ⟨_, div_nonneg b d.le, _, div_nonneg a d.le, det_decomp d.ne' x⟩
@[fun_prop] lemma det2_cont {X : Type*} [TopologicalSpace X] {f g : X → E2} (hf : Continuous f) (hg : Continuous g) : Continuous fun x => det2 (f x) (g x) := by
  unfold det2; fun_prop
include h in
lemma sec_closed (v : S.V) : IsClosed (S.Sec l v) := by
  have : S.Sec l v = {x | 0 ≤ det2 (ph l (S.P v)) x} ∩ {x | 0 ≤ det2 x (ph l (S.P (S.nx v)))} := by ext x; exact sec_iff h v x
  rw [this]; exact (isClosed_le continuous_const (by fun_prop)).inter (isClosed_le continuous_const (by fun_prop))

/-- the isometries of two sectors agree on the common part -/
lemma Val.agree {v v' : S.V} {x : E2} (hx : x ∈ S.Sec l v) (hx' : x ∈ S.Sec l v') : h.L v x = h.L v' x := by
  obtain ⟨α, a, β, b, e⟩ := hx
  obtain ⟨α', a', β', b', e'⟩ := hx'
  have k := h.one v v' α a β b α' a' β' b' (e.symm.trans e')
  have k' := congrArg (Finsupp.linearCombination ℝ fun v => Casc.sp θ l (S.P v)) k
  simp only [map_add, Finsupp.linearCombination_single] at k'
  conv_lhs => rw [e, map_add, map_smul, map_smul, h.L1, h.L2]
  conv_rhs => rw [e', map_add, map_smul, map_smul, h.L1, h.L2]
  exact k'
def Val.sec (x : E2) : S.V := (h.cov x).choose
lemma Val.sec_mem (x : E2) : x ∈ S.Sec l (h.sec x) := (h.cov x).choose_spec
/-- the cone -/
def Val.cone (x : E2) : E3 := h.L (h.sec x) x
lemma Val.cone_eq {v : S.V} {x : E2} (hx : x ∈ S.Sec l v) : h.cone x = h.L v x := h.agree (h.sec_mem x) hx
lemma Val.cone_lip : LipschitzWith 1 h.cone := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  have := lipOn_of_cover (U := h.cone) (S := univ) convex_univ (ContinuousLinearMap.id ℝ E2) (T := S.Sec l) (sec_closed h)
    (fun v x hx y hy => by rw [h.cone_eq hx, h.cone_eq hy, ← map_sub, (h.L v).norm_map]; exact le_rfl)
    (fun x _ => ⟨Finset.univ, Eventually.of_forall fun y => ⟨h.sec y, Finset.mem_univ _, h.sec_mem y⟩⟩) y trivial x trivial
  rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul]; exact this

/-- a point off the center and off the real rays: all sectors there have the same isometry -/
lemma Val.same (hf : ∀ v, ¬ S.real v → h.L v = h.L (S.pv v)) {x : E2}
    (hx : ∀ v, S.real v → ∀ α ≥ (0:ℝ), x ≠ α • ph l (S.P v)) (h0 : x ≠ 0) {v v' : S.V} (a : x ∈ S.Sec l v) (a' : x ∈ S.Sec l v') : h.L v = h.L v' := by
  obtain ⟨α, a, β, b, e⟩ := a
  obtain ⟨α', a', β', b', e'⟩ := a'
  have k := h.one v v' α a β b α' a' β' b' (e.symm.trans e')
  have n := nx_ne h v
  have n' := nx_ne h v'
  have ev : ∀ w, (if v = w then α else 0) + (if S.nx v = w then β else 0) = (if v' = w then α' else 0) + (if S.nx v' = w then β' else 0) := fun w => by
    have := DFunLike.congr_fun k w
    simpa [Finsupp.single_apply, @eq_comm _ w] using this
  -- the case of a point on the ray `w`
  have ray : ∀ w, (∃ γ ≥ (0:ℝ), x = γ • ph l (S.P w)) → h.L w = h.L (S.pv w) := fun w ⟨γ, g, e⟩ => hf w fun r => hx w r γ g e
  by_cases hα : α = 0
  · have hβ : β ≠ 0 := by rintro rfl; exact h0 (by rw [e, hα]; simp)
    have r := ray (S.nx v) ⟨β, b, by rw [e, hα]; simp⟩
    rw [pv_nx] at r
    have h1 := ev (S.nx v)
    rw [ite_eq_right n.symm, ite_eq_left rfl, zero_add] at h1
    by_cases c1 : v' = S.nx v
    · rw [c1, r]
    · by_cases c2 : S.nx v' = S.nx v
      · rw [S.nx.injective c2]
      · rw [ite_eq_right c1, ite_eq_right c2, add_zero] at h1; exact absurd h1 hβ
  · by_cases hβ : β = 0
    · have r := ray v ⟨α, a, by rw [e, hβ]; simp⟩
      have h1 := ev v
      rw [ite_eq_left rfl, ite_eq_right n, add_zero] at h1
      by_cases c1 : v' = v
      · rw [c1]
      · by_cases c2 : S.nx v' = v
        · rw [r, ← c2, pv_nx]
        · rw [ite_eq_right c1, ite_eq_right c2, add_zero] at h1; exact absurd h1 hα
    · have h1 := ev v
      have h2 := ev (S.nx v)
      rw [ite_eq_left rfl, ite_eq_right n, add_zero] at h1
      rw [ite_eq_right n.symm, ite_eq_left rfl, zero_add] at h2
      by_cases c1 : v' = v
      · rw [c1]
      · exfalso
        rw [ite_eq_right c1, zero_add] at h1
        have c2 : S.nx v' = v := by by_contra c; rw [ite_eq_right c] at h1; exact hα h1
        rw [c2] at h2
        rw [ite_eq_right (show v ≠ S.nx v from n.symm), add_zero] at h2
        have c3 : v' = S.nx v := by by_contra c; rw [ite_eq_right c] at h2; exact hβ h2
        have p := h.ar v; have p' := h.ar v'
        rw [c2, c3] at p'; linarith

/-- on a connected set without real rays the cone is one linear isometry -/
lemma Val.const (hf : ∀ v, ¬ S.real v → h.L v = h.L (S.pv v)) {B : Set E2} (hB : IsPreconnected B)
    (hx : ∀ x ∈ B, ∀ v, S.real v → ∀ α ≥ (0:ℝ), x ≠ α • ph l (S.P v)) (h0 : (0:E2) ∉ B) :
    ∀ x ∈ B, ∀ y ∈ B, ∀ v v', x ∈ S.Sec l v → y ∈ S.Sec l v' → h.L v = h.L v' := by
  intro x hxB y hyB
  refine hB.induction₂ (fun x y => ∀ v v', x ∈ S.Sec l v → y ∈ S.Sec l v' → h.L v = h.L v') ?_ ?_ ?_ hxB hyB
  · intro x hxB
    have : ∀ᶠ y in 𝓝 x, ∀ v, y ∈ S.Sec l v → x ∈ S.Sec l v := by
      rw [Filter.eventually_all]; intro v
      by_cases c : x ∈ S.Sec l v
      · exact Eventually.of_forall fun _ _ => c
      · filter_upwards [(sec_closed h v).isOpen_compl.mem_nhds c] with y hy hy' using absurd hy' hy
    filter_upwards [nhdsWithin_le_nhds this] with y hy v v' a a'
    exact h.same hf (hx x hxB) (fun e => h0 (e ▸ hxB)) a (hy v' a')
  · intro x y z hx hy hz h1 h2 v v' a a'
    exact (h1 v (h.sec y) a (h.sec_mem y)).trans (h2 _ v' (h.sec_mem y) a')
  · intro x y hx hy h1 v v' a a'
    exact (h1 v' v a' a).symm

/-! ## bounds in a class -/
lemma nle3 (a b c : ℝ) : ‖(!₂[a, b, c] : E3)‖ ≤ |a| + |b| + |c| := by
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp [sq_abs]
  nlinarith [abs_nonneg a, abs_nonneg b, abs_nonneg c, mul_nonneg (abs_nonneg a) (abs_nonneg b), mul_nonneg (abs_nonneg a) (abs_nonneg c),
    mul_nonneg (abs_nonneg b) (abs_nonneg c), sq_abs a, sq_abs b, sq_abs c]
lemma nle2 (x : E2) : ‖x‖ ≤ |x 0| + |x 1| := by
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [sq_abs]
  nlinarith [abs_nonneg (x 0), abs_nonneg (x 1), mul_nonneg (abs_nonneg (x 0)) (abs_nonneg (x 1)), sq_abs (x 0), sq_abs (x 1)]
lemma det_le (p q : E2) : |det2 p q| ≤ ‖p‖ * ‖q‖ := by
  have : det2 p q = - ⟪p, rot q⟫_ℝ := by rw [inner2]; simp [det2, rot, pt]; ring
  rw [this, abs_neg]; refine (abs_real_inner_le_norm _ _).trans ?_; rw [rot_norm]

variable {c : ℝ}
lemma CB.J_le (H : S.CB c θ l) (hc : 0 < c) (v : S.V) : ‖Casc.sp θ l (S.P v) - Jm (ph l (S.P v))‖ ≤ 3 * c⁻¹ * θ := by
  have e : Casc.sp θ l (S.P v) - Jm (ph l (S.P v)) = !₂[θ^2/l * (S.P v).X, θ^2 * (S.P v).Y, θ * (S.P v).Z] := by
    show Casc.sp θ l (S.P v) - (!₂[(ph l (S.P v)) 0, (ph l (S.P v)) 1, 0] : E3) = _
    ext i; fin_cases i <;> simp [Casc.sp, ph, pt]
  have t0 := H.val.θ0; have t1 := H.θ1; have l1 := H.l1; have l0 := H.val.l0
  obtain ⟨-, -, a, b, d⟩ := H.bd v
  rw [e]; refine (nle3 _ _ _).trans ?_
  rw [abs_mul, abs_mul, abs_mul, abs_of_pos (show 0 < θ^2/l by positivity), abs_of_pos (show 0 < θ^2 by positivity), abs_of_pos t0]
  have s1 : θ^2 ≤ θ := by nlinarith
  have s2 : θ^2/l ≤ θ := (div_le_self (by positivity) l1).trans s1
  have ic : 0 < c⁻¹ := by positivity
  have := mul_le_mul s2 a (abs_nonneg _) t0.le
  have := mul_le_mul s1 b (abs_nonneg _) t0.le
  have := mul_le_mul_of_nonneg_left d t0.le
  linarith
lemma CB.ph_le (H : S.CB c θ l) (hc : 0 < c) (v : S.V) : ‖ph l (S.P v)‖ ≤ 2 * c⁻¹ * l := by
  obtain ⟨a, b, -⟩ := H.bd v
  refine (nle2 _).trans ?_
  show |l * (S.P v).a| + |(S.P v).b| ≤ _
  rw [abs_mul, abs_of_pos H.val.l0]
  have := mul_le_mul_of_nonneg_left a H.val.l0.le
  have ic : 0 < c⁻¹ := by positivity
  have := le_mul_of_one_le_right ic.le H.l1
  linarith
/-- every sector isometry is within `C θ` of the reference embedding -/
lemma CB.L_le (H : S.CB c θ l) (hc : 0 < c) (v : S.V) : ‖(H.val.L v).toContinuousLinearMap - Jm.toContinuousLinearMap‖ ≤ 12 * c⁻¹ * c⁻¹ * c⁻¹ * θ := by
  have l0 := H.val.l0; have t0 := H.val.θ0
  have ic : 0 < c⁻¹ := by positivity
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
  set p := ph l (S.P v) with hp
  set q := ph l (S.P (S.nx v)) with hq
  have d0 : l * c ≤ det2 p q := by rw [hp, hq, det_ph]; exact mul_le_mul_of_nonneg_left (H.ar v) l0.le
  have dp : 0 < det2 p q := lt_of_lt_of_le (by positivity) d0
  have dd := det_decomp dp.ne' x
  set α := det2 x q / det2 p q with hα
  set β := det2 p x / det2 p q with hβ
  have co : ∀ t : ℝ, |t| ≤ 2 * c⁻¹ * l * ‖x‖ → |t / det2 p q| ≤ 2 * c⁻¹ * c⁻¹ * ‖x‖ := fun t ht => by
    rw [abs_div, abs_of_pos dp, div_le_iff₀ dp]
    refine ht.trans ?_
    have := mul_le_mul_of_nonneg_left d0 (show 0 ≤ 2 * c⁻¹ * c⁻¹ * ‖x‖ by positivity)
    refine le_trans (le_of_eq ?_) this
    field_simp
  have a1 : |α| ≤ 2 * c⁻¹ * c⁻¹ * ‖x‖ := co _ ((det_le _ _).trans (by
    rw [mul_comm]; exact mul_le_mul_of_nonneg_right (H.ph_le hc _) (norm_nonneg _)))
  have b1 : |β| ≤ 2 * c⁻¹ * c⁻¹ * ‖x‖ := co _ ((det_le _ _).trans (mul_le_mul_of_nonneg_right (H.ph_le hc _) (norm_nonneg _)))
  have e : ((H.val.L v).toContinuousLinearMap - Jm.toContinuousLinearMap) x = α • (Casc.sp θ l (S.P v) - Jm p) + β • (Casc.sp θ l (S.P (S.nx v)) - Jm q) := by
    show H.val.L v x - Jm x = _
    conv_lhs => rw [dd]
    rw [map_add, map_add, map_smul, map_smul, map_smul, map_smul, H.val.L1, H.val.L2]; module
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
  have := mul_le_mul a1 (H.J_le hc v) (norm_nonneg _) (by positivity)
  have := mul_le_mul b1 (H.J_le hc (S.nx v)) (norm_nonneg _) (by positivity)
  nlinarith

lemma mem_ray_strip (h : S.Val θ l) (v : S.V) {x t : E2} {r : ℝ} (hr : ‖t - x‖ ≤ r) {α : ℝ} (e : t = α • ph l (S.P v)) : |(h.F v).y x| ≤ r := by
  have : (h.F v).y t = 0 := by
    rw [e]; unfold Fold.y Fold.n
    show ⟪α • ph l (S.P v) - 0, rot (‖ph l (S.P v)‖⁻¹ • ph l (S.P v))⟫_ℝ = 0
    rw [inner2]; simp [rot, pt]; ring
  have k := y_lip (h.F v) x t
  rw [this, zero_sub, abs_neg] at k; exact k.trans hr

lemma ae_ne (x0 : E2) : ∀ᵐ x : E2, x ≠ x0 := by
  rw [ae_iff]; simp
/-- off the real rays the cone is differentiable with isometric derivative -/
lemma CB.cone_deriv (H : S.CB c θ l) {x : E2} (h0 : x ≠ 0) (hx : ∀ v, S.real v → ∀ α ≥ (0:ℝ), x ≠ α • ph l (S.P v)) :
    HasFDerivAt H.val.cone (H.val.L (H.val.sec x)).toContinuousLinearMap x := by
  have h := H.val
  have ev : ∀ᶠ y in 𝓝 x, ∀ v, y ∈ S.Sec l v → x ∈ S.Sec l v := by
    rw [Filter.eventually_all]; intro v
    by_cases c : x ∈ S.Sec l v
    · exact Eventually.of_forall fun _ _ => c
    · filter_upwards [(sec_closed h v).isOpen_compl.mem_nhds c] with y hy hy' using absurd hy' hy
  refine ((H.val.L (H.val.sec x)).toContinuousLinearMap.hasFDerivAt).congr_of_eventuallyEq ?_
  filter_upwards [ev] with y hy
  show H.val.L (H.val.sec y) y = _
  rw [H.val.same H.flat hx h0 (hy _ (H.val.sec_mem y)) (H.val.sec_mem x)]; rfl
lemma CB.ae_off (H : S.CB c θ l) : ∀ᵐ x : E2, x ≠ 0 ∧ ∀ v, S.real v → ∀ α ≥ (0:ℝ), x ≠ α • ph l (S.P v) := by
  have : ∀ᵐ x : E2, ∀ v, (H.val.F v).y x ≠ 0 := by rw [ae_all_iff]; exact fun v => ae_y _
  filter_upwards [this, ae_ne 0] with x hx h0
  refine ⟨h0, fun v _ α _ e => hx v ?_⟩
  have := mem_ray_strip H.val v (x := x) (t := x) (r := 0) (by simp) e
  exact abs_eq_zero.1 (le_antisymm this (abs_nonneg _))
lemma CB.cone_wiso (H : S.CB c θ l) : WIso H.val.cone :=
  WIso.of H.val.cone_lip (by
    filter_upwards [H.ae_off] with x hx v
    rw [(H.cone_deriv hx.1 hx.2).fderiv]; exact (H.val.L _).norm_map v)
lemma box_meas (l r : ℝ) : MeasurableSet (box l r) := by
  have c0 : Continuous fun z : E2 => z 0 := by fun_prop
  have c1 : Continuous fun z : E2 => z 1 := by fun_prop
  exact ((isClosed_le c0.abs continuous_const).inter (isClosed_le c1.abs continuous_const)).measurableSet

/-- energy of the cone -/
lemma Cls.cone_energy (H : S.Cls c θ l) (hc : 0 < c) {h : ℝ} (hh : 0 < h) :
    Eo h H.val.cone (box l 1) ≤ ENNReal.ofReal (c⁻¹ * ((24 * c⁻¹ * c⁻¹ * c⁻¹)^2 * 8) * θ^2 * l * h) := by
  have l0 := H.val.l0; have t0 := H.val.θ0
  have ic : 0 < c⁻¹ := by positivity
  set K := 24 * c⁻¹ * c⁻¹ * c⁻¹ with hK
  let N : Set E2 := {x | ¬ (x ≠ 0 ∧ ∀ v, S.real v → ∀ α ≥ (0:ℝ), x ≠ α • ph l (S.P v))}
  have N0 : volume N = 0 := H.ae_off
  let Z : Set E2 := (⋃ v, (H.val.F v).strip (2*l) h)
  have Zm : MeasurableSet Z := MeasurableSet.iUnion fun v => Fold.strip_meas _ _ _
  have sub : box l 1 ⊆ (⋃ v, (H.val.F v).strip (2*l) h) ∪ ({x | x ∉ Z ∧ x ∈ box l 1}) := by
    intro x hx
    by_cases a : x ∈ Z
    · exact Or.inl a
    · exact Or.inr ⟨a, hx⟩
  have z : Eo h H.val.cone {x | x ∉ Z ∧ x ∈ box l 1} = 0 := by
    refine Eo_zero (Zm.compl.inter (box_meas l 1)) fun x hx => le_antisymm ?_ zero_le
    rw [← ENNReal.ofReal_zero]
    -- the ball around `x` does not meet a real ray
    have off : ∀ t ∈ Metric.closedBall x h, ∀ v, ∀ α ≥ (0:ℝ), t ≠ α • ph l (S.P v) := by
      intro t ht v α _ e
      refine hx.1 (mem_iUnion.2 ⟨v, ?_, mem_ray_strip H.val v (by rw [← dist_eq_norm]; exact ht) e⟩)
      have : |(H.val.F v).s x| ≤ ‖x‖ := by
        have := abs_real_inner_le_norm (x - (H.val.F v).x0) (H.val.F v).e
        rw [(H.val.F v).he, mul_one] at this
        have e0 : x - (H.val.F v).x0 = x := sub_zero x
        rw [e0] at this; unfold Fold.s; rw [e0]; exact this
      refine this.trans ((nle2 x).trans ?_)
      have a := hx.2.1; have b := hx.2.2; have := H.l1
      linarith
    obtain ⟨v0, -⟩ := H.ex
    have z0 : (0:E2) ∉ Metric.closedBall x h := fun k => off 0 k v0 0 le_rfl (by simp)
    refine eo_le (Eventually.of_forall fun t ht => ?_)
    have hx' : x ∈ Metric.closedBall x h := Metric.mem_closedBall_self hh.le
    have nz : ∀ t ∈ Metric.closedBall x h, t ≠ 0 := fun t ht e => z0 (e ▸ ht)
    rw [(H.cone_deriv (nz t ht) fun v _ => off t ht v).fderiv, (H.cone_deriv (nz x hx') fun v _ => off x hx' v).fderiv,
      H.val.const H.flat (convex_closedBall x h).isPreconnected (fun y hy v _ => off y hy v) z0 t ht x hx' _ _ (H.val.sec_mem t) (H.val.sec_mem x), sub_self, norm_zero]
  refine (Eo_mono sub).trans ((Eo_union _ _ _ _).trans ?_)
  rw [z, add_zero]
  refine (Eo_iUnion _ _ _).trans ?_
  rw [tsum_fintype]
  have each : ∀ v, Eo h H.val.cone ((H.val.F v).strip (2*l) h) ≤ ENNReal.ofReal ((K * θ)^2 * (8 * l * h)) := by
    intro v
    have : Eo h H.val.cone ((H.val.F v).strip (2*l) h) = Eo h H.val.cone ((H.val.F v).strip (2*l) h \ toMeasurable volume N) :=
      (setLIntegral_congr (sdiff_null_ae_eq_self (by rw [measure_toMeasurable, N0]))).symm
    rw [this]
    refine (Eo_const (m := K * θ) ((Fold.strip_meas _ _ _).diff (measurableSet_toMeasurable _ _)) fun x hx => eo_le ?_).trans ?_
    · filter_upwards [H.ae_off] with t ht _
      have hx' : x ≠ 0 ∧ ∀ v, S.real v → ∀ α ≥ (0:ℝ), x ≠ α • ph l (S.P v) := by
        by_contra k; exact hx.2 (subset_toMeasurable _ _ k)
      rw [(H.cone_deriv ht.1 ht.2).fderiv, (H.cone_deriv hx'.1 hx'.2).fderiv]
      have a := H.L_le hc (H.val.sec t)
      have b := H.L_le hc (H.val.sec x)
      rw [← sub_sub_sub_cancel_right _ _ Jm.toContinuousLinearMap]
      refine (norm_sub_le _ _).trans ?_
      rw [hK]; linarith
    · refine (mul_le_mul_right (measure_mono sdiff_subset) _).trans ?_
      rw [Fold.strip_vol, ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal (le_of_eq ?_); ring
  refine (Finset.sum_le_card_nsmul _ _ _ fun v _ => each v).trans ?_
  rw [nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have := mul_le_mul_of_nonneg_right H.card (show 0 ≤ (K * θ)^2 * (8 * l * h) by positivity)
  refine le_trans this (le_of_eq ?_); ring

/-- the statement holds with exponent `1` (sharp folds) -/
theorem _root_.Crumple.good_one (M : ℝ) : Good M 1 := by
  refine ⟨0, le_rfl, zero_lt_one, fun c hc => ?_⟩
  have ic : 0 < c⁻¹ := by positivity
  refine ⟨c⁻¹ * ((24 * c⁻¹ * c⁻¹ * c⁻¹)^2 * 8) + 12 * c⁻¹ * c⁻¹ * c⁻¹, by positivity, 0, le_rfl, Or.inl ⟨rfl, le_rfl⟩, by norm_num, fun θ l S H h hh h1 => ?_⟩
  have t0 := H.val.θ0; have l0 := H.val.l0
  refine ⟨H.val.cone, H.cone_wiso, ?_, ?_, ?_⟩
  · intro v x hx _
    have d := det_pos H.val v
    have e1 : H.val.cone x = H.val.L v x := H.val.cone_eq hx
    rw [e1]
    obtain ⟨α, a, β, b, ex⟩ := hx
    have yv : ∀ w, (H.val.F w).y x = ‖ph l (S.P w)‖⁻¹ * det2 (ph l (S.P w)) x := fun w => by
      show ⟪x - 0, rot (‖ph l (S.P w)‖⁻¹ • ph l (S.P w))⟫_ℝ = _
      rw [inner2]; simp [rot, pt, det2]; ring
    have z0 : ∀ L : E2 →ₗᵢ[ℝ] E3, (0:E3) + L (x - 0) = L x := fun L => by rw [sub_zero, zero_add]
    refine ⟨fun _ _ => ?_, fun _ _ => ?_, fun _ _ => rfl⟩
    · rw [zero_mul, zero_mul, Fold.BE_zero, Fold.corner_p]
      · exact (z0 _).symm
      · rw [yv, ex, (det2_lin _ _ _ _).1]; positivity
    · rw [zero_mul, zero_mul, Fold.BE_zero, Fold.corner_m]
      · refine Eq.trans ?_ (z0 _).symm; show _ = H.val.L (S.pv (S.nx v)) x; rw [pv_nx]
      · rw [yv, ex]
        have : det2 (ph l (S.P (S.nx v))) (α • ph l (S.P v) + β • ph l (S.P (S.nx v))) = - (α * det2 (ph l (S.P v)) (ph l (S.P (S.nx v)))) := by
          simp [det2]; ring
        rw [this]
        have : 0 ≤ ‖ph l (S.P (S.nx v))‖⁻¹ * (α * det2 (ph l (S.P v)) (ph l (S.P (S.nx v)))) := by positivity
        linarith
  · filter_upwards [H.ae_off] with x hx
    rw [(H.cone_deriv hx.1 hx.2).fderiv]
    refine (H.L_le hc _).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ t0.le
    have : 0 ≤ c⁻¹ * ((24 * c⁻¹ * c⁻¹ * c⁻¹)^2 * 8) := by positivity
    linarith
  · refine (H.cone_energy hc hh).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [rpow_one]; gcongr
    have : 0 ≤ 12 * c⁻¹ * c⁻¹ * c⁻¹ := by positivity
    linarith
end Star
end Crumple
#print axioms Crumple.good_one
