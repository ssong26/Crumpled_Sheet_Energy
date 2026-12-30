import Crumple2.Cone
/-! # Transport of the energy by similarities -/
open Real Set Filter Topology MeasureTheory
open scoped InnerProductSpace ENNReal
noncomputable section
namespace Crumple

/-- a similarity in the plane together with a similarity of the same ratio in space -/
structure Sim where
  t : ℝ
  t0 : 0 < t
  g : E2 ≃ₗᵢ[ℝ] E2
  a : E2
  G : E3 ≃ₗᵢ[ℝ] E3
  b : E3
namespace Sim
variable (𝒮 : Sim)
/-- the unit coordinate of a point -/
def z (x : E2) : E2 := 𝒮.t⁻¹ • 𝒮.g (x - 𝒮.a)
def act (U : E2 → E3) (x : E2) : E3 := 𝒮.b + 𝒮.t • 𝒮.G (U (𝒮.z x))
lemma z_dist (x y : E2) : ‖𝒮.z x - 𝒮.z y‖ = 𝒮.t⁻¹ * ‖x - y‖ := by
  unfold z; rw [← smul_sub, ← map_sub, norm_smul, LinearIsometryEquiv.norm_map, norm_inv, Real.norm_eq_abs, abs_of_pos 𝒮.t0]; congr 2; abel
lemma z_cont : Continuous 𝒮.z := by unfold z; fun_prop
lemma z_deriv (x : E2) : HasFDerivAt 𝒮.z (𝒮.t⁻¹ • (𝒮.g.toContinuousLinearEquiv : E2 →L[ℝ] E2)) x := by
  have h1 : HasFDerivAt (fun x : E2 => x - 𝒮.a) (ContinuousLinearMap.id ℝ E2) x := (hasFDerivAt_id x).sub_const _
  exact (((𝒮.g.toContinuousLinearEquiv : E2 →L[ℝ] E2).hasFDerivAt).comp x h1).const_smul 𝒮.t⁻¹
def zinv (y : E2) : E2 := 𝒮.a + 𝒮.g.symm (𝒮.t • y)
lemma z_zinv (y : E2) : 𝒮.z (𝒮.zinv y) = y := by
  unfold z zinv; rw [add_sub_cancel_left, LinearIsometryEquiv.apply_symm_apply, smul_smul, inv_mul_cancel₀ 𝒮.t0.ne', one_smul]
lemma zinv_z (y : E2) : 𝒮.zinv (𝒮.z y) = y := by
  unfold z zinv; rw [smul_smul, mul_inv_cancel₀ 𝒮.t0.ne', one_smul, LinearIsometryEquiv.symm_apply_apply]; abel
lemma zinv_deriv (y : E2) : HasFDerivAt 𝒮.zinv (𝒮.t • (𝒮.g.symm.toContinuousLinearEquiv : E2 →L[ℝ] E2)) y := by
  have h1 : HasFDerivAt (fun x : E2 => 𝒮.t • x) (𝒮.t • ContinuousLinearMap.id ℝ E2) y := (𝒮.t • ContinuousLinearMap.id ℝ E2).hasFDerivAt
  have h2 := (((𝒮.g.symm.toContinuousLinearEquiv : E2 →L[ℝ] E2).hasFDerivAt).comp y h1).const_add 𝒮.a
  refine h2.congr_fderiv ?_
  ext1 v; simp
lemma act_deriv {U : E2 → E3} {x : E2} {A : E2 →L[ℝ] E3} (h : HasFDerivAt U A (𝒮.z x)) :
    HasFDerivAt (𝒮.act U) ((𝒮.G.toContinuousLinearEquiv : E3 →L[ℝ] E3).comp (A.comp (𝒮.g.toContinuousLinearEquiv : E2 →L[ℝ] E2))) x := by
  have h1 := h.comp x (𝒮.z_deriv x)
  have h2 := ((((𝒮.G.toContinuousLinearEquiv : E3 →L[ℝ] E3).hasFDerivAt).comp x h1).const_smul 𝒮.t).const_add 𝒮.b
  refine h2.congr_fderiv ?_
  ext1 v
  simp [smul_smul, mul_inv_cancel₀ 𝒮.t0.ne']
lemma act_diff {U : E2 → E3} {x : E2} (h : DifferentiableAt ℝ (𝒮.act U) x) : DifferentiableAt ℝ U (𝒮.z x) := by
  have e : U = fun y => 𝒮.t⁻¹ • 𝒮.G.symm (𝒮.act U (𝒮.zinv y) - 𝒮.b) := by
    funext y; unfold act; rw [𝒮.z_zinv, add_sub_cancel_left, map_smul, smul_smul, inv_mul_cancel₀ 𝒮.t0.ne', one_smul, LinearIsometryEquiv.symm_apply_apply]
  have k : DifferentiableAt ℝ (𝒮.act U) (𝒮.zinv (𝒮.z x)) := by rwa [𝒮.zinv_z]
  have k2 := (k.comp (𝒮.z x) (𝒮.zinv_deriv (𝒮.z x)).differentiableAt).sub_const 𝒮.b
  rw [e]
  exact ((𝒮.G.symm.toContinuousLinearEquiv : E3 →L[ℝ] E3).differentiableAt.comp _ k2).const_smul 𝒮.t⁻¹
lemma act_fderiv (U : E2 → E3) (x : E2) : fderiv ℝ (𝒮.act U) x =
    (𝒮.G.toContinuousLinearEquiv : E3 →L[ℝ] E3).comp ((fderiv ℝ U (𝒮.z x)).comp (𝒮.g.toContinuousLinearEquiv : E2 →L[ℝ] E2)) := by
  by_cases h : DifferentiableAt ℝ U (𝒮.z x)
  · exact (𝒮.act_deriv h.hasFDerivAt).fderiv
  · rw [fderiv_zero_of_not_differentiableAt h, fderiv_zero_of_not_differentiableAt fun k => h (𝒮.act_diff k)]
    ext1 v; simp
lemma op_le (A : E2 →L[ℝ] E3) : ‖(𝒮.G.toContinuousLinearEquiv : E3 →L[ℝ] E3).comp (A.comp (𝒮.g.toContinuousLinearEquiv : E2 →L[ℝ] E2))‖ ≤ ‖A‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_
  show ‖𝒮.G (A (𝒮.g v))‖ ≤ _
  rw [LinearIsometryEquiv.norm_map]
  refine (A.le_opNorm _).trans ?_; rw [LinearIsometryEquiv.norm_map]
lemma act_sub (U : E2 → E3) (x y : E2) : ‖fderiv ℝ (𝒮.act U) x - fderiv ℝ (𝒮.act U) y‖ ≤ ‖fderiv ℝ U (𝒮.z x) - fderiv ℝ U (𝒮.z y)‖ := by
  rw [act_fderiv, act_fderiv, ← ContinuousLinearMap.comp_sub, ← ContinuousLinearMap.sub_comp]; exact 𝒮.op_le _

/-- `z` is quasi measure preserving, with Jacobian -/
lemma z_map (A : Set E2) : volume (𝒮.z ⁻¹' A) = ENNReal.ofReal (𝒮.t^2) * volume A := by
  have h1 := measurePreserving_sub_right (volume : Measure E2) 𝒮.a
  have h2 := 𝒮.g.measurePreserving.comp h1
  have t0 := 𝒮.t0
  have e : 𝒮.z ⁻¹' A = (fun x => 𝒮.g (x - 𝒮.a)) ⁻¹' ((fun y : E2 => 𝒮.t⁻¹ • y) ⁻¹' A) := rfl
  rw [e]
  have : volume ((fun x => 𝒮.g (x - 𝒮.a)) ⁻¹' ((fun y : E2 => 𝒮.t⁻¹ • y) ⁻¹' A)) = volume ((fun y : E2 => 𝒮.t⁻¹ • y) ⁻¹' A) :=
    h2.measure_preimage_emb (((MeasurableEquiv.subRight 𝒮.a).trans 𝒮.g.toHomeomorph.toMeasurableEquiv).measurableEmbedding) _
  rw [this, Measure.addHaar_preimage_smul _ (inv_ne_zero t0.ne')]
  rw [show Module.finrank ℝ E2 = 2 by simp, inv_pow, inv_inv, abs_of_pos (by positivity)]
lemma z_ae {P : E2 → Prop} (h : ∀ᵐ y, P y) : ∀ᵐ x, P (𝒮.z x) := by
  rw [ae_iff] at h ⊢
  have := 𝒮.z_map {y | ¬ P y}
  rw [h, mul_zero] at this; exact this
lemma wiso {U : E2 → E3} (hU : WIso U) : WIso (𝒮.act U) := by
  have t0 := 𝒮.t0
  refine ⟨LipschitzWith.of_dist_le_mul fun x y => ?_, ?_⟩
  · have := hU.1.dist_le_mul (𝒮.z x) (𝒮.z y)
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm] at *
    rw [z_dist] at this
    unfold act
    rw [add_sub_add_left_eq_sub, ← smul_sub, ← map_sub, norm_smul, LinearIsometryEquiv.norm_map, Real.norm_eq_abs, abs_of_pos t0]
    calc _ ≤ 𝒮.t * (𝒮.t⁻¹ * ‖x - y‖) := by gcongr
      _ = _ := by rw [← mul_assoc, mul_inv_cancel₀ t0.ne', one_mul]
  · filter_upwards [𝒮.z_ae hU.2] with x hx a b
    rw [act_fderiv]
    show ⟪𝒮.G (fderiv ℝ U (𝒮.z x) (𝒮.g a)), 𝒮.G (fderiv ℝ U (𝒮.z x) (𝒮.g b))⟫_ℝ = _
    rw [LinearIsometryEquiv.inner_map_map, hx, LinearIsometryEquiv.inner_map_map]
lemma eo_act {U : E2 → E3} (hU : LipschitzWith 1 U) (h : ℝ) (x : E2) : eo h (𝒮.act U) x ≤ eo (h/𝒮.t) U (𝒮.z x) := by
  have t0 := 𝒮.t0
  have ft : eo (h/𝒮.t) U (𝒮.z x) ≠ ⊤ := ((eo_le2 hU _).trans_lt ENNReal.ofReal_lt_top).ne
  rw [← ENNReal.ofReal_toReal ft]
  refine eo_le ?_
  filter_upwards [𝒮.z_ae (le_eo (h/𝒮.t) U (𝒮.z x))] with y hy hyx
  refine (𝒮.act_sub U y x).trans ?_
  rw [← toReal_eNorm]; refine ENNReal.toReal_mono ft (hy ?_)
  rw [Metric.mem_closedBall, dist_eq_norm, z_dist]
  rw [Metric.mem_closedBall, dist_eq_norm] at hyx
  rw [div_eq_inv_mul]; gcongr
lemma map_vol : Measure.map 𝒮.z volume = ENNReal.ofReal (𝒮.t^2) • (volume : Measure E2) := by
  ext A hA
  rw [Measure.map_apply 𝒮.z_cont.measurable hA, z_map]; rfl
lemma emb : MeasurableEmbedding 𝒮.z := by
  refine (Homeomorph.toMeasurableEquiv ⟨⟨𝒮.z, 𝒮.zinv, 𝒮.zinv_z, 𝒮.z_zinv⟩, 𝒮.z_cont, ?_⟩).measurableEmbedding
  exact continuous_iff_continuousAt.2 fun y => (𝒮.zinv_deriv y).continuousAt
lemma Eo_act {U : E2 → E3} (hU : LipschitzWith 1 U) (h : ℝ) (A : Set E2) :
    Eo h (𝒮.act U) (𝒮.z ⁻¹' A) ≤ ENNReal.ofReal (𝒮.t^2) * Eo (h/𝒮.t) U A := by
  unfold Eo
  calc _ ≤ ∫⁻ x in 𝒮.z ⁻¹' A, eo (h/𝒮.t) U (𝒮.z x) ^ 2 := lintegral_mono fun x => pow_le_pow_left₀ zero_le (𝒮.eo_act hU h x) 2
    _ = ∫⁻ y in A, eo (h/𝒮.t) U y ^ 2 ∂(Measure.map 𝒮.z volume) := by
        rw [𝒮.emb.restrict_map, 𝒮.emb.lintegral_map]
    _ = _ := by rw [map_vol, Measure.restrict_smul, lintegral_smul_measure]; rfl
end Sim

/-- a map whose local Lipschitz constant is `K` along a segment -/
lemma seg_lip {F : Type*} [NormedAddCommGroup F] {G : E2 → F} {K : ℝ} {x y : E2}
    (H : ∀ z ∈ segment ℝ x y, ∀ᶠ z' in 𝓝 z, ‖G z' - G z‖ ≤ K * ‖z' - z‖) : ‖G y - G x‖ ≤ K * ‖y - x‖ := by
  let γ : ℝ → E2 := fun s => x + s • (y - x)
  have γc : Continuous γ := by fun_prop
  have mem : ∀ s ∈ Icc (0:ℝ) 1, γ s ∈ segment ℝ x y := fun s hs => by
    rw [segment_eq_image']; exact ⟨s, hs, rfl⟩
  have dγ : ∀ s s', ‖γ s' - γ s‖ = |s' - s| * ‖y - x‖ := fun s s' => by
    show ‖x + s' • (y - x) - (x + s • (y - x))‖ = _
    rw [add_sub_add_left_eq_sub, ← sub_smul, norm_smul, Real.norm_eq_abs]
  have cG : ContinuousOn (fun s => G (γ s)) (Icc 0 1) := by
    intro s hs
    refine ContinuousAt.continuousWithinAt ?_
    have : ContinuousAt G (γ s) := by
      rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) (H _ (mem s hs)) ?_
      have : Continuous fun z' => K * ‖z' - γ s‖ := by fun_prop
      simpa using this.tendsto (γ s)
    exact this.comp γc.continuousAt
  let S : Set ℝ := {s | s ∈ Icc (0:ℝ) 1 ∧ ‖G (γ s) - G (γ 0)‖ ≤ K * (s * ‖y - x‖)}
  have Sc : IsClosed (S ∩ Icc 0 1) := by
    have : S ∩ Icc 0 1 = {s | s ∈ Icc (0:ℝ) 1 ∧ ‖G (γ s) - G (γ 0)‖ ≤ K * (s * ‖y - x‖)} := by
      ext s; exact ⟨fun h => h.1, fun h => ⟨h, h.1⟩⟩
    rw [this]
    exact isClosed_Icc.isClosed_le ((cG.sub continuousOn_const).norm) (by fun_prop)
  have key : Icc (0:ℝ) 1 ⊆ S := by
    refine Sc.Icc_subset_of_forall_exists_gt ⟨⟨le_rfl, zero_le_one⟩, by simp⟩ ?_
    rintro s ⟨hs, hs1⟩ t ht
    have ev : ∀ᶠ s' in 𝓝 s, ‖G (γ s') - G (γ s)‖ ≤ K * ‖γ s' - γ s‖ := γc.continuousAt.eventually (H _ (mem s hs.1))
    have ev2 : ∀ᶠ s' in 𝓝[>] s, s' ∈ Ioc s (min t 1) := Ioc_mem_nhdsGT (lt_min ht hs1.2)
    obtain ⟨s', h1, h2⟩ := ((ev.filter_mono nhdsWithin_le_nhds).and ev2).exists
    refine ⟨s', ⟨⟨hs1.1.trans h2.1.le, h2.2.trans (min_le_right _ _)⟩, ?_⟩, h2.1, h2.2.trans (min_le_left _ _)⟩
    rw [dγ, abs_of_pos (sub_pos.2 h2.1)] at h1
    calc _ ≤ ‖G (γ s') - G (γ s)‖ + ‖G (γ s) - G (γ 0)‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ _ := by have := hs.2; linarith
  have := (key ⟨zero_le_one, le_rfl⟩).2
  have e1 : γ 1 = y := by simp [γ]
  have e0 : γ 0 = x := by simp [γ]
  rwa [e1, e0, one_mul] at this
end Crumple
