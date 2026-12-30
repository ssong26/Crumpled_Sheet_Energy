import Crumple2.Reduce
/-! # A continuous map that is 1-Lipschitz on the cells of a cover, locally finite off a small set, is 1-Lipschitz -/
open Real Set Filter Topology MeasureTheory
noncomputable section
namespace Crumple

variable {F : Type*} [NormedAddCommGroup F]

/-- continuous curve with slope at most `L` at every interior time -/
lemma curve_le {φ : ℝ → F} {L a b : ℝ} (hab : a ≤ b) (hc : ContinuousOn φ (Icc a b))
    (h : ∀ t ∈ Ioo a b, ∀ᶠ s in 𝓝[>] t, ‖φ s - φ t‖ ≤ L * (s - t)) : ‖φ b - φ a‖ ≤ L * (b - a) := by
  rcases hab.eq_or_lt with rfl | hab
  · simp
  have key : ∀ a' ∈ Ioo a b, ‖φ b - φ a'‖ ≤ L * (b - a') := by
    intro a' ha'
    have hc' : ContinuousOn (fun t => ‖φ t - φ a'‖) (Icc a' b) :=
      ((hc.mono (Icc_subset_Icc_left ha'.1.le)).sub continuousOn_const).norm
    have hd : ∀ t : ℝ, HasDerivAt (fun t => L * (t - a')) L t := fun t => by
      simpa using ((hasDerivAt_id t).sub_const a').const_mul L
    refine image_le_of_liminf_slope_right_le_deriv_boundary (B := fun t => L * (t - a')) (B' := fun _ => L)
      hc' (by simp) (fun t _ => (hd t).continuousAt.continuousWithinAt) (fun t _ => (hd t).hasDerivWithinAt)
      (fun t ht r hr => ?_) ⟨ha'.2.le, le_rfl⟩
    have := h t ⟨ha'.1.trans_le ht.1, ht.2⟩
    refine Eventually.frequently ?_
    filter_upwards [this, self_mem_nhdsWithin] with s hs hst
    have hst' : 0 < s - t := sub_pos.2 hst
    rw [slope_def_field, div_lt_iff₀ hst']
    have k := norm_sub_norm_le (φ s - φ a') (φ t - φ a')
    rw [sub_sub_sub_cancel_right] at k
    calc _ ≤ _ := k.trans hs
      _ < _ := mul_lt_mul_of_pos_right hr hst'
  have ca : ContinuousWithinAt φ (Ioo a b) a := (hc a (left_mem_Icc.2 hab.le)).mono Ioo_subset_Icc_self
  haveI : (𝓝[Ioo a b] a).NeBot := left_nhdsWithin_Ioo_neBot hab
  refine le_of_tendsto_of_tendsto (tendsto_const_nhds.sub ca).norm
    (((continuous_const.mul (continuous_const.sub continuous_id)).tendsto a).mono_left nhdsWithin_le_nhds)
    (eventually_nhdsWithin_of_forall key)

/-- finitely many exceptional times are allowed -/
lemma curve_le_finite {φ : ℝ → F} {L : ℝ} (E : Finset ℝ) : ∀ {a b : ℝ}, a ≤ b → ContinuousOn φ (Icc a b) →
    (∀ t ∈ Ioo a b, t ∉ E → ∀ᶠ s in 𝓝[>] t, ‖φ s - φ t‖ ≤ L * (s - t)) → ‖φ b - φ a‖ ≤ L * (b - a) := by
  induction E using Finset.induction_on with
  | empty => intro a b hab hc h; exact curve_le hab hc fun t ht => h t ht (by simp)
  | insert e E _ ih =>
    intro a b hab hc h
    by_cases he : e ∈ Ioo a b
    · have h1 := ih he.1.le (hc.mono (Icc_subset_Icc_right he.2.le)) fun t ht hE =>
        h t ⟨ht.1, ht.2.trans he.2⟩ (by simp [ht.2.ne, hE])
      have h2 := ih he.2.le (hc.mono (Icc_subset_Icc_left he.1.le)) fun t ht hE =>
        h t ⟨he.1.trans ht.1, ht.2⟩ (by simp [ht.1.ne', hE])
      have := norm_add_le (φ b - φ e) (φ e - φ a)
      rw [sub_add_sub_cancel] at this
      linarith
    · exact ih hab hc fun t ht hE => h t ht (by
        simp only [Finset.mem_insert, not_or]; exact ⟨fun k => he (k ▸ ht), hE⟩)

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem lip_of_cover {ι : Type*} {U : G → F} (hU : Continuous U) {N : Set G} {T : ι → Set G} (hT : ∀ i, IsClosed (T i))
    (hl : ∀ i, LipschitzOnWith 1 U (T i)) (cov : ∀ x ∉ N, ∃ I : Finset ι, ∀ᶠ y in 𝓝 x, ∃ i ∈ I, y ∈ T i)
    (hN : ∀ x y : G, ∀ ε > 0, ∃ x' y', dist x' x < ε ∧ dist y' y < ε ∧
      {t : ℝ | t ∈ Ioo 0 1 ∧ x' + t • (y' - x') ∈ N}.Finite) : LipschitzWith 1 U := by
  have seg : ∀ x y : G, {t : ℝ | t ∈ Ioo (0:ℝ) 1 ∧ x + t • (y - x) ∈ N}.Finite → ‖U y - U x‖ ≤ ‖y - x‖ := by
    intro x y hf
    have hp : Continuous fun t : ℝ => x + t • (y - x) := by fun_prop
    have := curve_le_finite (φ := fun t : ℝ => U (x + t • (y - x))) (L := ‖y - x‖) hf.toFinset (zero_le_one (α := ℝ))
      (hU.comp hp).continuousOn (fun t ht hE => by
        have hx : x + t • (y - x) ∉ N := fun k => hE (by rw [Finite.mem_toFinset]; exact ⟨ht, k⟩)
        obtain ⟨I, hI⟩ := cov _ hx
        have h2 : ∀ᶠ z in 𝓝 (x + t • (y - x)), ∀ i ∈ I, z ∈ T i → x + t • (y - x) ∈ T i := by
          rw [Filter.eventually_all_finset]
          intro i _
          by_cases hi : x + t • (y - x) ∈ T i
          · exact Eventually.of_forall fun _ _ => hi
          · filter_upwards [(hT i).isOpen_compl.mem_nhds hi] with z hz hz' using absurd hz' hz
        have h3 := (hp.tendsto t).eventually (hI.and h2)
        filter_upwards [h3.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with s hs hst
        obtain ⟨⟨i, iI, his⟩, k⟩ := hs
        have d := (hl i).dist_le_mul _ his _ (k i iI his)
        rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul, add_sub_add_left_eq_sub, ← sub_smul, norm_smul,
          Real.norm_of_nonneg (sub_pos.2 hst).le, mul_comm] at d
        exact d)
    simpa using this
  refine LipschitzWith.of_dist_le_mul fun y x => ?_
  rw [NNReal.coe_one, one_mul]
  refine le_of_forall_pos_le_add fun ε ε0 => ?_
  obtain ⟨δ1, d1, h1⟩ := Metric.continuous_iff.1 hU x (ε/4) (by linarith)
  obtain ⟨δ2, d2, h2⟩ := Metric.continuous_iff.1 hU y (ε/4) (by linarith)
  obtain ⟨x', y', hx, hy, hf⟩ := hN x y (min (min δ1 δ2) (ε/4)) (by positivity)
  have a1 := h1 x' (hx.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
  have a2 := h2 y' (hy.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
  have a3 := hx.trans_le (min_le_right _ _)
  have a4 := hy.trans_le (min_le_right _ _)
  have a5 := seg x' y' hf
  rw [← dist_eq_norm, ← dist_eq_norm] at a5
  have t1 := dist_triangle4 (U y) (U y') (U x') (U x)
  have t2 := dist_triangle4 y' y x x'
  rw [dist_comm (U y) (U y')] at t1
  rw [dist_comm x x'] at t2
  linarith
end Crumple
#print axioms Crumple.lip_of_cover
