import Crumple2.Iter
/-! # Nets from triangles: covering by sectors, coherence of triangles -/
open Real Set Filter Topology MeasureTheory
noncomputable section
namespace Crumple

lemma det2_self (p : E2) : det2 p p = 0 := by unfold det2; ring
/-- a cyclic list of vectors with positive consecutive determinants covers the plane -/
theorem cyc_cov {V : Type*} [Finite V] [Nonempty V] (nx : Equiv.Perm V) (p : V → E2) (d : ∀ v, 0 < det2 (p v) (p (nx v))) (x : E2) :
    ∃ v, 0 ≤ det2 (p v) x ∧ 0 ≤ det2 x (p (nx v)) := by
  let Z : V → Set E2 := fun v => {x | 0 ≤ det2 (p v) x ∧ 0 ≤ det2 x (p (nx v))}
  have cl : ∀ v, IsClosed (Z v) := fun v =>
    by
    have h1 : Continuous fun x : E2 => det2 (p v) x := by fun_prop
    have h2 : Continuous fun x : E2 => det2 x (p (nx v)) := by fun_prop
    exact (isClosed_le continuous_const h1).inter (isClosed_le continuous_const h2)
  have pre : IsPreconnected ({0}ᶜ : Set E2) := (isConnected_compl_singleton_of_one_lt_rank (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) 0).isPreconnected
  obtain ⟨v0⟩ := ‹Nonempty V›
  have pv0 : p v0 ≠ 0 := by intro e; have := d v0; rw [e] at this; simp [det2] at this
  by_cases x0 : x = 0
  · exact ⟨v0, by rw [x0]; simp [det2]⟩
  have loc : ∀ x : E2, x ≠ 0 → (∃ v, x ∈ Z v) → ∀ᶠ y in 𝓝 x, ∃ v, y ∈ Z v := by
    intro x hx hZ
    · obtain ⟨v, h1, h2⟩ := hZ
      have ev : ∀ {f : E2 → ℝ}, Continuous f → 0 < f x → ∀ᶠ y in 𝓝 x, 0 < f y := fun hf h =>
        continuousAt_const.eventually_lt hf.continuousAt h
      have dv := d v
      have dec := det_decomp dv.ne' x
      set a := det2 x (p (nx v)) / det2 (p v) (p (nx v))
      set b := det2 (p v) x / det2 (p v) (p (nx v))
      rcases h1.eq_or_lt with h1 | h1
      · -- on the ray `v`
        have b0 : b = 0 := by show _ / _ = _; rw [← h1, zero_div]
        have a0 : 0 < a := lt_of_le_of_ne (div_nonneg h2 dv.le) fun e => hx (by rw [dec, ← e, b0]; simp)
        rw [b0, zero_smul, add_zero] at dec
        have k1 : 0 < det2 x (p (nx v)) := by have := mul_pos a0 dv; rwa [show a * det2 (p v) (p (nx v)) = det2 x (p (nx v)) from div_mul_cancel₀ _ dv.ne'] at this
        have dv' := d (nx.symm v)
        rw [Equiv.apply_symm_apply] at dv'
        have k2 : 0 < det2 (p (nx.symm v)) x := by
          rw [dec]; have := mul_pos a0 dv'; convert this using 1; simp [det2]; ring
        filter_upwards [ev (f := fun y => det2 y (p (nx v))) (by fun_prop) k1, ev (f := fun y => det2 (p (nx.symm v)) y) (by fun_prop) k2] with y q1 q2
        rcases le_total 0 (det2 (p v) y) with c | c
        · exact ⟨v, c, q1.le⟩
        · refine ⟨nx.symm v, q2.le, ?_⟩
          rw [Equiv.apply_symm_apply]; have : det2 y (p v) = - det2 (p v) y := by simp [det2]; ring
          rw [this]; linarith
      · rcases h2.eq_or_lt with h2 | h2
        · have a0 : a = 0 := by show _ / _ = _; rw [← h2, zero_div]
          have b0 : 0 < b := div_pos h1 dv
          rw [a0, zero_smul, zero_add] at dec
          have dv' := d (nx v)
          have k2 : 0 < det2 x (p (nx (nx v))) := by
            rw [dec]; have := mul_pos b0 dv'; convert this using 1; simp [det2]; ring
          filter_upwards [ev (f := fun y => det2 (p v) y) (by fun_prop) h1, ev (f := fun y => det2 y (p (nx (nx v)))) (by fun_prop) k2] with y q1 q2
          rcases le_total 0 (det2 y (p (nx v))) with c | c
          · exact ⟨v, q1.le, c⟩
          · refine ⟨nx v, ?_, q2.le⟩
            have : det2 (p (nx v)) y = - det2 y (p (nx v)) := by simp [det2]; ring
            rw [this]; linarith
        · filter_upwards [ev (f := fun y => det2 (p v) y) (by fun_prop) h1, ev (f := fun y => det2 y (p (nx v))) (by fun_prop) h2] with y q1 q2
          exact ⟨v, q1.le, q2.le⟩
  have clA : IsClosed (⋃ v, Z v) := isClosed_iUnion_of_finite cl
  have sub := pre.subset_of_closure_inter_subset (u := interior (⋃ v, Z v)) isOpen_interior ⟨p v0, pv0, ?_⟩ ?_
  · exact mem_iUnion.1 (interior_subset (sub x0))
  · rw [mem_interior_iff_mem_nhds]
    filter_upwards [loc (p v0) pv0 ⟨v0, by show 0 ≤ _ ∧ 0 ≤ _; rw [det2_self]; exact ⟨le_rfl, (d v0).le⟩⟩] with y hy using mem_iUnion.2 hy
  · rintro y ⟨hy, y0⟩
    have := (clA.closure_interior_subset : closure (interior (⋃ v, Z v)) ⊆ _) hy
    rw [mem_interior_iff_mem_nhds]
    filter_upwards [loc y y0 (mem_iUnion.1 this)] with y hy using mem_iUnion.2 hy
end Crumple
