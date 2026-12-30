import Crumple2.LadS
/-! # A direction that is parallel to no rung -/
open Real Set Filter Topology MeasureTheory
noncomputable section
namespace Crumple
lemma w_gen {V : Type} [Finite V] {q q' : V → E2} (q0 : ∀ v, q v ≠ 0) {w : E2} {v0 : V} (h1 : 0 < det2 (q v0) w) (h2 : 0 < det2 w (q' v0)) (h3 : ∀ v ≠ v0, det2 (q v) w < 0 ∨ det2 w (q' v) < 0) :
    ∃ w, (∀ v, det2 (q v) w ≠ 0) ∧ 0 < det2 (q v0) w ∧ 0 < det2 w (q' v0) ∧ ∀ v ≠ v0, det2 (q v) w < 0 ∨ det2 w (q' v) < 0 := by
  have w0 : w ≠ 0 := by rintro rfl; simp [det2] at h1
  have c1 : ∀ p : E2, Tendsto (fun e : ℝ => det2 p (w + e • rot w)) (𝓝 0) (𝓝 (det2 p w)) := fun p => by
    have : Continuous fun e : ℝ => det2 p (w + e • rot w) := by unfold det2; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; fun_prop
    have := this.tendsto 0; simpa using this
  have c2 : ∀ p : E2, Tendsto (fun e : ℝ => det2 (w + e • rot w) p) (𝓝 0) (𝓝 (det2 w p)) := fun p => by
    have : Continuous fun e : ℝ => det2 (w + e • rot w) p := by unfold det2; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; fun_prop
    have := this.tendsto 0; simpa using this
  have n : (𝓝[>] (0:ℝ)) ≤ 𝓝 0 := nhdsWithin_le_nhds
  have a : ∀ v, ∀ᶠ e in 𝓝[>] (0:ℝ), det2 (q v) (w + e • rot w) ≠ 0 := fun v => by
    have ex : ∀ e : ℝ, det2 (q v) (w + e • rot w) = det2 (q v) w + e * det2 (q v) (rot w) := fun e => by simp [det2]; ring
    by_cases h : det2 (q v) w = 0
    · have h' : det2 (q v) (rot w) ≠ 0 := by
        intro h'
        have sw : 0 < w 0^2 + w 1^2 := by
          by_contra c
          have a := sq_nonneg (w 0); have b := sq_nonneg (w 1)
          apply w0; ext i; fin_cases i
          · exact pow_eq_zero_iff two_ne_zero |>.1 (by linarith : w 0^2 = 0)
          · exact pow_eq_zero_iff two_ne_zero |>.1 (by linarith : w 1^2 = 0)
        have e1 : q v 0 * w 1 - q v 1 * w 0 = 0 := h
        have e2 : q v 0 * w 0 + q v 1 * w 1 = 0 := by
          have : q v 0 * w 0 - q v 1 * (-w 1) = 0 := h'
          linarith
        apply q0 v; ext i; fin_cases i
        · exact (mul_eq_zero.1 (show (w 0^2+w 1^2) * q v 0 = 0 by linear_combination w 1*e1 + w 0*e2)).resolve_left sw.ne'
        · exact (mul_eq_zero.1 (show (w 0^2+w 1^2) * q v 1 = 0 by linear_combination -w 0*e1 + w 1*e2)).resolve_left sw.ne'
      filter_upwards [self_mem_nhdsWithin] with e he
      rw [ex, h, zero_add]; exact mul_ne_zero (ne_of_gt he) h'
    · exact n ((c1 (q v)).eventually_ne h)
  have b : ∀ v, ∀ᶠ e in 𝓝[>] (0:ℝ), v ≠ v0 → det2 (q v) (w + e • rot w) < 0 ∨ det2 (w + e • rot w) (q' v) < 0 := fun v => by
    by_cases hv : v = v0
    · exact Eventually.of_forall fun _ h => absurd hv h
    · rcases h3 v hv with h | h
      · filter_upwards [n ((c1 (q v)).eventually_lt_const h)] with e he _ using .inl he
      · filter_upwards [n ((c2 (q' v)).eventually_lt_const h)] with e he _ using .inr he
  have p1 : ∀ᶠ e in 𝓝[>] (0:ℝ), 0 < det2 (q v0) (w + e • rot w) := n ((c1 (q v0)).eventually_const_lt h1)
  have p2 : ∀ᶠ e in 𝓝[>] (0:ℝ), 0 < det2 (w + e • rot w) (q' v0) := n ((c2 (q' v0)).eventually_const_lt h2)
  obtain ⟨e, e1, e2, e3, e4⟩ := ((Filter.eventually_all.2 a).and (p1.and (p2.and (Filter.eventually_all.2 b)))).exists
  exact ⟨_, e1, e2, e3, e4⟩
end Crumple
