import Crumple2.SurT
/-! # The triangles of a vertex cover a neighbourhood -/
open Real Set Filter Topology MeasureTheory
noncomputable section
namespace Crumple
open Crumple.Star Casc
lemma det2_co (p q : E2) (α β : ℝ) : det2 (α • p + β • q) q = α * det2 p q ∧ det2 p (α • p + β • q) = β * det2 p q := by
  constructor <;> simp [det2] <;> ring
lemma Star.Val.nea2 {S : Star} {θ l : ℝ} (h : S.Val θ l) : ∀ᶠ x in 𝓝 (0:E2), ∃ v, ∃ α ≥ (0:ℝ), ∃ β ≥ (0:ℝ), α + β ≤ 1 ∧ x = α • ph l (S.P v) + β • ph l (S.P (S.nx v)) := by
  have d : ∀ v, 0 < det2 (ph l (S.P v)) (ph l (S.P (S.nx v))) := fun v => by
    have e : det2 (ph l (S.P v)) (ph l (S.P (S.nx v))) = l * ((S.P v).a * (S.P (S.nx v)).b - (S.P v).b * (S.P (S.nx v)).a) := by
      simp [det2, ph, pt]; ring
    rw [e]; exact mul_pos h.l0 (h.ar v)
  have k : ∀ᶠ x in 𝓝 (0:E2), ∀ v, det2 x (ph l (S.P (S.nx v))) < det2 (ph l (S.P v)) (ph l (S.P (S.nx v)))/2 ∧ det2 (ph l (S.P v)) x < det2 (ph l (S.P v)) (ph l (S.P (S.nx v)))/2 := by
    rw [Filter.eventually_all]; intro v
    have c1 : Continuous fun x : E2 => det2 x (ph l (S.P (S.nx v))) := by unfold det2; fun_prop
    have c2 : Continuous fun x : E2 => det2 (ph l (S.P v)) x := by unfold det2; fun_prop
    have D := d v
    refine (c1.continuousAt.eventually_lt continuousAt_const ?_).and (c2.continuousAt.eventually_lt continuousAt_const ?_)
    · simp only [det2, PiLp.zero_apply]; unfold det2 at D; linarith
    · simp only [det2, PiLp.zero_apply]; unfold det2 at D; linarith
  filter_upwards [k] with x hx
  obtain ⟨v, α, a, β, b, rfl⟩ := h.cov x
  have := hx v
  rw [(det2_co _ _ α β).1, (det2_co _ _ α β).2] at this
  have D := d v
  refine ⟨v, α, a, β, b, ?_, rfl⟩
  have h1 : α < 1/2 := by nlinarith [this.1]
  have h2 : β < 1/2 := by nlinarith [this.2]
  linarith
theorem VxE.nb {K : E2 → E3} {T : E2 → E2 → E2 → Prop} {w : E2} (X : VxE K T w) (v0 : X.S.Val X.θ X.l) {ι : Type*} (D : ι → Set E2) (J : Finset ι) (i : X.S.V → ι) (hJ : ∀ v, i v ∈ J)
    (hD : ∀ v, ∀ α β γ : ℝ, 0 ≤ α → 0 ≤ β → 0 ≤ γ → α + β + γ = 1 → α • w + β • X.q v + γ • X.q (X.S.nx v) ∈ D (i v)) : (⋃ j ∈ J, D j) ∈ 𝓝 w := by
  have z0 : X.A.z w = 0 := (congrArg X.A.z X.zinv0).symm.trans (X.A.z_zinv 0)
  have k : ∀ᶠ x in 𝓝 w, ∃ v, ∃ α ≥ (0:ℝ), ∃ β ≥ (0:ℝ), α + β ≤ 1 ∧ X.A.z x = α • ph X.l (X.S.P v) + β • ph X.l (X.S.P (X.S.nx v)) := by
    have := v0.nea2; rw [← z0] at this; exact X.A.z_cont.continuousAt.eventually this
  filter_upwards [k] with x hx
  obtain ⟨v, α, a, β, b, s, e⟩ := hx
  refine mem_iUnion₂.2 ⟨i v, hJ v, ?_⟩
  have : x = (1-α-β) • w + α • X.q v + β • X.q (X.S.nx v) := by
    rw [← X.A.zinv_z x, e]; unfold VxE.q Sim.zinv; rw [X.aw]
    simp only [smul_add, map_add, map_smul]; module
  rw [this]; exact hD v _ _ _ (by linarith) a b (by ring)
end Crumple
