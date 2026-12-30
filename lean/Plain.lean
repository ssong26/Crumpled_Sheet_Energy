import Crumple2.Main2
/-! Same theorem with every definition written out: ordinary partial derivatives of the three component functions. -/
open Real Set Filter Topology MeasureTheory
open scoped InnerProductSpace
noncomputable section
namespace Plain
/-- partial derivative of a scalar function: derivative at `t = 0` of `f (x + t e_i)` -/
def pd (i : Fin 2) (f : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  deriv (fun t : ℝ => f (x + t • EuclideanSpace.single i 1)) 0

lemma pd_eq {i} {f : EuclideanSpace ℝ (Fin 2) → ℝ} {x} (h : DifferentiableAt ℝ f x) :
    pd i f x = fderiv ℝ f x (EuclideanSpace.single i 1) := h.lineDeriv_eq_fderiv

lemma comp_fd {u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)} (hu : ContDiff ℝ (⊤:ℕ∞) u) (k) (x) (v) :
    fderiv ℝ (fun y => u y k) x v = (fderiv ℝ u x v) k := by
  have h := (hu.differentiable (by simp) x).hasFDerivAt
  have := ((EuclideanSpace.proj k : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt (x := u x)).comp x h
  exact congrArg (fun L => L v) this.fderiv

lemma dens_plain (h : ℝ) {u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)} (hu : ContDiff ℝ (⊤:ℕ∞) u) (x) :
    Crumple.dens h u x = (∑ i, ∑ j, ((∑ k, pd i (fun y => u y k) x * pd j (fun y => u y k) x) - if i = j then 1 else 0)^2)
      + h^2 * ∑ i, ∑ j, ∑ k, (pd i (pd j (fun y => u y k)) x)^2 := by
  have c : ∀ k, ContDiff ℝ (⊤:ℕ∞) (fun y => u y k) := fun k => (contDiff_euclidean.1 hu) k
  have p1 : ∀ j k y, pd j (fun y => u y k) y = (fderiv ℝ u y (Crumple.ex j)) k := fun j k y => by
    rw [pd_eq ((c k).differentiable (by simp) y), comp_fd hu]; rfl
  have g : ContDiff ℝ (⊤:ℕ∞) (fderiv ℝ u) := hu.fderiv_right (by simp)
  have p2 : ∀ i j k, pd i (pd j (fun y => u y k)) x = (fderiv ℝ (fderiv ℝ u) x (Crumple.ex i) (Crumple.ex j)) k := by
    intro i j k
    rw [funext (p1 j k)]
    have g1 : ContDiff ℝ (⊤:ℕ∞) (fun y => fderiv ℝ u y (Crumple.ex j)) := g.clm_apply contDiff_const
    rw [pd_eq (((contDiff_euclidean.1 g1) k).differentiable (by simp) x), comp_fd g1]
    have := ((g.differentiable (by simp) x).hasFDerivAt.clm_apply (hasFDerivAt_const (Crumple.ex j) x)).fderiv
    rw [this]; simp [Crumple.ex]
  unfold Crumple.dens
  simp only [p1, p2, PiLp.inner_apply, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  congr 2
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [mul_comm]

theorem plain {Ω : Set (EuclideanSpace ℝ (Fin 2))} (hΩ : ∃ R : ℝ, ∀ x ∈ Ω, √(x 0 ^ 2 + x 1 ^ 2) ≤ R) {r ε : ℝ} (hr : 0 < r) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ h : ℝ, 0 < h → h < h₀ →
      ∃ u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3), ContDiff ℝ (⊤:ℕ∞) u ∧
        (∀ x ∈ Ω, √(u x 0 ^ 2 + u x 1 ^ 2 + u x 2 ^ 2) < r) ∧
        IntegrableOn (fun x => (∑ i, ∑ j, ((∑ k, pd i (fun y => u y k) x * pd j (fun y => u y k) x) - if i = j then 1 else 0)^2)
          + h^2 * ∑ i, ∑ j, ∑ k, (pd i (pd j (fun y => u y k)) x)^2) Ω ∧
        ∫ x in Ω, ((∑ i, ∑ j, ((∑ k, pd i (fun y => u y k) x * pd j (fun y => u y k) x) - if i = j then 1 else 0)^2)
          + h^2 * ∑ i, ∑ j, ∑ k, (pd i (pd j (fun y => u y k)) x)^2) ≤ C * h ^ (2 - ε) := by
  have b : Bornology.IsBounded Ω := by
    obtain ⟨R, hR⟩ := hΩ
    refine isBounded_iff_forall_norm_le.2 ⟨R, fun x hx => ?_⟩
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simpa using hR x hx
  obtain ⟨C, C0, h₀, p, H⟩ := Crumple.crumpling_two_minus b hr hε
  refine ⟨C, C0, h₀, p, fun h a1 a2 => ?_⟩
  obtain ⟨u, hu, e1, e2⟩ := H h a1 a2
  refine ⟨u, hu, fun x hx => ?_, ?_, ?_⟩
  · have := e1 x hx
    rw [mem_ball_zero_iff, EuclideanSpace.norm_eq, Fin.sum_univ_three] at this; simpa using this
  · rw [← funext (dens_plain h hu)]; exact Crumple.energy_integrable h hu b
  · rw [← funext (dens_plain h hu)]; exact e2
end Plain
