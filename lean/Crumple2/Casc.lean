import Crumple2.Rows
/-! # The doubling cascade next to a plate, in scaled ("lifted") coordinates

A lifted point `(a, b, X, Y, Z)` stands for the paper point `(l a, t b)` and the space point
`(l a + θ² (t²/l) X, t b + θ² t Y, θ t Z)`. The squared length in space minus the squared length on paper of a
segment is `θ² t²` times the quadratic form `N μ ν` below, `μ = θ²`, `ν = θ² (t/l)²`. -/
open Real Set Filter Topology
noncomputable section
namespace Crumple.Casc

@[ext] structure L5 where
  a : ℝ
  b : ℝ
  X : ℝ
  Y : ℝ
  Z : ℝ

/-- strain of the segment `PQ` -/
def NN (μ ν : ℝ) (P Q : L5) : ℝ :=
  2 * (P.a - Q.a) * (P.X - Q.X) + 2 * (P.b - Q.b) * (P.Y - Q.Y) + (P.Z - Q.Z) ^ 2
    + μ * (P.Y - Q.Y) ^ 2 + ν * (P.X - Q.X) ^ 2

/-- meaning of `NN`: space length squared minus paper length squared -/
lemma NN_meaning (θ l t : ℝ) (hl : l ≠ 0) (P Q : L5) :
    ((l * P.a + θ ^ 2 * (t ^ 2 / l) * P.X) - (l * Q.a + θ ^ 2 * (t ^ 2 / l) * Q.X)) ^ 2
      + ((t * P.b + θ ^ 2 * t * P.Y) - (t * Q.b + θ ^ 2 * t * Q.Y)) ^ 2 + (θ * t * P.Z - θ * t * Q.Z) ^ 2
      - ((l * P.a - l * Q.a) ^ 2 + (t * P.b - t * Q.b) ^ 2)
      = θ ^ 2 * t ^ 2 * NN (θ ^ 2) (θ ^ 2 * (t / l) ^ 2) P Q := by
  unfold NN; field_simp; ring

/-- the next row, in the coordinates of the present one -/
def up (P : L5) : L5 := ⟨23/64 + 5/6 * P.a, P.b / 2, 3/40 * P.X, P.Y / 8, P.Z / 4⟩

lemma NN_up (μ ν : ℝ) (P Q : L5) : NN μ ν (up P) (up Q) = 1/16 * NN (μ/4) (9/100 * ν) P Q := by
  unfold NN up; ring

/-- parameters of a row; at `0` the limit of vanishing fold angle -/
abbrev Par := Fin 9 → ℝ

/-- bulk vertex before the doubling -/
def A1 (h w : ℝ) : L5 := ⟨0, 1, 40/37, -1/2 + h, 5/6 + w⟩
/-- bulk vertex after the doubling -/
def A2 (a h w : ℝ) : L5 := ⟨9/128 + a, 1, 3/37, -1/8 + h, 11/24 + w⟩
/-- the edge vertex -/
def CC (s : Fin 4 → ℝ) : L5 :=
  ⟨-3/16, 5/8 + (54/67 * s 0 - 45/112 * s 1 + 15/28 * s 2 + 15/7 * s 3), 46/111 + (208/201 * s 0 + s 1),
    -1/6 + (40/201 * s 0 + s 2), 5/6 + (s 0 + s 3)⟩

/-- the four equations of a row -/
def e1 (p : Par) (s : Fin 4 → ℝ) : ℝ := NN (p 0) (p 1) (CC s) (A1 (p 2) (p 3))
def e2 (p : Par) (s : Fin 4 → ℝ) : ℝ := NN (p 0) (p 1) (CC s) (A2 (p 4) (p 5) (p 6))
def e3 (p : Par) (s : Fin 4 → ℝ) : ℝ := NN (p 0) (p 1) (CC s) (up (A1 (p 7) (p 8)))
def e4 (p : Par) (s t : Fin 4 → ℝ) : ℝ := NN (p 0) (p 1) (CC s) (up (CC t))

/-- preconditioned fixed point map -/
def GG (z : ((Fin 4 → ℝ) × (Fin 4 → ℝ)) × Par) : Fin 4 → ℝ := 
  let s := z.1.1; let t := z.1.2; let p := z.2
  ![s 0 - (-15745/23618 * e1 p s + 381230/224371 * e2 p s - 532650/224371 * e3 p s + 402/133 * e4 p s t),
    s 1 - (5144/5061 * e1 p s - 3680/5061 * e2 p s - 2176/1687 * e3 p s),
    s 2 - (1360/5061 * e1 p s - 6640/5061 * e2 p s + 768/1687 * e3 p s),
    s 3 - (12463/10122 * e1 p s - 3482/5061 * e2 p s - 768/1687 * e3 p s)]

lemma GG_fix {s t : Fin 4 → ℝ} {p : Par} (h : s = GG ((s, t), p)) :
    e1 p s = 0 ∧ e2 p s = 0 ∧ e3 p s = 0 ∧ e4 p s t = 0 := by
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  have h3 := congrFun h 3
  simp only [GG, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2 h3
  have k1 : e1 p s = 0 := by linarith
  have k2 : e2 p s = 0 := by linarith
  have k3 : e3 p s = 0 := by linarith
  exact ⟨k1, k2, k3, by linarith⟩

lemma GG_contDiff : ContDiff ℝ 1 GG := by
  rw [contDiff_pi]
  intro i
  fin_cases i <;> simp only [GG, e1, e2, e3, e4, NN, CC, A1, A2, up] <;> simp <;> fun_prop

lemma GG_zero : GG 0 = 0 := by
  funext i
  fin_cases i <;> simp [GG, e1, e2, e3, e4, NN, CC, A1, A2, up] <;> norm_num

lemma GG_deriv (z : (Fin 4 → ℝ) × (Fin 4 → ℝ)) : fderiv ℝ GG 0 (z, 0) = ![241/532 * z.2 0, 0, 0, 0] := by
  have hd : HasFDerivAt GG (fderiv ℝ GG 0) 0 := (GG_contDiff.differentiable one_ne_zero _).hasFDerivAt
  have h1 := (hd.hasLineDerivAt (z, 0))
  unfold HasLineDerivAt at h1
  refine h1.unique ?_
  rw [hasDerivAt_pi]
  have key : ∀ (c d : ℝ), HasDerivAt (fun τ : ℝ => τ * c + τ ^ 2 * d) c 0 := fun c d => by
    have := ((hasDerivAt_id (0:ℝ)).mul_const c).add (((hasDerivAt_id (0:ℝ)).pow 2).mul_const d)
    have h2 : HasDerivAt ((fun y : ℝ => y * c) + fun y => y ^ 2 * d) c 0 := by simpa using this
    exact h2
  intro i
  refine (key (![241/532 * z.2 0, 0, 0, 0] i) (GG (z, 0) i - ![241/532 * z.2 0, 0, 0, 0] i)).congr_of_eventuallyEq
    (Eventually.of_forall fun τ => ?_)
  fin_cases i <;> simp [GG, e1, e2, e3, e4, NN, CC, A1, A2, up] <;> ring

/-- Existence of the edge vertices of all rows, for all small row parameters. -/
theorem cascade_edge {r₀ : ℝ} (hr₀ : 0 < r₀) : ∃ β > 0, ∀ p : ℕ → Par, (∀ j, ‖p j‖ ≤ β) →
    ∃ s : ℕ → Fin 4 → ℝ, ∀ j, ‖s j‖ ≤ r₀ ∧ e1 (p j) (s j) = 0 ∧ e2 (p j) (s j) = 0 ∧ e3 (p j) (s j) = 0 ∧
      e4 (p j) (s j) (s (j+1)) = 0 := by
  obtain ⟨β, β0, H⟩ := rows_of_deriv (G := GG) GG_contDiff.contDiffAt GG_zero (k := 241/532) (by norm_num) (by norm_num)
    (fun z => by
      rw [GG_deriv, pi_norm_le_iff_of_nonneg (by positivity)]
      have : |z.2 0| ≤ ‖z‖ := (norm_le_pi_norm z.2 0).trans (norm_snd_le z)
      intro i
      fin_cases i
      · simp; linarith
      all_goals simp) hr₀
  refine ⟨β, β0, fun p hp => ?_⟩
  obtain ⟨s, hs⟩ := H p hp
  exact ⟨s, fun j => ⟨(hs j).1, GG_fix (hs j).2⟩⟩
end Crumple.Casc
#print axioms Crumple.Casc.cascade_edge
