import Crumple.Energy
/-! # Infinite systems of equations, one per row, coupling neighbouring rows -/
open Real Set Filter Topology
noncomputable section
namespace Crumple.Casc

theorem rows_solution {E : Type*} [NormedAddCommGroup E] [CompleteSpace E] {Φ : ℕ → E → E → E} {r q : ℝ}
    (q0 : 0 ≤ q) (q1 : q < 1) (hr : 0 ≤ r) (h0 : ∀ j, ‖Φ j 0 0‖ ≤ (1 - q) * r)
    (hL : ∀ j s t s' t', ‖s‖ ≤ r → ‖t‖ ≤ r → ‖s'‖ ≤ r → ‖t'‖ ≤ r →
      ‖Φ j s t - Φ j s' t'‖ ≤ q * max ‖s - s'‖ ‖t - t'‖) :
    ∃ s : ℕ → E, ∀ j, ‖s j‖ ≤ r ∧ s j = Φ j (s j) (s (j+1)) := by
  let x : ℕ → ℕ → E := fun n => Nat.rec (fun _ => 0) (fun _ y j => Φ j (y j) (y (j+1))) n
  have x0 : ∀ j, x 0 j = 0 := fun j => rfl
  have xs : ∀ n j, x (n+1) j = Φ j (x n j) (x n (j+1)) := fun n j => rfl
  have hb : ∀ n j, ‖x n j‖ ≤ r := by
    intro n; induction n with
    | zero => intro j; rw [x0, norm_zero]; exact hr
    | succ n ih =>
      intro j
      have a := hL j (x n j) (x n (j+1)) 0 0 (ih j) (ih _) (by simpa) (by simpa)
      rw [sub_zero, sub_zero] at a
      have b : max ‖x n j‖ ‖x n (j+1)‖ ≤ r := max_le (ih j) (ih _)
      have c := norm_add_le (Φ j (x n j) (x n (j+1)) - Φ j 0 0) (Φ j 0 0)
      rw [sub_add_cancel] at c
      rw [xs]
      nlinarith [h0 j, mul_le_mul_of_nonneg_left b q0]
  have hd : ∀ n j, dist (x n j) (x (n+1) j) ≤ r * q ^ n := by
    intro n; induction n with
    | zero => intro j; rw [x0, dist_zero_left, pow_zero, mul_one]; exact hb 1 j
    | succ n ih =>
      intro j
      have a := hL j (x n j) (x n (j+1)) (x (n+1) j) (x (n+1) (j+1)) (hb n j) (hb n (j+1)) (hb (n+1) j) (hb (n+1) (j+1))
      rw [xs (n+1) j, xs n j, dist_eq_norm]
      refine a.trans ?_
      have b : max ‖x n j - x (n+1) j‖ ‖x n (j+1) - x (n+1) (j+1)‖ ≤ r * q ^ n := by
        rw [← dist_eq_norm, ← dist_eq_norm]; exact max_le (ih j) (ih _)
      calc _ ≤ q * (r * q ^ n) := mul_le_mul_of_nonneg_left b q0
        _ = _ := by ring
  have hc : ∀ j, ∃ l, Tendsto (fun n => x n j) atTop (𝓝 l) := fun j =>
    cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric q r q1 fun n => hd n j)
  choose s hs using hc
  have sb : ∀ j, ‖s j‖ ≤ r := fun j => le_of_tendsto (hs j).norm (Eventually.of_forall fun n => hb n j)
  refine ⟨s, fun j => ⟨sb j, ?_⟩⟩
  have t1 : Tendsto (fun n => x (n+1) j) atTop (𝓝 (s j)) := (hs j).comp (tendsto_add_atTop_nat 1)
  refine tendsto_nhds_unique t1 ?_
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have m : Tendsto (fun n => q * max ‖x n j - s j‖ ‖x n (j+1) - s (j+1)‖) atTop (𝓝 0) := by
    have := ((tendsto_iff_norm_sub_tendsto_zero.1 (hs j)).max (tendsto_iff_norm_sub_tendsto_zero.1 (hs (j+1)))).const_mul q
    simpa using this
  exact squeeze_zero (fun n => norm_nonneg _) (fun n => hL j _ _ _ _ (hb _ _) (hb _ _) (sb _) (sb _)) m

/-- A smooth map whose derivative at the origin is a contraction (for the pair of rows) gives solvable rows
for all small parameters. -/
theorem rows_of_deriv {E P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup P] [NormedSpace ℝ P] {G : (E × E) × P → E} (hG : ContDiffAt ℝ 1 G 0) (g0 : G 0 = 0)
    {k : ℝ} (k0 : 0 ≤ k) (k1 : k < 1) (hk : ∀ z : E × E, ‖fderiv ℝ G 0 (z, 0)‖ ≤ k * ‖z‖) {r₀ : ℝ} (hr₀ : 0 < r₀) :
    ∃ β > 0, ∀ p : ℕ → P, (∀ j, ‖p j‖ ≤ β) →
      ∃ s : ℕ → E, ∀ j, ‖s j‖ ≤ r₀ ∧ s j = G ((s j, s (j+1)), p j) := by
  have hs := hG.hasStrictFDerivAt' (hG.differentiableAt one_ne_zero).hasFDerivAt one_ne_zero
  set q := (1 + k) / 2 with hq
  have ε0 : (0:ℝ) < (1 - k) / 2 := by linarith
  have hd := hs.isLittleO.def ε0
  obtain ⟨δ, δ0, hδ⟩ := Metric.eventually_nhds_iff.1 hd
  set r := min r₀ (δ / 2)
  have r0 : 0 < r := lt_min hr₀ (by linarith)
  have rd : r < δ := (min_le_right _ _).trans_lt (by linarith)
  have cG : ContinuousAt G 0 := hG.continuousAt
  have e1 : 0 < (1 - q) * r := mul_pos (by linarith) r0
  obtain ⟨δ', δ0', hδ'⟩ := Metric.continuousAt_iff.1 cG _ e1
  refine ⟨min (δ / 2) (δ' / 2), by positivity, fun p hp => ?_⟩
  have p1 : ∀ j, ‖p j‖ < δ := fun j => ((hp j).trans (min_le_left _ _)).trans_lt (by linarith)
  have p2 : ∀ j, ‖p j‖ < δ' := fun j => ((hp j).trans (min_le_right _ _)).trans_lt (by linarith)
  obtain ⟨s, hsol⟩ := rows_solution (Φ := fun j a b => G ((a, b), p j)) (r := r) (q := q) (by linarith) (by linarith) r0.le
    (fun j => by
      have := hδ' (x := ((0, 0), p j)) (by
        rw [dist_zero_right, Prod.norm_def, Prod.norm_def]; simpa using p2 j)
      rw [g0, dist_zero_right] at this; exact this.le)
    (fun j a b a' b' ha hb ha' hb' => by
      have n : ∀ a b : E, ‖a‖ ≤ r → ‖b‖ ≤ r → ‖((a, b), p j)‖ < δ := fun a b ha hb => by
        rw [Prod.norm_def, Prod.norm_def]
        exact max_lt (max_lt (ha.trans_lt rd) (hb.trans_lt rd)) (p1 j)
      have := hδ (y := (((a, b), p j), ((a', b'), p j))) (by
        rw [← Prod.zero_eq_mk, dist_zero_right, Prod.norm_def]
        exact max_lt (n a b ha hb) (n a' b' ha' hb'))
      simp only at this
      have e : (((a, b), p j) : (E × E) × P) - ((a', b'), p j) = ((a - a', b - b'), 0) := by simp
      rw [e] at this
      have nz : ‖(((a - a', b - b'), 0) : (E × E) × P)‖ = ‖(a - a', b - b')‖ := by
        rw [Prod.norm_def]; simp
      rw [nz] at this
      have c := norm_add_le (G ((a, b), p j) - G ((a', b'), p j) - fderiv ℝ G 0 ((a - a', b - b'), 0))
        (fderiv ℝ G 0 ((a - a', b - b'), 0))
      rw [sub_add_cancel] at c
      have d := hk (a - a', b - b')
      calc _ ≤ _ := c
        _ ≤ (1 - k)/2 * ‖(a - a', b - b')‖ + k * ‖(a - a', b - b')‖ := add_le_add this d
        _ = q * ‖(a - a', b - b')‖ := by rw [hq]; ring
        _ = _ := by rw [Prod.norm_def])
  exact ⟨s, fun j => ⟨(hsol j).1.trans (min_le_left _ _), (hsol j).2⟩⟩
end Crumple.Casc
