import Crumple2.RuR
import Crumple2.StripZ
import Crumple2.StripG
import Crumple2.BlT
/-! # The strip near a point where all named vertices have small weight -/
open Real Set Filter Topology MeasureTheory
noncomputable section
namespace Crumple
open Crumple Casc RL
section strip
variable {c : ℝ} {M : ℕ} {φ l : ℝ} {S : Cas (φ/(8*M)) ((φ/(8*M))^2/l^2)} (P : SP c M φ l S)
lemma TS_rot {x y z : E2} (h : TS M φ l S x y z) : TS M φ l S y z x := by obtain ⟨j, h⟩ := h; exact ⟨j, Cas.TB_rot h⟩
lemma cvx3 {a b x y z α β γ : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) (hz : z ∈ Icc a b) (h1 : 0 ≤ α) (h2 : 0 ≤ β) (h3 : 0 ≤ γ) (s : α + β + γ = 1) : α * x + β * y + γ * z ∈ Icc a b := by
  obtain rfl : α = 1 - β - γ := by linarith
  constructor
  · nlinarith [mul_nonneg h1 (sub_nonneg.2 hx.1), mul_nonneg h2 (sub_nonneg.2 hy.1), mul_nonneg h3 (sub_nonneg.2 hz.1)]
  · nlinarith [mul_nonneg h1 (sub_nonneg.2 hx.2), mul_nonneg h2 (sub_nonneg.2 hy.2), mul_nonneg h3 (sub_nonneg.2 hz.2)]
include P
lemma TS_b {x y z : E2} (h : TS M φ l S x y z) : l/8 ≤ x 0 := by
  obtain ⟨k, h⟩ := h
  have := (TB_b P.bd (hN2 P k) h).1; simpa [pt] using this
variable (L : LowS (φ/(8*M)) l S)
include L in
/-- a triangle on a plate -/
lemma ZP {x y z p : E2} (h : TS M φ l S x y z) {k : Fin 3} {u : Bool} (h1 : PZ M φ l S k u x) (h2 : PZ M φ l S k u y) (h3 : PZ M φ l S k u z)
    {α β γ : ℝ} (a : 0 ≤ α) (b : 0 ≤ β) (c0 : 0 ≤ γ) (s : α + β + γ = 1) (e : p = α • x + β • y + γ • z) : KZ M φ l S p = PF M φ p := by
  obtain ⟨a1, b1, c1⟩ := h1
  obtain ⟨a2, b2, c2⟩ := h2
  obtain ⟨a3, b3, c3⟩ := h3
  have N0 : (0:ℝ) ≤ Nk M k := Nat.cast_nonneg _
  have ex : ∃ I : ℝ × ℝ × ℝ, (∀ t ∈ Icc I.1 I.2.1, Prof.psi M φ t = I.2.2) ∧ x 1 ∈ Icc I.1 I.2.1 ∧ y 1 ∈ Icc I.1 I.2.1 ∧ z 1 ∈ Icc I.1 I.2.1 := by
    cases u
    · simp only [Bool.false_eq_true, if_false] at a1 a2 a3
      refine ⟨⟨Yk M φ k - 3, Yk M φ k, pk φ k⟩, fun t ht => ?_, ⟨c1.1, a1.le⟩, ⟨c2.1, a2.le⟩, ⟨c3.1, a3.le⟩⟩
      rw [P.psi_k k ⟨ht.1, by linarith [ht.2]⟩, max_eq_left ((min_le_right _ _).trans (by linarith [ht.2]))]; ring
    · simp only [if_true] at a1 a2 a3
      refine ⟨⟨Yk M φ k + 2 * Nk M k, Yk M φ k + 2 * Nk M k + 3, pk φ k + bsg (sk k) * (φ/(8*M) * (2*Nk M k))⟩, fun t ht => ?_, ⟨a1.le, c1.2⟩, ⟨a2.le, c2.2⟩, ⟨a3.le, c3.2⟩⟩
      have h1 := ht.1
      simp only at h1
      rw [P.psi_k k ⟨by linarith, ht.2⟩, min_eq_left (by linarith), max_eq_right (by positivity)]
  obtain ⟨⟨a', b', ψ⟩, hψ, ix, iy, iz⟩ := ex
  simp only at hψ ix iy iz
  have ip : p 1 ∈ Icc a' b' := by
    have : p 1 = α * x 1 + β * y 1 + γ * z 1 := by rw [e]; simp
    rw [this]; exact cvx3 ix iy iz a b c0 s
  have k := ((bt_strip P L).G.aff h) α β γ a b c0 s
  rw [e, k, b1, b2, b3, ← e]
  have q2 := PF_st' (M := M) (φ := φ) ix iy hψ
  have q3 := PF_st' (M := M) (φ := φ) ix iz hψ
  rw [PF_st' ix ip hψ, q2, q3, e, map_sub, map_sub, map_sub, map_add, map_add, map_smul, map_smul, map_smul]
  obtain rfl : α = 1 - β - γ := by linarith
  module
lemma TS_u (hc : 0 < c) {x y z : E2} (h : TS M φ l S x y z) : x 0 ≤ l*(69/32) := by
  obtain ⟨n, m, -, a, -⟩ := TS_sg P hc h
  have := a.g1; have : 0 ≤ l * gg (n+2) := mul_nonneg P.l0.le (gg_pos _).le
  linarith
include L in
/-- a point of the strip: cylinder, or a triangle whose vertices are named or on the edge of the hole -/
theorem ZV {z : E2} (h0 : l/8 ≤ z 0) : KZ M φ l S z = PF M φ z ∨ ∃ x y w, TS M φ l S x y w ∧ ((∃ q, EZ M φ l S x q) ∨ x 0 ≤ l/8) ∧ ((∃ q, EZ M φ l S y q) ∨ y 0 ≤ l/8) ∧ ((∃ q, EZ M φ l S w q) ∨ w 0 ≤ l/8) ∧
    ∃ α β γ : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ ∧ α + β + γ = 1 ∧ z = α • x + β • y + γ • w := by
  rcases le_or_gt (l*(69/32)) (z 0) with f | f
  · exact .inl (P.KS_far f)
  rcases ZS P h0 f with h | ⟨x, y, w, t, α, β, γ, a, b, c0, s, e⟩
  · exact .inl h
  rcases TS_cl P t with h1 | h1 | ⟨k, u, p1, p2, p3⟩
  rotate_left 2
  · exact .inl (ZP P L t p1 p2 p3 a b c0 s e)
  all_goals
    rcases TS_cl P (TS_rot t) with h2 | h2 | ⟨k, u, p1, p2, p3⟩
    rotate_left 2
    · exact .inl (ZP P L t p3 p1 p2 a b c0 s e)
    all_goals
      rcases TS_cl P (TS_rot (TS_rot t)) with h3 | h3 | ⟨k, u, p1, p2, p3⟩
      rotate_left 2
      · exact .inl (ZP P L t p2 p3 p1 a b c0 s e)
      all_goals exact .inr ⟨x, y, w, t, by tauto, by tauto, by tauto, α, β, γ, a, b, c0, s, e⟩
end strip
end Crumple
