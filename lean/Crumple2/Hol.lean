import Crumple2.Lad
/-! # The map on the ladder: hole, ladder and outer cells joined -/
open Real Set Filter Topology MeasureTheory
noncomputable section
namespace Crumple

/-- affine isometry -/
structure AI where
  b : E3
  L : E2 →ₗᵢ[ℝ] E3
instance : CoeFun AI fun _ => E2 → E3 := ⟨fun F x => F.b + F.L x⟩
namespace AI
variable (F F' : AI)
lemma ap (x : E2) : F x = F.b + F.L x := rfl
lemma dist (x y : E2) : ‖F x - F y‖ = ‖x - y‖ := by rw [ap, ap, add_sub_add_left_eq_sub, ← map_sub, F.L.norm_map]
lemma lin (x y : E2) (t : ℝ) : F (x + t • (y - x)) = F x + t • (F y - F x) := by simp only [ap, map_add, map_smul, map_sub]; module
lemma comb {α β γ : ℝ} (s : α + β + γ = 1) (x y z : E2) : F (α • x + β • y + γ • z) = α • F x + β • F y + γ • F z := by
  obtain rfl : α = 1 - β - γ := by linarith
  simp only [ap, map_add, map_smul]; module
variable {F F'}
lemma line {x y p : E2} (h : x ≠ y) (c : cr x y p = 0) (hx : F x = F' x) (hy : F y = F' y) : F p = F' p := by
  obtain ⟨t, rfl⟩ := on_line h c; rw [lin, lin, hx, hy]
end AI

/-- maps on the cells of a ladder -/
structure LadF {κ : Type*} (nx : Equiv.Perm κ) (G H h : κ → E2) (A F : κ → AI) (B : κ → E2 → E3) : Prop where
  a0 : ∀ k, A (nx k) 0 = A k 0
  a1 : ∀ k, A k (G k) = F k (G k)
  a2 : ∀ k, A k (G (nx k)) = F k (G (nx k))
  f1 : ∀ k, F (nx k) (G (nx k)) = F k (G (nx k))
  f2 : ∀ k, F (nx k) (H (nx k)) = F k (H (nx k))
  b1 : ∀ k, ∀ t ∈ Icc (0:ℝ) 1, B k (H k + t • (H (nx k) - H k)) = F k (H k + t • (H (nx k) - H k))
  b2 : ∀ k, ∀ r ≥ (0:ℝ), B (nx k) (H (nx k) + r • h (nx k)) = B k (H (nx k) + r • h (nx k))
  bl : ∀ k, ∀ x ∈ cell (Lad.ed nx G H h (k, 3)), ∀ y ∈ cell (Lad.ed nx G H h (k, 3)), ‖B k x - B k y‖ ≤ ‖x - y‖
namespace LadF
variable {κ : Type*} {nx : Equiv.Perm κ} {G H h : κ → E2} {A F : κ → AI} {B : κ → E2 → E3}
/-- the map on a cell -/
def f (A F : κ → AI) (B : κ → E2 → E3) : κ × Fin 4 → E2 → E3
  | (k, 0) => A k | (k, 1) => F k | (k, 2) => F k | (k, 3) => B k
lemma pr_symm (P : Pair (Lad.ed nx G H h) (Lad.Vs G H)) (hP : P.pr = Lad.pr nx) {f : κ × Fin 4 → E2 → E3}
    (g : ∀ k p, p ∉ Lad.Vs G H →
      (p ∈ cell (Lad.ed nx G H h (k,0)) → cr (G k) (G (nx k)) p = 0 → f (k,2) p = f (k,0) p) ∧
      (p ∈ cell (Lad.ed nx G H h (k,0)) → cr (G (nx k)) 0 p = 0 → f (nx k,0) p = f (k,0) p) ∧
      (p ∈ cell (Lad.ed nx G H h (k,1)) → cr (H k) (H (nx k)) p = 0 → f (k,3) p = f (k,1) p) ∧
      (p ∈ cell (Lad.ed nx G H h (k,1)) → cr (H (nx k)) (G k) p = 0 → f (k,2) p = f (k,1) p) ∧
      (p ∈ cell (Lad.ed nx G H h (k,2)) → cr (H (nx k)) (G (nx k)) p = 0 → f (nx k,1) p = f (k,2) p) ∧
      (p ∈ cell (Lad.ed nx G H h (k,3)) → cr (H (nx k) + h (nx k)) (H (nx k)) p = 0 → f (nx k,3) p = f (k,3) p)) :
    ∀ i k p, p ∉ Lad.Vs G H → p ∈ cell (Lad.ed nx G H h i) → cr (Lad.ed nx G H h i k).1 (Lad.ed nx G H h i k).2 p = 0 → f (P.pr (i, k)).1 p = f i p := by
  -- both members of a pair contain the point
  have key : ∀ i k p, p ∉ Lad.Vs G H → p ∈ cell (Lad.ed nx G H h i) → cr (Lad.ed nx G H h i k).1 (Lad.ed nx G H h i k).2 p = 0 →
      p ∈ cell (Lad.ed nx G H h (P.pr (i, k)).1) ∧ cr (Lad.ed nx G H h (P.pr (i, k)).1 (P.pr (i, k)).2).1 (Lad.ed nx G H h (P.pr (i, k)).1 (P.pr (i, k)).2).2 p = 0 := by
    intro i k p hp hi hk
    have z : cr (Lad.ed nx G H h (P.pr (i, k)).1 (P.pr (i, k)).2).1 (Lad.ed nx G H h (P.pr (i, k)).1 (P.pr (i, k)).2).2 p = 0 := by
      have := P.sw (i, k)
      rw [this]; have e : ∀ a b : E2, cr b a p = - cr a b p := fun a b => by simp [cr, det2]; ring
      show cr (Lad.ed nx G H h i k).2 (Lad.ed nx G H h i k).1 p = 0
      rw [e, hk, neg_zero]
    refine ⟨fun m => ?_, z⟩
    by_cases c : m = (P.pr (i, k)).2
    · rw [c]; exact z.ge
    · exact ((P.edge i k p hp hi hk).2 m c).le
  have back : ∀ i k p, p ∉ Lad.Vs G H → p ∈ cell (Lad.ed nx G H h i) → cr (Lad.ed nx G H h i k).1 (Lad.ed nx G H h i k).2 p = 0 →
      ((p ∈ cell (Lad.ed nx G H h (P.pr (i, k)).1) → cr (Lad.ed nx G H h (P.pr (i, k)).1 (P.pr (i, k)).2).1 (Lad.ed nx G H h (P.pr (i, k)).1 (P.pr (i, k)).2).2 p = 0 →
        f (P.pr (P.pr (i, k))).1 p = f (P.pr (i, k)).1 p)) → f (P.pr (i, k)).1 p = f i p := by
    intro i k p hp hi hk H
    obtain ⟨a, b⟩ := key i k p hp hi hk
    have := H a b; rw [P.inv] at this; exact this.symm
  rintro ⟨k, i⟩ m p hp hi hk
  have B := back (k, i) m p hp hi hk
  rw [hP] at B ⊢
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := g k p hp
  have s : nx (nx.symm k) = k := Equiv.apply_symm_apply _ _
  obtain ⟨-, h2, -, -, h5, h6⟩ := g (nx.symm k) p hp
  rw [s] at h2 h5 h6
  fin_cases i <;> fin_cases m
  · exact B fun a b => by have := h2 a (by simpa [Lad.ed, Lad.pr, s] using b); simpa [Lad.pr, s] using this
  · exact g1 hi hk
  · exact g2 hi hk
  · exact B fun a b => by have := h5 a (by simpa [Lad.ed, Lad.pr, s] using b); simpa [Lad.pr, s] using this
  · exact g3 hi hk
  · exact g4 hi hk
  · exact B fun a b => by have := g4 a (by simpa [Lad.ed, Lad.pr] using b); simpa [Lad.pr] using this
  · exact g5 hi hk
  · exact B fun a b => by have := g1 a (by simpa [Lad.ed, Lad.pr] using b); simpa [Lad.pr] using this
  · exact B fun a b => by have := h6 a (by simpa [Lad.ed, Lad.pr, s] using b); simpa [Lad.pr, s] using this
  · exact B fun a b => by have := g3 a (by simpa [Lad.ed, Lad.pr] using b); simpa [Lad.pr] using this
  · exact g6 hi hk
/-- the glued map -/
theorem glue [Finite κ] (Q : LadF nx G H h A F B) (L : Lad nx G H h) (T : Tile (fun i => cell (Lad.ed nx G H h i)) (Lad.Vs G H)) :
    ∃ K : E2 → E3, (∀ k, (∀ x ∈ cell (Lad.ed nx G H h (k,0)), K x = A k x) ∧ (∀ x ∈ cell (Lad.ed nx G H h (k,1)), K x = F k x) ∧
      (∀ x ∈ cell (Lad.ed nx G H h (k,2)), K x = F k x) ∧ (∀ x ∈ cell (Lad.ed nx G H h (k,3)), K x = B k x)) ∧ ∀ x y, ‖K x - K y‖ ≤ ‖x - y‖ := by
  have ne : ∀ {x y z : E2}, 0 < cr x y z → x ≠ y ∧ y ≠ z ∧ z ≠ x := fun {x y z} h =>
    ⟨by rintro rfl; simp [cr, det2] at h, by rintro rfl; rw [cr_r] at h; exact absurd h (lt_irrefl _), by rintro rfl; rw [cr_l] at h; exact absurd h (lt_irrefl _)⟩
  obtain ⟨K, K1, K2⟩ := L.pair.glue T (f := f A F B) (fun i => by
      rcases i with ⟨k, i⟩
      fin_cases i
      · exact fun x _ y _ => ((A k).dist x y).le
      · exact fun x _ y _ => ((F k).dist x y).le
      · exact fun x _ y _ => ((F k).dist x y).le
      · exact Q.bl k)
    (pr_symm L.pair rfl fun k p hp => by
      refine ⟨fun _ c => ?_, fun _ c => ?_, fun a c => ?_, fun _ c => rfl, fun _ c => ?_, fun a c => ?_⟩
      · exact AI.line (ne (L.g1 k)).2.1 c (Q.a1 k).symm (Q.a2 k).symm
      · refine AI.line (ne (L.g1 k)).2.2 c ?_ (Q.a0 k)
        show A (nx k) _ = A k _
        rw [Q.a1, Q.a2, Q.f1]
      · obtain ⟨t, t0, t1, rfl⟩ := tri_edge (x := H k) (y := H (nx k)) (z := G k) (by have := L.g2 k; rwa [cr_cyc] at this) c (a 2) (a 0)
          (fun e => hp (by rw [e]; exact .inr (.inr ⟨k, rfl⟩))) (fun e => hp (by rw [e]; exact .inr (.inr ⟨nx k, rfl⟩)))
        exact Q.b1 k t ⟨t0.le, t1.le⟩
      · exact AI.line (ne (L.g3 k)).2.1 c (Q.f2 k) (Q.f1 k)
      · obtain ⟨r, r0, rfl⟩ := L.ray2 c (a 1) (fun e => hp (by rw [e]; exact .inr (.inr ⟨nx k, rfl⟩)))
        exact Q.b2 k r r0.le)
  exact ⟨K, fun k => ⟨K1 (k,0), K1 (k,1), K1 (k,2), K1 (k,3)⟩, K2⟩
end LadF
end Crumple
