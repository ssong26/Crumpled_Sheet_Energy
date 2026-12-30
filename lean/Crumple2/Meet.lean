import Crumple2.BlT
/-! # Points common to two cells of the ladder -/
open Real Set Filter Topology MeasureTheory
noncomputable section
namespace Crumple
namespace Lad
variable {κ : Type*} {nx : Equiv.Perm κ} {G H h : κ → E2}
/-- corners of a cell -/
def crn (nx : Equiv.Perm κ) (G H : κ → E2) : κ × Fin 4 → Set E2
  | (k, 0) => {0, G k, G (nx k)} | (k, 1) => {G k, H k, H (nx k)} | (k, 2) => {G k, H (nx k), G (nx k)} | (k, 3) => {H k, H (nx k)}
variable (L : Lad nx G H h)
include L
lemma edge' : ∀ i m p, p ∉ crn nx G H i → p ∈ cell (ed nx G H h i) → cr (ed nx G H h i m).1 (ed nx G H h i m).2 p = 0 → (∀ k' ≠ m, 0 < cr (ed nx G H h i k').1 (ed nx G H h i k').2 p) ∧
    ∀ m' ≠ (pr nx (i, m)).2, 0 < cr (ed nx G H h (pr nx (i, m)).1 m').1 (ed nx G H h (pr nx (i, m)).1 m').2 p := by
    have g1 := L.g1; have g2 := L.g2; have g3 := L.g3
    have c1 : ∀ {x y z : E2}, 0 < cr x y z → 0 < cr y z x := fun h => by rwa [← cr_cyc]
    have c2 : ∀ {x y z : E2}, 0 < cr x y z → 0 < cr z x y := fun h => c1 (c1 h)
    have b1 : ∀ k, 0 < cr 0 (G (nx.symm k)) (G k) := fun k => by have := g1 (nx.symm k); rwa [Equiv.apply_symm_apply] at this
    have b3 : ∀ k, 0 < cr (G (nx.symm k)) (H k) (G k) := fun k => by have := g3 (nx.symm k); rwa [Equiv.apply_symm_apply] at this
    rintro ⟨k, i⟩ m p hp hi hk
    have q0 := hi 0; have q1 := hi 1; have q2 := hi 2
    have n0 : i = 0 → p ≠ 0 ∧ p ≠ G k ∧ p ≠ G (nx k) := by rintro rfl; refine ⟨?_, ?_, ?_⟩ <;> rintro rfl <;> simp [crn] at hp
    have n1 : i = 1 → p ≠ G k ∧ p ≠ H k ∧ p ≠ H (nx k) := by rintro rfl; refine ⟨?_, ?_, ?_⟩ <;> rintro rfl <;> simp [crn] at hp
    have n2 : i = 2 → p ≠ G k ∧ p ≠ H (nx k) ∧ p ≠ G (nx k) := by rintro rfl; refine ⟨?_, ?_, ?_⟩ <;> rintro rfl <;> simp [crn] at hp
    have n3 : i = 3 → p ≠ H k ∧ p ≠ H (nx k) := by rintro rfl; refine ⟨?_, ?_⟩ <;> rintro rfl <;> simp [crn] at hp
    fin_cases i <;> fin_cases m
    · obtain ⟨⟨a, b⟩, c, d⟩ := share (g1 k) (c2 (b1 k)) hk q1 q2 (n0 rfl).1 (n0 rfl).2.1
      refine ⟨o0 a b, o2 c ?_⟩
      show 0 < cr (G (nx.symm k)) (G (nx (nx.symm k))) p; rwa [Equiv.apply_symm_apply]
    · obtain ⟨⟨a, b⟩, c, d⟩ := share (c1 (g1 k)) (c2 (g3 k)) hk q2 q0 (n0 rfl).2.1 (n0 rfl).2.2
      exact ⟨o1 b a, o2 c d⟩
    · obtain ⟨⟨a, b⟩, c, d⟩ := share (c2 (g1 k)) (g1 (nx k)) hk q0 q1 (n0 rfl).2.2 (n0 rfl).1
      exact ⟨o2 a b, o0 c d⟩
    · obtain ⟨⟨a, b⟩, c, d⟩ := share (g2 k) (c1 (b3 k)) hk q1 q2 (n1 rfl).1 (n1 rfl).2.1
      refine ⟨o0 a b, o1 ?_ ?_⟩
      · show 0 < cr (G (nx.symm k)) (H (nx (nx.symm k))) p; rwa [Equiv.apply_symm_apply]
      · show 0 < cr (G (nx (nx.symm k))) (G (nx.symm k)) p; rwa [Equiv.apply_symm_apply]
    · obtain ⟨t, t0, t1, rfl⟩ := tri_edge (c1 (g2 k)) hk q2 q0 (n1 rfl).2.1 (n1 rfl).2.2
      obtain ⟨a, b⟩ := tri_pos (c1 (g2 k)) t0 t1
      refine ⟨o1 b a, o1 ?_ ?_⟩
      · show 0 < cr (H k) (H k + h k) _
        rw [cr_seg, cr_l, mul_zero, zero_add]; exact mul_pos t0 (L.g4 k)
      · show 0 < cr (H (nx k) + h (nx k)) (H (nx k)) _
        rw [cr_seg, cr_r, mul_zero, add_zero]; exact mul_pos (by linarith) (L.g5 k)
    · obtain ⟨⟨a, b⟩, c, d⟩ := share (c2 (g2 k)) (g3 k) hk q0 q1 (n1 rfl).2.2 (n1 rfl).1
      exact ⟨o2 a b, o0 c d⟩
    · obtain ⟨⟨a, b⟩, c, d⟩ := share (g3 k) (c2 (g2 k)) hk q1 q2 (n2 rfl).1 (n2 rfl).2.1
      exact ⟨o0 a b, o2 c d⟩
    · obtain ⟨⟨a, b⟩, c, d⟩ := share (c1 (g3 k)) (g2 (nx k)) hk q2 q0 (n2 rfl).2.1 (n2 rfl).2.2
      exact ⟨o1 b a, o0 c d⟩
    · obtain ⟨⟨a, b⟩, c, d⟩ := share (c2 (g3 k)) (c1 (g1 k)) hk q0 q1 (n2 rfl).2.2 (n2 rfl).1
      exact ⟨o2 a b, o1 d c⟩
    · obtain ⟨r, r0, rfl⟩ := L.ray0 hk q1 (n3 rfl).1
      have a := (L.ray_pos k r0).1; have b := (L.ray_pos (nx.symm k) r0).2
      rw [Equiv.apply_symm_apply] at b
      refine ⟨o0 a.1 a.2, o2 b.1 ?_⟩
      show 0 < cr (H (nx (nx.symm k))) (H (nx.symm k)) _; rw [Equiv.apply_symm_apply]; exact b.2
    · obtain ⟨t, t0, t1, rfl⟩ := L.seg3 hk q0 q2 (n3 rfl).1 (n3 rfl).2
      refine ⟨o1 ?_ ?_, ?_⟩
      · show 0 < cr (H k) (H k + h k) _
        rw [cr_seg, cr_l, mul_zero, add_zero]; exact mul_pos (by linarith) (L.g4 k)
      · show 0 < cr (H (nx k) + h (nx k)) (H (nx k)) _
        rw [cr_seg, cr_r, mul_zero, zero_add]; exact mul_pos t0 (L.g5 k)
      · obtain ⟨a, b⟩ := tri_pos (c1 (g2 k)) (t := 1 - t) (by linarith) (by linarith)
        rw [show H k + (1-t) • (H (nx k) - H k) = H (nx k) + t • (H k - H (nx k)) by module] at a b
        exact o1 b a
    · obtain ⟨r, r0, rfl⟩ := L.ray2 hk q1 (n3 rfl).2
      have a := (L.ray_pos k r0).2; have b := (L.ray_pos (nx k) r0).1
      exact ⟨o2 a.1 a.2, o0 b.1 b.2⟩
omit L in
lemma crn2 {i : κ × Fin 4} {p : E2} (hp : p ∈ crn nx G H i) : ∃ m m', m ≠ m' ∧ cr (ed nx G H h i m).1 (ed nx G H h i m).2 p = 0 ∧ cr (ed nx G H h i m').1 (ed nx G H h i m').2 p = 0 := by
  obtain ⟨k, i⟩ := i
  fin_cases i <;> simp only [crn, Set.mem_insert_iff, Set.mem_singleton_iff] at hp
  · rcases hp with rfl | rfl | rfl
    exacts [⟨0, 2, by decide, cr_l _ _, cr_r _ _⟩, ⟨0, 1, by decide, cr_r _ _, cr_l _ _⟩, ⟨1, 2, by decide, cr_r _ _, cr_l _ _⟩]
  · rcases hp with rfl | rfl | rfl
    exacts [⟨0, 2, by decide, cr_l _ _, cr_r _ _⟩, ⟨0, 1, by decide, cr_r _ _, cr_l _ _⟩, ⟨1, 2, by decide, cr_r _ _, cr_l _ _⟩]
  · rcases hp with rfl | rfl | rfl
    exacts [⟨0, 2, by decide, cr_l _ _, cr_r _ _⟩, ⟨0, 1, by decide, cr_r _ _, cr_l _ _⟩, ⟨1, 2, by decide, cr_r _ _, cr_l _ _⟩]
  · rcases hp with rfl | rfl
    exacts [⟨0, 1, by decide, cr_l _ _, cr_r _ _⟩, ⟨1, 2, by decide, cr_l _ _, cr_r _ _⟩]
/-- a point of two cells is a corner of both, or lies on their common edge -/
theorem meet [Finite κ] (T : Tile (fun i => cell (ed nx G H h i)) (Vs G H)) {i i' : κ × Fin 4} (ne : i' ≠ i) {p : E2} (hi : p ∈ cell (ed nx G H h i)) (hi' : p ∈ cell (ed nx G H h i')) :
    (p ∈ crn nx G H i ∧ p ∈ crn nx G H i') ∨ (p ∉ crn nx G H i ∧ ∃ m, i' = (pr nx (i, m)).1 ∧ cr (ed nx G H h i m).1 (ed nx G H h i m).2 p = 0) := by
  classical
  have key : ∀ {i i' : κ × Fin 4}, i' ≠ i → p ∈ cell (ed nx G H h i) → p ∈ cell (ed nx G H h i') → p ∉ crn nx G H i → p ∉ crn nx G H i' ∧ ∃ m, i' = (pr nx (i, m)).1 ∧ cr (ed nx G H h i m).1 (ed nx G H h i m).2 p = 0 := by
    intro i i' ne hi hi' hp
    by_cases c : ∃ m, cr (ed nx G H h i m).1 (ed nx G H h i m).2 p = 0
    · obtain ⟨m, hm⟩ := c
      obtain ⟨e1, e2⟩ := L.edge' i m p hp hi hm
      have nb : cell (ed nx G H h i) ∪ cell (ed nx G H h (pr nx (i,m)).1) ∈ 𝓝 p := by
        have a : ∀ᶠ x in 𝓝 p, ∀ k' ≠ m, 0 < cr (ed nx G H h i k').1 (ed nx G H h i k').2 x := by
          rw [Filter.eventually_all]; intro k'
          by_cases c : k' = m
          · exact Eventually.of_forall fun _ h => absurd c h
          · filter_upwards [(cr_cont _ _).continuousAt.eventually_const_lt (e1 k' c)] with x hx _ using hx
        have b : ∀ᶠ x in 𝓝 p, ∀ m' ≠ (pr nx (i,m)).2, 0 < cr (ed nx G H h (pr nx (i,m)).1 m').1 (ed nx G H h (pr nx (i,m)).1 m').2 x := by
          rw [Filter.eventually_all]; intro k'
          by_cases c : k' = (pr nx (i,m)).2
          · exact Eventually.of_forall fun _ h => absurd c h
          · filter_upwards [(cr_cont _ _).continuousAt.eventually_const_lt (e2 k' c)] with x hx _ using hx
        have sw := L.pair.sw (i, m)
        change ed nx G H h (pr nx (i,m)).1 (pr nx (i,m)).2 = (ed nx G H h i m).swap at sw
        filter_upwards [a, b] with x xa xb
        rcases le_total 0 (cr (ed nx G H h i m).1 (ed nx G H h i m).2 x) with s | s
        · refine .inl fun k' => ?_
          by_cases c : k' = m
          · rw [c]; exact s
          · exact (xa k' c).le
        · refine .inr fun k' => ?_
          by_cases c : k' = (pr nx (i,m)).2
          · rw [c, sw]; show 0 ≤ cr (ed nx G H h i m).2 (ed nx G H h i m).1 x; rw [cr_sw]; linarith
          · exact (xb k' c).le
      have := T.only (J := {i, (pr nx (i,m)).1}) (by simpa using nb) hi'
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      have e := this.resolve_left ne
      refine ⟨fun c => ?_, m, e, hm⟩
      obtain ⟨a, b, ab, h1, h2⟩ := crn2 (h := h) c
      rw [e] at h1 h2
      by_cases q : a = (pr nx (i,m)).2
      · exact (e2 b (fun q' => ab (q.trans q'.symm))).ne' h2
      · exact (e2 a q).ne' h1
    · push Not at c
      have o : p ∈ ocell (ed nx G H h i) := fun m => lt_of_le_of_ne (hi m) (c m).symm
      have := T.only (J := {i}) (by
        simp only [Finset.mem_singleton, iUnion_iUnion_eq_left]
        exact Filter.mem_of_superset ((ocell_open _).mem_nhds o) (fun x hx m => (hx m).le)) hi'
      exact absurd (Finset.mem_singleton.1 this) ne
  by_cases c : p ∈ crn nx G H i
  · by_cases c' : p ∈ crn nx G H i'
    · exact .inl ⟨c, c'⟩
    · exact absurd c (key ne.symm hi' hi c').1
  · exact .inr ⟨c, (key ne hi hi' c).2⟩
end Lad
end Crumple
