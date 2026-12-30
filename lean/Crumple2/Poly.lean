import Crumple2.Tile
/-! # Cells cut out by three directed lines, with an edge pairing -/
open Real Set Filter Topology MeasureTheory
noncomputable section
namespace Crumple

lemma cr_cont (p q : E2) : Continuous (cr p q) := by unfold cr det2; fun_prop
/-- the cell to the left of three directed lines -/
def cell (e : Fin 3 → E2 × E2) : Set E2 := {x | ∀ k, 0 ≤ cr (e k).1 (e k).2 x}
lemma cell_closed (e) : IsClosed (cell e) := by
  have : cell e = ⋂ k, {x | 0 ≤ cr (e k).1 (e k).2 x} := by ext; simp [cell]
  rw [this]; exact isClosed_iInter fun k => isClosed_le continuous_const (cr_cont _ _)
def ocell (e : Fin 3 → E2 × E2) : Set E2 := {x | ∀ k, 0 < cr (e k).1 (e k).2 x}
lemma ocell_open (e) : IsOpen (ocell e) := by
  have : ocell e = ⋂ k, {x | 0 < cr (e k).1 (e k).2 x} := by ext; simp [ocell]
  rw [this]; exact isOpen_iInter_of_finite fun k => isOpen_lt continuous_const (cr_cont _ _)
lemma ocell_int (e) : ocell e ⊆ interior (cell e) := interior_maximal (fun _ h k => (h k).le) (ocell_open e)
lemma cr_seg (p q x y : E2) (t : ℝ) : cr p q (x + t • (y - x)) = (1-t) * cr p q x + t * cr p q y := by
  have := cr_af p q (1-t) t 0 (by ring) x y 0
  rw [zero_smul, add_zero, zero_mul, add_zero] at this
  rw [← this]; congr 1; module
lemma cell_reg {e} (h : (ocell e).Nonempty) : cell e ⊆ closure (interior (cell e)) := by
  obtain ⟨y, hy⟩ := h
  intro x hx
  refine closure_mono (ocell_int e) ?_
  have c : Tendsto (fun t : ℝ => x + t • (y - x)) (𝓝[>] 0) (𝓝 x) := by
    have : Continuous fun t : ℝ => x + t • (y - x) := by fun_prop
    have := (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0)); simpa using this
  refine mem_closure_of_tendsto c ?_
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one (α := ℝ))] with t ht k
  rw [cr_seg]
  have := mul_pos ht.1 (hy k); have := mul_nonneg (sub_nonneg.2 ht.2.le) (hx k); linarith
/-- interior points are strictly inside -/
lemma cell_int {e} {k : Fin 3} (ne : (e k).1 ≠ (e k).2) {x : E2} (h : x ∈ interior (cell e)) : 0 < cr (e k).1 (e k).2 x := by
  by_contra c
  have h0 : cr (e k).1 (e k).2 x = 0 := le_antisymm (not_lt.1 c) (interior_subset h k)
  have d := cr_dense ne.symm
  set v := (e k).2 - (e k).1 with hv
  set n : E2 := pt (v 1) (-v 0) with hn
  have c' : Tendsto (fun t : ℝ => x + t • n) (𝓝[>] 0) (𝓝 x) := by
    have : Continuous fun t : ℝ => x + t • n := by fun_prop
    have := (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0)); simpa using this
  obtain ⟨t, ht, t0⟩ := ((c'.eventually (isOpen_interior.mem_nhds h)).and self_mem_nhdsWithin).exists
  have k1 := interior_subset ht k
  have t0' : (0:ℝ) < t := t0
  have e1 : cr (e k).1 (e k).2 (x + t • n) = cr (e k).1 (e k).2 x - t * ((v 0)^2 + (v 1)^2) := by simp [cr, det2, hn, pt, hv]; ring
  have : 0 < (v 0)^2 + (v 1)^2 := by
    have := norm_pos_iff.2 (sub_ne_zero.2 ne.symm)
    have e : ‖v‖^2 = v 0 ^2 + v 1 ^2 := by rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
    rw [← e]; positivity
  rw [e1, h0] at k1; nlinarith

/-- cells with an edge pairing -/
structure Pair {ι : Type*} (e : ι → Fin 3 → E2 × E2) (V : Set E2) where
  pr : ι × Fin 3 → ι × Fin 3
  inv : ∀ a, pr (pr a) = a
  sw : ∀ a, e (pr a).1 (pr a).2 = (e a.1 a.2).swap
  ne : ∀ i k, (e i k).1 ≠ (e i k).2
  pos : ∀ i, (ocell (e i)).Nonempty
  edge : ∀ i k p, p ∉ V → p ∈ cell (e i) → cr (e i k).1 (e i k).2 p = 0 → (∀ k' ≠ k, 0 < cr (e i k').1 (e i k').2 p) ∧
    ∀ m ≠ (pr (i, k)).2, 0 < cr (e (pr (i, k)).1 m).1 (e (pr (i, k)).1 m).2 p
theorem Pair.tile {ι : Type*} [Finite ι] {e : ι → Fin 3 → E2 × E2} {V : Set E2} (P : Pair e V) (Vc : V.Countable)
    (one : ∃ x i, x ∈ ocell (e i) ∧ ∀ j, x ∈ cell (e j) → j = i) : Tile (fun i => cell (e i)) V where
  cl i := cell_closed _
  reg i := cell_reg (P.pos i)
  lf := locallyFinite_of_finite _
  Vc := Vc
  one := by obtain ⟨x, i, h, k⟩ := one; exact ⟨x, i, ocell_int _ h, k⟩
  loc p hp := by
    classical
    let σ : ι → ι := fun i => if h : ∃ k, cr (e i k).1 (e i k).2 p = 0 then (P.pr (i, h.choose)).1 else i
    have s1 : ∀ i k, p ∈ cell (e i) → cr (e i k).1 (e i k).2 p = 0 → σ i = (P.pr (i, k)).1 := fun i k hi hk => by
      have h : ∃ k, cr (e i k).1 (e i k).2 p = 0 := ⟨k, hk⟩
      have : h.choose = k := by
        by_contra c; exact ((P.edge i k p hp hi hk).1 _ c).ne' h.choose_spec
      show (if h : _ then _ else _) = _
      rw [dite_eq_left h, this]
    -- the partner contains the point and lies on the other side
    have zz : ∀ i k, cr (e i k).1 (e i k).2 p = 0 → cr (e (P.pr (i,k)).1 (P.pr (i,k)).2).1 (e (P.pr (i,k)).1 (P.pr (i,k)).2).2 p = 0 := fun i k h => by
      rw [P.sw]; show cr (e i k).2 (e i k).1 p = 0; rw [cr_sw, h, neg_zero]
    have mem : ∀ i k, p ∈ cell (e i) → cr (e i k).1 (e i k).2 p = 0 → p ∈ cell (e (P.pr (i, k)).1) := fun i k hi hk m => by
      by_cases c : m = (P.pr (i, k)).2
      · rw [c, zz i k hk]
      · exact ((P.edge i k p hp hi hk).2 m c).le
    refine ⟨fun i => {i, σ i}, fun i hi => ⟨Finset.mem_insert_self _ _, ?_⟩⟩
    by_cases h : ∃ k, cr (e i k).1 (e i k).2 p = 0
    · obtain ⟨k, hk⟩ := h
      have e1 := s1 i k hi hk
      have hj := mem i k hi hk
      have e2 : σ (P.pr (i,k)).1 = i := by
        rw [s1 _ (P.pr (i,k)).2 hj (zz i k hk)]; exact congrArg Prod.fst (P.inv (i,k))
      have dis : Disjoint (interior (cell (e i))) (interior (cell (e (P.pr (i,k)).1))) := by
        rw [disjoint_left]; intro x h1 h2
        have a := cell_int (P.ne i k) h1
        have b := cell_int (P.ne _ (P.pr (i,k)).2) h2
        rw [P.sw] at b; change 0 < cr (e i k).2 (e i k).1 x at b
        rw [cr_sw] at b; linarith
      beta_reduce; rw [e1]
      refine ⟨fun j hj' => ?_, ?_, fun j hj1 m hm hjm => ?_⟩
      · rcases Finset.mem_insert.1 hj' with rfl | hj'
        · exact ⟨hi, by rw [e1]⟩
        · rw [Finset.mem_singleton.1 hj']; exact ⟨hj, by rw [e2, Finset.pair_comm]⟩
      · have a : ∀ᶠ x in 𝓝 p, ∀ k' ≠ k, 0 < cr (e i k').1 (e i k').2 x := by
          rw [Filter.eventually_all]; intro k'
          by_cases c : k' = k
          · exact Eventually.of_forall fun _ h => absurd c h
          · filter_upwards [(cr_cont _ _).continuousAt.eventually_const_lt ((P.edge i k p hp hi hk).1 k' c)] with x hx _ using hx
        have b : ∀ᶠ x in 𝓝 p, ∀ m ≠ (P.pr (i,k)).2, 0 < cr (e (P.pr (i,k)).1 m).1 (e (P.pr (i,k)).1 m).2 x := by
          rw [Filter.eventually_all]; intro k'
          by_cases c : k' = (P.pr (i,k)).2
          · exact Eventually.of_forall fun _ h => absurd c h
          · filter_upwards [(cr_cont _ _).continuousAt.eventually_const_lt ((P.edge i k p hp hi hk).2 k' c)] with x hx _ using hx
        filter_upwards [a, b] with x xa xb
        simp only [Finset.mem_insert, Finset.mem_singleton, mem_iUnion]
        rcases le_total 0 (cr (e i k).1 (e i k).2 x) with s | s
        · refine ⟨i, .inl rfl, fun k' => ?_⟩
          by_cases c : k' = k
          · rw [c]; exact s
          · exact (xa k' c).le
        · refine ⟨_, .inr rfl, fun k' => ?_⟩
          by_cases c : k' = (P.pr (i,k)).2
          · rw [c, P.sw]; show 0 ≤ cr (e i k).2 (e i k).1 x; rw [cr_sw]; linarith
          · exact (xb k' c).le
      · rcases Finset.mem_insert.1 hj1 with rfl | hj1 <;> rcases Finset.mem_insert.1 hm with rfl | hm
        · exact absurd rfl hjm
        · rw [Finset.mem_singleton.1 hm]; exact dis
        · rw [Finset.mem_singleton.1 hj1]; exact dis.symm
        · exact absurd ((Finset.mem_singleton.1 hj1).trans (Finset.mem_singleton.1 hm).symm) hjm
    · have e1 : σ i = i := by show (if h : _ then _ else _) = _; rw [dite_eq_right h]
      have e2 : ({i, i} : Finset ι) = {i} := by simp
      beta_reduce; rw [e1, e2]
      refine ⟨fun j hj' => ?_, ?_, fun j hj1 m hm hjm => ?_⟩
      · rw [Finset.mem_singleton.1 hj']; exact ⟨hi, by rw [e1, e2]⟩
      · push Not at h
        have : p ∈ ocell (e i) := fun k => lt_of_le_of_ne (hi k) (h k).symm
        filter_upwards [(ocell_open _).mem_nhds this] with x hx
        simp only [Finset.mem_singleton, iUnion_iUnion_eq_left]; exact fun k => (hx k).le
      · exact absurd ((Finset.mem_singleton.1 hj1).trans (Finset.mem_singleton.1 hm).symm) hjm
lemma Pair.nb {ι : Type*} {e : ι → Fin 3 → E2 × E2} {V : Set E2} (P : Pair e V) {p : E2} (hp : p ∉ V) {i : ι} {k : Fin 3}
    (hi : p ∈ cell (e i)) (hk : cr (e i k).1 (e i k).2 p = 0) : cell (e i) ∪ cell (e (P.pr (i,k)).1) ∈ 𝓝 p := by
  have a : ∀ᶠ x in 𝓝 p, ∀ k' ≠ k, 0 < cr (e i k').1 (e i k').2 x := by
    rw [Filter.eventually_all]; intro k'
    by_cases c : k' = k
    · exact Eventually.of_forall fun _ h => absurd c h
    · filter_upwards [(cr_cont _ _).continuousAt.eventually_const_lt ((P.edge i k p hp hi hk).1 k' c)] with x hx _ using hx
  have b : ∀ᶠ x in 𝓝 p, ∀ m ≠ (P.pr (i,k)).2, 0 < cr (e (P.pr (i,k)).1 m).1 (e (P.pr (i,k)).1 m).2 x := by
    rw [Filter.eventually_all]; intro k'
    by_cases c : k' = (P.pr (i,k)).2
    · exact Eventually.of_forall fun _ h => absurd c h
    · filter_upwards [(cr_cont _ _).continuousAt.eventually_const_lt ((P.edge i k p hp hi hk).2 k' c)] with x hx _ using hx
  filter_upwards [a, b] with x xa xb
  rcases le_total 0 (cr (e i k).1 (e i k).2 x) with s | s
  · refine .inl fun k' => ?_
    by_cases c : k' = k
    · rw [c]; exact s
    · exact (xa k' c).le
  · refine .inr fun k' => ?_
    by_cases c : k' = (P.pr (i,k)).2
    · rw [c, P.sw]; show 0 ≤ cr (e i k).2 (e i k).1 x; rw [cr_sw]; linarith
    · exact (xb k' c).le
/-- gluing maps on the cells -/
theorem Pair.glue {ι : Type*} [Finite ι] {e : ι → Fin 3 → E2 × E2} {V : Set E2} (P : Pair e V) (T : Tile (fun i => cell (e i)) V) {f : ι → E2 → E3}
    (hf : ∀ i, ∀ x ∈ cell (e i), ∀ y ∈ cell (e i), ‖f i x - f i y‖ ≤ ‖x - y‖)
    (ag : ∀ i k p, p ∉ V → p ∈ cell (e i) → cr (e i k).1 (e i k).2 p = 0 → f (P.pr (i, k)).1 p = f i p) :
    ∃ K : E2 → E3, (∀ i, ∀ x ∈ cell (e i), K x = f i x) ∧ ∀ x y, ‖K x - K y‖ ≤ ‖x - y‖ := by
  classical
  refine T.glue hf fun p hp i hi => ?_
  by_cases h : ∃ k, cr (e i k).1 (e i k).2 p = 0
  · obtain ⟨k, hk⟩ := h
    refine ⟨{i, (P.pr (i,k)).1}, ?_, fun j hj => ?_⟩
    · have := P.nb hp hi hk; simpa using this
    · rcases Finset.mem_insert.1 hj with rfl | hj
      · rfl
      · rw [Finset.mem_singleton.1 hj]; exact ag i k p hp hi hk
  · push Not at h
    have : p ∈ ocell (e i) := fun k => lt_of_le_of_ne (hi k) (h k).symm
    refine ⟨{i}, ?_, fun j hj => by rw [Finset.mem_singleton.1 hj]⟩
    filter_upwards [(ocell_open _).mem_nhds this] with x hx
    simp only [Finset.mem_singleton, iUnion_iUnion_eq_left]; exact fun k => (hx k).le
end Crumple
