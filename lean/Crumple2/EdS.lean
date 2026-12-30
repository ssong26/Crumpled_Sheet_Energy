import Crumple2.VxG
/-! # The edges of the whole surface; the vertices at the edge of the hole -/
open Real Set Filter Topology MeasureTheory
open scoped InnerProductSpace
noncomputable section
namespace Crumple
open Crumple.Star Casc RL
namespace Sys
variable {S : Star} {Y : Sys S} {θ l : ℝ} {M : ℕ} {c₀ c B lam : ℝ} {hS : S.Cls c θ l} {H : Y.Ok M c₀ c B lam θ l hS} {K : E2 → E3} {A F : Y.J → AI}
abbrev CE (H : Y.Ok M c₀ c B lam θ l hS) (i : Y.J × Fin 4) : Set E2 := cell (Lad.ed H.su (xG θ l) xH hh i)
/-- cells through an edge point -/
theorem Ok.jG (H : Y.Ok M c₀ c B lam θ l hS) (hL : Big B lam) (j : Y.J) {i : Y.J × Fin 4} (h : xG θ l j ∈ CE H i) :
    i = (j,0) ∨ i = (j,1) ∨ i = (j,2) ∨ i = (H.su.symm j, 0) ∨ i = (H.su.symm j, 2) := by
  classical
  obtain ⟨K, A, F, Q⟩ := H.glu hL
  obtain ⟨s1, h1, s2, h2, s3, h3, s4, h4, P⟩ := H.at_ex hL j
  have L := H.lad hL
  have sp := H.su.apply_symm_apply j
  let X := VG hL Q j P
  have q : ∀ i : Fin 5, X.q i = qG H j i := fun i => AG_q j P i
  have nb := X.nb (X.val (H.ST_tge hL Q)) (CE H) {(j,0), (j,1), (j,2), (H.su.symm j, 0), (H.su.symm j, 2)}
    (![(j,1), (j,2), (j,0), (H.su.symm j, 0), (H.su.symm j, 2)] : Fin 5 → Y.J × Fin 4) (fun (v : Fin 5) => by fin_cases v <;> simp) (fun (v : Fin 5) α β γ a b c s => by
      have q1 := q v; have q2 : X.q (X.S.nx v) = qG H j (v+1) := q (v+1)
      rw [q1, q2]
      fin_cases v
      · exact L.lcell j 1 a b c s
      · exact L.lcell j 2 a b c s
      · have := L.lcell j 0 c a b (by linarith); rw [add_assoc, add_comm] at this; exact this
      · have := L.lcell (H.su.symm j) 0 b c a (by linarith); simp only [Lad.lv, sp, Matrix.cons_val_zero] at this
        rw [add_comm] at this; rw [add_assoc]; exact this
      · have := L.lcell (H.su.symm j) 2 b c a (by linarith); simp only [Lad.lv, sp, Matrix.cons_val] at this
        rw [add_comm] at this; rw [add_assoc]; exact this)
  have := (H.ltile hL).only nb h
  simpa using this
section
variable (hL : Big B lam)
include hL
lemma Ok.sG (H : Y.Ok M c₀ c B lam θ l hS) (j : Y.J) (i : Fin 3) : xG θ l j ∈ CE H (j, i.castSucc) := by
  have := (H.lad hL).lcell1 j i; fin_cases i; exacts [this.2.1, this.1, this.1]
lemma Ok.sG' (H : Y.Ok M c₀ c B lam θ l hS) (j : Y.J) : xG θ l (H.su j) ∈ CE H (j, 0) ∧ xG θ l (H.su j) ∈ CE H (j, 2) := ⟨((H.lad hL).lcell1 j 0).2.2, ((H.lad hL).lcell1 j 2).2.2⟩
lemma Ok.sH (H : Y.Ok M c₀ c B lam θ l hS) (j : Y.J) : xH j ∈ CE H (j, 1) ∧ xH (H.su j) ∈ CE H (j,1) ∧ xH (H.su j) ∈ CE H (j,2) := ⟨((H.lad hL).lcell1 j 1).2.1, ((H.lad hL).lcell1 j 1).2.2, ((H.lad hL).lcell1 j 2).2.1⟩
lemma Ok.sH3 (H : Y.Ok M c₀ c B lam θ l hS) (j : Y.J) : xH j ∈ CE H (j, 3) ∧ xH (H.su j) ∈ CE H (j,3) := by
  have L := H.lad hL
  constructor
  · intro m; fin_cases m
    · exact (cr_l _ _).ge
    · exact (cr_r _ _).ge
    · exact (L.g5 j).le
  · intro m; fin_cases m
    · exact (L.g4 j).le
    · exact (cr_l _ _).ge
    · exact (cr_r _ _).ge
lemma Ok.injG (H : Y.Ok M c₀ c B lam θ l hS) {j j' : Y.J} (e : xG θ l j = xG θ l j') : j = j' := by
  have := H.jG hL j (i := (j',1)) (e ▸ H.sG hL j' 1)
  simp at this; exact this.symm
lemma Ok.GnH (H : Y.Ok M c₀ c B lam θ l hS) (j j' : Y.J) : xG θ l j ≠ xH j' := fun e => by
  have := H.jG hL j (i := (j',3)) (e ▸ (H.sH3 hL j').1); simp at this
lemma Ok.Gn0 (H : Y.Ok M c₀ c B lam θ l hS) (j : Y.J) : xG θ l j ≠ 0 := fun e => by
  have := (H.lad hL).g1 j; rw [e] at this; simp [cr, det2] at this
end
/-- the end of the crease of a rung in the bend -/
def xW (j : Y.J) : E2 := Y.xx j.1 (pp (U j) ((Y.R j.1).w j.2) (D j) 0 (N' j))
/-- all edges with a fold; `E v`: the edges of the bends over the ray `v` -/
def ES (H : Y.Ok M c₀ c B lam θ l hS) (E : S.V → E2 → E2 → Prop) (x y : E2) : Prop :=
  (∃ j : Y.J, (x = xG θ l j ∧ y = xG θ l (H.su j)) ∨ (y = xG θ l j ∧ x = xG θ l (H.su j))) ∨
  (∃ j : Y.J, rr j ∧ ((x = 0 ∧ y = xG θ l j) ∨ (y = 0 ∧ x = xG θ l j))) ∨
  (∃ j : Y.J, rr j ∧ ((x = xG θ l j ∧ y = xH j) ∨ (y = xG θ l j ∧ x = xH j))) ∨ ∃ v, E v ((Y.A v).z x) ((Y.A v).z y)
/-- the edges of the bends -/
structure EO (Y : Sys S) (E : S.V → E2 → E2 → Prop) : Prop where
  sym : ∀ {v x y}, E v x y → E v y x
  tri : ∀ {v x y}, E v x y → ∃ z, Y.T v x y z
  left : ∀ {v x y}, E v x y → x 0 ≤ Y.k v/8 → ∃ i : Fin (Y.n v), (Y.R v).r i ∧ x = ph (Y.k v) ((Y.R v).U i) ∧ y = ph (Y.k v) (pp ((Y.R v).U i) ((Y.R v).w i) ((Y.R v).D i) 0 ((Y.R v).N i))
  w : ∀ {v} (i : Fin (Y.n v)), (Y.R v).r i → E v (ph (Y.k v) ((Y.R v).U i)) (ph (Y.k v) (pp ((Y.R v).U i) ((Y.R v).w i) ((Y.R v).D i) 0 ((Y.R v).N i)))
variable {E : S.V → E2 → E2 → Prop}
lemma ES_sym (h : EO Y E) {x y : E2} (e : ES H E x y) : ES H E y x := by
  rcases e with ⟨j, e⟩ | ⟨j, r, e⟩ | ⟨j, r, e⟩ | ⟨v, e⟩
  exacts [.inl ⟨j, e.symm⟩, .inr (.inl ⟨j, r, e.symm⟩), .inr (.inr (.inl ⟨j, r, e.symm⟩)), .inr (.inr (.inr ⟨v, h.sym e⟩))]
/-- an end of an edge of a bend lies in an outer cell -/
lemma EO.cell (h : EO Y E) (H : Y.Ok M c₀ c B lam θ l hS) {v : S.V} {x y : E2} (e : E v ((Y.A v).z x) ((Y.A v).z y)) : ∃ j : Y.J, j.1 = v ∧ j.2.1+1 < Y.n j.1 ∧ x ∈ CE H (j,3) := by
  obtain ⟨z, t⟩ := h.tri e
  rw [← (Y.A v).z_zinv z] at t
  obtain ⟨j, a, b, F⟩ := H.loc_b t (Rp.v1 _ _ _)
  exact ⟨j, a, b, F.c⟩
/-- constant of the classes at the edge of the hole -/
def cG (B lam : ℝ) : ℝ := ((Lg B lam)^6)⁻¹^4/2
theorem Ok.vdG (H : Y.Ok M c₀ c B lam θ l hS) (hL : Big B lam) (Q : Glu H K A F) (h : EO Y E) (j : Y.J) :
    Nonempty (VdL (¬ rr j) (cG B lam) K (ST H) (ES H E) (xG θ l j) 1 (Y.b j.1) (Y.k j.1)) := by
  obtain ⟨s1, h1, s2, h2, s3, h3, s4, h4, P⟩ := H.at_ex hL j
  have sp := H.su.apply_symm_apply j
  let X := VG hL Q j P
  have q : ∀ i : Fin 5, X.q i = qG H j i := fun i => AG_q j P i
  have v := X.val (H.ST_tge hL Q)
  have G := H.grs hL j P
  have p0 : 0 < ((Lg B lam)^6)⁻¹ := by have := Lgp H.B0 H.lam0; positivity
  have CB0 := (gst_mg G (H.blk j.1).b1 (H.blk j.1).k1).cb v p0 (inv_le_one_of_one_le₀ (one_le_pow₀ G.l1))
  exact ⟨{
    X := X
    or := (H.fr j.1).or
    ht := rfl
    hθ := rfl
    hl := rfl
    cb := CB0
    kind := by
      by_cases r : rr j
      · exact .inl (gst_cls G (H.blk j.1).b1 (H.blk j.1).k1 r v)
      · exact .inr ⟨gst_line G r CB0, r⟩
    e1 := fun (i : Fin 5) hi => by
      rw [q i]
      change gre (rr j) i at hi
      fin_cases i
      · exact .inr (.inr (.inl ⟨j, hi, .inl ⟨rfl, rfl⟩⟩))
      · exact hi.elim
      · exact .inl ⟨j, .inl ⟨rfl, rfl⟩⟩
      · exact .inr (.inl ⟨j, hi, .inr ⟨rfl, rfl⟩⟩)
      · exact .inl ⟨H.su.symm j, .inr ⟨rfl, by rw [sp]⟩⟩
    e2 := fun x hx => by
      have key : ∃ i : Fin 5, gre (rr j) i ∧ qG H j i = x := by
        rcases hx with ⟨j', ⟨e, rfl⟩ | ⟨rfl, e⟩⟩ | ⟨j', r, ⟨e, rfl⟩ | ⟨rfl, e⟩⟩ | ⟨j', r, ⟨e, rfl⟩ | ⟨rfl, e⟩⟩ | ⟨v, e⟩
        · obtain rfl := H.injG hL e; exact ⟨2, trivial, rfl⟩
        · obtain rfl := H.injG hL e; exact ⟨4, trivial, by show xG θ l (H.su.symm (H.su j')) = _; rw [Equiv.symm_apply_apply]⟩
        · exact absurd e (H.Gn0 hL j)
        · obtain rfl := H.injG hL e; exact ⟨3, r, rfl⟩
        · obtain rfl := H.injG hL e; exact ⟨0, r, rfl⟩
        · exact absurd e (H.GnH hL _ _)
        · obtain ⟨j', -, -, hc⟩ := h.cell H e
          have := H.jG hL j hc; simp at this
      obtain ⟨i, h1, h2⟩ := key
      exact ⟨i, h1, (q i).trans h2⟩ }⟩
end Sys
end Crumple
