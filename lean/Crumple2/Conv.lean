import Crumple2.TrL
/-! # Every cell of the cascade is one of the triangles or a piece of the plate -/
open Real Set Filter Topology MeasureTheory
noncomputable section
namespace Crumple.Casc
open Vt
def EFv (u : Vt) : Prop := ∃ j, u = .E j ∨ u = .F j
def Cvr (u v w : Vt) : Prop := Tr u v w ∨ (EFv u ∧ EFv v ∧ EFv w)
def Cvp (c d : Vt × Vt) : Prop := Cvr (tri c d 0) (tri c d 1) (tri c d 2)
lemma cvL {u v w : Vt} (h : Cvr u v w) : Cvp (u, v) (u, w) := by unfold Cvp tri; rw [if_pos rfl]; exact h
lemma cvR {u v w : Vt} (h : Cvr u w v) (n : u ≠ v) : Cvp (u, w) (v, w) := by unfold Cvp tri; rw [if_neg n]; exact h
lemma Cvr.a {u v w : Vt} (h : Tr0 u v w) : Cvr u v w := .inl (.inl h)
lemma Cvr.b {u v w : Vt} (h : Tr0 v w u) : Cvr u v w := .inl (.inr (.inl h))
lemma Cvr.c {u v w : Vt} (h : Tr0 w u v) : Cvr u v w := .inl (.inr (.inr h))
lemma evE (j) : EFv (E j) := ⟨j, .inl rfl⟩
lemma evF (j) : EFv (F j) := ⟨j, .inr rfl⟩
macro "evx" : tactic => `(tactic| exact .inr ⟨by first | exact evE _ | exact evF _, by first | exact evE _ | exact evF _, by first | exact evE _ | exact evF _⟩)
macro "ctx" : tactic => `(tactic| first | exact .a (.b3e _ _ (.inl (by omega))) | exact .a (.b3e _ _ (.inr (by omega))) | exact .b (.b3e _ _ (.inl (by omega))) | exact .b (.b3e _ _ (.inr (by omega))) | exact .c (.b3e _ _ (.inl (by omega))) | exact .c (.b3e _ _ (.inr (by omega))) | exact .a (by constructor) | exact .b (by constructor) | exact .c (by constructor) | evx)
macro "cvx" : tactic => `(tactic| first | exact cvL (by ctx) | exact cvR (by ctx) (by simp))
namespace Cas
variable {b ν : ℝ} (S : Cas b ν)
def Ch (Q : Win S.p S.ok) : Prop := List.IsChain Cvp (Q.a :: Q.L)
macro "chx" : tactic => `(tactic| (simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]; and_intros <;> cvx))
lemma c1z : S.Ch S.w1z := by unfold Ch w1z; chx
lemma c1s (j) : S.Ch (S.w1s j) := by unfold Ch w1s; chx
lemma c2z : S.Ch S.w2z := by unfold Ch w2z; chx
lemma c2s (j) : S.Ch (S.w2s j) := by unfold Ch w2s; chx
lemma c3 (j) : S.Ch (S.w3 j) := by unfold Ch w3; rcases j with _ | j <;> simp only [lc, la] <;> chx
lemma c4 (j) : S.Ch (S.w4 j) := by unfold Ch w4; rcases j with _ | j <;> simp only [lc, la] <;> chx
lemma c5 (j) : S.Ch (S.w5 j) := by unfold Ch w5; rcases j with _ | j <;> simp only [lc, la] <;> chx
lemma c6 (j) : S.Ch (S.w6 j) := by unfold Ch w6; chx
lemma cs (j m) : S.Ch (S.s1 j (m+1)) ∧ S.Ch (S.s2 j (m+1)) ∧ S.Ch (S.s3 j (m+1)) ∧ S.Ch (S.s4 j (m+1)) := by
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' m
  · have e1 : q j (2*k+1) = A' j k := Cas.qO j k
    have e2 : q j (2*k+1+1) = B' j (k+1) := Cas.qEs j k
    unfold Ch s1 s2 s3 s4; simp only [e1, e2]; refine ⟨?_, ?_, ?_, ?_⟩ <;> chx
  · have e1 : q j (2*k+1+1) = B' j (k+1) := Cas.qEs j k
    have e2 : q j (2*k+1+1+1) = A' j (k+1) := Cas.qOs j k
    unfold Ch s1 s2 s3 s4; simp only [e1, e2]; refine ⟨?_, ?_, ?_, ?_⟩ <;> chx
lemma cst (j m : ℕ) (i : ℕ) : S.Ch (S.st j m i) := by
  rcases m with _ | m
  · rcases i with _ | _ | _ | _ | _ | i
    · rcases j with _ | j; exacts [S.c1z, S.c1s j]
    · rcases j with _ | j; exacts [S.c2z, S.c2s j]
    exacts [S.c3 j, S.c4 j, S.c5 j, S.c6 j]
  · obtain ⟨a, b, c, d⟩ := S.cs j m
    rcases i with _ | _ | _ | i
    exacts [a, b, c, d]
/-- every cell is one of the triangles or a piece of the plate -/
theorem cvr (i : S.cx.ι) : Cvr (S.cx.T i 0) (S.cx.T i 1) (S.cx.T i 2) := by
  obtain ⟨⟨j, m, k, hk⟩, n, hn⟩ := i
  have h := S.cst j m k
  have h1 : n + 1 < ((S.st j m k).a :: (S.st j m k).L).length := by simpa using hn
  have := List.isChain_iff_getElem.1 h n h1
  show Cvp ((S.st j m k).e n) ((S.st j m k).e (n+1))
  unfold Win.e; rw [List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ (by omega)]; exact this
/-- a point of the cascade in a triangle -/
theorem cov3 {z : E2} (h : z ∈ S.dom) : ∃ u v w, Cvr u v w ∧ (S.ok u v ∧ S.ok v w ∧ S.ok w u) ∧ ∃ α β γ : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ ∧ α + β + γ = 1 ∧ z = α • S.p u + β • S.p v + γ • S.p w ∧
    ∀ f : Vt → E3, S.cx.map f z = α • f u + β • f v + γ • f w := by
  have h' := h; rw [S.cx.cover] at h'
  obtain ⟨i, hi⟩ := mem_iUnion.1 h'
  have m := fun f : Vt → E3 => S.cx.map_eq f hi
  have n := S.cx.nonneg i z hi
  have h0 := S.cx.area i
  have s1 : ∑ k, bc S.p (S.cx.T i) z k = 1 := by
    simp only [Fin.sum_univ_three, bc, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [← add_div, ← add_div, div_eq_one_iff_eq h0]; unfold tar area; ring
  have s2 : z = ∑ k, bc S.p (S.cx.T i) z k • S.p (S.cx.T i k) := by
    ext n
    fin_cases n
    all_goals
      simp [Fin.sum_univ_three, bc]
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, ← add_div, eq_div_iff h0]
      unfold tar area; ring
  simp only [Fin.sum_univ_three] at m s1 s2
  exact ⟨_, _, _, S.cvr i, ⟨S.cx_edges i 0 1, S.cx_edges i 1 2, S.cx_edges i 2 0⟩, _, _, _, n 0, n 1, n 2, s1, s2, m⟩
end Cas
end Crumple.Casc
