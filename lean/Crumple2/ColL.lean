import Crumple2.Cx
/-! # Columns from lists of creases in which neighbours share an end point -/
open Real Set Filter Topology MeasureTheory
noncomputable section
namespace Crumple
open Finsupp (single)
variable {W : Type*} [DecidableEq W] (p : W → E2)

/-- the triangle spanned by two creases with a common end point -/
def tri (c d : W × W) : Fin 3 → W := if c.1 = d.1 then ![c.1, c.2, d.2] else ![c.1, c.2, d.1]

/-- `d` is directly above `c`, they share an end point; the third edge satisfies `ok` -/
def Adj (ok : W → W → Prop) (c d : W × W) : Prop :=
  (c.1 = d.1 ∧ 0 < area (p c.1) (p c.2) (p d.2) ∧ ok c.2 d.2) ∨
    (c.2 = d.2 ∧ c.1 ≠ d.1 ∧ 0 < area (p c.1) (p c.2) (p d.1) ∧ ok c.1 d.1)

variable {p}
lemma Adj.left {ok : W → W → Prop} {u v w : W} (h : 0 < area (p u) (p v) (p w)) (k : ok v w) : Adj p ok (u, v) (u, w) :=
  Or.inl ⟨rfl, h, k⟩
lemma Adj.right {ok : W → W → Prop} {u v w : W} (h : 0 < area (p u) (p w) (p v)) (k : ok u v) : Adj p ok (u, w) (v, w) := by
  refine Or.inr ⟨rfl, ?_, h, k⟩
  rintro e; simp only at e; subst e; unfold area at h; simp only [sub_self, mul_zero, zero_mul] at h; 
  ring_nf at h; exact lt_irrefl _ h

lemma Adj.tar_pos {ok : W → W → Prop} {c d : W × W} (h : Adj p ok c d) : 0 < tar p (tri c d) := by
  rcases h with ⟨e, h, -⟩ | ⟨-, e, h, -⟩
  · unfold tri; rw [ite_eq_left e]; exact h
  · unfold tri; rw [ite_eq_right e]; exact h

lemma Adj.mem {ok : W → W → Prop} {c d : W × W} (h : Adj p ok c d) :
    (c.1 ∈ range (tri c d) ∧ c.2 ∈ range (tri c d)) ∧ d.1 ∈ range (tri c d) ∧ d.2 ∈ range (tri c d) := by
  rcases h with ⟨e, -, -⟩ | ⟨e', e, -, -⟩
  · unfold tri; rw [ite_eq_left e]
    exact ⟨⟨⟨0, rfl⟩, ⟨1, rfl⟩⟩, ⟨0, e⟩, ⟨2, rfl⟩⟩
  · unfold tri; rw [ite_eq_right e]
    exact ⟨⟨⟨0, rfl⟩, ⟨1, rfl⟩⟩, ⟨2, rfl⟩, ⟨1, e'⟩⟩

lemma Adj.le {ok : W → W → Prop} {c d : W × W} (h : Adj p ok c d) (hc : p c.1 0 < p c.2 0) (hd : p d.1 0 < p d.2 0) {x : ℝ}
    (h0 : p c.1 0 ≤ x) (h1 : x ≤ p c.2 0) : eh p c x ≤ eh p d x := by
  let c' : Cr := ⟨p c.1, p c.2, 0, 0, hc⟩
  let d' : Cr := ⟨p d.1, p d.2, 0, 0, hd⟩
  rcases h with ⟨e, h, -⟩ | ⟨e, -, h, -⟩
  · exact Cr.le_of_left (c := c') (d := d') (congrArg p e) h.le h0
  · exact Cr.le_of_right (c := c') (d := d') (congrArg p e) h.le h1

lemma Adj.edges {ok : W → W → Prop} (sy : ∀ u v, ok u v → ok v u) (re : ∀ u, ok u u) {c d : W × W} (h : Adj p ok c d)
    (hc : ok c.1 c.2) (hd : ok d.1 d.2) (k l : Fin 3) : ok (tri c d k) (tri c d l) := by
  rcases h with ⟨e, -, h⟩ | ⟨e', e, -, h⟩
  · unfold tri; rw [ite_eq_left e]; rw [← e] at hd
    fin_cases k <;> fin_cases l
    exacts [re _, hc, hd, sy _ _ hc, re _, h, sy _ _ hd, sy _ _ h, re _]
  · unfold tri; rw [ite_eq_right e]; rw [← e'] at hd
    fin_cases k <;> fin_cases l
    exacts [re _, hc, h, sy _ _ hc, re _, sy _ _ hd, sy _ _ h, hd, re _]

/-- a window given by a list -/
structure Win (p : W → E2) (ok : W → W → Prop) where
  a : W × W
  L : List (W × W)
  x₀ : ℝ
  x₁ : ℝ
  ne : L ≠ []
  lt : x₀ < x₁
  chain : List.IsChain (Adj p ok) (a :: L)
  rng : ∀ e ∈ a :: L, p e.1 0 ≤ x₀ ∧ x₁ ≤ p e.2 0 ∧ ok e.1 e.2

namespace Win
variable {ok : W → W → Prop} (Q : Win p ok)
def e (i : ℕ) : W × W := (Q.a :: Q.L).getD i Q.a
lemma e_mem (i : ℕ) : Q.e i ∈ Q.a :: Q.L := by
  unfold e
  rcases lt_or_ge i (Q.a :: Q.L).length with h | h
  · rw [List.getD_eq_getElem _ _ h]; exact List.getElem_mem h
  · rw [List.getD_eq_default _ _ h]; exact List.mem_cons_self
lemma e_adj {i : ℕ} (hi : i < Q.L.length) : Adj p ok (Q.e i) (Q.e (i+1)) := by
  have h1 : i + 1 < (Q.a :: Q.L).length := by simpa using hi
  unfold e
  rw [List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ (by omega)]
  exact List.isChain_iff_getElem.1 Q.chain i h1
lemma e_lt (i : ℕ) : p (Q.e i).1 0 < p (Q.e i).2 0 := by
  have := Q.rng _ (Q.e_mem i); exact this.1.trans_lt (Q.lt.trans_le this.2.1)

def col : Col p Q.L.length Q.x₀ Q.x₁ where
  c := Q.e
  T i := tri (Q.e i) (Q.e (i+1))
  pos := List.length_pos_iff.2 Q.ne
  lt := Q.lt
  cl i _ := (Q.rng _ (Q.e_mem i)).1
  cr i _ := (Q.rng _ (Q.e_mem i)).2.1
  area i hi := (Q.e_adj hi).tar_pos.ne'
  mem i hi := (Q.e_adj hi).mem
  le i hi x hx := (Q.e_adj hi).le (Q.e_lt i) (Q.e_lt _) ((Q.rng _ (Q.e_mem i)).1.trans hx.1) (hx.2.trans (Q.rng _ (Q.e_mem i)).2.1)

lemma edges (sy : ∀ u v, ok u v → ok v u) (re : ∀ u, ok u u) (i : Fin Q.L.length) (k l : Fin 3) :
    ok (Q.col.cx.T i k) (Q.col.cx.T i l) :=
  (Q.e_adj i.2).edges sy re (Q.rng _ (Q.e_mem i)).2.2 (Q.rng _ (Q.e_mem _)).2.2 k l

/-- The point lies on a crease of the list: its coordinates. -/
lemma on_crease {i : Fin Q.L.length} {z : E2} (hz : z ∈ Q.col.cx.K i) {c : W × W} (hc : c ∈ Q.a :: Q.L) (h : z 1 = eh p c (z 0)) :
    tb p (Q.col.cx.T i) z = erep c.1 c.2 (es p c (z 0)) := by
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hc
  have ek : Q.e k = (Q.a :: Q.L)[k] := List.getD_eq_getElem _ _ hk
  rw [← ek] at h ⊢
  have hk' : k ≤ Q.L.length := by simp at hk; omega
  have hx : z 0 ∈ Icc Q.x₀ Q.x₁ := ⟨hz.1, hz.2.1⟩
  have hi := i.2
  rcases le_or_gt k i with hki | hki
  · have e1 : z 1 = eh p (Q.e i) (z 0) :=
      le_antisymm (h.trans_le (Q.col.mono hki hi.le hx)) hz.2.2.1
    exact (Q.col.on_low hi e1).trans (Q.col.chain hki hi.le hx h e1).symm
  · have e1 : z 1 = eh p (Q.e (i+1)) (z 0) :=
      le_antisymm hz.2.2.2 ((Q.col.mono hki hk' hx).trans h.ge)
    exact (Q.col.on_high hi e1).trans (Q.col.chain hki hk' hx e1 h)

/-- two windows with a common crease through the point agree there -/
lemma agree_crease (Q' : Win p ok) {c : W × W} (h1 : c ∈ Q.a :: Q.L) (h2 : c ∈ Q'.a :: Q'.L) {z : E2} (h : z 1 = eh p c (z 0))
    {i j} (hi : z ∈ Q.col.cx.K i) (hj : z ∈ Q'.col.cx.K j) : tb p (Q.col.cx.T i) z = tb p (Q'.col.cx.T j) z := by
  rw [Q.on_crease hi h1 h, Q'.on_crease hj h2 h]

lemma eh_left {c : W × W} (h : p c.1 0 < p c.2 0) : eh p c (p c.1 0) = p c.1 1 ∧ erep c.1 c.2 (es p c (p c.1 0)) = single c.1 (1:ℝ) := by
  simp [eh, es, erep]
lemma eh_right {c : W × W} (h : p c.1 0 < p c.2 0) : eh p c (p c.2 0) = p c.2 1 ∧ erep c.1 c.2 (es p c (p c.2 0)) = single c.2 (1:ℝ) := by
  have : es p c (p c.2 0) = 1 := div_self (sub_pos.2 h).ne'
  simp [eh, erep, this]

/-- a vertex met by a window has the coordinates of a vertex -/
lemma on_vertex {i : Fin Q.L.length} {z : E2} (hz : z ∈ Q.col.cx.K i) {v : W} (hv : ∃ c ∈ Q.a :: Q.L, c.1 = v ∨ c.2 = v) (h : z = p v) :
    tb p (Q.col.cx.T i) z = single v (1:ℝ) := by
  obtain ⟨c, hc, h'⟩ := hv
  have r := Q.rng _ hc
  have lt : p c.1 0 < p c.2 0 := r.1.trans_lt (Q.lt.trans_le r.2.1)
  rcases h' with rfl | rfl
  · obtain ⟨a, b⟩ := eh_left lt
    rw [Q.on_crease hz hc (by rw [h]; exact a.symm), h]; exact b
  · obtain ⟨a, b⟩ := eh_right lt
    rw [Q.on_crease hz hc (by rw [h]; exact a.symm), h]; exact b

/-- the same triangle gives the same coordinates, whatever the order of its vertices -/
lemma _root_.Crumple.Rep.mono {T T' : Fin 3 → W} (h : range T ⊆ range T') {z : E2} {β : W →₀ ℝ} (hr : Rep p T z β) : Rep p T' z β := by
  obtain ⟨c, c1, h1, h2⟩ := hr
  choose f hf using fun k => h (mem_range_self k)
  refine ⟨fun m => ∑ k with f k = m, c k, ?_, ?_, ?_⟩
  · rw [Finset.sum_fiberwise]; exact c1
  · rw [h1, ← Finset.sum_fiberwise Finset.univ f]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.sum_smul]; refine Finset.sum_congr rfl fun k hk => ?_
    rw [← (Finset.mem_filter.1 hk).2, hf]
  · rw [h2, ← Finset.sum_fiberwise Finset.univ f]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.sum_smul]; refine Finset.sum_congr rfl fun k hk => ?_
    rw [← (Finset.mem_filter.1 hk).2, hf]

/-- both creases pass the abscissa `x` at the same place: equal, or with a common end point there -/
def Same (p : W → E2) (x : ℝ) (c d : W × W) : Prop :=
  c = d ∨ ∃ v, p v 0 = x ∧ (c.1 = v ∨ c.2 = v) ∧ (d.1 = v ∨ d.2 = v)
lemma Same.eh {x : ℝ} {c d : W × W} (h : Same p x c d) (hc : p c.1 0 < p c.2 0) (hd : p d.1 0 < p d.2 0) : eh p c x = eh p d x := by
  rcases h with rfl | ⟨v, rfl, h1, h2⟩
  · rfl
  · have : ∀ c : W × W, p c.1 0 < p c.2 0 → (c.1 = v ∨ c.2 = v) → Crumple.eh p c (p v 0) = p v 1 := by
      rintro c hc (rfl | rfl)
      · exact (eh_left hc).1
      · exact (eh_right hc).1
    rw [this c hc h1, this d hd h2]
def ends (c d : W × W) : Set W := {c.1, c.2, d.1, d.2}
lemma _root_.Crumple.Adj.ends {c d : W × W} (h : Adj p ok c d) : range (tri c d) = ends c d := by
  rcases h with ⟨e, -, -⟩ | ⟨e', e, -, -⟩
  · unfold tri Win.ends; rw [ite_eq_left e]; ext v; simp [e, eq_comm]; tauto
  · unfold tri Win.ends; rw [ite_eq_right e]; ext v; simp [Fin.exists_fin_succ, e', eq_comm]; tauto

/-- all coordinates given by the two windows at `z` are equal -/
def Agr (Q Q' : Win p ok) (z : E2) : Prop :=
  ∀ (i : Fin Q.L.length) (j : Fin Q'.L.length), z ∈ Q.col.cx.K i → z ∈ Q'.col.cx.K j → tb p (Q.col.cx.T i) z = tb p (Q'.col.cx.T j) z
lemma Agr.symm {Q Q' : Win p ok} {z : E2} (h : Agr Q Q' z) : Agr Q' Q z := fun i j hi hj => (h j i hj hi).symm
lemma Agr.refl (Q : Win p ok) (z : E2) : Agr Q Q z := fun i j hi hj => Q.col.cx.agree i j z hi hj
lemma Agr.trans {Q Q' Q'' : Win p ok} {z : E2} (h : Agr Q Q' z) (h' : Agr Q' Q'' z) (hz : z ∈ Q'.col.region) : Agr Q Q'' z := by
  intro i j hi hj
  obtain ⟨k, hk, hz⟩ := Q'.col.cover hz
  exact (h i ⟨k, hk⟩ hi hz).trans (h' ⟨k, hk⟩ j hz hj)
lemma Agr.crease {Q Q' : Win p ok} {c : W × W} (h1 : c ∈ Q.a :: Q.L) (h2 : c ∈ Q'.a :: Q'.L) {z : E2} (h : z 1 = eh p c (z 0)) : Agr Q Q' z :=
  fun _ _ hi hj => Q.agree_crease Q' h1 h2 h hi hj

/-- Neighbouring windows: `F a` are the windows to the right of `Q`. Every triangle between consecutive creases of `Q`
continues in some `F a`, or it closes at a vertex which some `F a` meets. -/
def Next {ι : Type*} (Q : Win p ok) (F : ι → Win p ok) : Prop :=
  ∀ i < Q.L.length, (∃ a, ∃ k < (F a).L.length, ends (Q.e i) (Q.e (i+1)) ⊆ ends ((F a).e k) ((F a).e (k+1)) ∧
      Same p Q.x₁ (Q.e i) ((F a).e k) ∧ Same p Q.x₁ (Q.e (i+1)) ((F a).e (k+1))) ∨
    ((Q.e i).2 = (Q.e (i+1)).2 ∧ p (Q.e i).2 0 = Q.x₁ ∧ ∃ a, ∃ c ∈ (F a).a :: (F a).L, c.1 = (Q.e i).2 ∨ c.2 = (Q.e i).2)

lemma agr_next {ι : Type*} {Q : Win p ok} {F : ι → Win p ok} (hN : Next Q F) (hx : ∀ a, Q.x₁ = (F a).x₀) {z : E2}
    (hF : ∀ a b, Agr (F a) (F b) z) (a : ι) : Agr Q (F a) z := by
  intro i j hi hj
  have zx : z 0 = Q.x₁ := le_antisymm hi.2.1 ((hx a).trans_le hj.1)
  rcases hN i.1 i.2 with ⟨b, k, hk, e1, e2, e3⟩ | ⟨e, ex, b, hc⟩
  · have s1 := e2.eh (Q.e_lt _) ((F b).e_lt _)
    have s2 := e3.eh (Q.e_lt _) ((F b).e_lt _)
    have hk' : z ∈ (F b).col.cx.K ⟨k, hk⟩ := by
      refine ⟨by rw [zx, hx b], by rw [zx, hx b]; exact (F b).lt.le, ?_, ?_⟩
      · show eh p ((F b).e k) _ ≤ _; rw [zx, ← s1, ← zx]; exact hi.2.2.1
      · show _ ≤ eh p ((F b).e (k+1)) _; rw [zx, ← s2, ← zx]; exact hi.2.2.2
    rw [← hF b a ⟨k, hk⟩ j hk' hj]
    have m : range (tri (Q.e i.1) (Q.e (i.1+1))) ⊆ range (tri ((F b).e k) ((F b).e (k+1))) := by
      rw [(Q.e_adj i.2).ends, ((F b).e_adj hk).ends]; exact e1
    exact ((tb_rep (Q.e_adj i.2).tar_pos.ne' z).mono m).unique ((F b).e_adj hk).tar_pos.ne' (tb_rep ((F b).e_adj hk).tar_pos.ne' z)
  · have a1 : eh p (Q.e i.1) (z 0) = p (Q.e i.1).2 1 := by rw [zx, ← ex]; exact (eh_right (Q.e_lt i.1)).1
    have a2 : eh p (Q.e (i.1+1)) (z 0) = p (Q.e i.1).2 1 := by rw [zx, ← ex, e]; exact (eh_right (Q.e_lt (i.1+1))).1
    have zv : z = p (Q.e i.1).2 := by
      have z1 : z 1 = p (Q.e i.1).2 1 := le_antisymm (hi.2.2.2.trans a2.le) (a1.symm.le.trans hi.2.2.1)
      rw [← pt_eta z, zx, ← ex, z1, pt_eta]
    obtain ⟨c, hc, hcv⟩ := hc
    have cl := (F b).rng c hc
    have clt : p c.1 0 < p c.2 0 := cl.1.trans_lt ((F b).lt.trans_le cl.2.1)
    have zc : z 1 = eh p c (z 0) := by
      rcases hcv with h | h
      · rw [zv, ← h]; exact (eh_left clt).1.symm
      · rw [zv, ← h]; exact (eh_right clt).1.symm
    have zr : z ∈ (F b).col.region := by
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hc
      have ek : (F b).e k = ((F b).a :: (F b).L)[k] := List.getD_eq_getElem _ _ hk
      have hk' : k ≤ (F b).L.length := by simp at hk; omega
      have zI : z 0 ∈ Icc (F b).x₀ (F b).x₁ := ⟨by rw [zx, hx b], by rw [zx, hx b]; exact (F b).lt.le⟩
      rw [← ek] at zc
      exact ⟨zI.1, zI.2, ((F b).col.mono (Nat.zero_le _) hk' zI).trans zc.ge, zc.le.trans ((F b).col.mono hk' le_rfl zI)⟩
    obtain ⟨k, hk, hz⟩ := (F b).col.cover zr
    rw [← hF b a ⟨k, hk⟩ j hz hj, (F b).on_vertex (i := ⟨k, hk⟩) hz ⟨c, hc, hcv⟩ zv]
    exact Q.on_vertex hi ⟨Q.e i.1, Q.e_mem i.1, Or.inr rfl⟩ zv
end Win
end Crumple
#print axioms Crumple.Win.agr_next
