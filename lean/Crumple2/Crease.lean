import Crumple2.Window
/-! # Windows from lists of creases, and gluing of consecutive windows -/
open Real Set Filter Topology
noncomputable section
namespace Crumple

/-- a crease: a segment from `P` to `Q`, to the right, with images `U`, `V` -/
structure Cr where
  P : E2
  Q : E2
  U : E3
  V : E3
  lt : P 0 < Q 0

namespace Cr
variable (c d : Cr)
def s (x : ℝ) : ℝ := (x - c.P 0) / (c.Q 0 - c.P 0)
/-- height at abscissa `x` -/
def h (x : ℝ) : ℝ := (1 - c.s x) * c.P 1 + c.s x * c.Q 1
def v (x : ℝ) : E3 := (1 - c.s x) • c.U + c.s x • c.V

lemma ne : c.Q 0 - c.P 0 ≠ 0 := sub_ne_zero.2 c.lt.ne'
lemma s_eq (x : ℝ) : (1 - c.s x) * c.P 0 + c.s x * c.Q 0 = x := by
  have := c.ne; unfold s; field_simp; ring
lemma pt_eq (x : ℝ) : pt x (c.h x) = (1 - c.s x) • c.P + c.s x • c.Q := by
  have := c.s_eq x
  ext i; fin_cases i
  · simp [pt]; linarith
  · simp [pt, h]
lemma s_left : c.s (c.P 0) = 0 := by simp [s]
lemma s_right : c.s (c.Q 0) = 1 := by unfold s; exact div_self c.ne
@[simp] lemma h_left : c.h (c.P 0) = c.P 1 := by simp [h, s_left]
@[simp] lemma h_right : c.h (c.Q 0) = c.Q 1 := by simp [h, s_right]
@[simp] lemma v_left : c.v (c.P 0) = c.U := by simp [v, s_left]
@[simp] lemma v_right : c.v (c.Q 0) = c.V := by simp [v, s_right]

/-- the four end points of two creases have the same mutual distances on paper and in space -/
def Iso : Prop := ∀ k k' : Fin 4, ‖![c.P, c.Q, d.P, d.Q] k - ![c.P, c.Q, d.P, d.Q] k'‖
    = ‖![c.U, c.V, d.U, d.V] k - ![c.U, c.V, d.U, d.V] k'‖

variable {c d}
/-- it is enough to have the six distances -/
lemma Iso.mk (h1 : ‖c.P - c.Q‖ = ‖c.U - c.V‖) (h2 : ‖c.P - d.P‖ = ‖c.U - d.U‖) (h3 : ‖c.P - d.Q‖ = ‖c.U - d.V‖)
    (h4 : ‖c.Q - d.P‖ = ‖c.V - d.U‖) (h5 : ‖c.Q - d.Q‖ = ‖c.V - d.V‖) (h6 : ‖d.P - d.Q‖ = ‖d.U - d.V‖) : Iso c d := by
  intro k k'
  have R : ∀ {a b : E2} {u v : E3}, ‖a - b‖ = ‖u - v‖ → ‖b - a‖ = ‖v - u‖ := fun h =>
    (norm_sub_rev _ _).trans (h.trans (norm_sub_rev _ _))
  have Z : ∀ (a : E2) (u : E3), ‖a - a‖ = ‖u - u‖ := fun a u => by rw [sub_self, sub_self, norm_zero, norm_zero]
  fin_cases k <;> fin_cases k'
  exacts [Z _ _, h1, h2, h3, R h1, Z _ _, h4, h5, R h2, R h4, Z _ _, h6, R h3, R h5, R h6, Z _ _]

variable (c d) in
lemma rel1 (x : ℝ) : CellRel ![c.P, c.Q, d.P, d.Q] ![c.U, c.V, d.U, d.V] (pt x (c.h x)) (c.v x) := by
  refine ⟨![1 - c.s x, c.s x, 0, 0], ?_, ?_, ?_⟩
  · simp [Fin.sum_univ_four]
  · rw [c.pt_eq]; simp [Fin.sum_univ_four]
  · simp [Fin.sum_univ_four, v]
variable (c d) in
lemma rel2 (x : ℝ) : CellRel ![c.P, c.Q, d.P, d.Q] ![c.U, c.V, d.U, d.V] (pt x (d.h x)) (d.v x) := by
  refine ⟨![0, 0, 1 - d.s x, d.s x], ?_, ?_, ?_⟩
  · simp [Fin.sum_univ_four]
  · rw [d.pt_eq]; simp [Fin.sum_univ_four]
  · simp [Fin.sum_univ_four, v]

/-- signed area on paper -/
def _root_.Crumple.area (P Q R : E2) : ℝ := (Q 0 - P 0) * (R 1 - P 1) - (Q 1 - P 1) * (R 0 - P 0)

/-- creases starting at the same point -/
lemma le_of_left (hP : c.P = d.P) (ha : 0 ≤ area c.P c.Q d.Q) {x : ℝ} (hx : c.P 0 ≤ x) : c.h x ≤ d.h x := by
  have a := c.lt
  have b := d.lt
  rw [← hP] at b
  have a' := sub_pos.2 a
  have b' := sub_pos.2 b
  have e : d.h x - c.h x = (x - c.P 0) * area c.P c.Q d.Q / ((c.Q 0 - c.P 0) * (d.Q 0 - c.P 0)) := by
    unfold h s area; rw [← hP]; field_simp; ring
  have : 0 ≤ d.h x - c.h x := by rw [e]; exact div_nonneg (mul_nonneg (by linarith) ha) (by positivity)
  linarith
/-- creases ending at the same point -/
lemma le_of_right (hQ : c.Q = d.Q) (ha : 0 ≤ area c.P c.Q d.P) {x : ℝ} (hx : x ≤ c.Q 0) : c.h x ≤ d.h x := by
  have a := c.lt
  have b := d.lt
  rw [← hQ] at b
  have a' := sub_pos.2 a
  have b' := sub_pos.2 b
  have e : d.h x - c.h x = (c.Q 0 - x) * area c.P c.Q d.P / ((c.Q 0 - c.P 0) * (c.Q 0 - d.P 0)) := by
    unfold h s area; rw [← hQ]; field_simp; ring
  have : 0 ≤ d.h x - c.h x := by rw [e]; exact div_nonneg (mul_nonneg (by linarith) ha) (by positivity)
  linarith
end Cr

/-- window of a list of creases -/
def Window.ofCr {n : ℕ} (c : ℕ → Cr) (x₀ x₁ : ℝ) (hx : x₀ < x₁) (iso : ∀ i < n, (c i).Iso (c (i+1)))
    (o₀ : ∀ i < n, (c i).h x₀ ≤ (c (i+1)).h x₀) (o₁ : ∀ i < n, (c i).h x₁ ≤ (c (i+1)).h x₁) : Window n where
  x₀ := x₀
  x₁ := x₁
  lt := hx
  l i := (c i).h x₀
  r i := (c i).h x₁
  ul i := (c i).v x₀
  ur i := (c i).v x₁
  hl := o₀
  hr := o₁
  iso i hi := by
    have R : ∀ k : Fin 4, CellRel ![(c i).P, (c i).Q, (c (i+1)).P, (c (i+1)).Q] ![(c i).U, (c i).V, (c (i+1)).U, (c (i+1)).V]
        (![pt x₀ ((c i).h x₀), pt x₀ ((c (i+1)).h x₀), pt x₁ ((c i).h x₁), pt x₁ ((c (i+1)).h x₁)] k)
        (![(c i).v x₀, (c (i+1)).v x₀, (c i).v x₁, (c (i+1)).v x₁] k) := by
      intro k; fin_cases k
      · exact Cr.rel1 (c i) (c (i+1)) x₀
      · exact Cr.rel2 (c i) (c (i+1)) x₀
      · exact Cr.rel1 (c i) (c (i+1)) x₁
      · exact Cr.rel2 (c i) (c (i+1)) x₁
    intro k k'
    exact (CellRel.dist (iso i hi) (R k) (R k')).symm

/-- the graph of a crease in the window -/
lemma Window.ofCr_hgt {n : ℕ} {c : ℕ → Cr} {x₀ x₁ : ℝ} {hx iso o₀ o₁} (i : ℕ) (x : ℝ) :
    (Window.ofCr (n := n) c x₀ x₁ hx iso o₀ o₁).hgt i x = (c i).h x := by
  have a := (c i).ne
  have b := sub_ne_zero.2 hx.ne'
  unfold Window.hgt Window.lam Window.ofCr Cr.h Cr.s
  simp only
  field_simp; ring

lemma Window.ofCr_val {n : ℕ} {c : ℕ → Cr} {x₀ x₁ : ℝ} {hx iso o₀ o₁} (i : ℕ) (x : ℝ) :
    (Window.ofCr (n := n) c x₀ x₁ hx iso o₀ o₁).val i x = (c i).v x := by
  set W := Window.ofCr (n := n) c x₀ x₁ hx iso o₀ o₁
  have b := sub_ne_zero.2 hx.ne'
  have e : (c i).s x = (1 - W.lam x) * (c i).s x₀ + W.lam x * (c i).s x₁ := by
    have a := (c i).ne
    show _ = (1 - (x - x₀)/(x₁ - x₀)) * _ + (x - x₀)/(x₁ - x₀) * _
    unfold Cr.s; field_simp; ring
  show (1 - W.lam x) • (c i).v x₀ + W.lam x • (c i).v x₁ = _
  unfold Cr.v; rw [e]; module

namespace Window
variable {n m : ℕ} (W : Window n) (W' : Window m)

lemma x₁_mem : W.x₀ ≤ W.x₁ := W.lt.le
lemma lam0 : W.lam W.x₀ = 0 := by simp [lam]
lemma lam1 : W.lam W.x₁ = 1 := div_self (sub_ne_zero.2 W.lt.ne')

/-- two windows agree on their common vertical side if every nondegenerate interval of the first one is an interval
of the second one with the same images -/
lemma agree (hx : W.x₁ = W'.x₀)
    (hm : ∀ i < n, W.r i < W.r (i+1) → ∃ k < m, W'.l k = W.r i ∧ W'.l (k+1) = W.r (i+1) ∧ W'.ul k = W.ur i ∧ W'.ul (k+1) = W.ur (i+1))
    (hd : ∀ i < n, W.r i = W.r (i+1) → ∃ k ≤ m, W'.l k = W.r i ∧ W'.ul k = W.ur i) (m0 : 0 < m) (n0 : 0 < n)
    {z : E2} (hz : z ∈ W.region) (hzx : z 0 = W.x₁) : W.map z = W'.map z := by
  obtain ⟨i, hi, ht⟩ := W.cover n0 hz
  have hh : ∀ i, W.hgt i W.x₁ = W.r i := fun i => by simp [hgt, lam1]
  have hv : ∀ i, W.val i W.x₁ = W.ur i := fun i => by simp [val, lam1]
  have hh' : ∀ i, W'.hgt i W'.x₀ = W'.l i := fun i => by simp [hgt, lam0]
  have hv' : ∀ i, W'.val i W'.x₀ = W'.ul i := fun i => by simp [val, lam0]
  have t1 := ht.2.2.1
  have t2 := ht.2.2.2
  rw [hzx, hh] at t1 t2
  have hz' : z = pt W.x₁ (z 1) := by rw [← hzx]; exact (pt_eta z).symm
  rcases (W.hr i hi).eq_or_lt with e | e
  · obtain ⟨k, hk, a, b⟩ := hd i hi e
    have z1 : z 1 = W.r i := le_antisymm (e ▸ t2) t1
    have m1 := W.map_val hi.le n0 (x := W.x₁) W.lt.le le_rfl
    have m2 := W'.map_val hk m0 (x := W'.x₀) le_rfl W'.lt.le
    rw [hh, hv] at m1
    rw [hh', hv', a, b, ← hx] at m2
    rw [hz', z1, m1, m2]
  · obtain ⟨k, hk, a, a', b, b'⟩ := hm i hi e
    have ne : W.r (i+1) - W.r i ≠ 0 := (sub_pos.2 e).ne'
    set s := (z 1 - W.r i) / (W.r (i+1) - W.r i) with hs
    have zs : W.r i + s * (W.r (i+1) - W.r i) = z 1 := by rw [hs, div_mul_cancel₀ _ ne]; ring
    have r1 := W.rel_param i W.x₁ s
    rw [hh, hh, zs, ← hz', hv, hv] at r1
    have r2 := W'.rel_param k W'.x₀ s
    rw [hh', hh', a, a', zs, ← hx, ← hz', hx, hv', hv', b, b'] at r2
    have tk : z ∈ W'.trap k := by
      refine ⟨by rw [hzx, hx], by rw [hzx, hx]; exact W'.lt.le, ?_, ?_⟩
      · rw [hzx, hx, hh', a]; exact t1
      · rw [hzx, hx, hh', a']; exact t2
    rw [CellRel.unique (W.iso' hi) (W.map_rel hi ht) r1, CellRel.unique (W'.iso' hk) (W'.map_rel hk tk) r2]
end Window
end Crumple
#print axioms Crumple.Window.agree
