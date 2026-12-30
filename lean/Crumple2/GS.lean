import Crumple2.Ord
import Crumple2.StL
/-! # The star of a vertex on the edge of the hole: bounds -/
open Real Set Filter Topology MeasureTheory
noncomputable section
namespace Crumple
open Casc

/-- bounds of all components -/
def Lb (B lam : ℝ) (k j : ℕ) (P : L5) : Prop := Ob B lam k j P.a ∧ Ob B lam k j P.b ∧ Ob B lam k j P.X ∧ Ob B lam k j P.Y ∧ Ob B lam k j P.Z
section
variable {B lam : ℝ} (hB : 2 ≤ B) (hl : 1 ≤ lam)
include hB hl
lemma Lb.mono {k j k' j' : ℕ} {P : L5} (h : Lb B lam k j P) (a : k ≤ k') (b : j ≤ j') : Lb B lam k' j' P := by
  have h1 : 1 ≤ B := by linarith
  exact ⟨h.1.mono h1 hl a b, h.2.1.mono h1 hl a b, h.2.2.1.mono h1 hl a b, h.2.2.2.1.mono h1 hl a b, h.2.2.2.2.mono h1 hl a b⟩
lemma Lb.bf {μ ν : ℝ} (m : Ob B lam 0 0 μ) (n : Ob B lam 0 0 ν) {k j k' j' : ℕ} {P Q : L5} (h : Lb B lam k j P) (h' : Lb B lam k' j' Q) :
    Ob B lam (k+k'+6) (j+j') (bf μ ν P Q) := by
  have h1 : 1 ≤ B := by linarith
  obtain ⟨a, b, x, y, z⟩ := h; obtain ⟨a', b', x', y', z'⟩ := h'
  have M := @Ob.mul B lam
  have A := @Ob.add B lam
  refine (A hB hl (A hB hl (A hB hl (A hB hl (A hB hl (A hB hl (M h1 hl a x') (M h1 hl x a')) (M h1 hl b y')) (M h1 hl y b')) (M h1 hl z z')) (M h1 hl m (M h1 hl y y')))
    (M h1 hl n (M h1 hl x x'))).mono h1 hl ?_ ?_ <;> simp
lemma Lb.cb {s h : ℝ} {k j k' j' i n i' n' : ℕ} {P Q : L5} (hs : Ob B lam i n s) (hh : Ob B lam i' n' h) (H : Lb B lam k j P) (H' : Lb B lam k' j' Q) :
    Lb B lam (max (i+k) (i'+k') + 1) (max (n+j) (n'+j')) (cb s P h Q) := by
  have h1 : 1 ≤ B := by linarith
  have M := @Ob.mul B lam
  have A := @Ob.add B lam
  exact ⟨A hB hl (M h1 hl hs H.1) (M h1 hl hh H'.1), A hB hl (M h1 hl hs H.2.1) (M h1 hl hh H'.2.1), A hB hl (M h1 hl hs H.2.2.1) (M h1 hl hh H'.2.2.1),
    A hB hl (M h1 hl hs H.2.2.2.1) (M h1 hl hh H'.2.2.2.1), A hB hl (M h1 hl hs H.2.2.2.2) (M h1 hl hh H'.2.2.2.2)⟩
lemma Lb.sb {k j k' j' : ℕ} {P Q : L5} (H : Lb B lam k j P) (H' : Lb B lam k' j' Q) : Lb B lam (max k k' + 1) (max j j') (sb P Q) := by
  have A := @Ob.sub B lam
  exact ⟨A hB hl H.1 H'.1, A hB hl H.2.1 H'.2.1, A hB hl H.2.2.1 H'.2.2.1, A hB hl H.2.2.2.1 H'.2.2.2.1, A hB hl H.2.2.2.2 H'.2.2.2.2⟩
end

/-- tangential and normal functional of a facet at the apex `o` -/
def Ft (μ : ℝ) (N o : L5) : ℝ := o.Y*(1+μ*N.Y) + o.Z*N.Z
def Fn (μ : ℝ) (N o : L5) : ℝ := o.Z*(1+μ*N.Y) - μ*(o.Y*N.Z)

/-- a point `g` of the edge of the hole on the crease `D` between the facets `N'` (below) and `N` (above); `o` is the apex -/
structure GD (B lam μ ν : ℝ) (D N N' g o : L5) : Prop where
  B2 : 2 ≤ B
  lb : B^60 ≤ lam
  μ0 : 0 < μ
  μ1 : μ ≤ 1
  ν0 : 0 < ν
  ν1 : ν*lam^2 ≤ 1
  Da : D.a = 1
  Na : N.a = 0
  Nb : N.b = 1
  Na' : N'.a = 0
  Nb' : N'.b = 1
  bD : Lb B lam 1 0 D
  bN : Lb B lam 1 0 N
  bN' : Lb B lam 1 0 N'
  bg : Lb B lam 1 0 g
  qD : bf μ ν D D = 0
  qN : bf μ ν N N = 0
  qN' : bf μ ν N' N' = 0
  DN : bf μ ν D N = 0
  DN' : bf μ ν D N' = 0
  ga : 1 ≤ B * g.a
  oa : o.a = 0
  ob : o.b = 0
  oX : lam^2 ≤ B * o.X
  oX' : o.X ≤ B * lam^2
  oY : Ob B lam 1 1 o.Y
  oZ : Ob B lam 1 1 o.Z
  qo : bf μ ν (sb o g) (sb o g) = 0
  t1 : lam ≤ B * |Ft μ N o|
  t2 : lam ≤ B * |Ft μ N' o|
  n1 : lam ≤ B * |Fn μ N o|
  n2 : lam ≤ B * |Fn μ N' o|

namespace GD
variable {B lam μ ν : ℝ} {D N N' g o : L5} (H : GD B lam μ ν D N N' g o)
include H
lemma B1 : 1 ≤ B := by linarith [H.B2]
lemma l1 : 1 ≤ lam := (one_le_pow₀ H.B1).trans H.lb
lemma pw {n : ℕ} (h : n ≤ 60) : B^n ≤ lam := (pow_le_pow_right₀ H.B1 h).trans H.lb
lemma mo : Ob B lam 0 0 μ := by unfold Ob; rw [abs_of_pos H.μ0]; simpa using H.μ1
lemma no : Ob B lam 0 0 ν := by
  unfold Ob; rw [abs_of_pos H.ν0]; have := H.ν1; have := one_le_pow₀ H.l1 (n := 2); have := H.ν0; simp; nlinarith
lemma nX : Ob B lam 1 0 (ν * o.X) := by
  have X0 : 0 < o.X := by have := H.oX; have := H.l1; have := H.B1; by_contra n; nlinarith [mul_nonneg (by linarith : 0 ≤ B) (neg_nonneg.2 (not_lt.1 n))]
  unfold Ob; rw [abs_of_pos (mul_pos H.ν0 X0)]
  have := mul_le_mul_of_nonneg_left H.oX' H.ν0.le; have := H.ν1; have := H.B1; simp; nlinarith
/-- final comparison -/
lemma low {x : ℝ} {n j : ℕ} (h : 1 ≤ B^n * lam^j * x) (hn : n ≤ 60) (hj : j ≤ 5) : (lam^6)⁻¹ ≤ x := by
  have l1 := H.l1
  have x0 : 0 < x := by
    by_contra c; have : B^n * lam^j * x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by have := H.B1; positivity) (not_lt.1 c); linarith
  rw [inv_le_iff_one_le_mul₀ (by positivity)]
  refine h.trans ?_
  rw [mul_comm x]
  refine mul_le_mul_of_nonneg_right ?_ x0.le
  calc B^n * lam^j ≤ lam * lam^5 := mul_le_mul (H.pw hn) (pow_le_pow_right₀ l1 hj) (by positivity) (by positivity)
    _ = lam^6 := by ring
lemma up {x : ℝ} {n j : ℕ} (h : Ob B lam n j x) (hn : n ≤ 60) (hj : j ≤ 5) : |x| ≤ ((lam^6)⁻¹)⁻¹ := by
  have l1 := H.l1
  rw [inv_inv]
  calc |x| ≤ B^n * lam^j := h
    _ ≤ lam * lam^5 := mul_le_mul (H.pw hn) (pow_le_pow_right₀ l1 hj) (by positivity) (by positivity)
    _ = lam^6 := by ring
/-- `x + e` when `e` is smaller by an order -/
lemma dom {x e : ℝ} {n m j : ℕ} (hx : lam^(j+1) ≤ B^n * x) (he : Ob B lam m j e) (h : n + m + 1 ≤ 60) : lam^(j+1) ≤ B^(n+1) * (x + e) ∧ |e| ≤ x / 2 := by
  have b := H.B2; have l := H.l1
  have p : 0 < B^n := by positivity
  have k : 2 * (B^n * |e|) ≤ lam^(j+1) := by
    calc 2 * (B^n * |e|) ≤ B * (B^n * (B^m * lam^j)) := mul_le_mul b (mul_le_mul_of_nonneg_left he p.le) (by positivity) (by positivity)
      _ = B^(n+m+1) * lam^j := by ring
      _ ≤ lam * lam^j := mul_le_mul_of_nonneg_right (H.pw h) (by positivity)
      _ = lam^(j+1) := by ring
  have k2 : |e| ≤ x / 2 := by
    have : B^n * (2*|e|) ≤ B^n * x := by linarith
    have := le_of_mul_le_mul_left this p; linarith
  refine ⟨?_, k2⟩
  have a := neg_abs_le e
  have : lam^(j+1) ≤ 2 * (B^n * (x+e)) := by nlinarith
  have q : 0 ≤ B^n * (x+e) := by have : 0 < lam^(j+1) := by positivity
                                 linarith
  refine this.trans ?_
  rw [pow_succ B n, mul_right_comm]
  rw [mul_comm (B^n * (x+e)) B]; exact mul_le_mul_of_nonneg_right b q
lemma bD_o : Ob B lam 12 1 (bf μ ν D (sb o g) - o.X) := by
  have M := @Ob.mul B lam; have A := @Ob.add B lam; have b1 := H.B1; have l1 := H.l1; have b2 := H.B2
  have e : bf μ ν D (sb o g) - o.X = ((D.b*o.Y + D.Z*o.Z) + μ*(D.Y*o.Y) + D.X*(ν*o.X)) - bf μ ν D g := by
    unfold bf sb; simp only [H.oa, H.ob, H.Da]; ring
  rw [e]
  refine (Ob.sub b2 l1 (A b2 l1 (A b2 l1 (A b2 l1 (M b1 l1 H.bD.2.1 H.oY) (M b1 l1 H.bD.2.2.2.2 H.oZ)) (M b1 l1 H.mo (M b1 l1 H.bD.2.2.2.1 H.oY))) (M b1 l1 H.bD.2.2.1 H.nX))
    (Lb.bf b2 l1 H.mo H.no H.bD H.bg)).mono b1 l1 ?_ ?_ <;> norm_num
lemma bN_o {F : L5} (Na : F.a = 0) (Nb : F.b = 1) (bN : Lb B lam 1 0 F) : Ob B lam 12 0 (bf μ ν F (sb o g) - Ft μ F o) := by
  have M := @Ob.mul B lam; have b1 := H.B1; have l1 := H.l1; have b2 := H.B2
  have e : bf μ ν F (sb o g) - Ft μ F o = F.X*(ν*o.X) - bf μ ν F g := by
    unfold bf sb Ft; simp only [H.oa, H.ob, Na, Nb]; ring
  rw [e]
  refine (Ob.sub b2 l1 (M b1 l1 bN.2.2.1 H.nX) (Lb.bf b2 l1 H.mo H.no bN H.bg)).mono b1 l1 ?_ ?_ <;> norm_num
lemma d3_o {F : L5} (Na : F.a = 0) (Nb : F.b = 1) (bN : Lb B lam 1 0 F) : Ob B lam 25 0 (d3 μ ν D F (sb o g) - Fn μ F o) := by
  have M := @Ob.mul B lam; have A := @Ob.add B lam; have S := @Ob.sub B lam; have b1 := H.B1; have l1 := H.l1; have b2 := H.B2
  have nl : ∀ {x : ℝ} {k : ℕ}, Ob B lam k 1 x → Ob B lam k 0 (ν*x) := fun {x k} h => by
    unfold Ob at *; rw [abs_mul, abs_of_pos H.ν0]
    have := mul_le_mul_of_nonneg_left h H.ν0.le
    have q : ν * lam ≤ 1 := by have := H.ν1; have := H.ν0; nlinarith [mul_nonneg H.ν0.le (mul_nonneg (by linarith : 0 ≤ lam) (sub_nonneg.2 l1))]
    have p : 0 < B^k := by positivity
    simp at *; nlinarith
  have k1 : ∀ {k : ℕ} {x : ℝ}, Ob B lam k 0 x → Ob B lam (k+1) 0 (1 + x) := fun {k x} h => by
    have := A b2 l1 (Ob.one (B := B) (lam := lam)) h; simpa using this
  obtain ⟨-, d1, d2, d3', d4⟩ := H.bD
  obtain ⟨-, -, n2, n3, n4⟩ := bN
  obtain ⟨g0, g1, g2, g3, g4⟩ := H.bg
  have m := H.mo; have nu := H.no
  have oz := nl H.oZ; have oy := nl H.oY; have ox := H.nX
  have m1 := k1 (M b1 l1 m n3)
  have m2 := A b2 l1 d1 (M b1 l1 m d3')
  have m3 := k1 (M b1 l1 nu d2)
  have m4 := A b2 l1 g1 (M b1 l1 m g3)
  have m5 := A b2 l1 g0 (M b1 l1 nu g2)
  have m6 := M b1 l1 nu n2
  have e : d3 μ ν D F (sb o g) - Fn μ F o = ((D.X*((1+μ*F.Y)*(ν*o.Z)) - (D.b+μ*D.Y)*(F.X*(ν*o.Z))) + (μ*(F.X*D.Z - D.X*F.Z))*(ν*o.Y) + ((D.b+μ*D.Y)*F.Z - D.Z*(1+μ*F.Y))*(ν*o.X))
     - (((1+ν*D.X)*((1+μ*F.Y)*g.Z - F.Z*(g.b+μ*g.Y)) - (D.b+μ*D.Y)*((ν*F.X)*g.Z - F.Z*(g.a+ν*g.X))) + D.Z*((ν*F.X)*(g.b+μ*g.Y) - (1+μ*F.Y)*(g.a+ν*g.X))) := by
    unfold d3 Fn sb; simp only [H.oa, H.ob, H.Da, Na, Nb]; ring
  rw [e]
  refine (S b2 l1 (A b2 l1 (A b2 l1 (S b2 l1 (M b1 l1 d2 (M b1 l1 m1 oz)) (M b1 l1 m2 (M b1 l1 n2 oz))) (M b1 l1 (M b1 l1 m (S b2 l1 (M b1 l1 n2 d4) (M b1 l1 d2 n4))) oy))
      (M b1 l1 (S b2 l1 (M b1 l1 m2 n4) (M b1 l1 d4 m1)) ox))
    (A b2 l1 (S b2 l1 (M b1 l1 m3 (S b2 l1 (M b1 l1 m1 g4) (M b1 l1 n4 m4))) (M b1 l1 m2 (S b2 l1 (M b1 l1 m6 g4) (M b1 l1 n4 m5))))
      (M b1 l1 d4 (S b2 l1 (M b1 l1 m6 m4) (M b1 l1 m1 m5))))).mono b1 l1 ?_ ?_ <;> norm_num
/-- a facet seen from the apex -/
lemma ab_dom {x y : ℝ} {n m : ℕ} (hx : lam ≤ B^n * |x|) (he : Ob B lam m 0 (y - x)) (h : n + m + 1 ≤ 60) : lam ≤ B^(n+1) * |y| := by
  have := (H.dom (x := |x|) (e := -|y-x|) (n := n) (m := m) (j := 0) (by simpa using hx) (by unfold Ob at *; rwa [abs_neg, abs_abs]) h).1
  rw [zero_add, pow_one] at this
  refine this.trans (mul_le_mul_of_nonneg_left ?_ (by have := H.B1; positivity))
  have := abs_sub_abs_le_abs_sub x y; rw [abs_sub_comm x y] at this; linarith
lemma βD : lam^2 ≤ B^2 * bf μ ν D (sb o g) ∧ bf μ ν D (sb o g) ≤ B^2*lam^2 := by
  obtain ⟨a, b⟩ := H.dom (x := o.X) (e := bf μ ν D (sb o g) - o.X) (n := 1) (m := 12) (j := 1) (by simpa using H.oX) H.bD_o (by norm_num)
  rw [add_sub_cancel] at a
  refine ⟨a, ?_⟩
  have X0 : 0 ≤ o.X := by linarith [abs_nonneg (bf μ ν D (sb o g) - o.X)]
  have := (abs_le.1 b).2; have := H.oX'; have := H.B2; have : 0 ≤ lam^2 := sq_nonneg _
  nlinarith [mul_nonneg (mul_nonneg (by linarith : 0 ≤ B) (sub_nonneg.2 H.B2)) this]
lemma βD0 : 0 < bf μ ν D (sb o g) := by
  have := H.βD.1; have := H.l1; have := H.B1
  by_contra n
  have k : B^2 * bf μ ν D (sb o g) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (not_lt.1 n)
  have : 0 < lam^2 := by positivity
  linarith
lemma Ft_ob {F : L5} (bN : Lb B lam 1 0 F) : Ob B lam 6 1 (Ft μ F o) := by
  have M := @Ob.mul B lam; have A := @Ob.add B lam; have b1 := H.B1; have l1 := H.l1; have b2 := H.B2
  have m1 : Ob B lam 3 0 (1+μ*F.Y) := (A b2 l1 Ob.one (M b1 l1 H.mo bN.2.2.2.1)).mono b1 l1 (by norm_num) (by norm_num)
  exact (A b2 l1 (M b1 l1 H.oY m1) (M b1 l1 H.oZ bN.2.2.2.2)).mono b1 l1 (by norm_num) (by norm_num)
lemma βN_ob {F : L5} (Na : F.a = 0) (Nb : F.b = 1) (bN : Lb B lam 1 0 F) : Ob B lam 13 1 (bf μ ν F (sb o g)) := by
  have b1 := H.B1; have l1 := H.l1; have b2 := H.B2
  have := Ob.add b2 l1 (H.bN_o Na Nb bN) (H.Ft_ob bN)
  rw [sub_add_cancel] at this; exact this.mono b1 l1 (by norm_num) (by norm_num)
/-- the vector along the edge of the hole in a facet -/
lemma edge {F : L5} (Na : F.a = 0) (Nb : F.b = 1) (bN : Lb B lam 1 0 F) (t : lam ≤ B * |Ft μ F o|) {s h : ℝ} (h0 : 0 < h) (e : s * bf μ ν D (sb o g) + h * bf μ ν F (sb o g) = 0) :
    h ≤ B^4 * lam * |s| ∧ |s| * lam ≤ B^15 * h := by
  have b1 := H.B1; have l1 := H.l1; have b2 := H.B2
  have d0 := H.βD0; have d1 := H.βD
  have n1 : lam ≤ B^2 * |bf μ ν F (sb o g)| := H.ab_dom (n := 1) (by simpa using t) (H.bN_o Na Nb bN) (by norm_num)
  have n2 := H.βN_ob Na Nb bN
  have k : |s| * bf μ ν D (sb o g) = h * |bf μ ν F (sb o g)| := by
    rw [← abs_of_pos d0, ← abs_mul, ← abs_of_pos h0, ← abs_mul, show s * bf μ ν D (sb o g) = -(h * bf μ ν F (sb o g)) by linarith, abs_neg]
  have p : (0:ℝ) < lam := by linarith
  constructor
  · refine le_of_mul_le_mul_right (a := lam) ?_ p
    calc h * lam ≤ h * (B^2 * |bf μ ν F (sb o g)|) := by gcongr
      _ = B^2 * (|s| * bf μ ν D (sb o g)) := by rw [k]; ring
      _ ≤ B^2 * (|s| * (B^2*lam^2)) := by gcongr; exact d1.2
      _ = B^4 * lam * |s| * lam := by ring
  · refine le_of_mul_le_mul_right (a := lam) ?_ p
    unfold Ob at n2
    calc |s| * lam * lam = |s| * lam^2 := by ring
      _ ≤ |s| * (B^2 * bf μ ν D (sb o g)) := by gcongr; exact d1.1
      _ = B^2 * (h * |bf μ ν F (sb o g)|) := by rw [← k]; ring
      _ ≤ B^2 * (h * (B^13 * lam^1)) := by gcongr
      _ = B^15 * h * lam := by ring
/-- the triangle at the apex has the right orientation -/
lemma apex {F : L5} (Nb : F.b = 1) (Na : F.a = 0) {s h : ℝ} (h0 : 0 < h) (e : |s| * lam ≤ B^15 * h) : h ≤ B^2 * d2 (cb s D h F) (sb o g) ∧ |d2 (cb s D h F) (sb o g) - h * g.a| * lam ≤ B^20 * h := by
  have b1 := H.B1; have l1 := H.l1; have b2 := H.B2
  have p : (0:ℝ) < lam := by linarith
  have q : d2 (cb s D h F) (sb o g) - h * g.a = s * (D.b*g.a - g.b) := by unfold d2 cb sb; simp only [H.oa, H.ob, H.Da, Na, Nb]; ring
  have r : Ob B lam 5 0 (D.b*g.a - g.b) := (Ob.sub b2 l1 (Ob.mul b1 l1 H.bD.2.1 H.bg.1) H.bg.2.1).mono b1 l1 (by norm_num) le_rfl
  unfold Ob at r; rw [pow_zero, mul_one] at r
  have k : |d2 (cb s D h F) (sb o g) - h * g.a| * lam ≤ B^20 * h := by
    rw [q, abs_mul]
    calc |s| * |D.b*g.a - g.b| * lam = |s| * lam * |D.b*g.a - g.b| := by ring
      _ ≤ (B^15 * h) * B^5 := mul_le_mul e r (abs_nonneg _) (by positivity)
      _ = _ := by ring
  refine ⟨?_, k⟩
  have k2 : |d2 (cb s D h F) (sb o g) - h * g.a| * B^40 ≤ h := by
    have : B^20 * (|d2 (cb s D h F) (sb o g) - h * g.a| * B^40) ≤ B^20 * h := by
      refine le_trans ?_ k
      calc _ = |d2 (cb s D h F) (sb o g) - h * g.a| * B^60 := by ring
        _ ≤ _ := by gcongr; exact H.lb
    exact le_of_mul_le_mul_left this (by positivity)
  have k3 : B^2 * |d2 (cb s D h F) (sb o g) - h * g.a| ≤ h := by
    refine le_trans ?_ k2; rw [mul_comm]; gcongr; norm_num
  have k4 := neg_abs_le (d2 (cb s D h F) (sb o g) - h * g.a)
  have k5 : B * h ≤ B^2 * (h * g.a) := by have := mul_le_mul_of_nonneg_left H.ga (by positivity : 0 ≤ B * h); linarith
  have k6 := mul_le_mul_of_nonneg_left k4 (by positivity : 0 ≤ B^2)
  nlinarith
end GD

/-- the positions of the neighbours: `h = g + s D`, `h⁺ = g + s1 D + h1 N`, `g⁺ = g + s2 D + h2 N`, `g⁻ = g + s4 D - h4 N'`; `r`: the crease is folded -/
structure GR (r : Prop) (B lam μ ν : ℝ) (D N N' g o : L5) (s s1 h1 s2 h2 s4 h4 : ℝ) : Prop extends GD B lam μ ν D N N' g o where
  s0 : 1 ≤ B * s
  sB : Ob B lam 1 0 s
  s1B : Ob B lam 1 0 s1
  h10 : 1 ≤ B * h1
  h1B : Ob B lam 1 1 h1
  h20 : 1 ≤ B * h2
  h2B : Ob B lam 1 1 h2
  h40 : 1 ≤ B * h4
  h4B : Ob B lam 1 1 h4
  e2 : s2 * bf μ ν D (sb o g) + h2 * bf μ ν N (sb o g) = 0
  e4 : s4 * bf μ ν D (sb o g) - h4 * bf μ ν N' (sb o g) = 0
  p1 : lam^2 ≤ B * (s1 * bf μ ν D (sb o g) + h1 * bf μ ν N (sb o g))
  fl : ¬ r → et μ ν N N' = 0
  f1 : r → 1 ≤ B * et μ ν N N'
  f2 : r → 1 ≤ B * (4 - (μ + ν*D.b^2) * et μ ν N N')
/-- the rays -/
def gQ (D N N' g o : L5) (s s1 h1 s2 h2 s4 h4 : ℝ) : Fin 5 → L5 := ![cb s D 0 N, cb s1 D h1 N, cb s2 D h2 N, sb o g, cb s4 D (-h4) N']
def gre (r : Prop) : Fin 5 → Prop := ![r, False, True, r, True]
namespace GR
variable {r : Prop} {B lam μ ν : ℝ} {D N N' g o : L5} {s s1 h1 s2 h2 s4 h4 : ℝ} (H : GR r B lam μ ν D N N' g o s s1 h1 s2 h2 s4 h4)
include H
lemma pos {x : ℝ} (h : 1 ≤ B * x) : 0 < x := by
  have := H.B1; by_contra n; have := mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ B) (not_lt.1 n); linarith
lemma E2 : h2 ≤ B^4 * lam * |s2| ∧ |s2| * lam ≤ B^15 * h2 := H.edge H.Na H.Nb H.bN H.t1 (H.pos H.h20) H.e2
lemma E4 : h4 ≤ B^4 * lam * |s4| ∧ |s4| * lam ≤ B^15 * h4 := by
  have := H.edge (s := -s4) H.Na' H.Nb' H.bN' H.t2 (H.pos H.h40) (by linarith [H.e4]); rwa [abs_neg] at this
omit H in
lemma mul3 {x y : ℝ} (hx : 1 ≤ B*x) (hy : 1 ≤ B*y) : 1 ≤ B^2 * (x*y) := by
  have := one_le_mul_of_one_le_of_one_le hx hy; linarith
/-- areas -/
lemma ar1 : 1 ≤ B^4 * (s1*h2-h1*s2) := by
  have d0 := H.βD0; have d1 := H.βD; have b1 := H.B1; have l1 := H.l1
  have k : bf μ ν D (sb o g) * (s1*h2-h1*s2) = h2 * (s1 * bf μ ν D (sb o g) + h1 * bf μ ν N (sb o g)) := by linear_combination -h1 * H.e2
  have p : (0:ℝ) < lam := by linarith
  have h20 := H.pos H.h20
  have A0 : 0 < s1*h2-h1*s2 := by
    have : 0 < s1 * bf μ ν D (sb o g) + h1 * bf μ ν N (sb o g) := by
      have := H.p1; by_contra n; have := mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ B) (not_lt.1 n); have : 0 < lam^2 := by positivity
      linarith
    have := mul_pos h20 this; rw [← k] at this; exact pos_of_mul_pos_right this d0.le
  refine le_of_mul_le_mul_right (a := lam^2) ?_ (by positivity)
  calc 1 * lam^2 ≤ (B*h2) * (B * (s1 * bf μ ν D (sb o g) + h1 * bf μ ν N (sb o g))) := mul_le_mul H.h20 H.p1 (by positivity) (by positivity)
    _ = B^2 * (bf μ ν D (sb o g) * (s1*h2-h1*s2)) := by rw [k]; ring
    _ ≤ B^2 * ((B^2*lam^2) * (s1*h2-h1*s2)) := by gcongr; exact d1.2
    _ = _ := by ring
lemma ar2 : 1 ≤ B^3 * d2 (cb s2 D h2 N) (sb o g) := by
  have := (H.apex H.Nb H.Na (H.pos H.h20) H.E2.2).1; have b1 := H.B1
  calc 1 ≤ B * h2 := H.h20
    _ ≤ B * (B^2 * d2 (cb s2 D h2 N) (sb o g)) := by gcongr
    _ = _ := by ring
lemma ar3 : 1 ≤ B^3 * d2 (sb o g) (cb s4 D (-h4) N') := by
  have := (H.apex (s := -s4) H.Nb' H.Na' (H.pos H.h40) (by rw [abs_neg]; exact H.E4.2)).1; have b1 := H.B1
  rw [show d2 (cb (-s4) D h4 N') (sb o g) = d2 (sb o g) (cb s4 D (-h4) N') by unfold d2 cb; ring] at this
  calc 1 ≤ B * h4 := H.h40
    _ ≤ B * (B^2 * d2 (sb o g) (cb s4 D (-h4) N')) := by gcongr
    _ = _ := by ring
lemma bw : Lb B lam 3 2 (sb o g) := by
  have b1 := H.B1; have l1 := H.l1; have b2 := H.B2
  have z : Ob B lam 1 2 0 := by unfold Ob; rw [abs_zero]; positivity
  have X0 : Ob B lam 1 2 o.X := by
    have := H.oX; have := H.oX'
    unfold Ob; rw [pow_one, abs_le]; refine ⟨?_, this⟩
    have : 0 ≤ o.X := by by_contra n; nlinarith [mul_nonneg (by linarith : 0 ≤ B) (neg_nonneg.2 (not_le.1 n).le)]
    have : 0 ≤ B*lam^2 := by positivity
    linarith
  have : Lb B lam 1 2 o := ⟨H.oa ▸ z, H.ob ▸ z, X0, H.oY.mono b1 l1 le_rfl (by norm_num), H.oZ.mono b1 l1 le_rfl (by norm_num)⟩
  exact (Lb.sb b2 l1 this H.bg).mono b2 l1 (by norm_num) (by norm_num)
lemma s2B {s2 h2 : ℝ} (h : |s2| * lam ≤ B^15 * h2) (h' : Ob B lam 1 1 h2) : Ob B lam 16 0 s2 := by
  have b1 := H.B1; have l1 := H.l1
  have p : (0:ℝ) < lam := by linarith
  unfold Ob at *
  refine le_of_mul_le_mul_right (a := lam) ?_ p
  calc |s2| * lam ≤ B^15 * h2 := h
    _ ≤ B^15 * (B^1 * lam^1) := by gcongr; exact (le_abs_self _).trans h'
    _ = _ := by ring
lemma comps (i : Fin 5) : Lb B lam 19 2 (gQ D N N' g o s s1 h1 s2 h2 s4 h4 i) := by
  have b1 := H.B1; have l1 := H.l1; have b2 := H.B2
  have z : Ob B lam 0 0 0 := by unfold Ob; rw [abs_zero]; positivity
  fin_cases i
  · exact (Lb.cb b2 l1 H.sB z H.bD H.bN).mono b2 l1 (by norm_num) (by norm_num)
  · exact (Lb.cb b2 l1 H.s1B H.h1B H.bD H.bN).mono b2 l1 (by norm_num) (by norm_num)
  · exact (Lb.cb b2 l1 (H.s2B H.E2.2 H.h2B) H.h2B H.bD H.bN).mono b2 l1 (by norm_num) (by norm_num)
  · exact H.bw.mono b2 l1 (by norm_num) (by norm_num)
  · exact (Lb.cb b2 l1 (H.s2B H.E4.2 H.h4B) H.h4B.neg H.bD H.bN').mono b2 l1 (by norm_num) (by norm_num)
lemma dN {F : L5} (s h : ℝ) (qF : bf μ ν F F = 0) (dF : bf μ ν D F = 0) : bf μ ν (cb s D h F) (cb s D h F) = 0 := by
  rw [bf_cb, bf_cb', bf_cb', H.qD, qF, dF, bf_symm μ ν F D, dF]; ring
lemma dN2 {F : L5} (s h s' h' : ℝ) (qF : bf μ ν F F = 0) (dF : bf μ ν D F = 0) : bf μ ν (cb s D h F) (cb s' D h' F) = 0 := by
  rw [bf_cb, bf_cb', bf_cb', H.qD, qF, dF, bf_symm μ ν F D, dF]; ring
lemma nn1 : NN μ ν (cb s1 D h1 N) (sb o g) = -2 * (s1 * bf μ ν D (sb o g) + h1 * bf μ ν N (sb o g)) := by
  rw [NN_bf, H.dN _ _ H.qN H.DN, H.qo, bf_cb]; ring
lemma nn4 : NN μ ν (sb o g) (cb s D 0 N) = -2 * (s * bf μ ν D (sb o g)) := by
  rw [NN_symm, NN_bf, H.dN _ _ H.qN H.DN, H.qo, bf_cb]; ring
/-- the fold along the edge above -/
lemma hi2 : 1 ≤ B^40 * lam^0 * (4 * ((s1*h2-h1*s2) * d2 (cb s2 D h2 N) (sb o g)) + (μ*(cb s2 D h2 N).a^2+ν*(cb s2 D h2 N).b^2) * NN μ ν (cb s1 D h1 N) (sb o g)) := by
  have b1 := H.B1; have l1 := H.l1; have b2 := H.B2
  have a1 := H.ar1; have a2 := H.ar2
  have p : (0:ℝ) < lam := by linarith
  have A : (s1*h2-h1*s2) = d2 (cb s1 D h1 N) (cb s2 D h2 N) := by unfold d2 cb; simp only [H.Da, H.Na, H.Nb]; ring
  have A1 : 0 < d2 (cb s1 D h1 N) (cb s2 D h2 N) := by rw [← A]; by_contra n; nlinarith [mul_nonneg (by positivity : 0 ≤ B^4) (neg_nonneg.2 (not_lt.1 n))]
  have A2 : 0 < d2 (cb s2 D h2 N) (sb o g) := by by_contra n; nlinarith [mul_nonneg (by positivity : 0 ≤ B^3) (neg_nonneg.2 (not_lt.1 n))]
  have q := Lb.bf b2 l1 H.mo H.no (Lb.cb b2 l1 H.s1B H.h1B H.bD H.bN) H.bw
  -- the crude bound of the form
  have q' : |bf μ ν (cb s1 D h1 N) (sb o g)| ≤ B^17*lam^2 := by
    have e : bf μ ν (cb s1 D h1 N) (sb o g) = s1 * bf μ ν D (sb o g) + h1 * bf μ ν N (sb o g) := bf_cb _ _ _ _ _ _ _
    have x1 : Ob B lam 2 2 (bf μ ν D (sb o g)) := by unfold Ob; rw [abs_of_pos H.βD0]; exact H.βD.2
    have := (Ob.add b2 l1 (Ob.mul b1 l1 H.s1B x1) (Ob.mul b1 l1 H.h1B (H.βN_ob H.Na H.Nb H.bN))).mono b1 l1 (k' := 17) (j' := 2) (by norm_num) (by norm_num)
    rw [e]; exact this
  rw [A]
  rcases hi_lb H.μ0.le H.ν0.le (H.dN s2 h2 H.qN H.DN) (H.dN s1 h1 H.qN H.DN) H.qo (H.dN2 _ _ _ _ H.qN H.DN) (by rw [bf_cb]; exact H.e2) A1 A2 (by positivity : 0 < B^17*lam^2) q' with h | h
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left h (by positivity))
    rw [← A] at A1 ⊢
    calc 1 ≤ (B^4 * (s1*h2-h1*s2)) * (B^3 * d2 (cb s2 D h2 N) (sb o g)) := one_le_mul_of_one_le_of_one_le a1 a2
      _ = B^7 * ((s1*h2-h1*s2) * d2 (cb s2 D h2 N) (sb o g)) := by ring
      _ ≤ B^40 * (2 * ((s1*h2-h1*s2) * d2 (cb s2 D h2 N) (sb o g))) := mul_le_mul (pow_le_pow_right₀ b1 (by norm_num)) (by nlinarith [mul_pos A1 A2]) (mul_pos A1 A2).le (by positivity)
      _ = _ := by ring
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left h (by positivity))
    rw [d3_cb]
    have n1 := H.ab_dom (n := 1) (by simpa using H.n1) (H.d3_o H.Na H.Nb H.bN) (by norm_num)
    set V := d3 μ ν D N (sb o g)
    have a1' : 1 ≤ B^8 * (s2*h1-h2*s1)^2 := by have := one_le_pow₀ a1 (n := 2); calc 1 ≤ _ := this
                                                                                    _ = _ := by ring
    have n1' : lam^2 ≤ B^4 * V^2 := by
      have := pow_le_pow_left₀ p.le n1 2; rw [mul_pow, sq_abs] at this; calc lam^2 ≤ _ := this
                                                                          _ = _ := by ring
    rw [mul_div_assoc', le_div_iff₀ (by positivity), pow_zero, mul_one]
    calc 1 * (B^17 * lam^2) ≤ (B^8 * (s2*h1-h2*s1)^2) * (B^17 * (B^4 * V^2)) := by gcongr
      _ = B^29 * ((s2*h1-h2*s1)*V)^2 := by ring
      _ ≤ _ := by gcongr; norm_num
omit H in
lemma cb0 (N N' : L5) : cb s D 0 N = cb s D 0 N' := by unfold cb; ext <;> simp only <;> ring
/-- the fold along the edge below -/
lemma hi4 : 1 ≤ B^40 * lam^0 * (4 * (d2 (sb o g) (cb s4 D (-h4) N') * (s*h4)) + (μ*(cb s4 D (-h4) N').a^2+ν*(cb s4 D (-h4) N').b^2) * NN μ ν (sb o g) (cb s D 0 N)) := by
  have b1 := H.B1; have l1 := H.l1; have b2 := H.B2
  have a1 := mul3 H.s0 H.h40; have a2 := H.ar3
  have p : (0:ℝ) < lam := by linarith
  rw [cb0 N N']
  have A : s*h4 = d2 (cb s4 D (-h4) N') (cb s D 0 N') := by unfold d2 cb; simp only [H.Da, H.Na', H.Nb']; ring
  have A1 : 0 < d2 (cb s4 D (-h4) N') (cb s D 0 N') := by rw [← A]; by_contra n; nlinarith [mul_nonneg (by positivity : 0 ≤ B^2) (neg_nonneg.2 (not_lt.1 n))]
  have A2 : 0 < d2 (sb o g) (cb s4 D (-h4) N') := by by_contra n; nlinarith [mul_nonneg (by positivity : 0 ≤ B^3) (neg_nonneg.2 (not_lt.1 n))]
  have q' : |bf μ ν (sb o g) (cb s D 0 N')| ≤ B^17*lam^2 := by
    have e : bf μ ν (sb o g) (cb s D 0 N') = s * bf μ ν D (sb o g) := by rw [bf_symm, bf_cb]; ring
    have x1 : Ob B lam 2 2 (bf μ ν D (sb o g)) := by unfold Ob; rw [abs_of_pos H.βD0]; exact H.βD.2
    rw [e]; exact (Ob.mul b1 l1 H.sB x1).mono b1 l1 (by norm_num) (by norm_num)
  rw [A]
  rcases hi_lb H.μ0.le H.ν0.le (H.dN s4 (-h4) H.qN' H.DN') H.qo (H.dN s 0 H.qN' H.DN') (by rw [bf_cb]; linarith [H.e4]) (H.dN2 _ _ _ _ H.qN' H.DN') A2 A1 (by positivity : 0 < B^17*lam^2) q' with h | h
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left h (by positivity))
    rw [← A] at A1 ⊢
    calc 1 ≤ (B^3 * d2 (sb o g) (cb s4 D (-h4) N')) * (B^2 * (s*h4)) := one_le_mul_of_one_le_of_one_le a2 a1
      _ = B^5 * (d2 (sb o g) (cb s4 D (-h4) N') * (s*h4)) := by ring
      _ ≤ B^40 * (2 * (d2 (sb o g) (cb s4 D (-h4) N') * (s*h4))) := mul_le_mul (pow_le_pow_right₀ b1 (by norm_num)) (by nlinarith [mul_pos A2 A1]) (mul_pos A2 A1).le (by positivity)
      _ = _ := by ring
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left h (by positivity))
    have e : d3 μ ν (cb s4 D (-h4) N') (sb o g) (cb s D 0 N') = -((s*h4) * d3 μ ν D N' (sb o g)) := by
      have := d3_cb μ ν s4 (-h4) s 0 D N' (sb o g)
      rw [show s4*0 - -h4*s = s*h4 by ring] at this; rw [← this]; unfold d3; ring
    rw [e]
    have n1 := H.ab_dom (n := 1) (by simpa using H.n2) (H.d3_o H.Na' H.Nb' H.bN') (by norm_num)
    set V := d3 μ ν D N' (sb o g)
    have a1' : 1 ≤ B^4 * (s*h4)^2 := by have := one_le_pow₀ a1 (n := 2); calc 1 ≤ _ := this
                                                                            _ = _ := by ring
    have n1' : lam^2 ≤ B^4 * V^2 := by
      have := pow_le_pow_left₀ p.le n1 2; rw [mul_pow, sq_abs] at this; calc lam^2 ≤ _ := this
                                                                          _ = _ := by ring
    rw [mul_div_assoc', le_div_iff₀ (by positivity), pow_zero, mul_one]
    calc 1 * (B^17 * lam^2) ≤ (B^4 * (s*h4)^2) * (B^17 * (B^4 * V^2)) := by gcongr
      _ = B^25 * (-((s*h4)*V))^2 := by ring
      _ ≤ _ := by gcongr; norm_num
lemma etB : Ob B lam 10 0 (et μ ν N N') := by
  have b1 := H.B1; have l1 := H.l1; have b2 := H.B2
  have M := @Ob.mul B lam; have A := @Ob.add B lam; have S := @Ob.sub B lam
  obtain ⟨-, -, a, b, c⟩ := H.bN; obtain ⟨-, -, a', b', c'⟩ := H.bN'
  unfold et; simp only [sq]
  have x := S b2 l1 a a'; have y := S b2 l1 b b'; have z := S b2 l1 c c'
  exact (A b2 l1 (A b2 l1 (M b1 l1 z z) (M b1 l1 H.mo (M b1 l1 y y))) (M b1 l1 H.no (M b1 l1 x x))).mono b1 l1 (by norm_num) (by norm_num)
/-- the fold along the edge to the apex -/
lemma hi3 (hr : r) : 1 ≤ B^40 * lam^0 * (4 * (d2 (cb s2 D h2 N) (sb o g) * d2 (sb o g) (cb s4 D (-h4) N')) + (μ*(sb o g).a^2+ν*(sb o g).b^2) * NN μ ν (cb s2 D h2 N) (cb s4 D (-h4) N')) := by
  have b1 := H.B1; have l1 := H.l1; have b2 := H.B2
  have p : (0:ℝ) < lam := by linarith
  have h20 := H.pos H.h20; have h40 := H.pos H.h40
  have k2 := (H.apex H.Nb H.Na h20 H.E2.2).2
  have k4 := (H.apex (s := -s4) H.Nb' H.Na' h40 (by rw [abs_neg]; exact H.E4.2)).2
  rw [show d2 (cb (-s4) D h4 N') (sb o g) = d2 (sb o g) (cb s4 D (-h4) N') by unfold d2 cb; ring] at k4
  rw [NN_fold H.Na H.Nb H.Na' H.Nb' H.qD H.qN H.qN' H.DN H.DN']
  -- small relative errors
  have sm : ∀ {A h : ℝ}, 0 < h → |A - h*g.a| * lam ≤ B^20*h → ∃ e, A = h*(g.a+e) ∧ |e| * B^40 ≤ 1 := fun {A h} h0 k => by
    refine ⟨(A - h*g.a)/h, by field_simp; ring, ?_⟩
    rw [abs_div, abs_of_pos h0, div_mul_eq_mul_div, div_le_one h0]
    refine le_of_mul_le_mul_left (a := B^20) ?_ (by positivity)
    calc _ = |A - h*g.a| * B^60 := by ring
      _ ≤ |A - h*g.a| * lam := by gcongr; exact H.lb
      _ ≤ _ := k
  obtain ⟨e, he, e1⟩ := sm h20 k2
  obtain ⟨e', he', e1'⟩ := sm h40 k4
  rw [he, he', show (sb o g).a = -g.a by unfold sb; simp only [H.oa]; ring, show (sb o g).b = -g.b by unfold sb; simp only [H.ob]; ring]
  have f2 := H.f2 hr; have f1 := H.pos (H.f1 hr); have eB := H.etB
  set η := et μ ν N N'
  have gB := H.bg.1; have gB' := H.bg.2.1; have g0 := H.pos H.ga
  unfold Ob at eB gB gB'; rw [pow_zero, mul_one] at eB gB gB'; rw [pow_one] at gB gB'
  have ν' : ν * B^60 ≤ 1 := by
    have : B^60 ≤ lam^2 := H.lb.trans (by nlinarith)
    exact (mul_le_mul_of_nonneg_left this H.ν0.le).trans H.ν1
  have main : 1 ≤ B^4 * (4*((g.a+e)*(g.a+e')) - (μ*g.a^2+ν*g.b^2)*η) := by
    have b4 : 4 ≤ B^2 := by nlinarith
    have sm2 : ∀ {t u : ℝ}, 0 ≤ t → t ≤ B → 0 ≤ u → u * B^40 ≤ 1 → 4 * (t * u) * B^30 ≤ 1 := fun {t u} t0 ht u0 hu => by
      have q1 : 4 * (t * u) ≤ B^2 * (B * u) := mul_le_mul b4 (mul_le_mul_of_nonneg_right ht u0) (by positivity) (by positivity)
      have q2 : B^33 ≤ B^40 := pow_le_pow_right₀ b1 (by norm_num)
      calc 4 * (t * u) * B^30 ≤ B^2 * (B * u) * B^30 := mul_le_mul_of_nonneg_right q1 (by positivity)
        _ = u * B^33 := by ring
        _ ≤ u * B^40 := mul_le_mul_of_nonneg_left q2 u0
        _ ≤ 1 := hu
    have x1 := sm2 g0.le ((le_abs_self _).trans gB) (abs_nonneg e) e1
    have x2 := sm2 g0.le ((le_abs_self _).trans gB) (abs_nonneg e') e1'
    have x3 := sm2 (abs_nonneg e) (by
      have : |e| * 1 ≤ |e| * B^40 := mul_le_mul_of_nonneg_left (one_le_pow₀ b1) (abs_nonneg _)
      linarith) (abs_nonneg e') e1'
    have x4 : (ν*g.b^2*η) * B^30 ≤ 1 := by
      have g2 : g.b^2 ≤ B^2 := by rw [← sq_abs]; gcongr
      have n0 := H.ν0.le
      calc (ν*g.b^2*η) * B^30 ≤ (ν*B^2*B^10) * B^30 := mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left g2 n0) ((le_abs_self _).trans eB) f1.le (by positivity)) (by positivity)
        _ = ν * B^42 := by ring
        _ ≤ ν * B^60 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ b1 (by norm_num)) n0
        _ ≤ 1 := ν'
    have x5 : 1 ≤ B^3 * (g.a^2*(4-μ*η)) := by
      have : 1 ≤ B * (4 - μ*η) := f2.trans (by have := mul_nonneg (mul_nonneg H.ν0.le (sq_nonneg D.b)) f1.le; exact mul_le_mul_of_nonneg_left (by linarith) (by linarith))
      calc 1 ≤ (B*g.a)*(B*g.a)*(B*(4-μ*η)) := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le H.ga H.ga) this
        _ = _ := by ring
    have y1 := neg_abs_le (g.a*e); have y2 := neg_abs_le (g.a*e'); have y3 := neg_abs_le (e*e')
    rw [abs_mul, abs_of_pos g0] at y1 y2; rw [abs_mul] at y3
    have T : 4*((g.a+e)*(g.a+e')) - (μ*g.a^2+ν*g.b^2)*η ≥ g.a^2*(4-μ*η) - (4*(g.a * |e|) + 4*(g.a * |e'|) + 4*(|e| * |e'|) + ν*g.b^2*η) := by nlinarith
    have b30 : B^4 * 8 ≤ B^30 := by
      have e8 : (8:ℝ) ≤ B^3 := by nlinarith
      calc B^4*8 ≤ B^4*B^3 := mul_le_mul_of_nonneg_left e8 (by positivity)
        _ = B^7 := by ring
        _ ≤ _ := pow_le_pow_right₀ b1 (by norm_num)
    have E : B^4 * (4*(g.a * |e|) + 4*(g.a * |e'|) + 4*(|e| * |e'|) + ν*g.b^2*η) ≤ 1/2 := by
      set W := 4*(g.a * |e|) + 4*(g.a * |e'|) + 4*(|e| * |e'|) + ν*g.b^2*η
      have W0 : 0 ≤ W := by have := H.ν0; positivity
      have : W * B^30 ≤ 4 := by simp only [W]; linarith
      nlinarith [mul_le_mul_of_nonneg_left b30 W0]
    have := mul_le_mul_of_nonneg_left T (by positivity : 0 ≤ B^4)
    have : 2 ≤ B^4 * (g.a^2*(4-μ*η)) := by
      calc 2 ≤ B * (B^3 * (g.a^2*(4-μ*η))) := by nlinarith
        _ = _ := by ring
    linarith
  set Y := 4*((g.a+e)*(g.a+e')) - (μ*g.a^2+ν*g.b^2)*η
  have Y0 : 0 < Y := by by_contra n; nlinarith [mul_nonneg (by positivity : 0 ≤ B^4) (neg_nonneg.2 (not_lt.1 n))]
  rw [show 4 * (h2*(g.a+e) * (h4*(g.a+e'))) + (μ*(-g.a)^2+ν*(-g.b)^2) * -(h2*h4*η) = (h2*h4)*Y by simp only [Y]; ring, pow_zero, mul_one]
  calc 1 ≤ (B^2*(h2*h4)) * (B^4*Y) := one_le_mul_of_one_le_of_one_le (mul3 H.h20 H.h40) main
    _ = B^6 * ((h2*h4)*Y) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ b1 (by norm_num)) (by positivity)
end GR
end Crumple
