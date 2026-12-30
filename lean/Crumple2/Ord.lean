import Crumple2.Hol
import Crumple2.Marg
/-! # Orders of magnitude, and the quadratic form on lifted vectors -/
open Real Set Filter Topology MeasureTheory
noncomputable section
namespace Crumple
open Casc

/-- `x` is of the order `B^k lam^j` -/
def Ob (B lam : ℝ) (k j : ℕ) (x : ℝ) : Prop := |x| ≤ B^k * lam^j
namespace Ob
variable {B lam : ℝ} {k j k' j' : ℕ} {x y : ℝ}
lemma mono (hB : 1 ≤ B) (hl : 1 ≤ lam) (h : Ob B lam k j x) (a : k ≤ k') (b : j ≤ j') : Ob B lam k' j' x :=
  h.trans (mul_le_mul (pow_le_pow_right₀ hB a) (pow_le_pow_right₀ hl b) (by positivity) (by positivity))
lemma mul (hB : 1 ≤ B) (hl : 1 ≤ lam) (h : Ob B lam k j x) (h' : Ob B lam k' j' y) : Ob B lam (k+k') (j+j') (x*y) := by
  unfold Ob; rw [abs_mul]
  refine (mul_le_mul h h' (abs_nonneg _) (by positivity)).trans (le_of_eq ?_); rw [pow_add, pow_add]; ring
lemma neg (h : Ob B lam k j x) : Ob B lam k j (-x) := by unfold Ob; rwa [abs_neg]
lemma add (hB : 2 ≤ B) (hl : 1 ≤ lam) (h : Ob B lam k j x) (h' : Ob B lam k' j' y) : Ob B lam (max k k' + 1) (max j j') (x+y) := by
  have a := h.mono (by linarith) hl (le_max_left k k') (le_max_left j j')
  have b := h'.mono (by linarith) hl (le_max_right k k') (le_max_right j j')
  unfold Ob at *
  refine (abs_add_le x y).trans ((add_le_add a b).trans ?_)
  rw [pow_succ]; have : 0 ≤ B^(max k k') * lam^(max j j') := by positivity
  nlinarith
lemma sub (hB : 2 ≤ B) (hl : 1 ≤ lam) (h : Ob B lam k j x) (h' : Ob B lam k' j' y) : Ob B lam (max k k' + 1) (max j j') (x-y) := by
  rw [sub_eq_add_neg]; exact h.add hB hl h'.neg
lemma one : Ob B lam 0 0 1 := by unfold Ob; simp
lemma two (hB : 2 ≤ B) : Ob B lam 1 0 2 := by unfold Ob; simpa using hB
end Ob

/-- polar form -/
def bf (μ ν : ℝ) (P Q : L5) : ℝ := P.a*Q.X + P.X*Q.a + P.b*Q.Y + P.Y*Q.b + P.Z*Q.Z + μ*(P.Y*Q.Y) + ν*(P.X*Q.X)
/-- combination of two lifted vectors -/
def cb (s : ℝ) (D : L5) (h : ℝ) (N : L5) : L5 := ⟨s*D.a+h*N.a, s*D.b+h*N.b, s*D.X+h*N.X, s*D.Y+h*N.Y, s*D.Z+h*N.Z⟩
lemma NN_bf (μ ν : ℝ) (P Q : L5) : NN μ ν P Q = bf μ ν P P - 2 * bf μ ν P Q + bf μ ν Q Q := by unfold NN bf; ring
lemma bf_symm (μ ν : ℝ) (P Q : L5) : bf μ ν P Q = bf μ ν Q P := by unfold bf; ring
lemma bf_cb (μ ν : ℝ) (s h : ℝ) (D N Q : L5) : bf μ ν (cb s D h N) Q = s * bf μ ν D Q + h * bf μ ν N Q := by unfold bf cb; ring
lemma bf_cb' (μ ν : ℝ) (s h : ℝ) (D N Q : L5) : bf μ ν Q (cb s D h N) = s * bf μ ν Q D + h * bf μ ν Q N := by unfold bf cb; ring
/-- the fold number of two facets -/
def et (μ ν : ℝ) (N N' : L5) : ℝ := (N.Z-N'.Z)^2 + μ*(N.Y-N'.Y)^2 + ν*(N.X-N'.X)^2
lemma et_bf {μ ν : ℝ} {N N' : L5} (h1 : N.a = 0) (h2 : N.b = 1) (h3 : N'.a = 0) (h4 : N'.b = 1) (q : bf μ ν N N = 0) (q' : bf μ ν N' N' = 0) :
    et μ ν N N' = -2 * bf μ ν N N' := by
  unfold et; unfold bf at *; rw [h1, h2] at *; rw [h3, h4] at *; linear_combination q + q'
/-- two points on the two facets of a crease -/
lemma NN_fold {μ ν : ℝ} {D N N' : L5} (h1 : N.a = 0) (h2 : N.b = 1) (h3 : N'.a = 0) (h4 : N'.b = 1) (q0 : bf μ ν D D = 0) (q : bf μ ν N N = 0) (q' : bf μ ν N' N' = 0)
    (d : bf μ ν D N = 0) (d' : bf μ ν D N' = 0) (s h s' h' : ℝ) : NN μ ν (cb s D h N) (cb s' D (-h') N') = - (h * h' * et μ ν N N') := by
  rw [et_bf h1 h2 h3 h4 q q', NN_bf]
  simp only [bf_cb, bf_cb', q0, q, q', d, d', bf_symm μ ν N D, bf_symm μ ν N' D]; ring
lemma NN_cb {μ ν : ℝ} {D N : L5} (q0 : bf μ ν D D = 0) (q : bf μ ν N N = 0) (d : bf μ ν D N = 0) (s h s' h' : ℝ) : NN μ ν (cb s D h N) (cb s' D h' N) = 0 := by
  rw [NN_bf]; simp only [bf_cb, bf_cb', q0, q, d, bf_symm μ ν N D]; ring
/-- the vector of the half space of a crease -/
def Sn (μ : ℝ) (N N' : L5) : ℝ := N.Z*(1+μ*N'.Y) - N'.Z*(1+μ*N.Y)
def Mv (μ σ : ℝ) (N N' : L5) : L5 := ⟨0, 0, 0, -σ*(N.Z+N'.Z), σ*(2+μ*(N.Y+N'.Y))⟩
lemma bf_M {μ ν σ : ℝ} {N N' : L5} (h2 : N.b = 1) (h4 : N'.b = 1) : bf μ ν N (Mv μ σ N N') = σ * Sn μ N N' ∧ bf μ ν N' (Mv μ σ N N') = -(σ * Sn μ N N') := by
  unfold bf Mv Sn; simp only [h2, h4]; constructor <;> ring
lemma Sn_sq {μ ν : ℝ} {N N' : L5} (h1 : N.a = 0) (h2 : N.b = 1) (h3 : N'.a = 0) (h4 : N'.b = 1) (q : bf μ ν N N = 0) (q' : bf μ ν N' N' = 0) :
    4 * Sn μ N N'^2 = et μ ν N N' * (4 - μ * et μ ν N N') + 4*ν*(2*N.X^2*μ*ν*N'.X^2 - N.X^2 + 2*N.X*N.Y*μ^2*N'.X*N'.Y + 2*N.X*N.Y*μ*N'.X + 2*N.X*N.Z*μ*N'.X*N'.Z +
      2*N.X*μ*N'.X*N'.Y + 2*N.X*N'.X - N'.X^2) := by
  unfold bf at q q'; rw [h1, h2] at q; rw [h3, h4] at q'
  obtain ⟨a, b, X, Y, Z⟩ := N; obtain ⟨a', b', x, y, z⟩ := N'
  unfold Sn et; simp only at *
  linear_combination (μ*(X^2*ν - 4*X*ν*x + Y^2*μ - 4*Y*μ*y - 2*Y + Z^2 - 4*Z*z + 6*μ*y^2 + 2*ν*x^2 + 8*y + 6*z^2)) * q +
    (μ*(-4*X^2*ν - 4*X*ν*x - 4*Y*μ*y - 4*Y - 4*Z*z + μ*y^2 + ν*x^2 - 2*y + z^2)) * q'
/-- determinants -/
def d2 (P Q : L5) : ℝ := P.a*Q.b - P.b*Q.a
def d3 (μ ν : ℝ) (P Q R : L5) : ℝ := (P.a+ν*P.X)*((Q.b+μ*Q.Y)*R.Z - Q.Z*(R.b+μ*R.Y)) - (P.b+μ*P.Y)*((Q.a+ν*Q.X)*R.Z - Q.Z*(R.a+ν*R.X)) +
  P.Z*((Q.a+ν*Q.X)*(R.b+μ*R.Y) - (Q.b+μ*Q.Y)*(R.a+ν*R.X))
lemma gram3 {μ ν : ℝ} {p u w : L5} (h1 : bf μ ν p p = 0) (h2 : bf μ ν u u = 0) (h3 : bf μ ν w w = 0) (h4 : bf μ ν p u = 0) (h5 : bf μ ν p w = 0) :
    d3 μ ν p u w ^2 = bf μ ν u w * (2 * (d2 u p * d2 p w) - (μ*p.a^2+ν*p.b^2) * bf μ ν u w) := by
  have key : d3 μ ν p u w ^2 = bf μ ν p p * d2 u w^2 + bf μ ν u u * d2 w p^2 + bf μ ν w w * d2 p u^2 +
      2*(bf μ ν p u * (d2 u w * d2 w p) + bf μ ν p w * (d2 u w * d2 p u) + bf μ ν u w * (d2 w p * d2 p u)) +
      (μ*p.a^2+ν*p.b^2) * (bf μ ν u u * bf μ ν w w - bf μ ν u w^2) + (μ*u.a^2+ν*u.b^2) * (bf μ ν p p * bf μ ν w w - bf μ ν p w^2) +
      (μ*w.a^2+ν*w.b^2) * (bf μ ν p p * bf μ ν u u - bf μ ν p u^2) +
      2*((μ*(p.a*u.a)+ν*(p.b*u.b)) * (bf μ ν p w * bf μ ν u w - bf μ ν p u * bf μ ν w w) + (μ*(p.a*w.a)+ν*(p.b*w.b)) * (bf μ ν p u * bf μ ν u w - bf μ ν p w * bf μ ν u u) +
        (μ*(u.a*w.a)+ν*(u.b*w.b)) * (bf μ ν p u * bf μ ν p w - bf μ ν u w * bf μ ν p p)) +
      μ*ν*(bf μ ν p p * (bf μ ν u u * bf μ ν w w - bf μ ν u w^2) - bf μ ν p u * (bf μ ν p u * bf μ ν w w - bf μ ν u w * bf μ ν p w) +
        bf μ ν p w * (bf μ ν p u * bf μ ν u w - bf μ ν u u * bf μ ν p w)) := by
    unfold d3 bf d2; ring
  rw [key, h1, h2, h3, h4, h5]; unfold d2; ring
/-- a fold is not closed if the spatial determinant is not zero -/
lemma hi_lb {μ ν Q : ℝ} {p u w : L5} (hμ : 0 ≤ μ) (hν : 0 ≤ ν) (h1 : bf μ ν p p = 0) (h2 : bf μ ν u u = 0) (h3 : bf μ ν w w = 0) (h4 : bf μ ν p u = 0) (h5 : bf μ ν p w = 0)
    (A : 0 < d2 u p) (A' : 0 < d2 p w) (hQ : 0 < Q) (hq : |bf μ ν u w| ≤ Q) :
    2 * (d2 u p * d2 p w) ≤ 4 * (d2 u p * d2 p w) + (μ*p.a^2+ν*p.b^2) * NN μ ν u w ∨
    d3 μ ν p u w^2 / Q ≤ 4 * (d2 u p * d2 p w) + (μ*p.a^2+ν*p.b^2) * NN μ ν u w := by
  have g := gram3 h1 h2 h3 h4 h5
  rw [NN_bf, h2, h3]
  set β := bf μ ν u w
  set P := d2 u p * d2 p w
  have P0 : 0 < P := mul_pos A A'
  set H := μ*p.a^2+ν*p.b^2
  have H0 : 0 ≤ H := by positivity
  rcases le_total (H*β) P with c | c
  · left; linarith
  · right
    have b0 : 0 < β := by
      by_contra n; have := mul_nonpos_of_nonneg_of_nonpos H0 (not_lt.1 n); linarith
    have bQ : β ≤ Q := (le_abs_self _).trans hq
    rw [g, div_le_iff₀ hQ]
    have r : 0 ≤ 2*P - H*β := by
      by_contra n; have : β * (2*P - H*β) < 0 := mul_neg_of_pos_of_neg b0 (not_le.1 n)
      rw [← g] at this; linarith [sq_nonneg (d3 μ ν p u w)]
    nlinarith [mul_le_mul_of_nonneg_right bQ r, mul_nonneg r hQ.le]
/-- the determinant in a facet -/
lemma d3_cb (μ ν s h s' h' : ℝ) (D N w : L5) : d3 μ ν (cb s D h N) (cb s' D h' N) w = (s*h'-h*s') * d3 μ ν D N w := by unfold d3 cb; ring
end Crumple
