import Crumple2.HS
import Crumple2.BdE
/-! # Creases that cross the edge of the hole: direction `D` and the two facets, from the end points -/
open Real Set Filter Topology MeasureTheory
noncomputable section
namespace Crumple
open Casc Crumple.Star

/-- direction of a crease, normalised by `a = 1` -/
def cD (U W : L5) : L5 := ⟨1, (W.b-U.b)/(W.a-U.a), (W.X-U.X)/(W.a-U.a), (W.Y-U.Y)/(W.a-U.a), (W.Z-U.Z)/(W.a-U.a)⟩
/-- direction inside a facet, normalised by `a = 0`, `b = 1` -/
def cN (U U' : L5) : L5 := ⟨0, 1, (U'.X-U.X)/(U'.b-U.b), (U'.Y-U.Y)/(U'.b-U.b), (U'.Z-U.Z)/(U'.b-U.b)⟩
lemma dD_eq {U W : L5} (h : W.a - U.a ≠ 0) : cD U W = cb (W.a-U.a)⁻¹ (sb W U) 0 (sb W U) := by
  unfold cD cb sb; ext <;> simp only <;> field_simp <;> ring
lemma dN_eq {U U' : L5} (h : U'.b - U.b ≠ 0) (a : U.a = U'.a) : cN U U' = cb (U'.b-U.b)⁻¹ (sb U' U) 0 (sb U' U) := by
  unfold cN cb sb; ext <;> simp only [a] <;> field_simp <;> ring
lemma bf_4 (μ ν : ℝ) (P Q R S : L5) : 2 * bf μ ν (sb P Q) (sb R S) = NN μ ν P S + NN μ ν Q R - NN μ ν P R - NN μ ν Q S := by
  unfold bf sb NN; ring
/-- all pairs of four points are isometric -/
structure Q4 (μ ν : ℝ) (U W U' W' : L5) : Prop where
  aU : U.a = U'.a
  p : 0 < W.a - U.a
  p' : 0 < W'.a - U'.a
  g : 0 < U'.b - U.b
  UW : NN μ ν U W = 0
  UU' : NN μ ν U U' = 0
  UW' : NN μ ν U W' = 0
  WU' : NN μ ν W U' = 0
  WW' : NN μ ν W W' = 0
  U'W' : NN μ ν U' W' = 0
namespace Q4
variable {μ ν : ℝ} {U W U' W' : L5} (H : Q4 μ ν U W U' W')
include H
lemma DD : bf μ ν (cD U W) (cD U W) = 0 := by
  rw [dD_eq H.p.ne']; simp only [bf_cb, bf_cb']
  have := bf_4 μ ν W U W U; rw [NN_self, NN_self, NN_symm _ _ W U, H.UW] at this
  rw [show bf μ ν (sb W U) (sb W U) = 0 by linarith]; ring
lemma DD' : bf μ ν (cD U' W') (cD U' W') = 0 := by
  rw [dD_eq H.p'.ne']; simp only [bf_cb, bf_cb']
  have := bf_4 μ ν W' U' W' U'; rw [NN_self, NN_self, NN_symm _ _ W' U', H.U'W'] at this
  rw [show bf μ ν (sb W' U') (sb W' U') = 0 by linarith]; ring
lemma NN : bf μ ν (cN U U') (cN U U') = 0 := by
  rw [dN_eq H.g.ne' H.aU]; simp only [bf_cb, bf_cb']
  have := bf_4 μ ν U' U U' U; rw [NN_self, NN_self, NN_symm _ _ U' U, H.UU'] at this
  rw [show bf μ ν (sb U' U) (sb U' U) = 0 by linarith]; ring
lemma DN : bf μ ν (cD U W) (cN U U') = 0 := by
  rw [dN_eq H.g.ne' H.aU, dD_eq H.p.ne']; simp only [bf_cb, bf_cb']
  have := bf_4 μ ν W U U' U; rw [NN_self, NN_symm _ _ W U, H.UW, H.UU', H.WU'] at this
  rw [show bf μ ν (sb W U) (sb U' U) = 0 by linarith]; ring
lemma D'N : bf μ ν (cD U' W') (cN U U') = 0 := by
  rw [dN_eq H.g.ne' H.aU, dD_eq H.p'.ne']; simp only [bf_cb, bf_cb']
  have := bf_4 μ ν W' U' U' U; rw [NN_self, NN_symm _ _ W' U, H.UW', NN_symm _ _ U' U, H.UU', NN_symm _ _ W' U', H.U'W'] at this
  rw [show bf μ ν (sb W' U') (sb U' U) = 0 by linarith]; ring
lemma D'D : bf μ ν (cD U' W') (cD U W) = 0 := by
  rw [dD_eq H.p.ne', dD_eq H.p'.ne']; simp only [bf_cb, bf_cb']
  have := bf_4 μ ν W' U' W U; rw [NN_symm _ _ W' U, H.UW', NN_symm _ _ U' W, H.WU', NN_symm _ _ W' W, H.WW', NN_symm _ _ U' U, H.UU'] at this
  rw [show bf μ ν (sb W' U') (sb W U) = 0 by linarith]; ring
lemma step : sb U' U = cb 0 (cD U W) (U'.b-U.b) (cN U U') := by
  have := H.g.ne'; have a := H.aU
  unfold cD cN cb sb; ext <;> simp only [zero_mul, mul_zero, zero_add, mul_one] <;> (try field_simp) <;> linarith
lemma link (hμ : 0 < μ) (hν : 0 < ν) : cD U' W' = cb 1 (cD U W) ((cD U' W').b - (cD U W).b) (cN U U') := by
  have h1 := H.DD; have h2 := H.DD'; have h3 := H.NN; have h4 := H.DN; have h5 := H.D'N; have h6 := H.D'D
  have a1 : (cD U W).a = 1 := rfl
  have a2 : (cD U' W').a = 1 := rfl
  have a3 : (cN U U').a = 0 := rfl
  have a4 : (cN U U').b = 1 := rfl
  generalize cD U W = D at *; generalize cD U' W' = D' at *; generalize cN U U' = N at *
  set m := D'.b - D.b
  have e : bf μ ν (sb D' (cb 1 D m N)) (sb D' (cb 1 D m N)) = bf μ ν D' D' + bf μ ν D D + m^2 * bf μ ν N N - 2 * bf μ ν D' D - 2 * m * bf μ ν D' N + 2 * m * bf μ ν D N := by
    unfold bf sb cb; ring
  rw [h1, h2, h3, h4, h5, h6] at e
  have za : (sb D' (cb 1 D m N)).a = 0 := by unfold sb cb; simp only [a1, a2, a3]; ring
  have zb : (sb D' (cb 1 D m N)).b = 0 := by unfold sb cb; simp only [a4]; ring
  have e2 : (sb D' (cb 1 D m N)).Z^2 + μ * (sb D' (cb 1 D m N)).Y^2 + ν * (sb D' (cb 1 D m N)).X^2 = 0 := by
    rw [← show bf μ ν (sb D' (cb 1 D m N)) (sb D' (cb 1 D m N)) = 0 by rw [e]; ring]
    conv_rhs => unfold bf
    rw [za, zb]; ring
  have y0 := mul_nonneg hμ.le (sq_nonneg (sb D' (cb 1 D m N)).Y)
  have x0 := mul_nonneg hν.le (sq_nonneg (sb D' (cb 1 D m N)).X)
  have z0 := sq_nonneg (sb D' (cb 1 D m N)).Z
  have hz : (sb D' (cb 1 D m N)).Z = 0 := by simpa using (show (sb D' (cb 1 D m N)).Z^2 = 0 by linarith)
  have hy : (sb D' (cb 1 D m N)).Y = 0 := by
    have : μ * (sb D' (cb 1 D m N)).Y^2 = 0 := by linarith
    simpa [hμ.ne'] using this
  have hx : (sb D' (cb 1 D m N)).X = 0 := by
    have : ν * (sb D' (cb 1 D m N)).X^2 = 0 := by linarith
    simpa [hν.ne'] using this
  ext <;> [exact sub_eq_zero.1 za; exact sub_eq_zero.1 zb; exact sub_eq_zero.1 hx; exact sub_eq_zero.1 hy; exact sub_eq_zero.1 hz]
end Q4
end Crumple
