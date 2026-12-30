import Crumple2.Phy
/-! # The points of the edge of the hole on the creases -/
open Real Set Filter Topology MeasureTheory
open scoped InnerProductSpace
noncomputable section
namespace Crumple
open Crumple.Star Casc RL

/-- the parameter of the edge point on the crease `U + t D` -/
def tG (μ ν : ℝ) (U D o : L5) : ℝ := bf μ ν (sb o U) (sb o U) / (2 * bf μ ν D (sb o U))
/-- the edge point -/
def gG (μ ν : ℝ) (U D o : L5) : L5 := cb 1 U (tG μ ν U D o) D

/-- bounds of the apex vector -/
structure Ap (B L μ ν : ℝ) (o : L5) : Prop where
  B2 : 2 ≤ B
  L1 : 1 ≤ L
  μ0 : 0 < μ
  μ1 : μ ≤ 1
  ν0 : 0 < ν
  ν1 : ν ≤ 1
  oa : o.a = 0
  ob : o.b = 0
  X0 : L^2 ≤ B * o.X
  X1 : o.X ≤ B * L^2
  Y : |o.Y| ≤ B * L
  Z : |o.Z| ≤ B * L
  νX : ν * o.X ≤ B
  win : |Sq μ ν o - o.X/5| ≤ o.X/100
namespace Ap
variable {B L μ ν : ℝ} {o : L5} (H : Ap B L μ ν o)
include H
lemma B0 : 0 < B := by linarith [H.B2]
lemma Xp : 0 < o.X := by have := H.X0; have := H.B2; have := H.L1; by_contra h; push Not at h; nlinarith [mul_nonneg H.B0.le (neg_nonneg.2 h)]
/-- the products with a bounded vector -/
lemma bo {P : L5} (hP : Lb B 1 1 0 P) : |bf μ ν P o - P.a*o.X| ≤ 4*B^2*L := by
  obtain ⟨-, h1, h2, h3, h4⟩ := hP
  simp only [Ob, pow_one, pow_zero, mul_one] at h1 h2 h3 h4
  have b := H.B0; have L1 := H.L1; have X0 := H.Xp
  have m : ∀ u v : ℝ, |u| ≤ B → |v| ≤ B*L → |u*v| ≤ B^2*L := fun u v hu hv => by
    rw [abs_mul]; calc _ ≤ B*(B*L) := by gcongr
                    _ = _ := by ring
  have a1 := m _ _ h1 H.Y; have a2 := m _ _ h4 H.Z
  have a3 : |μ*(P.Y*o.Y)| ≤ B^2*L := by
    rw [abs_mul, abs_of_pos H.μ0]; exact (mul_le_of_le_one_left (abs_nonneg _) H.μ1).trans (m _ _ h3 H.Y)
  have a4 : |ν*(P.X*o.X)| ≤ B^2*L := by
    rw [show ν*(P.X*o.X) = P.X*(ν*o.X) by ring]
    refine m _ _ h2 ?_
    rw [abs_of_pos (mul_pos H.ν0 X0)]; exact H.νX.trans (le_mul_of_one_le_right b.le L1)
  have e : bf μ ν P o - P.a*o.X = P.b*o.Y + P.Z*o.Z + μ*(P.Y*o.Y) + ν*(P.X*o.X) := by unfold bf; rw [H.oa, H.ob]; ring
  rw [e, abs_le]; simp only [abs_le] at a1 a2 a3 a4; constructor <;> linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2, a4.1, a4.2]
omit H in
lemma bb (B2 : 2 ≤ B) (μ0 : 0 < μ) (μ1 : μ ≤ 1) (ν0 : 0 < ν) (ν1 : ν ≤ 1) {P Q : L5} (hP : Lb B 1 1 0 P) (hQ : Lb B 1 1 0 Q) : |bf μ ν P Q| ≤ 7*B^2 := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := hP; obtain ⟨k0, k1, k2, k3, k4⟩ := hQ
  simp only [Ob, pow_one, pow_zero, mul_one] at *
  have m : ∀ u v : ℝ, |u| ≤ B → |v| ≤ B → |u*v| ≤ B^2 := fun u v hu hv => by
    rw [abs_mul, sq]; gcongr
  have m' : ∀ s u v : ℝ, 0 < s → s ≤ 1 → |u| ≤ B → |v| ≤ B → |s*(u*v)| ≤ B^2 := fun s u v s0 s1 hu hv => by
    rw [abs_mul, abs_of_pos s0]; exact (mul_le_of_le_one_left (abs_nonneg _) s1).trans (m u v hu hv)
  have a1 := m _ _ h0 k2; have a2 := m _ _ h2 k0; have a3 := m _ _ h1 k3; have a4 := m _ _ h3 k1; have a5 := m _ _ h4 k4
  have a6 := m' _ _ _ μ0 μ1 h3 k3; have a7 := m' _ _ _ ν0 ν1 h2 k2
  unfold bf; rw [abs_le]; simp only [abs_le] at a1 a2 a3 a4 a5 a6 a7
  constructor <;> linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2, a4.1, a4.2, a5.1, a5.2, a6.1, a6.2, a7.1, a7.2]
omit H in
lemma bf_sb (P Q R : L5) : bf μ ν P (sb Q R) = bf μ ν P Q - bf μ ν P R := by unfold bf sb; ring
omit H in
lemma bf_sb2 (P Q : L5) : bf μ ν (sb P Q) (sb P Q) = bf μ ν P P - 2*bf μ ν Q P + bf μ ν Q Q := by unfold bf sb; ring
lemma qo : bf μ ν o o = Sq μ ν o := by unfold bf Sq; rw [H.oa, H.ob]; ring
/-- numerator and denominator -/
lemma nd {U D : L5} (hU : Lb B 1 1 0 U) (hD : Lb B 1 1 0 D) (Ua : U.a = 1/8) (Da : D.a = 1) (hL : 10^5*B^3 ≤ L) :
    |bf μ ν (sb o U) (sb o U) + o.X/20| ≤ o.X/80 ∧ |bf μ ν D (sb o U) - o.X| ≤ o.X/80 := by
  have b := H.B0; have b2 := H.B2; have L1 := H.L1; have X0 := H.X0
  have a1 := H.bo hU; have a2 := H.bo hD; have a3 := bb b2 H.μ0 H.μ1 H.ν0 H.ν1 hU hU; have a4 := bb b2 H.μ0 H.μ1 H.ν0 H.ν1 hD hU
  have w := H.win
  have key : 15*B^2*L ≤ o.X/1000 := by
    have : B*(15000*B^2*L) ≤ B*o.X := by
      calc _ = (15000*B^3)*L := by ring
        _ ≤ L*L := by
          have : 0 < B^3 := by positivity
          exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)
        _ = L^2 := by ring
        _ ≤ _ := X0
    linarith [le_of_mul_le_mul_left this b]
  have k2 : 7*B^2 ≤ 7*B^2*L := le_mul_of_one_le_right (by positivity) L1
  rw [Ua] at a1; rw [Da] at a2
  rw [bf_sb2, bf_sb, H.qo]
  simp only [abs_le] at *
  have : 0 ≤ B^2*L := by positivity
  constructor <;> constructor <;> linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2, a4.1, a4.2, w.1, w.2]
lemma t_bd {U D : L5} (hU : Lb B 1 1 0 U) (hD : Lb B 1 1 0 D) (Ua : U.a = 1/8) (Da : D.a = 1) (hL : 10^5*B^3 ≤ L) :
    -1/25 ≤ tG μ ν U D o ∧ tG μ ν U D o ≤ -1/100 := by
  obtain ⟨h1, h2⟩ := H.nd hU hD Ua Da hL
  have X0 := H.Xp
  rw [abs_le] at h1 h2
  have p : 0 < 2 * bf μ ν D (sb o U) := by linarith [h2.1]
  unfold tG; rw [le_div_iff₀ p, div_le_iff₀ p]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
/-- the edge point has power zero -/
lemma g0 {U D : L5} (hU : Lb B 1 1 0 U) (hD : Lb B 1 1 0 D) (Ua : U.a = 1/8) (Da : D.a = 1) (hL : 10^5*B^3 ≤ L) (q : bf μ ν D D = 0) :
    bf μ ν (sb o (gG μ ν U D o)) (sb o (gG μ ν U D o)) = 0 := by
  obtain ⟨-, h2⟩ := H.nd hU hD Ua Da hL
  have X0 := H.Xp
  rw [abs_le] at h2
  have p : bf μ ν D (sb o U) ≠ 0 := by have := h2.1; intro e; rw [e] at this; linarith
  have e : bf μ ν (sb o (gG μ ν U D o)) (sb o (gG μ ν U D o)) = bf μ ν (sb o U) (sb o U) - 2 * tG μ ν U D o * bf μ ν D (sb o U) + (tG μ ν U D o)^2 * bf μ ν D D := by
    unfold gG; generalize tG μ ν U D o = t; unfold bf sb cb; ring
  rw [e, q]; unfold tG; field_simp; ring
end Ap
/-- the apex vector of a system in the frame of a ray -/
lemma Sys.Ok.ap {S : Star} {Y : Sys S} {M : ℕ} {c₀ c B lam θ l : ℝ} {hS : S.Cls c θ l} (H : Y.Ok M c₀ c B lam θ l hS) (v : S.V) :
    Ap (B^5) lam (Y.b v^2) (Y.b v^2/Y.k v^2) (Y.o θ l v) := by
  have B2 := H.B2; have B0 : 0 < B := by linarith
  have B1 : 1 ≤ B := by linarith
  have lam1 : 1 ≤ lam := B1.trans H.ll
  have lam0 : 0 < lam := by linarith
  have θ0 := H.rs.θ0; have θ1 := H.rs.θ1; have l0 := H.rs.l0; have l1 := H.rs.l1
  have b0 := (H.blk v).b0; have b1 := (H.blk v).b1
  have k1 := (H.blk v).k1
  have k0 : 0 < Y.k v := by linarith
  have F := H.fr v
  have κ0 := (Y.A v).t0; have κB := F.t0; have κ1 := F.t1
  have θb := H.bθ1 v; have bθ := H.bθ2 v; have kl1 := H.kl1 v; have kl2 := H.kl2 v
  have hw := H.win v
  have c0 := F.c0; have c0' := F.c0'; have c1 := F.c1; have c2 := F.c2
  set C := (Y.A v).G.symm (Casc.sp θ l Y.C)
  have oX : (Y.o θ l v).X = lam*Y.k v*C 0/((Y.A v).t*Y.b v^2) := by unfold Sys.o oL; rw [H.lmE]
  have oY : (Y.o θ l v).Y = lam*C 1/((Y.A v).t*Y.b v^2) := by unfold Sys.o oL; rw [H.lmE]
  have oZ : (Y.o θ l v).Z = lam*C 2/((Y.A v).t*Y.b v) := by unfold Sys.o oL; rw [H.lmE]
  have θ2 : θ^2 ≤ B^2*Y.b v^2 := by rw [← mul_pow]; exact pow_le_pow_left₀ θ0.le θb 2
  have b2 : Y.b v^2 ≤ B^2*θ^2 := by rw [← mul_pow]; exact pow_le_pow_left₀ b0.le bθ 2
  have b21 : Y.b v^2 ≤ 1 := pow_le_one₀ b0.le b1
  have C0 : 0 < C 0 := by by_contra h; push Not at h; nlinarith [mul_nonneg B0.le (mul_nonneg l0.le (neg_nonneg.2 h)), sq_pos_of_pos θ0]
  refine ⟨by calc (2:ℝ) ≤ B := B2
                _ ≤ B^5 := by simpa using pow_le_pow_right₀ B1 (show 1 ≤ 5 by norm_num), lam1, by positivity, b21, by positivity, ?_, rfl, rfl, ?_, ?_, ?_, ?_, ?_, hw⟩
  · rw [div_le_one (by positivity)]; exact b21.trans (one_le_pow₀ k1)
  · rw [oX, mul_div_assoc', le_div_iff₀ (by positivity)]
    calc lam^2*((Y.A v).t*Y.b v^2) ≤ lam^2*(1*(B^2*θ^2)) := by gcongr
      _ ≤ lam^2*(1*(B^2*(B*(l*C 0)))) := by gcongr
      _ = B^3*lam*(lam*l)*C 0 := by ring
      _ ≤ B^3*lam*(B*Y.k v)*C 0 := by gcongr
      _ = B^4*(lam*Y.k v*C 0) := by ring
      _ ≤ _ := by gcongr <;> first | exact B1 | norm_num
  · rw [oX, div_le_iff₀ (by positivity)]
    calc lam*Y.k v*C 0 ≤ lam*(B*(lam*l))*C 0 := by gcongr
      _ = B*lam^2*(l*C 0) := by ring
      _ ≤ B*lam^2*(B*(B^2*Y.b v^2)) := mul_le_mul_of_nonneg_left (c0'.trans (by gcongr)) (by positivity)
      _ = B^4*lam^2*Y.b v^2*1 := by ring
      _ ≤ B^4*lam^2*Y.b v^2*(B*(Y.A v).t) := by gcongr
      _ = _ := by ring
  · rw [oY, abs_div, abs_mul, abs_of_pos lam0, abs_of_pos (by positivity : 0 < (Y.A v).t*Y.b v^2), div_le_iff₀ (by positivity)]
    calc lam*|C 1| ≤ lam*(B*(B^2*Y.b v^2)) := mul_le_mul_of_nonneg_left (c1.trans (by gcongr)) (by positivity)
      _ = B^3*lam*Y.b v^2*1 := by ring
      _ ≤ B^4*lam*Y.b v^2*(B*(Y.A v).t) := by gcongr <;> first | exact B1 | norm_num
      _ = _ := by ring
  · rw [oZ, abs_div, abs_mul, abs_of_pos lam0, abs_of_pos (by positivity : 0 < (Y.A v).t*Y.b v), div_le_iff₀ (by positivity)]
    calc lam*|C 2| ≤ lam*(B*(B*Y.b v)) := mul_le_mul_of_nonneg_left (c2.trans (by gcongr)) (by positivity)
      _ = B^2*lam*Y.b v*1 := by ring
      _ ≤ B^4*lam*Y.b v*(B*(Y.A v).t) := by gcongr <;> first | exact B1 | norm_num
      _ = _ := by ring
  · rw [oX, show Y.b v^2/Y.k v^2*(lam*Y.k v*C 0/((Y.A v).t*Y.b v^2)) = lam*C 0/((Y.A v).t*Y.k v) by field_simp, div_le_iff₀ (by positivity)]
    have : l*(lam*C 0) ≤ l*(B^5*((Y.A v).t*Y.k v)) := by
      calc _ = lam*(l*C 0) := by ring
        _ ≤ lam*(B*1) := mul_le_mul_of_nonneg_left (c0'.trans (mul_le_mul_of_nonneg_left (pow_le_one₀ θ0.le θ1) B0.le)) lam0.le
        _ ≤ lam*(B*l) := by gcongr
        _ = B*(lam*l)*1 := by ring
        _ ≤ B*(B*Y.k v)*(B*(Y.A v).t) := by gcongr
        _ = B^3*((Y.A v).t*Y.k v)*1 := by ring
        _ ≤ B^5*((Y.A v).t*Y.k v)*l := by gcongr <;> first | exact B1 | norm_num
        _ = _ := by ring
    exact le_of_mul_le_mul_left this l0
end Crumple
