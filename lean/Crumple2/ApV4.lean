import Crumple2.ApV3
/-! # The apex vertex: its star -/
open Real Set Filter Topology MeasureTheory
open scoped InnerProductSpace
noncomputable section
namespace Crumple
open Crumple.Star Casc RL
lemma NN_sq {θ l : ℝ} (l0 : l ≠ 0) (P Q : L5) : θ^2 * NN (θ^2) (θ^2/l^2) P Q = ‖sp θ l P - sp θ l Q‖^2 - ‖ph l P - ph l Q‖^2 := by
  have k := NN_meaning θ l 1 l0 P Q
  rw [show θ^2 * (1/l)^2 = θ^2/l^2 by field_simp] at k
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_two]
  simp [sp, ph, pt, sq_abs] at *
  linear_combination -k
namespace Sys
variable {S : Star} {Y : Sys S} {θ l : ℝ} {M : ℕ} {c₀ c B lam : ℝ} {hS : S.Cls c θ l} (H : Y.Ok M c₀ c B lam θ l hS)
variable (θ l lam) in
/-- the lifted edge points seen from the apex -/
def PO (j : Y.J) : L5 := cO θ l (xG θ l j) (yG θ l j - lam • sp θ l Y.C)
/-- the star of the apex -/
def sO (H : Y.Ok M c₀ c B lam θ l hS) : Star := ⟨Y.J, H.su, PO θ l lam, fun _ => 1, rr⟩
include H
lemma Ok.crb (hL : Big B lam) (v : S.V) (p : ℝ) (p1 : l ≤ B*p) (p2 : p ≤ B*l) : CrB B lam θ l (Y.b v) (Y.k v) (Y.A v).t p :=
  ⟨H.B2, (H.pB (by norm_num)).trans hL.h, H.rs.θ0, H.rs.θ1, H.rs.l1, (H.blk v).b0, H.bθ2 v, H.kl1 v, H.kl2 v, (H.fr v).t0, (H.fr v).t1, p1, p2⟩
lemma Ok.gbd (hL : Big B lam) (j : Y.J) : 2/25 ≤ (g θ l j).a ∧ (g θ l j).a ≤ 1 ∧ Lb (2*B) 1 1 0 (g θ l j) := by
  obtain ⟨t1, t2⟩ := H.tt_bd (H.hl3 ((H.pB (by norm_num)).trans hL.h)) j.1 j.2.isLt
  have R := (H.blk j.1).ok
  have a := R.Ua _ j.2.isLt; have b := R.Da _ j.2.isLt
  have B0 := H.B0
  have e : g θ l j = cb 1 ((Y.R j.1).U j.2) (Y.tt θ l j.1 j.2) ((Y.R j.1).D j.2) := rfl
  set t := Y.tt θ l j.1 j.2
  have at1 : |t| ≤ 1 := by rw [abs_le]; constructor <;> linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [e]; simp only [cb]; rw [a, b]; linarith
  · rw [e]; simp only [cb]; rw [a, b]; linarith
  · obtain ⟨u0, u1, u2, u3, u4⟩ := H.UB j.1 j.2.isLt; obtain ⟨d0, d1, d2', d3, d4⟩ := H.DB j.1 j.2.isLt
    have m : ∀ {x y : ℝ}, Ob B 1 1 0 x → Ob B 1 1 0 y → Ob (2*B) 1 1 0 (1*x + t*y) := fun {x y} hx hy => by
      simp only [Ob, pow_one, pow_zero, mul_one] at *
      refine (abs_add_le _ _).trans ?_
      rw [one_mul, abs_mul]
      have := mul_le_mul at1 hy (abs_nonneg _) zero_le_one
      linarith
    rw [e]; exact ⟨m u0 d0, m u1 d1, m u2 d2', m u3 d3, m u4 d4⟩
lemma Ok.PO_bd (hL : Big B lam) (j : Y.J) : (|(PO θ l lam j).a| ≤ lam^2 ∧ |(PO θ l lam j).b| ≤ lam^2 ∧ |(PO θ l lam j).X| ≤ lam^2 ∧ |(PO θ l lam j).Y| ≤ lam^2 ∧ |(PO θ l lam j).Z| ≤ lam^2) ∧ 1 ≤ |(PO θ l lam j).a| := by
  have R := H.rs
  have ar := R.ar j.1
  obtain ⟨α, β, hα, hβ, hn⟩ := R.n_comb j.1 (S.nx j.1) (ar.trans (mul_le_mul_of_nonneg_left (le_abs_self _) H.B0.le))
  obtain ⟨g0, g1, g2⟩ := H.gbd hL j
  have N := H.crb hL j.1 l (le_mul_of_one_le_left R.l0.le H.B1) (le_mul_of_one_le_left R.l0.le H.B1)
  obtain ⟨A1, A2, r0, r1, r2, h1, h2, h3, h4, h5, e, a0⟩ := crd (H.fr j.1) (H.crb hL j.1) g0 g1 g2 (R.bd j.1) (R.bd (S.nx j.1)) (R.a0 j.1) (R.LQ j.1) (R.LQ' j.1) hα hβ hn R.CB R.Ca R.Cb
  have e' : PO θ l lam j = _ := e
  rw [e']
  have z : |(0:ℝ)| ≤ B := by rw [abs_zero]; exact H.B0.le
  have z' : |(0:ℝ)| ≤ 23*B^7 := by rw [abs_zero]; have := H.B0; positivity
  obtain ⟨q0, q1, q2, q3, q4⟩ := R.bd j.1; obtain ⟨p0, p1, p2, p3, p4⟩ := R.bd (S.nx j.1); obtain ⟨c0, c1, c2⟩ := R.CB
  have k0 := N.fin5 h1 h2 q0 p0 z z'; have k1 := N.fin5 h1 h2 q1 p1 z z'
  rw [mul_zero, sub_zero, add_zero] at k0 k1
  exact ⟨⟨k0, k1, N.fin5 h1 h2 q2 p2 c0 h3, N.fin5 h1 h2 q3 p3 c1 h4, N.fin5 h1 h2 q4 p4 c2 h5⟩, a0⟩
/-- the number of rungs -/
lemma Ok.n_le (v : S.V) : (Y.n v : ℝ) ≤ 4*B^2 := by
  have R := (H.blk v).ok
  have B0 := H.B0; have B1 := H.B1
  have s : ∀ i, i < Y.n v → (i:ℝ) ≤ B*(((Y.R v).U i).b - ((Y.R v).U 0).b) := fun i => by
    induction i with
    | zero => intro _; simp
    | succ i ih =>
      intro hi
      have := ih (by omega)
      have w := R.win i hi 0 ⟨by norm_num, le_rfl⟩
      rw [zero_mul, add_zero] at w
      rw [R.nU i hi]; simp only [pp]; rw [R.Nb _ hi.le]; push_cast; linarith
  have n1 := (H.blk v).n1
  have a := s (Y.n v - 1) (by omega)
  have b1 := (H.UB v (i := Y.n v - 1) (by omega)).2.1; have b2 := (H.UB v (i := 0) (by omega)).2.1
  simp only [Ob, pow_one, pow_zero, mul_one] at b1 b2
  rw [abs_le] at b1 b2
  have : ((Y.n v - 1 : ℕ):ℝ) = Y.n v - 1 := by rw [Nat.cast_sub n1]; simp
  rw [this] at a
  have : B*(((Y.R v).U (Y.n v - 1)).b - ((Y.R v).U 0).b) ≤ B*(2*B) := mul_le_mul_of_nonneg_left (by linarith [b1.2, b2.1]) B0.le
  nlinarith
lemma Ok.cardJ (hL : Big B lam) : (Fintype.card Y.J : ℝ) ≤ lam^2 := by
  have B0 := H.B0; have B1 := H.B1; have B2 := H.B2
  rw [Fintype.card_sigma]; simp only [Fintype.card_fin]; push_cast
  calc _ ≤ ∑ _v : S.V, 4*B^2 := Finset.sum_le_sum fun v _ => H.n_le v
    _ = Fintype.card S.V * (4*B^2) := by simp
    _ ≤ B * (B^2*B^2) := by have := H.rs.card; gcongr; nlinarith
    _ = B^5 := by ring
    _ ≤ B^8000 := H.pB (by norm_num)
    _ ≤ lam := hL.h
    _ ≤ _ := by have := H.B1.trans H.ll; nlinarith
/-- some rung is folded -/
lemma Ok.exr : ∃ j : Y.J, rr j := by
  obtain ⟨v, hv⟩ := hS.ex
  by_contra c
  have B := H.blk v
  have e : ∀ i ≤ Y.n v, (Y.R v).N i = (Y.R v).N 0 := fun i => by
    induction i with
    | zero => intro _; rfl
    | succ i ih => intro hi; rw [B.ok.f0 i hi (fun h => c ⟨⟨v, ⟨i, hi⟩⟩, h⟩)]; exact ih (by omega)
  have := e _ le_rfl
  rw [B.N0, B.Nn] at this
  have z := congrArg L5.Z this
  simp only [gN, sin_neg] at z
  have b0 := B.b0
  have ph : 0 < Y.φ v := by
    have hb := (H.real v hv).2.1
    rw [hb] at b0
    by_contra q; push Not at q
    exact absurd b0 (not_lt.2 (div_nonpos_of_nonpos_of_nonneg q (by positivity)))
  have : 0 < sin (Y.φ v/2) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [(H.fr v).φπ, pi_pos])
  have h2 : -sin (Y.φ v/2) = sin (Y.φ v/2) := by field_simp at z; linarith
  linarith
end Sys
end Crumple
