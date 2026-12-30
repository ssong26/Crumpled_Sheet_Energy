import Crumple2.LowG
/-! # The rungs of a whole bend -/
open Real Set Filter Topology MeasureTheory
open scoped InnerProductSpace
noncomputable section
namespace Crumple.Casc
open Crumple Crumple.Star Vt
variable {c b l : ℝ} {S : Cas b (b^2/l^2)}

theorem bd_exists' : ∃ c > 0, c ≤ 1 ∧ ∃ β > 0, ∀ b l : ℝ, 0 < b → b ≤ β → 1 ≤ l → ∃ S : Cas b (b^2/l^2), BD c b l S ∧ LowS b l S := by
  obtain ⟨c, c0, c1, h⟩ := allOK
  have e1 : ∀ᶠ z in FF, (pA' z 0).a < (qB z 0).a ∧ (pB' z 0).a < (qB z 0).a := by
    have a := (t_pA' 0).a; have a' := (t_pB' 0).a; have a2 := (t_qB 0).a
    filter_upwards [a.eventually_lt_const (show (rl ((9/128 - 23/64)*(6/5)) 0 (40/37) (-1/6)).a < -1/5 by unfold rl; norm_num),
      a'.eventually_lt_const (show (rl ((-15/128 - 23/64)*(6/5)) 0 (40/37) (-1/6)).a < -1/5 by unfold rl; norm_num),
      a2.eventually_const_lt (show -1/5 < (rl (-1/8) 0 (40/37) (-1/6)).a by unfold rl; norm_num)] with z h1 h2 h3 using ⟨h1.trans h3, h2.trans h3⟩
  obtain ⟨β, β0, H⟩ := casc_rowed (h.and (hz_ev.and (ln_ev.and e1)))
  refine ⟨c, c0, c1, min β (1/10), by positivity, fun b l b0 b1 hl => ?_⟩
  obtain ⟨s, S₀, D, h1, R, V, x, k⟩ := H b l b0 (b1.trans (min_le_left _ _)) hl
  exact ⟨D.cas, {
    b0 := b0
    l1 := hl
    h0 := V
    ht := R.ht fun J => (k J).2.1
    tw := fun M u h => R.tw b0.ne' h
    hV := ⟨s, fun j i => by show S₀.V _ = _; rw [h1]⟩
    pl := LD.pla h1 b0.ne' D
    x0 := x
    vq := fun w v e r => all_vd R (ex_cas D) b0 hl V c0 (fun J => (k J).1) w v e r }, low_ev b0 (b1.trans (min_le_right _ _)) R V x (k 1).2.2.1 (fun _ => (k 1).2.2.2)⟩

namespace LowS
variable (L : LowS b l S)
include L
/-- the facet below the first crease of the cylinder is the first strip of the cylinder -/
lemma N6 (l1 : 1 ≤ l) : cN (S.V (Lf 5)) (S.V (Lf 6)) = gN b (1/2*b) := by
  have b0 := L.b0; have b1 := L.b1
  have h := pp_dn (by positivity) (by positivity) (L.q4 5)
  have h2 := gr_Q' b0 b1 0 0
  have a10 : S.V (Rt 5) = gr b (ρr b * cos (b/2)) (23/64) (0+1/2) := by have := L.gQ 0; push_cast at this; exact this
  rw [show 5+1 = 0+6 by rfl, L.gD 0, show S.V (Lf (0+6)) = gr b (ρr b) (1/8) (0+1) by rw [L.gU]; push_cast; rfl, a10, ← h2] at h
  have ab := congrArg L5.b h; have aX := congrArg L5.X h; have aY := congrArg L5.Y h; have aZ := congrArg L5.Z h
  rw [show S.V (Lf 6) = gr b (ρr b) (1/8) (0+1) by rw [L.U6]; norm_num]
  generalize hN : cN (S.V (Lf 5)) (gr b (ρr b) (1/8) (0+1)) = N at *
  have na : N.a = 0 := by rw [← hN]; rfl
  have nb : N.b = 1 := by rw [← hN]; rfl
  generalize -((gr b (ρr b) (1/8) (0+1)).b - _ + _) = t at *
  simp only [pp, pl, gN, nb] at ab aX aY aZ ⊢
  have ht : t = -(1/2) := by linarith
  subst ht
  ext <;> simp only
  · exact na
  · exact nb
  · linarith
  · rw [zero_add] at aY; linarith
  · rw [zero_add] at aZ; linarith
end LowS
/-- the upper end of the bend -/
def upL (S : Cas b (b^2/l^2)) (M : ℕ) : RL where
  U := fun i => tr (2*M) ((sin (2*M*b)/b - 2*M)/b^2) ((1-cos (2*M*b))/b^2) (ro b (-1) (2*M*b) (ng ((lowL S).U (7-1-i))))
  D := fun i => ro b (-1) (2*M*b) (ng ((lowL S).D (7-1-i)))
  N := fun i => ro b (-1) (2*M*b) (Crumple.nn2 ((lowL S).N (7-i)))
  w := fun i => (lowL S).w (7-1-i)
  g := fun i => (lowL S).g (7-2-i)
  m := fun i => (lowL S).m (7-2-i)
  r := fun i => (lowL S).r (7-1-i)
  qa := fun i => (lowL S).qb (7-1-i)
  qb := fun i => (lowL S).qa (7-1-i)
def Bq (M : ℕ) : ℝ := (2*M+1)^3
def Bu (M : ℕ) : ℝ := Bl M*(1+3*Bq M+Bq M^2) + Bq M
lemma r2_r2 (x : E2) : r2 (r2 x) = x := by unfold r2; ext i; fin_cases i <;> simp [pt]
lemma r2_rfl (M : ℝ) (x : E2) : r2 x + pt 0 (2*M) = rflP M x := by unfold r2 rflP; ext i; fin_cases i <;> simp [pt] <;> ring
lemma rflS_rS {b : ℝ} (b0 : b ≠ 0) (M : ℝ) (y : E3) : rflS (Cas.nrm (b*M)) (sin (b*M)/b) y =
    !₂[0, 2*M+b^2*((sin (2*M*b)/b - 2*M)/b^2), b*((1-cos (2*M*b))/b^2)] + rS (-1) (2*M*b) (r3 y) := by
  have e1 : sin (2*M*b) = 2 * sin (b*M) * cos (b*M) := by rw [← sin_two_mul]; ring_nf
  have e2 : cos (2*M*b) = 2 * cos (b*M)^2 - 1 := by rw [← cos_two_mul]; ring_nf
  have h := sin_sq_add_cos_sq (b*M)
  unfold rflS rS r3; rw [Cas.nrm_inner, e1, e2]
  ext i; fin_cases i
  · simp [Cas.nrm]
  · simp [Cas.nrm]; field_simp; ring
  · simp [Cas.nrm]; field_simp; linear_combination (2 - 2*b*y 2) * h
theorem up_ok (D : BD c b l S) (L : LowS b l S) {M : ℕ} (hM : 2 ≤ M) : (upL S M).ok (Bu M) b l (S.KB M) (S.TB M) 7 := by
  have b0 := L.b0; have b1 := L.b1
  have M2 : (2:ℝ) ≤ M := by exact_mod_cast hM
  have H := (low_ok D L hM).trunc (n' := 7) (by omega)
  have R := H.rev (K' := fun x => r3 (S.KB M (r2 x))) (T' := fun x y z => S.TB M (r2 z) (r2 y) (r2 x)) (fun x => by rw [r2_r2])
    (fun x y z h => by rw [r2_r2, r2_r2, r2_r2]; exact h) (fun x y z h => Cas.TB_rot (Cas.TB_rot h))
  have x0 : 0 ≤ 2*M*b := by positivity
  have Mq : 2*(M:ℝ) ≤ Bq M ∧ (2*(M:ℝ))^2 ≤ Bq M ∧ (2*(M:ℝ))^3 ≤ Bq M := by unfold Bq; refine ⟨?_, ?_, ?_⟩ <;> nlinarith [sq_nonneg (M:ℝ), pow_pos (by linarith : (0:ℝ) < M) 3]
  refine R.rot b0 (by linarith) (by norm_num : |(-1:ℝ)| = 1) (Q := Bq M) ?_ ?_ ?_ ?_ le_rfl ?_ ?_
  · rw [abs_of_nonneg x0]; exact mul_le_mul_of_nonneg_right Mq.1 b0.le
  · rw [abs_of_nonneg (by positivity)]; exact Mq.1
  · have s1 := sin_le x0; have s2 := sin_ge_sub_cube x0
    have e : (sin (2*M*b)/b - 2*M)/b^2 = (sin (2*M*b) - 2*M*b)/b^3 := by field_simp
    rw [e, abs_div, abs_of_pos (by positivity : 0 < b^3), div_le_iff₀ (by positivity)]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right Mq.2.2 (by positivity))
    rw [abs_le, ← mul_pow]; constructor <;> nlinarith [pow_nonneg x0 3]
  · have s1 := one_sub_sq_div_two_le_cos (x := 2*M*b); have s2 := cos_le_one (2*M*b)
    rw [abs_div, abs_of_pos (by positivity : 0 < b^2), div_le_iff₀ (by positivity)]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right Mq.2.1 (by positivity))
    rw [abs_le, ← mul_pow]; constructor <;> nlinarith [sq_nonneg (2*M*b)]
  · intro i hi x hx
    have hx0 : x 0 = l/8 := by
      rcases hx with rfl | ⟨h, t, -, rfl⟩
      · show l * ((lowL S).U (7-1-i)).a = _; rw [H.Ua _ (by omega)]; ring
      · show l * (((lowL S).U (7-1-i)).a + (0 * _ + (t * _) * (-(((lowL S).N (7-(i+1))).a)))) = _
        rw [H.Ua _ (by omega), H.Na _ (by omega)]; ring
    have := Cas.KB_sym D (M := M) (by omega) (z := r2 x) (by show l/8 ≤ x 0; rw [hx0])
    rw [← r2_rfl, r2_r2, rflS_rS b0.ne'] at this; exact this
  · intro p q o h
    have := Cas.TB_sym h
    rw [← r2_rfl, ← r2_rfl, ← r2_rfl, r2_r2, r2_r2, r2_r2] at this; exact this
end Crumple.Casc
