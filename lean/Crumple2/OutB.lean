import Crumple2.OutA
/-! # Far away: sectors -/
open Real Set Filter Topology MeasureTheory
open scoped InnerProductSpace
noncomputable section
namespace Crumple
open Crumple Crumple.Star Casc RL
namespace Sys
variable {S : Star} {Y : Sys S} {θ l : ℝ} {M : ℕ} {c₀ c B lam : ℝ} {hS : S.Cls c θ l} {K : E2 → E3} {A F : Y.J → AI}
section
variable (H : Y.Ok M c₀ c B lam θ l hS) (hL : Big B lam) (Q : Glu H K A F) (c0 : 0 < c)
include H
lemma frQ (v : S.V) : ∃ p, 0 < p ∧ l ≤ B*p ∧ p ≤ B*l ∧ ∀ x, p*((Y.A v).t*((Y.A v).z x) 0) = ⟪ph l (Qs' S c v), x⟫_ℝ ∧ p*((Y.A v).t*((Y.A v).z x) 1) = det2 (ph l (Qs' S c v)) x := by
  obtain ⟨p, p1, p2, e⟩ := (H.fr v).dir
  have l0 := H.rs.l0; have B0 := H.B0; have t0 := (Y.A v).t0
  have p0 : 0 < p := by by_contra k; push Not at k; nlinarith
  have g : ∀ x i, (Y.A v).t*((Y.A v).z x) i = ((Y.A v).g x) i := fun x i => by
    unfold Sim.z; rw [(H.fr v).a, sub_zero]; simp; field_simp
  refine ⟨p, p0, p1, p2, fun x => ⟨?_, ?_⟩⟩
  · rw [g, ← (Y.A v).g.inner_map_map, e, inner2]; simp [pt]
  · rw [g, ← (H.fr v).or.det, e]; simp [det2, pt]
include c0
lemma secQ (v : S.V) {x : E2} (a : 0 ≤ det2 (ph l (Qs' S c v)) x) (b : 0 ≤ det2 x (ph l (Qs' S c (S.nx v)))) : hS.val.cone x = hS.val.L v x := by
  have hh0 : 0 < c^3/8 := by positivity
  obtain ⟨h1, h10, e1⟩ : ∃ h ≥ (0:ℝ), ph l (Qs' S c v) = ph l (S.P v) + h • ph l (S.P (S.nx v)) := by
    unfold Qs'; split_ifs
    · exact ⟨_, hh0.le, by rw [ph_cb, one_smul]⟩
    · exact ⟨0, le_rfl, by simp⟩
  rw [e1] at a
  have lin : ∀ (p q y : E2) (h : ℝ), det2 (p + h • q) y = det2 p y + h * det2 q y ∧ det2 y (p + h • q) = det2 y p + h * det2 y q := fun p q y h => by constructor <;> simp [det2] <;> ring
  have sw : ∀ p q : E2, det2 p q = - det2 q p := fun p q => by simp [det2]; ring
  rw [(lin _ _ _ _).1] at a
  by_cases k : 0 ≤ det2 x (ph l (S.P (S.nx v)))
  · refine hS.val.cone_eq ((sec_iff hS.val v x).2 ⟨?_, k⟩)
    rw [sw (ph l (S.P (S.nx v)))] at a; nlinarith
  · push Not at k
    have hs : |(S.P (S.nx v)).a| < c^5/32 := by
      by_contra q; unfold Qs' at b; rw [if_neg q] at b; linarith
    have nr : ¬ S.real (S.nx v) := small_flat hS c0 hs
    have := hS.flat _ nr; rw [pv_nx] at this; rw [← this]
    refine hS.val.cone_eq ((sec_iff hS.val _ x).2 ⟨by rw [sw]; linarith, ?_⟩)
    unfold Qs' at b; rw [if_pos hs, ph_cb, one_smul, (lin _ _ _ _).2] at b
    by_contra q; push Not at q; nlinarith
omit H in
include hS in
lemma ipb (v v' : S.V) : |⟪ph l (S.P v), ph l (S.P v')⟫_ℝ| ≤ 2*c⁻¹^2*l^2 := by
  have l1 := hS.l1
  obtain ⟨a, b, -⟩ := hS.bd v; obtain ⟨a', b', -⟩ := hS.bd v'
  have ic : 0 < c⁻¹ := by positivity
  rw [inner2]; simp only [ph, pt, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  refine (abs_add_le _ _).trans ?_
  have m1 : |(S.P v).a| * |(S.P v').a| ≤ c⁻¹^2 := by rw [sq]; gcongr
  have m2 : |(S.P v).b| * |(S.P v').b| ≤ c⁻¹^2 := by rw [sq]; gcongr
  rw [show l * (S.P v).a * (l * (S.P v').a) = l^2 * ((S.P v).a * (S.P v').a) by ring, abs_mul, abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ l^2)]
  have : c⁻¹^2 ≤ c⁻¹^2 * l^2 := le_mul_of_one_le_right (by positivity) (by nlinarith)
  nlinarith [mul_le_mul_of_nonneg_left m1 (by positivity : 0 ≤ l^2)]
omit H c0 in
include hS in
lemma arb (v : S.V) : c*l ≤ det2 (ph l (S.P v)) (ph l (S.P (S.nx v))) := by
  rw [det_ph]; have := hS.ar v; have := hS.val.l0; nlinarith
omit H c0 in
lemma mulD {p : ℝ} {q x y : E2} {a b : ℝ} (h0 : p*a = ⟪q, x⟫_ℝ) (h1 : p*b = det2 q x) : ⟪q,q⟫_ℝ * det2 x y = p*(a * det2 q y - b * ⟪q, y⟫_ℝ) := by
  rw [mul_sub, ← mul_assoc, ← mul_assoc, h0, h1]; simp only [inner2, det2]; ring
/-- far points beside a real ray are in one of the two sectors -/
lemma sec_far (hlc : 4*B^2 < c^3*lam) {u : S.V} (r : S.real u) {x : E2} (z0 : Y.k u/2 ≤ ((Y.A u).z x) 0) (z1 : |((Y.A u).z x) 1| ≤ B) :
    0 < det2 x (ph l (S.P (S.nx u))) ∧ 0 < det2 (ph l (S.P (S.pv u))) x := by
  obtain ⟨p, p0, p1, p2, hp⟩ := frQ H u
  have B0 := H.B0; have l1 := H.rs.l1; have l0 := H.rs.l0; have t0 := (Y.A u).t0
  have ek : Qs' S c u = S.P u := real_Q hS c0 r
  obtain ⟨h0, h1⟩ := hp x; rw [ek] at h0 h1
  have q0 : 0 < ⟪ph l (S.P u), ph l (S.P u)⟫_ℝ := by
    rw [real_inner_self_eq_norm_sq]; have := norm_pos_iff.2 (hS.val.p0 u); positivity
  have kl := H.kl1 u
  have key : 2*c⁻¹^2*l^2*B < ((Y.A u).z x) 0 * (c*l) := by
    have e1 : 2*c⁻¹^2*l^2*B * (2*B*c^2) = 4*B^2*l^2 := by field_simp; ring
    have e2 : 4*B^2*l^2 < c^3*lam*l^2 := mul_lt_mul_of_pos_right hlc (by positivity)
    have e3 : c^3*l*(lam*l) ≤ c^3*l*(B*(2*((Y.A u).z x) 0)) := mul_le_mul_of_nonneg_left (kl.trans (mul_le_mul_of_nonneg_left (by linarith) B0.le)) (by positivity)
    refine lt_of_mul_lt_mul_right ?_ (by positivity : 0 ≤ 2*B*c^2)
    rw [e1]; nlinarith
  have main : ∀ w D : ℝ, |w| ≤ 2*c⁻¹^2*l^2 → c*l ≤ D → 0 < ((Y.A u).z x) 0 * D - ((Y.A u).z x) 1 * w := fun w D hw hD => by
    have z00 : 0 < ((Y.A u).z x) 0 := by have := H.k0 u; linarith
    have a1 := mul_le_mul_of_nonneg_left hD z00.le
    have a2 : |((Y.A u).z x) 1 * w| ≤ B*(2*c⁻¹^2*l^2) := by rw [abs_mul]; gcongr
    have := (abs_le.1 a2).2; linarith
  constructor
  · have m := main _ _ (ipb (hS := hS) c0 u (S.nx u)) (arb (hS := hS) u)
    have e := mulD (y := ph l (S.P (S.nx u))) h0 h1
    refine (mul_pos_iff_of_pos_left q0).1 ?_
    rw [e]
    have : 0 < p*((Y.A u).t*(((Y.A u).z x) 0 * det2 (ph l (S.P u)) (ph l (S.P (S.nx u))) - ((Y.A u).z x) 1 * ⟪ph l (S.P u), ph l (S.P (S.nx u))⟫_ℝ)) := by positivity
    linarith
  · have ar := arb (hS := hS) (S.pv u); rw [nx_pv] at ar
    have sw : ∀ p q : E2, det2 p q = - det2 q p := fun p q => by simp [det2]; ring
    have m := main (-⟪ph l (S.P u), ph l (S.P (S.pv u))⟫_ℝ) _ (by rw [abs_neg]; exact ipb (hS := hS) c0 u (S.pv u)) ar
    have e := mulD (y := ph l (S.P (S.pv u))) h0 h1
    refine (mul_pos_iff_of_pos_left q0).1 ?_
    rw [sw _ x, mul_neg, e, sw (ph l (S.P u)) (ph l (S.P (S.pv u)))]
    have : 0 < p*((Y.A u).t*(((Y.A u).z x) 0 * det2 (ph l (S.P (S.pv u))) (ph l (S.P u)) - ((Y.A u).z x) 1 * -⟪ph l (S.P u), ph l (S.P (S.pv u))⟫_ℝ)) := by positivity
    linarith
/-- points of a sector close to its side do not go far back -/
lemma z0low {u : S.V} (r : S.real u) {x q : E2} (hi : |⟪ph l (S.P u), q⟫_ℝ| ≤ 2*c⁻¹^2*l^2) (hdt : c*l ≤ |det2 (ph l (S.P u)) q|) {α β : ℝ} (a : 0 ≤ α) (b : 0 ≤ β) (e : x = α • ph l (S.P u) + β • q)
    (z1 : |((Y.A u).z x) 1| ≤ B) : -(2*B^4*c⁻¹^3*l) ≤ ((Y.A u).z x) 0 := by
  obtain ⟨p, p0, p1, p2, hp⟩ := frQ H u
  have B0 := H.B0; have l1 := H.rs.l1; have l0 := H.rs.l0; have t0 := (Y.A u).t0; have t1 := (H.fr u).t1; have tB := (H.fr u).t0
  have B1 := H.B1
  have ek : Qs' S c u = S.P u := real_Q hS c0 r
  obtain ⟨h0, h1⟩ := hp x; rw [ek] at h0 h1
  have q0 : 0 ≤ ⟪ph l (S.P u), ph l (S.P u)⟫_ℝ := real_inner_self_nonneg
  have d : det2 (ph l (S.P u)) x = β * det2 (ph l (S.P u)) q := by rw [e]; simp [det2]; ring
  rw [e, inner_add_right, real_inner_smul_right, real_inner_smul_right, ← e] at h0
  set t := (Y.A u).t
  set z := (Y.A u).z x
  have b1 : β*(c*l) ≤ B*l*B := by
    calc β*(c*l) ≤ β*|det2 (ph l (S.P u)) q| := mul_le_mul_of_nonneg_left hdt b
      _ = |p*(t*z 1)| := by rw [h1, d, abs_mul, abs_of_nonneg b]
      _ = p*(t*|z 1|) := by rw [abs_mul, abs_mul, abs_of_pos p0, abs_of_pos t0]
      _ ≤ (B*l)*(1*B) := by gcongr
      _ = _ := by ring
  have b2 : β ≤ B^2*c⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ c0]
    refine le_of_mul_le_mul_right ?_ l0; linarith
  have b3 : -(B^2*c⁻¹*(2*c⁻¹^2*l^2)) ≤ β * ⟪ph l (S.P u), q⟫_ℝ := by
    have : |β * ⟪ph l (S.P u), q⟫_ℝ| ≤ B^2*c⁻¹*(2*c⁻¹^2*l^2) := by rw [abs_mul, abs_of_nonneg b]; gcongr
    exact (abs_le.1 this).1
  have b4 : -(B^2*c⁻¹*(2*c⁻¹^2*l^2)) ≤ p*(t*z 0) := by rw [h0]; have := mul_nonneg a q0; linarith
  by_contra k; push Not at k
  have ic : 0 < c⁻¹ := by positivity
  have k1 : p*(t*z 0) < p*(t*-(2*B^4*c⁻¹^3*l)) := by gcongr
  have pt1 : l ≤ B^2*(p*t) := by calc l ≤ B*p := p1
                                     _ ≤ B*p*(B*t) := le_mul_of_one_le_right (by positivity) tB
                                     _ = _ := by ring
  have : l*(2*B^2*c⁻¹^3*l) ≤ B^2*(p*t)*(2*B^2*c⁻¹^3*l) := by gcongr
  nlinarith
end
end Sys
end Crumple
