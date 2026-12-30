import Crumple2.GSh
/-! # Stars which are one straight fold -/
open Real Set Filter Topology MeasureTheory
open scoped InnerProductSpace
noncomputable section
namespace Crumple
open Casc Crumple.Star
theorem line_of {S : Star} {θ l : ℝ} (h : S.Val θ l) {v0 v1 : S.V} (r0 : S.real v0) (r1 : S.real v1) (ro : ∀ v, S.real v → v = v0 ∨ v = v1) (hκ : S.κ v0 = S.κ v1)
    {s : ℝ} (s0 : 0 < s) (op : (S.P v1).a = -(s * (S.P v0).a) ∧ (S.P v1).b = -(s * (S.P v0).b)) (side : S.V → Bool)
    (hu : ∀ v, side v = true → h.L v = h.L v0 ∧ 0 ≤ d2 (S.P v0) (S.P v) ∧ 0 ≤ d2 (S.P v0) (S.P (S.nx v)))
    (hd : ∀ v, side v = false → h.L v = h.L v1 ∧ d2 (S.P v0) (S.P v) ≤ 0 ∧ d2 (S.P v0) (S.P (S.nx v)) ≤ 0)
    (p0 : side (S.pv v0) = false) (p1 : side (S.pv v1) = true) : h.Line := by
  have l0 := h.l0
  have e1 : ph l (S.P v1) = (-s) • ph l (S.P v0) := by unfold ph pt; rw [op.1, op.2]; ext i; fin_cases i <;> simp <;> ring
  have n0 := norm_ne_zero_iff.2 (h.p0 v0)
  have np : 0 < ‖ph l (S.P v0)‖ := norm_pos_iff.2 (h.p0 v0)
  have ee : (h.F v1).e = -(h.F v0).e := by
    show ‖ph l (S.P v1)‖⁻¹ • ph l (S.P v1) = -(‖ph l (S.P v0)‖⁻¹ • ph l (S.P v0))
    rw [e1, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos s0, smul_smul, ← neg_smul]; congr 1; field_simp
  have dd : ∀ P Q : L5, det2 (ph l P) (ph l Q) = l * d2 P Q := fun P Q => by simp [det2, ph, pt, d2]; ring
  have yy : ∀ (α β : ℝ) (P Q : L5), (h.F v0).y (α • ph l P + β • ph l Q) = ‖ph l (S.P v0)‖⁻¹ * (l * (α * d2 (S.P v0) P + β * d2 (S.P v0) Q)) := fun α β P Q => by
    rw [F_y]; congr 1
    rw [mul_add, show l*(α*d2 (S.P v0) P) = α * (l*d2 (S.P v0) P) by ring, show l*(β*d2 (S.P v0) Q) = β * (l*d2 (S.P v0) Q) by ring, ← dd, ← dd]
    simp [det2]; ring
  have Lm0 : (h.F v0).Lm = h.L v1 := (hd _ p0).1
  have Lm1 : (h.F v1).Lm = h.L v0 := (hu _ p1).1
  have co0 : ∀ x, 0 ≤ (h.F v0).y x → (h.F v0).corner x = h.L v0 x := fun x hx => by
    unfold Fold.corner; rw [ite_eq_left hx]; show (0:E3) + h.L v0 (x - 0) = _; rw [zero_add, sub_zero]
  have co1 : ∀ x, (h.F v0).y x ≤ 0 → (h.F v0).corner x = h.L v1 x := fun x hx => by
    rcases hx.lt_or_eq with k | k
    · unfold Fold.corner; rw [ite_eq_right (not_le.2 k), Lm0]; show (0:E3) + h.L v1 (x - 0) = _; rw [zero_add, sub_zero]
    · rw [co0 x k.ge, ← Lm0]
      have d := (h.F v0).decomp x
      rw [k, zero_smul, add_zero, show (h.F v0).x0 = 0 from rfl, sub_zero] at d
      rw [d, map_smul, map_smul]; exact congrArg _ (h.F v0).hL
  refine ⟨v0, v1, r0, r1, ro, hκ, ⟨ee, ?_, ?_, Lm0.symm, Lm1⟩, fun x => ?_⟩
  · show ⟪(0:E2) - 0, _⟫_ℝ = 0; rw [sub_zero, inner_zero_left]
  · show (0:E3) = (h.F v0).corner 0
    rw [co0 0 (by show 0 ≤ ⟪(0:E2) - 0, _⟫_ℝ; rw [sub_zero, inner_zero_left]), map_zero]
  · obtain ⟨v, α, a, β, b, e⟩ := h.cov x
    have i : 0 ≤ ‖ph l (S.P v0)‖⁻¹ := by positivity
    rw [h.cone_eq (v := v) ⟨α, a, β, b, e⟩]
    cases hs : side v
    · obtain ⟨q1, q2, q3⟩ := hd v hs
      rw [q1, co1 x]
      rw [e, yy]; refine mul_nonpos_of_nonneg_of_nonpos i (mul_nonpos_of_nonneg_of_nonpos l0.le ?_)
      linarith [mul_nonpos_of_nonneg_of_nonpos a q2, mul_nonpos_of_nonneg_of_nonpos b q3]
    · obtain ⟨q1, q2, q3⟩ := hu v hs
      rw [q1, co0 x]
      rw [e, yy]; positivity
open GR
variable {c : ℝ} {r : Prop} {B lam θ l : ℝ} {D N N' g o : L5} {s s1 h1 s2 h2 s4 h4 : ℝ}
theorem gst_line (H : GR r B lam (θ^2) (θ^2/l^2) D N N' g o s s1 h1 s2 h2 s4 h4) (hr : ¬ r) (cb0 : (gst r D N N' g o s s1 h1 s2 h2 s4 h4).CB c θ l) : cb0.val.Line := by
  have h := cb0.val
  have f := cb0.flat
  have d0 := H.βD0
  have h20 := H.pos H.h20; have h40 := H.pos H.h40; have s0 := H.pos H.s0; have b1 := H.B1
  have NN' : N = N' := by
    have e := H.fl hr; unfold et at e
    have a1 := mul_nonneg H.μ0.le (sq_nonneg (N.Y - N'.Y)); have a2 := mul_nonneg H.ν0.le (sq_nonneg (N.X - N'.X)); have a3 := sq_nonneg (N.Z - N'.Z)
    have z1 : (N.Z - N'.Z)^2 = 0 := by linarith
    have z2 : (θ^2) * (N.Y - N'.Y)^2 = 0 := by linarith
    have z3 : (θ^2/l^2) * (N.X - N'.X)^2 = 0 := by linarith
    have y1 := pow_eq_zero_iff (two_ne_zero) |>.1 z1
    have y2 := pow_eq_zero_iff (two_ne_zero) |>.1 ((mul_eq_zero.1 z2).resolve_left H.μ0.ne')
    have y3 := pow_eq_zero_iff (two_ne_zero) |>.1 ((mul_eq_zero.1 z3).resolve_left H.ν0.ne')
    ext
    · rw [H.Na, H.Na']
    · rw [H.Nb, H.Nb']
    · linarith
    · linarith
    · linarith
  have op : s4 = -(h4/h2 * s2) := by
    have e2 := H.e2; have e4 := H.e4; rw [← NN'] at e4
    have : (s4 * h2 + h4 * s2) * bf (θ^2) (θ^2/l^2) D (sb o g) = 0 := by linear_combination h4 * e2 + h2 * e4
    have := (mul_eq_zero.1 this).resolve_right d0.ne'
    field_simp; linarith
  have a1 := H.ar1; have a2 := H.ar2
  have P1 : 0 < s1*h2-h1*s2 := by by_contra n; nlinarith [mul_nonneg (by positivity : 0 ≤ B^4) (neg_nonneg.2 (not_lt.1 n))]
  have P2 : 0 < d2 (cb s2 D h2 N) (sb o g) := by by_contra n; nlinarith [mul_nonneg (by positivity : 0 ≤ B^3) (neg_nonneg.2 (not_lt.1 n))]
  have q0 : d2 (cb s2 D h2 N) (cb s2 D h2 N) ≤ 0 ∧ 0 ≤ d2 (cb s2 D h2 N) (cb s2 D h2 N) := by unfold d2; constructor <;> linarith
  have q4 : d2 (cb s2 D h2 N) (cb s4 D (-h4) N') = 0 := by unfold d2 cb; simp only [H.Da, H.Na, H.Nb, H.Na', H.Nb']; rw [op]; field_simp; ring
  have qh : d2 (cb s2 D h2 N) (cb s D 0 N) ≤ 0 := by
    have : d2 (cb s2 D h2 N) (cb s D 0 N) = -(h2*s) := by unfold d2 cb; simp only [H.Da, H.Na, H.Nb]; ring
    rw [this]; have := mul_pos h20 s0; linarith
  have qh1 : d2 (cb s2 D h2 N) (cb s1 D h1 N) ≤ 0 := by
    have : d2 (cb s2 D h2 N) (cb s1 D h1 N) = -(s1*h2-h1*s2) := by unfold d2 cb; simp only [H.Da, H.Na, H.Nb]; ring
    rw [this]; linarith
  have f3 : h.L (3 : Fin 5) = h.L (2 : Fin 5) := f (3 : Fin 5) hr
  have f0 : h.L (0 : Fin 5) = h.L (4 : Fin 5) := f (0 : Fin 5) hr
  have f1 : h.L (1 : Fin 5) = h.L (0 : Fin 5) := f (1 : Fin 5) (fun h => h)
  refine line_of h (v0 := (2 : Fin 5)) (v1 := (4 : Fin 5)) trivial trivial (fun v hv => ?_) rfl (s := h4/h2) (by positivity) ⟨?_, ?_⟩ (![false, false, true, true, false] : Fin 5 → Bool) (fun v hv => ?_) (fun v hv => ?_) rfl rfl
  · change Fin 5 at v; fin_cases v
    · exact absurd hv hr
    · exact hv.elim
    · exact Or.inl rfl
    · exact absurd hv hr
    · exact Or.inr rfl
  · show (cb s4 D (-h4) N').a = -(h4/h2*(cb s2 D h2 N).a); unfold cb; simp only [H.Da, H.Na, H.Na']; rw [op]; ring
  · show (cb s4 D (-h4) N').b = -(h4/h2*(cb s2 D h2 N).b); unfold cb; simp only [H.Nb, H.Nb']; rw [op]; field_simp; ring
  · change Fin 5 at v; fin_cases v
    · exact absurd hv (by decide)
    · exact absurd hv (by decide)
    · exact ⟨rfl, q0.2, P2.le⟩
    · exact ⟨f3, P2.le, q4.ge⟩
    · exact absurd hv (by decide)
  · change Fin 5 at v; fin_cases v
    · exact ⟨f0, qh, qh1⟩
    · exact ⟨f1.trans f0, qh1, q0.1⟩
    · exact absurd hv (by decide)
    · exact absurd hv (by decide)
    · exact ⟨rfl, q4.le, qh⟩
end Crumple
