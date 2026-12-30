import Crumple2.SurN
/-! # Comparison of the scales of the vertices -/
open Real Set Filter Topology MeasureTheory
open scoped InnerProductSpace
noncomputable section
namespace Crumple
open Crumple Crumple.Star Casc RL
lemma Sim.comp_le (A : Sim) (x y : E2) (i : Fin 2) : A.t * |(A.z x) i - (A.z y) i| ≤ ‖x - y‖ := by
  have h := A.z_dist x y
  have : |(A.z x - A.z y) i| ≤ ‖A.z x - A.z y‖ := by
    have := EuclideanSpace.norm_eq (A.z x - A.z y)
    rw [this]; refine abs_le_sqrt ?_
    rw [Fin.sum_univ_two]; fin_cases i <;> simp <;> positivity
  rw [h, PiLp.sub_apply] at this
  calc _ ≤ A.t * (A.t⁻¹ * ‖x-y‖) := mul_le_mul_of_nonneg_left this A.t0.le
    _ = _ := by rw [← mul_assoc, mul_inv_cancel₀ A.t0.ne', one_mul]
namespace Sys
variable {S : Star} {Y : Sys S} {θ l : ℝ} {M : ℕ} {c₀ c B lam : ℝ} {hS : S.Cls c θ l} {K : E2 → E3} {A F : Y.J → AI} {E : S.V → E2 → E2 → Prop}
/-- row from which on a triangle is far from the hole -/
def N0 (c₀ : ℝ) : ℕ := ⌈hD c₀⌉₊ + 5
lemma N0_h {c₀ : ℝ} {n : ℕ} (h : N0 c₀ ≤ n) : hD c₀ * (2^n)⁻¹ ≤ 1 := by
  rw [← div_eq_mul_inv, div_le_one (by positivity)]
  have a : (⌈hD c₀⌉₊ : ℝ) ≤ 2^⌈hD c₀⌉₊ := by exact_mod_cast Nat.lt_two_pow_self.le
  refine (Nat.le_ceil _).trans (a.trans (pow_le_pow_right₀ (by norm_num) ?_)); unfold N0 at h; omega
/-- a named vertex in row `n` -/
lemma Nam.row {v : S.V} {S0 : Cas (Y.φ v/(8*M)) ((Y.φ v/(8*M))^2/Y.k v^2)} (D : BD c₀ (Y.φ v/(8*M)) (Y.k v) S0) {z : E2} {r : ℕ} {k : Fin 3} {w : Vt} (N : Nam S0 z r k w) :
    Y.k v * Casc.gg (r+1) ≤ Y.k v*(69/32) - z 0 ∧ Y.k v*(69/32) - z 0 ≤ Y.k v*(6/5*Casc.gg r) := by
  have l0 : 0 < Y.k v := by linarith [D.l1]
  have g : Gd w ∧ Casc.ro w = r := by
    have h1 := N.rk; have h2 := N.r; cases w <;> simp only [Casc.rk, rw', Casc.ro] at h1 h2 ⊢ <;> first | omega | exact ⟨trivial, h2⟩ | (rename_i j i; cases j <;> first | omega | exact ⟨trivial, h2⟩)
  obtain ⟨a, b⟩ := gap_b D w g.1
  rw [g.2] at a b
  have e : z 0 = Y.k v * (S0.V w).a := by
    rcases N.z with h | h <;> rw [h] <;> simp [rflP, pt, ph]
  rw [e, ← mul_sub]; exact ⟨mul_le_mul_of_nonneg_left a l0.le, mul_le_mul_of_nonneg_left b l0.le⟩
lemma Sg.row {k : ℝ} (k0 : 0 < k) {n r : ℕ} {m : ℝ} {z : E2} (h : Sg c₀ k n m z) (a : k * Casc.gg (r+1) ≤ k*(69/32) - z 0) (b : k*(69/32) - z 0 ≤ k*(6/5*Casc.gg r)) : r ≤ n+3 ∧ n ≤ r+2 := by
  have h1 := h.g1.trans b; have h2 := a.trans h.g2
  exact ⟨by have := row_le (n := n+2) (r := r) (le_of_mul_le_mul_left h1 k0); omega, by have := row_le (n := r+1) (r := n) (le_of_mul_le_mul_left h2 k0); omega⟩
/-- vertices of the hole, or a vertex of a strip -/
inductive Bg (H : Y.Ok M c₀ c B lam θ l hS) (S0 : ∀ v, Cas (Y.φ v/(8*M)) ((Y.φ v/(8*M))^2/Y.k v^2)) (E : S.V → E2 → E2 → Prop) (x : E2) (t : ℝ) : Prop
  | big (h : x = 0 ∨ (∃ j : Y.J, x = xG θ l j) ∨ ∃ j : Y.J, x = xH j) (t1 : 1 ≤ 2*B*t) : Bg H S0 E x t
  | B (v : S.V) (r : ℕ) (k : Fin 3) (w : Vt) (rv : S.real v) (e : ∃ y, E v ((Y.A v).z x) ((Y.A v).z y)) (hx : Y.k v/8 < ((Y.A v).z x) 0) (n : Nam (S0 v) ((Y.A v).z x) r k w) (ht : t = (Y.A v).t * (2^r)⁻¹) : Bg H S0 E x t
lemma Ki.bg {H : Y.Ok M c₀ c B lam θ l hS} {S0 : ∀ v, Cas (Y.φ v/(8*M)) ((Y.φ v/(8*M))^2/Y.k v^2)} {D : E2 →L[ℝ] E3} {x : E2} {t θ' l' : ℝ} (h : Ki H E S0 D x t θ' l') : Bg H S0 E x t ∧ t ≤ 1 := by
  have B2 := H.B2
  cases h
  case O => exact ⟨.big (.inl rfl) (by linarith), le_rfl⟩
  case G j => exact ⟨.big (.inr (.inl ⟨j, rfl⟩)) (by linarith), le_rfl⟩
  case H j r _ => exact ⟨.big (.inr (.inr ⟨j, rfl⟩)) (by have := (H.fr j.1).t0; linarith), by have := (H.fr j.1).t1; have := (Y.A j.1).t0; linarith⟩
  case B v r k w rv e hx n d =>
    refine ⟨.B v r k w rv e hx n rfl, ?_⟩
    have := (H.fr v).t1; have h1 := (Y.A v).t0
    have : ((2:ℝ)^r)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
    nlinarith
section
variable (H : Y.Ok M c₀ c B lam θ l hS) {S0 : ∀ v, Cas (Y.φ v/(8*M)) ((Y.φ v/(8*M))^2/Y.k v^2)} (hc : 0 < c₀) (hL : Big B lam) (h : EF Y M c₀ E) (s : ∀ v, S.real v → Sv Y M c₀ E v (S0 v))
include H hc hL h s
/-- a triangle at a strip vertex -/
lemma Ok.tri_B {x a b p : E2} {f : E2 →₀ ℝ} (t : ST H x a b) (hp : Rp x a b f p) {v : S.V} (rv : S.real v) (e : ∃ y, E v ((Y.A v).z x) ((Y.A v).z y)) (hx : Y.k v/8 < ((Y.A v).z x) 0) :
    ∃ n, ∃ m : ℝ, |m| ≤ Prof.WW M (Y.φ v) ∧ Sg c₀ (Y.k v) n m ((Y.A v).z x) ∧ Sg c₀ (Y.k v) n m ((Y.A v).z p) := by
  obtain ⟨y, e⟩ := e
  obtain ⟨j, rfl, hj, hc'⟩ := h.o.cell H e
  have t' := H.tri_v hL hj t hp (.inl rfl) hc' hx
  have q := s _ rv
  rw [q.hT] at t'
  obtain ⟨n, m, m1, a1, a2, a3⟩ := TS_sg q.P hc t'
  obtain ⟨α, β, γ, a, b, c, s, e, -⟩ := hp
  exact ⟨n, m, m1, a1, by rw [e, zcomb _ s]; exact a1.comb a2 a3 a b c s⟩
/-- a triangle at a point well inside a strip -/
lemma Ok.tri_P {x a b p : E2} {f : E2 →₀ ℝ} (t : ST H x a b) (hp : Rp x a b f p) {v : S.V} (rv : S.real v) (h0 : Y.k v/8 < ((Y.A v).z p) 0) (h1 : |((Y.A v).z p) 1| ≤ Prof.WW M (Y.φ v) + 2) :
    ∃ n, ∃ m : ℝ, |m| ≤ Prof.WW M (Y.φ v) ∧ Sg c₀ (Y.k v) n m ((Y.A v).z x) ∧ Sg c₀ (Y.k v) n m ((Y.A v).z p) ∧ Y.T v ((Y.A v).z x) ((Y.A v).z a) ((Y.A v).z b) := by
  obtain ⟨n2, u0, u1⟩ := H.str rv
  obtain ⟨h2, h3⟩ := abs_le.1 h1
  obtain ⟨j, rfl, hj, hc'⟩ := H.mem3 n2 h0.le (by rw [u0]; linarith) (by rw [u1]; linarith)
  have t' := H.tri_v hL hj t hp (.inr rfl) hc' h0
  have q := s _ rv
  have t2 := t'
  rw [q.hT] at t'
  obtain ⟨n, m, m1, a1, a2, a3⟩ := TS_sg q.P hc t'
  obtain ⟨α, β, γ, a, b, c, s, e, -⟩ := hp
  exact ⟨n, m, m1, a1, by rw [e, zcomb _ s]; exact a1.comb a2 a3 a b c s, t2⟩
/-- the strip of a vertex -/
lemma Ok.same {v v' : S.V} {x a b : E2} (t : Y.T v ((Y.A v).z x) ((Y.A v).z a) ((Y.A v).z b)) (e : ∃ y, E v' ((Y.A v').z x) ((Y.A v').z y)) (hx : Y.k v'/8 < ((Y.A v').z x) 0) : v' = v := by
  obtain ⟨y, e⟩ := e
  obtain ⟨j, rfl, hj, hc'⟩ := h.o.cell H e
  obtain ⟨j1, rfl, h1, F⟩ := H.loc_b t (Rp.v1 _ _ _)
  exact ((H.only3 hL hj hc' hx F.c).2 h1).symm
/-- a corner of the hole in a triangle of a strip -/
lemma Ok.big_T {v : S.V} {x a b : E2} (t : Y.T v ((Y.A v).z x) ((Y.A v).z a) ((Y.A v).z b)) (hx : x = 0 ∨ (∃ j : Y.J, x = xG θ l j) ∨ ∃ j : Y.J, x = xH j) : ((Y.A v).z x) 0 = Y.k v/8 := by
  have k1 := H.kp v
  obtain ⟨x0, -, -⟩ := (H.bs v).lo t
  obtain ⟨j1, rfl, h1, F⟩ := H.loc_b t (Rp.v1 _ _ _)
  rcases hx with rfl | ⟨j, rfl⟩ | ⟨j, rfl⟩
  · exfalso
    have : (Y.A j1.1).z 0 = 0 := by unfold Sim.z; rw [(H.fr j1.1).a]; simp
    rw [this] at x0; simp at x0; linarith
  · have := H.jG hL j F.c; simp at this
  · by_contra k
    have k' := lt_of_le_of_ne x0 (Ne.symm k)
    have := (H.only3 hL h1 F.c k' (H.sH hL j).1).1
    simp at this
/-- constant of the comparison -/
def Cg (B c₀ : ℝ) : ℝ := B * 2^(N0 c₀ + 10)
set_option maxHeartbeats 1000000 in
theorem Ok.grow0 {x a b p : E2} {f : E2 →₀ ℝ} (t : ST H x a b) (hp : Rp x a b f p) {x' a' b' p' : E2} {f' : E2 →₀ ℝ} (t' : ST H x' a' b') (hp' : Rp x' a' b' f' p') {τ τ' : ℝ}
    (g : Bg H S0 E x τ) (τ1 : τ ≤ 1) (g' : Bg H S0 E x' τ') (τ0 : 0 < τ') : τ ≤ Cg B c₀ * (τ' + ‖p - p'‖) := by
  have B2 := H.B2; have B0 := H.B0
  have n0 := norm_nonneg (p - p')
  have P1 : (1:ℝ) ≤ 2^(N0 c₀) := one_le_pow₀ (by norm_num)
  have C1 : 1024 * B ≤ Cg B c₀ := by unfold Cg; rw [pow_add]; nlinarith
  rcases g' with ⟨-, h1⟩ | ⟨v, s', k', w', rv, e', hx', N', rfl⟩
  · nlinarith
  obtain ⟨n, m, m1, a1, a2⟩ := Ok.tri_B H hc hL h s t' hp' rv e' hx'
  have k1 := H.kp v; have k0 : 0 < Y.k v := by linarith
  have q := s _ rv
  obtain ⟨r1, r2⟩ := N'.row q.P.bd
  obtain ⟨s1, s2⟩ := Sg.row k0 a1 r1 r2
  have t0 := (Y.A v).t0; have tB := (H.fr v).t0; have tl := (H.fr v).t1
  have pw : ∀ {i j : ℕ}, i ≤ j → ((2:ℝ)^j)⁻¹ ≤ (2^i)⁻¹ := fun {i j} h => inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) h)
  have one : ∀ {i : ℕ}, s' ≤ i → i ≤ N0 c₀ + 10 → 1 ≤ Cg B c₀ * ((Y.A v).t * (2^s')⁻¹) := fun {i} h1 h2 => by
    have a : (2^(N0 c₀+10))⁻¹ ≤ ((2:ℝ)^s')⁻¹ := pw (h1.trans h2)
    calc (1:ℝ) = 2^(N0 c₀+10) * (2^(N0 c₀+10))⁻¹ := (mul_inv_cancel₀ (by positivity)).symm
      _ ≤ (B * (Y.A v).t) * 2^(N0 c₀+10) * (2^(N0 c₀+10))⁻¹ := by
          rw [mul_assoc]; exact le_mul_of_one_le_left (by positivity) tB
      _ ≤ (B * (Y.A v).t) * 2^(N0 c₀+10) * (2^s')⁻¹ := by gcongr
      _ = _ := by unfold Cg; ring
  have far : (Y.A v).t ≤ 10 * ‖p - p'‖ → τ ≤ Cg B c₀ * ((Y.A v).t * (2^s')⁻¹ + ‖p - p'‖) := fun h => by
    have : 0 ≤ Cg B c₀ * ((Y.A v).t * (2^s')⁻¹) := by unfold Cg; positivity
    have : 1024 * B * ‖p-p'‖ ≤ Cg B c₀ * ‖p-p'‖ := by gcongr
    nlinarith
  by_cases hn : n ≤ N0 c₀
  · have := one (i := n+3) s1 (by omega); have : 0 ≤ Cg B c₀ * ‖p-p'‖ := by unfold Cg; positivity
    linarith
  push Not at hn
  have h1 := N0_h (c₀ := c₀) hn.le
  have z1 : |((Y.A v).z p') 1| ≤ Prof.WW M (Y.φ v) + 1 := by
    have := abs_le.1 (a2.h.trans h1); have := abs_le.1 m1; rw [abs_le]; constructor <;> linarith
  have d0 := (Y.A v).comp_le p p' 0; have d1 := (Y.A v).comp_le p p' 1
  have n5 : 6 ≤ n := by unfold N0 at hn; omega
  have z0 : Y.k v * (69/32) - ((Y.A v).z p') 0 ≤ Y.k v * (6/5 * Casc.gg 6) := a2.g2.trans (mul_le_mul_of_nonneg_left (by linarith [gg_anti n5]) k0.le)
  have g5 : Casc.gg 6 = 69/32*(15625/46656) := by unfold Casc.gg; norm_num
  by_cases x1 : Prof.WW M (Y.φ v) + 2 < |((Y.A v).z p) 1|
  · refine far ?_
    have : 1 ≤ |((Y.A v).z p) 1 - ((Y.A v).z p') 1| := by have := abs_sub_abs_le_abs_sub (((Y.A v).z p) 1) (((Y.A v).z p') 1); linarith
    nlinarith
  push Not at x1
  by_cases x0 : ((Y.A v).z p) 0 ≤ Y.k v/8
  · refine far ?_
    have : 1 ≤ |((Y.A v).z p) 0 - ((Y.A v).z p') 0| := by
      rw [abs_sub_comm]; refine le_trans ?_ (le_abs_self _); rw [g5] at z0; linarith
    nlinarith
  push Not at x0
  obtain ⟨n', m', m1', a1', a2', T'⟩ := Ok.tri_P H hc hL h s t hp rv x0 x1
  -- the vertex of the first triangle
  have key : τ ≤ 4 * ((Y.A v).t * (2^n')⁻¹) ∨ n' ≤ 1 := by
    rcases g with ⟨bx, -⟩ | ⟨v', r, k, w, rv', e, hx, N, rfl⟩
    · right
      have e := Ok.big_T H hc hL h s T' bx
      have := a1'.g2; rw [e] at this
      by_contra kk; push Not at kk
      have g2 : Casc.gg 2 = 69/32*(25/36) := by unfold Casc.gg; norm_num
      have := Casc.gg_anti kk; rw [show Nat.succ 1 = 2 from rfl, g2] at this
      nlinarith [mul_le_mul_of_nonneg_left this k0.le]
    · left
      obtain rfl := Ok.same H hc hL h s T' e hx
      obtain ⟨r1, r2⟩ := N.row q.P.bd
      obtain ⟨-, s4⟩ := Sg.row k0 a1' r1 r2
      have := pw s4
      have e4 : ((2:ℝ)^(r+2))⁻¹ = (2^r)⁻¹/4 := by rw [pow_add, mul_inv]; ring
      rw [e4] at this; nlinarith
  by_cases nn : n ≤ n' + 5
  · have T1 : 0 ≤ Cg B c₀ * ‖p-p'‖ := by unfold Cg; positivity
    rcases key with k | k
    · have p1 := pw (show s' ≤ n'+8 by omega)
      have e4 : ((2:ℝ)^(n'+8))⁻¹ = (2^n')⁻¹/256 := by rw [pow_add, mul_inv]; norm_num; ring
      rw [e4] at p1
      have q0 : 0 < ((2:ℝ)^s')⁻¹ := by positivity
      have : τ ≤ 1024 * ((Y.A v).t * (2^s')⁻¹) := k.trans (by nlinarith)
      have q1 : 0 < (Y.A v).t * ((2:ℝ)^s')⁻¹ := by positivity
      have : 1024 * B * ((Y.A v).t * (2^s')⁻¹) ≤ Cg B c₀ * ((Y.A v).t * (2^s')⁻¹) := by gcongr
      nlinarith
    · have := one (i := n+3) s1 (by unfold N0 at *; omega); linarith
  · push Not at nn
    have gn := Casc.gg_anti (show n'+6 ≤ n by omega)
    have g6 : Casc.gg (n'+6) = 15625/46656 * Casc.gg n' := by unfold Casc.gg; rw [pow_add]; norm_num; ring
    have g2 : Casc.gg (n'+2) = 25/36 * Casc.gg n' := by unfold Casc.gg; rw [pow_add]; norm_num; ring
    have gp := Casc.gg_pos n'
    have D : Casc.gg n'/5 ≤ |((Y.A v).z p) 0 - ((Y.A v).z p') 0| := by
      rw [abs_sub_comm]; refine le_trans ?_ (le_abs_self _)
      have u1 := a2'.g1; have u2 := a2.g2
      have u3 : Y.k v * (6/5*Casc.gg n) ≤ Y.k v * (6/5 * (15625/46656 * Casc.gg n')) := mul_le_mul_of_nonneg_left (by rw [← g6]; linarith) k0.le
      rw [g2] at u1
      have : Casc.gg n'/5 ≤ Y.k v * (Casc.gg n'/5) := le_mul_of_one_le_left (by positivity) k1
      linarith
    have D' : (Y.A v).t * (Casc.gg n'/5) ≤ ‖p - p'‖ := le_trans (mul_le_mul_of_nonneg_left D t0.le) d0
    rcases key with k | k
    · have : (2^n')⁻¹ ≤ Casc.gg n' := by
        have : ((2:ℝ)^n')⁻¹ ≤ (5/6)^n' := by rw [← inv_pow]; exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
        unfold Casc.gg; have : (0:ℝ) < (5/6)^n' := by positivity
        linarith
      have : τ ≤ 20 * ‖p-p'‖ := k.trans (by nlinarith)
      have T1 : 0 ≤ Cg B c₀ * ((Y.A v).t * (2^s')⁻¹) := by unfold Cg; positivity
      have : 1024 * B * ‖p-p'‖ ≤ Cg B c₀ * ‖p-p'‖ := by gcongr
      nlinarith
    · refine far ?_
      have := Casc.gg_anti k; have g1 : Casc.gg 1 = 69/32*(5/6) := by unfold Casc.gg; norm_num
      rw [g1] at this; nlinarith
end
end Sys
end Crumple
