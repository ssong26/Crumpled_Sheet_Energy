import Crumple2.Glue
import Crumple2.VdA
/-! # The symmetric bend: mirror images of names, points and triangles -/
open Real Set Filter Topology MeasureTheory
open scoped InnerProductSpace
noncomputable section
namespace Crumple.Casc
open Vt

/-- names of the mirror image in the line `b = M` -/
def mu (M : ℕ) : Vt → Vt
  | .A j i => .A j (2^j*M-1-i)
  | .A' j i => .A' j (2^j*M-1-i)
  | .B j i => .B j (2^j*M-i)
  | .B' j i => .B' j (2^j*M-i)
  | v => v
/-- names for which this is meant -/
def bk (M : ℕ) : Vt → Prop
  | .A j i => 1 ≤ j ∧ i+1 ≤ 2^j*M
  | .A' j i => i+1 ≤ 2^j*M
  | .B j i => 1 ≤ j ∧ i ≤ 2^j*M
  | .B' j i => i ≤ 2^j*M
  | _ => False
lemma mu_mu {M : ℕ} {u : Vt} (h : bk M u) : mu M (mu M u) = u := by
  cases u <;> simp only [bk] at h <;> simp only [mu] <;> congr 1 <;> omega
lemma mu_bk {M : ℕ} {u : Vt} (h : bk M u) : bk M (mu M u) := by
  cases u <;> simp only [bk] at h <;> simp only [mu, bk] <;> first | omega | exact ⟨h.1, by omega⟩

lemma pt_ext {a b c d : ℝ} (h : a = c) (h' : b = d) : pt a b = pt c d := by rw [h, h']

/-- twin points: mirror images on paper and in space -/
def Tw (M b l : ℝ) (P Q : L5) : Prop := Q.a = P.a ∧ Q.b = 2*M - P.b ∧ sp b l Q = rflS (Cas.nrm (b*M)) (sin (b*M)/b) (sp b l P)
lemma rfl_ring {b : ℝ} (hb : b ≠ 0) (F f r x : ℝ) : rflS (Cas.nrm F) (sin F/b) !₂[x, r * sin f / b, (1 - r * cos f)/b] =
    !₂[x, r * sin (2*F-f) / b, (1 - r * cos (2*F-f))/b] := by
  have h := sin_sq_add_cos_sq F
  have e1 : sin (2*F) = 2 * sin F * cos F := sin_two_mul F
  have e2 : cos (2*F) = 2 * cos F^2 - 1 := cos_two_mul F
  unfold rflS; rw [Cas.nrm_inner]
  ext i; fin_cases i
  · simp [Cas.nrm]
  · simp [Cas.nrm, sin_sub, e1, e2]; field_simp; ring
  · simp [Cas.nrm, cos_sub, e1, e2]; field_simp
    linear_combination (2 * r * cos f) * h
lemma sp_it_ring {b : ℝ} (hb : b ≠ 0) (l : ℝ) (j : ℕ) (r k a X : ℝ) : sp b l (up^[j] (ring (b/2^j) r (k*(b/2^j)) a k X)) =
    !₂[l * (up^[j] (ring (b/2^j) r (k*(b/2^j)) a k X)).a + b^2/l * (up^[j] (ring (b/2^j) r (k*(b/2^j)) a k X)).X,
      r * sin (k*(b/2^j)) / b, (1 - r * cos (k*(b/2^j)))/b] := by
  have p : ((2:ℝ)^j) ≠ 0 := by positivity
  have e8 : ((1/8:ℝ))^j = ((2^j)^3)⁻¹ := by rw [← pow_mul, mul_comm, pow_mul, ← inv_pow]; norm_num
  have e4 : ((1/4:ℝ))^j = ((2^j)^2)⁻¹ := by rw [← pow_mul, mul_comm, pow_mul, ← inv_pow]; norm_num
  unfold sp; rw [it_b, it_Y, it_Z, e8, e4]; unfold ring
  ext i; fin_cases i <;> simp <;> field_simp <;> ring
lemma tw_ring {M b l : ℝ} (hb : b ≠ 0) (j : ℕ) (r a X : ℝ) {k k' : ℝ} (h : k + k' = 2*(2^j*M)) :
    Tw M b l (up^[j] (ring (b/2^j) r (k*(b/2^j)) a k X)) (up^[j] (ring (b/2^j) r (k'*(b/2^j)) a k' X)) := by
  have p : ((2:ℝ)^j) ≠ 0 := by positivity
  obtain rfl : k' = 2*(2^j*M) - k := by linarith
  refine ⟨by rw [it_a', it_a']; rfl, ?_, ?_⟩
  · rw [it_b, it_b]; show (2*(2^j*M) - k)/2^j = 2*M - k/2^j; field_simp
  · rw [sp_it_ring hb, sp_it_ring hb, rfl_ring hb, show 2*(b*M) - k*(b/2^j) = (2*(2^j*M) - k)*(b/2^j) by field_simp]
    ext i; fin_cases i <;> simp [it_a', it_X]
    rfl
lemma rflS_lp (n : E3) (d t : ℝ) (x y : E3) : rflS n d ((1-t) • x + t • y) = (1-t) • rflS n d x + t • rflS n d y := by
  unfold rflS; rw [inner_add_right, inner_smul_right, inner_smul_right]; module
lemma Tw.lp {M b l : ℝ} {P Q P' Q' : L5} (h : Tw M b l P Q) (h' : Tw M b l P' Q') (t : ℝ) : Tw M b l (lp t P P') (lp t Q Q') := by
  obtain ⟨h1, h2, h3⟩ := h; obtain ⟨k1, k2, k3⟩ := h'
  refine ⟨by unfold Casc.lp; simp only; rw [h1, k1], by unfold Casc.lp; simp only; rw [h2, k2]; ring, ?_⟩
  rw [Cas.sp_lp, Cas.sp_lp, rflS_lp, h3, k3]
lemma Tw.up_cut {M b l : ℝ} {u w u' w' : L5} (h : Tw M b l (up^[1] u) (up^[1] u')) (h' : Tw M b l (up^[1] w) (up^[1] w')) :
    Tw M b l (up^[1] (cut u w)) (up^[1] (cut u' w')) := by
  show Tw M b l (up (cut u w)) (up (cut u' w'))
  have e1 : u'.a = u.a := by have := h.1; change 23/64 + 5/6*u'.a = 23/64 + 5/6*u.a at this; linarith
  have e2 : w'.a = w.a := by have := h'.1; change 23/64 + 5/6*w'.a = 23/64 + 5/6*w.a at this; linarith
  unfold cut; rw [up_lp, up_lp, e1, e2]; exact h.lp h' _

/-- heights of the points at the edge of the bend -/
structure Ht {b ν : ℝ} (S : Cas b ν) : Prop where
  C : ∀ j, -2 ≤ (S.V (C j)).b ∧ (S.V (C j)).b < 1
  P' : -2 ≤ (S.V P').b ∧ (S.V P').b < 1
  C' : -2 ≤ (S.V C').b ∧ (S.V C').b < 1
  A'' : -2 ≤ (S.V A'').b ∧ (S.V A'').b < 1

namespace Cas
section
variable {b ν : ℝ} {S : Cas b ν}
lemma hgt (j i : ℕ) : (S.V (A (j+1) i)).b = ((2*i+1 : ℕ):ℝ)/2^(j+1) ∧ (S.V (A' j i)).b = ((2*i+1 : ℕ):ℝ)/2^j ∧
    (S.V (B (j+1) i)).b = ((2*i : ℕ):ℝ)/2^(j+1) ∧ (S.V (B' j i)).b = ((2*i : ℕ):ℝ)/2^j :=
  ⟨by rw [S.bA]; push_cast; ring, by rw [S.bA']; push_cast; ring, by rw [S.bB]; push_cast; ring, by rw [S.bB']; push_cast; ring⟩
lemma hle (x j n : ℕ) : ((x:ℕ):ℝ)/2^j ≤ n ↔ x ≤ 2^j*n := by
  rw [div_le_iff₀ (by positivity), mul_comm]; exact_mod_cast Iff.rfl
lemma lhe (x j n : ℕ) : (n:ℝ) ≤ ((x:ℕ):ℝ)/2^j ↔ 2^j*n ≤ x := by
  rw [le_div_iff₀ (by positivity), mul_comm]; exact_mod_cast Iff.rfl
lemma PE (j : ℕ) : (-2 ≤ (S.V (P j)).b ∧ (S.V (P j)).b < 0) ∧ (-2 ≤ (S.V (E j)).b ∧ (S.V (E j)).b < 0) := by
  obtain ⟨y, e, h1, h2⟩ := S.hP j
  have p : (0:ℝ) < 2^j := by positivity
  have q : (-2:ℝ) ≤ -2/2^j := by rw [le_div_iff₀ p]; have := one_le_pow₀ (n := j) (one_le_two (α := ℝ)); linarith
  have q' : (-2:ℝ)/2^j < 0 := div_neg_of_neg_of_pos (by norm_num) p
  rw [e, S.hE]; exact ⟨⟨q.trans h1.le, h2⟩, q, q'⟩
end
variable {b ν : ℝ} {S : Cas b ν} (H : Ht S)
include H
/-- a triangle does not cross a line at integer height -/
lemma noStr0 {u v w : Vt} (h : Tr0 u v w) {n : ℕ} (hn : 1 ≤ n) : ((S.V u).b ≤ n ∧ (S.V v).b ≤ n ∧ (S.V w).b ≤ n) ∨ ((n:ℝ) ≤ (S.V u).b ∧ (n:ℝ) ≤ (S.V v).b ∧ (n:ℝ) ≤ (S.V w).b) := by
  have n1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have pN : ∀ j, 2^(j+1)*n = 2*(2^j*n) := fun j => by rw [pow_succ]; ring
  have p0 : ∀ j, 1 ≤ 2^j*n := fun j => Nat.mul_pos (by positivity) hn
  have low : ∀ {x : ℝ}, x < 1 → x ≤ n := fun h => h.le.trans n1
  have lo0 : ∀ {x : ℝ}, x < 0 → x ≤ n := fun h => (h.trans zero_lt_one).le.trans n1
  cases h
  case t1 j => exact .inl ⟨lo0 (PE j).2.2, lo0 (PE _).2.2, lo0 (PE _).1.2⟩
  case t2 j => exact .inl ⟨lo0 (PE j).2.2, lo0 (PE _).1.2, lo0 (PE _).1.2⟩
  case t3 j => exact .inl ⟨lo0 (PE j).1.2, lo0 (PE _).1.2, low (H.C _).2⟩
  case t4 j => exact .inl ⟨lo0 (PE _).1.2, low (H.C _).2, low (H.C _).2⟩
  case z4a => exact .inl ⟨lo0 (PE _).1.2, low (H.C _).2, low H.P'.2⟩
  case z4b => exact .inl ⟨low H.P'.2, low (H.C _).2, low (H.C _).2⟩
  case z5a => exact .inl ⟨low (H.C _).2, low (H.C _).2, low H.C'.2⟩
  case t5 j => exact .inl ⟨low (H.C _).2, low (H.C _).2, by rw [(hgt _ _).1, hle, pN]; have := p0 (j+1); omega⟩
  case z5b => exact .inl ⟨low H.C'.2, low (H.C _).2, by rw [(hgt 0 _).1, hle]; have := p0 (0+1); omega⟩
  case t6 j => exact .inl ⟨low (H.C _).2, by rw [(hgt _ _).1, hle, pN]; have := p0 (j+1); omega, by rw [(hgt _ _).2.1, hle]; have := p0 (j+1); omega⟩
  case z6 => exact .inl ⟨low H.C'.2, by rw [(hgt 0 _).1, hle]; have := p0 (0+1); omega, low H.A''.2⟩
  case z7a => exact .inl ⟨low H.A''.2, by rw [(hgt 0 _).1, hle]; have := p0 (0+1); omega, by rw [(hgt 0 _).2.2.1, hle, pN]; have := p0 0; omega⟩
  case z7b => exact .inl ⟨low H.A''.2, by rw [(hgt 0 _).2.2.1, hle, pN]; have := p0 0; omega, by rw [(hgt _ _).2.1, hle]; have := p0 0; omega⟩
  case r1 j => exact .inl ⟨low (H.C _).2, by rw [(hgt _ _).2.1, hle]; have := p0 (j+1); omega, by rw [(hgt _ _).1, hle]; have := p0 (j+1); omega⟩
  case b4 j m => 
    rw [(hgt _ _).1, (hgt _ _).2.2.1, (hgt _ _).2.2.2]; simp only [hle, lhe, pN]; omega
  case b5 j m => rw [(hgt _ _).1, (hgt _ _).2.1, (hgt _ _).2.2.2]; simp only [hle, lhe, pN]; omega
  case b6 j m => rw [(hgt _ _).1, (hgt _ _).2.1, (hgt _ _).2.2.2]; simp only [hle, lhe, pN]; omega
  case b7 j m => rw [(hgt _ _).1, (hgt _ _).2.2.1, (hgt _ _).2.2.2]; simp only [hle, lhe, pN]; omega
  case b1e j m => rw [(hgt _ _).1, (hgt _ _).2.2.1, (hgt _ _).2.2.2]; simp only [hle, lhe, pN]; omega
  case b2e j m => rw [(hgt _ _).1, (hgt _ _).2.1, (hgt _ _).2.2.2]; simp only [hle, lhe, pN]; omega
  case b3e j m _ => rw [(hgt _ _).1, (hgt _ _).2.1, (hgt _ _).2.2.1]; simp only [hle, lhe, pN]; omega
  case b1o j m => rw [(hgt _ _).1, (hgt _ _).2.1, (hgt _ _).2.2.1]; simp only [hle, lhe, pN]; omega
  case b2o j m => rw [(hgt _ _).1, (hgt _ _).2.1, (hgt _ _).2.2.2]; simp only [hle, lhe, pN]; omega
  case b3o j m => rw [(hgt _ _).1, (hgt _ _).2.2.1, (hgt _ _).2.2.2]; simp only [hle, lhe, pN]; omega
lemma noStr {u v w : Vt} (h : Tr u v w) {n : ℕ} (hn : 1 ≤ n) : ((S.V u).b ≤ n ∧ (S.V v).b ≤ n ∧ (S.V w).b ≤ n) ∨ ((n:ℝ) ≤ (S.V u).b ∧ (n:ℝ) ≤ (S.V v).b ∧ (n:ℝ) ≤ (S.V w).b) := by
  rcases h with h | h | h <;> have := noStr0 H h hn <;> tauto
/-- mirror image of a triangle -/
lemma tr_mu0 {u v w : Vt} (h : Tr0 u v w) {M : ℕ} (hM : 2 ≤ M) (h1 : 1 ≤ (S.V u).b ∧ 1 ≤ (S.V v).b ∧ 1 ≤ (S.V w).b)
    (h2 : (S.V u).b ≤ 2*M-1 ∧ (S.V v).b ≤ 2*M-1 ∧ (S.V w).b ≤ 2*M-1) : Tr (mu M w) (mu M v) (mu M u) ∧ bk M u ∧ bk M v ∧ bk M w := by
  have pN : ∀ j, 2^(j+1)*M = 2*(2^j*M) := fun j => by rw [pow_succ]; ring
  have eM : (2*(M:ℝ)-1) = ((2*M-1 : ℕ):ℝ) := by rw [Nat.cast_sub (by omega)]; push_cast; ring
  have qN : ∀ j, 2^j*(2*M-1) + 2^j = 2*(2^j*M) := fun j => by rw [← Nat.mul_succ, show (2*M-1).succ = 2*M by omega]; ring
  have p0 : ∀ j, 1 ≤ 2^j := fun j => Nat.one_le_two_pow
  rw [eM] at h2
  obtain ⟨g1, g2, g3⟩ := h2
  have no : ∀ {x : ℝ}, 1 ≤ x → x < 1 → False := fun a b => absurd a (not_le.2 b)
  have no0 : ∀ {x : ℝ}, 1 ≤ x → x < 0 → False := fun a b => absurd a (not_le.2 (b.trans zero_lt_one))
  cases h
  case t1 j => exact (no0 h1.1 (PE j).2.2).elim
  case t2 j => exact (no0 h1.1 (PE j).2.2).elim
  case t3 j => exact (no0 h1.1 (PE j).1.2).elim
  case t4 j => exact (no0 h1.1 (PE _).1.2).elim
  case z4a => exact (no0 h1.1 (PE _).1.2).elim
  case z4b => exact (no h1.1 H.P'.2).elim
  case z5a => exact (no h1.1 (H.C _).2).elim
  case t5 j => exact (no h1.1 (H.C _).2).elim
  case z5b => exact (no h1.1 H.C'.2).elim
  case t6 j => exact (no h1.1 (H.C _).2).elim
  case z6 => exact (no h1.1 H.C'.2).elim
  case z7a => exact (no h1.1 H.A''.2).elim
  case z7b => exact (no h1.1 H.A''.2).elim
  case r1 j => exact (no h1.1 (H.C _).2).elim
  case b4 j m =>
    rw [(hgt _ _).2.2.1, hle] at g1; rw [(hgt _ _).2.2.2, hle] at g2; rw [(hgt _ _).1, hle] at g3
    have := qN (j+1); have := p0 (j+1); have := p0 j; have := pow_succ 2 j
    refine ⟨?_, by unfold bk; omega, by unfold bk; omega, by unfold bk; omega⟩
    have k := Tr.g_b7 j (2^(j+1)*M-1-(m+1))
    convert k using 1 <;> simp only [mu] <;> congr 1 <;> omega
  case b5 j m =>
    rw [(hgt _ _).2.2.2, hle] at g1; rw [(hgt _ _).2.1, hle] at g2; rw [(hgt _ _).1, hle] at g3
    have := qN (j+1); have := p0 (j+1); have := p0 j; have := pow_succ 2 j
    refine ⟨?_, by unfold bk; omega, by unfold bk; omega, by unfold bk; omega⟩
    have k := Tr.g_b6 j (2^(j+1)*M-1-(m+1))
    convert k using 1 <;> simp only [mu] <;> congr 1 <;> omega
  case b6 j m =>
    rw [(hgt _ _).2.2.2, hle] at g3; rw [(hgt _ _).2.1, hle] at g2; rw [(hgt _ _).1, hle] at g1
    have := qN (j+1); have := p0 (j+1); have := p0 j; have := pow_succ 2 j
    refine ⟨?_, by unfold bk; omega, by unfold bk; omega, by unfold bk; omega⟩
    have k := Tr.f_b5 j (2^(j+1)*M-1-m-1)
    convert k using 1 <;> simp only [mu] <;> congr 1 <;> omega
  case b7 j m =>
    rw [(hgt _ _).2.2.1, hle] at g3; rw [(hgt _ _).2.2.2, hle] at g2; rw [(hgt _ _).1, hle] at g1
    have := qN (j+1); have := p0 (j+1); have := p0 j; have := pow_succ 2 j
    refine ⟨?_, by unfold bk; omega, by unfold bk; omega, by unfold bk; omega⟩
    have k := Tr.f_b4 j (2^(j+1)*M-1-m-1)
    convert k using 1 <;> simp only [mu] <;> congr 1 <;> omega
  case b1e j k =>
    rw [(hgt _ _).2.2.2, hle] at g1; rw [(hgt _ _).2.2.1, hle] at g2; rw [(hgt _ _).1, hle] at g3
    have := qN (j+1); have := qN j; have := p0 j; have := pow_succ 2 j; have := pN j
    refine ⟨?_, by unfold bk; omega, by unfold bk; omega, by unfold bk; omega⟩
    have k : Tr _ _ _ := (Tr.rot (.inl (.b3o j (2^j*M-k-2))))
    convert k using 1 <;> simp only [mu] <;> congr 1 <;> omega
  case b2e j k =>
    rw [(hgt _ _).2.2.2, hle] at g1; rw [(hgt _ _).2.1, hle] at g3; rw [(hgt _ _).1, hle] at g2
    have := qN (j+1); have := qN j; have := p0 j; have := pow_succ 2 j; have := pN j
    refine ⟨?_, by unfold bk; omega, by unfold bk; omega, by unfold bk; omega⟩
    have k : Tr _ _ _ := (.inl (.b2o j (2^j*M-k-2)))
    convert k using 1 <;> simp only [mu] <;> congr 1 <;> omega
  case b3e j k h =>
    rw [(hgt _ _).2.2.1, hle] at g3; rw [(hgt _ _).2.1, hle] at g1; rw [(hgt _ _).1, hle] at g2
    have := qN (j+1); have := qN j; have := p0 j; have := pow_succ 2 j; have := pN j
    refine ⟨?_, by unfold bk; omega, by unfold bk; omega, by unfold bk; omega⟩
    have k : Tr _ _ _ := (Tr.rot (.inl (.b1o j (2^j*M-1-k))))
    convert k using 1 <;> simp only [mu] <;> congr 1 <;> omega
  case b1o j k =>
    rw [(hgt _ _).2.2.1, hle] at g2; rw [(hgt _ _).2.1, hle] at g1; rw [(hgt _ _).1, hle] at g3
    have := qN (j+1); have := qN j; have := p0 j; have := pow_succ 2 j; have := pN j
    have hh : j ≠ 0 ∨ 2^j*M-1-k ≠ 0 := by
      by_cases j0 : j = 0
      · subst j0; right; simp at *; omega
      · exact .inl j0
    refine ⟨?_, by unfold bk; omega, by unfold bk; omega, by unfold bk; omega⟩
    have k : Tr _ _ _ := (Tr.rot (.inl (.b3e j (2^j*M-1-k) hh)))
    convert k using 1 <;> simp only [mu] <;> congr 1 <;> omega
  case b2o j k =>
    rw [(hgt _ _).2.2.2, hle] at g3; rw [(hgt _ _).2.1, hle] at g1; rw [(hgt _ _).1, hle] at g2
    have := qN (j+1); have := qN j; have := p0 j; have := pow_succ 2 j; have := pN j
    refine ⟨?_, by unfold bk; omega, by unfold bk; omega, by unfold bk; omega⟩
    have k : Tr _ _ _ := (.inl (.b2e j (2^j*M-k-2)))
    convert k using 1 <;> simp only [mu] <;> congr 1 <;> omega
  case b3o j k =>
    rw [(hgt _ _).2.2.1, hle] at g3; rw [(hgt _ _).2.2.2, hle] at g1; rw [(hgt _ _).1, hle] at g2
    have := qN (j+1); have := qN j; have := p0 j; have := pow_succ 2 j; have := pN j
    refine ⟨?_, by unfold bk; omega, by unfold bk; omega, by unfold bk; omega⟩
    have k : Tr _ _ _ := (Tr.rot (.inl (.b1e j (2^j*M-k-2))))
    convert k using 1 <;> simp only [mu] <;> congr 1 <;> omega
lemma tr_mu {u v w : Vt} (h : Tr u v w) {M : ℕ} (hM : 2 ≤ M) (h1 : 1 ≤ (S.V u).b ∧ 1 ≤ (S.V v).b ∧ 1 ≤ (S.V w).b)
    (h2 : (S.V u).b ≤ 2*M-1 ∧ (S.V v).b ≤ 2*M-1 ∧ (S.V w).b ≤ 2*M-1) : Tr (mu M w) (mu M v) (mu M u) ∧ bk M u ∧ bk M v ∧ bk M w := by
  rcases h with h | h | h
  · exact tr_mu0 H h hM h1 h2
  · obtain ⟨a, b, c, d⟩ := tr_mu0 H h hM (by tauto) (by tauto); exact ⟨a.rot, d, b, c⟩
  · obtain ⟨a, b, c, d⟩ := tr_mu0 H h hM (by tauto) (by tauto); exact ⟨a.rot.rot, c, d, b⟩
end Cas
/-- mirror images of the points -/
lemma Rowed.tw {b l : ℝ} {S : Cas b (b^2/l^2)} {s : ℕ → V4} (R : Rowed S s) (hb : b ≠ 0) {M : ℕ} {u : Vt} (h : bk M u) : Tw M b l (S.V u) (S.V (mu M u)) := by
  have c1 : ∀ j i, i+1 ≤ 2^j*M → ((2*i+1:ℝ)) + (2*((2^j*M-1-i:ℕ):ℝ)+1) = 2*(2^j*M) := fun j i h => by
    have : ((2^j*M-1-i:ℕ):ℝ) = 2^j*M - 1 - i := by rw [Nat.sub_sub, Nat.cast_sub (by omega)]; push_cast; ring
    rw [this]; ring
  have c2 : ∀ j i, i ≤ 2^j*M → ((2*i:ℝ)) + (2*((2^j*M-i:ℕ):ℝ)) = 2*(2^j*M) := fun j i h => by rw [Nat.cast_sub h]; push_cast; ring
  cases u <;> simp only [bk] at h <;> unfold mu
  case A j i =>
    obtain ⟨j, rfl⟩ : ∃ k, j = k+1 := ⟨j-1, by omega⟩
    rw [R.A, R.A]; exact tw_ring hb _ _ _ _ (c1 _ _ h.2)
  case A' j i =>
    rcases j with _ | j
    · rw [R.eA', R.eA']
      have := c1 _ _ h
      refine Tw.up_cut ?_ ?_ <;> exact tw_ring hb 1 _ _ _ (by rw [pow_zero] at *; linarith)
    · rw [R.A', R.A']; exact tw_ring hb _ _ _ _ (c1 _ _ h)
  case B j i =>
    obtain ⟨j, rfl⟩ : ∃ k, j = k+1 := ⟨j-1, by omega⟩
    rw [R.B, R.B]; exact tw_ring hb _ _ _ _ (c2 _ _ h.2)
  case B' j i =>
    rcases j with _ | j
    · rw [R.eB', R.eB']
      have := c2 _ _ h
      refine Tw.up_cut ?_ ?_ <;> exact tw_ring hb 1 _ _ _ (by rw [pow_zero] at *; linarith)
    · rw [R.B', R.B']; exact tw_ring hb _ _ _ _ (c2 _ _ h)
end Crumple.Casc
