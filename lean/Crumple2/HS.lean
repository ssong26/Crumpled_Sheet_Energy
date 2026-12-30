import Crumple2.LineOf
/-! # The star of an inner point of a crease -/
open Real Set Filter Topology MeasureTheory
open scoped InnerProductSpace
noncomputable section
namespace Crumple
open Casc Crumple.Star

/-- a crease `D` between two facets, with bounds -/
structure CR (B μ ν : ℝ) (D N N' : L5) : Prop where
  B2 : 2 ≤ B
  μ0 : 0 < μ
  μ1 : μ ≤ 1
  ν0 : 0 < ν
  ν1 : ν ≤ 1
  Da : D.a = 1
  Na : N.a = 0
  Nb : N.b = 1
  Na' : N'.a = 0
  Nb' : N'.b = 1
  bD : Lb B 1 1 0 D
  bN : Lb B 1 1 0 N
  bN' : Lb B 1 1 0 N'
  qD : bf μ ν D D = 0
  qN : bf μ ν N N = 0
  qN' : bf μ ν N' N' = 0
  DN : bf μ ν D N = 0
  DN' : bf μ ν D N' = 0
  f1 : 1 ≤ B * et μ ν N N'
  f2 : 1 ≤ B * (4 - (μ + ν*D.b^2) * et μ ν N N')

/-- rays with coordinates `s`, `h` in the facets; `up`: in the facet above -/
def hR {n : ℕ} (D N N' : L5) (s h : Fin n → ℝ) (up : Fin n → Bool) (i : Fin n) : L5 := cb (s i) D (h i) (if up i then N else N')
/-- combinatorics of the star; `0` and `m` are the two real rays, `0 .. m-1` lie in the facet above -/
structure HC {n : ℕ} [NeZero n] (B : ℝ) (m : Fin n) (s h : Fin n → ℝ) (up : Fin n → Bool) : Prop where
  card : (n : ℝ) ≤ B^3
  bs : ∀ i, |s i| ≤ B
  bh : ∀ i, |h i| ≤ B
  ar : ∀ i, 1 ≤ B^2 * (s i * h (i+1) - h i * s (i+1))
  s0 : 1 ≤ B * s 0
  sm : 1 ≤ B * (-s m)
  h0 : h 0 = 0
  hm : h m = 0
  upi : ∀ i, up i = true → 0 ≤ h i ∧ 0 ≤ h (i+1) ∧ (up (i+1) = true ∨ h (i+1) = 0)
  dni : ∀ i, up i = false → h i ≤ 0 ∧ h (i+1) ≤ 0 ∧ (up (i+1) = false ∨ h (i+1) = 0)
  sw : ∀ i, i ≠ 0 → i ≠ m → up (i + -1) = up i
  u0 : up 0 = true ∧ up (0 + -1) = false
  um : up m = false ∧ up (m + -1) = true
  e0 : 1 ≤ B * h (0+1) ∧ 1 ≤ B * (-h (0 + -1))
  em : 1 ≤ B * h (m + -1) ∧ 1 ≤ B * (-h (m+1))
def hst {n : ℕ} [NeZero n] (m : Fin n) (D N N' : L5) (s h : Fin n → ℝ) (up : Fin n → Bool) : Star := stq (fun i => i = 0 ∨ i = m) (hR D N N' s h up)

variable {n : ℕ} [NeZero n] {B θ l : ℝ} {m : Fin n} {D N N' : L5} {s h : Fin n → ℝ} {up : Fin n → Bool}
section
variable {μ ν : ℝ} (C : CR B μ ν D N N')
include C
lemma hR_d2 (i j : Fin n) : d2 (hR D N N' s h up i) (hR D N N' s h up j) = s i * h j - h i * s j := by
  unfold d2 hR cb; rcases up i with _ | _ <;> rcases up j with _ | _ <;> simp only [C.Da, C.Na, C.Nb, C.Na', C.Nb'] <;> simp only [Bool.false_eq_true, if_false, if_true, C.Na, C.Nb, C.Na', C.Nb'] <;> ring
lemma hR_same {i j : Fin n} (e : up i = up j ∨ h i = 0 ∨ h j = 0) : NN μ ν (hR D N N' s h up i) (hR D N N' s h up j) = 0 := by
  have z : ∀ (s : ℝ) (F F' : L5), cb s D 0 F = cb s D 0 F' := fun s F F' => by unfold cb; ext <;> simp only <;> ring
  have n1 := fun s h s' h' => NN_cb C.qD C.qN C.DN s h s' h'
  have n2 := fun s h s' h' => NN_cb C.qD C.qN' C.DN' s h s' h'
  unfold hR
  rcases e with e | e | e
  · rw [e]; cases up j
    · exact n2 _ _ _ _
    · exact n1 _ _ _ _
  · rw [e]; cases up j
    · rw [z _ _ N']; exact n2 _ _ _ _
    · rw [z _ _ N]; exact n1 _ _ _ _
  · rw [e]; cases up i
    · rw [z (s j) _ N']; exact n2 _ _ _ _
    · rw [z (s j) _ N]; exact n1 _ _ _ _
lemma hR_opp {i j : Fin n} (e : up i = true) (e' : up j = false) : NN μ ν (hR D N N' s h up i) (hR D N N' s h up j) = -(h i * (-h j) * et μ ν N N') := by
  unfold hR; rw [e, e']; have := NN_fold C.Na C.Nb C.Na' C.Nb' C.qD C.qN C.qN' C.DN C.DN' (s i) (h i) (s j) (-h j); rw [neg_neg] at this; exact this
end
theorem hst_cb (C : CR B (θ^2) (θ^2/l^2) D N N') (H : HC B m s h up) (θ1 : θ ≤ 1) (l1 : 1 ≤ l) (v : (hst m D N N' s h up).Val θ l) :
    (hst m D N N' s h up).CB ((B^6)⁻¹^4/2) θ l := by
  have b2 := C.B2; have b1 : 1 ≤ B := by linarith
  have c1 : (B^6)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ b1)
  have low : ∀ {x : ℝ} {k : ℕ}, 1 ≤ B^k * x → k ≤ 6 → (B^6)⁻¹ ≤ x := fun {x k} h hk => by
    have x0 : 0 < x := by by_contra c; have := mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ B^k) (not_lt.1 c); linarith
    rw [inv_le_iff_one_le_mul₀ (by positivity), mul_comm]
    exact h.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ b1 hk) x0.le)
  have conv : ∀ P : L5, θ^2 * (P.a^2 + P.b^2/l^2) = θ^2*P.a^2 + θ^2/l^2*P.b^2 := fun P => by ring
  have ne0 : up 0 ≠ up m := by rw [H.u0.1, H.um.1]; decide
  have reA : ∀ i : Fin n, h i = 0 → (hR D N N' s h up i).a = s i ∧ (hR D N N' s h up i).b = s i * D.b := fun i hi => by
    unfold hR cb; rw [hi, C.Da]; constructor <;> simp
  refine Mg.cb (c := (B^6)⁻¹) ⟨θ1, l1, ?_, fun (i : Fin n) => ?_, fun _ => ⟨c1, le_rfl⟩, fun (i : Fin n) => ?_, fun (i : Fin n) (hi : i = 0 ∨ i = m) => ?_, fun (i : Fin n) (hi : i = 0 ∨ i = m) => ?_, fun (i : Fin n) (hi : i = 0 ∨ i = m) => ?_, fun (i : Fin n) (hi : ¬ (i = 0 ∨ i = m)) => ?_⟩ v (by positivity) c1
  · show ((Fintype.card (Fin n) : ℕ) : ℝ) ≤ _
    rw [inv_inv, Fintype.card_fin]; exact H.card.trans (pow_le_pow_right₀ b1 (by norm_num))
  · have p : ∀ {x}, |x| ≤ B → Ob B 1 1 0 x := fun h => by unfold Ob; simpa using h
    have F : Lb B 1 1 0 (if up i then N else N') := by split_ifs; exacts [C.bN, C.bN']
    have := (Lb.cb b2 le_rfl (p (H.bs i)) (p (H.bh i)) C.bD F).mono b2 le_rfl (k' := 6) (j' := 0) (by norm_num) (by norm_num)
    unfold Lb Ob at this; simp only [one_pow, mul_one] at this; rw [inv_inv]; exact this
  · show _ ≤ d2 (hR D N N' s h up i) (hR D N N' s h up (i+1))
    rw [hR_d2 C]; exact low (H.ar i) (by norm_num)
  · show _ ≤ |(hR D N N' s h up i).a|
    rcases hi with rfl | rfl
    · rw [(reA 0 H.h0).1]; exact (low (k := 1) (by simpa using H.s0) (by norm_num)).trans (le_abs_self _)
    · rw [(reA i H.hm).1]; exact (low (k := 1) (by simpa using H.sm) (by norm_num)).trans (neg_le_abs _)
  · show _ ≤ -NN _ _ (hR D N N' s h up (i + -1)) (hR D N N' s h up (i+1))
    have f1 := C.f1
    rcases hi with rfl | rfl
    · have u1 : up (0+1) = true := (H.upi 0 H.u0.1).2.2.resolve_right fun e => by have := H.e0.1; rw [e] at this; norm_num at this
      rw [NN_symm, hR_opp C u1 H.u0.2, neg_neg]
      refine low (k := 3) ?_ (by norm_num)
      calc 1 ≤ _ := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le H.e0.1 H.e0.2) f1
        _ = _ := by ring
    · have u1 : up (i+1) = false := (H.dni i H.um.1).2.2.resolve_right fun e => by have := H.em.2; rw [e] at this; norm_num at this
      rw [hR_opp C H.um.2 u1, neg_neg]
      refine low (k := 3) ?_ (by norm_num)
      calc 1 ≤ _ := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le H.em.1 H.em.2) f1
        _ = _ := by ring
  · show _ ≤ 4*(d2 (hR D N N' s h up (i + -1)) (hR D N N' s h up (i + -1 + 1)) * d2 (hR D N N' s h up i) (hR D N N' s h up (i+1))) + θ^2*((hR D N N' s h up i).a^2+(hR D N N' s h up i).b^2/l^2)*NN _ _ (hR D N N' s h up (i + -1)) (hR D N N' s h up (i+1))
    rw [neg_add_cancel_right, conv, hR_d2 C, hR_d2 C]
    have f2 := C.f2
    rcases hi with rfl | rfl
    · have u1 : up (0+1) = true := (H.upi 0 H.u0.1).2.2.resolve_right fun e => by have := H.e0.1; rw [e] at this; norm_num at this
      rw [NN_symm, hR_opp C u1 H.u0.2, (reA 0 H.h0).1, (reA 0 H.h0).2, H.h0]
      refine low (k := 5) ?_ (by norm_num)
      calc 1 ≤ _ := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le H.e0.1 H.e0.2) (one_le_mul_of_one_le_of_one_le H.s0 H.s0)) f2
        _ = _ := by ring
    · have u1 : up (i+1) = false := (H.dni i H.um.1).2.2.resolve_right fun e => by have := H.em.2; rw [e] at this; norm_num at this
      rw [hR_opp C H.um.2 u1, (reA i H.hm).1, (reA i H.hm).2, H.hm]
      refine low (k := 5) ?_ (by norm_num)
      calc 1 ≤ _ := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le H.em.1 H.em.2) (one_le_mul_of_one_le_of_one_le H.sm H.sm)) f2
        _ = _ := by ring
  · show NN _ _ (hR D N N' s h up (i + -1)) (hR D N N' s h up (i+1)) = 0
    have i0 : i ≠ 0 := fun e => hi (Or.inl e)
    have im : i ≠ m := fun e => hi (Or.inr e)
    refine hR_same C ?_
    rw [H.sw i i0 im]
    cases e : up i
    · rcases (H.dni i e).2.2 with k | k; exacts [Or.inl k.symm, Or.inr (Or.inr k)]
    · rcases (H.upi i e).2.2 with k | k; exacts [Or.inl k.symm, Or.inr (Or.inr k)]
theorem hst_line {c : ℝ} (C : CR B (θ^2) (θ^2/l^2) D N N') (H : HC B m s h up) (cb0 : (hst m D N N' s h up).CB c θ l) : cb0.val.Line := by
  have ind : ∀ k : ℕ, ∀ i : Fin n, i.val = k → cb0.val.L i = cb0.val.L (if up i then (0 : Fin n) else m) := by
    intro k
    induction k with
    | zero => intro i hi; obtain rfl : i = 0 := Fin.ext (by simpa using hi)
              rw [H.u0.1]; rfl
    | succ k ih =>
      intro i hi
      by_cases im : i = m
      · rw [im, H.um.1]; rfl
      have i0 : i ≠ 0 := fun e => by rw [e] at hi; simp at hi
      have f := cb0.flat i (fun h => h.elim i0 im)
      have v : (i + -1).val = k := by
        have hn : 1 < n := by have := i.isLt; omega
        have e : i = (⟨k, by omega⟩ : Fin n) + 1 := by
          ext; rw [Fin.val_add, hi]; rw [Fin.val_one', Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt (by show k + 1 < n; omega)]
        rw [e, add_neg_cancel_right]
      have := ih (i + -1) v
      rw [H.sw i i0 im] at this
      exact f.trans this
  have b2 := C.B2
  have pos : ∀ {x : ℝ}, 1 ≤ B * x → 0 < x := fun h => by
    by_contra c; have := mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ B) (not_lt.1 c); linarith
  have s0 := pos H.s0; have sm := pos H.sm
  have d : ∀ i : Fin n, d2 ((hst m D N N' s h up).P (0 : Fin n)) ((hst m D N N' s h up).P i) = s 0 * h i := fun i => by
    show d2 (hR D N N' s h up 0) (hR D N N' s h up i) = _
    rw [hR_d2 C, H.h0]; ring
  refine line_of cb0.val (v0 := (0 : Fin n)) (v1 := m) (Or.inl rfl) (Or.inr rfl) (fun v hv => hv) rfl (s := -s m / s 0) (by positivity) ⟨?_, ?_⟩ up (fun (i : Fin n) hi => ?_) (fun (i : Fin n) hi => ?_) H.u0.2 H.um.2
  · show (hR D N N' s h up m).a = -(-s m / s 0 * (hR D N N' s h up 0).a); unfold hR cb; rw [H.h0, H.hm, C.Da]; field_simp; ring
  · show (hR D N N' s h up m).b = -(-s m / s 0 * (hR D N N' s h up 0).b); unfold hR cb; rw [H.h0, H.hm]; field_simp; ring
  · have := ind _ i rfl; rw [hi] at this
    refine ⟨this, ?_, ?_⟩
    · rw [d]; exact mul_nonneg s0.le (H.upi i hi).1
    · exact (mul_nonneg s0.le (H.upi i hi).2.1).trans (d (i+1)).ge
  · have := ind _ i rfl; rw [hi] at this
    refine ⟨this, ?_, ?_⟩
    · rw [d]; exact mul_nonpos_of_nonneg_of_nonpos s0.le (H.dni i hi).1
    · exact (d (i+1)).le.trans (mul_nonpos_of_nonneg_of_nonpos s0.le (H.dni i hi).2.1)
end Crumple
