import Crumple2.StT
/-! # The cascade with left ends on one vertical line; row coordinates of all its vertices -/
open Real Set Filter Topology MeasureTheory
noncomputable section
namespace Crumple.Casc
open Vt

/-- data of the row `J` -/
def zz (b ν : ℝ) (s : ℕ → V4) (J : ℕ) : ZZ := (b/2^J, (9/100)^J*ν, ![s (J-1), s J, s (J+1), s (J+2)])
lemma FF_all {p : ZZ → Prop} (h : ∀ᶠ z in FF, p z) : ∃ β > 0, ∀ (b ν : ℝ) (s : ℕ → V4), 0 < b → b ≤ β → 0 ≤ ν → ν ≤ β → (∀ j, ‖s j‖ ≤ β) →
    ∀ J, p (zz b ν s J) := by
  unfold FF at h
  rw [eventually_prod_iff] at h
  obtain ⟨pa, ha, pb, hb, hab⟩ := h
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at ha
  rw [← nhds_prod_eq, Metric.eventually_nhds_iff] at hb
  obtain ⟨δ, δ0, hδ⟩ := ha
  obtain ⟨δ', δ0', hδ'⟩ := hb
  refine ⟨min (δ/2) (δ'/2), by positivity, fun b ν s b0 b1 n0 n1 hs J => ?_⟩
  have q1 : b / 2^J ≤ b := div_le_self b0.le (one_le_pow₀ (by norm_num))
  have q2 : (9/100:ℝ)^J * ν ≤ ν := mul_le_of_le_one_left n0 (pow_le_one₀ (by norm_num) (by norm_num))
  have q0 : 0 < b / 2^J := by positivity
  have q3 : 0 ≤ (9/100:ℝ)^J * ν := by positivity
  refine hab (x := b/2^J) (hδ ?_ q0) (y := ((9/100)^J*ν, ![s (J-1), s J, s (J+1), s (J+2)])) (hδ' ?_)
  · rw [dist_zero_right, Real.norm_of_nonneg q0.le]; linarith [b1.trans (min_le_left _ _)]
  · have hh : 0 ≤ δ'/2 := by positivity
    refine lt_of_le_of_lt ?_ (half_lt_self δ0')
    rw [Prod.dist_eq]; refine max_le ?_ ?_
    · show dist _ (0:ℝ) ≤ _
      rw [dist_zero_right, Real.norm_of_nonneg q3]; linarith [n1.trans (min_le_right _ _)]
    · show dist _ (0 : Fin 4 → V4) ≤ _
      rw [dist_zero_right, pi_norm_le_iff_of_nonneg hh]
      intro i; have := fun j => (hs j).trans (min_le_right _ _)
      fin_cases i <;> exact this _

/-- all vertices in row coordinates; `j` is the row -/
structure Rowed {b ν : ℝ} (S : Cas b ν) (s : ℕ → V4) : Prop where
  A : ∀ J i, S.V (A (J+1) i) = up^[J+1] (qA (zz b ν s (J+1)) (2*i+1))
  A' : ∀ J i, S.V (A' (J+1) i) = up^[J+1] (qA' (zz b ν s (J+1)) (2*i+1))
  B : ∀ J i, S.V (B (J+1) i) = up^[J+1] (qB (zz b ν s (J+1)) (2*i))
  B' : ∀ J i, S.V (B' (J+1) i) = up^[J+1] (qB' (zz b ν s (J+1)) (2*i))
  C : ∀ J, S.V (C (J+1)) = up^[J+1] (qC (zz b ν s (J+1)))
  P : ∀ J, S.V (P (J+1)) = up^[J+1] (qP (zz b ν s (J+1)))
  E : ∀ J, S.V (E (J+1)) = up^[J+1] qE
  nA : ∀ J i, S.V (.A (J+1) i) = up^[J] (nA (zz b ν s J) ((2*i+1)/2))
  nB : ∀ J i, S.V (.B (J+1) i) = up^[J] (nB (zz b ν s J) i)
  nC : ∀ J, S.V (.C (J+1)) = up^[J] (nC (zz b ν s J))
  nP : ∀ J, S.V (.P (J+1)) = up^[J] (nP (zz b ν s J))
  nE : ∀ J, S.V (.E (J+1)) = up^[J] nE
  pA' : ∀ J i, S.V (.A' (J+1) i) = up^[J+2] (pA' (zz b ν s (J+2)) (2*(2*i+1)))
  pB' : ∀ J i, S.V (.B' (J+1) i) = up^[J+2] (pB' (zz b ν s (J+2)) (2*(2*i)))
  pC : ∀ J, S.V (.C (J+1)) = up^[J+2] (pC (zz b ν s (J+2)))
  pP : ∀ J, S.V (.P (J+1)) = up^[J+2] (pP (zz b ν s (J+2)))
  pE : ∀ J, S.V (.E (J+1)) = up^[J+2] pE
  eE : S.V (.E 0) = up^[1] eE
  eP : S.V (.P 0) = up^[1] (eP (zz b ν s 1))
  eP' : S.V .P' = up^[1] (eP' (zz b ν s 1))
  eC : S.V (.C 0) = up^[1] (eC (zz b ν s 1))
  eC' : S.V .C' = up^[1] (eC' (zz b ν s 1))
  eA'' : S.V .A'' = up^[1] (eA'' (zz b ν s 1))
  eA' : ∀ i, S.V (.A' 0 i) = up^[1] (eA' (zz b ν s 1) (2*(2*i+1)))
  eB' : ∀ i, S.V (.B' 0 i) = up^[1] (eB' (zz b ν s 1) (2*(2*i)))

lemma up_dn_it (J : ℕ) (P : L5) : up^[J+1] (dn P) = up^[J] P := by rw [Function.iterate_succ_apply, up_dn]
lemma up_lp (s : ℝ) (P Q : L5) : up (lp s P Q) = lp s (up P) (up Q) := by unfold up lp; ext <;> simp only <;> ring
/-- the left end at the abscissa `1/8` -/
lemma up_cut (u w : L5) : up (cut u w) = lp ((1/8 - (up u).a)/((up w).a - (up u).a)) (up u) (up w) := by
  unfold cut; rw [up_lp]; congr 1; unfold up; simp only
  rw [show (1/8 - (23/64 + 5/6 * u.a)) = 5/6 * (-9/32 - u.a) by ring, show 23/64 + 5/6 * w.a - (23/64 + 5/6 * u.a) = 5/6 * (w.a - u.a) by ring,
    mul_div_mul_left _ _ (by norm_num)]
def sE (u w : L5) : ℝ := (1/8 - u.a)/(w.a - u.a)
lemma sE_a {u w : L5} (h : w.a - u.a ≠ 0) : (lp (sE u w) u w).a = 1/8 := by unfold lp sE; field_simp; ring
lemma sE_01 {u w : L5} (h : u.a < 1/8) (h' : 1/8 < w.a) : 0 < sE u w ∧ sE u w < 1 := by
  unfold sE; have : 0 < w.a - u.a := by linarith
  exact ⟨div_pos (by linarith) this, by rw [div_lt_one this]; linarith⟩

section rows
variable {b ν : ℝ} (hb : 0 < b) (s : ℕ → V4) (J : ℕ)
include hb
lemma bb1 : 1/2 * (b/2^J) = b/2^(J+1) := by rw [pow_succ]; field_simp
lemma bb2 : 2 * (b/2^(J+1)) = b/2^J := by rw [pow_succ]; field_simp
omit hb in
lemma nn1 : 9/100 * ((9/100:ℝ)^J*ν) = (9/100)^(J+1)*ν := by rw [pow_succ]; ring
omit hb in
lemma nn2 : 100/9 * ((9/100:ℝ)^(J+1)*ν) = (9/100)^J*ν := by rw [pow_succ]; ring
omit hb in
lemma v_qA (i : ℕ) : VV b ν s (.A J i) = up^[J] (qA (zz b ν s J) (2*i+1)) := rfl
omit hb in
lemma v_qA' (i : ℕ) : VV b ν s (.A' J i) = up^[J] (qA' (zz b ν s J) (2*i+1)) := rfl
omit hb in
lemma v_qB (i : ℕ) : VV b ν s (.B J i) = up^[J] (qB (zz b ν s J) (2*i)) := rfl
omit hb in
lemma v_qB' (i : ℕ) : VV b ν s (.B' J i) = up^[J] (qB' (zz b ν s J) (2*i)) := rfl
omit hb in
lemma gnA {β : ℝ} (hβ : β ≠ 0) (n : ℝ) (t) (i : ℕ) : up (rA (1/2*β) i) = nA (β, n, t) ((2*i+1)/2) := by
  rw [show 1/2*β = β/2 by ring, up_rA hβ]; unfold nA; simp only; congr 1; ring
omit hb in
lemma gnB {β : ℝ} (hβ : β ≠ 0) (n : ℝ) (t) (i : ℕ) : up (rB (1/2*β) (9/100*n) i) = nB (β, n, t) i := by
  have e : 1/2*β = β/2 := by ring
  unfold nB; simp only; rw [e, up_rB hβ]
lemma v_nA (i : ℕ) : VV b ν s (.A (J+1) i) = up^[J] (nA (zz b ν s J) ((2*i+1)/2)) := by
  have h : VV b ν s (.A (J+1) i) = up^[J] (up (rA (b/2^(J+1)) i)) := Function.iterate_succ_apply _ _ _
  rw [h, ← bb1 hb, gnA (by positivity)]; rfl
lemma v_nB (i : ℕ) : VV b ν s (.B (J+1) i) = up^[J] (nB (zz b ν s J) i) := by
  have h : VV b ν s (.B (J+1) i) = up^[J] (up (rB (b/2^(J+1)) ((9/100)^(J+1)*ν) i)) := Function.iterate_succ_apply _ _ _
  rw [h, ← bb1 hb, ← nn1, gnB (by positivity)]; rfl
omit hb in
lemma v_nC : VV b ν s (.C (J+1)) = up^[J] (nC (zz b ν s J)) := by
  show up^[J+1] _ = _; rw [Function.iterate_succ_apply]; rfl
lemma v_nP : VV b ν s (.P (J+1)) = up^[J] (nP (zz b ν s J)) := by
  show up^[J+1] (PP ((b/2^(J+1))^2) ((9/100)^(J+1)*ν) _ _) = _
  rw [Function.iterate_succ_apply, ← bb1 hb, ← nn1]; rfl
omit hb in
lemma dn_ring {β : ℝ} (hβ : β ≠ 0) (r f a y X : ℝ) : dn (ring (2*β) r f a y X) = ring β r f ((a - 23/64)*(6/5)) (2*y) (40/3*X) := by
  unfold dn ring; ext <;> simp only <;> field_simp <;> ring
omit hb in
lemma gpA' {β : ℝ} (hβ : β ≠ 0) (n : ℝ) (t) (i : ℕ) : dn (rA' (2*β) (100/9*n) i) = pA' (β, n, t) (2*(2*i+1)) := by
  unfold rA' pA'; rw [dn_ring hβ]; simp only
  rw [show 2*β/2 = β by ring, show (2*(i:ℝ)+1)*(2*β) = 2*(2*i+1)*β by ring]; norm_num
omit hb in
lemma gpB' {β : ℝ} (hβ : β ≠ 0) (n : ℝ) (t) (i : ℕ) : dn (rB' (2*β) (100/9*n) i) = pB' (β, n, t) (2*(2*i)) := by
  unfold rB' pB'; rw [dn_ring hβ]; simp only
  rw [show 2*β/2 = β by ring, show (2*(i:ℝ))*(2*β) = 2*(2*i)*β by ring]; norm_num
lemma v_pA' (i : ℕ) : VV b ν s (.A' J i) = up^[J+1] (pA' (zz b ν s (J+1)) (2*(2*i+1))) := by
  refine (up_dn_it J _).symm.trans ?_
  rw [← bb2 hb, ← nn2, gpA' (by positivity)]; rfl
lemma v_pB' (i : ℕ) : VV b ν s (.B' J i) = up^[J+1] (pB' (zz b ν s (J+1)) (2*(2*i))) := by
  refine (up_dn_it J _).symm.trans ?_
  rw [← bb2 hb, ← nn2, gpB' (by positivity)]; rfl
omit hb in
lemma v_pC : VV b ν s (.C J) = up^[J+1] (pC (zz b ν s (J+1))) := (up_dn_it _ _).symm
lemma v_pP : VV b ν s (.P J) = up^[J+1] (pP (zz b ν s (J+1))) := by
  refine (up_dn_it J _).symm.trans ?_
  beta_reduce; rw [← bb2 hb, ← nn2]; rfl
end rows
lemma it_E (J : ℕ) (P : L5) (h : P.a = 0) : pl (up^[J] P).a (-2/2^J) = up^[J] (pl 0 (-2)) := by
  ext
  · rw [it_a', it_a', h]; rfl
  · rw [it_b]; rfl
  · rw [it_X]; simp [pl]
  · rw [it_Y]; simp [pl]
  · rw [it_Z]; simp [pl]

/-- smallness that is needed at the row `0` -/
structure Pz (z : ZZ) : Prop where
  P : (qP z).a < 1/8
  A' : aA' z.1 z.2.1 < 1/8
  B' : aB' z.1 z.2.1 < 1/8
  C1 : 1/8 < (nC z).a
  P1 : 1/8 < (nP z).a
  B1 : 1/8 < 23/64 + 5/6 * aB (1/2*z.1) (9/100*z.2.1)
lemma pz_ev : ∀ᶠ z in FF, Pz z := by
  have a1 := t_qP.a; rw [P00_eq] at a1
  have a2 := t_nC.a
  have a3 := t_nP.a; rw [P00_eq] at a3
  have a4 := (t_nB 0).a
  filter_upwards [a1.eventually_lt_const (show (pl (-89/2208) (-485/444)).a < 1/8 by unfold pl; norm_num),
    (ab1 aA'_l).eventually_lt_const (show (9/128:ℝ) < 1/8 by norm_num), (ab1 aB'_l).eventually_lt_const (show (-15/128:ℝ) < 1/8 by norm_num),
    a2.eventually_const_lt (show 1/8 < (up (CC 0)).a by unfold up CC; norm_num),
    a3.eventually_const_lt (show 1/8 < (up (pl (-89/2208) (-485/444))).a by unfold up pl; norm_num),
    a4.eventually_const_lt (show 1/8 < (rl (23/64 + 5/6*(-1/8)) 0 (3/37) (-1/6/4)).a by unfold rl; norm_num)] with z h1 h2 h3 h4 h5 h6
  exact ⟨h1, h2, h3, h4, h5, h6⟩

theorem casc_rowed {p : ZZ → Prop} (hp : ∀ᶠ z in FF, p z) : ∃ β > 0, ∀ b l : ℝ, 0 < b → b ≤ β → 1 ≤ l →
    ∃ (s : ℕ → V4) (S₀ : Cas0 b (b^2/l^2)) (D : LD S₀), S₀.V = VV b (b^2/l^2) s ∧ Rowed D.cas s ∧ D.cas.V0 ∧ D.cas.xA' 0 = 1/8 ∧
      ∀ J, p (zz b (b^2/l^2) s J) := by
  obtain ⟨β₁, β10, H1⟩ := FF_all (hp.and pz_ev)
  obtain ⟨β₂, β20, H2⟩ := casc_exists β10
  refine ⟨min 1 (min β₁ β₂), by positivity, fun b l b0 b1 hl => ?_⟩
  have l0 : 0 < l := by linarith
  have k1 := b1.trans (min_le_left _ _)
  have k2 := (b1.trans (min_le_right _ _)).trans (min_le_left _ _)
  have k3 := (b1.trans (min_le_right _ _)).trans (min_le_right _ _)
  have n1 : b^2/l^2 ≤ b := (div_le_self (sq_nonneg _) (by nlinarith)).trans (by nlinarith)
  obtain ⟨s, S, hS, hs⟩ := H2 b l b0 k3 l0 (n1.trans k3)
  have H := H1 b (b^2/l^2) s b0 k2 (by positivity) (n1.trans k2) hs
  have z0 := (H 0).2
  have eP0 : (S.V (.P 0)).a < 1/8 := by rw [hS]; exact z0.P
  have eC0 : (S.V (.C 0)).a < 1/8 := by rw [hS]; show (-3/16:ℝ) < _; norm_num
  have eA0 : ∀ i, (S.V (.A' 0 i)).a < 1/8 := fun i => by rw [hS]; exact z0.A'
  have eB0 : ∀ i, (S.V (.B' 0 i)).a < 1/8 := fun i => by rw [hS]; exact z0.B'
  have eP1 : 1/8 < (S.V (.P 1)).a := by rw [hS, v_nP b0 s 0]; exact z0.P1
  have eC1 : 1/8 < (S.V (.C 1)).a := by rw [hS]; exact z0.C1
  have eA1 : 1/8 < (S.V (.A 1 0)).a := by rw [hS, v_nA b0 s 0]; show 1/8 < (23/64:ℝ); norm_num
  have eB1 : ∀ i, 1/8 < (S.V (.B 1 i)).a := fun i => by rw [hS, v_nB b0 s 0]; exact z0.B1
  have ne : ∀ {u w : L5}, u.a < 1/8 → 1/8 < w.a → w.a - u.a ≠ 0 := fun h h' => by linarith
  let D : LD S := {
    sA' := fun i => sE (S.V (.A' 0 i)) (S.V (.B 1 (2*i+1)))
    sB' := fun i => sE (S.V (.B' 0 i)) (S.V (.B 1 (2*i)))
    sC := sE (S.V (.C 0)) (S.V (.C 1))
    sP := sE (S.V (.P 0)) (S.V (.P 1))
    sP' := sE (S.V (.P 0)) (S.V (.C 1))
    sC' := sE (S.V (.C 0)) (S.V (.A 1 0))
    sA'' := sE (S.V (.A' 0 0)) (S.V (.A 1 0))
    e := 1/8
    xv := 1/8
    hC := (sE_01 eC0 eC1).2
    hC' := sE_01 eC0 eA1
    hA'' := sE_01 (eA0 0) eA1
    hA' := (sE_01 (eA0 0) (eB1 1)).2
    hP := sE_01 eP0 eP1
    hP' := (sE_01 eP0 eC1).2
    v1 := by rw [← S.aC]; exact eC1
    v2 := le_rfl
    v3 := (sE_a (ne eC0 eC1)).le
    v4 := (sE_a (ne eP0 eP1)).le
    v5 := (sE_a (ne eP0 eC1)).le
    v6 := fun i => (sE_a (ne (eA0 i) (eB1 _))).le
    v7 := fun i => (sE_a (ne (eB0 i) (eB1 _))).le
    g1 := by
      have h01 := sE_01 eP0 eP1
      have ea := sE_a (ne eP0 eP1)
      obtain ⟨y, h, hy, -⟩ := S.hP 0
      obtain ⟨y', h', hy', -⟩ := S.hP 1
      have hb : -2 < (lp (sE (S.V (.P 0)) (S.V (.P 1))) (S.V (.P 0)) (S.V (.P 1))).b := by
        set t := sE (S.V (.P 0)) (S.V (.P 1))
        have b0' : (S.V (.P 0)).b = y := by rw [h]; rfl
        have b1' : (S.V (.P 1)).b = y' := by rw [h']; rfl
        show -2 < (1-t)*(S.V (.P 0)).b + t*(S.V (.P 1)).b
        rw [b0', b1']; norm_num at hy hy'
        nlinarith [mul_pos h01.1 (show 0 < y' + 2 by linarith), mul_pos (sub_pos.2 h01.2) (show 0 < y + 2 by linarith)]
      unfold ar; rw [ea]; show 0 < ((S.V (.P 1)).a - 1/8) * (_ - -2) - _ * (1/8 - 1/8)
      rw [sub_self, mul_zero, sub_zero]; exact mul_pos (by linarith) (by linarith)
    v8 := (sE_a (ne eC0 eA1)).le
    v9 := (sE_a (ne (eA0 0) eA1)).le }
  have cutE : ∀ {u w : L5} {X Y : Vt}, S.V X = up^[1] u → S.V Y = up^[1] w → lp (sE (S.V X) (S.V Y)) (S.V X) (S.V Y) = up^[1] (cut u w) := by
    intro u w X Y h h'; rw [h, h']; exact (up_cut u w).symm
  refine ⟨s, S, D, hS, ?_, ?_, rfl, fun J => (H J).1⟩
  · have hE : ∀ J, D.cas.V (.E (J+1)) = up^[J+1] qE := fun J => by
      show pl (S.xA (J+1)) _ = _
      rw [← S.aA (J+1) 0, hS]; exact it_E (J+1) (rA (b/2^(J+1)) 0) rfl
    have V : ∀ v, S.V v = VV b (b^2/l^2) s v := fun v => by rw [hS]
    refine
    { A := fun J i => V _
      A' := fun J i => V _
      B := fun J i => V _
      B' := fun J i => V _
      C := fun J => V _
      P := fun J => V _
      E := fun J => ?_
      nA := fun J i => (V _).trans (v_nA b0 s J i)
      nB := fun J i => (V _).trans (v_nB b0 s J i)
      nC := fun J => (V _).trans (v_nC s J)
      nP := fun J => (V _).trans (v_nP b0 s J)
      nE := fun J => ?_
      pA' := fun J i => (V _).trans (v_pA' b0 s (J+1) i)
      pB' := fun J i => (V _).trans (v_pB' b0 s (J+1) i)
      pC := fun J => (V _).trans (v_pC s (J+1))
      pP := fun J => (V _).trans (v_pP b0 s (J+1))
      pE := fun J => ?_
      eE := ?_
      eP := cutE ((V _).trans (v_pP b0 s 0)) (V _)
      eP' := cutE ((V _).trans (v_pP b0 s 0)) (V _)
      eC := cutE ((V _).trans (v_pC s 0)) (V _)
      eC' := cutE ((V _).trans (v_pC s 0)) ((V _).trans ?_)
      eA'' := cutE ((V _).trans ((v_pA' b0 s 0 0).trans ?_)) ((V _).trans ?_)
      eA' := fun i => cutE ((V _).trans (v_pA' b0 s 0 i)) ((V _).trans ?_)
      eB' := fun i => cutE ((V _).trans (v_pB' b0 s 0 i)) ((V _).trans ?_) }
    · exact hE J
    · exact (hE J).trans (Function.iterate_succ_apply _ _ _)
    · exact (hE J).trans (up_dn_it _ _).symm
    · show pl (1/8) (-2) = up (pl (-9/32) (-4))
      unfold up pl; ext <;> simp only <;> norm_num
    · rw [v_qA]; norm_num [zz]
    · norm_num [zz]
    · rw [v_qA]; norm_num [zz]
    · rw [v_qB]; push_cast; ring_nf
    · rw [v_qB]; push_cast; ring_nf
  · exact ⟨rfl, sE_a (ne eP0 eP1), sE_a (ne eP0 eC1), sE_a (ne eC0 eC1), sE_a (ne eC0 eA1), sE_a (ne (eA0 0) eA1),
      fun i => sE_a (ne (eA0 i) (eB1 _)), fun i => sE_a (ne (eB0 i) (eB1 _))⟩
end Crumple.Casc
