import Crumple2.RuH
/-! # Where all hats vanish the surface is the cylinder or a plate -/
open Real Set Filter Topology MeasureTheory
open scoped InnerProductSpace
noncomputable section
namespace Crumple
open Crumple Crumple.Star Casc RL
lemma tri_rep {p q r y : E2} (h : 0 < cr p q r) (h1 : 0 ≤ cr q r y) (h2 : 0 ≤ cr r p y) (h3 : 0 ≤ cr p q y) :
    ∃ α β γ : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ ∧ α + β + γ = 1 ∧ y = α • p + β • q + γ • r := by
  have s := cr_sum p q r y; have b := cr_bary p q r y
  refine ⟨cr q r y/cr p q r, cr r p y/cr p q r, cr p q y/cr p q r, by positivity, by positivity, by positivity, by rw [← add_div, ← add_div, s, div_self h.ne'], ?_⟩
  have h1 : y = (cr p q r)⁻¹ • (cr p q r • y) := by rw [smul_smul, inv_mul_cancel₀ h.ne', one_smul]
  refine h1.trans ?_
  rw [b, smul_add, smul_add, smul_smul, smul_smul, smul_smul, div_eq_inv_mul, div_eq_inv_mul, div_eq_inv_mul]
lemma bc3_ge {x y z : E2} {α β γ : ℝ} (a : 0 ≤ α) (b : 0 ≤ β) (c : 0 ≤ γ) : α ≤ bc3 x y z α β γ x ∧ β ≤ bc3 x y z α β γ y ∧ γ ≤ bc3 x y z α β γ z := by
  classical
  unfold bc3
  simp only [Finsupp.add_apply, Finsupp.single_apply]
  refine ⟨?_, ?_, ?_⟩ <;> split_ifs <;> simp_all <;> linarith
namespace Sys
variable {S : Star} {Y : Sys S} {θ l : ℝ} {M : ℕ} {c₀ c B lam : ℝ} {hS : S.Cls c θ l} {K : E2 → E3} {A F : Y.J → AI} {E : S.V → E2 → E2 → Prop}
namespace Su
variable {H : Y.Ok M c₀ c B lam θ l hS} {S0 : ∀ v, Cas (Y.φ v/(8*M)) ((Y.φ v/(8*M))^2/Y.k v^2)} (U : Su H K A F E S0) {cc : ℝ} (h0 : 0 < cc) (h1 : cc ≤ cU c₀ B lam) (h2 : Cg B c₀ ≤ cc⁻¹)
lemma ndG (j : Y.J) : ∃ y, ES H E (xG θ l j) y := ⟨_, .inl ⟨j, .inl ⟨rfl, rfl⟩⟩⟩
lemma ndH {j : Y.J} (r : rr j) : ∃ y, ES H E (xH j) y := ⟨_, .inr (.inr (.inl ⟨j, r, .inr ⟨rfl, rfl⟩⟩))⟩
/-- weights are at most the hats -/
lemma wt {x y z p : E2} (tr : ST H x y z) {α β γ : ℝ} (a : 0 ≤ α) (b : 0 ≤ β) (c0 : 0 ≤ γ) (s : α + β + γ = 1) (e : p = α • x + β • y + γ • z) :
    (∀ n : ∃ q, ES H E x q, α ≤ max 0 ((U.N h0 h1 h2).b (⟨x, n⟩ : Nd (ES H E)) p)) ∧ (∀ n : ∃ q, ES H E y q, β ≤ max 0 ((U.N h0 h1 h2).b (⟨y, n⟩ : Nd (ES H E)) p)) ∧
    ∀ n : ∃ q, ES H E z q, γ ≤ max 0 ((U.N h0 h1 h2).b (⟨z, n⟩ : Nd (ES H E)) p) := by
  obtain ⟨k1, k2, k3⟩ := bc3_ge (x := x) (y := y) (z := z) a b c0
  refine ⟨fun n => ?_, fun n => ?_, fun n => ?_⟩
  · rw [U.hat h0 h1 h2 ⟨x, n⟩ tr a b c0 s e]; exact k1
  · rw [U.hat h0 h1 h2 ⟨y, n⟩ tr a b c0 s e]; exact k2
  · rw [U.hat h0 h1 h2 ⟨z, n⟩ tr a b c0 s e]; exact k3
lemma stl (j : Y.J) (i : Fin 3) : ST H (Lad.lv H.su (xG θ l) xH j i).1 (Lad.lv H.su (xG θ l) xH j i).2.1 (Lad.lv H.su (xG θ l) xH j i).2.2 := .inl ⟨j, i, .inl ⟨rfl, rfl, rfl⟩⟩
include U in
/-- there is a fold -/
lemma rr_ex : ∃ j : Y.J, rr j := by
  obtain ⟨v, rv⟩ := hS.ex
  obtain ⟨-, -, -, S0', P, -⟩ := H.real v rv
  by_contra h; push_neg at h
  have B := H.blk v
  have c : ∀ i ≤ Y.n v, (Y.R v).N i = (Y.R v).N 0 := fun i => by
    induction i with
    | zero => exact fun _ => rfl
    | succ i ih => exact fun q => (B.ok.f0 i q (h ⟨v, ⟨i, q⟩⟩)).trans (ih (by omega))
  have e := c _ le_rfl
  rw [B.Nn, B.N0] at e
  have e := congrArg L5.Z e
  simp only [gN, sin_neg] at e
  have b0 := B.b0
  have : 0 < sin (Y.φ v/2) := sin_pos_of_pos_of_lt_pi (by linarith [P.φ0]) (by linarith [P.φ1, P.φ0])
  have h1 : 0 < sin (Y.φ v/2)/Y.b v := by positivity
  rw [neg_div] at e; linarith
set_option maxHeartbeats 1000000 in
include h0 h1 h2 in
/-- where all hats vanish -/
lemma R1 {x : E2} (hz : ∀ w, (U.N h0 h1 h2).b w x ≤ 0) : ∃ j, (x ∈ CE H (j,3) ∧ 0 < cr (xH (H.su j)) (xH j) x) ∨ Sf H j x := by
  have L := H.lad U.hL
  have cy : ∀ {p q r : E2}, 0 < cr p q r → 0 < cr q r p := fun h => by rwa [← cr_cyc]
  have m0 : ∀ w, max 0 ((U.N h0 h1 h2).b w x) = 0 := fun w => max_eq_left (hz w)
  have seg : ∀ (j : Y.J) (β γ : ℝ), 0 ≤ β → 0 ≤ γ → β + γ = 1 → x = β • xH j + γ • xH (H.su j) → Sf H j x := fun j β γ b c s e => by
    have W := U.wt h0 h1 h2 (stl j 1) le_rfl b c (by linarith) (p := x) (by rw [zero_smul, zero_add]; exact e)
    refine ⟨β, γ, b, c, s, e, fun p r => ?_, fun p r => ?_⟩
    · have := W.2.1 (ndH r)
      have := this.trans_eq (m0 _); linarith
    · have := W.2.2 (ndH r)
      have := this.trans_eq (m0 _); linarith
  obtain ⟨⟨j, i⟩, hi⟩ := (H.ltile U.hL).cov x
  refine ⟨j, ?_⟩
  fin_cases i
  · exfalso
    obtain ⟨α, β, γ, a, b, c, s, e⟩ := tri_rep (L.g1 j) (hi 1) (hi 2) (hi 0)
    obtain ⟨-, w2, w3⟩ := U.wt h0 h1 h2 (stl j 0) a b c s e
    have b0 := (w2 (ndG j)).trans_eq (m0 _); have c0 := (w3 (ndG _)).trans_eq (m0 _)
    obtain rfl : β = 0 := le_antisymm b0 b
    obtain rfl : γ = 0 := le_antisymm c0 c
    obtain ⟨j', r⟩ := U.rr_ex
    have n0 : ∃ q, ES H E 0 q := ⟨_, .inr (.inl ⟨j', r, .inl ⟨rfl, rfl⟩⟩)⟩
    have a0 := (U.wt h0 h1 h2 (stl j 0) a b c s e).1 n0; have a0 := a0.trans_eq (m0 _)
    linarith
  · right
    obtain ⟨α, β, γ, a, b, c, s, e⟩ := tri_rep (L.g2 j) (hi 1) (hi 2) (hi 0)
    have a0 := (U.wt h0 h1 h2 (stl j 1) a b c s e).1 (ndG j); have a0 := a0.trans_eq (m0 _)
    obtain rfl : α = 0 := le_antisymm a0 a
    exact seg j β γ b c (by linarith) (by rw [e, zero_smul, zero_add])
  · right
    obtain ⟨α, β, γ, a, b, c, s, e⟩ := tri_rep (L.g3 j) (hi 1) (hi 2) (hi 0)
    obtain ⟨w1, w2, w3⟩ := U.wt h0 h1 h2 (stl j 2) a b c s e
    have a0 := (w1 (ndG j)).trans_eq (m0 _); have c0 := (w3 (ndG _)).trans_eq (m0 _)
    obtain rfl : α = 0 := le_antisymm a0 a
    obtain rfl : γ = 0 := le_antisymm c0 c
    obtain rfl : β = 1 := by linarith
    exact seg j 0 1 le_rfl zero_le_one (by norm_num) (by rw [e]; simp)
  · have c0 : 0 ≤ cr (xH j) (xH j + hh j) x := hi 0
    have c1 : 0 ≤ cr (xH (H.su j)) (xH j) x := hi 1
    have c2 : 0 ≤ cr (xH (H.su j) + hh (H.su j)) (xH (H.su j)) x := hi 2
    rcases c1.lt_or_eq with p | p
    · exact .inl ⟨hi, p⟩
    right
    have ne : xH (H.su j) ≠ xH j := fun q => by have := L.g4 j; rw [q, cr_l] at this; exact lt_irrefl _ this
    obtain ⟨t, rfl⟩ := on_line ne p.symm
    have e0 : cr (xH j) (xH j + hh j) (xH (H.su j) + t • (xH j - xH (H.su j))) = (1-t) * cr (xH j) (xH j + hh j) (xH (H.su j)) := by simp [cr, det2]; ring
    have e2 : cr (xH (H.su j) + hh (H.su j)) (xH (H.su j)) (xH (H.su j) + t • (xH j - xH (H.su j))) = t * cr (xH (H.su j) + hh (H.su j)) (xH (H.su j)) (xH j) := by simp [cr, det2]; ring
    rw [e0] at c0; rw [e2] at c2
    exact seg j t (1-t) (nonneg_of_mul_nonneg_left c2 (L.g5 j)) (nonneg_of_mul_nonneg_left c0 (L.g4 j)) (by ring) (by module)
end Su
section
variable (H : Y.Ok M c₀ c B lam θ l hS) (hL : Big B lam) (Q : Glu H K A F)
include hL Q
/-- near an unfolded rung -/
lemma nHr {i : Y.J} (r : ¬ rr i) : ∀ᶠ y in 𝓝 (xH i), K y = F i y := by
  have T := H.ltile hL
  set k := H.su.symm i with hk
  have e : H.su k = i := H.su.apply_symm_apply i
  have s1 : Sf H i (xH i) := ⟨1, 0, zero_le_one, le_rfl, by norm_num, by simp, fun _ => r, fun h => absurd h (lt_irrefl _)⟩
  have s2 : Sf H k (xH i) := ⟨0, 1, le_rfl, zero_le_one, by norm_num, by rw [e]; simp, fun h => absurd h (lt_irrefl _), fun _ => by rw [e]; exact r⟩
  have ff : ∀ y, F k y = F i y := H.FF hL Q r
  filter_upwards [T.near (xH i), N3 H hL Q s1, N3 H hL Q s2] with y n a b
  obtain ⟨i', hi'⟩ := T.cov y
  rcases H.jH hL i (n i' hi') with rfl | rfl | rfl | rfl | rfl
  · exact a hi'
  · exact Q.k1 _ _ hi'
  · exact (Q.k2 _ _ hi').trans (ff y)
  · exact (Q.k1 _ _ hi').trans (ff y)
  · exact (b hi').trans (ff y)
/-- near a point between two unfolded rungs -/
theorem nSf {j : Y.J} {x : E2} (h : Sf H j x) : ∀ᶠ y in 𝓝 x, K y = F j y := by
  have T := H.ltile hL; have L := H.lad hL
  have h' := h
  obtain ⟨a, b, a0, b0, s, e, r1, r2⟩ := h
  have c2 : b = 1 → ∀ᶠ y in 𝓝 x, K y = F j y := fun q => by
    subst q
    obtain rfl : a = 0 := by linarith
    have r := r2 one_pos
    have : x = xH (H.su j) := by rw [e]; simp
    rw [this]; filter_upwards [nHr H hL Q r] with y hy
    have f := H.FF hL Q r y; rw [Equiv.symm_apply_apply] at f; exact hy.trans f.symm
  rcases a0.eq_or_lt with a0 | a0
  · exact c2 (by linarith)
  rcases b0.eq_or_lt with b0 | b0
  · obtain rfl : a = 1 := by linarith
    have : x = xH j := by rw [e, ← b0]; simp
    rw [this]; exact nHr H hL Q (r1 one_pos)
  have g := L.g2 j
  have q0 : 0 < cr (xG θ l j) (xH j) x := by
    have : cr (xG θ l j) (xH j) x = b * cr (xG θ l j) (xH j) (xH (H.su j)) := by
      obtain rfl : a = 1 - b := by linarith
      rw [e]; simp [cr, det2]; ring
    rw [this]; positivity
  have q2 : 0 < cr (xH (H.su j)) (xG θ l j) x := by
    have : cr (xH (H.su j)) (xG θ l j) x = a * cr (xG θ l j) (xH j) (xH (H.su j)) := by
      obtain rfl : b = 1 - a := by linarith
      rw [e]; simp [cr, det2]; ring
    rw [this]; positivity
  have q1 : cr (xH j) (xH (H.su j)) x = 0 := by
    obtain rfl : b = 1 - a := by linarith
    rw [e]; simp [cr, det2]; ring
  have m1 : x ∈ CE H (j,1) := Lad.m3 q0.le q1.ge q2.le
  filter_upwards [T.near x, N3 H hL Q h'] with y n k
  obtain ⟨i', hi'⟩ := T.cov y
  by_cases ne : i' = (j,1)
  · subst ne; exact Q.k1 _ _ hi'
  rcases L.meet T ne m1 (n i' hi') with ⟨p, -⟩ | ⟨-, m, e', hm⟩
  · exfalso
    simp only [Lad.crn, Set.mem_insert_iff, Set.mem_singleton_iff] at p
    rcases p with p | p | p
    · rw [p, cr_l] at q0; exact lt_irrefl _ q0
    · rw [p, cr_r] at q0; exact lt_irrefl _ q0
    · rw [p, cr_l] at q2; exact lt_irrefl _ q2
  · fin_cases m
    · exact absurd hm q0.ne'
    · change i' = (j,3) at e'; subst e'; exact k hi'
    · exact absurd hm q2.ne'
end
end Sys
end Crumple
