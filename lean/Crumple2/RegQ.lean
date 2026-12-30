import Crumple2.RegP
/-! # The reference gradients agree where the hats of the ring are small -/
open Real Set Filter Topology MeasureTheory
open scoped InnerProductSpace
noncomputable section
namespace Crumple
open Crumple Crumple.Star Casc RL
namespace Sys
variable {S : Star} {Y : Sys S} {θ l : ℝ} {M : ℕ} {c₀ c B lam : ℝ} {hS : S.Cls c θ l} {K : E2 → E3} {A F : Y.J → AI} {E : S.V → E2 → E2 → Prop}
/-- corners of the hole where the surface is folded -/
def Bv (θ l : ℝ) (x : E2) : Prop := x = 0 ∨ (∃ j : Y.J, x = xG θ l j) ∨ ∃ j : Y.J, rr j ∧ x = xH j
namespace Su
variable {H : Y.Ok M c₀ c B lam θ l hS} {S0 : ∀ v, Cas (Y.φ v/(8*M)) ((Y.φ v/(8*M))^2/Y.k v^2)} (U : Su H K A F E S0) {cc : ℝ} (h0 : 0 < cc) (h1 : cc ≤ cU c₀ B lam) (h2 : Cg B c₀ ≤ cc⁻¹)
/-- the hats of the ring are at most `η` -/
def Z (η : ℝ) : Set E2 := {p | ∀ w : (U.N h0 h1 h2).W, Bv (Y := Y) θ l (w : Nd (ES H E)).1 → (U.N h0 h1 h2).b w p ≤ η}
variable {η : ℝ} (η0 : 0 ≤ η) (η1 : η ≤ 1/4) (η2 : η * B ≤ 1)
include η0
lemma wZ {p : E2} (hp : p ∈ U.Z h0 h1 h2 η) {x y z : E2} (tr : ST H x y z) {α β γ : ℝ} (a : 0 ≤ α) (b : 0 ≤ β) (c0 : 0 ≤ γ) (s : α + β + γ = 1) (e : p = α • x + β • y + γ • z) :
    (Bv (Y := Y) θ l x → (∃ q, ES H E x q) → α ≤ η) ∧ (Bv (Y := Y) θ l y → (∃ q, ES H E y q) → β ≤ η) ∧ (Bv (Y := Y) θ l z → (∃ q, ES H E z q) → γ ≤ η) := by
  obtain ⟨w1, w2, w3⟩ := U.wt h0 h1 h2 tr a b c0 s e
  exact ⟨fun h n => (w1 n).trans (max_le η0 (hp _ h)), fun h n => (w2 n).trans (max_le η0 (hp _ h)), fun h n => (w3 n).trans (max_le η0 (hp _ h))⟩
lemma BG (j : Y.J) : Bv (Y := Y) θ l (xG θ l j) := .inr (.inl ⟨j, rfl⟩)
lemma BH' {j : Y.J} (r : rr j) : Bv (Y := Y) θ l (xH j) := .inr (.inr ⟨j, r, rfl⟩)
include η1
lemma Z0 {p : E2} (hp : p ∈ U.Z h0 h1 h2 η) {i : Y.J × Fin 4} (hi : p ∈ CE H i) : i.2 ≠ 0 := by
  obtain ⟨j, i⟩ := i
  rintro rfl
  have L := H.lad U.hL
  obtain ⟨α, β, γ, a, b, c, s, e⟩ := tri_rep (L.g1 j) (hi 1) (hi 2) (hi 0)
  obtain ⟨w1, w2, w3⟩ := U.wZ h0 h1 h2 η0 hp (stl j 0) a b c s e
  obtain ⟨j', r⟩ := U.rr_ex
  have := w1 (.inl rfl) ⟨_, .inr (.inl ⟨j', r, .inl ⟨rfl, rfl⟩⟩)⟩
  have := w2 (BG η0 j) (ndG j); have := w3 (BG η0 _) (ndG _)
  linarith
lemma ZG {j : Y.J} (hp : xG θ l j ∈ U.Z h0 h1 h2 η) : False := by
  have := (U.wZ h0 h1 h2 η0 hp (stl j 0) (α := 0) (β := 1) (γ := 0) le_rfl zero_le_one le_rfl (by norm_num) (by show xG θ l j = (0:ℝ) • 0 + (1:ℝ) • xG θ l j + (0:ℝ) • _; simp)).2.1 (BG η0 j) (ndG j)
  linarith
lemma ZH {j : Y.J} (hp : xH j ∈ U.Z h0 h1 h2 η) : ¬ rr j := fun r => by
  have := (U.wZ h0 h1 h2 η0 hp (stl j 1) (α := 0) (β := 1) (γ := 0) le_rfl zero_le_one le_rfl (by norm_num) (by show xH j = (0:ℝ) • _ + (1:ℝ) • xH j + (0:ℝ) • _; simp)).2.1 (BH' η0 r) (ndH r)
  linarith
/-- the edge from the ring to a rung -/
lemma e2a {j : Y.J} {p : E2} (hp : p ∈ U.Z h0 h1 h2 η) (hi : p ∈ CE H (j,1)) (h : cr (xG θ l j) (xH j) p = 0) : ¬ rr j := fun r => by
  have L := H.lad U.hL
  have g := L.g2 j
  have c0 : 0 ≤ cr (xH j) (xH (H.su j)) p := hi 1
  have c1 : 0 ≤ cr (xH (H.su j)) (xG θ l j) p := hi 2
  have b := cr_bary (xG θ l j) (xH j) (xH (H.su j)) p; have s := cr_sum (xG θ l j) (xH j) (xH (H.su j)) p
  set q := cr (xG θ l j) (xH j) (xH (H.su j)) with hq
  rw [h] at b s
  have e : p = (cr (xH j) (xH (H.su j)) p/q) • xG θ l j + (cr (xH (H.su j)) (xG θ l j) p/q) • xH j + (0:ℝ) • xH (H.su j) := by
    have h1 : p = q⁻¹ • (q • p) := by rw [smul_smul, inv_mul_cancel₀ g.ne', one_smul]
    refine h1.trans ?_
    rw [b, smul_add, smul_add, smul_smul, smul_smul, smul_smul, div_eq_inv_mul, div_eq_inv_mul, mul_zero]
  obtain ⟨w1, w2, -⟩ := U.wZ h0 h1 h2 η0 hp (stl j 1) (div_nonneg c0 g.le) (div_nonneg c1 g.le) le_rfl (by rw [add_zero, ← add_div, div_eq_one_iff_eq g.ne']; linarith) e
  have := w1 (BG η0 j) (ndG j); have := w2 (BH' η0 r) (ndH r)
  have : cr (xH j) (xH (H.su j)) p/q + cr (xH (H.su j)) (xG θ l j) p/q = 1 := by rw [← add_div, div_eq_one_iff_eq g.ne']; linarith
  linarith
include η2
/-- the segment between two rungs -/
lemma e1a {j : Y.J} {p : E2} (hp : p ∈ U.Z h0 h1 h2 η) (h3 : p ∈ CE H (j,3)) (h : cr (xH (H.su j)) (xH j) p = 0) : Ph M hS F (j,3) p = Fl F j := by
  have L := H.lad U.hL
  have c0 : 0 ≤ cr (xH j) (xH j + hh j) p := h3 0
  have c2 : 0 ≤ cr (xH (H.su j) + hh (H.su j)) (xH (H.su j)) p := h3 2
  have ne : xH (H.su j) ≠ xH j := fun q => by have := L.g4 j; rw [q, cr_l] at this; exact lt_irrefl _ this
  obtain ⟨t, rfl⟩ := on_line ne h
  have e0 : cr (xH j) (xH j + hh j) (xH (H.su j) + t • (xH j - xH (H.su j))) = (1-t) * cr (xH j) (xH j + hh j) (xH (H.su j)) := by simp [cr, det2]; ring
  have e2 : cr (xH (H.su j) + hh (H.su j)) (xH (H.su j)) (xH (H.su j) + t • (xH j - xH (H.su j))) = t * cr (xH (H.su j) + hh (H.su j)) (xH (H.su j)) (xH j) := by simp [cr, det2]; ring
  rw [e0] at c0; rw [e2] at c2
  have t0 := nonneg_of_mul_nonneg_left c2 (L.g5 j); have t1 := nonneg_of_mul_nonneg_left c0 (L.g4 j)
  have e : xH (H.su j) + t • (xH j - xH (H.su j)) = t • xH j + (1-t) • xH (H.su j) := by module
  obtain ⟨-, w2, w3⟩ := U.wZ h0 h1 h2 η0 hp (stl j 1) le_rfl t0 t1 (by ring) (by rw [zero_smul, zero_add]; exact e)
  exact Ph_e1 H U.hL U.Q j η2 η1 t0 t1 (by ring) e (fun r => w2 (BH' η0 r) (ndH r)) fun r => w3 (BH' η0 r) (ndH r)
/-- all cells at an unfolded rung -/
lemma atH {k : Y.J} (hp : xH k ∈ U.Z h0 h1 h2 η) {i : Y.J × Fin 4} (hi : xH k ∈ CE H i) : Ph M hS F i (xH k) = Fl F k := by
  have r := U.ZH h0 h1 h2 η0 η1 hp
  have f := H.FFl U.hL U.Q r
  rcases H.jH U.hL k hi with rfl | rfl | rfl | rfl | rfl
  · exact U.e1a h0 h1 h2 η0 η1 η2 hp hi (cr_r _ _)
  · exact Ph_o F k (by decide) _
  · exact (Ph_o F _ (by decide) _).trans f
  · exact (Ph_o F _ (by decide) _).trans f
  · exact (U.e1a h0 h1 h2 η0 η1 η2 hp hi (by rw [Equiv.apply_symm_apply]; exact cr_l _ _)).trans f
/-- the reference gradients agree -/
theorem agree {p : E2} (hp : p ∈ U.Z h0 h1 h2 η) {i i' : Y.J × Fin 4} (hi : p ∈ CE H i) (hi' : p ∈ CE H i') : Ph M hS F i p = Ph M hS F i' p := by
  have n0 := U.Z0 h0 h1 h2 η0 η1 hp hi; have n0' := U.Z0 h0 h1 h2 η0 η1 hp hi'
  by_cases ne : i' = i
  · rw [ne]
  have ff : ∀ j : Y.J, ¬ rr j → Fl F (H.su.symm j) = Fl F j := fun j r => H.FFl U.hL U.Q r
  rcases (H.lad U.hL).meet (H.ltile U.hL) ne hi hi' with ⟨a, -⟩ | ⟨-, m, e', hm⟩
  · have : ∃ k : Y.J, p = xH k := by
      obtain ⟨j, i⟩ := i
      fin_cases i
      · exact absurd rfl n0
      · rcases a with h | h | h
        · rw [h] at hp; exact (U.ZG h0 h1 h2 η0 η1 hp).elim
        · exact ⟨_, h⟩
        · exact ⟨_, h⟩
      · rcases a with h | h | h
        · rw [h] at hp; exact (U.ZG h0 h1 h2 η0 η1 hp).elim
        · exact ⟨_, h⟩
        · rw [mem_singleton_iff.1 h] at hp; exact (U.ZG h0 h1 h2 η0 η1 hp).elim
      · rcases a with h | h
        · exact ⟨_, h⟩
        · exact ⟨_, h⟩
    obtain ⟨k, rfl⟩ := this
    rw [U.atH h0 h1 h2 η0 η1 η2 hp hi, U.atH h0 h1 h2 η0 η1 η2 hp hi']
  · obtain ⟨j, i⟩ := i
    fin_cases i
    · exact absurd rfl n0
    · fin_cases m
      · change i' = (H.su.symm j, 2) at e'; subst e'
        exact ((Ph_o F _ (by decide) _).trans (ff j (U.e2a h0 h1 h2 η0 η1 hp hi hm)).symm).trans (Ph_o F _ (by decide) _).symm
      · change i' = (j, 3) at e'; subst e'
        refine (Ph_o F _ (by decide) _).trans (U.e1a h0 h1 h2 η0 η1 η2 hp hi' ?_).symm
        have : cr (xH j) (xH (H.su j)) p = 0 := hm
        have e : cr (xH (H.su j)) (xH j) p = - cr (xH j) (xH (H.su j)) p := by simp [cr, det2]; ring
        rw [e, this, neg_zero]
      · change i' = (j, 2) at e'; subst e'
        exact (Ph_o F _ (by decide) _).trans (Ph_o F _ (by decide) _).symm
    · fin_cases m
      · change i' = (j, 1) at e'; subst e'
        exact (Ph_o F _ (by decide) _).trans (Ph_o F _ (by decide) _).symm
      · change i' = (H.su j, 1) at e'; subst e'
        have h : cr (xH (H.su j)) (xG θ l (H.su j)) p = 0 := hm
        have e : cr (xG θ l (H.su j)) (xH (H.su j)) p = - cr (xH (H.su j)) (xG θ l (H.su j)) p := by simp [cr, det2]; ring
        have := ff (H.su j) (U.e2a h0 h1 h2 η0 η1 hp hi' (by rw [e, h, neg_zero]))
        rw [Equiv.symm_apply_apply] at this
        exact ((Ph_o F _ (by decide) _).trans this).trans (Ph_o F _ (by decide) _).symm
      · exact absurd (by rw [e']; rfl) n0'
    · fin_cases m
      · change i' = (H.su.symm j, 3) at e'; subst e'
        have := Ph_e3 (F := F) H (H.su.symm j) hi' (by rw [Equiv.apply_symm_apply]; exact hi)
        rw [Equiv.apply_symm_apply] at this; exact this.symm
      · change i' = (j, 1) at e'; subst e'
        exact (U.e1a h0 h1 h2 η0 η1 η2 hp hi hm).trans (Ph_o F _ (by decide) _).symm
      · change i' = (H.su j, 3) at e'; subst e'
        exact Ph_e3 (F := F) H j hi hi'
end Su
end Sys
end Crumple
