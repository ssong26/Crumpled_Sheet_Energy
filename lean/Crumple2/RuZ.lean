import Crumple2.BlT
import Crumple2.StripG
/-! # The rungs of a strip without fold -/
open Real Set Filter Topology MeasureTheory
open scoped InnerProductSpace
noncomputable section
namespace Crumple
open Crumple Casc RL Cas
section
variable {c : ℝ} {M : ℕ} {φ k : ℝ} {S : Cas (φ/(8*M)) ((φ/(8*M))^2/k^2)} (P : SP c M φ k S) (L : LowS (φ/(8*M)) k S)
/-- near an unfolded rung the profile is straight -/
structure Flt (M : ℕ) (φ k : ℝ) (S : Cas (φ/(8*M)) ((φ/(8*M))^2/k^2)) (i : ℕ) (ψ : ℝ) : Prop where
  U : (ZL M φ k S).U i = pf M φ (φ/(8*M)) ((ZL M φ k S).U i).b
  D : ∃ d, (ZL M φ k S).D i = eN d (gN (φ/(8*M)) ψ)
  N : (ZL M φ k S).N (i+1) = gN (φ/(8*M)) ψ
  p : ∀ y ∈ Icc (((ZL M φ k S).U i).b - 1) (((ZL M φ k S).U i).b + 1), Prof.psi M φ y = ψ
  g : (i+1 < nZ M ∧ ∀ x : E2, x 1 = ((ZL M φ k S).U i).b - 1 → x ∈ Gp M φ) ∨ (1 ≤ i ∧ ∀ x : E2, x 1 = ((ZL M φ k S).U i).b + 1 → x ∈ Gp M φ)
  w0 : i = 0 ∨ -Prof.WW M φ - 2 ≤ ((ZL M φ k S).U i).b - 1
  w1 : i + 1 = nZ M ∨ ((ZL M φ k S).U i).b + 1 ≤ Prof.WW M φ + 2
lemma ZL_of' (j : Fin 3) {i : ℕ} (h : i < 2*Nk M j+11) : (ZL M φ k S).D (of0 M j + i) = (sL M φ k S j).D i ∧ (ZL M φ k S).N (of0 M j + i + 1) = (sL M φ k S j).N (i+1) := by
  fin_cases j
  · change i < 2*Nk M 0+11 at h
    refine ⟨?_, ?_⟩
    · show (if 0 + i < 2*Nk M 0+11 then (sL M φ k S 0).D (0+i) else _) = _; rw [if_pos (by omega), zero_add]; rfl
    · show (if 0 + i + 1 ≤ 2*Nk M 0+11 then (sL M φ k S 0).N (0+i+1) else _) = _; rw [if_pos (by omega), zero_add]; rfl
  · change i < 2*Nk M 1+11 at h
    refine ⟨?_, ?_⟩
    · show (if 2*Nk M 0+11 + i < 2*Nk M 0+11 then _ else if 2*Nk M 0+11 + i - (2*Nk M 0+11) < 2*Nk M 1+11 then (sL M φ k S 1).D (2*Nk M 0+11 + i - (2*Nk M 0+11)) else _) = _
      rw [if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left]; rfl
    · show (if 2*Nk M 0+11 + i + 1 ≤ 2*Nk M 0+11 then _ else if 2*Nk M 0+11 + i + 1 - (2*Nk M 0+11) ≤ 2*Nk M 1+11 then (sL M φ k S 1).N (2*Nk M 0+11 + i + 1 - (2*Nk M 0+11)) else _) = _
      rw [if_neg (by omega), if_pos (by omega), show 2*Nk M 0+11 + i + 1 - (2*Nk M 0+11) = i+1 by omega]; rfl
  · change i < 2*Nk M 2+11 at h
    refine ⟨?_, ?_⟩
    · show (if 2*Nk M 0+11+(2*Nk M 1+11) + i < 2*Nk M 0+11 then _ else if 2*Nk M 0+11+(2*Nk M 1+11) + i - (2*Nk M 0+11) < 2*Nk M 1+11 then _ else (sL M φ k S 2).D (2*Nk M 0+11+(2*Nk M 1+11) + i - (2*Nk M 0+11) - (2*Nk M 1+11))) = _
      rw [if_neg (by omega), if_neg (by omega), show 2*Nk M 0+11+(2*Nk M 1+11) + i - (2*Nk M 0+11) - (2*Nk M 1+11) = i by omega]; rfl
    · show (if 2*Nk M 0+11+(2*Nk M 1+11) + i + 1 ≤ 2*Nk M 0+11 then _ else if 2*Nk M 0+11+(2*Nk M 1+11) + i + 1 - (2*Nk M 0+11) ≤ 2*Nk M 1+11 then _ else (sL M φ k S 2).N (2*Nk M 0+11+(2*Nk M 1+11) + i + 1 - (2*Nk M 0+11) - (2*Nk M 1+11))) = _
      rw [if_neg (by omega), if_neg (by omega), show 2*Nk M 0+11+(2*Nk M 1+11) + i + 1 - (2*Nk M 0+11) - (2*Nk M 1+11) = i+1 by omega]; rfl
lemma of0_ex {i : ℕ} (h : i < nZ M) : ∃ j i', i' < 2*Nk M j+11 ∧ i = of0 M j + i' := by
  unfold nZ at h
  by_cases h1 : i < 2*Nk M 0+11
  · exact ⟨0, i, h1, (zero_add i).symm⟩
  by_cases h2 : i < 2*Nk M 0+11+(2*Nk M 1+11)
  · exact ⟨1, i-(2*Nk M 0+11), by omega, by show i = 2*Nk M 0+11 + _; omega⟩
  · exact ⟨2, i-(2*Nk M 0+11+(2*Nk M 1+11)), by omega, by show i = 2*Nk M 0+11+(2*Nk M 1+11) + _; omega⟩
include P in
lemma Gp_lo (j : Fin 3) {x : E2} (h : x 1 = Yk M φ j - 3 ∨ x 1 = Yk M φ j + 2*Nk M j + 3) : x ∈ Gp M φ := by
  have m := P.M0; have d := P.d6
  intro k'
  rcases h with h | h <;> rw [h] <;> fin_cases j <;> fin_cases k' <;> simp [Nk, Yk, Prof.WW] <;> first | (left; linarith) | (right; linarith)
include P L
/-- the profile near the ends of a bend -/
theorem flt {i : ℕ} (hi : i < nZ M) (r : ¬ (ZL M φ k S).r i) : ∃ ψ, Flt M φ k S i ψ := by
  obtain ⟨j, i', h, rfl⟩ := of0_ex hi
  obtain ⟨-, a1, a2⟩ := ZL_of (φ := φ) (S := S) j h
  obtain ⟨a3, a4⟩ := ZL_of' (φ := φ) (S := S) j h
  have r' : ¬ (sL M φ k S j).r i' := fun h => r (a2.2 h)
  have O := sL_ok P L j
  have hN : (0:ℝ) ≤ Nk M j := Nat.cast_nonneg _
  have b0 := P.bd.b0
  have m := P.M0; have d := P.d6
  have hi2 : i' = 0 ∨ i' = 2*Nk M j+10 := by
    by_contra c; push Not at c; exact r' (benr _ (by omega) (by omega))
  rcases hi2 with rfl | rfl
  · obtain ⟨d1, d2, -⟩ := sL_D0 L j
    have u := sL_first P L j
    refine ⟨pk φ j, ?_, ⟨_, a3.trans d1⟩, ?_, ?_, .inl ⟨?_, ?_⟩, ?_, ?_⟩
    · rw [a1, u]; rfl
    · rw [a4, O.f0 0 (by omega) r', d2]
    · rw [a1, u]; intro y hy
      change y ∈ Icc (Yk M φ j - 2 - 1) (Yk M φ j - 2 + 1) at hy
      rw [P.psi_k j ⟨by linarith [hy.1], by linarith [hy.2]⟩, max_eq_left ((min_le_right _ _).trans (by linarith [hy.2]))]; ring
    · have := (ZL_of (φ := φ) (S := S) j (i := 1) (by omega)).1; omega
    · rw [a1, u]; intro x hx; exact Gp_lo P j (.inl (by rw [hx]; show Yk M φ j - 2 - 1 = _; ring))
    · rw [a1, u]; show _ ∨ _ ≤ Yk M φ j - 2 - 1
      fin_cases j
      · left; rfl
      · right; simp [Yk, Prof.WW]; linarith
      · right; simp [Yk, Prof.WW]; linarith
    · right; rw [a1, u]; show Yk M φ j - 2 + 1 ≤ _
      have := (Yk_wd P j).2; linarith
  · obtain ⟨d1, d2, -⟩ := sL_DE L j (ψ := pk φ j + bsg (sk j) * (2*Nk M j*(φ/(8*M)))) rfl
    have u := sL_last P L j
    refine ⟨_, ?_, ⟨_, a3.trans d1⟩, a4.trans d2, ?_, .inr ⟨by omega, ?_⟩, ?_, ?_⟩
    · rw [a1, u]; rfl
    · rw [a1, u]; intro y hy
      change y ∈ Icc (Yk M φ j + 2*Nk M j + 2 - 1) (Yk M φ j + 2*Nk M j + 2 + 1) at hy
      rw [P.psi_k j ⟨by linarith [hy.1], by linarith [hy.2]⟩, min_eq_left (by linarith [hy.1]), max_eq_right (by positivity)]; ring
    · rw [a1, u]; intro x hx; exact Gp_lo P j (.inr (by rw [hx]; show Yk M φ j + 2*Nk M j + 2 + 1 = _; ring))
    · right; rw [a1, u]; show _ ≤ Yk M φ j + 2*Nk M j + 2 - 1
      have := (Yk_wd P j).1; linarith
    · rw [a1, u]; show _ ∨ Yk M φ j + 2*Nk M j + 2 + 1 ≤ _
      fin_cases j
      · right; simp [Yk, Nk, Prof.WW]; linarith
      · right; simp [Yk, Nk, Prof.WW]; linarith
      · left; show 2*Nk M 0+11+(2*Nk M 1+11) + (2*Nk M 2+10) + 1 = _; unfold nZ; omega
/-- between two unfolded rungs -/
theorem flt2 {i : ℕ} (hi : i+1 < nZ M) (r : ¬ (ZL M φ k S).r i) (r2 : ¬ (ZL M φ k S).r (i+1)) :
    ∃ ψ, (ZL M φ k S).N (i+1) = gN (φ/(8*M)) ψ ∧ ∀ y ∈ Icc (((ZL M φ k S).U i).b) (((ZL M φ k S).U (i+1)).b), Prof.psi M φ y = ψ := by
  have m := P.M0; have dU := dd_ub P; have d6 := P.d6
  have M0 : (0:ℝ) < M := by linarith
  obtain ⟨j, i', h, rfl⟩ := of0_ex (show i < nZ M by omega)
  obtain ⟨-, a1, a2⟩ := ZL_of (φ := φ) (S := S) j h
  obtain ⟨a3, a4⟩ := ZL_of' (φ := φ) (S := S) j h
  have r' : ¬ (sL M φ k S j).r i' := fun h => r (a2.2 h)
  have hi2 : i' = 0 ∨ i' = 2*Nk M j+10 := by
    by_contra c; push Not at c; exact r' (benr _ (by omega) (by omega))
  rcases hi2 with rfl | rfl
  · exact absurd ((ZL_of (φ := φ) (S := S) j (i := 1) (by omega)).2.2.2 (benr (S := S) (Nk M j) (i := 1) (by omega) (by omega))) r2
  have e : ∃ j' : Fin 3, of0 M j + (2*Nk M j+10) + 1 = of0 M j' + 0 ∧ ((j = 0 ∧ j' = 1) ∨ (j = 1 ∧ j' = 2)) := by
    fin_cases j
    · exact ⟨1, by show 0 + (2*Nk M 0+10) + 1 = 2*Nk M 0 + 11 + 0; omega, .inl ⟨rfl, rfl⟩⟩
    · exact ⟨2, by show 2*Nk M 0 + 11 + (2*Nk M 1+10) + 1 = 2*Nk M 0 + 11 + (2*Nk M 1 + 11) + 0; omega, .inr ⟨rfl, rfl⟩⟩
    · exfalso; change 2*Nk M 0 + 11 + (2*Nk M 1 + 11) + (2*Nk M 2 + 10) + 1 < nZ M at hi; unfold nZ at hi; omega
  obtain ⟨j', e1, e2⟩ := e
  obtain ⟨-, b1, -⟩ := ZL_of (φ := φ) (S := S) j' (i := 0) (by omega)
  obtain ⟨d1, d2, -⟩ := sL_DE L j (ψ := pk φ j + bsg (sk j) * (2*Nk M j*(φ/(8*M)))) rfl
  refine ⟨_, a4.trans d2, ?_⟩
  rw [e1, b1, sL_first P L, a1, sL_last P L]
  intro y hy
  change y ∈ Icc (Yk M φ j + 2*Nk M j + 2) (Yk M φ j' - 2) at hy
  have n0 : ((Nk M 0 : ℕ):ℝ) = M := by simp [Nk]
  have n1 : ((Nk M 1 : ℕ):ℝ) = 6*M := by simp [Nk]
  have y0 : Yk M φ 0 = -(8*M+Prof.dd M φ) := by simp [Yk, Prof.WW]
  have y1 : Yk M φ 1 = -(6*M) := by simp [Yk]
  have y2 : Yk M φ 2 = 6*M+Prof.dd M φ := by simp [Yk]
  have p0 : pk φ 0 = φ/2 := by simp [pk]
  have p1 : pk φ 1 = 3*φ/4 := by simp [pk]
  rcases e2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [n0, y0, y1] at hy
    rw [Prof.psi_b M0 (by linarith [hy.1]) (by linarith [hy.2]), min_eq_right (by linarith [hy.2]), max_eq_left (by linarith [hy.2]), p0, n0]; simp [bsg, sk]; field_simp; ring
  · rw [n1, y1, y2] at hy
    rw [Prof.psi_b M0 (by linarith [hy.1]) (by linarith [hy.2]), min_eq_left (by linarith [hy.1]), max_eq_right (by linarith), p1, n1]; simp [bsg, sk]; field_simp; ring
end
end Crumple
