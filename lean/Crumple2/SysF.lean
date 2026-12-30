import Crumple2.SysE
/-! # Existence of the system of strips, second part -/
open Real Set Filter Topology MeasureTheory
open scoped InnerProductSpace
noncomputable section
namespace Crumple
open Crumple.Star Casc RL

/-- strip lengths before the choice of the strips -/
lemma pre_k {S : Star} {A c θ l lam : ℝ} {hS : S.Cls c θ l} {C1 : L5} {Fr : S.V → Sim} {φ : S.V → ℝ} (P : Pre S A c θ l hS C1 Fr φ) (lam0 : 0 < lam) (v : S.V) {k : ℝ}
    (hk : k = 5*lam*‖Casc.sp θ l C1‖^2/(S.κ v*((Fr v).G.symm (Casc.sp θ l C1)) 0)) :
    0 < ((Fr v).G.symm (Casc.sp θ l C1)) 0 ∧ 0 < ‖Casc.sp θ l C1‖^2 ∧ lam*l ≤ (24*A^2)^2*B1' A*k ∧ k ≤ 15*B1' A^4*(lam*l) := by
  have A1 := P.H.A1; have A0 := P.H.A0; have θ0 := P.H.θ0
  have AB : A ≤ B1' A := by
    have h1 : A ≤ A^6 := by simpa using pow_le_pow_right₀ A1 (show 1 ≤ 6 by norm_num)
    have h2 : 1 ≤ A^6 := one_le_pow₀ A1
    unfold B1'; nlinarith
  have f := P.fr v _ P.H
  have hZ := P.hZ
  have wN : θ^2 ≤ (24*A^2)^2*‖Casc.sp θ l C1‖^2 := by
    have : |(Casc.sp θ l C1) 2| ≤ ‖Casc.sp θ l C1‖ := by simpa using PiLp.norm_apply_le (Casc.sp θ l C1) 2
    rw [show (Casc.sp θ l C1) 2 = θ*C1.Z by simp [Casc.sp], abs_mul, abs_of_pos θ0] at this
    have h1 : θ ≤ 24*A^2*‖Casc.sp θ l C1‖ := by
      calc θ ≤ θ*(24*A^2*|C1.Z|) := le_mul_of_one_le_right θ0.le hZ
        _ = 24*A^2*(θ*|C1.Z|) := by ring
        _ ≤ _ := by gcongr
    calc θ^2 ≤ (24*A^2*‖Casc.sp θ l C1‖)^2 := pow_le_pow_left₀ θ0.le h1 2
      _ = _ := by ring
  have κ0 : 0 < S.κ v := by have := P.κA v; by_contra h; push Not at h; nlinarith
  refine k_bd f.B1 (by positivity) θ0 P.H.θ1 P.H.l1 lam0 ((P.κA v).trans (by gcongr)) (hS.κ0 v).2 f.c0 f.c0' f.c1 f.c2 ?_ wN hk
  rw [← (Fr v).G.symm.norm_map, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp [sq_abs]
/-- sizes of the angles of the strips -/
lemma pre_b {M : ℕ} (M0 : (23:ℝ) ≤ M) {S : Star} {A c θ l : ℝ} (c0 : 0 < c) {hS : S.Cls c θ l} {C1 : L5} {Fr : S.V → Sim} {φ : S.V → ℝ} (P : Pre S A c θ l hS C1 Fr φ) (v : S.V) {b : ℝ}
    (h1 : S.real v → b = φ v/(8*M)) (h2 : ¬ S.real v → b = θ/(8*M)) : θ ≤ 8*M*(1+1/c) * b ∧ b ≤ B1' A * θ := by
  have f := P.fr v _ P.H
  have θ0 := P.H.θ0
  have ic : 0 < 1/c := by positivity
  by_cases r : S.real v
  · obtain ⟨p0, e, -⟩ := P.real v r
    have h := (hS.fold v r).1; rw [← e] at h
    rw [h1 r]; constructor
    · have : θ ≤ 1/c*φ v := by rw [div_mul_eq_mul_div, le_div_iff₀ c0]; linarith
      calc θ ≤ (1+1/c)*φ v := by linarith
        _ = _ := by field_simp
    · exact (div_le_self p0.le (by linarith)).trans f.φB
  · rw [h2 r]; constructor
    · calc θ ≤ (1+1/c)*θ := le_mul_of_one_le_left θ0.le (by linarith)
        _ = _ := by field_simp
    · exact (div_le_self θ0.le (by linarith)).trans (le_mul_of_one_le_left θ0.le f.B1)
end Crumple
