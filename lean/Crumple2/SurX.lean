import Crumple2.SurY
/-! # Where all hats vanish: the three cases -/
open Real Set Filter Topology MeasureTheory
open scoped InnerProductSpace
noncomputable section
namespace Crumple
open Crumple Crumple.Star Casc RL
namespace Sys
variable {S : Star} {Y : Sys S} {θ l : ℝ} {M : ℕ} {c₀ c B lam : ℝ} {hS : S.Cls c θ l} {K : E2 → E3} {A F : Y.J → AI} {E : S.V → E2 → E2 → Prop}
section
variable (H : Y.Ok M c₀ c B lam θ l hS) (hL : Big B lam) (Q : Glu H K A F)
include H
lemma eqH {j : Y.J} {x : E2} (a : ((Y.A j.1).z x) 0 = Y.k j.1/8) (b : ((Y.A j.1).z x) 1 = (U j).b) : x = xH j := by
  rw [← (Y.A j.1).zinv_z x]; show _ = (Y.A j.1).zinv (ph (Y.k j.1) (U j)); congr 1
  have a1 : (U j).a = 1/8 := (H.blk j.1).ok.Ua _ j.2.isLt
  ext i; fin_cases i
  · show _ = Y.k j.1 * (U j).a; rw [a1]; exact a.trans (by ring)
  · exact b
lemma gp1 {j : Y.J} (h : ¬ j.2.1+1 < Y.n j.1) (h' : j.2.1 = 0) : hS.val.L j.1 = hS.val.L (S.nx.symm j.1) := by
  refine hS.flat _ fun r => ?_
  have := (H.str r).1; omega
include hL Q in
lemma nGap {x : E2} {j : Y.J} (hj : ¬ j.2.1+1 < Y.n j.1) (m : x ∈ CE H (j,3)) (c1 : 0 < cr (xH (H.su j)) (xH j) x) :
    (∃ i : Y.J, i.2.1+1 < Y.n i.1 ∧ x ∈ CE H (i,3) ∧ 0 < cr (xH (H.su i)) (xH i) x) ∨ ∀ᶠ y in 𝓝 x, K y = hS.val.L j.1 y := by
  have t0 := fun v => (Y.A v).t0
  have eu := H.suj' _ hj
  set i := H.su.symm j with hi
  have ei : H.su i = j := H.su.apply_symm_apply j
  -- the next cell
  by_cases a1 : x ∈ CE H (H.su j,3) ∧ (H.su j).2.1+1 < Y.n (H.su j).1
  · obtain ⟨m', h'⟩ := a1
    refine .inl ⟨_, h', m', ?_⟩
    obtain ⟨q, q0, hq⟩ := c3p H h'
    refine lt_of_le_of_ne (m' 1) fun e => ?_
    change 0 = cr (xH (H.su (H.su j))) (xH (H.su j)) x at e
    rw [hq] at e
    have z0 := (mul_eq_zero.1 e.symm).resolve_left q0.ne'
    have g0 : 0 ≤ cr (xH (H.su j)) (xH (H.su j) + hh (H.su j)) x := m' 0
    have g1 : 0 ≤ cr (xH (H.su j) + hh (H.su j)) (xH (H.su j)) x := m 2
    rw [ed0 H] at g0; rw [ed2 H] at g1
    have k0 := nonneg_of_mul_nonneg_right g0 (t0 _); have k1 := nonneg_of_mul_nonneg_right g1 (t0 _)
    have := eqH H (j := H.su j) (x := x) (by linarith) (by linarith)
    rw [this, cr_l] at c1; exact lt_irrefl _ c1
  by_cases a2 : x ∈ CE H (i,3) ∧ i.2.1+1 < Y.n i.1
  · obtain ⟨m', h'⟩ := a2
    refine .inl ⟨_, h', m', ?_⟩
    obtain ⟨q, q0, hq⟩ := c3p H h'
    refine lt_of_le_of_ne (m' 1) fun e => ?_
    change 0 = cr (xH (H.su i)) (xH i) x at e
    rw [hq] at e
    have ee : j.1 = i.1 := by rw [← ei, H.suj _ h']
    have z0 := (mul_eq_zero.1 e.symm).resolve_left q0.ne'
    have g0 : 0 ≤ cr (xH j) (xH j + hh j) x := m 0
    have g1 : 0 ≤ cr (xH (H.su i) + hh (H.su i)) (xH (H.su i)) x := m' 2
    rw [ei] at g1
    rw [ed0 H] at g0; rw [ed2 H] at g1
    have k0 := nonneg_of_mul_nonneg_right g0 (t0 _); have k1 := nonneg_of_mul_nonneg_right g1 (t0 _)
    have := eqH H (j := j) (x := x) (by rw [ee]; linarith) (by linarith)
    rw [this, cr_r] at c1; exact lt_irrefl _ c1
  right
  filter_upwards [(H.ltile hL).near x] with y n
  obtain ⟨i', hi'⟩ := (H.ltile hL).cov y
  have mx := n i' hi'
  rcases out3 H hL m c1 mx with rfl | rfl | rfl
  · exact gapK H Q hj hi'
  · have h : ¬ i.2.1+1 < Y.n i.1 := fun h => a2 ⟨mx, h⟩
    have e := H.suj' _ h; rw [ei] at e
    rw [gapK H Q h hi', gp1 H hj (by rw [e])]
    congr 2; rw [e]; exact (S.nx.symm_apply_apply _).symm
  · have h : ¬ (H.su j).2.1+1 < Y.n (H.su j).1 := fun h => a1 ⟨mx, h⟩
    rw [gapK H Q h hi', gp1 H h (by rw [eu])]
    congr 2; rw [eu]; exact S.nx.symm_apply_apply _
end
namespace Su
variable {H : Y.Ok M c₀ c B lam θ l hS} {S0 : ∀ v, Cas (Y.φ v/(8*M)) ((Y.φ v/(8*M))^2/Y.k v^2)} (U : Su H K A F E S0) {cc : ℝ} (h0 : 0 < cc) (h1 : cc ≤ cU c₀ B lam) (h2 : Cg B c₀ ≤ cc⁻¹)
include U in
/-- the three cases -/
theorem caseB {x : E2} (hx : x ∉ Lam Y M) (hz : ∀ w, (U.N h0 h1 h2).b w x ≤ 0) :
    (∃ j : Y.J, j.2.1+1 < Y.n j.1 ∧ x ∈ CE H (j,3) ∧ ∀ᶠ y in 𝓝 x, K y = PFa Y M j.1 y) ∨ (∃ j : Y.J, ¬ j.2.1+1 < Y.n j.1 ∧ x ∈ CE H (j,3) ∧ ∀ᶠ y in 𝓝 x, K y = hS.val.L j.1 y) ∨ ∃ j, Sf H j x ∧ ∀ᶠ y in 𝓝 x, K y = F j y := by
  obtain ⟨j, ⟨m, c1⟩ | s⟩ := U.R1 h0 h1 h2 hz
  · by_cases hj : j.2.1+1 < Y.n j.1
    · exact .inl ⟨j, hj, m, U.nStr h0 h1 h2 hx hz hj m c1⟩
    · rcases nGap H U.hL U.Q hj m c1 with ⟨i, a, b, c⟩ | h
      · exact .inl ⟨i, a, b, U.nStr h0 h1 h2 hx hz a b c⟩
      · exact .inr (.inl ⟨j, hj, m, h⟩)
  · exact .inr (.inr ⟨j, s, nSf H U.hL U.Q s⟩)
end Su
end Sys
end Crumple
