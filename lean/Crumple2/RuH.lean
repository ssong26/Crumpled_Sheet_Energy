import Crumple2.RuR
/-! # Cells at a rung; the surface near the segment between two rungs -/
open Real Set Filter Topology MeasureTheory
open scoped InnerProductSpace
noncomputable section
namespace Crumple
open Crumple Crumple.Star Casc RL
/-- sectors between consecutive directions of a closed chain cover the plane -/
lemma sec5 {e0 e1 e2 e3 e4 : E2} (h0 : 0 < det2 e0 e1) (h1 : 0 < det2 e1 e2) (h2 : 0 < det2 e2 e3) (h3 : 0 < det2 e3 e4) (h4 : 0 < det2 e4 e0) (y : E2) :
    (0 ≤ det2 e0 y ∧ 0 ≤ det2 y e1) ∨ (0 ≤ det2 e1 y ∧ 0 ≤ det2 y e2) ∨ (0 ≤ det2 e2 y ∧ 0 ≤ det2 y e3) ∨ (0 ≤ det2 e3 y ∧ 0 ≤ det2 y e4) ∨ (0 ≤ det2 e4 y ∧ 0 ≤ det2 y e0) := by
  have sw : ∀ e, det2 y e = -det2 e y := fun e => by simp [det2]; ring
  rw [sw, sw, sw, sw, sw]
  by_contra! c
  obtain ⟨c0, c1, c2, c3, c4⟩ := c
  have id : ∀ e f : E2, det2 e f * (y 0^2+y 1^2) = det2 e y * (f 0*y 0+f 1*y 1) - (e 0*y 0+e 1*y 1) * det2 f y := fun e f => by simp [det2]; ring
  have y0 : 0 < y 0^2+y 1^2 := by
    by_contra q
    have a : y 0 = 0 := by nlinarith [sq_nonneg (y 0), sq_nonneg (y 1)]
    have b : y 1 = 0 := by nlinarith [sq_nonneg (y 0), sq_nonneg (y 1)]
    have z : ∀ e, det2 e y = 0 := fun e => by simp [det2, a, b]
    have := c0 (z _).ge; rw [z] at this; simp at this
  have st : ∀ e f : E2, 0 < det2 e f → 0 < det2 e y * det2 f y → (e 0*y 0+e 1*y 1)/det2 e y < (f 0*y 0+f 1*y 1)/det2 f y := fun e f h k => by
    have a := left_ne_zero_of_mul k.ne'; have b := right_ne_zero_of_mul k.ne'
    rw [← sub_pos, div_sub_div _ _ b a]
    refine div_pos ?_ (by rwa [mul_comm])
    have := id e f; have := mul_pos h y0; linarith
  by_cases p : 0 ≤ det2 e0 y ∨ 0 ≤ det2 e1 y ∨ 0 ≤ det2 e2 y ∨ 0 ≤ det2 e3 y ∨ 0 ≤ det2 e4 y
  · have a : ∀ {e f : E2}, (0 ≤ det2 e y → -det2 f y < 0) → 0 ≤ det2 e y → 0 < det2 f y := fun h k => by linarith [h k]
    have g0 : 0 < det2 e0 y := by
      rcases p with p | p | p | p | p
      · exact a c4 (a c3 (a c2 (a c1 (a c0 p).le).le).le).le
      · exact a c4 (a c3 (a c2 (a c1 p).le).le).le
      · exact a c4 (a c3 (a c2 p).le).le
      · exact a c4 (a c3 p).le
      · exact a c4 p
    have g1 := a c0 g0.le; have g2 := a c1 g1.le; have g3 := a c2 g2.le; have g4 := a c3 g3.le
    linarith [st _ _ h0 (mul_pos g0 g1), st _ _ h1 (mul_pos g1 g2), st _ _ h2 (mul_pos g2 g3), st _ _ h3 (mul_pos g3 g4), st _ _ h4 (mul_pos g4 g0)]
  · push Not at p
    obtain ⟨g0, g1, g2, g3, g4⟩ := p
    linarith [st _ _ h0 (mul_pos_of_neg_of_neg g0 g1), st _ _ h1 (mul_pos_of_neg_of_neg g1 g2), st _ _ h2 (mul_pos_of_neg_of_neg g2 g3), st _ _ h3 (mul_pos_of_neg_of_neg g3 g4), st _ _ h4 (mul_pos_of_neg_of_neg g4 g0)]
namespace Lad
variable {κ : Type*} {nx : Equiv.Perm κ} {G H h : κ → E2} (L : Lad nx G H h)
include L
omit L in
lemma m3 {e : Fin 3 → E2 × E2} {y : E2} (a : 0 ≤ cr (e 0).1 (e 0).2 y) (b : 0 ≤ cr (e 1).1 (e 1).2 y) (c : 0 ≤ cr (e 2).1 (e 2).2 y) : y ∈ cell e := fun m => by
  fin_cases m; exacts [a, b, c]
omit L in
lemma cs1 (p q y : E2) : cr p q y = det2 (q - p) (y - p) := rfl
omit L in
lemma cs2 (p q y : E2) : cr q p y = det2 (y - p) (q - p) := by simp [cr, det2]; ring
lemma nbH' (j k : κ) (e : nx k = j) : ∀ᶠ y in 𝓝 (H j), y ∈ cell (ed nx G H h (j,3)) ∨ y ∈ cell (ed nx G H h (j,1)) ∨ y ∈ cell (ed nx G H h (k,2)) ∨ y ∈ cell (ed nx G H h (k,1)) ∨ y ∈ cell (ed nx G H h (k,3)) := by
  have g2 := L.g2 k; have g3 := L.g3 k; have g5 := L.g5 k
  have f4 := L.g4 k; have g2' := L.g2 j; have g4' := L.g4 j; have g5' := L.g5 j
  rw [e] at g2 g3 g5 f4
  have pos : ∀ p q : E2, 0 < cr p q (H j) → ∀ᶠ y in 𝓝 (H j), 0 ≤ cr p q y := fun p q h => ((cr_cont p q).continuousAt.eventually (lt_mem_nhds h)).mono fun _ h => h.le
  have cy : ∀ {p q r : E2}, 0 < cr p q r → 0 < cr q r p := fun h => by rwa [← cr_cyc]
  filter_upwards [pos _ _ g5', pos _ _ (cy (cy g2')), pos _ _ (cy (cy g3)), pos _ _ g2, pos _ _ f4] with y a0 a1 a2 a3 a4
  have d := sec5 (e0 := H j + h j - H j) (e1 := H (nx j) - H j) (e2 := G j - H j) (e3 := G k - H j) (e4 := H k - H j) (g4') (by rw [← cs1]; exact cy g2') (by rw [← cs1]; exact cy g3) (by rw [← cs1]; exact cy (cy g2)) (by rw [← cs1]; exact cy g5) (y - H j)
  rcases d with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ <;> rw [← cs2] at b
  · exact .inl (m3 a b a0)
  · exact .inr (.inl (m3 b a a1))
  · refine .inr (.inr (.inl (m3 ?_ ?_ ?_)))
    · show 0 ≤ cr (G k) (H (nx k)) y; rw [e]; exact b
    · show 0 ≤ cr (H (nx k)) (G (nx k)) y; rw [e]; exact a
    · show 0 ≤ cr (G (nx k)) (G k) y; rw [e]; exact a2
  · refine .inr (.inr (.inr (.inl (m3 ?_ ?_ ?_))))
    · exact a3
    · show 0 ≤ cr (H k) (H (nx k)) y; rw [e]; exact b
    · show 0 ≤ cr (H (nx k)) (G k) y; rw [e]; exact a
  · refine .inr (.inr (.inr (.inr (m3 ?_ ?_ ?_))))
    · exact a4
    · show 0 ≤ cr (H (nx k)) (H k) y; rw [e]; exact a
    · show 0 ≤ cr (H (nx k) + h (nx k)) (H (nx k)) y; rw [e]; exact b
end Lad
namespace Sys
variable {S : Star} {Y : Sys S} {θ l : ℝ} {M : ℕ} {c₀ c B lam : ℝ} {hS : S.Cls c θ l} {K : E2 → E3} {A F : Y.J → AI} {E : S.V → E2 → E2 → Prop}
section
variable (H : Y.Ok M c₀ c B lam θ l hS) (hL : Big B lam) (Q : Glu H K A F)
include H hL
/-- cells through a rung -/
theorem Ok.jH (j : Y.J) {i : Y.J × Fin 4} (h : xH j ∈ CE H i) : i = (j,3) ∨ i = (j,1) ∨ i = (H.su.symm j,2) ∨ i = (H.su.symm j,1) ∨ i = (H.su.symm j,3) := by
  classical
  have nb := (H.lad hL).nbH' j (H.su.symm j) (H.su.apply_symm_apply j)
  have := (H.ltile hL).only (J := {(j,3), (j,1), (H.su.symm j,2), (H.su.symm j,1), (H.su.symm j,3)}) (by
    filter_upwards [nb] with y hy
    rcases hy with h | h | h | h | h
    all_goals exact mem_iUnion₂.2 ⟨_, by simp, h⟩) h
  simpa using this
include Q
/-- rungs with positive weight have no fold -/
def Sf (H : Y.Ok M c₀ c B lam θ l hS) (j : Y.J) (x : E2) : Prop := ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a + b = 1 ∧ x = a • xH j + b • xH (H.su j) ∧ (0 < a → ¬ rr j) ∧ (0 < b → ¬ rr (H.su j))
/-- outer cells near such a point -/
lemma N3 {j : Y.J} {x : E2} (h : Sf H j x) : ∀ᶠ y in 𝓝 x, y ∈ CE H (j,3) → K y = F j y := by
  have L := H.lad hL
  obtain ⟨a, b, a0, b0, s, e, r1, r2⟩ := h
  have cy : ∀ {p q r : E2}, 0 < cr p q r → 0 < cr q r p := fun h => by rwa [← cr_cyc]
  have pos : ∀ p q : E2, 0 < cr p q x → ∀ᶠ y in 𝓝 x, 0 ≤ cr p q y := fun p q h => ((cr_cont p q).continuousAt.eventually (lt_mem_nhds h)).mono fun _ h => h.le
  have bary : ∀ {p q r y : E2}, 0 < cr p q r → 0 ≤ cr q r y → 0 ≤ cr r p y → 0 ≤ cr p q y → K p = F j p → K q = F j q → K r = F j r → K y = F j y := fun {p q r y} h h1 h2 h3 k1 k2 k3 => by
    have s := cr_sum p q r y; have b := cr_bary p q r y
    have ey : y = (cr q r y/cr p q r) • p + (cr r p y/cr p q r) • q + (cr p q y/cr p q r) • r := by
      have h1 : y = (cr p q r)⁻¹ • (cr p q r • y) := by rw [smul_smul, inv_mul_cancel₀ h.ne', one_smul]
      refine h1.trans ?_
      rw [b, smul_add, smul_add, smul_smul, smul_smul, smul_smul, div_eq_inv_mul, div_eq_inv_mul, div_eq_inv_mul]
    rw [ey]; exact rig_T Q.lip (F j) k1 k2 k3 (by positivity) (by positivity) (by positivity) (by rw [← add_div, ← add_div, s, div_self h.ne'])
  obtain ⟨k1, k2, k3⟩ := H.KH hL Q j
  have kj : K (xH j) = F j (xH j) := k1.trans k2.symm
  have kj' : K (xH (H.su j)) = F j (xH (H.su j)) := (H.KH hL Q _).1.trans k3.symm
  rcases a0.eq_or_lt with a0 | a0
  · obtain rfl : b = 1 := by linarith
    have r2 := r2 one_pos
    obtain ⟨ρ, ρ0, hρ⟩ := H.ray hL Q r2
    have hρ' : K (xH (H.su j) + ρ • hh (H.su j)) = F j (xH (H.su j) + ρ • hh (H.su j)) := by
      rw [hρ, ← H.FF hL Q r2, Equiv.symm_apply_apply]
    have ex : x = xH (H.su j) := by rw [e, ← a0]; simp
    have sc1 : ∀ y, cr (xH (H.su j) + ρ • hh (H.su j)) (xH (H.su j)) y = ρ * cr (xH (H.su j) + hh (H.su j)) (xH (H.su j)) y := fun y => by simp [cr, det2]; ring
    have g : 0 < cr (xH (H.su j) + ρ • hh (H.su j)) (xH (H.su j)) (xH j) := by rw [sc1]; exact mul_pos ρ0 (L.g5 j)
    filter_upwards [pos _ _ (by rw [ex]; exact cy (cy g))] with y hy hc
    have c1 : 0 ≤ cr (xH (H.su j)) (xH j) y := hc 1
    have c2 : 0 ≤ cr (xH (H.su j) + hh (H.su j)) (xH (H.su j)) y := hc 2
    exact bary g c1 hy (by rw [sc1]; positivity) hρ' kj' kj
  · obtain ⟨ρ, ρ0, hρ⟩ := H.ray hL Q (r1 a0)
    have sc1 : ∀ y, cr (xH j) (xH j + ρ • hh j) y = ρ * cr (xH j) (xH j + hh j) y := fun y => by simp [cr, det2]; ring
    have g : 0 < cr (xH j) (xH j + ρ • hh j) (xH (H.su j)) := by rw [sc1]; exact mul_pos ρ0 (L.g4 j)
    have g' : 0 < cr (xH j + ρ • hh j) (xH (H.su j)) x := by
      have : cr (xH j + ρ • hh j) (xH (H.su j)) x = a * cr (xH j) (xH j + ρ • hh j) (xH (H.su j)) := by
        obtain rfl : b = 1 - a := by linarith
        rw [e]; simp [cr, det2]; ring
      rw [this]; positivity
    filter_upwards [pos _ _ g'] with y hy hc
    have c0 : 0 ≤ cr (xH j) (xH j + hh j) y := hc 0
    have c1 : 0 ≤ cr (xH (H.su j)) (xH j) y := hc 1
    exact bary g hy c1 (by rw [sc1]; positivity) kj hρ kj'
end
end Sys
end Crumple
