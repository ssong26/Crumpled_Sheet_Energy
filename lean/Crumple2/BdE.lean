import Crumple2.Bnd3
/-! # Existence of the cascade with all its properties -/
open Real Set Filter Topology MeasureTheory
noncomputable section
namespace Crumple.Casc
open Vt
/-- heights in row coordinates -/
def Hz (z : ZZ) : Prop := (-2 ≤ (qC z).b ∧ (qC z).b < 1) ∧ (-4 ≤ (eC z).b ∧ (eC z).b < 2) ∧ (-4 ≤ (eC' z).b ∧ (eC' z).b < 2) ∧
  (-4 ≤ (eP' z).b ∧ (eP' z).b < 2) ∧ (-4 ≤ (eA'' z).b ∧ (eA'' z).b < 2)
lemma hz_ev : ∀ᶠ z in FF, Hz z := by
  have two : ∀ {f : ZZ → ℝ} {x p q : ℝ}, Tendsto f FF (𝓝 x) → p < x → x < q → ∀ᶠ z in FF, p ≤ f z ∧ f z < q := fun h a b => by
    filter_upwards [h.eventually_const_lt a, h.eventually_lt_const b] with z h1 h2 using ⟨h1.le, h2⟩
  have nz : ∀ {P Q : L5}, Q.a - P.a ≠ 0 → Q.a - P.a ≠ 0 := id
  refine (two t_qC.b ?_ ?_).and ((two (TL.cut t_pC t_qC ?_).b ?_ ?_).and ((two (TL.cut t_pC (t_qA 1) ?_).b ?_ ?_).and
    ((two (TL.cut t_pP t_qC ?_).b ?_ ?_).and (two (TL.cut (t_pA' 2) (t_qA 1) ?_).b ?_ ?_))))
  all_goals try rw [P00_eq]
  all_goals (try unfold CC)
  all_goals (try unfold cut lp); (try unfold dn); (try unfold rl); (try unfold pl); simp only [Pi.zero_apply]; norm_num
lemma Rowed.ht {b ν : ℝ} {S : Cas b ν} {s : ℕ → V4} (R : Rowed S s) (H : ∀ J, Hz (zz b ν s J)) : Ht S := by
  have h1 : ∀ (P : L5), -4 ≤ P.b ∧ P.b < 2 → -2 ≤ (up^[1] P).b ∧ (up^[1] P).b < 1 := fun P h => by
    show -2 ≤ P.b/2 ∧ P.b/2 < 1; constructor <;> linarith [h.1, h.2]
  refine ⟨fun j => ?_, ?_, ?_, ?_⟩
  · rcases j with _ | j
    · rw [R.eC]; exact h1 _ (H 1).2.1
    · rw [R.C, it_b]
      obtain ⟨h1, h2⟩ := (H (j+1)).1
      have p := one_le_pow₀ (n := j+1) (one_le_two (α := ℝ))
      have p0 : (0:ℝ) < 2^(j+1) := by positivity
      constructor
      · rw [le_div_iff₀ p0]; linarith
      · rw [div_lt_iff₀ p0]; linarith
  · rw [R.eP']; exact h1 _ (H 1).2.2.2.1
  · rw [R.eC']; exact h1 _ (H 1).2.2.1
  · rw [R.eA'']; exact h1 _ (H 1).2.2.2.2
theorem bd_exists : ∃ c > 0, c ≤ 1 ∧ ∃ β > 0, ∀ b l : ℝ, 0 < b → b ≤ β → 1 ≤ l → ∃ S : Cas b (b^2/l^2), BD c b l S := by
  obtain ⟨c, c0, c1, h⟩ := allOK
  obtain ⟨β, β0, H⟩ := casc_rowed (h.and hz_ev)
  refine ⟨c, c0, c1, β, β0, fun b l b0 b1 hl => ?_⟩
  obtain ⟨s, S₀, D, h1, R, V, x, k⟩ := H b l b0 b1 hl
  exact ⟨D.cas, {
    b0 := b0
    l1 := hl
    h0 := V
    ht := R.ht fun J => (k J).2
    tw := fun M u h => R.tw b0.ne' h
    hV := ⟨s, fun j i => by show S₀.V _ = _; rw [h1]⟩
    pl := LD.pla h1 b0.ne' D
    x0 := x
    vq := fun w v e r => all_vd R (ex_cas D) b0 hl V c0 (fun J => (k J).1) w v e r }⟩
end Crumple.Casc
#print axioms Crumple.Casc.bd_exists
#print axioms Crumple.Casc.Cas.bend_vd'
