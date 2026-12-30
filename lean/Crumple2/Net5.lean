import Crumple2.Net4
/-! # Replacement of all vertices: final statement -/
open Real Set Filter Topology MeasureTheory
open scoped InnerProductSpace ENNReal
noncomputable section
namespace Crumple
open Crumple.Star
namespace Star
/-- the same star with other widths -/
def wk (S : Star) (k : S.V → ℝ) : Star := { S with κ := k }
variable {S : Star} {θ l c : ℝ}
lemma Val.wk (h : S.Val θ l) (k : S.V → ℝ) : (S.wk k).Val θ l := ⟨h.θ0, h.l0, h.n0, h.n1, h.ar, h.one, h.cov⟩
lemma CB.wk (h : S.CB c θ l) {k : S.V → ℝ} (hk : ∀ v, c ≤ k v ∧ k v ≤ 1) : (S.wk k).CB c θ l :=
  ⟨h.val.wk k, h.θ1, h.l1, h.card, h.bd, hk, h.ar, h.a0, h.fold, h.flat⟩
lemma Cls.wk (h : S.Cls c θ l) {k : S.V → ℝ} (hk : ∀ v, c ≤ k v ∧ k v ≤ 1) : (S.wk k).Cls c θ l :=
  ⟨h.toCB.wk hk, h.ex, h.hem⟩
lemma Val.Line.wk {h : S.Val θ l} (H : h.Line) {k : S.V → ℝ} (hk : ∀ v v', S.real v → S.real v' → k v = k v') : (h.wk k).Line := by
  obtain ⟨v0, v1, a, b, d, -, e, f⟩ := H
  exact ⟨v0, v1, a, b, d, hk _ _ a b, e, f⟩
end Star

/-- absolute width of a strip at a vertex of size `t` -/
def fw (γ h0 h t : ℝ) : ℝ := t * (min (h/t) h0)^γ
lemma fw_pos {γ h0 h t : ℝ} (h1 : 0 < h0) (h2 : 0 < h) (h3 : 0 < t) : 0 < fw γ h0 h t :=
  mul_pos h3 (rpow_pos_of_pos (lt_min (by positivity) h1) _)
lemma fw_mono {γ h0 h t s c : ℝ} (g0 : 0 ≤ γ) (g1 : γ ≤ 1) (h1 : 0 < h0) (h2 : 0 < h) (h3 : 0 < t) (hs : 0 < s) (_hc : 0 < c) (hc1 : c ≤ 1) (hst : c * t ≤ s) :
    c * fw γ h0 h t ≤ fw γ h0 h s := by
  have m0 : 0 < min (h/t) h0 := lt_min (by positivity) h1
  have f0 := fw_pos (γ := γ) h1 h2 h3
  rcases le_total t s with k | k
  · have r1 : t/s ≤ 1 := (div_le_one hs).2 k
    have r0 : 0 < t/s := by positivity
    have a : t/s * min (h/t) h0 ≤ min (h/s) h0 := by
      refine le_min ?_ ?_
      · calc _ ≤ t/s * (h/t) := by gcongr; exact min_le_left _ _
          _ = _ := by field_simp
      · calc _ ≤ 1 * h0 := by gcongr; exact min_le_right _ _
          _ = _ := one_mul _
    have b : t/s * (min (h/t) h0)^γ ≤ (min (h/s) h0)^γ := by
      have e1 := rpow_le_rpow (by positivity) a g0
      rw [mul_rpow r0.le m0.le] at e1
      have e2 := rpow_le_rpow_of_exponent_ge r0 r1 g1
      rw [rpow_one] at e2
      exact (mul_le_mul_of_nonneg_right e2 (by positivity)).trans e1
    have d : fw γ h0 h t ≤ fw γ h0 h s := by
      unfold fw
      calc _ = s * (t/s * (min (h/t) h0)^γ) := by field_simp
        _ ≤ _ := by gcongr
    nlinarith
  · have a : min (h/t) h0 ≤ min (h/s) h0 := min_le_min_right _ (by gcongr)
    unfold fw
    calc _ = (c * t) * (min (h/t) h0)^γ := by ring
      _ ≤ _ := by gcongr

namespace Net
variable {c θ : ℝ} {K : E2 → E3} {Λ : Set E2}
lemma nb_bk (N : Net c θ K Λ) (w : N.W) {v : (N.T w).V} (hv : (N.T w).real v) : N.nb (N.nb w v) (N.bk w v) = w := by
  by_contra ne
  have a := N.nb_pos _ _ (N.bk_real w v hv)
  rw [N.bk_pos w v hv] at a
  have p := N.pou2 ne ((N.A w).zinv 0)
  have b1 : N.b w ((N.A w).zinv 0) = 1 := by unfold b; rw [Sim.z_zinv, (N.cb w).val.gau_zero, sub_zero]
  have b2 : N.b (N.nb (N.nb w v) (N.bk w v)) ((N.A w).zinv 0) = 1 := by rw [a]; unfold b; rw [Sim.z_zinv, Star.Val.gau_zero, sub_zero]
  rw [b1, b2] at p; norm_num at p
/-- the net with other widths -/
def wk (N : Net c θ K Λ) (k : ∀ w, (N.T w).V → ℝ) (hk : ∀ w v, c ≤ k w v ∧ k w v ≤ 1) (hl : ∀ w, (N.T w).Cls c (N.θ' w) (N.l' w) ∨ (∀ v v', (N.T w).real v → (N.T w).real v' → k w v = k w v')) :
    Net c θ K Λ where
  W := N.W
  A := N.A
  T := fun w => (N.T w).wk (k w)
  θ' := N.θ'
  l' := N.l'
  cb := fun w => (N.cb w).wk (hk w)
  kind := fun w => by
    rcases hl w with a | a
    · exact Or.inl (a.wk (hk w))
    · rcases N.kind w with b | b
      · exact Or.inl (b.wk (hk w))
      · exact Or.inr (b.wk a)
  or := N.or
  nb := N.nb
  bk := N.bk
  nb_pos := N.nb_pos
  bk_real := N.bk_real
  bk_pos := N.bk_pos
  ratio := N.ratio
  cone := N.cone
  pou := N.pou

theorem thm {M e : ℝ} (hM : 0 < M) (e2 : e < 2) (H : Good M e) : ∀ c > 0, c ≤ 1 → ∃ C > 0,
    ∀ (θ : ℝ) (K : E2 → E3) (Λ : Set E2) (N : Net c θ K Λ) (l ρ h : ℝ), N.Reg e l → 0 ≤ l → 0 ≤ ρ → 0 < h → h ≤ 1 →
      ∃ U : E2 → E3, WIso U ∧ (∀ x, (∀ w, N.b w x ≤ 0) → U x = K x) ∧ (∀ᵐ x, ‖fderiv ℝ U x - Jm.toContinuousLinearMap‖ ≤ C * θ) ∧
        Eo h U (box l ρ) ≤ ENNReal.ofReal (C * (1 + ρ^2) * θ^2 * l * h^e) := by
  obtain ⟨γ, g0, g1, H⟩ := fine hM e2 H
  intro c hc hc1
  have ic : 0 < c⁻¹ := by positivity
  have i1 : 1 ≤ c⁻¹ := (one_le_inv₀ hc).2 hc1
  obtain ⟨τ, τ0, hτ⟩ := thin_ex (r := c^2/32) hc (by positivity)
  obtain ⟨C0, hC0, δ, hδ, h0, h00, h01, sm, H⟩ := H c hc (c^2/32) (by positivity) c⁻¹ ic (min τ (c^4/256)) (lt_min τ0 (by positivity))
  set ξ := min h0 (c^2/128) with hξ
  have ξ0 : 0 < ξ := lt_min h00 (by positivity)
  have ξ1 : 4 * c⁻¹ * c⁻¹ * ξ ≤ 1/32 := by
    calc _ ≤ 4 * c⁻¹ * c⁻¹ * (c^2/128) := by gcongr; exact min_le_right _ _
      _ = _ := by field_simp; norm_num
  set C3 := 2 * ((C0 + 12 * c⁻¹ * c⁻¹ * c⁻¹) * c⁻¹) * (c⁻¹ * (2 + ξ⁻¹)) + c⁻¹ * (1 + 2 * (c⁻¹ * (2 + ξ⁻¹))) with hC3
  refine ⟨C0 * c⁻¹^3 + 4 * C3^2 + ((C0 + 12 * c⁻¹ * c⁻¹ * c⁻¹) * c⁻¹ * c⁻¹ + c⁻¹), by positivity, fun θ K Λ N l ρ h Q hl hρ hh hh1 => ?_⟩
  -- widths
  let f : ℝ → ℝ := fw γ h0 h
  have fp : ∀ w, 0 < f (N.A w).t := fun w => fw_pos h00 hh (N.A w).t0
  let k : ∀ w, (N.T w).V → ℝ := fun w v => by classical exact if (N.T w).real v then min 1 (f (N.A (N.nb w v)).t / f (N.A w).t) else 1
  have kr : ∀ w v, (N.T w).real v → k w v = min 1 (f (N.A (N.nb w v)).t / f (N.A w).t) := fun w v hv => ite_eq_left hv
  have hk : ∀ w v, c ≤ k w v ∧ k w v ≤ 1 := fun w v => by
    by_cases hv : (N.T w).real v
    · rw [kr w v hv]
      refine ⟨le_min hc1 ?_, min_le_left _ _⟩
      rw [le_div_iff₀ (fp w)]
      refine fw_mono g0 g1.le h00 hh (N.A w).t0 (N.A _).t0 hc hc1 ?_
      have := N.ratio w v hv
      rwa [inv_mul_eq_div, le_div_iff₀ hc, mul_comm] at this
    · have : k w v = 1 := ite_eq_right hv
      rw [this]; exact ⟨hc1, le_rfl⟩
  have hl' : ∀ w, (N.T w).Cls c (N.θ' w) (N.l' w) ∨ (∀ v v', (N.T w).real v → (N.T w).real v' → k w v = k w v') := fun w => by
    rcases Q.kind w with a | ⟨-, a⟩
    · exact Or.inl a
    · right
      have one : ∀ v, (N.T w).real v → k w v = 1 := fun v hv => by
        rw [kr w v hv]; refine min_eq_left ?_
        rw [one_le_div (fp w)]
        have := fw_mono (c := 1) g0 g1.le h00 hh (N.A w).t0 (N.A (N.nb w v)).t0 one_pos le_rfl (by rw [one_mul]; exact a v hv)
        rwa [one_mul] at this
      intro v v' hv hv'; rw [one v hv, one v' hv']
  let N' : Net c θ K Λ := N.wk k hk hl'
  have Q' : N'.Reg e l := by
    refine ⟨Q.θ0, Q.t_le, Q.θ_le, fun w => ?_, Q.Kw, Q.Kg, Q.Λc, Q.Λ0, Q.fin, Q.acc, Q.acc1, Q.grow, Q.grad, Q.smooth, Q.sum⟩
    rcases Q.kind w with a | ⟨a, b⟩
    · exact Or.inl (a.wk (hk w))
    · refine Or.inr ⟨a.wk ?_, b⟩
      rcases hl' w with d | d
      · -- both kinds: the widths are equal by the second property
        intro v v' hv hv'
        have one : ∀ v, (N.T w).real v → k w v = 1 := fun v hv => by
          rw [kr w v hv]; refine min_eq_left ?_
          rw [one_le_div (fp w)]
          have := fw_mono (c := 1) g0 g1.le h00 hh (N.A w).t0 (N.A (N.nb w v)).t0 one_pos le_rfl (by rw [one_mul]; exact b v hv)
          rwa [one_mul] at this
        rw [one v hv, one v' hv']
      · exact d
  -- the pieces
  let hw : N.W → ℝ := fun w => min (h/(N.A w).t) h0
  have hw0 : ∀ w, 0 < hw w := fun w => lt_min (div_pos hh (N.A w).t0) h00
  have hw1 : ∀ w, hw w ≤ h0 := fun w => min_le_right _ _
  have pieces : ∀ w, ∃ U : E2 → E3, WIso U ∧ (N'.cb w).val.Out M (δ * hw w ^ γ) (c^2/32) U ∧
      (∀ᵐ x, ‖fderiv ℝ U x - Jm.toContinuousLinearMap‖ ≤ C0 * N'.θ' w) ∧ Eo (hw w) U (box (N'.l' w) c⁻¹) ≤ ENNReal.ofReal (C0 * N'.θ' w^2 * N'.l' w * hw w ^ e) := fun w =>
    H (N'.θ' w) (N'.l' w) (N'.T w) (N'.cb w) (N'.kind w) (hw w) (hw0 w) (hw1 w)
  choose U U1 U2 U3 U4 using pieces
  have W1 : ∀ w, 36 * M * (δ * hw w ^ γ) ≤ min τ (c^4/256) := fun w => by
    refine le_trans ?_ sm
    have := rpow_le_rpow (hw0 w).le (hw1 w) g0
    gcongr
  have R : N'.Rpl M (c^2/32) (fun w => δ * hw w ^ γ) U := by
    refine ⟨hc, hM, fun w => mul_nonneg hδ (rpow_nonneg (hw0 w).le _), fun w => ?_, U2, fun w v hv => ?_⟩
    · have W0 : 0 ≤ 36 * M * (δ * hw w ^ γ) := by have := rpow_nonneg (hw0 w).le γ; positivity
      have a := (W1 w).trans (min_le_right _ _)
      have c4 : c^4 ≤ c^3 := pow_le_pow_of_le_one hc.le hc1 (by norm_num)
      have a1 : 4 * c⁻¹ * c⁻¹ * c⁻¹ * (36 * M * (δ * hw w ^ γ)) ≤ c/64 := by
        calc _ ≤ 4 * c⁻¹ * c⁻¹ * c⁻¹ * (c^4/256) := by gcongr
          _ = _ := by field_simp; norm_num
      refine ⟨hτ _ W0 ((W1 w).trans (min_le_left _ _)), by linarith, by linarith, ?_, le_of_eq (by field_simp; norm_num), by positivity⟩
      have a2 : 4 * c⁻¹ * c⁻¹ * (36 * M * (δ * hw w ^ γ)) * 1 ≤ 4 * c⁻¹ * c⁻¹ * (36 * M * (δ * hw w ^ γ)) * c⁻¹ := by gcongr
      linarith
    · show (N.A w).t * (δ * hw w ^ γ * k w v) = (N.A (N.nb w v)).t * (δ * hw (N.nb w v) ^ γ * k (N.nb w v) (N.bk w v))
      rw [kr w v hv, kr _ _ (N.bk_real w v hv), N.nb_bk w hv]
      have f1 : ∀ w, (N.A w).t * hw w ^ γ = f (N.A w).t := fun w => rfl
      have g : ∀ a b : ℝ, 0 < a → 0 < b → a * min 1 (b/a) = b * min 1 (a/b) := fun a b ha hb => by
        rw [mul_min_of_nonneg _ _ ha.le, mul_min_of_nonneg _ _ hb.le, mul_one, mul_one, mul_div_cancel₀ _ ha.ne', mul_div_cancel₀ _ hb.ne', min_comm]
      have := g _ _ (fp w) (fp (N.nb w v))
      have f2 := f1 w
      have f3 := f1 (N.nb w v)
      linear_combination δ * this + δ * min 1 (f (N.A (N.nb w v)).t / f (N.A w).t) * f2 - δ * min 1 (f (N.A w).t / f (N.A (N.nb w v)).t) * f3
  refine ⟨N'.new U, R.new_wiso Q' U1, fun x hx => R.new2 fun w => (hx w).trans (by norm_num), ?_, ?_⟩
  · filter_upwards [R.new_grad Q' U3 hC0.le, Q.Kg] with x h1 h2
    have t0 := Q.θ0
    have a0 : 0 ≤ C0 * c⁻¹^3 + 4 * C3^2 := by positivity
    have a1 : 0 ≤ (C0 + 12 * c⁻¹ * c⁻¹ * c⁻¹) * c⁻¹ * c⁻¹ := by positivity
    rcases h1 with h1 | ⟨w, -, h1⟩
    · rw [h1]; refine h2.trans ?_; gcongr; linarith
    · rw [← sub_add_sub_cancel _ (fderiv ℝ K x)]
      refine (norm_add_le _ _).trans ((add_le_add h1 h2).trans ?_)
      have a2 : (C0 + 12 * c⁻¹ * c⁻¹ * c⁻¹) * c⁻¹ * θ * (N.A w).t ≤ (C0 + 12 * c⁻¹ * c⁻¹ * c⁻¹) * c⁻¹ * θ * c⁻¹ := by
        have := Q.t_le w; gcongr
      have a3 : 0 ≤ (C0 * c⁻¹^3 + 4 * C3^2) * θ := by positivity
      change (C0 + 12 * c⁻¹ * c⁻¹ * c⁻¹) * c⁻¹ * θ * (N.A w).t + _ ≤ _
      linarith
  · refine (R.new_energy U1 Q' hC0.le U3 hh hh1 e2.le hl hρ ξ0 ξ1 fun w hwξ => ?_).trans (ENNReal.ofReal_le_ofReal ?_)
    · have : hw w = h/(N.A w).t := min_eq_left (by
        rw [div_le_iff₀ (N.A w).t0]
        exact hwξ.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (N.A w).t0.le))
      have := U4 w
      rwa [‹hw w = _›] at this
    · have a1 : 0 ≤ (C0 + 12 * c⁻¹ * c⁻¹ * c⁻¹) * c⁻¹ * c⁻¹ + c⁻¹ := by positivity
      have a2 : 0 ≤ C0 * c⁻¹^3 := by positivity
      have p1 : 0 < h^e := rpow_pos_of_pos hh _
      have a3 : C0 * c⁻¹^3 * (1 + ρ^2) + 4 * ρ^2 * C3^2 ≤ (C0 * c⁻¹^3 + 4 * C3^2 + ((C0 + 12 * c⁻¹ * c⁻¹ * c⁻¹) * c⁻¹ * c⁻¹ + c⁻¹)) * (1 + ρ^2) := by
        have := sq_nonneg ρ; have := sq_nonneg C3
        have : 0 ≤ C0 * c⁻¹^3 * ρ^2 := by positivity
        have : 0 ≤ ((C0 + 12 * c⁻¹ * c⁻¹ * c⁻¹) * c⁻¹ * c⁻¹ + c⁻¹) * (1 + ρ^2) := by positivity
        linarith
      gcongr
end Net
end Crumple
#print axioms Crumple.Net.thm
