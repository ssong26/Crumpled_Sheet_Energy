import Crumple2.TriE
import Crumple2.Net3
import Crumple2.Vd
/-! # Hat functions are the barycentric coordinates; the net of a family of vertices -/
open Real Set Filter Topology MeasureTheory
open scoped InnerProductSpace
noncomputable section
namespace Crumple
open Crumple.Star
lemma Star.Val.gau_smul {S : Star} {θ l : ℝ} (h : S.Val θ l) {s : ℝ} (s0 : 0 ≤ s) (x : E2) : h.gau (s • x) = s * h.gau x := by
  obtain ⟨v, α, a, β, b, e⟩ := h.cov x
  have e' : s • x = (s*α) • ph l (S.P v) + (s*β) • ph l (S.P (S.nx v)) := by rw [e]; module
  rw [h.gau_eq (v := v) ⟨α, a, β, b, e⟩, h.gau_eq (v := v) ⟨s*α, mul_nonneg s0 a, s*β, mul_nonneg s0 b, e'⟩, lg_of h e, lg_of h e']; ring
lemma Star.Val.gau_nn {S : Star} {θ l : ℝ} (h : S.Val θ l) (x : E2) : 0 ≤ h.gau x := by
  obtain ⟨v, α, a, β, b, e⟩ := h.cov x
  rw [h.gau_eq (v := v) ⟨α, a, β, b, e⟩, lg_of h e]; linarith
section
variable {K : E2 → E3} {T : E2 → E2 → E2 → Prop} {w : E2}
lemma bc3_at (x y z n : E2) (α β γ : ℝ) : bc3 x y z α β γ n = (if x = n then α else 0) + (if y = n then β else 0) + (if z = n then γ else 0) := by
  classical
  unfold bc3; simp only [add_apply, Finsupp.single_apply, eq_comm]
lemma VxE.z_smul (X : VxE K T w) (s : ℝ) (p : E2) : X.A.z (w + s • (p - w)) = s • X.A.z p := by
  have := X.aw; unfold Sim.z; rw [this, add_sub_cancel_left, map_smul, smul_comm]
/-- the hat function at a named vertex is the coordinate -/
theorem VxE.hat (G : TgE K T) (X : VxE K T w) (h : X.S.Val X.θ X.l) {x y z p : E2} (t : T x y z) {α β γ : ℝ} (a : 0 ≤ α) (b : 0 ≤ β) (c : 0 ≤ γ) (s : α + β + γ = 1)
    (e : p = α • x + β • y + γ • z) : max 0 (1 - h.gau (X.A.z p)) = bc3 x y z α β γ w := by
  set V := X.vx G
  have rep : ∀ q, h.gau (X.A.z q) ≤ 1 → ∀ {α' β' γ' : ℝ}, 0 ≤ α' → 0 ≤ β' → 0 ≤ γ' → α' + β' + γ' = 1 → q = α' • x + β' • y + γ' • z → bc3 x y z α' β' γ' w = 1 - h.gau (X.A.z q) := by
    intro q hq α' β' γ' a' b' c' s' e'
    obtain ⟨v, α1, a1, β1, b1, ab, g, -, e1⟩ := V.rep (h := h) hq
    have k := G.coh t (X.tri v) α' β' γ' (1-α1-β1) α1 β1 a' b' c' s' (by linarith) a1 b1 (by ring) (by rw [← e', e1]; rfl)
    have n1 : X.q v ≠ w := V.qn v
    have n2 : X.q (X.S.nx v) ≠ w := V.qn (X.S.nx v)
    have g' : h.gau (X.A.z q) = α1 + β1 := g
    rw [k, g']; refine (bc3_at w (X.q v) (X.q (X.S.nx v)) w _ _ _).trans ?_
    rw [if_pos rfl, if_neg n1, if_neg n2]; ring
  by_cases q : h.gau (X.A.z p) ≤ 1
  · rw [max_eq_right (by linarith), rep p q a b c s e]
  · push Not at q
    rw [max_eq_left (by linarith)]
    have f0 : 0 ≤ bc3 x y z α β γ w := by rw [bc3_at]; split_ifs <;> linarith
    by_contra ne
    have fp : 0 < bc3 x y z α β γ w := lt_of_le_of_ne f0 ne
    set s1 := (h.gau (X.A.z p))⁻¹ with hs
    have s0 : 0 < s1 := by positivity
    have s2 : s1 ≤ 1 := inv_le_one_of_one_le₀ q.le
    have es : s1 * h.gau (X.A.z p) = 1 := inv_mul_cancel₀ (by linarith)
    have g1 : h.gau (X.A.z (w + s1 • (p - w))) = 1 := by rw [X.z_smul, h.gau_smul s0.le, es]
    have mem : x = w ∨ y = w ∨ z = w := by
      by_contra n; push Not at n
      rw [bc3_at, if_neg n.1, if_neg n.2.1, if_neg n.2.2] at fp; simp at fp
    have n1 := mul_nonneg s0.le a; have n2 := mul_nonneg s0.le b; have n3 := mul_nonneg s0.le c
    have ss : s1*α + s1*β + s1*γ = s1 := by rw [← mul_add, ← mul_add, s, mul_one]
    have key : ∀ {a1 b1 c1 : ℝ}, 0 ≤ a1 → 0 ≤ b1 → 0 ≤ c1 → a1 + b1 + c1 = 1 - s1 → a1 • x + b1 • y + c1 • z = (1-s1) • w → bc3 x y z a1 b1 c1 w = 1 - s1 → False := by
      intro a1 b1 c1 ha hb hc hs1 e1 f1
      have r := rep (w + s1 • (p - w)) g1.le (α' := a1 + s1*α) (β' := b1 + s1*β) (γ' := c1 + s1*γ) (by linarith) (by linarith) (by linarith) (by linarith)
        (by rw [show w + s1 • (p - w) = (1-s1) • w + s1 • p by module, ← e1, e]; module)
      have : bc3 x y z (a1 + s1*α) (b1 + s1*β) (c1 + s1*γ) w = bc3 x y z a1 b1 c1 w + s1 * bc3 x y z α β γ w := by
        rw [bc3_at, bc3_at, bc3_at]; split_ifs <;> ring
      rw [this, g1, f1] at r
      have := mul_pos s0 fp; linarith
    have h1 : 0 ≤ 1 - s1 := by linarith
    rcases mem with rfl | rfl | rfl
    · by_cases y1 : y = x
      · by_cases z1 : z = x
        · exact key (a1 := 1-s1) h1 le_rfl le_rfl (by ring) (by module) (by rw [bc3_at, if_pos rfl]; simp)
        · exact key (a1 := 1-s1) h1 le_rfl le_rfl (by ring) (by module) (by rw [bc3_at, if_pos rfl]; simp)
      · exact key (a1 := 1-s1) h1 le_rfl le_rfl (by ring) (by module) (by rw [bc3_at, if_pos rfl]; simp)
    · exact key (b1 := 1-s1) le_rfl h1 le_rfl (by ring) (by module) (by rw [bc3_at, if_pos rfl]; simp)
    · exact key (c1 := 1-s1) le_rfl le_rfl h1 (by ring) (by module) (by rw [bc3_at, if_pos rfl]; simp)
end
/-! ## constants -/
namespace Star
variable {S : Star} {θ l c c' : ℝ}
lemma CB.mono (H : S.CB c θ l) (h0 : 0 < c') (h : c' ≤ c) : S.CB c' θ l where
  val := H.val
  θ1 := H.θ1
  l1 := H.l1
  card := H.card.trans (inv_anti₀ h0 h)
  bd v := by
    have i := inv_anti₀ h0 h
    obtain ⟨a, b, d, e, f⟩ := H.bd v; exact ⟨a.trans i, b.trans i, d.trans i, e.trans i, f.trans i⟩
  κ0 v := ⟨h.trans (H.κ0 v).1, (H.κ0 v).2⟩
  ar v := h.trans (H.ar v)
  a0 v r := h.trans (H.a0 v r)
  fold v r := ⟨(mul_le_mul_of_nonneg_right h H.val.θ0.le).trans (H.fold v r).1, (H.fold v r).2.trans (by linarith)⟩
  flat := H.flat
lemma Cls.mono (H : S.Cls c θ l) (h0 : 0 < c') (h : c' ≤ c) : S.Cls c' θ l where
  toCB := H.toCB.mono h0 h
  ex := H.ex
  hem := by
    have i := inv_anti₀ h0 h
    obtain ⟨C, a, b, d, e, f, k⟩ := H.hem
    exact ⟨C, a, b, d.trans i, e.trans i, f.trans i, fun v => h.trans (k v)⟩
end Star
def VdL.mono {Ln Ln' : Prop} {c c' : ℝ} {K : E2 → E3} {T : E2 → E2 → E2 → Prop} {Ed : E2 → E2 → Prop} {w : E2} {t θ l : ℝ} (V : VdL Ln c K T Ed w t θ l) (h0 : 0 < c') (h : c' ≤ c) (hL : Ln → Ln') :
    VdL Ln' c' K T Ed w t θ l where
  X := V.X
  or := V.or
  ht := V.ht
  hθ := V.hθ
  hl := V.hl
  cb := V.cb.mono h0 h
  kind := V.kind.imp (fun k => k.mono h0 h) fun k => ⟨k.1, hL k.2⟩
  e1 := V.e1
  e2 := V.e2
/-! ## the net -/
section net
variable {c θ : ℝ} {K : E2 → E3} {T : E2 → E2 → E2 → Prop} {Ed : E2 → E2 → Prop} (G : TgE K T) (Λ : Set E2)
/-- the ends of the edges -/
abbrev Nd (Ed : E2 → E2 → Prop) : Type := {x : E2 // ∃ y, Ed x y}
variable {t θ' l' : Nd Ed → ℝ} {Ln : Nd Ed → Prop} (V : ∀ w : Nd Ed, VdL (Ln w) c K T Ed w (t w) (θ' w) (l' w))
open Classical in
/-- neighbour along a real edge -/
def nbE (sy : ∀ x y, Ed x y → Ed y x) (w : Nd Ed) (v : (V w).X.S.V) : Nd Ed := if h : (V w).X.S.real v then ⟨(V w).X.q v, w, sy _ _ ((V w).e1 v h)⟩ else w
lemma nbE_eq (sy : ∀ x y, Ed x y → Ed y x) (w : Nd Ed) (v : (V w).X.S.V) (h : (V w).X.S.real v) : ((nbE V sy w v : Nd Ed) : E2) = (V w).X.q v := by
  unfold nbE; rw [dif_pos h]
lemma bkE (sy : ∀ x y, Ed x y → Ed y x) (w : Nd Ed) (v : (V w).X.S.V) : ∃ u : (V (nbE V sy w v)).X.S.V, (V w).X.S.real v → (V (nbE V sy w v)).X.S.real u ∧ (V (nbE V sy w v)).X.q u = w := by
  by_cases h : (V w).X.S.real v
  · obtain ⟨u, h1, h2⟩ := (V (nbE V sy w v)).e2 w (by rw [nbE_eq V sy w v h]; exact sy _ _ ((V w).e1 v h))
    exact ⟨u, fun _ => ⟨h1, h2⟩⟩
  · exact ⟨(V (nbE V sy w v)).X.ne.some, fun k => absurd k h⟩
/-- the net of a family of vertices -/
def netE (cW : Countable (Nd Ed)) (sy : ∀ x y, Ed x y → Ed y x) (ra : ∀ x y : Nd Ed, Ed x y → t x ≤ c⁻¹ * t y) : Net c θ K Λ :=
  Tg.net (W := Nd Ed) (cW := cW) G.tg c θ Λ (fun w => (w : E2)) Subtype.val_injective (fun w => (V w).X.vx G) (fun w => (V w).cb)
    (fun w => (V w).kind.imp id fun k => k.1) (fun w => (V w).or) (nbE V sy) (fun w v => (bkE V sy w v).choose)
    (fun w v h => nbE_eq V sy w v h) (fun w v h => ((bkE V sy w v).choose_spec h).1) (fun w v h => ((bkE V sy w v).choose_spec h).2)
    (fun w v h => by
      show (V w).X.A.t ≤ c⁻¹ * (V (nbE V sy w v)).X.A.t
      rw [(V w).ht, (V _).ht]; exact ra _ _ (by rw [nbE_eq V sy w v h]; exact (V w).e1 v h))
variable (cW : Countable (Nd Ed)) (sy : ∀ x y, Ed x y → Ed y x) (ra : ∀ x y : Nd Ed, Ed x y → t x ≤ c⁻¹ * t y)
lemma netE_b (w : Nd Ed) (x : E2) : (netE (θ := θ) G Λ V cW sy ra).b w x = 1 - (V w).cb.val.gau ((V w).X.A.z x) := rfl
/-- hats are coordinates -/
lemma netE_hat (w : Nd Ed) {x y z p : E2} (tr : T x y z) {α β γ : ℝ} (a : 0 ≤ α) (b : 0 ≤ β) (c0 : 0 ≤ γ) (s : α + β + γ = 1) (e : p = α • x + β • y + γ • z) :
    max 0 ((netE (θ := θ) G Λ V cW sy ra).b w p) = bc3 x y z α β γ w := (V w).X.hat G _ tr a b c0 s e
end net
end Crumple
