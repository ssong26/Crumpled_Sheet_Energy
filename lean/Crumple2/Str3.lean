import Crumple2.Str2
/-! # The strip: three bends with the common cell angle -/
open Real Set Filter Topology MeasureTheory
noncomputable section
namespace Crumple
open Casc Prof

/-- size, position, sense and starting angle of the bends -/
def Nk (M : ℕ) (k : Fin 3) : ℕ := ![M, 6*M, M] k
def Yk (M : ℕ) (φ : ℝ) (k : Fin 3) : ℝ := ![-WW M φ, -(6*M), 6*M + dd M φ] k
def sk (k : Fin 3) : Bool := ![true, false, true] k
def pk (φ : ℝ) (k : Fin 3) : ℝ := ![φ/2, 3*φ/4, -(3*φ/4)] k
/-- the placement of a bend -/
def SB (M : ℕ) (φ : ℝ) (k : Fin 3) : Sim := ⟨1, one_pos, LinearIsometryEquiv.refl ℝ E2, pt 0 (Yk M φ k), Gs (sk k) (pk φ k), !₂[0, gx M φ (Yk M φ k), gz M φ (Yk M φ k)]⟩
lemma SB_z (M φ k) (x : E2) : (SB M φ k).z x = pt (x 0) (x 1 - Yk M φ k) := by
  show (1:ℝ)⁻¹ • (x - pt 0 _) = _; ext i; fin_cases i <;> simp [pt]
lemma SB_act (M φ k) (U : E2 → E3) (x : E2) : (SB M φ k).act U x = !₂[0, gx M φ (Yk M φ k), gz M φ (Yk M φ k)] + Gs (sk k) (pk φ k) (U (pt (x 0) (x 1 - Yk M φ k))) := by
  unfold Sim.act; rw [SB_z]; show _ + (1:ℝ) • _ = _; rw [one_smul]; rfl
lemma SB_dist (M φ k) (U : E2 → E3) (x y : E2) : ‖(SB M φ k).act U x - (SB M φ k).act U y‖ = ‖U (pt (x 0) (x 1 - Yk M φ k)) - U (pt (y 0) (y 1 - Yk M φ k))‖ := by
  rw [SB_act, SB_act, add_sub_add_left_eq_sub, ← map_sub, LinearIsometryEquiv.norm_map]
/-- the parameters of a strip -/
structure SP (c : ℝ) (M : ℕ) (φ l : ℝ) (S : Cas (φ/(8*M)) ((φ/(8*M))^2/l^2)) : Prop where
  M23 : 23 ≤ M
  φ0 : 0 < φ
  φ1 : φ < π
  bd : BD c (φ/(8*M)) l S
namespace SP
variable {c : ℝ} {M : ℕ} {φ l : ℝ} {S : Cas (φ/(8*M)) ((φ/(8*M))^2/l^2)} (P : SP c M φ l S)
include P
lemma M0 : (23:ℝ) ≤ M := by exact_mod_cast P.M23
lemma d6 : 6 < dd M φ := by have := dd_ge (M := M) (by positivity) P.φ0 P.φ1; linarith [P.M0]
lemma N0 (k) : 0 < Nk M k := by have := P.M23; fin_cases k <;> simp [Nk] <;> omega
lemma l0 : 0 < l := by linarith [P.bd.l1]
/-- the profile near a bend -/
lemma psi_k (k : Fin 3) {y : ℝ} (h : y ∈ Icc (Yk M φ k - 3) (Yk M φ k + 2 * Nk M k + 3)) :
    Prof.psi M φ y = pk φ k + bsg (sk k) * (φ/(8*M) * max 0 (min (2*(Nk M k : ℝ)) (y - Yk M φ k))) := by
  have m := P.M0; have d := P.d6; have M1 : (0:ℝ) < M := by linarith
  fin_cases k
  · simp only [Nk, Yk, sk, pk, bsg, WW, Matrix.cons_val_zero, Fin.zero_eta, if_true] at h ⊢
    rw [psi_a (y := y) M1 (by linarith) (by linarith [h.2])]; unfold WW; ring_nf
  · simp only [Nk, Yk, sk, pk, bsg, Matrix.cons_val_one, Matrix.cons_val_zero, Fin.mk_one] at h ⊢
    push_cast at h ⊢
    rw [psi_b M1 (by linarith [h.1]) (by linarith [h.2])]; simp; ring_nf
  · simp only [Nk, Yk, sk, pk, bsg, Matrix.cons_val, Fin.reduceFinMk, if_true] at h ⊢
    rw [psi_c (y := y) M1 (by linarith) (by linarith [h.1])]; ring_nf
lemma PF_act (k : Fin 3) {x : E2} (h : x 1 ∈ Icc (Yk M φ k - 3) (Yk M φ k + 2 * Nk M k + 3)) :
    PF M φ x = (SB M φ k).act (fun z => !₂[z 0, (cvB (Nk M k) (φ/(8*M)) (z 1)).1, (cvB (Nk M k) (φ/(8*M)) (z 1)).2]) x := by
  obtain ⟨a, b⟩ := pieceB (σ := sk k) P.bd.b0 (Nat.cast_nonneg (Nk M k)) (by linarith) (by linarith) (fun y hy => P.psi_k k hy) h
  rw [SB_act, Gs_apply]; unfold PF; rw [a, b]
  ext i; fin_cases i <;> simp [pt] <;> ring
/-- bands and gaps -/
def _root_.Crumple.Bd (M : ℕ) (φ : ℝ) (k : Fin 3) : Set E2 := {x | x 1 ∈ Icc (Yk M φ k - 3) (Yk M φ k + 2 * Nk M k + 3)}
def _root_.Crumple.Gp (M : ℕ) (φ : ℝ) : Set E2 := {x | ∀ k, x 1 ≤ Yk M φ k - 3 ∨ Yk M φ k + 2 * Nk M k + 3 ≤ x 1}
lemma band_uniq {k k' : Fin 3} {x : E2} (h : x ∈ Bd M φ k) (h' : x ∈ Bd M φ k') : k = k' := by
  have m := P.M0; have d := P.d6
  obtain ⟨h1, h2⟩ := h; obtain ⟨h3, h4⟩ := h'
  fin_cases k <;> fin_cases k' <;> first | rfl | (exfalso; simp [Nk, Yk, WW] at h1 h2 h3 h4; linarith)
open Classical in
/-- the strip -/
def _root_.Crumple.KZ (M : ℕ) (φ l : ℝ) (S : Cas (φ/(8*M)) ((φ/(8*M))^2/l^2)) (x : E2) : E3 :=
  if h : ∃ k, x ∈ Bd M φ k then (SB M φ h.choose).act (S.KB (Nk M h.choose)) x else PF M φ x
lemma KS_band {k : Fin 3} {x : E2} (h : x ∈ Bd M φ k) : KZ M φ l S x = (SB M φ k).act (S.KB (Nk M k)) x := by
  have h' : ∃ k, x ∈ Bd M φ k := ⟨k, h⟩
  unfold KZ; rw [dite_eq_left h', P.band_uniq h'.choose_spec h]
/-- the bend at the ends of its band -/
lemma act_end {k : Fin 3} {x : E2} (h0 : l/8 ≤ x 0) (h : x 1 = Yk M φ k - 3 ∨ x 1 = Yk M φ k + 2 * Nk M k + 3) : (SB M φ k).act (S.KB (Nk M k)) x = PF M φ x := by
  rw [P.PF_act k (by rcases h with h | h <;> rw [h] <;> constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (Nk M k)]), SB_act, SB_act]
  congr 2
  rcases h with h | h
  · rw [S.KB_plate P.bd (x := pt (x 0) (x 1 - Yk M φ k)) h0 (by show x 1 - _ = _; rw [h]; ring)]
    show _ = !₂[x 0, (cvB _ _ (x 1 - Yk M φ k)).1, (cvB _ _ (x 1 - Yk M φ k)).2]
    rw [h, show Yk M φ k - 3 - Yk M φ k = -3 by ring]; unfold cvB arc
    rw [ite_eq_left (by linarith [Nat.cast_nonneg (α := ℝ) (Nk M k)]), ite_eq_left (by norm_num)]; rfl
  · rw [S.KB_plate' P.bd (P.N0 k) (x := pt (x 0) (x 1 - Yk M φ k)) h0 (by show x 1 - _ = _; rw [h]; ring)]
lemma KS_gap {x : E2} (h0 : l/8 ≤ x 0) (h : x ∈ Gp M φ) : KZ M φ l S x = PF M φ x := by
  by_cases h' : ∃ k, x ∈ Bd M φ k
  · obtain ⟨k, hk⟩ := h'
    rw [P.KS_band hk]
    refine P.act_end h0 ?_
    rcases h k with a | a
    · exact .inl (le_antisymm a hk.1)
    · exact .inr (le_antisymm hk.2 a)
  · unfold KZ; rw [dite_eq_right h']
lemma KS_far {x : E2} (h : l * (69/32) ≤ x 0) : KZ M φ l S x = PF M φ x := by
  by_cases h' : ∃ k, x ∈ Bd M φ k
  · obtain ⟨k, hk⟩ := h'
    rw [P.KS_band hk, P.PF_act k hk, SB_act, SB_act, S.KB_far P.bd (P.N0 k) (x := pt (x 0) (x 1 - Yk M φ k)) h]
  · unfold KZ; rw [dite_eq_right h']
theorem KS_lip {x y : E2} (hx : l/8 ≤ x 0) (hy : l/8 ≤ y 0) : ‖KZ M φ l S x - KZ M φ l S y‖ ≤ ‖x - y‖ := by
  have l0 := P.l0
  let q : E2 → E2 := fun x => pt (max (l/8) (x 0)) (x 1)
  have q1 : ∀ x y, ‖q x - q y‖ ≤ ‖x - y‖ := fun x y => by
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    rw [nsq2, nsq2]
    have : |max (l/8) (x 0) - max (l/8) (y 0)| ≤ |x 0 - y 0| := by
      have := abs_max_sub_max_le_abs (x 0) (y 0) (l/8); rwa [max_comm (x 0), max_comm (y 0)] at this
    have := sq_le_sq.2 this
    show (max (l/8) (x 0) - max (l/8) (y 0))^2 + (x 1 - y 1)^2 ≤ _
    simp only [PiLp.sub_apply]; linarith
  have qe : ∀ x : E2, l/8 ≤ x 0 → q x = x := fun x h => by show pt _ _ = _; rw [max_eq_right h]; exact pt_eta x
  have qc : Continuous q := (LipschitzWith.of_dist_le_mul (K := 1) fun x y => by rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul]; exact q1 x y).continuous
  let C : Option (Fin 3) → Set E2 := fun o => o.elim (Gp M φ) (Bd M φ)
  have key := lip_cover (C := C) (fun o => by
      rcases o with _ | k
      · have : Gp M φ = ⋂ k, {x : E2 | x 1 ≤ Yk M φ k - 3} ∪ {x | Yk M φ k + 2 * Nk M k + 3 ≤ x 1} := by ext; simp [Gp]
        show IsClosed (Gp M φ)
        rw [this]; exact isClosed_iInter fun k => (isClosed_le (by fun_prop) continuous_const).union (isClosed_le continuous_const (by fun_prop))
      · exact isClosed_Icc.preimage (f := fun x : E2 => x 1) (by fun_prop))
    (fun x => by
      by_cases h : ∃ k, x ∈ Bd M φ k
      · obtain ⟨k, hk⟩ := h; exact ⟨some k, hk⟩
      · refine ⟨none, fun k => ?_⟩
        by_contra c; push Not at c
        exact h ⟨k, c.1.le, c.2.le⟩)
    (K := fun x => KZ M φ l S (q x)) (fun o x hx y hy => by
      have hx0 : l/8 ≤ (q x) 0 := le_max_left _ _
      have hy0 : l/8 ≤ (q y) 0 := le_max_left _ _
      refine le_trans ?_ (q1 x y)
      rcases o with _ | k
      · beta_reduce
        rw [P.KS_gap hx0 (show q x ∈ Gp M φ from hx), P.KS_gap hy0 (show q y ∈ Gp M φ from hy)]; exact PF_lip _ _ _ _
      · have hx' : q x ∈ Bd M φ k := hx
        have hy' : q y ∈ Bd M φ k := hy
        beta_reduce
        rw [P.KS_band hx', P.KS_band hy', SB_dist]
        refine (S.KB_lip P.bd (P.N0 k) (x := pt ((q x) 0) ((q x) 1 - Yk M φ k)) (y := pt ((q y) 0) ((q y) 1 - Yk M φ k)) hx0 ?_ ?_ hy0 ?_ ?_).trans (le_of_eq ?_)
        · show -3 ≤ (q x) 1 - Yk M φ k; linarith [hx'.1]
        · show (q x) 1 - Yk M φ k ≤ _; linarith [hx'.2]
        · show -3 ≤ (q y) 1 - Yk M φ k; linarith [hy'.1]
        · show (q y) 1 - Yk M φ k ≤ _; linarith [hy'.2]
        · congr 1; ext i; fin_cases i <;> simp [pt]) x y
  beta_reduce at key
  rwa [qe x hx, qe y hy] at key
end SP
end Crumple
