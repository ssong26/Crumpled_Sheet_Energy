import Crumple2.RegK
/-! # The surface is nearly horizontal -/
open Real Set Filter Topology MeasureTheory
open scoped InnerProductSpace
noncomputable section
namespace Crumple
open Crumple Crumple.Star Casc RL
lemma bv {x a b : E2} (n1 : x ≠ a) (n2 : a ≠ b) (n3 : x ≠ b) : bc3 x a b (2/3) (1/6) (1/6) x = 2/3 ∧ ∀ u, bc3 x a b (2/3) (1/6) (1/6) u ≠ 1/3 := by
  classical
  simp only [bc3, Finsupp.add_apply, Finsupp.single_apply]
  refine ⟨by simp [n1, n3], fun u => ?_⟩
  by_cases a1 : u = x
  · subst a1; simp [n1, n3]; norm_num
  · by_cases a2 : u = a
    · subst a2; simp [n1.symm, n2]
    · simp only [if_neg a1, if_neg a2]; split_ifs <;> norm_num
namespace Sys
variable {S : Star} {Y : Sys S} {θ l : ℝ} {M : ℕ} {c₀ c B lam : ℝ} {hS : S.Cls c θ l} {K : E2 → E3} {A F : Y.J → AI} {E : S.V → E2 → E2 → Prop}
namespace Su
variable {H : Y.Ok M c₀ c B lam θ l hS} {S0 : ∀ v, Cas (Y.φ v/(8*M)) ((Y.φ v/(8*M))^2/Y.k v^2)} (U : Su H K A F E S0) {cc : ℝ} (h0 : 0 < cc) (h1 : cc ≤ cU c₀ B lam) (h2 : Cg B c₀ ≤ cc⁻¹)
/-- the frame of a vertex and a facet at it -/
lemma cmp (w : (U.N h0 h1 h2).W) {x a b : E2} (ew : (w : Nd (ES H E)).1 = x) (tr : ST H x a b) (g : 0 < cr x a b) (G : AI) (hG : ∀ y, 0 ≤ cr x a y → 0 ≤ cr a b y → 0 ≤ cr b x y → K y = G y) :
    ‖((U.N h0 h1 h2).A w).D - G.L.toContinuousLinearMap‖ ≤ 12 * cc⁻¹ * cc⁻¹ * cc⁻¹ * (U.N h0 h1 h2).θ' w := by
  classical
  subst ew
  set x := (w : Nd (ES H E)).1 with hx
  set p : E2 := (2/3:ℝ) • x + (1/6:ℝ) • a + (1/6:ℝ) • b with hp
  have ht := fun u : Nd (ES H E) => U.hat h0 h1 h2 u tr (p := p) (show (0:ℝ) ≤ 2/3 by norm_num) (show (0:ℝ) ≤ 1/6 by norm_num) (show (0:ℝ) ≤ 1/6 by norm_num) (by norm_num) hp
  have n1 : x ≠ a := fun e => by rw [e] at g; refine lt_irrefl _ (g.trans_eq ?_); simp [cr, det2]; try ring
  have n2 : a ≠ b := fun e => by rw [e] at g; refine lt_irrefl _ (g.trans_eq ?_); simp [cr, det2]; try ring
  have n3 : x ≠ b := fun e => by rw [e] at g; refine lt_irrefl _ (g.trans_eq ?_); simp [cr, det2]; try ring
  have bw : (U.N h0 h1 h2).b w p = 2/3 := by
    have := (ht w).trans (bv n1 n2 n3).1
    rcases max_choice 0 ((U.N h0 h1 h2).b w p) with e | e
    · rw [e] at this; norm_num at this
    · rw [e] at this; exact this
  have bu : ∀ u, (U.N h0 h1 h2).b u p ≠ 1 - (U.N h0 h1 h2).b w p := fun u e => by
    rw [bw] at e
    refine (bv n1 n2 n3).2 (show Nd (ES H E) from u).1 ((ht u).symm.trans ?_)
    rw [e]; norm_num
  have z0 : ((U.N h0 h1 h2).A w).z p ≠ 0 := fun e => by
    have h := bw; unfold Net.b at h; rw [e, Val.gau_zero] at h; norm_num at h
  obtain ⟨v, hv⟩ := (U.N h0 h1 h2).plate h0 (by rw [bw]; norm_num) z0 ((U.N h0 h1 h2).off h0 (by rw [bw]; norm_num) bu)
  have pos : ∀ q r : E2, 0 < cr q r p → ∀ᶠ y in 𝓝 p, 0 ≤ cr q r y := fun p q h => ((cr_cont p q).continuousAt.eventually (lt_mem_nhds h)).mono fun _ h => h.le
  have c1 : cr x a p = 1/6 * cr x a b := by rw [hp]; simp [cr, det2]; ring
  have c2 : cr a b p = 2/3 * cr x a b := by rw [hp]; simp [cr, det2]; ring
  have c3 : cr b x p = 1/6 * cr x a b := by rw [hp]; simp [cr, det2]; ring
  have e : ∀ᶠ y in 𝓝 p, K y = G y := by
    filter_upwards [pos x a (by rw [c1]; positivity), pos a b (by rw [c2]; positivity), pos b x (by rw [c3]; positivity)] with y using hG y
  have d := (evev e fun y => (G.L.toContinuousLinearMap.hasFDerivAt).const_add G.b).self_of_nhds
  rw [← d.unique hv.self_of_nhds |> fun h => h.symm, norm_sub_rev]
  exact (U.N h0 h1 h2).plate_D h0 w v
/-- the constant of a chart -/
def Cx (cc : ℝ) (B : ℝ) : ℝ := 12 * cc⁻¹ * cc⁻¹ * cc⁻¹ * (2*B^2)
def CF (c B : ℝ) : ℝ := 12 * c⁻¹ * c⁻¹ * c⁻¹ + B + 2*B^2*(2+B)
include U h0 h1 h2 in
lemma cx (w : (U.N h0 h1 h2).W) : 12 * cc⁻¹ * cc⁻¹ * cc⁻¹ * (U.N h0 h1 h2).θ' w ≤ Cx cc B * θ * ((U.N h0 h1 h2).A w).t := by
  rw [N_t U h0 h1 h2 w, N_θ U h0 h1 h2 w]
  have := mul_le_mul_of_nonneg_left (kiθ (U.D h0 h1 w).ki) (show 0 ≤ 12 * cc⁻¹ * cc⁻¹ * cc⁻¹ by positivity)
  unfold Cx; linarith
include U h0 h1 h2 in
lemma cx1 (w : (U.N h0 h1 h2).W) : 12 * cc⁻¹ * cc⁻¹ * cc⁻¹ * (U.N h0 h1 h2).θ' w ≤ Cx cc B * θ := by
  refine (U.cx h0 h1 h2 w).trans (mul_le_of_le_one_right ?_ (r_t U h0 h1 h2 w))
  have := hS.val.θ0; unfold Cx; positivity
include U h0 h1 h2 in
lemma AJ (j : Y.J) : ‖(A j).L.toContinuousLinearMap - Jm.toContinuousLinearMap‖ ≤ (CF c B + 2*Cx cc B) * θ ∧
    ∀ w : (U.N h0 h1 h2).W, (w : Nd (ES H E)).1 = xG θ l j → ‖((U.N h0 h1 h2).A w).D - Jm.toContinuousLinearMap‖ ≤ (CF c B + Cx cc B) * θ := by
  have L := H.lad U.hL
  have f := FlJ H U.c0 U.hL U.Q j
  have g2 := L.g2 j; have g1 := L.g1 j
  have cy : ∀ {p q r : E2}, 0 < cr p q r → 0 < cr q r p := fun h => by rwa [← cr_cyc]
  have key : ∀ w : (U.N h0 h1 h2).W, (w : Nd (ES H E)).1 = xG θ l j → ‖((U.N h0 h1 h2).A w).D - Jm.toContinuousLinearMap‖ ≤ (CF c B + Cx cc B) * θ := fun w e => by
    have a := (U.cmp h0 h1 h2 w e (.inl ⟨j, 1, .inl ⟨rfl, rfl, rfl⟩⟩) g2 (F j) fun y a b c => U.Q.k1 j y (Lad.m3 a b c)).trans (U.cx1 h0 h1 h2 w)
    have := norm_add_le (((U.N h0 h1 h2).A w).D - Fl F j) (Fl F j - Jm.toContinuousLinearMap)
    rw [sub_add_sub_cancel] at this
    refine this.trans ((add_le_add a f).trans (le_of_eq ?_)); unfold CF; ring
  refine ⟨?_, key⟩
  let w : (U.N h0 h1 h2).W := (⟨xG θ l j, ndG j⟩ : Nd (ES H E))
  have a := (U.cmp h0 h1 h2 w rfl (.inl ⟨j, 0, .inr (.inl ⟨rfl, rfl, rfl⟩)⟩) (cy g1) (A j) fun y a b c => U.Q.k0 j y (Lad.m3 c a b)).trans (U.cx1 h0 h1 h2 w)
  have b := key w rfl
  rw [norm_sub_rev] at a
  have := norm_add_le ((A j).L.toContinuousLinearMap - ((U.N h0 h1 h2).A w).D) (((U.N h0 h1 h2).A w).D - Jm.toContinuousLinearMap)
  rw [sub_add_sub_cancel] at this
  refine this.trans ((add_le_add a b).trans (le_of_eq ?_)); ring
lemma _root_.Crumple.Sys.Ki.split {D : E2 →L[ℝ] E3} {x : E2} {t θ' l' : ℝ} (k : Ki H E S0 D x t θ' l') :
    ((x = 0 ∨ (∃ j : Y.J, x = xG θ l j) ∨ ∃ j : Y.J, rr j ∧ x = xH j) ∧ 1 ≤ 2*B*t) ∨
    ∃ (v : S.V) (r : ℕ) (k : Fin 3) (w : Vt), S.real v ∧ (∃ y, E v ((Y.A v).z x) ((Y.A v).z y)) ∧ Y.k v/8 < ((Y.A v).z x) 0 ∧ Nam (S0 v) ((Y.A v).z x) r k w ∧ ‖D - Gam Y M v (((Y.A v).z x) 1)‖ ≤ Cf c₀ * (Y.b v/2^r) ∧ t = (Y.A v).t * (2^r)⁻¹ := by
  have B2 := H.B2
  cases k
  case O => exact .inl ⟨.inl rfl, by linarith⟩
  case G j => exact .inl ⟨.inr (.inl ⟨j, rfl⟩), by linarith⟩
  case H j r _ => exact .inl ⟨.inr (.inr ⟨j, r, rfl⟩), by have := (H.fr j.1).t0; linarith⟩
  case B v r k w rv e hx n d => exact .inr ⟨v, r, k, w, rv, e, hx, n, d, rfl⟩
include U h0 h1 h2 in
/-- vertices of the ring -/
lemma bigD (w : (U.N h0 h1 h2).W) (hw : (w : Nd (ES H E)).1 = 0 ∨ (∃ j : Y.J, (w : Nd (ES H E)).1 = xG θ l j) ∨ ∃ j : Y.J, rr j ∧ (w : Nd (ES H E)).1 = xH j) :
    ‖((U.N h0 h1 h2).A w).D - Jm.toContinuousLinearMap‖ ≤ (CF c B + 3*Cx cc B) * θ := by
  have L := H.lad U.hL
  have cy : ∀ {p q r : E2}, 0 < cr p q r → 0 < cr q r p := fun h => by rwa [← cr_cyc]
  have t0 := hS.val.θ0
  have C0 : 0 ≤ Cx cc B * θ := by unfold Cx; positivity
  rcases hw with e | ⟨j, e⟩ | ⟨j, r, e⟩
  · obtain ⟨j, -⟩ := U.rr_ex
    have a := (U.cmp h0 h1 h2 w e (.inl ⟨j, 0, .inl ⟨rfl, rfl, rfl⟩⟩) (L.g1 j) (A j) fun y a b c => U.Q.k0 j y (Lad.m3 a b c)).trans (U.cx1 h0 h1 h2 w)
    have := norm_add_le (((U.N h0 h1 h2).A w).D - (A j).L.toContinuousLinearMap) ((A j).L.toContinuousLinearMap - Jm.toContinuousLinearMap)
    rw [sub_add_sub_cancel] at this
    refine this.trans ((add_le_add a (U.AJ h0 h1 h2 j).1).trans (le_of_eq ?_)); ring
  · refine ((U.AJ h0 h1 h2 j).2 w e).trans ?_; linarith
  · have a := (U.cmp h0 h1 h2 w e (.inl ⟨j, 1, .inr (.inl ⟨rfl, rfl, rfl⟩)⟩) (cy (L.g2 j)) (F j) fun y a b c => U.Q.k1 j y (Lad.m3 c a b)).trans (U.cx1 h0 h1 h2 w)
    have f := FlJ H U.c0 U.hL U.Q j
    have := norm_add_le (((U.N h0 h1 h2).A w).D - Fl F j) (Fl F j - Jm.toContinuousLinearMap)
    rw [sub_add_sub_cancel] at this
    refine this.trans ((add_le_add a f).trans ?_); unfold CF; linarith
/-- the bound of the gradient -/
def CK (c B cc c₀ : ℝ) : ℝ := CF c B + 4*Cx cc B + 3*B + |Cf c₀| * B
include U h0 h1 h2 in
theorem r_Kg : ∀ᵐ x, ‖fderiv ℝ K x - Jm.toContinuousLinearMap‖ ≤ CK c B cc c₀ * θ := by
  have t0 := hS.val.θ0; have B2 := H.B2; have B0 := H.B0
  have ic : 0 < c⁻¹ := inv_pos.2 U.c0
  have C0 : 0 ≤ Cx cc B * θ := by unfold Cx; positivity
  have C1 : 0 ≤ |Cf c₀| * B * θ := by positivity
  have aΛ : ∀ᵐ x, x ∉ Lam Y M := by rw [ae_iff]; simpa using Lam_null (Y := Y) (M := M)
  filter_upwards [(U.N h0 h1 h2).ae_plate h0, aΛ] with x h hx
  by_cases p : ∃ w, 0 < (U.N h0 h1 h2).b w x
  · obtain ⟨w, hw⟩ := p
    obtain ⟨v, hv⟩ := h w hw
    rw [hv.self_of_nhds.fderiv]
    have a := ((U.N h0 h1 h2).plate_D h0 w v).trans (U.cx1 h0 h1 h2 w)
    have b : ‖((U.N h0 h1 h2).A w).D - Jm.toContinuousLinearMap‖ ≤ (CF c B + 3*Cx cc B + 3*B + |Cf c₀| * B) * θ := by
      rcases (U.D h0 h1 w).ki.split with ⟨e, -⟩ | ⟨v, r, k, w', rv, -, -, -, d, -⟩
      · refine (U.bigD h0 h1 h2 w e).trans ?_; nlinarith
      · have g := GamJ H U.c0 v rv (((Y.A v).z (w : Nd (ES H E)).1) 1)
        have := norm_add_le (((U.N h0 h1 h2).A w).D - Gam Y M v (((Y.A v).z (w : Nd (ES H E)).1) 1)) (Gam Y M v (((Y.A v).z (w : Nd (ES H E)).1) 1) - Jm.toContinuousLinearMap)
        rw [sub_add_sub_cancel] at this
        refine this.trans ((add_le_add (d.trans (?_ : _ ≤ |Cf c₀| * (B*θ))) g).trans ?_)
        · have bv := H.bθ2 v; have b0 := (H.blk v).b0
          refine mul_le_mul (le_abs_self _) ((div_le_self b0.le (one_le_pow₀ (by norm_num))).trans bv) (by positivity) (abs_nonneg _)
        · unfold CF; have : 0 ≤ 2*B^2*(2+B)*θ := by positivity
          have : 0 ≤ B*θ := by positivity
          linarith
    have := norm_add_le ((((U.N h0 h1 h2).A w).cj (((U.N h0 h1 h2).cb w).val.L v).toContinuousLinearMap) - ((U.N h0 h1 h2).A w).D) (((U.N h0 h1 h2).A w).D - Jm.toContinuousLinearMap)
    rw [sub_add_sub_cancel] at this
    refine this.trans ((add_le_add a b).trans (le_of_eq ?_)); unfold CK; ring
  push Not at p
  have q1 : 0 ≤ 2*B^2*(2+B)*θ := by positivity
  have q2 : 0 ≤ B*θ := by positivity
  rcases U.caseB h0 h1 h2 hx p with ⟨j, hj, -, e⟩ | ⟨j, -, -, e⟩ | ⟨j, -, e⟩
  · have rv : S.real j.1 := by
      by_contra c; have := (H.flat j.1 c).2.1; omega
    rw [(evev e fun y => PFa_deriv j.1 y).self_of_nhds.fderiv]
    refine (GamJ H U.c0 j.1 rv _).trans ?_
    unfold CK CF; linarith
  · rw [(evev e fun y => (hS.val.L j.1).toContinuousLinearMap.hasFDerivAt).self_of_nhds.fderiv]
    refine (hS.L_le U.c0 j.1).trans ?_
    unfold CK CF; linarith
  · rw [(evev e fun y => ((Fl F j).hasFDerivAt).const_add _).self_of_nhds.fderiv]
    refine (FlJ H U.c0 U.hL U.Q j).trans ?_
    unfold CK CF; linarith
include U h0 h1 h2 in
theorem r_Kw : WIso K := by
  have aΛ : ∀ᵐ x, x ∉ Lam Y M := by rw [ae_iff]; simpa using Lam_null (Y := Y) (M := M)
  refine WIso.of (LipschitzWith.of_dist_le_mul fun x y => by rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]; exact U.Q.lip x y) ?_
  filter_upwards [(U.N h0 h1 h2).ae_plate h0, aΛ] with x h hx u
  by_cases p : ∃ w, 0 < (U.N h0 h1 h2).b w x
  · obtain ⟨w, hw⟩ := p
    obtain ⟨v, hv⟩ := h w hw
    rw [hv.self_of_nhds.fderiv, Sim.cj_apply, LinearIsometryEquiv.norm_map]
    exact (LinearIsometry.norm_map _ _).trans (LinearIsometryEquiv.norm_map _ _)
  push Not at p
  rcases U.caseB h0 h1 h2 hx p with ⟨j, hj, -, e⟩ | ⟨j, -, -, e⟩ | ⟨j, -, e⟩
  · rw [(evev e fun y => PFa_deriv j.1 y).self_of_nhds.fderiv]
    unfold Gam; rw [Sim.cj_apply, LinearIsometryEquiv.norm_map]
    exact (LinearIsometry.norm_map ((Casc.RX _).toLinearIsometry.comp Jm) _).trans (LinearIsometryEquiv.norm_map _ _)
  · rw [(evev e fun y => (hS.val.L j.1).toContinuousLinearMap.hasFDerivAt).self_of_nhds.fderiv]
    exact LinearIsometry.norm_map _ _
  · rw [(evev e fun y => ((Fl F j).hasFDerivAt).const_add _).self_of_nhds.fderiv]
    exact LinearIsometry.norm_map _ _
end Su
end Sys
end Crumple
