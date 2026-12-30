import Crumple2.RegQ
/-! # The local change of the gradient -/
open Real Set Filter Topology MeasureTheory
open scoped InnerProductSpace
noncomputable section
namespace Crumple
open Crumple Crumple.Star Casc RL
namespace Sys
variable {S : Star} {Y : Sys S} {θ l : ℝ} {M : ℕ} {c₀ c B lam : ℝ} {hS : S.Cls c θ l} {K : E2 → E3} {A F : Y.J → AI} {E : S.V → E2 → E2 → Prop}
namespace Su
variable {H : Y.Ok M c₀ c B lam θ l hS} {S0 : ∀ v, Cas (Y.φ v/(8*M)) ((Y.φ v/(8*M))^2/Y.k v^2)} (U : Su H K A F E S0) {cc : ℝ} (h0 : 0 < cc) (h1 : cc ≤ cU c₀ B lam) (h2 : Cg B c₀ ≤ cc⁻¹)
/-- the constant at a vertex of a strip -/
def Cv (c₀ B cc : ℝ) : ℝ := Cx cc B + Cf c₀ * B^2 + 128 * B^2 * hD c₀
include U h0 h1 h2 in
/-- scale of the corners -/
lemma tB (w : (U.N h0 h1 h2).W) (hw : Bv (Y := Y) θ l (w : Nd (ES H E)).1) : 1 ≤ 2*B*((U.N h0 h1 h2).A w).t := by
  rw [N_t U h0 h1 h2 w]
  rcases (U.D h0 h1 w).ki.split with ⟨-, h⟩ | ⟨v, r, k, w', rv, ⟨y, e⟩, hx, -, -, -⟩
  · exact h
  exfalso
  obtain ⟨z, t⟩ := U.h.o.tri e
  have t' : Y.T v ((Y.A v).z (w : Nd (ES H E)).1) ((Y.A v).z y) ((Y.A v).z ((Y.A v).zinv z)) := by rw [Sim.z_zinv]; exact t
  have := Ok.big_T H U.hc U.hL U.h U.s t' (by
    rcases hw with h | h | ⟨j, -, h⟩
    exacts [.inl h, .inr (.inl h), .inr (.inr ⟨j, h⟩)])
  linarith
include U h0 h1 h2 in
/-- near a vertex of a strip -/
lemma nearB {x : E2} (hx : x ∈ U.Z h0 h1 h2 0) {w : (U.N h0 h1 h2).W} (hw : 0 < (U.N h0 h1 h2).b w x) (v') :
    ∃ i, x ∈ CE H i ∧ ‖((U.N h0 h1 h2).A w).cj (((U.N h0 h1 h2).cb w).val.L v').toContinuousLinearMap - Ph M hS F i x‖ ≤ Cv c₀ B cc * θ * ((U.N h0 h1 h2).A w).t := by
  have T0 := hS.val.θ0; have B2 := H.B2; have B0 := H.B0
  have hc := U.hc
  have ic : 0 < c₀⁻¹ := inv_pos.2 hc
  have a := ((U.N h0 h1 h2).plate_D h0 w v').trans (U.cx h0 h1 h2 w)
  obtain ⟨p, q, f, t, rp⟩ := U.sup h0 h1 h2 hw
  rcases (U.D h0 h1 w).ki.split with ⟨e, -⟩ | ⟨v, r, k, w', rv, e, hx', N', d, et⟩
  · exact absurd (hx w e) (not_le.2 hw)
  rw [N_t U h0 h1 h2 w] at a ⊢
  obtain ⟨y, e⟩ := e
  obtain ⟨j, rfl, hj, hc'⟩ := U.h.o.cell H e
  have t' := H.tri_v U.hL hj t rp (.inl rfl) hc' hx'
  obtain ⟨j', e', hj', F'⟩ := H.loc_b t' rp
  have sv := U.s _ rv
  have D := t'
  rw [sv.hT] at D
  obtain ⟨n, m, m1, a1, a2, a3⟩ := TS_sg sv.P hc D
  have a4 : Sg c₀ (Y.k j.1) n m ((Y.A j.1).z x) := by
    obtain ⟨α, β, γ, a, b, c, s, e, -⟩ := rp
    rw [e, zcomb _ s]; exact a1.comb a2 a3 a b c s
  have k0 : 0 < Y.k j.1 := by linarith [H.kp j.1]
  obtain ⟨r1, r2⟩ := N'.row sv.P.bd
  obtain ⟨s1, s2⟩ := Sg.row k0 a1 r1 r2
  refine ⟨(j',3), F'.c, ?_⟩
  rw [Ph_s F hj', e']
  have q0 : (0:ℝ) < (2^r)⁻¹ := by positivity
  have qt : (2^r)⁻¹ ≤ B * (U.D h0 h1 w).t := by
    rw [et, ← mul_assoc]; exact le_mul_of_one_le_left q0.le (H.fr j.1).t0
  have h8 : ((2:ℝ)^n)⁻¹ ≤ 8 * (2^r)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), inv_mul_le_iff₀ (by positivity)]
    calc (2:ℝ)^r ≤ 2^(n+3) := pow_le_pow_right₀ (by norm_num) s1
      _ = _ := by rw [pow_add]; norm_num
  have hD0 : 0 < hD c₀ := by unfold hD; positivity
  have dz : |((Y.A j.1).z (w : Nd (ES H E)).1) 1 - ((Y.A j.1).z x) 1| ≤ 16 * hD c₀ * (2^r)⁻¹ := by
    have b1 := a1.h; have b2 := a4.h
    have := abs_sub_le (((Y.A j.1).z (w : Nd (ES H E)).1) 1) m (((Y.A j.1).z x) 1)
    rw [abs_sub_comm m] at this
    have := mul_le_mul_of_nonneg_left h8 hD0.le
    linarith
  have g : ‖Gam Y M j.1 (((Y.A j.1).z (w : Nd (ES H E)).1) 1) - Gam Y M j.1 (((Y.A j.1).z x) 1)‖ ≤ 128 * B^2 * hD c₀ * θ * (U.D h0 h1 w).t := by
    refine (Gam_lip H j.1 rv _ _).trans ?_
    calc 8*B*θ * _ ≤ 8*B*θ * (16 * hD c₀ * (B * (U.D h0 h1 w).t)) := by
          refine mul_le_mul_of_nonneg_left (dz.trans ?_) (by positivity)
          exact mul_le_mul_of_nonneg_left qt (by positivity)
      _ = _ := by ring
  have d' : ‖((U.N h0 h1 h2).A w).D - Gam Y M j.1 (((Y.A j.1).z (w : Nd (ES H E)).1) 1)‖ ≤ Cf c₀ * B^2 * θ * (U.D h0 h1 w).t := by
    refine d.trans ?_
    have cf : 0 ≤ Cf c₀ := by unfold Cf; positivity
    have := H.bθ2 j.1
    calc Cf c₀ * (Y.b j.1/2^r) ≤ Cf c₀ * ((B*θ) * (B * (U.D h0 h1 w).t)) := by
          rw [div_eq_mul_inv]; refine mul_le_mul_of_nonneg_left (mul_le_mul this qt q0.le (by positivity)) cf
      _ = _ := by ring
  set X1 := ((U.N h0 h1 h2).A w).cj (((U.N h0 h1 h2).cb w).val.L v').toContinuousLinearMap
  have t1 := norm_add_le (X1 - ((U.N h0 h1 h2).A w).D) (((U.N h0 h1 h2).A w).D - Gam Y M j.1 (((Y.A j.1).z (w : Nd (ES H E)).1) 1))
  have t2 := norm_add_le (X1 - Gam Y M j.1 (((Y.A j.1).z (w : Nd (ES H E)).1) 1)) (Gam Y M j.1 (((Y.A j.1).z (w : Nd (ES H E)).1) 1) - Gam Y M j.1 (((Y.A j.1).z x) 1))
  rw [sub_add_sub_cancel] at t1 t2
  refine t2.trans ((add_le_add (t1.trans (add_le_add a d')) g).trans (le_of_eq ?_)); unfold Cv; ring
include U in
/-- where all hats vanish -/
lemma near0 {x : E2} (hx : x ∉ Lam Y M) (hz : ∀ w, (U.N h0 h1 h2).b w x ≤ 0) : ∃ i, x ∈ CE H i ∧ fderiv ℝ K x = Ph M hS F i x := by
  rcases U.caseB h0 h1 h2 hx hz with ⟨j, hj, m, e⟩ | ⟨j, hj, m, e⟩ | ⟨j, s, e⟩
  · exact ⟨_, m, by rw [(evev e fun y => PFa_deriv j.1 y).self_of_nhds.fderiv, Ph_s F hj]⟩
  · exact ⟨_, m, by rw [(evev e fun y => (hS.val.L j.1).toContinuousLinearMap.hasFDerivAt).self_of_nhds.fderiv, Ph_g F hj]⟩
  · refine ⟨(j,1), ?_, by rw [(evev e fun y => ((Fl F j).hasFDerivAt).const_add _).self_of_nhds.fderiv]; exact (Ph_o F j (by decide) x).symm⟩
    have g := (H.lad U.hL).g2 j
    obtain ⟨a, b, a0, b0, s, e, -, -⟩ := s
    obtain rfl : a = 1 - b := by linarith
    refine Lad.m3 ?_ ?_ ?_
    · show 0 ≤ cr (xG θ l j) (xH j) x
      have : cr (xG θ l j) (xH j) x = b * cr (xG θ l j) (xH j) (xH (H.su j)) := by rw [e]; simp [cr, det2]; ring
      rw [this]; positivity
    · show 0 ≤ cr (xH j) (xH (H.su j)) x
      refine le_of_eq ?_; rw [e]; simp [cr, det2]; ring
    · show 0 ≤ cr (xH (H.su j)) (xG θ l j) x
      have : cr (xH (H.su j)) (xG θ l j) x = (1-b) * cr (xG θ l j) (xH j) (xH (H.su j)) := by rw [e]; simp [cr, det2]; ring
      rw [this]; exact mul_nonneg a0 g.le
/-- constant of the gradient -/
def CR (c c₀ B cc : ℝ) : ℝ := 2*CK c B cc c₀ * (2*B + 32*B^2*cc⁻¹^2) + Cv c₀ B cc + 8*B^2
include U h0 h1 h2 in
theorem r_grad : ∃ sz : E2 → ℝ, (∀ x, 0 ≤ sz x) ∧ (∀ x, 0 < sz x → ∃ w, 0 < (U.N h0 h1 h2).b w x ∧ sz x ≤ ((U.N h0 h1 h2).A w).t) ∧
    ∀ᵐ x, ∀ᵐ t, ‖fderiv ℝ K t - fderiv ℝ K x‖ ≤ CR c c₀ B cc * θ * (‖t - x‖ + sz x + sz t) := by
  classical
  have T0 := hS.val.θ0; have B2 := H.B2; have B0 := H.B0
  have ic : 0 < cc⁻¹ := inv_pos.2 h0
  have ic₀ : 0 < c₀⁻¹ := inv_pos.2 U.hc
  have ic' : 0 < c⁻¹ := inv_pos.2 U.c0
  have hv0 : 0 ≤ Cv c₀ B cc := by unfold Cv Cx Cf hD; positivity
  have hk0 : 0 ≤ CK c B cc c₀ := by unfold CK CF Cx; positivity
  set η := 1/(4*B) with hη
  have e0 : 0 ≤ η := by positivity
  have e1 : η ≤ 1/4 := by rw [hη]; exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have e2 : η * B ≤ 1 := by rw [hη]; have : 1/(4*B)*B = 1/4 := by field_simp
                            rw [this]; norm_num
  set δ := (32*B^2*cc⁻¹^2)⁻¹ with hδ
  have δ0 : 0 < δ := by positivity
  let Bd' : E2 → Prop := fun x => ∃ w : (U.N h0 h1 h2).W, Bv (Y := Y) θ l (w : Nd (ES H E)).1 ∧ 0 < (U.N h0 h1 h2).b w x
  let sz : E2 → ℝ := fun x => if Bd' x then 1/(2*B) else if h : ∃ w, 0 < (U.N h0 h1 h2).b w x then ((U.N h0 h1 h2).A h.choose).t else 0
  have sz0 : ∀ x, 0 ≤ sz x := fun x => by
    by_cases a : Bd' x
    · rw [show sz x = 1/(2*B) from if_pos a]; positivity
    · rw [show sz x = if h : ∃ w, 0 < (U.N h0 h1 h2).b w x then ((U.N h0 h1 h2).A h.choose).t else 0 from if_neg a]
      by_cases b : ∃ w, 0 < (U.N h0 h1 h2).b w x
      · rw [dif_pos b]; exact ((U.N h0 h1 h2).A b.choose).t0.le
      · rw [dif_neg b]
  refine ⟨sz, sz0, fun x h => ?_, ?_⟩
  · by_cases a : Bd' x
    · obtain ⟨w, bw, pw⟩ := a
      refine ⟨w, pw, ?_⟩
      have : sz x = 1/(2*B) := if_pos ⟨w, bw, pw⟩
      rw [this, div_le_iff₀ (by positivity)]; have := U.tB h0 h1 h2 w bw; linarith
    · have q : sz x = if h : ∃ w, 0 < (U.N h0 h1 h2).b w x then ((U.N h0 h1 h2).A h.choose).t else 0 := if_neg a
      by_cases b : ∃ w, 0 < (U.N h0 h1 h2).b w x
      · rw [dif_pos b] at q; exact ⟨_, b.choose_spec, q.le⟩
      · rw [dif_neg b] at q; rw [q] at h; exact absurd h (lt_irrefl _)
  have aΛ : ∀ᵐ x, x ∉ Lam Y M := by rw [ae_iff]; simpa using Lam_null (Y := Y) (M := M)
  -- one point
  have pt : ∀ᵐ x, ‖fderiv ℝ K x - Jm.toContinuousLinearMap‖ ≤ CK c B cc c₀ * θ ∧ (¬ Bd' x → x ∈ U.Z h0 h1 h2 0 ∧ ∃ i, x ∈ CE H i ∧ ‖fderiv ℝ K x - Ph M hS F i x‖ ≤ Cv c₀ B cc * θ * sz x) := by
    filter_upwards [(U.N h0 h1 h2).ae_plate h0, aΛ, U.r_Kg h0 h1 h2] with x h hx hk
    refine ⟨hk, fun nb => ?_⟩
    have z : x ∈ U.Z h0 h1 h2 0 := fun w hw => by by_contra k; exact nb ⟨w, hw, not_le.1 k⟩
    refine ⟨z, ?_⟩
    have q : sz x = if h : ∃ w, 0 < (U.N h0 h1 h2).b w x then ((U.N h0 h1 h2).A h.choose).t else 0 := if_neg nb
    by_cases b : ∃ w, 0 < (U.N h0 h1 h2).b w x
    · rw [dif_pos b] at q
      obtain ⟨v', hv⟩ := h _ b.choose_spec
      obtain ⟨i, hi, k⟩ := U.nearB h0 h1 h2 z b.choose_spec v'
      exact ⟨i, hi, by rw [q, hv.self_of_nhds.fderiv]; exact k⟩
    · push Not at b
      obtain ⟨i, hi, k⟩ := U.near0 h0 h1 h2 hx b
      exact ⟨i, hi, by rw [k, sub_self, norm_zero]; have := sz0 x; positivity⟩
  -- far away
  have far : ∀ x t, ‖fderiv ℝ K x - Jm.toContinuousLinearMap‖ ≤ CK c B cc c₀ * θ → ‖fderiv ℝ K t - Jm.toContinuousLinearMap‖ ≤ CK c B cc c₀ * θ → 1 ≤ (2*B + 32*B^2*cc⁻¹^2) * (‖t - x‖ + sz x + sz t) →
      ‖fderiv ℝ K t - fderiv ℝ K x‖ ≤ CR c c₀ B cc * θ * (‖t - x‖ + sz x + sz t) := fun x t a b h => by
    have s0 : 0 ≤ ‖t - x‖ + sz x + sz t := add_nonneg (add_nonneg (norm_nonneg _) (sz0 x)) (sz0 t)
    rw [← sub_sub_sub_cancel_right _ _ Jm.toContinuousLinearMap]
    refine (norm_sub_le _ _).trans ((add_le_add b a).trans ?_)
    have h3 := mul_le_mul_of_nonneg_left h (show 0 ≤ 2*CK c B cc c₀ * θ by positivity)
    have h4 : 0 ≤ (Cv c₀ B cc + 8*B^2) * θ * (‖t - x‖ + sz x + sz t) := by positivity
    unfold CR; nlinarith
  filter_upwards [pt] with x hx
  filter_upwards [pt] with t ht
  have n0 := norm_nonneg (t-x)
  have sx := sz0 x; have st := sz0 t
  have big : ∀ x, Bd' x → 1 ≤ 2*B * sz x := fun x h => by
    have : sz x = 1/(2*B) := if_pos h
    rw [this]; field_simp; exact le_rfl
  have Q0 : 0 ≤ 32*B^2*cc⁻¹^2 := by positivity
  by_cases bx : Bd' x
  · refine far x t hx.1 ht.1 ?_
    have := big x bx; nlinarith [mul_nonneg Q0 (add_nonneg (add_nonneg n0 sx) st), mul_nonneg B0.le n0, mul_nonneg B0.le st]
  by_cases bt : Bd' t
  · refine far x t hx.1 ht.1 ?_
    have := big t bt; nlinarith [mul_nonneg Q0 (add_nonneg (add_nonneg n0 sx) st), mul_nonneg B0.le n0, mul_nonneg B0.le sx]
  by_cases dl : δ ≤ ‖t - x‖
  · refine far x t hx.1 ht.1 ?_
    have : 1 ≤ 32*B^2*cc⁻¹^2 * ‖t-x‖ := by rwa [hδ, inv_le_iff_one_le_mul₀' (by positivity)] at dl
    nlinarith [mul_nonneg Q0 sx, mul_nonneg Q0 st, mul_nonneg B0.le (add_nonneg (add_nonneg n0 sx) st)]
  push Not at dl
  obtain ⟨zx, i, hi, dx⟩ := hx.2 bx
  obtain ⟨zt, i', hi', dt⟩ := ht.2 bt
  have seg : ∀ p ∈ segment ℝ t x, p ∈ U.Z h0 h1 h2 η := fun p hp w hw => by
    have a := (abs_le.1 ((U.N h0 h1 h2).b_lip h0 w p x)).2
    have b := zx w hw
    have px : ‖p - x‖ ≤ δ := by
      clear a b
      obtain ⟨a', b', a0, b0, s, rfl⟩ := hp
      obtain rfl : b' = 1 - a' := by linarith
      rw [show a' • t + (1-a') • x - x = a' • (t - x) by module, norm_smul, Real.norm_eq_abs, abs_of_nonneg a0]
      nlinarith
    have tb := U.tB h0 h1 h2 w hw
    have ti : ((U.N h0 h1 h2).A w).t⁻¹ ≤ 2*B := by rw [inv_le_iff_one_le_mul₀ ((U.N h0 h1 h2).A w).t0]; exact tb
    have : 4 * cc⁻¹ * cc⁻¹ * (((U.N h0 h1 h2).A w).t⁻¹ * ‖p - x‖) ≤ 4 * cc⁻¹ * cc⁻¹ * (2*B * δ) := by gcongr
    have e : 4 * cc⁻¹ * cc⁻¹ * (2*B * δ) = η := by rw [hδ, hη]; field_simp; ring
    linarith
  have ch := chain (E := E2) (F := E2 →L[ℝ] E3) (ι := Y.J × Fin 4) (C := fun i => CE H i) (fun i => (H.ltile U.hL).cl i) (Φ := fun i => Ph M hS F i) (L := 8*B^2*θ) (by positivity) (fun i x _ y _ => Ph_lip H i x y)
    (x := t) (y := x) (I := univ) (fun p _ => by obtain ⟨i, hi⟩ := (H.ltile U.hL).cov p; exact ⟨i, mem_univ _, hi⟩)
    (fun p hp i _ i' _ a b => U.agree h0 h1 h2 e0 e1 e2 (seg p hp) a b) (mem_univ i') (mem_univ i) hi' hi
  have t1 := norm_add_le (fderiv ℝ K t - Ph M hS F i' t) (Ph M hS F i' t - Ph M hS F i x)
  have t2 := norm_add_le (fderiv ℝ K t - Ph M hS F i x) (Ph M hS F i x - fderiv ℝ K x)
  rw [sub_add_sub_cancel] at t1 t2
  rw [norm_sub_rev] at dx
  have h3 : 0 ≤ 2*CK c B cc c₀ * (2*B + 32*B^2*cc⁻¹^2) * θ * (‖t-x‖ + sz x + sz t) := by positivity
  have h4 : 0 ≤ Cv c₀ B cc * θ * ‖t-x‖ := by positivity
  have h5 : 0 ≤ 8*B^2*θ * (sz x + sz t) := by positivity
  unfold CR; nlinarith
end Su
end Sys
end Crumple
