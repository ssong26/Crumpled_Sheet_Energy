import Crumple2.ApV4
/-! # The apex vertex: areas, folds, half space -/
open Real Set Filter Topology MeasureTheory
open scoped InnerProductSpace
noncomputable section
namespace Crumple
open Crumple.Star Casc RL
namespace Sys
variable {S : Star} {Y : Sys S} {θ l : ℝ} {M : ℕ} {c₀ c B lam : ℝ} {hS : S.Cls c θ l} (H : Y.Ok M c₀ c B lam θ l hS) {K : E2 → E3} {A F : Y.J → AI}
include H
/-- areas, folds and flat rays at the apex, from those at an edge point -/
lemma Ok.PO_mg (hL : Big B lam) (Q : Glu H K A F) (j : Y.J) : (lam^8)⁻¹ ≤ aa (sO H) j ∧
    (rr j → (lam^8)⁻¹ ≤ -nn (sO H) θ l j ∧ (lam^8)⁻¹ ≤ 4 * (aa (sO H) ((sO H).pv j) * aa (sO H) j) + θ^2 * (((sO H).P j).a^2 + ((sO H).P j).b^2/l^2) * nn (sO H) θ l j) ∧
    (¬ rr j → nn (sO H) θ l j = 0) := by
  have B0 := H.B0; have B1 := H.B1; have R := H.rs
  have l0 := R.l0; have θ0 := R.θ0
  have lam1 : 1 ≤ lam := B1.trans H.ll
  have lam0 : 0 < lam := by linarith
  obtain ⟨s1, h1, s2, h2, s3, h3, s4, h4, P⟩ := H.at_ex hL j
  have G := gst_mg (H.grs hL j P) (H.blk j.1).b1 (H.blk j.1).k1
  set T := gst (rr j) (D j) (N j) (N' j) (sc (Y.A j.1).t (g θ l j)) (sc (Y.A j.1).t (oo θ l j)) ((Y.A j.1).t*(-tq θ l j)) ((Y.A j.1).t*(s1 - tq θ l j)) ((Y.A j.1).t*h1)
      ((Y.A j.1).t*(s2 - tq θ l j)) ((Y.A j.1).t*h2) ((Y.A j.1).t*(s4 - tq θ l j)) ((Y.A j.1).t*h4) with hT
  set b := Y.b j.1
  set k := Y.k j.1
  have b0 : 0 < b := (H.blk j.1).b0
  have k0 : 0 < k := H.k0 j.1
  have N := H.crb hL j.1 l (le_mul_of_one_le_left l0.le B1) (le_mul_of_one_le_left l0.le B1)
  have kl : l ≤ k := N.kl
  let p : Fin 5 → L5 := T.P
  have t1 : (AG θ l j).t = 1 := rfl
  have hx : ∀ i : Fin 5, ph k (p i) = (AG θ l j).g (qG H j i - xG θ l j) := fun i => by
    have := AG_q j P i
    rw [← this]; unfold Sim.zinv
    rw [show (AG θ l j).a = xG θ l j from rfl, add_sub_cancel_left, LinearIsometryEquiv.apply_symm_apply, t1, one_smul]; rfl
  have hy : ∀ i : Fin 5, K (qG H j i) = (AG θ l j).b + (AG θ l j).G (sp b k (p i)) := fun i => by
    have := AG_y hL Q j P i; rw [t1, one_smul] at this; exact this
  have dg : ∀ x y, det2 ((AG θ l j).g x) ((AG θ l j).g y) = det2 x y := (H.fr j.1).or.det
  have aG : ∀ i i' : Fin 5, k * d2 (p i) (p i') = det2 (qG H j i - xG θ l j) (qG H j i' - xG θ l j) := fun i i' => by
    rw [← d2_det, hx, hx, dg]
  have q2 : qG H j 2 = xG θ l (H.su j) := rfl
  have q3 : qG H j 3 = 0 := rfl
  have q4 : qG H j 4 = xG θ l (H.su.symm j) := rfl
  have phO : ∀ j', ph l ((sO H).P j') = xG θ l j' := fun j' => ph_cO l0.ne' _ _
  have spO : ∀ j', sp θ l ((sO H).P j') = yG θ l j' - lam • sp θ l Y.C := fun j' => sp_cO θ0.ne' l0.ne' _ _
  -- areas
  have ea : ∀ j', l * aa (sO H) j' = det2 (xG θ l j') (xG θ l (H.su j')) := fun j' => by
    have := d2_det l ((sO H).P j') ((sO H).P ((sO H).nx j')); rw [phO, phO] at this; exact this.symm
  have e1 : l * aa (sO H) j = k * aa T (2 : Fin 5) := by
    refine (ea j).trans ?_
    rw [show aa T (2 : Fin 5) = d2 (p 2) (p 3) from rfl, aG, q2, q3]; simp [det2]; ring
  have e2 : l * aa (sO H) ((sO H).pv j) = k * aa T (3 : Fin 5) := by
    refine (ea _).trans ?_
    rw [show H.su ((sO H).pv j) = j from H.su.apply_symm_apply j, show aa T (3 : Fin 5) = d2 (p 3) (p 4) from rfl, aG, q3, q4]
    show det2 (xG θ l (H.su.symm j)) _ = _; simp [det2]; ring
  -- the form
  have e3 : θ^2 * nn (sO H) θ l j = b^2 * nn T b k (3 : Fin 5) := by
    unfold nn
    rw [NN_sq l0.ne', show T.P (T.pv (3 : Fin 5)) = p 2 from rfl, show T.P (T.nx (3 : Fin 5)) = p 4 from rfl, NN_sq k0.ne', spO, spO, phO, phO, sub_sub_sub_cancel_right]
    rw [hx, hx, ← map_sub, LinearIsometryEquiv.norm_map, sub_sub_sub_cancel_right, q2, q4]
    have y2 := hy 2; have y4 := hy 4
    rw [q2, Q.KG hL] at y2; rw [q4, Q.KG hL] at y4
    have : ‖sp b k (p 2) - sp b k (p 4)‖ = ‖yG θ l (H.su j) - yG θ l (H.su.symm j)‖ := by
      rw [y2, y4, add_sub_add_left_eq_sub, ← map_sub, LinearIsometryEquiv.norm_map]
    rw [this, norm_sub_rev (yG θ l (H.su j)), norm_sub_rev (xG θ l (H.su j))]; rfl
  have e4 : l^2 * (((sO H).P j).a^2 + ((sO H).P j).b^2/l^2) = k^2 * ((T.P (3 : Fin 5)).a^2 + (T.P (3 : Fin 5)).b^2/k^2) := by
    have h1 : ‖ph l ((sO H).P j)‖^2 = ‖ph k (p 3)‖^2 := by rw [show ph l ((sO H).P j) = xG θ l j from phO j, hx, LinearIsometryEquiv.norm_map, q3, zero_sub, norm_neg]
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two] at h1
    simp only [ph, pt, sq_abs] at h1
    simp at h1
    rw [← abs_mul, ← abs_mul, sq_abs, sq_abs] at h1
    have u : ∀ a b m : ℝ, m ≠ 0 → m^2 * (a^2 + b^2/m^2) = (m*a)^2 + b^2 := fun a b m h => by field_simp
    rw [u _ _ _ l0.ne', u _ _ _ k0.ne']; exact h1
  -- constants
  have Lg0 := Lgp B0 lam0
  have Lgl : Lg B lam ≤ lam := by unfold Lg; exact div_le_self lam0.le (one_le_pow₀ B1)
  have cc : (lam^6)⁻¹ ≤ ((Lg B lam)^6)⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_left₀ Lg0.le Lgl 6)
  have c8 : (lam^8)⁻¹ ≤ (lam^6)⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_right₀ lam1 (by norm_num))
  have c80 : 0 < (lam^8)⁻¹ := by positivity
  have c60 : 0 < ((Lg B lam)^6)⁻¹ := by positivity
  have cx := c8.trans cc
  refine ⟨?_, fun r => ⟨?_, ?_⟩, fun r => ?_⟩
  · have a := G.ar (2 : Fin 5)
    refine cx.trans (a.trans (le_of_mul_le_mul_left ?_ l0))
    rw [e1]; exact mul_le_mul_of_nonneg_right kl (c60.le.trans a)
  · have a := G.lo (3 : Fin 5) r
    have bθ := H.bθ1 j.1
    have B2l : B^2 ≤ lam^2 := pow_le_pow_left₀ B0.le H.ll 2
    refine le_of_mul_le_mul_left (a := θ^2) ?_ (by positivity)
    rw [mul_neg, e3, ← mul_neg]
    calc θ^2*(lam^8)⁻¹ ≤ (B*b)^2*(lam^8)⁻¹ := by gcongr
      _ = b^2*(B^2*(lam^8)⁻¹) := by ring
      _ ≤ b^2*(lam^2*(lam^8)⁻¹) := by gcongr
      _ = b^2*(lam^6)⁻¹ := by field_simp
      _ ≤ b^2*((Lg B lam)^6)⁻¹ := by gcongr
      _ ≤ _ := by gcongr
  · have a := G.hi (3 : Fin 5) r
    rw [show T.pv (3 : Fin 5) = (2 : Fin 5) from rfl] at a
    set W := 4 * (aa T (2 : Fin 5) * aa T (3 : Fin 5)) + b^2 * ((T.P (3 : Fin 5)).a^2 + (T.P (3 : Fin 5)).b^2/k^2) * nn T b k (3 : Fin 5)
    have e : l^2 * (4 * (aa (sO H) ((sO H).pv j) * aa (sO H) j) + θ^2 * (((sO H).P j).a^2 + ((sO H).P j).b^2/l^2) * nn (sO H) θ l j) = k^2 * W := by
      calc _ = 4 * ((l * aa (sO H) ((sO H).pv j)) * (l * aa (sO H) j)) + (l^2 * (((sO H).P j).a^2 + ((sO H).P j).b^2/l^2)) * (θ^2 * nn (sO H) θ l j) := by ring
        _ = _ := by rw [e1, e2, e3, e4]; ring
    refine cx.trans (a.trans (le_of_mul_le_mul_left ?_ (sq_pos_of_pos l0)))
    rw [e]; exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ l0.le kl 2) (c60.le.trans a)
  · have a := G.flat (3 : Fin 5) r
    rw [a, mul_zero] at e3
    exact (mul_eq_zero.1 e3).resolve_left (by positivity)
/-- the edge points lie in the half space of `-C` -/
lemma Ok.PO_hem (hL : Big B lam) (j : Y.J) : 1 ≤ bf (θ^2) (θ^2/l^2) (PO θ l lam j) (sc (-1) Y.C) := by
  have B0 := H.B0; have B1 := H.B1; have B2 := H.B2; have R := H.rs
  have l0 := R.l0; have θ0 := R.θ0
  have lam1 : 1 ≤ lam := B1.trans H.ll
  have lam0 : 0 < lam := by linarith
  have b0 : 0 < Y.b j.1 := (H.blk j.1).b0
  have k0 : 0 < Y.k j.1 := H.k0 j.1
  have At := (Y.A j.1).t0
  obtain ⟨-, -, g2⟩ := H.gbd hL j
  have a := H.ap j.1
  -- the product in the frame
  have e1 : lam * (θ^2 * bf (θ^2) (θ^2/l^2) (PO θ l lam j) Y.C) = (Y.A j.1).t^2 * (Y.b j.1^2 * bf (μ j) (ν j) (sb (g θ l j) (oo θ l j)) (oo θ l j)) := by
    have o1 : lam • sp θ l Y.C = (Y.A j.1).t • (Y.A j.1).G (sp (Y.b j.1) (Y.k j.1) (oo θ l j)) := H.oC j.1
    rw [← inner_sp l0.ne' _ _ R.Ca R.Cb, ← real_inner_smul_right, show sp θ l (PO θ l lam j) = yG θ l j - lam • sp θ l Y.C from sp_cO θ0.ne' l0.ne' _ _, o1,
      show yG θ l j = (Y.A j.1).t • (Y.A j.1).G (sp (Y.b j.1) (Y.k j.1) (g θ l j)) from rfl, ← smul_sub, ← map_sub, ← sp_sb, real_inner_smul_left, real_inner_smul_right, LinearIsometryEquiv.inner_map_map,
      inner_sp k0.ne' _ (oo θ l j) a.oa a.ob]; ring
  have z : bf (μ j) (ν j) (sb (oo θ l j) (g θ l j)) (sb (oo θ l j) (g θ l j)) = 0 := by
    rw [← NN_sb]; exact H.gg0 (H.hl3 ((H.pB (by norm_num)).trans hL.h)) j.1 j.2.isLt
  have e2 : bf (μ j) (ν j) (sb (g θ l j) (oo θ l j)) (oo θ l j) = (bf (μ j) (ν j) (g θ l j) (g θ l j) - bf (μ j) (ν j) (oo θ l j) (oo θ l j))/2 := by
    unfold bf sb at *; linarith
  have q := Ap.bb (by linarith) a.μ0 a.μ1 a.ν0 a.ν1 g2 g2
  have w := a.win; have X0 := a.X0
  have oq : bf (μ j) (ν j) (oo θ l j) (oo θ l j) = Sq (μ j) (ν j) (oo θ l j) := a.qo
  have low : lam^2 ≤ 14*B^5 * -bf (μ j) (ν j) (sb (g θ l j) (oo θ l j)) (oo θ l j) := by
    rw [e2, oq]
    rw [abs_le] at w q
    have big : 1000*B^7 ≤ lam^2 := by
      have : (2:ℝ)^10 ≤ B^10 := pow_le_pow_left₀ (by norm_num) B2 10
      calc 1000*B^7 ≤ B^10*B^7 := by gcongr; linarith
        _ = B^17 := by ring
        _ ≤ B^8000 := H.pB (by norm_num)
        _ ≤ lam := hL.h
        _ ≤ _ := by nlinarith
    have w1 : 19/100 * (oo θ l j).X ≤ Sq (μ j) (ν j) (oo θ l j) := by have := w.1; unfold oo; linarith
    have w2 := mul_le_mul_of_nonneg_left w1 (by positivity : 0 ≤ 7*B^5)
    have w3 := mul_le_mul_of_nonneg_left q.2 (by positivity : 0 ≤ 7*B^5)
    have X0' : lam^2 ≤ B^5*(oo θ l j).X := X0
    generalize Sq (μ j) (ν j) (oo θ l j) = s at w2 ⊢
    have w3' : 7*B^5*bf (μ j) (ν j) (g θ l j) (g θ l j) ≤ 7*B^5*(7*(2*B)^2) := w3
    generalize bf (μ j) (ν j) (g θ l j) (g θ l j) = s' at w3' ⊢
    generalize (oo θ l j).X = x at *
    have e : 7*B^5*(7*(2*B)^2) = 196*B^7 := by ring
    have e' : 14*B^5*-((s'-s)/2) = 7*B^5*s - 7*B^5*s' := by ring
    have e'' : 7*B^5*(19/100*x) = 133/100*(B^5*x) := by ring
    rw [e']; rw [e] at w3'; rw [e''] at w2; nlinarith only [w2, w3', X0', big, sq_nonneg lam]
  have bθ := H.bθ1 j.1; have t0 := (H.fr j.1).t0
  have big2 : 14*B^9 ≤ lam := by
    calc 14*B^9 ≤ B^4*B^9 := by gcongr; have := pow_le_pow_left₀ (by norm_num) B2 4; linarith
      _ = B^13 := by ring
      _ ≤ B^8000 := H.pB (by norm_num)
      _ ≤ _ := hL.h
  have e3 : bf (θ^2) (θ^2/l^2) (PO θ l lam j) (sc (-1) Y.C) = -bf (θ^2) (θ^2/l^2) (PO θ l lam j) Y.C := by unfold bf sc; ring
  rw [e3]
  set W := -bf (μ j) (ν j) (sb (g θ l j) (oo θ l j)) (oo θ l j)
  have W0 : 0 < W := by by_contra c; push Not at c; nlinarith [mul_nonneg (by positivity : 0 ≤ 14*B^5) (neg_nonneg.2 c), pow_pos lam0 2]
  refine le_of_mul_le_mul_left (a := 14*B^9*(lam*θ^2)) ?_ (by positivity)
  calc 14*B^9*(lam*θ^2)*1 ≤ lam*(lam*θ^2) := by rw [mul_one]; gcongr
    _ = 1^2*lam^2*θ^2 := by ring
    _ ≤ (B*(Y.A j.1).t)^2*(14*B^5*W)*(B*Y.b j.1)^2 := by gcongr
    _ = 14*B^9*((Y.A j.1).t^2 * (Y.b j.1^2*W)) := by ring
    _ = _ := by rw [show (Y.A j.1).t^2 * (Y.b j.1^2*W) = -(lam * (θ^2 * bf (θ^2) (θ^2/l^2) (PO θ l lam j) Y.C)) by rw [e1]; ring]; ring
end Sys
end Crumple
