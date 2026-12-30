import Crumple2.RegS
/-! # The gradient of the surface almost everywhere -/
open Real Set Filter Topology MeasureTheory
open scoped InnerProductSpace
noncomputable section
namespace Crumple
open Crumple Crumple.Star Casc RL
lemma nle3 {v : E3} {a : ℝ} (h0 : |v 0| ≤ a) (h1 : |v 1| ≤ a) (h2 : |v 2| ≤ a) : ‖v‖ ≤ 2*a := by
  have a0 : 0 ≤ a := (abs_nonneg _).trans h0
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
  rw [nsq3]
  have := sq_le_sq' (abs_le.1 h0).1 (abs_le.1 h0).2; have := sq_le_sq' (abs_le.1 h1).1 (abs_le.1 h1).2; have := sq_le_sq' (abs_le.1 h2).1 (abs_le.1 h2).2
  nlinarith
namespace Net
variable {c θ : ℝ} {K : E2 → E3} {Λ : Set E2} (N : Net c θ K Λ)
theorem ae_plate (hc : 0 < c) : ∀ᵐ x, ∀ w, 0 < N.b w x → ∃ v, ∀ᶠ y in 𝓝 x, HasFDerivAt K ((N.A w).cj ((N.cb w).val.L v).toContinuousLinearMap) y := by
  rw [ae_all_iff]; intro w
  filter_upwards [(N.A w).z_ae (P := fun x => x ≠ 0 ∧ ∀ v, (N.T w).real v → ∀ α ≥ (0:ℝ), x ≠ α • ph (N.l' w) ((N.T w).P v)) (N.cb w).ae_off] with x hx h
  exact N.plate hc h hx.1 hx.2
lemma plate_D (hc : 0 < c) (w : N.W) (v) : ‖(N.A w).cj ((N.cb w).val.L v).toContinuousLinearMap - (N.A w).D‖ ≤ 12 * c⁻¹ * c⁻¹ * c⁻¹ * N.θ' w := by
  rw [show (N.A w).D = (N.A w).cj Jm.toContinuousLinearMap from rfl, Sim.cj_sub]
  exact (Sim.cj_norm _ _).trans ((N.cb w).L_le hc v)
end Net
namespace Sys
variable {S : Star} {Y : Sys S} {θ l : ℝ} {M : ℕ} {c₀ c B lam : ℝ} {hS : S.Cls c θ l} {K : E2 → E3} {A F : Y.J → AI} {E : S.V → E2 → E2 → Prop}
section
variable (H : Y.Ok M c₀ c B lam θ l hS)
include H
lemma Lcj (v : S.V) : (hS.val.L v).toContinuousLinearMap = (Y.A v).cj (RJ (-(Y.φ v/2))) := by
  ext1 x; exact ((H.fr v).lp x).trans (congrArg (Y.A v).G (RJ_Pl _ _)).symm
/-- the frame of a ray is nearly horizontal -/
lemma AD (hc : 0 < c) (v : S.V) : ‖(Y.A v).D - Jm.toContinuousLinearMap‖ ≤ (12 * c⁻¹ * c⁻¹ * c⁻¹ + B) * θ := by
  have a := hS.L_le hc v
  have b : ‖(Y.A v).D - (hS.val.L v).toContinuousLinearMap‖ ≤ B * θ := by
    rw [Lcj H, show (Y.A v).D = (Y.A v).cj (RJ 0) by rw [RJ_0]; rfl, Sim.cj_sub]
    refine ((Sim.cj_norm _ _).trans (RJ_lip _ _)).trans ?_
    have := (H.fr v).φ0; have := (H.fr v).φB
    rw [zero_sub, neg_neg, abs_of_nonneg (by linarith)]; linarith
  have := norm_add_le ((Y.A v).D - (hS.val.L v).toContinuousLinearMap) ((hS.val.L v).toContinuousLinearMap - Jm.toContinuousLinearMap)
  rw [sub_add_sub_cancel] at this; linarith
lemma GamJ (hc : 0 < c) (v : S.V) (r : S.real v) (y : ℝ) : ‖Gam Y M v y - Jm.toContinuousLinearMap‖ ≤ (12 * c⁻¹ * c⁻¹ * c⁻¹ + 3*B) * θ := by
  obtain ⟨S0, s⟩ := H.rs' r
  have M0 : (0:ℝ) < M := by linarith [s.P.M0]
  have a := AD H hc v
  have b : ‖Gam Y M v y - (Y.A v).D‖ ≤ 2 * (B * θ) := by
    rw [show (Y.A v).D = (Y.A v).cj (RJ 0) by rw [RJ_0]; rfl]; unfold Gam; rw [Sim.cj_sub]
    refine ((Sim.cj_norm _ _).trans (RJ_lip _ _)).trans ?_
    have := Prof.psi_bd M0 s.P.φ0 (by linarith [s.P.d6]) y; have := (H.fr v).φB; have := s.P.φ0
    rw [sub_zero]; linarith
  have := norm_add_le (Gam Y M v y - (Y.A v).D) ((Y.A v).D - Jm.toContinuousLinearMap)
  rw [sub_add_sub_cancel] at this; linarith
/-- facets of the ring are nearly horizontal -/
lemma FlJ (hc : 0 < c) (hL : Big B lam) (Q : Glu H K A F) (j : Y.J) : ‖Fl F j - Jm.toContinuousLinearMap‖ ≤ (12 * c⁻¹ * c⁻¹ * c⁻¹ + B + 2*B^2*(2+B)) * θ := by
  have B2 := H.B2; have B0 := H.B0
  have b0 := (H.blk j.1).b0; have b1 := (H.blk j.1).b1; have k0 := H.k0 j.1; have k1 := (H.blk j.1).k1; have t0 := (Y.A j.1).t0
  have R := (H.blk j.1).ok
  have Da : (D j).a = 1 := R.Da _ j.2.isLt
  have Na : (N j).a = 0 := R.Na _ (by have := j.2.isLt; omega)
  have Nb : (N j).b = 1 := R.Nb _ (by have := j.2.isLt; omega)
  have DB : Lb B 1 1 0 (D j) := R.DB _ j.2.isLt
  have NB : Lb B 1 1 0 (N j) := R.NB _ (by have := j.2.isLt; omega)
  have a := AD H hc j.1
  have bb := H.bθ2 j.1
  set b := Y.b j.1 with hb
  set k := Y.k j.1 with hk
  have b' : ‖Fl F j - (Y.A j.1).D‖ ≤ 2*(B*(2+B)*b) := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_
    set v := (Y.A j.1).g w with hv
    have nv : ‖v‖ = ‖w‖ := LinearIsometryEquiv.norm_map _ _
    set s := v 0/k with hs
    set h' := v 1 - s*(D j).b with hh'
    have e := H.Fx hL Q j (s := s) (h := h') ⟨rfl, rfl⟩
    have e0 := H.Fx hL Q j (s := 0) (h := 0) ⟨rfl, rfl⟩
    have h := congrArg₂ (· - ·) e e0
    simp only [AI.ap, add_sub_add_left_eq_sub] at h
    rw [← map_sub, ← smul_sub, ← map_sub] at h
    have z : ∀ x y : E2, (Y.A j.1).zinv x - (Y.A j.1).zinv y = (Y.A j.1).t • (Y.A j.1).g.symm (x - y) := fun x y => by
      unfold Sim.zinv; rw [add_sub_add_left_eq_sub, ← map_sub, ← smul_sub, map_smul]
    rw [z, map_smul] at h
    have h := smul_right_injective E3 t0.ne' h
    have e1 : ph k (pp (U j) s (D j) h' (N j)) - ph k (pp (U j) 0 (D j) 0 (N j)) = v := by
      rw [ph_pp, ph_pp]; ext i; fin_cases i <;> simp [ph, pt, Da, Na, Nb, hh', hs]
      field_simp
    rw [e1, hv, LinearIsometryEquiv.symm_apply_apply] at h
    have e3 : (Fl F j - (Y.A j.1).D) w = (Y.A j.1).G (!₂[b^2/k*(s*(D j).X + h'*(N j).X), b^2*(s*(D j).Y + h'*(N j).Y), b*(s*(D j).Z + h'*(N j).Z)]) := by
      show (F j).L w - (Y.A j.1).G (Jm v) = _
      rw [h, ← map_sub]; congr 1
      rw [sp_pp, sp_pp]; ext i; fin_cases i <;> simp only [← hb, ← hk] <;> simp [Casc.sp, Jm, Da, Na, Nb, hh', hs] <;> field_simp <;> ring
    rw [e3, LinearIsometryEquiv.norm_map, mul_assoc]
    have v0 : |v 0| ≤ ‖w‖ := nv ▸ PiLp.norm_apply_le v 0
    have v1 : |v 1| ≤ ‖w‖ := nv ▸ PiLp.norm_apply_le v 1
    have n0 := norm_nonneg w
    have s1 : |s| ≤ ‖w‖ := by
      rw [hs, abs_div, abs_of_pos k0, div_le_iff₀ k0]; nlinarith
    unfold Lb Ob at DB NB; simp only [pow_one, pow_zero, mul_one] at DB NB
    obtain ⟨-, d1, d2, d3, d4⟩ := DB; obtain ⟨-, n1, n2, n3, n4⟩ := NB
    have h1 : |h'| ≤ (1+B)*‖w‖ := by
      refine (abs_sub _ _).trans ?_
      rw [abs_mul]; have := mul_le_mul s1 d1 (abs_nonneg _) n0; linarith
    have co : ∀ p q : ℝ, |p| ≤ B → |q| ≤ B → |s*p + h'*q| ≤ B*(2+B)*‖w‖ := fun p q hp hq => by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul]
      have := mul_le_mul s1 hp (abs_nonneg _) n0; have := mul_le_mul h1 hq (abs_nonneg _) (by positivity)
      nlinarith
    have sm : ∀ t p : ℝ, 0 ≤ t → t ≤ b → |p| ≤ B*(2+B)*‖w‖ → |t*p| ≤ B*(2+B)*b*‖w‖ := fun t p t0 t1 hp => by
      rw [abs_mul, abs_of_nonneg t0]; have := mul_le_mul t1 hp (abs_nonneg _) b0.le; linarith
    have b2 : b^2 ≤ b := by nlinarith
    exact nle3 (sm _ _ (by positivity) ((div_le_self (by positivity) k1).trans b2) (co _ _ d2 n2)) (sm _ _ (by positivity) b2 (co _ _ d3 n3)) (sm _ _ b0.le le_rfl (co _ _ d4 n4))
  have := norm_add_le (Fl F j - (Y.A j.1).D) ((Y.A j.1).D - Jm.toContinuousLinearMap)
  rw [sub_add_sub_cancel] at this
  have := mul_le_mul_of_nonneg_left bb (show 0 ≤ 2*(B*(2+B)) by positivity)
  nlinarith
end
end Sys
end Crumple
