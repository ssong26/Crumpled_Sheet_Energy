import Crumple2.SurX
/-! # The gradient of the surface near a point where all hats are small -/
open Real Set Filter Topology MeasureTheory
open scoped InnerProductSpace
noncomputable section
namespace Crumple
open Crumple Crumple.Star Casc RL
lemma Star.CB.cone_ev {S : Star} {c θ l : ℝ} (H : S.CB c θ l) {x : E2} (h0 : x ≠ 0) (hx : ∀ v, S.real v → ∀ α ≥ (0:ℝ), x ≠ α • ph l (S.P v)) :
    ∀ᶠ y in 𝓝 x, H.val.cone y = H.val.L (H.val.sec x) y := by
  have h := H.val
  have ev : ∀ᶠ y in 𝓝 x, ∀ v, y ∈ S.Sec l v → x ∈ S.Sec l v := by
    rw [Filter.eventually_all]; intro v
    by_cases c : x ∈ S.Sec l v
    · exact Eventually.of_forall fun _ _ => c
    · filter_upwards [(sec_closed h v).isOpen_compl.mem_nhds c] with y hy hy' using absurd hy' hy
  filter_upwards [ev] with y hy
  show H.val.L (H.val.sec y) y = _
  rw [H.val.same H.flat hx h0 (hy _ (H.val.sec_mem y)) (H.val.sec_mem x)]
lemma evev {K G : E2 → E3} {x : E2} (h : ∀ᶠ y in 𝓝 x, K y = G y) {D : E2 → E2 →L[ℝ] E3} (hG : ∀ y, HasFDerivAt G (D y) y) : ∀ᶠ y in 𝓝 x, HasFDerivAt K (D y) y := by
  filter_upwards [h.eventually_nhds] with y hy using (hG y).congr_of_eventuallyEq hy
namespace Net
variable {c θ : ℝ} {K : E2 → E3} {Λ : Set E2} (N : Net c θ K Λ)
/-- off the folds of a vertex the surface is a plate of its cone -/
theorem plate (hc : 0 < c) {x : E2} {w : N.W} (h1 : 0 < N.b w x) (z0 : (N.A w).z x ≠ 0) (ry : ∀ v, (N.T w).real v → ∀ α ≥ (0:ℝ), (N.A w).z x ≠ α • ph (N.l' w) ((N.T w).P v)) :
    ∃ v, ∀ᶠ y in 𝓝 x, HasFDerivAt K ((N.A w).cj ((N.cb w).val.L v).toContinuousLinearMap) y := by
  have b1 : (N.cb w).val.gau ((N.A w).z x) < 1 := by unfold b at h1; linarith
  refine ⟨(N.cb w).val.sec ((N.A w).z x), ?_⟩
  have e1 : ∀ᶠ y in 𝓝 x, K y = (N.A w).act ((N.cb w).val.L ((N.cb w).val.sec ((N.A w).z x))) y := by
    have a := (N.A w).z_cont.continuousAt.eventually ((N.cb w).cone_ev z0 ry)
    have b := (((N.cb w).gau_cont hc).comp (N.A w).z_cont).continuousAt.eventually_lt continuousAt_const b1
    filter_upwards [a, b] with y ha hb
    rw [N.cone w y (le_of_lt hb)]; unfold Sim.act; rw [ha]
  exact evev e1 fun y => (N.A w).act_deriv (((N.cb w).val.L _).toContinuousLinearMap.hasFDerivAt)
/-- on a fold two hats sum to 1 -/
lemma off (hc : 0 < c) {x : E2} {w : N.W} (h1 : 0 < N.b w x) (h2 : ∀ u, N.b u x ≠ 1 - N.b w x) :
    ∀ v, (N.T w).real v → ∀ α ≥ (0:ℝ), (N.A w).z x ≠ α • ph (N.l' w) ((N.T w).P v) := fun v r α a e => by
  have b1 : (N.cb w).val.gau ((N.A w).z x) < 1 := by unfold b at h1; linarith
  have g := (N.cb w).val.gau_ray v a
  rw [← e] at g
  have a1 : α < 1 := by linarith
  have ex : x = (N.A (N.nb w v)).zinv ((1-α) • ph (N.l' (N.nb w v)) ((N.T (N.nb w v)).P (N.bk w v))) := by
    have p1 := N.nb_pos w v r; have p2 := N.bk_pos w v r
    have l1 : ∀ (A : Sim) (p : E2) (s : ℝ), A.zinv (s • p) = A.zinv 0 + s • (A.zinv p - A.zinv 0) := fun A p s => by
      unfold Sim.zinv; rw [smul_comm A.t s p, map_smul, smul_zero, map_zero]; module
    rw [l1, p2, ← p1, ← (N.A w).zinv_z x, e, l1]; module
  have g2 := (N.cb (N.nb w v)).val.gau_ray (N.bk w v) (α := 1-α) (by linarith)
  refine h2 (N.nb w v) ?_
  unfold b; conv_lhs => rw [ex]
  rw [Sim.z_zinv, g2, g]
/-- where some hat is positive and all are at most 3/8 the surface is a plate of the cone -/
theorem caseA (hc : 0 < c) {x : E2} {w : N.W} (h1 : 0 < N.b w x) (h2 : ∀ w, N.b w x ≤ 3/8) :
    ∃ v, ∀ᶠ y in 𝓝 x, HasFDerivAt K ((N.A w).cj ((N.cb w).val.L v).toContinuousLinearMap) y := by
  have z0 : (N.A w).z x ≠ 0 := fun e => by
    have := h2 w; unfold b at this; rw [e, Val.gau_zero] at this; norm_num at this
  exact N.plate hc h1 z0 (N.off hc h1 fun u e => by have := h2 w; have := h2 u; linarith)
end Net
lemma PF_deriv (M φ : ℝ) (x : E2) : HasFDerivAt (PF M φ) (RJ (Prof.psi M φ (x 1))) x := by
  have e1 : HasFDerivAt (fun x : E2 => x 1) (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) : E2 →L[ℝ] ℝ) x := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) : E2 →L[ℝ] ℝ).hasFDerivAt
  have e0 : HasFDerivAt (fun x : E2 => x 0) (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) : E2 →L[ℝ] ℝ) x := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) : E2 →L[ℝ] ℝ).hasFDerivAt
  have g1 := (Prof.gx_deriv (M := M) (φ := φ) (x 1)).comp_hasFDerivAt x e1
  have g2 := (Prof.gz_deriv (M := M) (φ := φ) (x 1)).comp_hasFDerivAt x e1
  rw [← hasFDerivWithinAt_univ, hasFDerivWithinAt_euclidean]
  intro i
  rw [hasFDerivWithinAt_univ]
  fin_cases i
  · exact e0.congr_fderiv (by ext1 v; simp [RJ_apply])
  · exact g1.congr_fderiv (by ext1 v; simp [RJ_apply])
  · exact g2.congr_fderiv (by ext1 v; simp [RJ_apply])
namespace Sys
variable {S : Star} {Y : Sys S} {θ l : ℝ} {M : ℕ} {c₀ c B lam : ℝ} {hS : S.Cls c θ l} {K : E2 → E3} {A F : Y.J → AI} {E : S.V → E2 → E2 → Prop}
lemma PFa_deriv (v : S.V) (x : E2) : HasFDerivAt (PFa Y M v) (Gam Y M v (((Y.A v).z x) 1)) x := (Y.A v).act_deriv (PF_deriv _ _ _)
lemma Gam_lip (H : Y.Ok M c₀ c B lam θ l hS) (v : S.V) (r : S.real v) (y z : ℝ) : ‖Gam Y M v y - Gam Y M v z‖ ≤ 8*B*θ * |y - z| := by
  obtain ⟨S0, s⟩ := H.rs' r
  have M0 : (0:ℝ) < M := by linarith [s.P.M0]
  unfold Gam; rw [Sim.cj_sub]
  refine ((Sim.cj_norm _ _).trans (RJ_lip _ _)).trans ((Prof.psi_lip M0 s.P.φ0 y z).trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)))
  have := H.bθ2 v; rw [s.hb] at this
  have e : Y.φ v/M = 8*(Y.φ v/(8*M)) := by field_simp
  rw [e]; linarith
lemma z1_lip (H : Y.Ok M c₀ c B lam θ l hS) (v : S.V) (x y : E2) (i : Fin 2) : |((Y.A v).z x) i - ((Y.A v).z y) i| ≤ B * ‖x - y‖ := by
  have h := (Y.A v).z_dist x y
  have a : |((Y.A v).z x - (Y.A v).z y) i| ≤ ‖(Y.A v).z x - (Y.A v).z y‖ := by
    have := EuclideanSpace.norm_eq ((Y.A v).z x - (Y.A v).z y)
    exact PiLp.norm_apply_le _ i
  refine a.trans (h.trans_le (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)))
  rw [inv_le_iff_one_le_mul₀ (Y.A v).t0]; exact (H.fr v).t0
namespace Su
variable {H : Y.Ok M c₀ c B lam θ l hS} {S0 : ∀ v, Cas (Y.φ v/(8*M)) ((Y.φ v/(8*M))^2/Y.k v^2)} (U : Su H K A F E S0) {cc : ℝ} (h0 : 0 < cc) (h1 : cc ≤ cU c₀ B lam) (h2 : Cg B c₀ ≤ cc⁻¹)
theorem r_smooth (h3 : 8*B^2 ≤ cc⁻¹) (x : E2) (hx : x ∉ Lam Y M) (h : ∀ w, (U.N h0 h1 h2).b w x ≤ 3/8) : ∀ᶠ y in 𝓝 x, ‖fderiv ℝ K y - fderiv ℝ K x‖ ≤ cc⁻¹ * θ * ‖y - x‖ := by
  have t0 := hS.val.θ0
  have B0 := H.B0
  have cst : ∀ D : E2 →L[ℝ] E3, (∀ᶠ y in 𝓝 x, HasFDerivAt K D y) → ∀ᶠ y in 𝓝 x, ‖fderiv ℝ K y - fderiv ℝ K x‖ ≤ cc⁻¹ * θ * ‖y - x‖ := fun D h => by
    filter_upwards [h] with y hy
    rw [hy.fderiv, h.self_of_nhds.fderiv, sub_self, norm_zero]; positivity
  by_cases p : ∃ w, 0 < (U.N h0 h1 h2).b w x
  · obtain ⟨w, hw⟩ := p
    obtain ⟨v, hv⟩ := (U.N h0 h1 h2).caseA h0 hw h
    exact cst _ hv
  push Not at p
  rcases U.caseB h0 h1 h2 hx p with ⟨j, hj, -, e⟩ | ⟨j, -, -, e⟩ | ⟨j, -, e⟩
  · have rv : S.real j.1 := by
      by_contra c; have := (H.flat j.1 c).2.1; omega
    have d := evev e fun y => PFa_deriv j.1 y
    filter_upwards [d] with y hy
    rw [hy.fderiv, d.self_of_nhds.fderiv]
    refine (Gam_lip H j.1 rv _ _).trans ?_
    have := mul_le_mul_of_nonneg_left (z1_lip H j.1 y x 1) (show 0 ≤ 8*B*θ by positivity)
    have := mul_le_mul_of_nonneg_right h3 (show 0 ≤ θ*‖y-x‖ by positivity)
    nlinarith
  · exact cst _ (evev e fun y => (hS.val.L j.1).toContinuousLinearMap.hasFDerivAt)
  · exact cst (Fl F j) (evev e fun y => ((Fl F j).hasFDerivAt).const_add _)
end Su
end Sys
end Crumple
