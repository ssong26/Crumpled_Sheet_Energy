import Crumple2.Bnd3
import Crumple2.Str3
/-! # Frames of the vertices of a bend: how far they are from the tangent of the cylinder -/
open Real Set Filter Topology MeasureTheory
open scoped InnerProductSpace
noncomputable section
namespace Crumple
/-- the isometry of the plate in the frame -/
def Sim.D (A : Sim) : E2 →L[ℝ] E3 := (A.G.toLinearIsometry.comp (Jm.comp A.g.toLinearIsometry)).toContinuousLinearMap
lemma Sim.D_apply (A : Sim) (x : E2) : A.D x = A.G (Jm (A.g x)) := rfl
/-- a tangent map carried by a similarity -/
def Sim.cj (𝒮 : Sim) (D : E2 →L[ℝ] E3) : E2 →L[ℝ] E3 := (𝒮.G.toContinuousLinearEquiv : E3 →L[ℝ] E3).comp (D.comp (𝒮.g.toContinuousLinearEquiv : E2 →L[ℝ] E2))
lemma Sim.cj_apply (𝒮 : Sim) (D : E2 →L[ℝ] E3) (x : E2) : 𝒮.cj D x = 𝒮.G (D (𝒮.g x)) := rfl
lemma Sim.cj_sub (𝒮 : Sim) (D D' : E2 →L[ℝ] E3) : 𝒮.cj D - 𝒮.cj D' = 𝒮.cj (D - D') := by
  ext1 x; show 𝒮.G (D (𝒮.g x)) - 𝒮.G (D' (𝒮.g x)) = 𝒮.G (D (𝒮.g x) - D' (𝒮.g x)); rw [map_sub]
lemma Sim.cj_norm (𝒮 : Sim) (D : E2 →L[ℝ] E3) : ‖𝒮.cj D‖ ≤ ‖D‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => ?_
  rw [cj_apply, LinearIsometryEquiv.norm_map]
  refine (D.le_opNorm _).trans (le_of_eq ?_); rw [LinearIsometryEquiv.norm_map]
lemma Sim.trs_D (𝒮 A : Sim) : (𝒮.trs A).D = 𝒮.cj A.D := rfl
lemma Sim.fl_D (A : Sim) : A.fl.D = A.D := by
  ext1 x; show A.G (rf3 (Jm (rf2 (A.g x)))) = A.G (Jm (A.g x))
  congr 1; ext i; fin_cases i <;> simp [rf3, rf2, Jm, pt]
/-- tangent of the cylinder at the angle `a` -/
def RJ (a : ℝ) : E2 →L[ℝ] E3 := ((Casc.RX a).toLinearIsometry.comp Jm).toContinuousLinearMap
lemma RJ_apply (a : ℝ) (x : E2) : RJ a x = !₂[x 0, cos a * x 1, sin a * x 1] := by
  show Casc.RX a (Jm x) = _; rw [Casc.RX_apply]; ext i; fin_cases i <;> simp [Jm]
lemma RJ_0 : RJ 0 = Jm.toContinuousLinearMap := by
  ext1 x; rw [RJ_apply]; show _ = Jm x; ext i; fin_cases i <;> simp [Jm]
lemma RJ_lip (a a' : ℝ) : ‖RJ a - RJ a'‖ ≤ |a - a'| := by
  refine ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg _) fun x => ?_
  show ‖RJ a x - RJ a' x‖ ≤ _; rw [RJ_apply, RJ_apply]
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
  rw [mul_pow, sq_abs, nsq3, nsq2]
  have h := one_sub_sq_div_two_le_cos (x := a - a')
  rw [cos_sub] at h
  have h1 := sin_sq_add_cos_sq a; have h2 := sin_sq_add_cos_sq a'
  simp only [PiLp.sub_apply, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have e : (x 0 - x 0)^2 + (cos a * x 1 - cos a' * x 1)^2 + (sin a * x 1 - sin a' * x 1)^2 = (2 - 2*(cos a * cos a' + sin a * sin a')) * x 1^2 := by
    linear_combination x 1^2 * h1 + x 1^2 * h2
  rw [e]
  have : (2 - 2*(cos a * cos a' + sin a * sin a')) ≤ (a-a')^2 := by linarith
  nlinarith [mul_le_mul_of_nonneg_right this (sq_nonneg (x 1)), mul_nonneg (sq_nonneg (a-a')) (sq_nonneg (x 0))]
/-- a vertex with a chart close to the tangent map `D` -/
def Vf (c : ℝ) (K : E2 → E3) (T : E2 → E2 → E2 → Prop) (Ed : E2 → E2 → Prop) (w : E2) (t θ l : ℝ) (D : E2 →L[ℝ] E3) (ε : ℝ) : Prop :=
  ∃ V : Vd c K T Ed w t θ l, ‖V.X.A.D - D‖ ≤ ε
lemma Vf.tr {c : ℝ} {K K' : E2 → E3} {T T' : E2 → E2 → E2 → Prop} {Ed Ed' : E2 → E2 → Prop} {w w' : E2} {t t' θ l : ℝ} {D : E2 →L[ℝ] E3} {ε : ℝ} (𝒮 : Sim)
    {X : Vd c K T Ed w t θ l} (hX : ‖X.X.A.D - D‖ ≤ ε) (h : ∃ V : Vd c K' T' Ed' w' t' θ l, V.X.A.D = 𝒮.cj X.X.A.D) : Vf c K' T' Ed' w' t' θ l (𝒮.cj D) ε := by
  obtain ⟨V, e⟩ := h
  exact ⟨V, by rw [e, Sim.cj_sub]; exact (𝒮.cj_norm _).trans hX⟩
namespace Casc
open Vt
/-- the distance of the frames, up to the factor `b/2^J` -/
def Cf (c : ℝ) : ℝ := 3 + c⁻¹
/-- turning angle of the bend -/
def cl (M : ℕ) (y : ℝ) : ℝ := max 0 (min (2*(M:ℝ)) y)
namespace Cas
variable {c b l : ℝ} {S : Cas b (b^2/l^2)}
theorem Vq.vf (D : BD c b l S) (hc : 0 < c) {w v : Vt} (e : EdV w v) (hr : 7 ≤ rk w) :
    Vf c S.KK S.TT S.Ed (ph l (S.V w)) (2^(rw' w))⁻¹ (b/2^(rw' w)) ((5/3)^(rw' w)*l) (RJ (b * max 0 (S.V w).b)) (Cf c * (b/2^(rw' w))) := by
  obtain ⟨φ, hφ, V, hg, hG⟩ := D.vq w v e hr
  have b0 := D.b0
  have p : 0 < b/2^(rw' w) := by positivity
  have ic : 0 < c⁻¹ := by positivity
  refine ⟨V, ?_⟩
  have eD : V.X.A.D = RJ φ := by ext1 x; rw [Sim.D_apply, hg, hG]; rfl
  rw [eD]; refine (RJ_lip _ _).trans ?_
  rcases hφ with h | ⟨rfl, j, h⟩
  · refine h.trans (mul_le_mul_of_nonneg_right (by unfold Cf; linarith) p.le)
  · rw [zero_sub, abs_neg, abs_of_nonneg (by positivity)]
    rcases h with rfl | rfl
    · have hj : 1 ≤ j := by simp only [rk] at hr; omega
      have ed : S.Ed (ph l (S.V (C j))) (ph l (S.V (A j 0))) := ⟨C j, A j 0, .inl ⟨hj, rfl, .inl rfl⟩, rfl, rfl⟩
      obtain ⟨i, -, hi⟩ := V.e2 _ ed
      have h1 := congrArg (fun z : E2 => z 1) hi
      have h2 := (V.cb.bd i).2.1
      have e1 : (V.X.q i) 1 = (S.V (C j)).b + ((2:ℝ)^j)⁻¹ * (V.X.S.P i).b := by
        show (V.X.A.a + V.X.A.g.symm (V.X.A.t • ph V.X.l (V.X.S.P i))) 1 = _
        rw [V.X.aw, hg, V.ht]; rfl
      simp only at h1; rw [e1] at h1
      obtain ⟨n, rfl⟩ : ∃ n, j = n+1 := ⟨j-1, by omega⟩
      have h3 : (ph l (S.V (A (n+1) 0))) 1 = 1/2^(n+1) := by show (S.V _).b = _; rw [S.bA]; push_cast; ring
      rw [h3] at h1
      have q : (0:ℝ) < (2^(n+1))⁻¹ := by positivity
      have h4 : (S.V (C (n+1))).b ≤ (1 + c⁻¹) * (2^(n+1))⁻¹ := by
        have := mul_le_mul_of_nonneg_left (abs_le.1 h2).1 q.le
        rw [one_div] at h1; nlinarith
      show b * max 0 _ ≤ Cf c * (b/2^(n+1))
      refine le_of_le_of_eq ?_ (show b * (Cf c * (2^(n+1))⁻¹) = _ by ring)
      refine mul_le_mul_of_nonneg_left (max_le (by unfold Cf; positivity) (h4.trans (mul_le_mul_of_nonneg_right (by unfold Cf; linarith) q.le))) b0.le
    · have := (PE (S := S) j).1.2
      rw [max_eq_left this.le, mul_zero]; unfold Cf; positivity
lemma idS_D (D : E2 →L[ℝ] E3) : idS.cj D = D := rfl
lemma SM_D (M b y : ℝ) : (SM M b).cj (RJ y) = RJ (2*(b*M) - y) := by
  ext1 x; rw [Sim.cj_apply, RJ_apply, RJ_apply]
  show (!₂[(rf2 x) 0, cos y * (rf2 x) 1, sin y * (rf2 x) 1] : E3) - (2 * ⟪nrm (b*M), !₂[(rf2 x) 0, cos y * (rf2 x) 1, sin y * (rf2 x) 1]⟫_ℝ) • nrm (b*M) = _
  rw [nrm_inner]
  have h := sin_sq_add_cos_sq (b*M)
  ext i; fin_cases i
  · simp [nrm, rf2, pt]
  · simp [nrm, rf2, pt, cos_sub, cos_two_mul, sin_two_mul]; ring
  · simp [nrm, rf2, pt, sin_sub, cos_two_mul, sin_two_mul]; linear_combination (2 * sin y * x 1) * h
end Cas
/-- the inner vertices of a bend with their frames -/
theorem EB_vf {c b l : ℝ} {S : Cas b (b^2/l^2)} (D : BD c b l S) (hc : 0 < c) {M : ℕ} (hM : 2 ≤ M) {w v : Vt} (e : EdV w v) (r : 7 ≤ rk w) (hb : (S.V w).b ≤ M) :
    Vf c (S.KB M) (S.TB M) (S.EB M) (ph l (S.V w)) (2^(rw' w))⁻¹ (b/2^(rw' w)) ((5/3)^(rw' w)*l) (RJ (b * cl M ((ph l (S.V w)) 1))) (Cf c * (b/2^(rw' w))) ∧
    Vf c (S.KB M) (S.TB M) (S.EB M) (rflP M (ph l (S.V w))) (2^(rw' w))⁻¹ (b/2^(rw' w)) ((5/3)^(rw' w)*l) (RJ (b * cl M ((rflP M (ph l (S.V w))) 1))) (Cf c * (b/2^(rw' w))) := by
  have M0 : (0:ℝ) ≤ M := by positivity
  obtain ⟨X, hX⟩ := Cas.Vq.vf D hc e r
  have a := Cas.bend_vdA D hM hb X
  have e1 : b * cl M ((ph l (S.V w)) 1) = b * max 0 (S.V w).b := by
    unfold cl; rw [min_eq_right (by show (S.V w).b ≤ _; linarith)]; rfl
  obtain ⟨V, hV⟩ : Vf c (S.KB M) (S.TB M) (S.EB M) (ph l (S.V w)) (2^(rw' w))⁻¹ (b/2^(rw' w)) ((5/3)^(rw' w)*l) (RJ (b * cl M ((ph l (S.V w)) 1))) (Cf c * (b/2^(rw' w))) := by
    rw [e1]; have := Vf.tr Cas.idS hX (by obtain ⟨V, h⟩ := a; exact ⟨V, by rw [h, Sim.trs_D]⟩); rwa [Cas.idS_D] at this
  refine ⟨⟨V, hV⟩, ?_⟩
  have := Vf.tr (SM M b) hV (by obtain ⟨V', h⟩ := Cas.bend_vdA' D hM V; exact ⟨V', by rw [h, Sim.trs_D, Sim.fl_D]⟩)
  rw [Cas.SM_D] at this
  convert this using 2
  rw [e1]; show b * max 0 (min (2*(M:ℝ)) (2*M - (S.V w).b)) = _
  rcases le_total 0 (S.V w).b with k | k
  · rw [max_eq_right k, min_eq_right (by linarith), max_eq_right (by linarith)]; ring
  · rw [max_eq_left k, min_eq_left (by linarith), max_eq_right (by linarith)]; ring
end Casc
end Crumple
