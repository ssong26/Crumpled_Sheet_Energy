import Crumple2.Unit
/-! # Folds under similarities and under reversal -/
open Real Set Filter Topology MeasureTheory
open scoped InnerProductSpace ENNReal
noncomputable section
namespace Crumple

namespace Sim
variable (𝒮 : Sim)
/-- orientation preserving -/
def Or : Prop := ∀ v, 𝒮.g (rot v) = rot (𝒮.g v)
/-- the image of a fold -/
def fold (F : Fold) : Fold where
  x0 := 𝒮.zinv F.x0
  y0 := 𝒮.b + 𝒮.t • 𝒮.G F.y0
  e := 𝒮.g.symm F.e
  Lp := 𝒮.G.toLinearIsometry.comp (F.Lp.comp 𝒮.g.toLinearIsometry)
  Lm := 𝒮.G.toLinearIsometry.comp (F.Lm.comp 𝒮.g.toLinearIsometry)
  he := by rw [LinearIsometryEquiv.norm_map, F.he]
  hL := by
    show 𝒮.G (F.Lp (𝒮.g (𝒮.g.symm F.e))) = 𝒮.G (F.Lm (𝒮.g (𝒮.g.symm F.e)))
    rw [LinearIsometryEquiv.apply_symm_apply, F.hL]
variable {𝒮}
lemma g_diff (x a : E2) : 𝒮.g (x - 𝒮.zinv a) = 𝒮.t • (𝒮.z x - a) := by
  have t0 := 𝒮.t0.ne'
  unfold z zinv
  rw [smul_sub, smul_smul, mul_inv_cancel₀ t0, one_smul, show x - (𝒮.a + 𝒮.g.symm (𝒮.t • a)) = (x - 𝒮.a) - 𝒮.g.symm (𝒮.t • a) by abel,
    map_sub 𝒮.g (x - 𝒮.a), LinearIsometryEquiv.apply_symm_apply]
lemma inner_g (x e : E2) : ⟪x, 𝒮.g.symm e⟫_ℝ = ⟪𝒮.g x, e⟫_ℝ := by
  rw [← 𝒮.g.inner_map_map x, LinearIsometryEquiv.apply_symm_apply]
lemma fold_s (F : Fold) (x : E2) : (𝒮.fold F).s x = 𝒮.t * F.s (𝒮.z x) := by
  show ⟪x - 𝒮.zinv F.x0, 𝒮.g.symm F.e⟫_ℝ = _
  rw [inner_g, g_diff, real_inner_smul_left]; rfl
lemma fold_n (o : 𝒮.Or) (F : Fold) : 𝒮.g (𝒮.fold F).n = F.n := by
  show 𝒮.g (rot (𝒮.g.symm F.e)) = _
  rw [o, LinearIsometryEquiv.apply_symm_apply]; rfl
lemma fold_y (o : 𝒮.Or) (F : Fold) (x : E2) : (𝒮.fold F).y x = 𝒮.t * F.y (𝒮.z x) := by
  show ⟪x - 𝒮.zinv F.x0, (𝒮.fold F).n⟫_ℝ = _
  rw [← 𝒮.g.inner_map_map, fold_n o, g_diff, real_inner_smul_left]; rfl
lemma fold_φ (o : 𝒮.Or) (F : Fold) : (𝒮.fold F).φ = F.φ := by
  unfold Fold.φ
  show arccos ⟪𝒮.G (F.Lp (𝒮.g (𝒮.fold F).n)), 𝒮.G (F.Lm (𝒮.g (𝒮.fold F).n))⟫_ℝ = _
  rw [LinearIsometryEquiv.inner_map_map, fold_n o]
lemma fold_hw (o : 𝒮.Or) (F : Fold) (M w : ℝ) : (𝒮.fold F).hw M (𝒮.t * w) = 𝒮.t * F.hw M w := by unfold Fold.hw; rw [fold_φ o]; ring
lemma fold_BE (o : 𝒮.Or) (F : Fold) (M w : ℝ) (x : E2) : (𝒮.fold F).BE M (𝒮.t * w) x = 𝒮.act (F.BE M w) x := by
  have t0 := 𝒮.t0
  have m1 : (𝒮.fold F).m = 𝒮.G F.m := by
    unfold Fold.m; rw [fold_φ o, map_smul, map_add]
    show _ • (𝒮.G (F.Lp (𝒮.g (𝒮.fold F).n)) + 𝒮.G (F.Lm (𝒮.g (𝒮.fold F).n))) = _; rw [fold_n o]
  have k1 : (𝒮.fold F).k = 𝒮.G F.k := by
    unfold Fold.k; rw [fold_φ o, map_smul, map_sub]
    show _ • (𝒮.G (F.Lm (𝒮.g (𝒮.fold F).n)) - 𝒮.G (F.Lp (𝒮.g (𝒮.fold F).n))) = _; rw [fold_n o]
  have E1 : (𝒮.fold F).Lp (𝒮.fold F).e = 𝒮.G (F.Lp F.e) := by
    show 𝒮.G (F.Lp (𝒮.g (𝒮.g.symm F.e))) = _; rw [LinearIsometryEquiv.apply_symm_apply]
  unfold act Fold.BE
  by_cases h : w = 0
  · rw [h, mul_zero, ite_eq_left rfl, ite_eq_left rfl]
    unfold Fold.corner; rw [fold_y o]
    have c : (0 ≤ 𝒮.t * F.y (𝒮.z x)) ↔ 0 ≤ F.y (𝒮.z x) := by rw [mul_nonneg_iff_of_pos_left t0]
    have a : ∀ L : E2 →ₗᵢ[ℝ] E3, 𝒮.G (L (𝒮.g (x - 𝒮.zinv F.x0))) = 𝒮.t • 𝒮.G (L (𝒮.z x - F.x0)) := fun L => by rw [g_diff, map_smul, map_smul]
    by_cases k : 0 ≤ F.y (𝒮.z x)
    · rw [ite_eq_left (c.2 k), ite_eq_left k, map_add, smul_add, ← add_assoc]; congr 1; exact a F.Lp
    · rw [ite_eq_right (fun q => k (c.1 q)), ite_eq_right k, map_add, smul_add, ← add_assoc]; congr 1; exact a F.Lm
  · rw [ite_eq_right h, ite_eq_right (mul_ne_zero t0.ne' h), fold_φ o, fold_y o, fold_s, m1, k1, E1, mul_div_mul_left _ _ t0.ne']
    show 𝒮.b + 𝒮.t • 𝒮.G F.y0 + _ = _
    simp only [map_add, map_smul, smul_add, smul_smul, mul_assoc]; abel
end Sim

/-- two folds with the same line, traversed in opposite directions -/
structure Fold.Rev (F F' : Fold) : Prop where
  e : F'.e = - F.e
  y : F.y F'.x0 = 0
  y0 : F'.y0 = F.corner F'.x0
  Lp : F'.Lp = F.Lm
  Lm : F'.Lm = F.Lp
namespace Fold.Rev
variable {F F' : Fold} (h : F.Rev F')
include h
lemma n : F'.n = - F.n := by unfold Fold.n; rw [h.e, rot_neg]
lemma φ : F'.φ = F.φ := by unfold Fold.φ; rw [h.n, h.Lp, h.Lm, map_neg, map_neg, inner_neg_neg, real_inner_comm]
lemma ey (x : E2) : F'.y x = - F.y x := by
  have := h.y; unfold Fold.y at *
  rw [h.n, inner_neg_right, show x - F'.x0 = (x - F.x0) - (F'.x0 - F.x0) by abel, inner_sub_left, this, sub_zero]
lemma es (x : E2) : F'.s x = F.s F'.x0 - F.s x := by
  unfold Fold.s
  rw [h.e, inner_neg_right, show x - F'.x0 = (x - F.x0) - (F'.x0 - F.x0) by abel, inner_sub_left]; ring
lemma ec : F'.y0 = F.y0 + F.s F'.x0 • F.Lp F.e := by
  rw [h.y0, Fold.corner_p h.y.ge, F.decomp F'.x0, h.y, zero_smul, add_zero, map_smul]
lemma BE {M : ℝ} (hM : 0 ≤ M) (w : ℝ) (x : E2) : F'.BE M w x = F.BE M w x := by
  have m1 : F'.m = - F.m := by unfold Fold.m; rw [h.φ, h.n, h.Lp, h.Lm, map_neg, map_neg]; module
  have k1 : F'.k = F.k := by unfold Fold.k; rw [h.φ, h.n, h.Lp, h.Lm, map_neg, map_neg]; module
  have E1 : F'.Lp F'.e = - F.Lp F.e := by rw [h.Lp, h.e, map_neg, F.hL]
  unfold Fold.BE
  by_cases h0 : w = 0
  · rw [ite_eq_left h0, ite_eq_left h0]
    have d : x - F'.x0 = -F'.s x • F.e + F.y x • F.n := by
      rw [F'.decomp x, h.e, h.n, h.ey]; module
    rcases le_total 0 (F.y x) with k | k
    · rw [Fold.corner_p k, Fold.corner_m (by rw [h.ey]; linarith), d, h.Lm, h.ec, F.decomp x, h.es, map_add, map_smul, map_add, map_smul, map_smul]; module
    · rw [Fold.corner_m k, Fold.corner_p (by rw [h.ey]; linarith), d, h.Lp, h.ec, F.decomp x, h.es, map_add, map_smul, map_add, map_smul, map_smul, F.hL]; module
  · rw [ite_eq_right h0, ite_eq_right h0, h.φ, h.ey, h.es, neg_div, Prof.gx_odd hM, Prof.gz_even hM, m1, k1, E1, h.ec]; module
end Fold.Rev
end Crumple
