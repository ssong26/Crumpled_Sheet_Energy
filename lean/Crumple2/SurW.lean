import Crumple2.SurC
/-! # The net of the surface: simple fields -/
open Real Set Filter Topology MeasureTheory
open scoped InnerProductSpace ENNReal
noncomputable section
namespace Crumple
open Crumple Crumple.Star Casc RL
namespace Sys
variable {S : Star} {Y : Sys S} {θ l : ℝ} {M : ℕ} {c₀ c B lam : ℝ} {hS : S.Cls c θ l} {K : E2 → E3} {A F : Y.J → AI} {E : S.V → E2 → E2 → Prop}
/-- the data of the surface with its strips -/
structure Su (H : Y.Ok M c₀ c B lam θ l hS) (K : E2 → E3) (A F : Y.J → AI) (E : S.V → E2 → E2 → Prop) (S0 : ∀ v, Cas (Y.φ v/(8*M)) ((Y.φ v/(8*M))^2/Y.k v^2)) : Prop where
  hc : 0 < c₀
  c0 : 0 < c
  hL : Big B lam
  Q : Glu H K A F
  h : EF Y M c₀ E
  s : ∀ v, S.real v → Sv Y M c₀ E v (S0 v)
/-- the limit lines -/
def Lam (Y : Sys S) (M : ℕ) : Set E2 := {x | ∃ v, S.real v ∧ ((Y.A v).z x) 0 = Y.k v*(69/32) ∧ |((Y.A v).z x) 1| ≤ Prof.WW M (Y.φ v) + 1}
lemma Dt.mono {H : Y.Ok M c₀ c B lam θ l hS} {S0 : ∀ v, Cas (Y.φ v/(8*M)) ((Y.φ v/(8*M))^2/Y.k v^2)} {cc cc' : ℝ} {x : E2} (D : Dt H K E S0 cc x) (h0 : 0 < cc') (h : cc' ≤ cc) :
    Nonempty (Dt H K E S0 cc' x) := ⟨⟨D.t, D.θ', D.l', D.V.mono h0 h id, D.ki⟩⟩
lemma Lam_closed : IsClosed (Lam Y M) := by
  have : Lam Y M = ⋃ v ∈ {v | S.real v}, {x | ((Y.A v).z x) 0 = Y.k v*(69/32) ∧ |((Y.A v).z x) 1| ≤ Prof.WW M (Y.φ v) + 1} := by
    ext x; simp only [Lam, mem_setOf_eq, mem_iUnion, exists_prop]
  rw [this]
  refine (Set.toFinite _).isClosed_biUnion fun v _ => ?_
  have c : ∀ i, Continuous fun x => ((Y.A v).z x) i := fun i => by have := (Y.A v).z_cont; fun_prop
  exact (isClosed_eq (c 0) continuous_const).inter (isClosed_le (c 1).abs continuous_const)
lemma line0 (A : Sim) (a : ℝ) : volume {x : E2 | (A.z x) 0 = a} = 0 := by
  have h : ∀ᵐ y : E2, y 0 ≠ a := by
    rw [ae_iff]; simp only [ne_eq, not_not]
    have e : {y : E2 | y 0 = a} = (fun y : E2 => pt a 0 + y) '' ((LinearMap.ker (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) : E2 →L[ℝ] ℝ).toLinearMap : Submodule ℝ E2) : Set E2) := by
      ext y; simp only [mem_setOf_eq, Set.mem_image, SetLike.mem_coe, LinearMap.mem_ker]
      constructor
      · intro h; exact ⟨y - pt a 0, by simp [pt, h], by abel⟩
      · rintro ⟨z, hz, rfl⟩; have : z 0 = 0 := hz; simp [pt, this]
    rw [e, Set.image_add_left, measure_preimage_add]
    refine Measure.addHaar_submodule _ _ fun h => ?_
    have : pt 1 0 ∈ (LinearMap.ker (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) : E2 →L[ℝ] ℝ).toLinearMap : Submodule ℝ E2) := by rw [h]; trivial
    have : (pt 1 0 : E2) 0 = 0 := this
    simp [pt] at this
  have := A.z_ae (P := fun y => y 0 ≠ a) h
  rw [ae_iff] at this; simpa using this
lemma Lam_null : volume (Lam Y M) = 0 := by
  have hs : Lam Y M ⊆ ⋃ v, {x | ((Y.A v).z x) 0 = Y.k v*(69/32)} := fun x ⟨v, _, h, _⟩ => mem_iUnion.2 ⟨v, h⟩
  have : Countable S.V := Finite.to_countable
  exact measure_mono_null hs (measure_iUnion_null fun v => line0 _ _)
namespace Su
variable {H : Y.Ok M c₀ c B lam θ l hS} {S0 : ∀ v, Cas (Y.φ v/(8*M)) ((Y.φ v/(8*M))^2/Y.k v^2)} (U : Su H K A F E S0)
include U
/-- the part of a strip beyond the first rows, or away from it -/
lemma acc_ {x : E2} {v : S.V} (rv : S.real v) (x0 : ((Y.A v).z x) 0 = Y.k v*(69/32)) (x1 : |((Y.A v).z x) 1| ≤ Prof.WW M (Y.φ v) + 1)
    {w a b y : E2} {f : E2 →₀ ℝ} (t : ST H w a b) (hp : Rp w a b f y) {τ θ' l' : ℝ} {DD : E2 →L[ℝ] E3} (g : Ki H E S0 DD w τ θ' l') :
    1 ≤ B * ‖x - y‖ ∨ (τ ≤ 4*‖x-y‖ ∧ τ*l' ≤ 4*‖x-y‖) := by
  have B0 := H.B0
  have k1 := H.kp v; have k0 : 0 < Y.k v := by linarith
  have t0 := (Y.A v).t0; have tB := (H.fr v).t0
  have d0 := (Y.A v).comp_le x y 0; have d1 := (Y.A v).comp_le x y 1
  have far : (Y.A v).t ≤ ‖x-y‖ → 1 ≤ B * ‖x - y‖ := fun h => tB.trans (mul_le_mul_of_nonneg_left h B0.le)
  by_cases y1 : Prof.WW M (Y.φ v) + 2 < |((Y.A v).z y) 1|
  · refine .inl (far ?_)
    have : 1 ≤ |((Y.A v).z x) 1 - ((Y.A v).z y) 1| := by have := abs_sub_abs_le_abs_sub (((Y.A v).z y) 1) (((Y.A v).z x) 1); rw [abs_sub_comm] at this; linarith
    nlinarith
  push Not at y1
  by_cases y0 : ((Y.A v).z y) 0 ≤ Y.k v/8
  · refine .inl (far ?_)
    have : 1 ≤ |((Y.A v).z x) 0 - ((Y.A v).z y) 0| := le_trans (by rw [x0]; linarith) (le_abs_self _)
    nlinarith
  push Not at y0
  obtain ⟨n, m, m1, a1, a2, T⟩ := Ok.tri_P H U.hc U.hL U.h U.s t hp rv y0 y1
  have gp := Casc.gg_pos n
  have g2 : Casc.gg (n+2) = 25/36 * Casc.gg n := by unfold Casc.gg; rw [pow_add]; norm_num; ring
  have dd : (Y.A v).t * (Y.k v * Casc.gg (n+2)) ≤ ‖x-y‖ := by
    refine (mul_le_mul_of_nonneg_left ?_ t0.le).trans d0
    rw [x0]; exact a2.g1.trans (le_abs_self _)
  have big : (w = 0 ∨ (∃ j : Y.J, w = xG θ l j) ∨ ∃ j : Y.J, w = xH j) → 1 ≤ B * ‖x - y‖ := fun bx => by
    have e := Ok.big_T H U.hc U.hL U.h U.s T bx
    have h := a1.g2; rw [e] at h
    refine far (le_trans ?_ dd)
    have : 1 ≤ Casc.gg (n+2) := by rw [g2]; nlinarith
    have : 1 ≤ Y.k v * Casc.gg (n+2) := by nlinarith
    nlinarith
  cases g
  case O => exact .inl (big (.inl rfl))
  case G j => exact .inl (big (.inr (.inl ⟨j, rfl⟩)))
  case H j _ _ => exact .inl (big (.inr (.inr ⟨j, rfl⟩)))
  case B v' r k w' rv' e hx N d =>
    right
    obtain rfl := Ok.same H U.hc U.hL U.h U.s T e hx
    obtain ⟨r1, -⟩ := N.row (U.s _ rv).P.bd
    have h1 : Casc.gg (r+1) ≤ 6/5 * Casc.gg n := le_of_mul_le_mul_left (r1.trans a1.g2) k0
    have e1 : Casc.gg (r+1) = 5/6*(69/32)*(5/6)^r := by rw [gg_s]; unfold Casc.gg; ring
    have h2 : (5/6:ℝ)^r ≤ 4*Casc.gg (n+2) := by
      rw [g2]; rw [e1] at h1
      have q : (0:ℝ) < (5/6)^r := by positivity
      linarith
    have key : (Y.A v').t * ((5/6)^r * Y.k v') ≤ 4*‖x-y‖ := by
      calc _ ≤ (Y.A v').t * (4*Casc.gg (n+2) * Y.k v') := by gcongr
        _ = 4*((Y.A v').t * (Y.k v' * Casc.gg (n+2))) := by ring
        _ ≤ _ := by linarith
    have p : ((2:ℝ)^r)⁻¹ ≤ (5/6)^r := by rw [← inv_pow]; exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
    refine ⟨le_trans ?_ key, le_trans (le_of_eq ?_) key⟩
    · refine mul_le_mul_of_nonneg_left (p.trans ?_) t0.le
      exact le_mul_of_one_le_right (by positivity) k1
    · rw [show (5/6:ℝ) = 2⁻¹*(5/3) by norm_num, mul_pow, inv_pow]; ring
/-- small vertices are close to the limit lines -/
lemma near_ {δ : ℝ} (δ0 : 0 < δ) : ∃ τ0 > 0, ∀ {w a b y : E2} {f : E2 →₀ ℝ}, ST H w a b → Rp w a b f y → ∀ {τ : ℝ}, Bg H S0 E w τ → τ < τ0 → ∃ q ∈ Lam Y M, ‖y - q‖ < δ := by
  have B0 := H.B0; have lam0 := H.lam0; have l0 := hS.val.l0
  set k1 := B*(lam*l) + 1 with hk1
  have k10 : 0 < k1 := by positivity
  obtain ⟨R, hR⟩ : ∃ R : ℕ, k1 * (6/5*Casc.gg R) < δ := by
    obtain ⟨R, h⟩ := exists_pow_lt_of_lt_one (show 0 < δ/(k1*3) by positivity) (show (5/6:ℝ) < 1 by norm_num)
    refine ⟨R, ?_⟩
    rw [lt_div_iff₀ (by positivity)] at h
    have : (0:ℝ) < (5/6)^R := by positivity
    unfold Casc.gg; nlinarith [mul_pos k10 this]
  set N := max R (N0 c₀) with hN
  refine ⟨(2*B)⁻¹*(2^(N+3))⁻¹, by positivity, fun {w a b y f} t hp {τ} g hτ => ?_⟩
  have p1 : ((2:ℝ)^(N+3))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  rcases g with ⟨-, h⟩ | ⟨v, r, k, w', rv, e, hx, Na, rfl⟩
  · exfalso
    have : (2*B)⁻¹ ≤ τ := by rw [inv_le_iff_one_le_mul₀ (by positivity)]; linarith
    have : (2*B)⁻¹*((2:ℝ)^(N+3))⁻¹ ≤ (2*B)⁻¹ := mul_le_of_le_one_right (by positivity) p1
    linarith
  obtain ⟨n, m, m1, a1, a2⟩ := Ok.tri_B H U.hc U.hL U.h U.s t hp rv e hx
  have kk := H.kp v; have k0 : 0 < Y.k v := by linarith
  have t0 := (Y.A v).t0; have tB := (H.fr v).t0; have tl := (H.fr v).t1
  obtain ⟨r1, r2⟩ := Na.row (U.s _ rv).P.bd
  obtain ⟨s1, s2⟩ := Sg.row k0 a1 r1 r2
  have hr : N + 3 < r := by
    by_contra q; push Not at q
    have a : ((2:ℝ)^(N+3))⁻¹ ≤ (2^r)⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) q)
    have b' : (2*B)⁻¹ ≤ (Y.A v).t := by rw [inv_le_iff_one_le_mul₀ (by positivity)]; linarith
    have := mul_le_mul b' a (by positivity) t0.le
    linarith
  have hn : N ≤ n := by omega
  have h1 := N0_h (c₀ := c₀) ((le_max_right _ _).trans hn)
  have z1 : |((Y.A v).z y) 1| ≤ Prof.WW M (Y.φ v) + 1 := by
    have := abs_le.1 (a2.h.trans h1); have := abs_le.1 m1; rw [abs_le]; constructor <;> linarith
  refine ⟨(Y.A v).zinv (pt (Y.k v*(69/32)) (((Y.A v).z y) 1)), ⟨v, rv, ?_, ?_⟩, ?_⟩
  · rw [Sim.z_zinv]; simp [pt]
  · rw [Sim.z_zinv]; simpa [pt] using z1
  · have e0 : ∀ q, ‖y - (Y.A v).zinv q‖ = (Y.A v).t * ‖(Y.A v).z y - q‖ := fun q => by
      conv_lhs => rw [← Sim.zinv_z (Y.A v) y]
      exact Sim.zinv_dist _ _ _
    rw [e0]
    have e2 : (Y.A v).z y - pt (Y.k v*(69/32)) (((Y.A v).z y) 1) = pt (((Y.A v).z y) 0 - Y.k v*(69/32)) 0 := by ext i; fin_cases i <;> simp [pt]
    have e3 : ‖(pt (((Y.A v).z y) 0 - Y.k v*(69/32)) 0 : E2)‖ = Y.k v*(69/32) - ((Y.A v).z y) 0 := by
      have g1 := a2.g1; have := mul_pos k0 (Casc.gg_pos (n+2))
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp only [pt, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, norm_zero]
      rw [Real.norm_eq_abs, abs_of_neg (by linarith), zero_pow two_ne_zero, add_zero, Real.sqrt_sq (by linarith)]; ring
    rw [e2, e3]
    have g3 := Casc.gg_anti ((le_max_left R (N0 c₀)).trans hn); have g4 := Casc.gg_pos n
    have : Y.k v ≤ k1 := by rw [hk1]; linarith [H.kl2 v]
    calc _ ≤ 1 * (Y.k v*(69/32) - ((Y.A v).z y) 0) := mul_le_mul_of_nonneg_right tl (by have g1 := a2.g1; have := mul_pos k0 (Casc.gg_pos (n+2)); linarith)
      _ ≤ Y.k v * (6/5*Casc.gg n) := by rw [one_mul]; exact a2.g2
      _ ≤ k1 * (6/5*Casc.gg R) := by gcongr
      _ < δ := hR
end Su
end Sys
end Crumple
