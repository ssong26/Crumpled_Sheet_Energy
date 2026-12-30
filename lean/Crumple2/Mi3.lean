import Crumple2.Mi2
/-! # The base fold: derivative and regularity of the net -/
open Real Set Filter Topology MeasureTheory
open scoped InnerProductSpace
noncomputable section
namespace Crumple.Mi
open Crumple Crumple.Star Casc
lemma lev0 (f : E2 →L[ℝ] ℝ) (v : E2) (hv : f v ≠ 0) (c : ℝ) : ∀ᵐ x, f x ≠ c := by
  rw [ae_iff]; simp only [ne_eq, not_not]
  have e : {y : E2 | f y = c} = (fun y : E2 => (-(c / f v)) • v + y) ⁻¹' ((LinearMap.ker f.toLinearMap : Submodule ℝ E2) : Set E2) := by
    ext y; simp only [mem_setOf_eq, mem_preimage, SetLike.mem_coe, LinearMap.mem_ker, ContinuousLinearMap.coe_coe, map_add, map_smul, smul_eq_mul]
    rw [neg_mul, div_mul_cancel₀ _ hv]; constructor <;> intro h <;> linarith
  rw [e, measure_preimage_add]
  refine Measure.addHaar_submodule _ _ fun h => hv ?_
  have : v ∈ LinearMap.ker f.toLinearMap := by rw [h]; trivial
  exact this
variable {η H τ : ℝ}
def Off (η τ : ℝ) (x : E2) : Prop := (∀ j : ℤ, (τ⁻¹ • x) 1 ≠ j) ∧ ∀ i : ℤ, Xs η (τ⁻¹ • x) ≠ i
lemma floor_near (t : ℝ) (h : ∀ j : ℤ, t ≠ j) : ∀ᶠ s in 𝓝 t, tw s = par ⌊t⌋ + sg ⌊t⌋ * (s - ⌊t⌋) := by
  have f1 : (⌊t⌋:ℝ) < t := lt_of_le_of_ne (Int.floor_le t) (h _).symm
  filter_upwards [Ioo_mem_nhds f1 (Int.lt_floor_add_one t)] with s hs
  have a : |s - ⌊t⌋| = s - ⌊t⌋ := abs_of_pos (by linarith [hs.1])
  rw [tw_near (j := ⌊t⌋) (by rw [a]; linarith [hs.2]), a]
lemma ae_off (t0 : 0 < τ) : (∀ᵐ x, Off η τ x) ∧ ∀ᵐ x : E2, ∀ j : ℤ, (τ⁻¹ • x) 1 ≠ j + 1/2 := by
  have p1 : ∀ c : ℝ, ∀ᵐ x : E2, (τ⁻¹ • x) 1 ≠ c := fun c => lev0 (τ⁻¹ • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) (pt 0 1) (by simp [pt, t0.ne']) c
  have p2 : ∀ b c : ℝ, ∀ᵐ x : E2, (τ⁻¹ • x) 0 + b * (τ⁻¹ • x) 1 ≠ c := fun b c =>
    lev0 (τ⁻¹ • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) + b • (τ⁻¹ • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))) (pt 1 0) (by simp [pt, t0.ne']) c
  refine ⟨?_, ae_all_iff.2 fun j => p1 _⟩
  filter_upwards [ae_all_iff.2 fun j : ℤ => p1 j, ae_all_iff.2 fun j : ℤ => ae_all_iff.2 fun i : ℤ => p2 (-(η*sg j)) (i + η*(par j - sg j*j))] with x h1 h2
  refine ⟨h1, fun i e => h2 ⌊(τ⁻¹ • x) 1⌋ i ?_⟩
  have := (floor_near _ h1).self_of_nhds
  unfold Xs at e; rw [this] at e; linear_combination e
/-- the gradient of a plate -/
def DL (η H s r : ℝ) : E2 →ₗ[ℝ] E3 where
  toFun v := !₂[η * (v 0 - η * (s * v 1)) + s * v 1, η * v 1, H * (r * (v 0 - η * (s * v 1)))]
  map_add' x y := by ext i; fin_cases i <;> simp <;> ring
  map_smul' c x := by ext i; fin_cases i <;> simp <;> ring
def DM (η H s r : ℝ) : E2 →L[ℝ] E3 := LinearMap.toContinuousLinearMap (DL η H s r)
lemma DM_a (s r : ℝ) (v : E2) : DM η H s r v = !₂[η * (v 0 - η * (s * v 1)) + s * v 1, η * v 1, H * (r * (v 0 - η * (s * v 1)))] := rfl
lemma n3 (x : E3) : ‖x‖^2 = x 0^2 + x 1^2 + x 2^2 := by rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp
lemma n2 (x : E2) : ‖x‖^2 = x 0^2 + x 1^2 := by rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp
lemma DM_n (hH : H^2 = 1 - η^2) {s r : ℝ} (hs : s*s = 1) (hr : r*r = 1) (v : E2) : ‖DM η H s r v‖ = ‖v‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [DM_a, n3, n2]; simp
  linear_combination (r*(v 0 - η*(s*v 1)))^2*hH + (1-η^2)*(v 0 - η*(s*v 1))^2*hr + (1 - η^2)*(v 1)^2 * hs
lemma KM_lip (hH : H^2 = 1 - η^2) (x y : E2) : ‖KM η H x - KM η H y‖ ≤ ‖x - y‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  have a : (tw (x 1) - tw (y 1))^2 ≤ (x 1 - y 1)^2 := sq_le_sq.2 (tw_lip _ _)
  have b : (tw (Xs η x) - tw (Xs η y))^2 ≤ (Xs η x - Xs η y)^2 := sq_le_sq.2 (tw_lip _ _)
  rw [n3, n2]; simp [KM]
  have e : Xs η x - Xs η y = (x 0 - y 0) - η*(tw (x 1) - tw (y 1)) := by unfold Xs; ring
  have k : (H * tw (Xs η x) - H * tw (Xs η y))^2 ≤ (1-η^2) * (Xs η x - Xs η y)^2 := by
    rw [← mul_sub, mul_pow, hH]; exact mul_le_mul_of_nonneg_left b (by rw [← hH]; positivity)
  have k2 : (1-η^2) * (tw (x 1) - tw (y 1))^2 ≤ (1-η^2) * (x 1 - y 1)^2 := mul_le_mul_of_nonneg_left a (by rw [← hH]; positivity)
  have f : η * Xs η x + tw (x 1) - (η * Xs η y + tw (y 1)) = η * (Xs η x - Xs η y) + (tw (x 1) - tw (y 1)) := by ring
  rw [f]; rw [e] at k ⊢
  nlinarith
lemma KT_lip (hH : H^2 = 1 - η^2) (t0 : 0 < τ) (x y : E2) : ‖KT η H τ x - KT η H τ y‖ ≤ ‖x - y‖ := by
  unfold KT; rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos t0]
  have := KM_lip hH (τ⁻¹ • x) (τ⁻¹ • y)
  rw [← smul_sub, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos t0] at this
  calc _ ≤ τ * (τ⁻¹ * ‖x - y‖) := mul_le_mul_of_nonneg_left this t0.le
    _ = _ := by field_simp
/-- near a point off the creases the surface is a plate -/
lemma plateM (t0 : 0 < τ) {x : E2} (h : Off η τ x) : ∃ s r : ℝ, s*s = 1 ∧ r*r = 1 ∧ ∀ᶠ y in 𝓝 x, HasFDerivAt (KT η H τ) (DM η H s r) y := by
  obtain ⟨h1, h2⟩ := h
  set j := ⌊(τ⁻¹ • x) 1⌋ with hj
  set i := ⌊Xs η (τ⁻¹ • x)⌋ with hi
  refine ⟨sg j, sg i, sg_sq _, sg_sq _, ?_⟩
  have c1 : Continuous fun x : E2 => (τ⁻¹ • x) 1 := by fun_prop
  have ct : Continuous tw := (LipschitzWith.of_dist_le_mul (K := 1) fun s t => by rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq]; exact tw_lip s t).continuous
  have c2 : Continuous fun x : E2 => Xs η (τ⁻¹ • x) := by unfold Xs; fun_prop
  have e1 := c1.continuousAt.eventually (floor_near _ h1)
  have e2 := c2.continuousAt.eventually (floor_near _ h2)
  rw [← hj] at e1; rw [← hi] at e2
  have ev : ∀ᶠ y in 𝓝 x, KT η H τ y = DM η H (sg j) (sg i) y + τ • !₂[-(η*η*(par j - sg j*j)) + (par j - sg j*j), 0, H*(par i - sg i * i - sg i * (η*(par j - sg j*j)))] := by
    filter_upwards [e1, e2] with y a b
    unfold KT KM; rw [b]
    have X : Xs η (τ⁻¹ • y) = (τ⁻¹ • y) 0 - η * (par j + sg j * ((τ⁻¹ • y) 1 - j)) := by unfold Xs; rw [a]
    rw [X, a, DM_a]
    ext k; fin_cases k <;> simp <;> field_simp <;> ring
  filter_upwards [eventually_eventually_nhds.2 ev] with y hy
  exact (((DM η H (sg j) (sg i)).hasFDerivAt).add_const _).congr_of_eventuallyEq hy
/-- lattice points near a point -/
def FI (r X Y : ℝ) : Finset (ℤ × ℤ) := Finset.Icc ⌈X - r⌉ ⌊X + r⌋ ×ˢ Finset.Icc ⌈Y - r⌉ ⌊Y + r⌋
lemma mem_FI {r X Y : ℝ} {w : ℤ × ℤ} (h0 : |X - w.1| ≤ r) (h1 : |Y - w.2| ≤ r) : w ∈ FI r X Y := by
  rw [abs_le] at h0 h1
  simp only [FI, Finset.mem_product, Finset.mem_Icc, Int.ceil_le, Int.le_floor]
  exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
lemma card1 {r X : ℝ} (r0 : 0 ≤ r) : ((Finset.Icc ⌈X - r⌉ ⌊X + r⌋).card : ℝ) ≤ 2*r+1 := by
  rw [Int.card_Icc]
  have a := Int.floor_le (X+r); have b := Int.le_ceil (X-r)
  rcases le_total 0 (⌊X+r⌋ + 1 - ⌈X-r⌉) with c | c
  · have : (((⌊X+r⌋ + 1 - ⌈X-r⌉).toNat : ℤ) : ℝ) = ((⌊X+r⌋ + 1 - ⌈X-r⌉ : ℤ) : ℝ) := by rw [Int.toNat_of_nonneg c]
    push_cast at this; rw [this]; linarith
  · rw [Int.toNat_of_nonpos c]; push_cast; linarith
lemma card_FI {r X Y : ℝ} (r0 : 0 ≤ r) : ((FI r X Y).card : ℝ) ≤ (2*r+1)^2 := by
  unfold FI; rw [Finset.card_product]; push_cast; rw [sq]
  exact mul_le_mul (card1 r0) (card1 r0) (Nat.cast_nonneg _) (by positivity)
lemma ga_pos {w : ℤ × ℤ} {y : E2} (h : ga η w y ≤ 1) : |y 1 - w.2| ≤ 1 ∧ |Xs η y - w.1| ≤ 1 := by
  have h1 : |y 1 - w.2| ≤ 1 := by unfold ga at h; exact (le_add_of_nonneg_right (abs_nonneg _)).trans h
  rw [ga_near h1] at h
  exact ⟨h1, (le_add_of_nonneg_left (abs_nonneg _)).trans h⟩
variable (t0 : 0 < τ) {c : ℝ} (hc : (SM η H).Cls c 1 1) (c1 : 1 ≤ c⁻¹)
lemma NM_b (w : ℤ × ℤ) (x : E2) : (NM t0 hc c1).b w x = 1 - ga η w (τ⁻¹ • x) := by
  exact congrArg (fun r => 1 - r) (gau_ga t0 hc.val w x)
/-- near the middle of a crease there is a large hat -/
lemma off_of (x : E2) (h : ∀ w : ℤ × ℤ, (NM t0 hc c1).b w x ≤ 3/8) : Off η τ x := by
  have k : ∀ w : ℤ × ℤ, |(τ⁻¹ • x) 1 - w.2| ≤ 1 → 5/8 ≤ |(τ⁻¹ • x) 1 - w.2| + |Xs η (τ⁻¹ • x) - w.1| := fun w hw => by
    have := h w; rw [NM_b, ga_near hw] at this; linarith
  have r1 := abs_sub_round ((τ⁻¹ • x) 1); have r2 := abs_sub_round (Xs η (τ⁻¹ • x))
  constructor
  · intro j e
    have := k (round (Xs η (τ⁻¹ • x)), j) (by rw [e]; simp)
    simp only [e, sub_self, abs_zero, zero_add] at this; linarith
  · intro i e
    have := k (i, round ((τ⁻¹ • x) 1)) (by simp only; linarith)
    simp only [e, sub_self, abs_zero, add_zero] at this; linarith
lemma hat_ae (t0 : 0 < τ) : ∀ᵐ x, ∃ w : ℤ × ℤ, 0 < (NM t0 hc c1).b w x := by
  filter_upwards [(ae_off (η := η) t0).2] with x hx
  have r1 := abs_sub_round ((τ⁻¹ • x) 1); have r2 := abs_sub_round (Xs η (τ⁻¹ • x))
  refine ⟨(round (Xs η (τ⁻¹ • x)), round ((τ⁻¹ • x) 1)), ?_⟩
  rw [NM_b, ga_near (by simp only; linarith)]
  have : |(τ⁻¹ • x) 1 - round ((τ⁻¹ • x) 1)| ≠ 1/2 := fun e => by
    rcases (abs_eq (by norm_num)).1 e with e | e
    · exact hx (round ((τ⁻¹ • x) 1)) (by linarith)
    · exact hx (round ((τ⁻¹ • x) 1) - 1) (by push_cast; linarith)
  have := lt_of_le_of_ne r1 this
  simp only; linarith
end Crumple.Mi
