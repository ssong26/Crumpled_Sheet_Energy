import Crumple2.TriE
import Crumple2.Net5
/-! # The base fold: the star of the steep Miura pattern -/
open Real Set Filter Topology MeasureTheory
open scoped InnerProductSpace
noncomputable section
namespace Crumple.Mi
open Crumple Crumple.Star Casc
/-- the four rays E, N, W, S -/
def PM (η H : ℝ) : Fin 4 → L5 := ![⟨1,0,η-1,0,H⟩, ⟨η,1,1-η,η-1,0⟩, ⟨-1,0,1-η,0,H⟩, ⟨η,-1,1-η,1-η,0⟩]
def SM (η H : ℝ) : Star := { V := Fin 4, nx := Equiv.addRight 1, P := PM η H, κ := fun _ => 1, real := fun _ => True }
variable {η H : ℝ}
def e4 (η : ℝ) : Fin 4 → E2 := ![pt 1 0, pt η 1, pt (-1) 0, pt η (-1)]
def u4 (η H : ℝ) : Fin 4 → E3 := ![!₂[η,0,H], !₂[1,η,0], !₂[-η,0,H], !₂[1,-η,0]]
lemma ph4 (v : Fin 4) : ph 1 (PM η H v) = e4 η v := by fin_cases v <;> simp [ph, PM, e4]
lemma sp4 (v : Fin 4) : sp 1 1 (PM η H v) = u4 η H v := by fin_cases v <;> simp [sp, PM, u4] <;> ring
lemma nx0 : (SM η H).nx (0:Fin 4) = (1:Fin 4) := rfl
lemma nx1 : (SM η H).nx (1:Fin 4) = (2:Fin 4) := rfl
lemma nx2 : (SM η H).nx (2:Fin 4) = (3:Fin 4) := rfl
lemma nx3 : (SM η H).nx (3:Fin 4) = (0:Fin 4) := rfl
/-- skew coordinate -/
def qm (η : ℝ) (z : E2) : ℝ := z 0 - η * |z 1|
/-- the coordinates in the fan -/
def can (η : ℝ) (z : E2) : Fin 4 → ℝ := ![max 0 (qm η z), max 0 (z 1), max 0 (-(qm η z)), max 0 (-(z 1))]
lemma can_eq (v : Fin 4) {α β : ℝ} (a : 0 ≤ α) (b : 0 ≤ β) (w : Fin 4) : (Finsupp.single v α + Finsupp.single (v+1) β : Fin 4 →₀ ℝ) w = can η (α • e4 η v + β • e4 η (v+1)) w := by
  have a' : max (-α) 0 = 0 := max_eq_right (by linarith); have b' : max (-β) 0 = 0 := max_eq_right (by linarith)
  have a1 : max 0 α = α := max_eq_right a; have b1 : max 0 β = β := max_eq_right b
  have a2 : max 0 (-α) = 0 := max_eq_left (by linarith); have b2 : max 0 (-β) = 0 := max_eq_left (by linarith)
  have a3 := abs_of_nonneg a; have b3 := abs_of_nonneg b
  fin_cases v <;> fin_cases w <;> simp [can, qm, e4, pt, Finsupp.single_apply, a1, b1, a2, b2, a3, b3, mul_comm]
lemma valM (h0 : 0 < η) (hH : H^2 = 1 - η^2) : (SM η H).Val 1 1 := by
  have ar : ∀ v : Fin 4, 0 < (PM η H v).a * (PM η H (v+1)).b - (PM η H v).b * (PM η H (v+1)).a := fun v => by
    fin_cases v <;> simp [PM]
  refine ⟨one_pos, one_pos, fun v => ?_, fun v => ?_, ar, fun v v' α a β b α' a' β' b' e => ?_, fun x => ?_⟩
  · change Fin 4 at v; show NN _ _ (PM η H v) _ = 0
    fin_cases v <;> simp [PM, NN, pl] <;> nlinarith
  · change Fin 4 at v; show NN _ _ (PM η H v) (PM η H (v+1)) = 0
    fin_cases v <;> simp [PM, NN] <;> nlinarith
  · change Fin 4 at v v'
    change α • ph 1 (PM η H v) + β • ph 1 (PM η H (v+1)) = α' • ph 1 (PM η H v') + β' • ph 1 (PM η H (v'+1)) at e
    rw [ph4, ph4, ph4, ph4] at e
    ext w
    have k := can_eq (η := η) v a b w
    rw [e] at k; exact k.trans (can_eq v' a' b' w).symm
  · have dp : ∀ v : (SM η H).V, 0 < det2 (ph 1 ((SM η H).P v)) (ph 1 ((SM η H).P ((SM η H).nx v))) := fun v => by
      rw [det_ph]; exact mul_pos one_pos (ar v)
    haveI : Nonempty (SM η H).V := ⟨(0:Fin 4)⟩
    obtain ⟨v, a, b⟩ := cyc_cov (SM η H).nx (fun v => ph 1 ((SM η H).P v)) dp x
    exact ⟨v, _, div_nonneg b (dp v).le, _, div_nonneg a (dp v).le, det_decomp (dp v).ne' x⟩
/-- the cone map -/
def CM (η H : ℝ) (z : E2) : E3 := !₂[η * qm η z + |z 1|, η * z 1, H * |qm η z|]
variable (h : (SM η H).Val 1 1)
include h
lemma gauM (z : E2) : h.gau z = |z 1| + |qm η z| ∧ h.cone z = CM η H z := by
  obtain ⟨v, α, a, β, b, e⟩ := h.cov z
  rw [h.gau_eq (v := v) ⟨α, a, β, b, e⟩, h.cone_eq (v := v) ⟨α, a, β, b, e⟩, lg_of h e, e, map_add, map_smul, map_smul, h.L1, h.L2]
  change Fin 4 at v
  change α + β = |(α • ph 1 (PM η H v) + β • ph 1 (PM η H (v+1)) : E2) 1| + |qm η (α • ph 1 (PM η H v) + β • ph 1 (PM η H (v+1)))| ∧ α • sp 1 1 (PM η H v) + β • sp 1 1 (PM η H (v+1)) = CM η H (α • ph 1 (PM η H v) + β • ph 1 (PM η H (v+1)))
  rw [ph4, ph4, sp4, sp4]
  have a3 := abs_of_nonneg a; have b3 := abs_of_nonneg b
  constructor
  · fin_cases v <;> simp [qm, e4, pt, a3, b3, mul_comm] <;> ring
  · fin_cases v <;> ext i <;> fin_cases i <;> simp [CM, qm, e4, u4, pt, a3, b3, mul_comm] <;> ring
omit h
/-- two plates which agree or are opposite across the ray -/
lemma fold_ne (F : Fold) {σ : ℝ} (e : F.Lp F.n = σ • F.Lm F.n) {x y : E2} (h0 : ⟪x, F.e⟫_ℝ = ⟪y, F.e⟫_ℝ) (h1 : σ * ⟪x, F.n⟫_ℝ = ⟪y, F.n⟫_ℝ) : F.Lp x = F.Lm y := by
  rw [rot_decomp F.he x, rot_decomp F.he y]
  change F.Lp (⟪x, F.e⟫_ℝ • F.e + ⟪x, F.n⟫_ℝ • F.n) = F.Lm (⟪y, F.e⟫_ℝ • F.e + ⟪y, F.n⟫_ℝ • F.n)
  rw [map_add, map_add, map_smul, map_smul, map_smul, map_smul, e, ← F.hL, h0, ← h1, smul_smul, mul_comm σ]
lemma fold_ok (F : Fold) {s : ℝ} {p q1 q2 : E2} {up u1 u2 : E3} (he : F.e = s • p) (e0 : F.Lp p = up) (e2 : F.Lp q2 = u2) (e1 : F.Lm q1 = u1)
    (A : ∃ k r : ℝ, ⟪q2 + k • p, p⟫_ℝ = ⟪r • q1, p⟫_ℝ ∧ ⟪q2 + k • p, rot p⟫_ℝ = ⟪r • q1, rot p⟫_ℝ ∧ u2 + k • up ≠ r • u1)
    (B : ∃ k r : ℝ, ⟪q2 + k • p, p⟫_ℝ = ⟪r • q1, p⟫_ℝ ∧ -⟪q2 + k • p, rot p⟫_ℝ = ⟪r • q1, rot p⟫_ℝ ∧ u2 + k • up ≠ r • u1) : 0 < F.φ ∧ F.φ < π := by
  have n1 : ‖F.Lp F.n‖ = 1 := by rw [LinearIsometry.norm_map, Fold.hn]
  have n2 : ‖F.Lm F.n‖ = 1 := by rw [LinearIsometry.norm_map, Fold.hn]
  have ab := abs_real_inner_le_norm (F.Lp F.n) (F.Lm F.n)
  rw [n1, n2, one_mul, abs_le] at ab
  have ie : ∀ x, ⟪x, F.e⟫_ℝ = s * ⟪x, p⟫_ℝ := fun x => by rw [he, real_inner_smul_right]
  have hn : ∀ x, ⟪x, F.n⟫_ℝ = s * ⟪x, rot p⟫_ℝ := fun x => by
    show ⟪x, rot F.e⟫_ℝ = _
    rw [he, inner2, inner2]; simp [rot, pt]; ring
  constructor
  · refine arccos_pos.2 (lt_of_le_of_ne ab.2 fun e => ?_)
    have e := (inner_eq_one_iff_of_norm_eq_one n1 n2).1 e
    obtain ⟨k, r, a, b, c⟩ := A
    have := fold_ne F (σ := 1) (by rw [e, one_smul]) (x := q2 + k • p) (y := r • q1) (by rw [ie, ie, a]) (by rw [hn, hn, b, one_mul])
    rw [map_add, map_smul, map_smul, e0, e2, e1] at this; exact c this
  · refine lt_of_le_of_ne (arccos_le_pi _) fun e => ?_
    have e := (inner_eq_neg_one_iff_of_norm_eq_one n1 n2).1 (le_antisymm (arccos_eq_pi.1 e) ab.1)
    obtain ⟨k, r, a, b, c⟩ := B
    have := fold_ne F (σ := -1) (by rw [e, neg_one_smul]) (x := q2 + k • p) (y := r • q1) (by rw [ie, ie, a]) (by rw [hn, hn, ← b]; ring)
    rw [map_add, map_smul, map_smul, e0, e2, e1] at this; exact c this
lemma ne3 {x y : E3} (i : Fin 3) (h : x i ≠ y i) : x ≠ y := fun e => h (by rw [e])
/-- the folds are neither flat nor closed -/
lemma foldM (h0 : 0 < η) (hH0 : 0 < H) (h : (SM η H).Val 1 1) (v : (SM η H).V) : 0 < (h.F v).φ ∧ (h.F v).φ < π := by
  have L1 : ∀ v : Fin 4, h.L v (e4 η v) = u4 η H v := fun v => by rw [← ph4 (H := H), ← sp4]; exact h.L1 v
  have L2 : ∀ v : Fin 4, h.L v (e4 η (v+1)) = u4 η H (v+1) := fun v => by rw [← ph4 (H := H), ← sp4]; exact h.L2 v
  have key : ∀ v w : Fin 4, v = w + 1 → (h.F v).e = ‖e4 η v‖⁻¹ • e4 η v ∧ (h.F v).Lp (e4 η v) = u4 η H v ∧ (h.F v).Lp (e4 η (v+1)) = u4 η H (v+1) ∧ (h.F v).Lm (e4 η w) = u4 η H w := fun v w e => by
    refine ⟨by rw [← ph4 (H := H)]; rfl, L1 v, L2 v, ?_⟩
    have : (SM η H).pv v = w := by subst e; exact pv_nx (S := SM η H) w
    show h.L ((SM η H).pv v) _ = _
    rw [this]; exact L1 w
  have s0 : (1 + η^2) ≠ 0 := by positivity
  change Fin 4 at v
  fin_cases v
  · obtain ⟨a, b, c, d⟩ := key 0 3 rfl
    exact fold_ok _ a b c d ⟨-(2*η), -1, by simp [e4, inner2, pt]; ring, by simp [e4, inner2, rot, pt], ne3 2 (by simp [u4]; constructor <;> positivity)⟩
      ⟨0, 1, by simp [e4, inner2, pt], by simp [e4, inner2, rot, pt], ne3 1 (by simp [u4]; intro q; linarith)⟩
  · obtain ⟨a, b, c, d⟩ := key 1 0 rfl
    exact fold_ok _ a b c d ⟨0, -1, by simp [e4, inner2, pt], by simp [e4, inner2, rot, pt], ne3 2 (by simp [u4]; intro q; linarith)⟩
      ⟨2*η/(1+η^2), 1, by simp [e4, inner2, pt]; field_simp; ring, by simp [e4, inner2, rot, pt]; try ring, ne3 1 (by simp [u4]; exact ⟨⟨h0.ne', s0⟩, h0.ne'⟩)⟩
  · obtain ⟨a, b, c, d⟩ := key 2 1 rfl
    exact fold_ok _ a b c d ⟨2*η, -1, by simp [e4, inner2, pt]; ring, by simp [e4, inner2, rot, pt], ne3 2 (by simp [u4]; constructor <;> positivity)⟩
      ⟨0, 1, by simp [e4, inner2, pt], by simp [e4, inner2, rot, pt], ne3 1 (by simp [u4]; intro q; linarith)⟩
  · obtain ⟨a, b, c, d⟩ := key 3 2 rfl
    exact fold_ok _ a b c d ⟨0, -1, by simp [e4, inner2, pt], by simp [e4, inner2, rot, pt], ne3 2 (by simp [u4]; intro q; linarith)⟩
      ⟨-(2*η/(1+η^2)), 1, by simp [e4, inner2, pt]; field_simp; ring, by simp [e4, inner2, rot, pt]; try ring, ne3 1 (by simp [u4]; exact ⟨⟨h0.ne', s0⟩, h0.ne'⟩)⟩
/-- a requirement on a small constant -/
lemma small {x : ℝ} (hx : 0 < x) : ∀ᶠ c in 𝓝[>] (0:ℝ), c ≤ x := by
  filter_upwards [Ioc_mem_nhdsGT hx] with c hc using hc.2
lemma big (x : ℝ) : ∀ᶠ c in 𝓝[>] (0:ℝ), x ≤ c⁻¹ := tendsto_inv_nhdsGT_zero.eventually_ge_atTop x
theorem clsM (h0 : 0 < η) (h1 : η < 1) (hH0 : 0 < H) (hH : H^2 = 1 - η^2) : ∀ᶠ c in 𝓝[>] (0:ℝ), (SM η H).Cls c 1 1 := by
  have h := valM (H := H) h0 hH
  have H1 : H ≤ 1 := by nlinarith
  have f1 : ∀ᶠ c in 𝓝[>] (0:ℝ), ∀ v : (SM η H).V, c ≤ (h.F v).φ := eventually_all.2 fun v => small (foldM h0 hH0 h v).1
  have f2 : ∀ᶠ c in 𝓝[>] (0:ℝ), ∀ v : (SM η H).V, c ≤ π - (h.F v).φ := eventually_all.2 fun v => small (sub_pos.2 (foldM h0 hH0 h v).2)
  filter_upwards [f1, f2, small one_pos, small h0, small hH0, small (sub_pos.2 h1), big 4, big ((1+η)/H), self_mem_nhdsWithin] with c f1 f2 c1 c2 c3 c4 c5 c6 c0
  have c0 : 0 < c := c0
  have ae := abs_of_pos h0; have aH := abs_of_pos hH0
  refine ⟨⟨h, le_rfl, le_rfl, ?_, fun v => ?_, fun v => ⟨c1, le_rfl⟩, fun v => ?_, fun v _ => ?_, fun v _ => ⟨by rw [mul_one]; exact f1 v, by linarith [f2 v]⟩, fun v r => absurd trivial r⟩,
    ⟨(0:Fin 4), trivial⟩, ⟨0,0,1,0,(1+η)/H⟩, rfl, rfl, by simp; linarith, by simp; positivity, ?_, fun v => ?_⟩
  · show ((Fintype.card (Fin 4) : ℕ) : ℝ) ≤ _; simp; linarith
  · change Fin 4 at v; show |(PM η H v).a| ≤ _ ∧ |(PM η H v).b| ≤ _ ∧ |(PM η H v).X| ≤ _ ∧ |(PM η H v).Y| ≤ _ ∧ |(PM η H v).Z| ≤ _
    fin_cases v <;> simp only [PM] <;> refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> refine le_trans (abs_le.2 ?_) c5 <;> constructor <;> simp <;> linarith
  · change Fin 4 at v; show c ≤ (PM η H v).a * (PM η H (v+1)).b - (PM η H v).b * (PM η H (v+1)).a
    fin_cases v <;> simp [PM] <;> linarith
  · change Fin 4 at v; show c ≤ |(PM η H v).a|
    fin_cases v <;> simp [PM, ae] <;> linarith
  · rw [abs_of_pos (by positivity)]; exact c6
  · change Fin 4 at v; show c ≤ (PM η H v).a * 1 + (PM η H v).b * 0 + (PM η H v).Z * _ + _ * ((PM η H v).Y * 0) + _ * ((PM η H v).X * 1)
    have : H * ((1+η)/H) = 1+η := by field_simp
    fin_cases v <;> simp [PM, this] <;> linarith
end Crumple.Mi
