import Crumple2.Net
/-! # Replacement of all vertices: the pieces agree -/
open Real Set Filter Topology MeasureTheory
open scoped InnerProductSpace ENNReal
noncomputable section
namespace Crumple
open Crumple.Star

namespace Star
variable {S : Star} {θ l c : ℝ}
/-- a point of the fan which is off the center and close to a real ray is on the right side -/
lemma CB.strip_pos (H : S.CB c θ l) (hc : 0 < c) {v : S.V} (hv : S.real v) {x : E2} {W : ℝ} (hW : 4 * c⁻¹ * c⁻¹ * c⁻¹ * W ≤ c/8)
    (h1 : |(H.val.F v).y x| ≤ W) (hx : x ∈ S.Sec l v ∨ x ∈ S.Sec l (S.pv v)) (hg : 3/16 ≤ H.val.gau x) : 0 ≤ (H.val.F v).s x := by
  have l0 := H.val.l0
  have ic : 0 < c⁻¹ := by positivity
  have p0 : 0 < ‖ph l (S.P v)‖ := norm_pos_iff.2 (H.val.p0 v)
  have W0 : 0 ≤ W := (abs_nonneg _).trans h1
  have c1 : c ≤ 1 := by
    have a := H.a0 v hv; have b := (H.bd v).1
    have : c * c ≤ 1 := by have := mul_le_mul_of_nonneg_right (a.trans b) hc.le; rwa [inv_mul_cancel₀ hc.ne'] at this
    nlinarith
  have W1 : 2 * c⁻¹ * c⁻¹ * W ≤ 1/16 := by
    have : 4 * c⁻¹ * c⁻¹ * c⁻¹ * W = 2 * c⁻¹ * (2 * c⁻¹ * c⁻¹ * W) := by ring
    rw [this] at hW
    have i1 : 1 ≤ c⁻¹ := (one_le_inv₀ hc).2 c1
    have : 0 ≤ 2 * c⁻¹ * c⁻¹ * W := by positivity
    nlinarith
  have g : l * c ≤ ‖ph l (S.P v)‖ := by
    have := PiLp.norm_apply_le (ph l (S.P v)) 0
    refine le_trans ?_ this
    show _ ≤ |l * (S.P v).a|
    rw [abs_mul, abs_of_pos l0]; exact mul_le_mul_of_nonneg_left (H.a0 v hv) l0.le
  -- general estimate
  have key : ∀ (q : E2) (α γ D : ℝ), 0 ≤ γ → 3/16 ≤ α + γ → ‖q‖ ≤ 2 * c⁻¹ * l → l * c ≤ D → x = α • ph l (S.P v) + γ • q → γ * D ≤ ‖ph l (S.P v)‖ * W →
      0 ≤ (H.val.F v).s x := by
    intro q α γ D hγ hg hq hD e hW'
    have a1 : γ ≤ 2 * c⁻¹ * c⁻¹ * W := by
      have b1 : γ * (l * c) ≤ 2 * c⁻¹ * l * W := (mul_le_mul_of_nonneg_left hD hγ).trans (hW'.trans (mul_le_mul_of_nonneg_right (H.ph_le hc v) W0))
      have : 2 * c⁻¹ * l * W = (2 * c⁻¹ * c⁻¹ * W) * (l * c) := by field_simp
      rw [this] at b1; exact le_of_mul_le_mul_right b1 (by positivity)
    have a2 : 1/8 ≤ α := by linarith
    have s1 := F_s H.val v x
    have s2 : ⟪x, ph l (S.P v)⟫_ℝ = α * ‖ph l (S.P v)‖^2 + γ * ⟪q, ph l (S.P v)⟫_ℝ := by
      rw [e, inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
    have s3 := (abs_le.1 (abs_real_inner_le_norm q (ph l (S.P v)))).1
    have s4 : γ * ‖q‖ ≤ l * (c/8) := by
      calc _ ≤ (2 * c⁻¹ * c⁻¹ * W) * (2 * c⁻¹ * l) := mul_le_mul a1 hq (norm_nonneg _) (by positivity)
        _ = l * (4 * c⁻¹ * c⁻¹ * c⁻¹ * W) := by ring
        _ ≤ _ := by gcongr
    have s5 : l * (c/8) ≤ α * ‖ph l (S.P v)‖ := by nlinarith
    have s6 : 0 ≤ (H.val.F v).s x * ‖ph l (S.P v)‖ := by
      rw [s1, s2]
      have := mul_le_mul_of_nonneg_left s3 hγ
      nlinarith
    exact nonneg_of_mul_nonneg_left s6 p0
  have ar : ∀ w, l * c ≤ det2 (ph l (S.P w)) (ph l (S.P (S.nx w))) := fun w => by rw [det_ph]; exact mul_le_mul_of_nonneg_left (H.ar w) l0.le
  have yd : |det2 (ph l (S.P v)) x| ≤ ‖ph l (S.P v)‖ * W := by
    rw [F_y, abs_mul, abs_of_pos (inv_pos.2 p0), inv_mul_le_iff₀ p0] at h1; exact h1
  rcases hx with hx | hx
  · obtain ⟨α, a, γ, b, e⟩ := hx
    rw [H.val.gau_eq ⟨α, a, γ, b, e⟩, lg_of H.val e] at hg
    refine key _ α γ _ b hg (H.ph_le hc _) (ar v) e ?_
    have := (le_abs_self _).trans yd
    rwa [e, (det2_lin _ _ _ _).1] at this
  · obtain ⟨γ, b, α, a, e⟩ := hx
    rw [H.val.gau_eq ⟨γ, b, α, a, e⟩, lg_of H.val e] at hg
    rw [nx_pv] at e
    refine key _ α γ _ b (by linarith) (H.ph_le hc (S.pv v)) (ar (S.pv v)) (by rw [e]; abel) ?_
    rw [nx_pv]
    have := (neg_abs_le _).trans' (neg_le_neg yd)
    have e2 : det2 (ph l (S.P v)) x = - (γ * det2 (ph l (S.P (S.pv v))) (ph l (S.P v))) := by rw [e]; simp [det2]; ring
    rw [e2] at this; linarith
end Star

/-- smallness of the strips and of the centers -/
structure Small (c W η : ℝ) : Prop where
  thin : Thin c W η
  a : 4 * c⁻¹ * c⁻¹ * c⁻¹ * W ≤ c/8
  b : 4 * c⁻¹ * c⁻¹ * c⁻¹ * W ≤ 1/64
  b' : 4 * c⁻¹ * c⁻¹ * W ≤ 1/64
  e : 4 * c⁻¹ * c⁻¹ * η ≤ 1/8
  η0 : 0 ≤ η

namespace Net
variable {c θ : ℝ} {K : E2 → E3} {Λ : Set E2} (N : Net c θ K Λ)
/-- data of the replacement -/
structure Rpl (M η : ℝ) (ω : N.W → ℝ) (U : N.W → E2 → E3) : Prop where
  hc : 0 < c
  hM : 0 < M
  ω0 : ∀ w, 0 ≤ ω w
  small : ∀ w, Small c (36 * M * ω w) η
  out : ∀ w, (N.cb w).val.Out M (ω w) η (U w)
  comp : ∀ w v, (N.T w).real v → (N.A w).t * (ω w * (N.T w).κ v) = (N.A (N.nb w v)).t * (ω (N.nb w v) * (N.T (N.nb w v)).κ (N.bk w v))

lemma zinv_lin (A : Sim) (p : E2) (α : ℝ) : A.zinv (α • p) = (1-α) • A.zinv 0 + α • A.zinv p := by
  unfold Sim.zinv; rw [smul_zero, map_zero, add_zero, map_smul, map_smul, map_smul]; module

namespace Rpl
variable {N} {M η : ℝ} {ω : N.W → ℝ} {U : N.W → E2 → E3} (R : N.Rpl M η ω U)
include R
lemma nbox {w : N.W} {x : E2} (h : N.b w x < 7/8) : (N.A w).z x ∉ box (N.l' w) η := fun k => by
  have := (N.cb w).gau_box R.hc (R.small w).η0 k
  have := (R.small w).e
  unfold b at h; linarith
/-- value of the replaced map in a strip -/
lemma strip_val {w : N.W} {v : (N.T w).V} (hv : (N.T w).real v) {x : E2} (hb : N.b w x < 7/8)
    (hy : |((N.cb w).val.F v).y ((N.A w).z x)| ≤ ((N.cb w).val.F v).hw M (ω w * (N.T w).κ v)) (hs : 0 ≤ ((N.cb w).val.F v).s ((N.A w).z x)) :
    (N.A w).act (U w) x = (N.E w v).BE M ((N.A w).t * (ω w * (N.T w).κ v)) x := by
  have H := N.cb w
  have nb := R.nbox hb
  show _ = ((N.A w).fold _).BE M _ x
  rw [Sim.fold_BE (N.or w)]
  unfold Sim.act
  congr 3
  rcases H.strip_sec R.hc hv (R.small w).thin (hy.trans (H.hw_le R.hc R.hM (R.ω0 w) hv)) nb hs with k | k
  · exact (R.out w _ _ k nb).1 hv hy
  · have := (R.out w _ _ k nb).2.1
    rw [nx_pv] at this; exact this hv hy

/-- either one is in the strip of a fold, and the other end is close, or nothing was changed -/
lemma dich {w : N.W} {x : E2} (h1 : 3/16 ≤ N.b w x) (h2 : N.b w x ≤ 13/16) :
    (∃ v, (N.T w).real v ∧ |((N.cb w).val.F v).y ((N.A w).z x)| ≤ ((N.cb w).val.F v).hw M (ω w * (N.T w).κ v) ∧
      0 ≤ ((N.cb w).val.F v).s ((N.A w).z x) ∧ 0 ≤ (N.E (N.nb w v) (N.bk w v)).s x ∧ 1 - N.b w x - 1/32 ≤ N.b (N.nb w v) x ∧ w ≠ N.nb w v) ∨
    (N.A w).act (U w) x = K x := by
  have H := N.cb w
  have hc := R.hc
  have ic : 0 < c⁻¹ := by positivity
  have nb := R.nbox (show N.b w x < 7/8 by linarith)
  set z := (N.A w).z x with hz
  have hsec := H.val.sec_mem z
  set v0 := H.val.sec z
  have gz : H.val.gau z = 1 - N.b w x := by unfold b; ring
  have S := R.small w
  have W0 : 0 ≤ 36 * M * ω w := by have := R.ω0 w; have := R.hM; positivity
  -- the strip of a ray
  have main : ∀ v, (N.T w).real v → (z ∈ (N.T w).Sec (N.l' w) v ∨ z ∈ (N.T w).Sec (N.l' w) ((N.T w).pv v)) →
      |(H.val.F v).y z| ≤ (H.val.F v).hw M (ω w * (N.T w).κ v) → 0 ≤ (H.val.F v).s z ∧ 0 ≤ (N.E (N.nb w v) (N.bk w v)).s x ∧
        1 - N.b w x - 1/32 ≤ N.b (N.nb w v) x ∧ w ≠ N.nb w v := by
    intro v hv hs hy
    have hy' := hy.trans (H.hw_le hc R.hM (R.ω0 w) hv)
    have s0 := H.strip_pos hc hv S.a hy' hs (by rw [gz]; linarith)
    obtain ⟨α, α0, a1, a2, a3⟩ := H.strip_gau hc hy' s0
    have a1' := abs_le.1 (a1.trans S.b')
    rw [gz] at a1'
    have ne : w ≠ N.nb w v := fun e => by
      have p1 := N.nb_pos w v hv
      rw [← e] at p1
      have := congrArg (N.A w).z p1
      rw [Sim.z_zinv, Sim.z_zinv] at this; exact H.val.p0 v this
    refine ⟨s0, ?_, ?_, ne⟩
    · have rv := N.rev hc w hv
      rw [rv.es]
      have e1 : (N.E w v).s x = (N.A w).t * (H.val.F v).s z := Sim.fold_s _ _
      have e2 : (N.E w v).s (N.E (N.nb w v) (N.bk w v)).x0 = (N.A w).t * ‖ph (N.l' w) ((N.T w).P v)‖ := by
        have : (N.E (N.nb w v) (N.bk w v)).x0 = (N.A w).zinv (ph (N.l' w) ((N.T w).P v)) := (N.nb_pos w v hv).symm
        rw [this]; refine (Sim.fold_s _ _).trans ?_
        rw [Sim.z_zinv]; congr 1
        have p0 : ‖ph (N.l' w) ((N.T w).P v)‖ ≠ 0 := norm_ne_zero_iff.2 (H.val.p0 v)
        have := F_s H.val v (ph (N.l' w) ((N.T w).P v))
        rw [real_inner_self_eq_norm_sq, sq] at this
        exact mul_right_cancel₀ p0 this
      have e3 : (H.val.F v).s z = α * ‖ph (N.l' w) ((N.T w).P v)‖ := by
        have := congrArg norm a3
        rwa [norm_smul, norm_smul, (H.val.F v).he, mul_one, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg s0, abs_of_nonneg α0] at this
      rw [e1, e2, e3]
      have p0 := norm_nonneg (ph (N.l' w) ((N.T w).P v))
      have t0 := (N.A w).t0
      have : α ≤ 1 := by linarith
      have := mul_nonneg t0.le (mul_nonneg (sub_nonneg.2 this) p0)
      linarith
    · -- the hat function of the neighbour at the projected point
      set u := N.nb w v
      set x0 := (N.A w).zinv (α • ph (N.l' w) ((N.T w).P v)) with hx0
      have q : (N.A u).z x0 = (1-α) • ph (N.l' u) ((N.T u).P (N.bk w v)) := by
        have : x0 = (N.A u).zinv ((1-α) • ph (N.l' u) ((N.T u).P (N.bk w v))) := by
          rw [hx0, zinv_lin, zinv_lin, N.nb_pos w v hv, N.bk_pos w v hv]; module
        rw [this, Sim.z_zinv]
      have q1 : N.b u x0 = α := by
        unfold b; rw [q, (N.cb u).val.gau_ray _ (by linarith)]; ring
      have q2 := N.b_lip hc u x x0
      have q3 : ‖x - x0‖ ≤ (N.A w).t * (36 * M * ω w) := by
        have : ‖x - x0‖ = (N.A w).t * ‖z - α • ph (N.l' w) ((N.T w).P v)‖ := by
          have := (N.A w).z_dist x x0
          rw [hx0, Sim.z_zinv, ← hx0] at this
          rw [this, ← mul_assoc, mul_inv_cancel₀ (N.A w).t0.ne', one_mul]
        rw [this]; exact mul_le_mul_of_nonneg_left a2 (N.A w).t0.le
      have q4 : (N.A u).t⁻¹ * ‖x - x0‖ ≤ c⁻¹ * (36 * M * ω w) := by
        rw [inv_mul_le_iff₀ (N.A u).t0]
        refine q3.trans ?_
        have := mul_le_mul_of_nonneg_right (N.ratio w v hv) W0
        linarith
      have q5 : 4 * c⁻¹ * c⁻¹ * ((N.A u).t⁻¹ * ‖x - x0‖) ≤ 1/64 := by
        refine le_trans (mul_le_mul_of_nonneg_left q4 (by positivity)) (le_trans (le_of_eq ?_) S.b); ring
      have := (abs_le.1 (q2.trans q5)).1
      rw [q1] at this; linarith
  obtain ⟨o1, o2, o3⟩ := R.out w v0 z hsec nb
  by_cases c1 : (N.T w).real v0 ∧ |(H.val.F v0).y z| ≤ (H.val.F v0).hw M (ω w * (N.T w).κ v0)
  · exact Or.inl ⟨v0, c1.1, c1.2, main v0 c1.1 (Or.inl hsec) c1.2⟩
  by_cases c2 : (N.T w).real ((N.T w).nx v0) ∧ |(H.val.F ((N.T w).nx v0)).y z| ≤ (H.val.F ((N.T w).nx v0)).hw M (ω w * (N.T w).κ ((N.T w).nx v0))
  · exact Or.inl ⟨_, c2.1, c2.2, main _ c2.1 (Or.inr (by rw [pv_nx]; exact hsec)) c2.2⟩
  right
  have := o3 (fun r => not_le.1 fun k => c1 ⟨r, k⟩) (fun r => not_le.1 fun k => c2 ⟨r, k⟩)
  rw [N.cone w x (by rw [← hz, gz]; linarith)]
  unfold Sim.act; rw [← hz, this, H.val.cone_eq hsec]

/-- if there is no strong neighbour nothing was changed -/
lemma eqK {w : N.W} {x : E2} (h1 : 3/16 ≤ N.b w x) (h2 : ∀ u, N.b u x ≤ 3/8) : (N.A w).act (U w) x = K x := by
  rcases R.dich h1 (by linarith [h2 w]) with ⟨v, -, -, -, -, k, -⟩ | k
  · linarith [h2 w, h2 (N.nb w v)]
  · exact k

lemma agree_aux {w u : N.W} (hwu : w ≠ u) {x : E2} (h1 : 3/16 ≤ N.b w x) (h2 : 3/16 ≤ N.b u x) :
    (N.A w).act (U w) x = K x ∨ (N.A w).act (U w) x = (N.A u).act (U u) x := by
  have p := N.pou2 hwu x
  have m1 := le_max_right 0 (N.b w x)
  have m2 := le_max_right 0 (N.b u x)
  rcases R.dich h1 (by linarith) with ⟨v, hv, hy, hs, hs', hb, ne⟩ | k
  · right
    have e : u = N.nb w v := by
      by_contra k
      have := N.pou3 hwu ne k x
      have := le_max_right 0 (N.b (N.nb w v) x)
      linarith
    subst e
    have rv := N.rev R.hc w hv
    have cp := R.comp w v hv
    have tw := (N.A w).t0; have tu := (N.A (N.nb w v)).t0
    rw [R.strip_val hv (by linarith) hy hs, R.strip_val (N.bk_real w v hv) (by linarith) ?_ ?_, ← cp, rv.BE R.hM.le]
    · have e1 := Sim.fold_y (N.or w) ((N.cb w).val.F v) x
      have e2 := Sim.fold_y (N.or (N.nb w v)) ((N.cb (N.nb w v)).val.F (N.bk w v)) x
      have e3 := rv.ey x
      have e4 := rv.φ
      change ((N.A (N.nb w v)).fold _).y x = - ((N.A w).fold _).y x at e3
      change ((N.A (N.nb w v)).fold _).φ = ((N.A w).fold _).φ at e4
      rw [Sim.fold_φ (N.or _), Sim.fold_φ (N.or _)] at e4
      rw [e1, e2] at e3
      refine le_of_mul_le_mul_left ?_ tu
      rw [← abs_of_pos tu, ← abs_mul, e3, abs_neg, abs_mul, abs_of_pos tw, abs_of_pos tu]
      refine (mul_le_mul_of_nonneg_left hy tw.le).trans (le_of_eq ?_)
      unfold Fold.hw; rw [e4]; linear_combination (Prof.WW M ((N.cb w).val.F v).φ) * cp
    · have := Sim.fold_s (𝒮 := N.A (N.nb w v)) ((N.cb (N.nb w v)).val.F (N.bk w v)) x
      have hs2 : 0 ≤ ((N.A (N.nb w v)).fold ((N.cb (N.nb w v)).val.F (N.bk w v))).s x := hs'
      rw [this] at hs2; exact nonneg_of_mul_nonneg_right hs2 tu
  · exact Or.inl k
/-- two replaced maps agree where both hat functions are not small -/
lemma agree (w u : N.W) {x : E2} (h1 : 3/16 ≤ N.b w x) (h2 : 3/16 ≤ N.b u x) : (N.A w).act (U w) x = (N.A u).act (U u) x := by
  by_cases e : w = u
  · rw [e]
  rcases R.agree_aux e h1 h2 with a | a
  · rcases R.agree_aux (Ne.symm e) h2 h1 with b | b
    · rw [a, b]
    · exact b.symm
  · exact a
end Rpl
end Net
end Crumple
