import Crumple2.StripC
import Crumple2.Hol
import Crumple2.Iter
/-! # The rays of a star, none of them vertical -/
open Real Set Filter Topology MeasureTheory
open scoped InnerProductSpace
noncomputable section
namespace Crumple
open Crumple.Star Casc

/-- the scalar product with a vector of the apex -/
lemma bf_hem (μ ν : ℝ) (P C : L5) (h : C.a = 0) (h' : C.b = 0) : bf μ ν P C = P.a*C.X + P.b*C.Y + P.Z*C.Z + μ*(P.Y*C.Y) + ν*(P.X*C.X) := by
  unfold bf; rw [h, h']; ring
open Classical in
/-- directions: small horizontal components are removed on flat rays -/
def Qs' (S : Star) (c : ℝ) (v : S.V) : L5 := if |(S.P v).a| < c^5/32 then cb 1 (S.P v) (c^3/8) (S.P (S.nx v)) else S.P v
lemma ph_cb (l s h : ℝ) (P Q : L5) : ph l (cb s P h Q) = s • ph l P + h • ph l Q := by unfold ph cb; ext i; fin_cases i <;> simp [pt]; ring
lemma sp_cb (b l s h : ℝ) (P Q : L5) : Casc.sp b l (cb s P h Q) = s • Casc.sp b l P + h • Casc.sp b l Q := by unfold Casc.sp cb; ext i; fin_cases i <;> simp <;> ring
lemma d2_det (l : ℝ) (P Q : L5) : det2 (ph l P) (ph l Q) = l * d2 P Q := by simp [det2, ph, pt, d2]; ring

structure RS (A θ l : ℝ) {V : Type} [Fintype V] (nx : Equiv.Perm V) (real : V → Prop) (Q : V → L5) (L : V → E2 →ₗᵢ[ℝ] E3) (C : L5) : Prop where
  A1 : 1 ≤ A
  θ0 : 0 < θ
  θ1 : θ ≤ 1
  l1 : 1 ≤ l
  card : (Fintype.card V : ℝ) ≤ A
  bd : ∀ v, |(Q v).a| ≤ A ∧ |(Q v).b| ≤ A ∧ |(Q v).X| ≤ A ∧ |(Q v).Y| ≤ A ∧ |(Q v).Z| ≤ A
  a0 : ∀ v, 1 ≤ A * |(Q v).a|
  ar : ∀ v, 1 ≤ A * d2 (Q v) (Q (nx v))
  LQ : ∀ v, L v (ph l (Q v)) = Casc.sp θ l (Q v)
  LQ' : ∀ v, L v (ph l (Q (nx v))) = Casc.sp θ l (Q (nx v))
  flat : ∀ v, ¬ real v → L v = L (nx.symm v)
  Ca : C.a = 0
  Cb : C.b = 0
  CB : |C.X| ≤ A ∧ |C.Y| ≤ A ∧ |C.Z| ≤ A
  hem : ∀ v, 1 ≤ A * bf (θ^2) (θ^2/l^2) (Q v) C
  w : ∃ w v0, 0 < det2 (ph l (Q v0)) w ∧ 0 < det2 w (ph l (Q (nx v0))) ∧ ∀ v ≠ v0, det2 (ph l (Q v)) w < 0 ∨ det2 w (ph l (Q (nx v))) < 0

lemma d2_cb_r (s h : ℝ) (P Q R : L5) : d2 P (cb s Q h R) = s * d2 P Q + h * d2 P R := by unfold d2 cb; ring
lemma d2_cb_l (s h : ℝ) (P Q R : L5) : d2 (cb s Q h R) P = s * d2 Q P + h * d2 R P := by unfold d2 cb; ring
lemma d2_self (P : L5) : d2 P P = 0 := by unfold d2; ring
section
variable {S : Star} {c θ l : ℝ} (H : S.Cls c θ l) (c0 : 0 < c)
include H c0
lemma cls_c1 : c ≤ 1 := by obtain ⟨v, -⟩ := H.ex; exact (H.κ0 v).1.trans (H.κ0 v).2
lemma shift_nx {v : S.V} (h : |(S.P v).a| < c^5/32) : c^2/2 ≤ |(S.P (S.nx v)).a| := by
  have c1 := cls_c1 H c0
  have a := H.ar v
  obtain ⟨-, b1, -⟩ := H.bd v; obtain ⟨-, b2, -⟩ := H.bd (S.nx v)
  have ic : 0 < c⁻¹ := by positivity
  have e1 : (S.P v).a * (S.P (S.nx v)).b ≤ c^5/32 * c⁻¹ := (le_abs_self _).trans (by rw [abs_mul]; gcongr)
  have e2 : -((S.P v).b * (S.P (S.nx v)).a) ≤ c⁻¹ * |(S.P (S.nx v)).a| := (neg_le_abs _).trans (by rw [abs_mul]; gcongr)
  have : c ≤ c^5/32 * c⁻¹ + c⁻¹ * |(S.P (S.nx v)).a| := by linarith
  have k : c * c ≤ c^5/32 + |(S.P (S.nx v)).a| := by
    have := mul_le_mul_of_nonneg_left this c0.le
    calc _ ≤ _ := this
      _ = _ := by field_simp
  have : c^5 ≤ c^2 := pow_le_pow_of_le_one c0.le c1 (by norm_num)
  nlinarith
lemma shift_nx' {v : S.V} (h : |(S.P v).a| < c^5/32) : Qs' S c (S.nx v) = S.P (S.nx v) := by
  have c1 := cls_c1 H c0
  have : c^5 ≤ c^2 := pow_le_pow_of_le_one c0.le c1 (by norm_num)
  unfold Qs'; rw [if_neg]; push Not; have := shift_nx H c0 h; nlinarith [pow_pos c0 2]
lemma real_Q {v : S.V} (h : S.real v) : Qs' S c v = S.P v := by
  have c1 := cls_c1 H c0
  have : c^5 ≤ c := by simpa using pow_le_pow_of_le_one c0.le c1 (show 1 ≤ 5 by norm_num)
  unfold Qs'; rw [if_neg]; push Not; have := H.a0 v h; linarith
lemma small_flat {v : S.V} (h : |(S.P v).a| < c^5/32) : ¬ S.real v := fun r => by
  have c1 := cls_c1 H c0
  have : c^5 ≤ c := by simpa using pow_le_pow_of_le_one c0.le c1 (show 1 ≤ 5 by norm_num)
  linarith [H.a0 v r]
lemma d2_bd (u v : S.V) : |d2 (S.P u) (S.P v)| ≤ 2 * (c⁻¹ * c⁻¹) := by
  obtain ⟨a1, b1, -⟩ := H.bd u; obtain ⟨a2, b2, -⟩ := H.bd v
  have ic : 0 < c⁻¹ := by positivity
  unfold d2
  calc _ ≤ |(S.P u).a * (S.P v).b| + |(S.P u).b * (S.P v).a| := abs_sub _ _
    _ ≤ c⁻¹ * c⁻¹ + c⁻¹ * c⁻¹ := by rw [abs_mul, abs_mul]; gcongr
    _ = _ := by ring
/-- the second directions are still inside -/
lemma Q_cases (v : S.V) : (|(S.P v).a| < c^5/32 ∧ Qs' S c v = cb 1 (S.P v) (c^3/8) (S.P (S.nx v)) ∧ Qs' S c (S.nx v) = S.P (S.nx v)) ∨
    (Qs' S c v = S.P v ∧ (Qs' S c (S.nx v) = S.P (S.nx v) ∨ (|(S.P (S.nx v)).a| < c^5/32 ∧ Qs' S c (S.nx v) = cb 1 (S.P (S.nx v)) (c^3/8) (S.P (S.nx (S.nx v)))))) := by
  by_cases h : |(S.P v).a| < c^5/32
  · exact .inl ⟨h, by unfold Qs'; rw [if_pos h], shift_nx' H c0 h⟩
  · refine .inr ⟨by unfold Qs'; rw [if_neg h], ?_⟩
    by_cases h' : |(S.P (S.nx v)).a| < c^5/32
    · exact .inr ⟨h', by unfold Qs'; rw [if_pos h']⟩
    · exact .inl (by unfold Qs'; rw [if_neg h'])
lemma eps_d2 (u v : S.V) : |c^3/8 * d2 (S.P u) (S.P v)| ≤ c/4 := by
  have c1 := cls_c1 H c0
  rw [abs_mul, abs_of_pos (by positivity)]
  calc _ ≤ c^3/8 * (2 * (c⁻¹ * c⁻¹)) := by gcongr; exact d2_bd H c0 u v
    _ = _ := by field_simp; norm_num
lemma Q_ar (v : S.V) : 3*c/4 ≤ d2 (Qs' S c v) (Qs' S c (S.nx v)) := by
  have a : c ≤ d2 (S.P v) (S.P (S.nx v)) := H.ar v
  rcases Q_cases H c0 v with ⟨-, h1, h2⟩ | ⟨h1, h2 | ⟨-, h2⟩⟩
  · rw [h1, h2, d2_cb_l, d2_self]; linarith
  · rw [h1, h2]; linarith
  · rw [h1, h2, d2_cb_r]; linarith [(abs_le.1 (eps_d2 H c0 v (S.nx (S.nx v)))).1]
lemma Q_w [Nonempty S.V] : ∃ w v0, 0 < det2 (ph l (Qs' S c v0)) w ∧ 0 < det2 w (ph l (Qs' S c (S.nx v0))) ∧
    ∀ v ≠ v0, det2 (ph l (Qs' S c v)) w < 0 ∨ det2 w (ph l (Qs' S c (S.nx v))) < 0 := by
  have h := H.val
  have c1 := cls_c1 H c0
  have e0 : 0 < c^3/8 := by positivity
  have e1 : c^3/8 ≤ 1/8 := by have := pow_le_one₀ (n := 3) c0.le c1; linarith
  let v0 : S.V := Classical.arbitrary _
  set W : L5 := cb 2 (S.P v0) 1 (S.P (S.nx v0)) with hW
  have a0 := H.ar v0
  have wW : ph l W = (2:ℝ) • ph l (S.P v0) + (1:ℝ) • ph l (S.P (S.nx v0)) := ph_cb _ _ _ _ _
  -- uniqueness for the old sectors
  have old : ∀ v, 0 ≤ d2 (S.P v) W → 0 ≤ d2 W (S.P (S.nx v)) → v = v0 := fun v k1 k2 => by
    obtain ⟨α, a, β, b, e⟩ := (sec_iff h v (ph l W)).2 ⟨by rw [d2_det]; exact mul_nonneg h.l0.le k1, by rw [d2_det]; exact mul_nonneg h.l0.le k2⟩
    have k := h.one v v0 α a β b 2 (by norm_num) 1 (by norm_num) (e.symm.trans wW)
    by_contra n
    have x1 := DFunLike.congr_fun k v0
    have x2 := DFunLike.congr_fun k (S.nx v0)
    have n0 := nx_ne h v0
    simp only [Finsupp.add_apply, Finsupp.single_apply, if_true, n0, n0.symm, n, if_false, zero_add, add_zero] at x1 x2
    have y1 : S.nx v = v0 := by by_contra q; rw [if_neg (Ne.symm n), if_neg (Ne.symm q)] at x1; norm_num at x1
    have y2 : v = S.nx v0 := by
      by_contra q; rw [if_neg (Ne.symm q), y1, if_neg n0] at x2; norm_num at x2
    have := H.ar v; rw [y1, y2] at this; nlinarith
  refine ⟨ph l W, v0, ?_, ?_, fun v hv => ?_⟩
  · rw [d2_det]; refine mul_pos h.l0 ?_
    have : c ≤ d2 (S.P v0) (S.P (S.nx v0)) := a0
    rcases Q_cases H c0 v0 with ⟨-, h1, -⟩ | ⟨h1, -⟩ <;> rw [h1, hW]
    · rw [d2_cb_l, d2_cb_r, d2_cb_r, d2_self, d2_self, show d2 (S.P (S.nx v0)) (S.P v0) = -d2 (S.P v0) (S.P (S.nx v0)) by unfold d2; ring]
      nlinarith
    · rw [d2_cb_r, d2_self]; linarith
  · rw [d2_det]; refine mul_pos h.l0 ?_
    have : c ≤ d2 (S.P v0) (S.P (S.nx v0)) := a0
    have g : ∀ u, d2 W (cb 1 (S.P (S.nx v0)) (c^3/8) (S.P u)) = 2 * d2 (S.P v0) (S.P (S.nx v0)) + 2 * (c^3/8 * d2 (S.P v0) (S.P u)) + c^3/8 * d2 (S.P (S.nx v0)) (S.P u) := fun u => by
      rw [hW]; unfold d2 cb; ring
    rcases Q_cases H c0 v0 with ⟨-, -, h1⟩ | ⟨-, h1 | ⟨-, h1⟩⟩ <;> rw [h1]
    · rw [hW, d2_cb_l, d2_self]; linarith
    · rw [hW, d2_cb_l, d2_self]; linarith
    · rw [g]; linarith [(abs_le.1 (eps_d2 H c0 v0 (S.nx (S.nx v0)))).1, (abs_le.1 (eps_d2 H c0 (S.nx v0) (S.nx (S.nx v0)))).1]
  · by_contra q; push Not at q
    rw [d2_det, d2_det] at q
    have q1 := nonneg_of_mul_nonneg_right q.1 h.l0
    have q2 := nonneg_of_mul_nonneg_right q.2 h.l0
    -- identities of three vectors
    have av : c ≤ d2 (S.P v) (S.P (S.nx v)) := H.ar v
    rcases Q_cases H c0 v with ⟨-, h1, h2⟩ | ⟨h1, h2 | ⟨-, h2⟩⟩
    · rw [h1, d2_cb_l] at q1; rw [h2] at q2
      have : d2 (S.P (S.nx v)) W = - d2 W (S.P (S.nx v)) := by unfold d2; ring
      exact hv (old v (by rw [this] at q1; nlinarith) q2)
    · rw [h1] at q1; rw [h2] at q2; exact hv (old v q1 q2)
    · rw [h1] at q1; rw [h2, d2_cb_r] at q2
      by_cases k : 0 ≤ d2 W (S.P (S.nx v))
      · exact hv (old v q1 k)
      push Not at k
      have an : c ≤ d2 (S.P (S.nx v)) (S.P (S.nx (S.nx v))) := H.ar (S.nx v)
      have k1 : 0 ≤ d2 (S.P (S.nx v)) W := by
        have : d2 (S.P (S.nx v)) W = - d2 W (S.P (S.nx v)) := by unfold d2; ring
        linarith
      have k2 : 0 ≤ d2 W (S.P (S.nx (S.nx v))) := by nlinarith
      have hn := old (S.nx v) k1 k2
      have g : d2 W (S.P (S.nx v)) = - d2 (S.P v0) (S.P (S.nx v0)) := by
        rw [hn, hW]; unfold d2 cb; ring
      have g' : d2 W (S.P (S.nx (S.nx v))) = 2 * d2 (S.P v0) (S.P (S.nx v0)) := by rw [hn, hW]; unfold d2 cb; ring
      rw [g, g'] at q2
      have : c ≤ d2 (S.P v0) (S.P (S.nx v0)) := a0
      nlinarith
end
/-- every star of a class has a system of rays -/
theorem ray_sys {S : Star} {c θ l : ℝ} (H : S.Cls c θ l) (c0 : 0 < c) : ∃ C, RS (32/c^5) θ l S.nx S.real (Qs' S c) H.val.L C := by
  obtain ⟨C, C1, C2, C3, C4, C5, hem⟩ := H.hem
  have c1 := cls_c1 H c0
  have h := H.val
  have ic : 0 < c⁻¹ := by positivity
  have p5 : c^5 ≤ 1 := pow_le_one₀ c0.le c1
  have p3 : c^3 ≤ 1 := pow_le_one₀ c0.le c1
  have p51 : c^5 ≤ c := by simpa using pow_le_pow_of_le_one c0.le c1 (show 1 ≤ 5 by norm_num)
  have A2 : 2 * c⁻¹ ≤ 32/c^5 := by
    rw [le_div_iff₀ (by positivity)]
    calc 2 * c⁻¹ * c^5 = 2 * c^4 := by field_simp
      _ ≤ 32 := by have := pow_le_one₀ (n := 4) c0.le c1; linarith
  have A0 : 0 < 32/c^5 := by positivity
  have low : ∀ x, c^5/32 ≤ x → 1 ≤ 32/c^5 * x := fun x hx => by
    calc (1:ℝ) = 32/c^5 * (c^5/32) := by field_simp
      _ ≤ _ := by gcongr
  haveI : Nonempty S.V := let ⟨v, _⟩ := H.ex; ⟨v⟩
  refine ⟨C, ?_, h.θ0, H.θ1, H.l1, H.card.trans (by linarith), fun v => ?_, fun v => low _ ?_, fun v => low _ (by linarith [Q_ar H c0 v]), fun v => ?_, fun v => ?_, H.flat, C1, C2,
    ⟨by linarith, by linarith, by linarith⟩, fun v => low _ ?_, Q_w H c0⟩
  · rw [le_div_iff₀ (by positivity)]; linarith
  · obtain ⟨a1, a2, a3, a4, a5⟩ := H.bd v; obtain ⟨b1, b2, b3, b4, b5⟩ := H.bd (S.nx v)
    have t : ∀ x y : ℝ, |x| ≤ c⁻¹ → |y| ≤ c⁻¹ → |1 * x + c^3/8 * y| ≤ 32/c^5 := fun x y hx hy => by
      refine le_trans ?_ A2
      calc _ ≤ |1*x| + |c^3/8*y| := abs_add_le _ _
        _ = |x| + c^3/8*|y| := by rw [one_mul, abs_mul, abs_of_pos (by positivity : 0 < c^3/8)]
        _ ≤ c⁻¹ + 1*c⁻¹ := by gcongr; linarith
        _ = _ := by ring
    unfold Qs'; split_ifs
    · exact ⟨t _ _ a1 b1, t _ _ a2 b2, t _ _ a3 b3, t _ _ a4 b4, t _ _ a5 b5⟩
    · exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
  · by_cases k : |(S.P v).a| < c^5/32
    · have n := shift_nx H c0 k
      unfold Qs'; rw [if_pos k]; show _ ≤ |1 * _ + c^3/8 * _|
      have := abs_sub_abs_le_abs_sub (c^3/8 * (S.P (S.nx v)).a) (-(1 * (S.P v).a))
      rw [abs_neg, one_mul, sub_neg_eq_add, add_comm, abs_mul, abs_of_pos (by positivity : 0 < c^3/8)] at this
      have : c^3/8 * (c^2/2) ≤ c^3/8 * |(S.P (S.nx v)).a| := by gcongr
      rw [one_mul]; nlinarith
    · unfold Qs'; rw [if_neg k]; exact not_lt.1 k
  · rcases Q_cases H c0 v with ⟨-, h1, -⟩ | ⟨h1, -⟩ <;> rw [h1]
    · rw [ph_cb, sp_cb, map_add, map_smul, map_smul, h.L1, h.L2]
    · exact h.L1 v
  · rcases Q_cases H c0 v with ⟨-, -, h1⟩ | ⟨-, h1 | ⟨k, h1⟩⟩ <;> rw [h1]
    · exact h.L2 v
    · exact h.L2 v
    · have := H.flat _ (small_flat H c0 k); rw [pv_nx] at this
      rw [ph_cb, sp_cb, map_add, map_smul, map_smul, h.L2, ← this, h.L2]
  · have hv : ∀ v, c ≤ bf (θ^2) (θ^2/l^2) (S.P v) C := fun v => by rw [bf_hem _ _ _ _ C1 C2]; exact hem v
    unfold Qs'; split_ifs
    · rw [bf_cb]; have a := hv v; have a' := hv (S.nx v)
      have : 0 ≤ c^3/8 * bf (θ^2) (θ^2/l^2) (S.P (S.nx v)) C := mul_nonneg (by positivity) (by linarith)
      linarith
    · linarith [hv v]
end Crumple
