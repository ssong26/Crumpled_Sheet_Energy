import Crumple2.LowF2
/-! # The lower half of a bend is a list of rungs: numbers -/
open Real Set Filter Topology MeasureTheory
noncomputable section
namespace Crumple.Casc
open Crumple Crumple.Star Vt
variable {c b l : ℝ} {S : Cas b (b^2/l^2)}
set_option maxHeartbeats 1600000 in
theorem low_ok (D : BD c b l S) (L : LowS b l S) {M : ℕ} (hM : 2 ≤ M) : (lowL S).ok (Bl M) b l (S.KB M) (S.TB M) (2*M+5) := by
  have l0 : 0 < l := by linarith [D.l1]
  have B50 := Bl_50 M
  have M2 : (2:ℝ) ≤ M := by exact_mod_cast hM
  have μ0 : 0 < b^2 := by have := L.b0; positivity
  have ν0 : 0 < b^2/l^2 := by positivity
  obtain ⟨x, x1, hx⟩ := L.gW
  have x2 := abs_le.1 x1; simp only [Wl] at x2
  have hg : ∀ j, (S.V (Lf (j+6))).b = j+1 := fun j => by rw [L.gU]; rfl
  have q := L.q4
  have T := low_tri D L hM
  -- numbers
  have nb : ∀ i ≤ 6, |(cD (S.V (Lf i)) (S.V (Rt i))).b - (Dl i).b| ≤ 1/1000 := fun i h => (L.D i h).2.1
  have wW : ∀ i, 1/50 ≤ (S.V (Rt i)).a - (S.V (Lf i)).a ∧ (S.V (Rt i)).a - (S.V (Lf i)).a ≤ 1 := fun i => by
    rcases Nat.lt_or_ge i 6 with h | h
    · rw [L.Ua i (by omega)]; have := abs_le.1 (L.W i (by omega))
      interval_cases i <;> simp only [Wl] at this <;> constructor <;> linarith [this.1, this.2]
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' h
      rw [L.gU, show S.V (Rt (j+6)) = gr b (ρr b) x ((j+1:ℕ):ℝ) from hx (j+1)]; show 1/50 ≤ x - 1/8 ∧ x - 1/8 ≤ 1; constructor <;> linarith [x2.1, x2.2]
  have mm : ∀ i, |(cD (S.V (Lf (i+1))) (S.V (Rt (i+1)))).b - (cD (S.V (Lf i)) (S.V (Rt i))).b| ≤ 50 ∧ (S.V (Lf (i+1))).b - (S.V (Lf i)).b ≤ 50 ∧
      ∀ t ∈ Icc (-1/25:ℝ) 0, 1/50 ≤ ((S.V (Lf (i+1))).b - (S.V (Lf i)).b) + t * ((cD (S.V (Lf (i+1))) (S.V (Rt (i+1)))).b - (cD (S.V (Lf i)) (S.V (Rt i))).b) := fun i => by
    rcases Nat.lt_or_ge i 6 with h | h
    · have a := abs_le.1 (nb i (by omega)); have a' := abs_le.1 (nb (i+1) (by omega))
      have e := abs_le.1 (L.near_lt (i := i) (by omega)); have e' := abs_le.1 (L.near_lt (i := i+1) (by omega))
      generalize (cD (S.V (Lf (i+1))) (S.V (Rt (i+1)))).b = d' at *; generalize (cD (S.V (Lf i)) (S.V (Rt i))).b = d at *
      generalize (S.V (Lf (i+1))).b = u' at *; generalize (S.V (Lf i)).b = u at *
      refine ⟨abs_le.2 ?_, ?_, fun t ht => ?_⟩
      · interval_cases i <;> simp only [Dl] at a a' <;> constructor <;> linarith [a.1, a.2, a'.1, a'.2]
      · interval_cases i <;> simp only [Ul] at e e' <;> linarith [e.1, e.2, e'.1, e'.2]
      · have h0 : 1/50 ≤ u' - u := by interval_cases i <;> simp only [Ul] at e e' <;> linarith [e.1, e.2, e'.1, e'.2]
        have h1 : 1/50 ≤ u' - u + (-1/25) * (d' - d) := by
          interval_cases i <;> simp only [Ul] at e e' <;> simp only [Dl] at a a' <;> linarith [e.1, e.2, e'.1, e'.2, a.1, a.2, a'.1, a'.2]
        have k := mul_le_mul_of_nonneg_left h1 (show (0:ℝ) ≤ -25*t by linarith [ht.2])
        have k' := mul_le_mul_of_nonneg_left h0 (show (0:ℝ) ≤ 1+25*t by linarith [ht.1])
        nlinarith
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' h
      rw [show j+6+1 = (j+1)+6 by ring, L.gD, L.gD, hg, hg]; push_cast
      refine ⟨by norm_num, by linarith, fun t _ => by rw [sub_self, mul_zero]; linarith⟩
  have nq : ∀ j, pp (S.V (Lf (j+6))) (15/64) (cD (S.V (Lf (j+6))) (S.V (Rt (j+6)))) (1/2) (cN (S.V (Lf (j+6))) (S.V (Lf (j+6+1)))) = S.V (A 1 (j+1)) := fun j => by
    rw [L.gD, L.gNN, L.gU, gr_Q L.b0 L.b1 0, L.gQ]; push_cast; rfl
  have nq' : ∀ j, pp (S.V (Lf (j+7))) (15/64) (cD (S.V (Lf (j+7))) (S.V (Rt (j+7)))) (-(1/2)) (cN (S.V (Lf (j+6))) (S.V (Lf (j+7)))) = S.V (A 1 (j+1)) := fun j => by
    rw [show j+7 = (j+1)+6 by ring, L.gD, show (j+1)+6 = j+6+1 by ring, L.gNN, show j+6+1 = (j+1)+6 by ring, L.gU]; push_cast; rw [gr_Q' L.b0 L.b1 0, L.gQ]; push_cast; rfl
  have half : ∀ h : ℝ, 1/50 ≤ h → h ≤ 50 → 1 ≤ Bl M * h ∧ h ≤ Bl M := fun h a a' => ⟨low1 a, a'.trans B50⟩
  have B1000 : (1000:ℝ) ≤ Bl M := by unfold Bl; have := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 10) (by linarith : (10:ℝ) ≤ 2*M+10) 3; linarith
  have fr : ∀ i, i = 1 ∨ i = 3 ∨ i = 5 → ∀ s, 1/50 ≤ s → s ≤ 1 → 1 ≤ Bl M * s ∧ s ≤ Bl M ∧
      1 ≤ Bl M * (((S.V (Lf (i+1))).b - (S.V (Lf i)).b) + s * ((cD (S.V (Lf (i+1))) (S.V (Rt (i+1)))).b - (cD (S.V (Lf i)) (S.V (Rt i))).b)) ∧
      ((S.V (Lf (i+1))).b - (S.V (Lf i)).b) + s * ((cD (S.V (Lf (i+1))) (S.V (Rt (i+1)))).b - (cD (S.V (Lf i)) (S.V (Rt i))).b) ≤ Bl M := fun i hi s s0 s1 => by
    have a := abs_le.1 (nb i (by omega)); have a' := abs_le.1 (nb (i+1) (by omega))
    obtain ⟨m1, m2, m3⟩ := mm i
    have m3 := m3 0 ⟨by norm_num, le_rfl⟩; rw [zero_mul, add_zero] at m3
    generalize (cD (S.V (Lf (i+1))) (S.V (Rt (i+1)))).b = d' at *; generalize (cD (S.V (Lf i)) (S.V (Rt i))).b = d at *
    have m0 : 0 ≤ d' - d := by rcases hi with rfl | rfl | rfl <;> simp only [Dl] at a a' <;> linarith [a.1, a.2, a'.1, a'.2]
    have m1 := (abs_le.1 m1).2
    refine ⟨low1 s0, by linarith, low1 ?_, ?_⟩ <;> nlinarith
  have w8 : ∀ i ≤ 6, (S.V (Rt i)).a - 1/8 = (S.V (Rt i)).a - (S.V (Lf i)).a := fun i h => by
    rcases Nat.lt_or_ge i 6 with h' | h'
    · rw [L.Ua i (by omega)]
    · obtain rfl : i = 6 := by omega
      rw [L.U6]; rfl
  have hN : ∀ i, (ofUW (fun i => S.V (Lf i)) (fun i => S.V (Rt i)) (fun i => i ≠ 0) (lqa S) (lqb S)).N (i+1) = cN (S.V (Lf i)) (S.V (Lf (i+1))) := fun _ => rfl
  have F2 : ∀ i, (b^2 + b^2/l^2 * (cD (S.V (Lf i)) (S.V (Rt i))).b^2) * et (b^2) (b^2/l^2) ((ofUW (fun i => S.V (Lf i)) (fun i => S.V (Rt i)) (fun i => i ≠ 0) (lqa S) (lqb S)).N (i+1))
      ((ofUW (fun i => S.V (Lf i)) (fun i => S.V (Rt i)) (fun i => i ≠ 0) (lqa S) (lqb S)).N i) ≤ 3 := fun i => by
    rcases Nat.lt_or_ge i 7 with h | h
    · rcases Nat.eq_zero_or_pos i with rfl | h0
      · have e : cN (S.V (Lf 0)) (S.V (Lf (0+1))) = pl 0 1 := by
          obtain ⟨y, hy, -⟩ := S.hP 0
          show cN (S.V (E 0)) (S.V (P 0)) = pl 0 1; rw [S.hE, hy]; unfold cN pl; simp
        rw [hN, e]; show _ * et _ _ (pl 0 1) (pl 0 1) ≤ _; unfold et; simp
      · obtain ⟨i, rfl⟩ : ∃ k, i = k+1 := ⟨i-1, by omega⟩
        rw [hN, hN]
        have h5 : i ≤ 5 := by omega
        refine f2_near L.b0 L.b1 D.l1 (nd := (Dl (i+1)).b) (nb (i+1) (by omega)) ?_ (L.nn (i+1) (by omega)) (L.nn i (by omega)) ?_
        · clear * - h5; interval_cases i <;> simp only [Dl] <;> norm_num [abs_le]
        · clear * - h5; interval_cases i <;> norm_num [abs_le, Nl]
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' h
      rw [show j+7 = (j+6)+1 by ring, hN, hN, show j+6+1 = (j+1)+6 by ring, L.gNN, show (j+1)+6 = j+6+1 by ring, L.gNN, show j+6+1 = (j+1)+6 by ring, L.gD]
      have e : ((((j+1:ℕ):ℝ))+1+1/2)*b = ((j:ℝ)+1+1/2)*b + b := by push_cast; ring
      rw [e]; exact f2_gN L.b0 L.b1 _ _
  refine ofUW_ok (Cas.TB_tge D hM) (by linarith) L.b0 (by linarith [L.b1]) D.l1 (fun i _ => F2 i) (fun i _ => q i) (L.Ua 0 (by omega)) ?_ (fun i h => L.bU M i h) (fun i _ => L.bD M i) (fun i h => L.bN M i h)
    ?_ ?_ (fun i _ => low1 (wW i).1) (fun i _ => (wW i).2.trans (by linarith)) (fun i _ => (mm i).2.1.trans B50) (fun i _ => (mm i).1.trans B50) (fun i _ t ht => low1 ((mm i).2.2 t ht))
    ?_ ?_ ?_ ?_ ?_ ?_
  · show bf _ _ (cD (S.V (E 0)) (S.V (E 1))) _ = 0; rw [S.hE, S.hE]; unfold bf cD pl; simp
  · intro i hi h0
    rcases Nat.lt_or_ge i 7 with h | h
    · obtain ⟨i, rfl⟩ : ∃ k, i = k+1 := ⟨i-1, by have : i ≠ 0 := h0; omega⟩
      refine low1 (et_Z μ0.le ν0.le ?_)
      rw [hN, hN]
      have a := abs_le.1 (L.N i (by omega)).2.2.2.2
      rcases Nat.lt_or_ge i 5 with h' | h'
      · have a' := abs_le.1 (L.N (i+1) (by omega)).2.2.2.2
        generalize (cN (S.V (Lf (i+1))) (S.V (Lf (i+1+1)))).Z = z' at *; generalize (cN (S.V (Lf i)) (S.V (Lf (i+1)))).Z = z at *
        interval_cases i <;> simp only [Nl] at a a' <;> rw [le_abs'] <;> first | (left; linarith [a.1, a.2, a'.1, a'.2]) | (right; linarith [a.1, a.2, a'.1, a'.2])
      · obtain rfl : i = 5 := by omega
        rw [show 5+1 = 0+6 by rfl, L.gNN 0]
        have s := sin_low L.b0 L.b1 (x := 3/2*b) (by linarith [L.b0]) (by linarith [L.b1])
        have e : (gN b ((((0:ℕ):ℝ)+1+1/2)*b)).Z = sin (3/2*b)/b := by unfold gN; simp only; congr 2; push_cast; ring
        have : 7/5 ≤ sin (3/2*b)/b := by
          rw [le_div_iff₀ L.b0]; nlinarith [L.b0, L.b1, mul_pos L.b0 L.b0, mul_nonneg (mul_pos L.b0 L.b0).le (sub_nonneg.2 L.b1)]
        rw [e, le_abs']; right; simp only [Nl] at a; linarith [a.2]
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' h
      refine low1 ?_
      rw [show j+7 = (j+6)+1 by ring, hN, hN, show j+6+1 = (j+1)+6 by ring, L.gNN, show (j+1)+6 = j+6+1 by ring, L.gNN]
      have := et_gN L.b0 L.b1 (((j:ℝ)+1+1/2)*b) (b^2/l^2)
      rw [show (((j:ℝ)+1+1/2)*b) + b = (((j+1:ℕ):ℝ)+1+1/2)*b by push_cast; ring] at this
      linarith
  · intro i hi h0
    have : i = 0 := by by_contra k; exact h0 k
    subst this
    obtain ⟨y, hy, -⟩ := S.hP 0
    show cN (S.V (E 0)) (S.V (P 0)) = pl 0 1; rw [S.hE, hy]; unfold cN pl; simp
  · intro i hi
    rcases Nat.lt_or_ge i 6 with h | h
    · exact T.k i (by omega)
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' h
      rcases Nat.lt_or_ge (j+7) (2*M+5) with h' | h'
      · exact (T.tg j h').2.2.2.1
      · obtain ⟨j, rfl⟩ : ∃ k, j = k+1 := ⟨j-1, by omega⟩
        exact (T.tg j (by omega)).2.2.2.2
  · intro i hi
    rcases Nat.lt_or_ge i 6 with h | h
    · interval_cases i
      exacts [⟨_, .inl T.t0⟩, ⟨_, .inl T.t1'⟩, ⟨_, .inl T.t2⟩, ⟨_, .inl T.t3⟩, ⟨_, .inl T.t4⟩, ⟨_, .inl T.t5'⟩]
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' h
      exact ⟨_, .inl (T.tg j hi).2.1⟩
  · intro i hi h0 hq
    rcases Nat.lt_or_ge i 6 with h | h
    · interval_cases i
      exacts [absurd rfl h0, by simp [lqa] at hq, T.t2, T.t3, T.t4, by simp [lqa] at hq]
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' h
      simp [lqa] at hq
  · intro i hi h0 s h' hq
    rcases Nat.lt_or_ge i 6 with h | h
    · interval_cases i
      · simp [lqa] at hq
      · simp only [lqa, Option.some.injEq, Prod.mk.injEq] at hq; obtain ⟨rfl, rfl⟩ := hq
        rw [w8 2 (by omega)]
        exact ⟨fr 1 (by omega) _ (wW 2).1 (wW 2).2, _, pp_up μ0 ν0 (q 1), T.t1, T.t1'⟩
      · simp [lqa] at hq
      · simp [lqa] at hq
      · simp [lqa] at hq
      · simp only [lqa, Option.some.injEq, Prod.mk.injEq] at hq; obtain ⟨rfl, rfl⟩ := hq
        rw [w8 6 (by omega)]
        exact ⟨fr 5 (by omega) _ (wW 6).1 (wW 6).2, _, pp_up μ0 ν0 (q 5), T.t5, T.t5'⟩
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' h
      simp only [lqa, Option.some.injEq, Prod.mk.injEq] at hq; obtain ⟨rfl, rfl⟩ := hq
      exact ⟨⟨low1 (by norm_num), by linarith, low1 (by norm_num), by linarith⟩, _, nq j, (T.tg j hi).1, (T.tg j hi).2.1⟩
  · intro i hi h0 hq
    rcases Nat.lt_or_ge i 6 with h | h
    · interval_cases i
      exacts [Cas.TB_rot (Cas.TB_rot T.t0), Cas.TB_rot (Cas.TB_rot T.t1'), Cas.TB_rot (Cas.TB_rot T.t2), by simp [lqb] at hq, Cas.TB_rot (Cas.TB_rot T.t4), Cas.TB_rot (Cas.TB_rot T.t5')]
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' h
      simp [lqb] at hq
  · intro i hi h0 s h' hq
    rcases Nat.lt_or_ge i 6 with h | h
    · interval_cases i
      · simp [lqb] at hq
      · simp [lqb] at hq
      · simp [lqb] at hq
      · simp only [lqb, Option.some.injEq, Prod.mk.injEq] at hq; obtain ⟨rfl, rfl⟩ := hq
        rw [w8 3 (by omega)]
        exact ⟨fr 3 (by omega) _ (wW 3).1 (wW 3).2, _, pp_dn μ0 ν0 (q 3), Cas.TB_rot (Cas.TB_rot T.t3), T.t3'⟩
      · simp [lqb] at hq
      · simp [lqb] at hq
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' h
      simp only [lqb, Option.some.injEq, Prod.mk.injEq] at hq; obtain ⟨rfl, rfl⟩ := hq
      exact ⟨⟨low1 (by norm_num), by linarith, low1 (by norm_num), by linarith⟩, _, nq' j, Cas.TB_rot (Cas.TB_rot (T.tg j hi).2.1), (T.tg j hi).2.2.1⟩
end Crumple.Casc
