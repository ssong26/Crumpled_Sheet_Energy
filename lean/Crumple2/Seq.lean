import Crumple2.Bulk2
/-! # All vertices of the cascade in the coordinates of the first row, with all signs and all isometric edges -/
open Real Set Filter Topology
noncomputable section
namespace Crumple.Casc

abbrev Dat2 := Dat × (Fin 3 → ℝ)

/-- further quantities that have to be positive -/
def pos2 (z : Dat2) : Fin 11 → ℝ :=
  ![ar (dA' z.1) (dA2 z.1) (up (pl (-1/8 + z.2 2) 2)), ar (pl (-1/8 + z.2 0) 2) (dA z.1) (pl (-15/128 + z.2 1) 2),
    ar (dA z.1) (dA' z.1) (pl (-15/128 + z.2 1) 2), ar (pl (-15/128 + z.2 1) 2) (dA' z.1) (pl (23/64 + 5/6 * (-1/8 + z.2 2)) 2),
    (dD z.1).a - (dA' z.1).a, (-1/8 + z.2 0) - (dC z.1).a, (-15/128 + z.2 1) - (-1/8 + z.2 0), (dP z.1).a - (-15/128 + z.2 1),
    (dA z.1).a - (dP z.1).a, (dP z.1).b + 2, (23/64 + 5/6 * (-1/8 + z.2 2)) - (dD z.1).a]

lemma pos2_cont : ContinuousAt pos2 0 := by
  have e1 : ∀ i, ContinuousAt (fun z : Dat2 => z.1.1.1 i) 0 := fun i => by fun_prop
  have e2 : ∀ i, ContinuousAt (fun z : Dat2 => z.2 i) 0 := fun i => by fun_prop
  have cC : LC (fun z : Dat2 => dC z.1) 0 := LC.CC (f := fun z : Dat2 => z.1.2.1) (by fun_prop)
  have cE : LC (fun z : Dat2 => CC z.1.2.2.1) 0 := LC.CC (by fun_prop)
  have cD : LC (fun z : Dat2 => dD z.1) 0 := cE.up
  have cA : LC (fun z : Dat2 => dA z.1) 0 := ⟨continuousAt_const, continuousAt_const, continuousAt_const,
    continuousAt_const.add (e1 2), continuousAt_const.add (e1 3)⟩
  have cA' : LC (fun z : Dat2 => dA' z.1) 0 := ⟨continuousAt_const.add (e1 4), continuousAt_const, continuousAt_const,
    continuousAt_const.add (e1 5), continuousAt_const.add (e1 6)⟩
  have cA2 : LC (fun z : Dat2 => dA2 z.1) 0 := LC.up (f := fun z : Dat2 => A1 (z.1.1.1 7) (z.1.1.1 8))
    ⟨continuousAt_const, continuousAt_const, continuousAt_const, continuousAt_const.add (e1 7), continuousAt_const.add (e1 8)⟩
  have cP : LC (fun z : Dat2 => dP z.1) 0 := cC.PP cD (e1 0) (e1 1) dt0
  have cpl : ∀ {f : Dat2 → ℝ} (_ : ContinuousAt f 0) (y : ℝ), LC (fun z => pl (f z) y) 0 := fun h y =>
    ⟨h, continuousAt_const, continuousAt_const, continuousAt_const, continuousAt_const⟩
  have b0 : ContinuousAt (fun z : Dat2 => -1/8 + z.2 0) 0 := continuousAt_const.add (e2 0)
  have b1 : ContinuousAt (fun z : Dat2 => -15/128 + z.2 1) 0 := continuousAt_const.add (e2 1)
  have b2 : ContinuousAt (fun z : Dat2 => -1/8 + z.2 2) 0 := continuousAt_const.add (e2 2)
  have b3 : ContinuousAt (fun z : Dat2 => 23/64 + 5/6 * (-1/8 + z.2 2)) 0 := continuousAt_const.add (continuousAt_const.mul b2)
  rw [continuousAt_pi]
  intro i
  fin_cases i
  · exact cA'.ar cA2 (cpl b2 2).up
  · exact (cpl b0 2).ar cA (cpl b1 2)
  · exact cA.ar cA' (cpl b1 2)
  · exact (cpl b1 2).ar cA' (cpl b3 2)
  · exact cD.a.sub cA'.a
  · exact b0.sub cC.a
  · exact b1.sub b0
  · exact cP.a.sub b1
  · exact cA.a.sub cP.a
  · exact cP.b.add continuousAt_const
  · exact b3.sub cD.a

lemma pos2_zero (i) : 0 < pos2 0 i := by
  fin_cases i <;> simp [pos2, ar, dP, dC, dD, dA, dA', dA2, PP, pl, rh, dt, CC, up, A1, A2] <;> norm_num

/-- one constant for all quantities -/
theorem shape2 : ∃ c > 0, ∃ r > 0, ∀ z : Dat2, ‖z‖ ≤ r → (∀ i, c ≤ pos z.1 i) ∧ ∀ i, c ≤ pos2 z i := by
  obtain ⟨c, c0, r, r0, h⟩ := shape
  obtain ⟨c', c0', hc⟩ : ∃ c > 0, ∀ i, c < pos2 0 i := by
    refine ⟨(Finset.univ.inf' Finset.univ_nonempty (pos2 0)) / 2, ?_, fun i => ?_⟩
    · exact half_pos ((Finset.lt_inf'_iff _).2 fun i _ => pos2_zero i)
    · have h1 := Finset.inf'_le (pos2 0) (Finset.mem_univ i)
      have h2 : 0 < Finset.univ.inf' Finset.univ_nonempty (pos2 0) := (Finset.lt_inf'_iff _).2 fun i _ => pos2_zero i
      linarith
  have h9 : ∀ᶠ z in 𝓝 (0 : Dat2), ∀ i, c' < pos2 z i := by
    rw [eventually_all]; intro i
    exact ((continuousAt_pi.1 pos2_cont) i).eventually_const_lt (hc i)
  obtain ⟨δ, δ0, hδ⟩ := Metric.eventually_nhds_iff.1 h9
  refine ⟨min c c', lt_min c0 c0', min r (δ/2), by positivity, fun z hz => ⟨fun i => ?_, fun i => ?_⟩⟩
  · exact (min_le_left _ _).trans (h z.1 ((norm_fst_le z).trans (hz.trans (min_le_left _ _))) i)
  · exact (min_le_right _ _).trans (hδ (by rw [dist_zero_right]; linarith [hz.trans (min_le_right r (δ/2))]) i).le

/-- everything a row knows -/
def rowDat (b ν : ℝ) (s s' s'' : V4) : Dat2 :=
  (((rowPar b ν, rowPar (b/2) (9/100*ν)), (s, s', s'')), ![aB b ν + 1/8, aB' b ν + 15/128, aB (b/2) (9/100*ν) + 1/8])

/-- Existence of the cascade with all rows close to the limit row. -/
theorem seq_exists {r₀ : ℝ} (hr₀ : 0 < r₀) : ∃ β > 0, ∀ b ν : ℝ, 0 < b → b ≤ β → 0 ≤ ν → ν ≤ β →
    ∃ s : ℕ → V4, ∀ j, let p := rowPar (b/2^j) ((9/100)^j * ν)
      ‖rowDat (b/2^j) ((9/100)^j * ν) (s j) (s (j+1)) (s (j+2))‖ ≤ r₀ ∧ (sin (b/2^j) ≠ 0 ∧ sin (b/2^j/2) ≠ 0) ∧
      e1 p (s j) = 0 ∧ e2 p (s j) = 0 ∧ e3 p (s j) = 0 ∧ e4 p (s j) (s (j+1)) = 0 := by
  obtain ⟨β, β0, H⟩ := cascade_exists hr₀
  have e1 := rowPar_lim.eventually (Metric.closedBall_mem_nhds (0 : Par) hr₀)
  have e2 := aB_lim.eventually (Metric.closedBall_mem_nhds (0 : ℝ) hr₀)
  have e3 := aB'_lim.eventually (Metric.closedBall_mem_nhds (0 : ℝ) hr₀)
  have h := (e1.and (e2.and e3)).and (good_b.prod_inl (𝓝 (0:ℝ)))
  rw [eventually_prod_iff] at h
  obtain ⟨pa, ha, pb, hb, hab⟩ := h
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at ha
  rw [Metric.eventually_nhds_iff] at hb
  obtain ⟨δ, δ0, hδ⟩ := ha
  obtain ⟨δ', δ0', hδ'⟩ := hb
  refine ⟨min β (min (δ/2) (δ'/2)), by positivity, fun b ν b0 b1 n0 n1 => ?_⟩
  have m1 := b1.trans (min_le_right _ _)
  have m2 := n1.trans (min_le_right _ _)
  obtain ⟨s, hs⟩ := H b ν b0 (b1.trans (min_le_left _ _)) n0 (n1.trans (min_le_left _ _))
  have K : ∀ j : ℕ, _ := fun j => by
    have q1 : b / 2^j ≤ b := div_le_self b0.le (one_le_pow₀ (by norm_num))
    have q2 : (9/100:ℝ)^j * ν ≤ ν := mul_le_of_le_one_left n0 (pow_le_one₀ (by norm_num) (by norm_num))
    have q0 : 0 < b / 2^j := by positivity
    have q3 : 0 ≤ (9/100:ℝ)^j * ν := by positivity
    exact hab (x := b/2^j) (hδ (by
        rw [dist_zero_right, Real.norm_of_nonneg q0.le]; linarith [m1.trans (min_le_left _ _)]) q0)
      (y := (9/100)^j * ν) (hδ' (by
        rw [dist_zero_right, Real.norm_of_nonneg q3]; linarith [m2.trans (min_le_right _ _)]))
  refine ⟨s, fun j => ?_⟩
  have k := K j
  have k' := K (j+1)
  have eb : b / 2^(j+1) = b/2^j/2 := by rw [pow_succ]; field_simp
  have en : (9/100:ℝ)^(j+1) * ν = 9/100 * ((9/100)^j * ν) := by rw [pow_succ]; ring
  rw [eb, en] at k'
  simp only [Metric.mem_closedBall, dist_zero_right] at k k'
  have hj := hs j
  simp only [mul_comm ν] at hj hs
  refine ⟨?_, ⟨k.2.2.1, k.2.2.2.1⟩, hj.2⟩
  unfold rowDat
  refine norm_prod_le_iff.2 ⟨norm_prod_le_iff.2 ⟨norm_prod_le_iff.2 ⟨k.1.1, k'.1.1⟩,
    norm_prod_le_iff.2 ⟨hj.1, norm_prod_le_iff.2 ⟨(hs (j+1)).1, (hs (j+2)).1⟩⟩⟩, ?_⟩
  rw [pi_norm_le_iff_of_nonneg hr₀.le]
  intro i; fin_cases i
  · exact k.1.2.1
  · exact k.1.2.2
  · exact k'.1.2.1

/-! ## the whole sequence in the coordinates of the first row -/
lemma up_ar (P Q R : L5) : ar (up P) (up Q) (up R) = 5/12 * ar P Q R := by unfold ar up; ring
lemma it_ar (j : ℕ) (P Q R : L5) : ar (up^[j] P) (up^[j] Q) (up^[j] R) = (5/12)^j * ar P Q R := by
  induction j with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply', up_ar, ih]; ring
lemma it_a (j : ℕ) (P Q : L5) : (up^[j] Q).a - (up^[j] P).a = (5/6)^j * (Q.a - P.a) := by
  induction j with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', pow_succ, mul_right_comm, ← ih]; unfold up; ring
lemma it_b (j : ℕ) (P : L5) : (up^[j] P).b = P.b / 2^j := by
  induction j with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', pow_succ, div_mul_eq_div_div, ← ih]; rfl
lemma it_NN (μ ν : ℝ) (j : ℕ) (P Q : L5) :
    NN μ ν (up^[j] P) (up^[j] Q) = (1/16)^j * NN (μ/4^j) ((9/100)^j * ν) P Q := by
  induction j generalizing μ ν with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', NN_up, ih, pow_succ, pow_succ, pow_succ]
    rw [show μ / 4 / 4^n = μ / (4^n * 4) by field_simp]; ring_nf
lemma it_pl (j : ℕ) (a b : ℝ) : ∃ a', up^[j] (pl a b) = pl a' (b/2^j) := by
  induction j with
  | zero => exact ⟨a, by simp⟩
  | succ n ih =>
    obtain ⟨a', h⟩ := ih
    refine ⟨23/64 + 5/6 * a', ?_⟩
    rw [Function.iterate_succ_apply', h]; unfold up pl; ext <;> simp only <;> ring

/-- the image of the point lies in the half-plane through the cylinder axis at angle `f` -/
def onp (b f : ℝ) (Q : L5) : Prop := (b * Q.b + b^3 * Q.Y) * cos f = (1 - b^2 * Q.Z) * sin f
lemma onp_ring {b : ℝ} (hb : b ≠ 0) (r f a y X : ℝ) : onp b f (ring b r f a y X) := by
  unfold onp ring; simp only; field_simp; ring
lemma onp_it (b f : ℝ) (j : ℕ) (Q : L5) (h : onp (b/2^j) f Q) : onp b f (up^[j] Q) := by
  induction j generalizing b with
  | zero => simpa using h
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    have := ih (b/2) (by rw [div_div, ← pow_succ']; exact h)
    unfold onp up at *; simp only; linear_combination this
/-- mid-line of the facet to the left of `A` -/
def Lp (b : ℝ) : L5 := ring b (rm b) b (-10) 1 (40/37)

/-- the combinatorial and metric data of a cascade -/
structure CS (b ν : ℝ) where
  L : ℕ → L5
  C : ℕ → L5
  P : ℕ → L5
  A : ℕ → L5
  A' : ℕ → L5
  B : ℕ → L5
  B' : ℕ → L5
  D : ℕ → L5
  o1 : ∀ j, (C j).a < (B j).a
  o2 : ∀ j, (B j).a < (B' j).a
  o3 : ∀ j, (B' j).a < (P j).a
  o4 : ∀ j, (P j).a < (A j).a
  o5 : ∀ j, (A j).a < (A' j).a
  o6 : ∀ j, (A' j).a < (C (j+1)).a
  o7 : ∀ j, (C (j+1)).a < (D j).a
  t1 : ∀ j, 0 < ar (P j) (P (j+1)) (C (j+1))
  t2 : ∀ j, 0 < ar (P j) (C (j+1)) (C j)
  t3 : ∀ j, 0 < ar (C j) (C (j+1)) (A (j+1))
  t4 : ∀ j, 0 < ar (C j) (A (j+1)) (A' j)
  t5 : ∀ j, 0 < ar (C j) (A' j) (A j)
  t6 : ∀ j, 0 < ar (A' j) (A (j+1)) (B (j+1))
  t7 : ∀ j, 0 < ar (B j) (A j) (B' j)
  t8 : ∀ j, 0 < ar (A j) (A' j) (B' j)
  t9 : ∀ j, 0 < ar (B' j) (A' j) (D j)
  Pp : ∀ j, ∃ a b, P j = pl a b ∧ -2/2^j < b ∧ b < 0
  bA : ∀ j, (A j).b = 1/2^j
  bA' : ∀ j, (A' j).b = 1/2^j
  bB : ∀ j, (B j).b = 2/2^j
  bB' : ∀ j, (B' j).b = 2/2^j
  bD : ∀ j, (D j).b = 2/2^j
  CA : ∀ j, NN (b^2) ν (C j) (A j) = 0
  CA' : ∀ j, NN (b^2) ν (C j) (A' j) = 0
  CnA : ∀ j, NN (b^2) ν (C j) (A (j+1)) = 0
  CnC : ∀ j, NN (b^2) ν (C j) (C (j+1)) = 0
  PC : ∀ j, NN (b^2) ν (P j) (C j) = 0
  PnC : ∀ j, NN (b^2) ν (P j) (C (j+1)) = 0
  AA' : ∀ j, NN (b^2) ν (A j) (A' j) = 0
  AB : ∀ j, NN (b^2) ν (A j) (B j) = 0
  AB' : ∀ j, NN (b^2) ν (A j) (B' j) = 0
  BB' : ∀ j, NN (b^2) ν (B j) (B' j) = 0
  A'B' : ∀ j, NN (b^2) ν (A' j) (B' j) = 0
  A'D : ∀ j, NN (b^2) ν (A' j) (D j) = 0
  B'D : ∀ j, NN (b^2) ν (B' j) (D j) = 0
  A'nA : ∀ j, NN (b^2) ν (A' j) (A (j+1)) = 0
  A'nB : ∀ j, NN (b^2) ν (A' j) (B (j+1)) = 0
  oL : ∀ j, (L j).a < (A j).a
  oL' : ∀ j, (L (j+1)).a < (A' j).a
  bL : ∀ j, (L j).b = 1/2^j
  LA : ∀ j, NN (b^2) ν (L j) (A j) = 0
  LB : ∀ j, NN (b^2) ν (L j) (B j) = 0
  LA' : ∀ j, NN (b^2) ν (L (j+1)) (A' j) = 0
  pL : ∀ j, onp b (b/2^j) (L j)
  pA : ∀ j, onp b (b/2^j) (A j)
  pA' : ∀ j, onp b (b/2^j) (A' j)
  pB : ∀ j, onp b (2*(b/2^j)) (B j)
  pB' : ∀ j, onp b (2*(b/2^j)) (B' j)
  pD : ∀ j, onp b (2*(b/2^j)) (D j)

section
variable {b ν : ℝ}
/-- sequence `j ↦ up^[j] (F (b/2^j) (ν (9/100)^j))` -/
def gl (F : ℕ → L5) (j : ℕ) : L5 := up^[j] (F j)
lemma gl_succ (F : ℕ → L5) (j : ℕ) : gl F (j+1) = up^[j] (up (F (j+1))) := by unfold gl; rw [Function.iterate_succ_apply]

/-- From the row data to the cascade. `c, r` as in `shape2`. -/
theorem CS_of_rows (b0 : 0 < b) (s : ℕ → V4)
    (h1 : ∀ j, sin (b/2^j) ≠ 0 ∧ sin (b/2^j/2) ≠ 0)
    (h2 : ∀ j, let p := rowPar (b/2^j) ((9/100)^j * ν)
      e1 p (s j) = 0 ∧ e2 p (s j) = 0 ∧ e3 p (s j) = 0 ∧ e4 p (s j) (s (j+1)) = 0)
    (h3 : ∀ j, let z := rowDat (b/2^j) ((9/100)^j * ν) (s j) (s (j+1)) (s (j+2)); (∀ i, 0 < pos z.1 i) ∧ ∀ i, 0 < pos2 z i) :
    ∃ S : CS b ν, S.L = gl (fun j => Lp (b/2^j)) ∧ S.C = gl (fun j => CC (s j)) ∧ S.A = gl (fun j => A1b (b/2^j)) ∧
      S.A' = gl (fun j => A2b (b/2^j) ((9/100)^j * ν)) ∧ S.B = gl (fun j => Bp (b/2^j) ((9/100)^j * ν)) ∧
      S.B' = gl (fun j => Bp' (b/2^j) ((9/100)^j * ν)) ∧ S.D = gl (fun j => Dp (b/2^j) ((9/100)^j * ν)) ∧
      S.P = gl (fun j => PP ((b/2^j)^2) ((9/100)^j * ν) (CC (s j)) (up (CC (s (j+1))))) := by
  have eb : ∀ j : ℕ, b / 2^(j+1) = b/2^j/2 := fun j => by rw [pow_succ]; field_simp
  have en : ∀ j : ℕ, (9/100:ℝ)^(j+1) * ν = 9/100 * ((9/100)^j * ν) := fun j => by rw [pow_succ]; ring
  have bj : ∀ j : ℕ, b / 2^j ≠ 0 := fun j => by positivity
  have N : ∀ (j : ℕ) (P Q : L5), NN ((b/2^j)^2) ((9/100)^j * ν) P Q = 0 → NN (b^2) ν (up^[j] P) (up^[j] Q) = 0 := by
    intro j P Q h
    rw [it_NN, show b^2 / 4^j = (b/2^j)^2 by rw [div_pow, ← pow_mul, mul_comm j 2, pow_mul]; norm_num, h, mul_zero]
  have O : ∀ (j : ℕ) (P Q : L5), 0 < Q.a - P.a → (up^[j] P).a < (up^[j] Q).a := by
    intro j P Q h
    have : 0 < (up^[j] Q).a - (up^[j] P).a := by rw [it_a]; positivity
    linarith
  have T : ∀ (j : ℕ) (P Q R : L5), 0 < ar P Q R → 0 < ar (up^[j] P) (up^[j] Q) (up^[j] R) := by
    intro j P Q R h; rw [it_ar]; positivity
  have w1 := fun j i => (h3 j).1 i
  have w2 := fun j i => (h3 j).2 i
  have dt' : ∀ j, dt (CC (s j)) (up (CC (s (j+1)))) ≠ 0 := fun j => by
    have := w1 j 0
    have h : 0 < -dt (CC (s j)) (up (CC (s (j+1)))) := this
    intro h0; rw [h0] at h; simp at h
  have x0 : ∀ x : ℝ, -1/8 + (x + 1/8) = x := fun x => by ring
  have x1 : ∀ x : ℝ, -15/128 + (x + 15/128) = x := fun x => by ring
  have g1 : ∀ j, 0 < (Bp (b/2^j) ((9/100)^j * ν)).a - (CC (s j)).a := fun j => by
    have : 0 < (-1/8 + (aB (b/2^j) ((9/100)^j * ν) + 1/8)) - (CC (s j)).a := w2 j 5
    rw [x0] at this; exact this
  have g2 : ∀ j, 0 < (Bp' (b/2^j) ((9/100)^j * ν)).a - (Bp (b/2^j) ((9/100)^j * ν)).a := fun j => by
    have : 0 < (-15/128 + (aB' (b/2^j) ((9/100)^j * ν) + 15/128)) - (-1/8 + (aB (b/2^j) ((9/100)^j * ν) + 1/8)) := w2 j 6
    rw [x0, x1] at this; exact this
  have g3 : ∀ j, 0 < (PP ((b/2^j)^2) ((9/100)^j * ν) (CC (s j)) (up (CC (s (j+1))))).a - (Bp' (b/2^j) ((9/100)^j * ν)).a := fun j => by
    have : 0 < (PP ((b/2^j)^2) ((9/100)^j * ν) (CC (s j)) (up (CC (s (j+1))))).a
      - (-15/128 + (aB' (b/2^j) ((9/100)^j * ν) + 15/128)) := w2 j 7
    rw [x1] at this; exact this
  have g7 : ∀ j, 0 < (Dp (b/2^j) ((9/100)^j * ν)).a - (up (CC (s (j+1)))).a := fun j => by
    have : 0 < (23/64 + 5/6 * (-1/8 + (aB (b/2^j/2) (9/100 * ((9/100)^j * ν)) + 1/8))) - (up (CC (s (j+1)))).a := w2 j 10
    rw [x0] at this; exact this
  have k1 : ∀ j, 0 < ar (PP ((b/2^j)^2) ((9/100)^j * ν) (CC (s j)) (up (CC (s (j+1)))))
      (up (PP ((b/2^(j+1))^2) ((9/100)^(j+1) * ν) (CC (s (j+1))) (up (CC (s (j+1+1)))))) (up (CC (s (j+1)))) := fun j => by
    rw [eb, en]; exact w1 j 2
  have k3 : ∀ j, 0 < ar (CC (s j)) (up (CC (s (j+1)))) (up (A1b (b/2^(j+1)))) := fun j => by rw [eb]; exact w1 j 5
  have k4 : ∀ j, 0 < ar (CC (s j)) (up (A1b (b/2^(j+1)))) (A2b (b/2^j) ((9/100)^j * ν)) := fun j => by rw [eb]; exact w1 j 4
  have k6 : ∀ j, 0 < ar (A2b (b/2^j) ((9/100)^j * ν)) (up (A1b (b/2^(j+1)))) (up (Bp (b/2^(j+1)) ((9/100)^(j+1) * ν))) := fun j => by
    rw [eb, en]
    have : 0 < ar (A2b (b/2^j) ((9/100)^j * ν)) (up (A1b (b/2^j/2)))
      (up (pl (-1/8 + (aB (b/2^j/2) (9/100 * ((9/100)^j * ν)) + 1/8)) 2)) := w2 j 0
    rw [x0] at this; exact this
  have k7 : ∀ j, 0 < ar (Bp (b/2^j) ((9/100)^j * ν)) (A1b (b/2^j)) (Bp' (b/2^j) ((9/100)^j * ν)) := fun j => by
    have : 0 < ar (pl (-1/8 + (aB (b/2^j) ((9/100)^j * ν) + 1/8)) 2) (A1b (b/2^j))
      (pl (-15/128 + (aB' (b/2^j) ((9/100)^j * ν) + 15/128)) 2) := w2 j 1
    rw [x0, x1] at this; exact this
  have k8 : ∀ j, 0 < ar (A1b (b/2^j)) (A2b (b/2^j) ((9/100)^j * ν)) (Bp' (b/2^j) ((9/100)^j * ν)) := fun j => by
    have : 0 < ar (A1b (b/2^j)) (A2b (b/2^j) ((9/100)^j * ν)) (pl (-15/128 + (aB' (b/2^j) ((9/100)^j * ν) + 15/128)) 2) := w2 j 2
    rw [x1] at this; exact this
  have k9 : ∀ j, 0 < ar (Bp' (b/2^j) ((9/100)^j * ν)) (A2b (b/2^j) ((9/100)^j * ν)) (Dp (b/2^j) ((9/100)^j * ν)) := fun j => by
    have : 0 < ar (pl (-15/128 + (aB' (b/2^j) ((9/100)^j * ν) + 15/128)) 2) (A2b (b/2^j) ((9/100)^j * ν))
      (pl (23/64 + 5/6 * (-1/8 + (aB (b/2^j/2) (9/100 * ((9/100)^j * ν)) + 1/8))) 2) := w2 j 3
    rw [x0, x1] at this; exact this
  have kP : ∀ j, ∃ a b', gl (fun j => PP ((b/2^j)^2) ((9/100)^j * ν) (CC (s j)) (up (CC (s (j+1))))) j = pl a b' ∧ -2/2^j < b' ∧ b' < 0 :=
    fun j => by
    have a1 : 0 < -(PP ((b/2^j)^2) ((9/100)^j * ν) (CC (s j)) (up (CC (s (j+1))))).b := w1 j 10
    have a2 : 0 < (PP ((b/2^j)^2) ((9/100)^j * ν) (CC (s j)) (up (CC (s (j+1))))).b + 2 := w2 j 9
    obtain ⟨a', h⟩ := it_pl j (PP ((b/2^j)^2) ((9/100)^j * ν) (CC (s j)) (up (CC (s (j+1))))).a
      (PP ((b/2^j)^2) ((9/100)^j * ν) (CC (s j)) (up (CC (s (j+1))))).b
    refine ⟨a', _, h, ?_, div_neg_of_neg_of_pos (by linarith) (by positivity)⟩
    exact div_lt_div_of_pos_right (by linarith) (by positivity)
  have kL : ∀ j, 0 < (A1b (b/2^j)).a - (Lp (b/2^j)).a := fun j => by
    show (0:ℝ) < 0 - -10; norm_num
  have kL' : ∀ j, 0 < (A2b (b/2^j) ((9/100)^j * ν)).a - (up (Lp (b/2^(j+1)))).a := fun j => by
    have : 0 < (A2b (b/2^j) ((9/100)^j * ν)).a - (A1b (b/2^j)).a := w1 j 8
    have e : (A1b (b/2^j)).a = 0 := rfl
    have e' : (up (Lp (b/2^(j+1)))).a = 23/64 + 5/6 * -10 := rfl
    rw [e] at this; rw [e']; linarith
  have rA := fun j => A1b_ring (bj j) (h1 j).1 (h1 j).2
  refine ⟨{
    L := gl (fun j => Lp (b/2^j))
    oL := fun j => O j _ _ (kL j)
    oL' := fun j => by rw [gl_succ]; exact O j _ _ (kL' j)
    bL := fun j => it_b j _
    LA := fun j => N j _ _ (by beta_reduce; rw [rA]; unfold Lp; rw [NN_ring (bj j), sub_self (b/2^j), cos_zero]; ring)
    LB := fun j => N j _ _ (by unfold Lp Bp; rw [NN_ring (bj j), ch1 (h1 j).1]; ring)
    LA' := fun j => by
      rw [gl_succ]
      refine N j _ _ ?_
      beta_reduce
      rw [eb, A2b_ring (bj j) (h1 j).2]; unfold Lp
      rw [up_ring (bj j), NN_ring (bj j)]
      have := ch3 (b := b/2^j) (h1 j).2
      rw [← cos_neg, neg_sub] at this
      have t : rm (b/2^j/2) ^ 2 + rv (b/2^j/2) ^ 2 - 2 * rm (b/2^j/2) * rv (b/2^j/2) * cos (b/2^j/2 - b/2^j) = (b/2^j/2)^2 := by
        rw [← this]; ring
      rw [t]; ring
    pL := fun j => onp_it _ _ j _ (onp_ring (bj j) _ _ _ _ _)
    pA := fun j => onp_it _ _ j _ (by beta_reduce; rw [rA]; exact onp_ring (bj j) _ _ _ _ _)
    pA' := fun j => onp_it _ _ j _ (by beta_reduce; rw [A2b_ring (bj j) (h1 j).2]; exact onp_ring (bj j) _ _ _ _ _)
    pB := fun j => onp_it _ _ j _ (onp_ring (bj j) _ _ _ _ _)
    pB' := fun j => onp_it _ _ j _ (onp_ring (bj j) _ _ _ _ _)
    pD := fun j => onp_it _ _ j _ (onp_ring (bj j) _ _ _ _ _)
    C := gl (fun j => CC (s j))
    A := gl (fun j => A1b (b/2^j))
    A' := gl (fun j => A2b (b/2^j) ((9/100)^j * ν))
    B := gl (fun j => Bp (b/2^j) ((9/100)^j * ν))
    B' := gl (fun j => Bp' (b/2^j) ((9/100)^j * ν))
    D := gl (fun j => Dp (b/2^j) ((9/100)^j * ν))
    P := gl (fun j => PP ((b/2^j)^2) ((9/100)^j * ν) (CC (s j)) (up (CC (s (j+1)))))
    o1 := fun j => O j _ _ (g1 j)
    o2 := fun j => O j _ _ (g2 j)
    o3 := fun j => O j _ _ (g3 j)
    o4 := fun j => O j _ _ (w2 j 8)
    o5 := fun j => O j _ _ (w1 j 8)
    o6 := fun j => by rw [gl_succ]; exact O j _ _ (w2 j 4)
    o7 := fun j => by rw [gl_succ]; exact O j _ _ (g7 j)
    t1 := fun j => by rw [gl_succ, gl_succ]; exact T j _ _ _ (k1 j)
    t2 := fun j => by rw [gl_succ]; exact T j _ _ _ (w1 j 1)
    t3 := fun j => by rw [gl_succ, gl_succ]; exact T j _ _ _ (k3 j)
    t4 := fun j => by rw [gl_succ]; exact T j _ _ _ (k4 j)
    t5 := fun j => T j _ _ _ (w1 j 3)
    t6 := fun j => by rw [gl_succ, gl_succ]; exact T j _ _ _ (k6 j)
    t7 := fun j => T j _ _ _ (k7 j)
    t8 := fun j => T j _ _ _ (k8 j)
    t9 := fun j => T j _ _ _ (k9 j)
    Pp := kP
    bA := fun j => it_b j _
    bA' := fun j => it_b j _
    bB := fun j => it_b j _
    bB' := fun j => it_b j _
    bD := fun j => it_b j _
    CA := fun j => N j _ _ (h2 j).1
    CA' := fun j => N j _ _ (h2 j).2.1
    CnA := fun j => by rw [gl_succ]; exact N j _ _ (by simp only [eb]; exact (h2 j).2.2.1)
    CnC := fun j => by rw [gl_succ]; exact N j _ _ (h2 j).2.2.2
    PC := fun j => N j _ _ (PP_left (dt' j))
    PnC := fun j => by rw [gl_succ]; exact N j _ _ (PP_right (dt' j))
    AA' := fun j => N j _ _ (bulk_AA _ _)
    AB := fun j => N j _ _ (b_AB (bj j) (h1 j).1 (h1 j).2 _)
    AB' := fun j => N j _ _ (b_AB' (bj j) (h1 j).1 (h1 j).2 _)
    BB' := fun j => N j _ _ (b_BB' (bj j) (h1 j).1 (h1 j).2 _)
    A'B' := fun j => N j _ _ (b_A'B' (bj j) (h1 j).2 _)
    A'D := fun j => N j _ _ (b_A'D (bj j) (h1 j).2 _)
    B'D := fun j => N j _ _ (b_B'D (bj j) _)
    A'nA := fun j => by rw [gl_succ]; exact N j _ _ (by simp only [eb]; exact b_A'nA (bj j) (h1 j).2 _)
    A'nB := fun j => by rw [gl_succ]; exact N j _ _ (by simp only [eb, en]; exact b_A'nB (bj j) (h1 j).2 _) },
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
end
end Crumple.Casc
#print axioms Crumple.Casc.seq_exists
#print axioms Crumple.Casc.CS_of_rows
