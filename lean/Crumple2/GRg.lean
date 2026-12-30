import Crumple2.Gpt
/-! # The star at an edge point from the positions of the neighbouring rungs -/
open Real Set Filter Topology MeasureTheory
noncomputable section
namespace Crumple
open Crumple.Star Casc RL

/-- the neighbouring rung in a facet, in coordinates of a rung; `s1`, `h1`: crease point, `s2`, `h2`: edge point -/
structure Nbh (B L μ ν : ℝ) (U D N o : L5) (s1 h1 s2 h2 : ℝ) : Prop where
  bs1 : |s1| ≤ B
  lh1 : 1 ≤ B * h1
  uh1 : h1 ≤ B * L
  bs2 : |s2| ≤ B
  lh2 : 1 ≤ B * h2
  uh2 : h2 ≤ B * L
  qH : L^2 ≤ B * -NN μ ν (pp U s1 D h1 N) o
  qG : NN μ ν (pp U s2 D h2 N) o = 0

/-- the edge point below a rung: `N` is the facet, `h` counts downwards -/
structure Nbl (B L μ ν : ℝ) (U D N o : L5) (s2 h2 : ℝ) : Prop where
  bs2 : |s2| ≤ B
  lh2 : 1 ≤ B * h2
  uh2 : h2 ≤ B * L
  qG : NN μ ν (pp U s2 D (-h2) N) o = 0

lemma NN_pp {μ ν : ℝ} {U D N o : L5} (qD : bf μ ν D D = 0) (qN : bf μ ν N N = 0) (DN : bf μ ν D N = 0) (t s h : ℝ) (q0 : bf μ ν (sb o (cb 1 U t D)) (sb o (cb 1 U t D)) = 0) :
    NN μ ν (pp U s D h N) o = -2*((s-t) * bf μ ν D (sb o (cb 1 U t D)) + h * bf μ ν N (sb o (cb 1 U t D))) := by
  have e : NN μ ν (pp U s D h N) o = bf μ ν (sb o (cb 1 U t D)) (sb o (cb 1 U t D)) - 2*((s-t) * bf μ ν D (sb o (cb 1 U t D)) + h * bf μ ν N (sb o (cb 1 U t D))) +
      ((s-t)^2 * bf μ ν D D + 2*(s-t)*h*bf μ ν D N + h^2 * bf μ ν N N) := by
    unfold NN pp bf sb cb; ring
  rw [e, q0, qD, qN, DN]; ring

theorem gr_of {B L μ ν : ℝ} {U D N N' o : L5} {r : Prop} (H : Ap B L μ ν o) (hL : B^500 ≤ L) (hL' : 10^5*B^3 ≤ L) (Ua : U.a = 1/8) (UB : Lb B 1 1 0 U) (C : D.a = 1) (DB : Lb B 1 1 0 D)
    (Na : N.a = 0) (Nb : N.b = 1) (NB : Lb B 1 1 0 N) (Na' : N'.a = 0) (Nb' : N'.b = 1) (NB' : Lb B 1 1 0 N')
    (qD : bf μ ν D D = 0) (qN : bf μ ν N N = 0) (qN' : bf μ ν N' N' = 0) (DN : bf μ ν D N = 0) (DN' : bf μ ν D N' = 0)
    (t1 : L ≤ B * |Ft μ N o|) (t2 : L ≤ B * |Ft μ N' o|) (n1 : L ≤ B * |Fn μ N o|) (n2 : L ≤ B * |Fn μ N' o|)
    (f0 : ¬ r → N = N') (f1 : r → 1 ≤ B * et μ ν N N') (f2 : (μ + ν*D.b^2) * et μ ν N N' ≤ 3)
    {s1 h1 s2 h2 s4 h4 : ℝ} (P : Nbh B L μ ν U D N o s1 h1 s2 h2) (Q : Nbl B L μ ν U D N' o s4 h4) :
    GR r (B^8) (L/B) μ ν D N N' (gG μ ν U D o) o (-tG μ ν U D o) (s1 - tG μ ν U D o) h1 (s2 - tG μ ν U D o) h2 (s4 - tG μ ν U D o) h4 := by
  obtain ⟨T1, T2⟩ := H.t_bd UB DB Ua C hL'
  have q0 := H.g0 UB DB Ua C hL' qD
  have B2 := H.B2; have B0 := H.B0
  have B1 : 1 ≤ B := by linarith
  have L1 := H.L1; have L0 : 0 < L := by linarith
  have B7 : 128 ≤ B^7 := by calc (128:ℝ) = 2^7 := by norm_num
                              _ ≤ B^7 := pow_le_pow_left₀ (by norm_num) B2 7
  have B8 : 128*B ≤ B^8 := by calc _ ≤ B^7*B := by gcongr
                                _ = _ := by ring
  have pw : ∀ n : ℕ, n ≤ 8 → B^n ≤ B^8 := fun n h => pow_le_pow_right₀ B1 h
  have up : ∀ {P : L5}, Lb B 1 1 0 P → Lb (B^8) (L/B) 1 0 P := fun {P} h => by
    unfold Lb Ob at *; simp only [pow_one, pow_zero, mul_one] at *
    have := pw 1 (by norm_num); rw [pow_one] at this
    exact ⟨h.1.trans this, h.2.1.trans this, h.2.2.1.trans this, h.2.2.2.1.trans this, h.2.2.2.2.trans this⟩
  have LB : L/B*B = L := by field_simp
  have LB0 : 0 < L/B := by positivity
  set t := tG μ ν U D o with ht
  have tB : |t| ≤ 1/25 := by rw [abs_le]; constructor <;> linarith
  have hs : ∀ s, |s| ≤ B → |s - t| ≤ B^8 := fun s hs => (abs_sub _ _).trans (by linarith)
  have hh : ∀ h, 1 ≤ B*h → h ≤ B*L → 1 ≤ B^8*h ∧ |h| ≤ B^8*(L/B) := fun h a b => by
    have h0 : 0 < h := by by_contra k; push Not at k; nlinarith
    refine ⟨a.trans (by gcongr; simpa using pw 1 (by norm_num)), ?_⟩
    rw [abs_of_pos h0]
    calc h ≤ B*L := b
      _ = B^2*(L/B) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (pw 2 (by norm_num)) LB0.le
  have ft : ∀ {x : ℝ}, L ≤ B*|x| → L/B ≤ B^8*|x| := fun {x} h => by
    rw [div_le_iff₀ B0]
    calc L ≤ B*|x| := h
      _ = 1 * |x| * B := by ring
      _ ≤ _ := by gcongr; exact one_le_pow₀ B1
  have gB : Lb (B^8) (L/B) 1 0 (gG μ ν U D o) := by
    unfold Lb Ob at *; simp only [pow_one, pow_zero, mul_one] at *
    have : ∀ u v : ℝ, |u| ≤ B → |v| ≤ B → |1*u + t*v| ≤ B^8 := fun u v hu hv => by
      refine (abs_add_le _ _).trans ?_
      rw [one_mul, abs_mul]
      have : |t| * |v| ≤ 1*B := by gcongr; linarith
      linarith
    exact ⟨this _ _ UB.1 DB.1, this _ _ UB.2.1 DB.2.1, this _ _ UB.2.2.1 DB.2.2.1, this _ _ UB.2.2.2.1 DB.2.2.2.1, this _ _ UB.2.2.2.2 DB.2.2.2.2⟩
  have eg : gG μ ν U D o = cb 1 U t D := rfl
  obtain ⟨h1a, h1b⟩ := hh _ P.lh1 P.uh1
  obtain ⟨h2a, h2b⟩ := hh _ P.lh2 P.uh2
  obtain ⟨h4a, h4b⟩ := hh _ Q.lh2 Q.uh2
  exact
  { B2 := by linarith
    lb := by
      rw [le_div_iff₀ B0, ← pow_mul]
      calc B^(8*60)*B = B^481 := by ring
        _ ≤ B^500 := pow_le_pow_right₀ B1 (by norm_num)
        _ ≤ L := hL
    μ0 := H.μ0
    μ1 := H.μ1
    ν0 := H.ν0
    ν1 := by
      rw [div_pow, mul_div_assoc', div_le_one (by positivity)]
      calc ν*L^2 ≤ ν*(B*o.X) := by have := H.ν0; have := H.X0; gcongr
        _ = B*(ν*o.X) := by ring
        _ ≤ B*B := by have := H.νX; gcongr
        _ = _ := by ring
    Da := C, Na := Na, Nb := Nb, Na' := Na', Nb' := Nb', bD := up DB, bN := up NB, bN' := up NB', bg := gB, qD := qD, qN := qN, qN' := qN', DN := DN, DN' := DN'
    ga := by
      have : (gG μ ν U D o).a = 1/8 + t := by rw [eg]; unfold cb; simp only; rw [Ua, C]; ring
      rw [this]
      calc (1:ℝ) ≤ 128*(1/20) := by norm_num
        _ ≤ B^8*(1/8+t) := mul_le_mul (by linarith) (by linarith) (by norm_num) (by linarith)
    oa := H.oa
    ob := H.ob
    oX := by
      have X := H.Xp
      rw [div_pow, div_le_iff₀ (by positivity)]
      calc L^2 ≤ B*o.X := H.X0
        _ = B*o.X*1 := by ring
        _ ≤ B^8*o.X*B^2 := by gcongr; simpa using pw 1 (by norm_num); exact one_le_pow₀ B1
    oX' := by
      calc o.X ≤ B*L^2 := H.X1
        _ = B^3*(L/B)^2 := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_right (pw 3 (by norm_num)) (by positivity)
    oY := by
      unfold Ob; rw [pow_one, pow_one]
      calc _ ≤ B*L := H.Y
        _ = B^2*(L/B) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_right (pw 2 (by norm_num)) LB0.le
    oZ := by
      unfold Ob; rw [pow_one, pow_one]
      calc _ ≤ B*L := H.Z
        _ = B^2*(L/B) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_right (pw 2 (by norm_num)) LB0.le
    qo := q0
    t1 := ft t1, t2 := ft t2, n1 := ft n1, n2 := ft n2
    s0 := by
      calc (1:ℝ) ≤ 128*(1/100) := by norm_num
        _ ≤ B^8*(-t) := mul_le_mul (by linarith) (by linarith) (by norm_num) (by linarith)
    sB := by unfold Ob; rw [pow_one, pow_zero, mul_one, abs_neg]; linarith
    s1B := by unfold Ob; rw [pow_one, pow_zero, mul_one]; exact hs _ P.bs1
    h10 := h1a
    h1B := by unfold Ob; rw [pow_one, pow_one]; exact h1b
    h20 := h2a
    h2B := by unfold Ob; rw [pow_one, pow_one]; exact h2b
    h40 := h4a
    h4B := by unfold Ob; rw [pow_one, pow_one]; exact h4b
    e2 := by have := P.qG; rw [NN_pp qD qN DN t _ _ q0] at this; rw [eg]; linarith
    e4 := by have := Q.qG; rw [NN_pp qD qN' DN' t _ _ q0] at this; rw [eg]; linarith
    p1 := by
      have := P.qH; rw [NN_pp qD qN DN t _ _ q0] at this; rw [eg]
      set z := (s1 - t) * bf μ ν D (sb o (cb 1 U t D)) + h1 * bf μ ν N (sb o (cb 1 U t D))
      have z0 : 0 < z := by by_contra k; push Not at k; nlinarith [mul_nonneg B0.le (neg_nonneg.2 k), sq_pos_of_pos L0]
      rw [div_pow, div_le_iff₀ (by positivity)]
      calc L^2 ≤ (2*B)*z := by linarith
        _ ≤ B^8*z := mul_le_mul_of_nonneg_right (by linarith) z0.le
        _ = B^8*z*1 := by ring
        _ ≤ B^8*z*B^2 := by gcongr; exact one_le_pow₀ B1
    fl := fun h => by rw [f0 h]; unfold et; ring
    f1 := fun h => by
      have := f1 h
      have p : 0 < et μ ν N N' := by by_contra k; push Not at k; nlinarith
      exact this.trans (by gcongr; simpa using pw 1 (by norm_num))
    f2 := fun h => by
      calc (1:ℝ) ≤ B^8*1 := by linarith
        _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by linarith) }
end Crumple
