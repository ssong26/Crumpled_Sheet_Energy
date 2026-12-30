import Crumple2.GS
/-! # The star of a vertex on the edge of the hole: half space, and the class -/
open Real Set Filter Topology MeasureTheory
noncomputable section
namespace Crumple
open Casc
namespace GR
variable {r : Prop} {B lam μ ν : ℝ} {D N N' g o : L5} {s s1 h1 s2 h2 s4 h4 : ℝ} (H : GR r B lam μ ν D N N' g o s s1 h1 s2 h2 s4 h4)
include H
lemma SnB (hr : r) : 1 ≤ B^3 * |Sn μ N N'| := by
  have b1 := H.B1; have l1 := H.l1; have b2 := H.B2
  have M := @Ob.mul B lam; have A := @Ob.add B lam; have S := @Ob.sub B lam
  have e := Sn_sq H.Na H.Nb H.Na' H.Nb' H.qN H.qN'
  obtain ⟨-, -, a, b, c⟩ := H.bN; obtain ⟨-, -, a', b', c'⟩ := H.bN'
  have m := H.mo; have n := H.no; have t : Ob B lam 1 0 2 := Ob.two b2
  have x2 := M b1 l1 a a; have x2' := M b1 l1 a' a'
  have R : Ob B lam 30 0 (2*N.X^2*μ*ν*N'.X^2 - N.X^2 + 2*N.X*N.Y*μ^2*N'.X*N'.Y + 2*N.X*N.Y*μ*N'.X + 2*N.X*N.Z*μ*N'.X*N'.Z + 2*N.X*μ*N'.X*N'.Y + 2*N.X*N'.X - N'.X^2) := by
    simp only [sq]
    refine (S b2 l1 (A b2 l1 (A b2 l1 (A b2 l1 (A b2 l1 (A b2 l1 (S b2 l1 (M b1 l1 (M b1 l1 (M b1 l1 (M b1 l1 t x2) m) n) x2') x2) (M b1 l1 (M b1 l1 (M b1 l1 (M b1 l1 (M b1 l1 t a) b) (M b1 l1 m m)) a') b'))
      (M b1 l1 (M b1 l1 (M b1 l1 (M b1 l1 t a) b) m) a')) (M b1 l1 (M b1 l1 (M b1 l1 (M b1 l1 (M b1 l1 t a) c) m) a') c')) (M b1 l1 (M b1 l1 (M b1 l1 (M b1 l1 t a) m) a') b')) (M b1 l1 (M b1 l1 t a) a')) x2').mono b1 l1 ?_ ?_ <;> norm_num
  set W := 2*N.X^2*μ*ν*N'.X^2 - N.X^2 + 2*N.X*N.Y*μ^2*N'.X*N'.Y + 2*N.X*N.Y*μ*N'.X + 2*N.X*N.Z*μ*N'.X*N'.Z + 2*N.X*μ*N'.X*N'.Y + 2*N.X*N'.X - N'.X^2
  have f1 := H.f1 hr; have f0 := H.pos f1; have f2 := H.f2 hr
  set η := et μ ν N N'
  have f2' : 1 ≤ B * (4 - μ*η) := f2.trans (by have := mul_nonneg (mul_nonneg H.ν0.le (sq_nonneg D.b)) f0.le; exact mul_le_mul_of_nonneg_left (by linarith) (by linarith))
  have p := mul3 f1 f2'
  have ν' : ν * B^60 ≤ 1 := by
    have : B^60 ≤ lam^2 := H.lb.trans (by nlinarith)
    exact (mul_le_mul_of_nonneg_left this H.ν0.le).trans H.ν1
  have w : |4*ν*W| * B^20 ≤ 1 := by
    unfold Ob at R; rw [pow_zero, mul_one] at R
    rw [abs_mul, abs_mul, abs_of_pos H.ν0, abs_of_pos (by norm_num : (0:ℝ) < 4)]
    have b4 : 4 ≤ B^2 := by nlinarith
    have n0 := H.ν0.le
    calc 4*ν * |W| * B^20 ≤ B^2*ν*B^30*B^20 := mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_right b4 n0) R (abs_nonneg _) (by positivity)) (by positivity)
      _ = ν * B^52 := by ring
      _ ≤ ν * B^60 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ b1 (by norm_num)) n0
      _ ≤ 1 := ν'
  have w1 : B^2 * |4*ν*W| ≤ 1/2 := by
    have : 2 * B^2 ≤ B^20 := by
      calc 2*B^2 ≤ B*B^2 := by gcongr
        _ = B^3 := by ring
        _ ≤ _ := pow_le_pow_right₀ b1 (by norm_num)
    have := mul_le_mul_of_nonneg_left this (abs_nonneg (4*ν*W)); linarith
  have q : 1/2 ≤ B^2 * (4 * Sn μ N N'^2) := by
    rw [e]; have := mul_le_mul_of_nonneg_left (neg_abs_le (4*ν*W)) (by positivity : 0 ≤ B^2); linarith
  by_contra c
  have c := not_le.1 c
  have : (B^3 * |Sn μ N N'|)^2 < 1 := by
    have := pow_lt_pow_left₀ c (by positivity) (two_ne_zero); simpa using this
  rw [mul_pow, sq_abs] at this
  have b8 : 8 * B^2 ≤ (B^3)^2 := by
    have : (8:ℝ) ≤ B^3 := by nlinarith
    calc 8*B^2 ≤ B^3*B^3 := mul_le_mul this (pow_le_pow_right₀ b1 (by norm_num)) (by positivity) (by positivity)
      _ = _ := by ring
  nlinarith [sq_nonneg (Sn μ N N')]
/-- the vector of the half space -/
theorem hem (hr : r) : ∃ C : L5, C.a = 0 ∧ C.b = 0 ∧ |C.X| ≤ ((lam^6)⁻¹)⁻¹ ∧ |C.Y| ≤ ((lam^6)⁻¹)⁻¹ ∧ |C.Z| ≤ ((lam^6)⁻¹)⁻¹ ∧
    ∀ i, (lam^6)⁻¹ ≤ bf μ ν (gQ D N N' g o s s1 h1 s2 h2 s4 h4 i) C := by
  have b1 := H.B1; have l1 := H.l1; have b2 := H.B2
  have p : (0:ℝ) < lam := by linarith
  have MM := @Ob.mul B lam; have A := @Ob.add B lam; have S := @Ob.sub B lam
  obtain ⟨σ, σ1, σ2⟩ : ∃ σ : ℝ, |σ| = 1 ∧ σ * Sn μ N N' = |Sn μ N N'| := by
    rcases le_total 0 (Sn μ N N') with h | h
    · exact ⟨1, by simp, by rw [one_mul, abs_of_nonneg h]⟩
    · exact ⟨-1, by simp, by rw [abs_of_nonpos h]; ring⟩
  have sn := H.SnB hr
  obtain ⟨m1, m2⟩ := bf_M (μ := μ) (ν := ν) (σ := σ) H.Nb H.Nb'
  rw [σ2] at m1 m2
  set V := Mv μ σ N N'
  have oσ : Ob B lam 0 0 σ := by unfold Ob; rw [σ1]; simp
  have z : ∀ j, Ob B lam 0 j 0 := fun j => by unfold Ob; rw [abs_zero]; positivity
  have bV : Lb B lam 4 0 V := by
    obtain ⟨-, -, -, b, c⟩ := H.bN; obtain ⟨-, -, -, b', c'⟩ := H.bN'
    refine ⟨(z 0).mono b1 l1 (by norm_num) le_rfl, (z 0).mono b1 l1 (by norm_num) le_rfl, (z 0).mono b1 l1 (by norm_num) le_rfl, ?_, ?_⟩
    · exact (MM b1 l1 oσ.neg (A b2 l1 c c')).mono b1 l1 (by norm_num) le_rfl
    · exact (MM b1 l1 oσ (A b2 l1 (Ob.two b2) (MM b1 l1 H.mo (A b2 l1 b b')))).mono b1 l1 (by norm_num) le_rfl
  have K0 : Ob B lam 12 0 (B^12) := by unfold Ob; rw [abs_of_pos (by positivity)]; simp
  have oo : Lb B lam 1 2 o := by
    have X0 : 0 ≤ o.X := by have := H.oX; by_contra n; nlinarith [mul_nonneg (by linarith : 0 ≤ B) (neg_nonneg.2 (not_le.1 n).le)]
    refine ⟨H.oa ▸ (z 2).mono b1 l1 (by norm_num) le_rfl, H.ob ▸ (z 2).mono b1 l1 (by norm_num) le_rfl, ?_, H.oY.mono b1 l1 le_rfl (by norm_num), H.oZ.mono b1 l1 le_rfl (by norm_num)⟩
    unfold Ob; rw [abs_of_nonneg X0, pow_one]; exact H.oX'
  obtain ⟨-, -, c3, c4, c5⟩ := Lb.cb b2 l1 (Ob.one (B := B) (lam := lam)) K0 oo bV
  refine ⟨cb 1 o (B^12) V, by simp [cb, V, Mv, H.oa], by simp [cb, V, Mv, H.ob], H.up c3 (by norm_num) (by norm_num), H.up c4 (by norm_num) (by norm_num), H.up c5 (by norm_num) (by norm_num), ?_⟩
  -- the parts
  have eo : ∀ P, bf μ ν P (cb 1 o (B^12) V) = bf μ ν P (sb o g) + bf μ ν P g + B^12 * bf μ ν P V := fun P => by
    rw [bf_cb']; unfold bf sb; ring
  have yD : |bf μ ν D g + B^12 * bf μ ν D V| ≤ B^25 := by
    have := (A b2 l1 (Lb.bf b2 l1 H.mo H.no H.bD H.bg) (MM b1 l1 K0 (Lb.bf b2 l1 H.mo H.no H.bD bV))).mono b1 l1 (k' := 25) (j' := 0) (by norm_num) le_rfl
    unfold Ob at this; simpa using this
  have yN : ∀ {F : L5}, Lb B lam 1 0 F → |bf μ ν F g| ≤ B^8 := fun h => by
    have := (Lb.bf b2 l1 H.mo H.no h H.bg).mono b1 l1 (k' := 8) (j' := 0) (by norm_num) le_rfl
    unfold Ob at this; simpa using this
  have kS : B^9 ≤ B^12 * |Sn μ N N'| := by
    calc B^9 = B^9 * 1 := by ring
      _ ≤ B^9 * (B^3 * |Sn μ N N'|) := mul_le_mul_of_nonneg_left sn (by positivity)
      _ = _ := by ring
  have b9 : 2 * B^8 ≤ B^9 := by rw [pow_succ]; nlinarith [pow_pos (by linarith : 0 < B) 8]
  have b8 : 1 ≤ B^8 := one_le_pow₀ b1
  set YD := bf μ ν D g + B^12 * bf μ ν D V
  have edg : ∀ {h s u : ℝ}, 0 < h → |s| * lam ≤ B^15*h → |u| ≤ B^8 → h/2 ≤ h*(u + B^12 * |Sn μ N N'|) + s*YD := fun {h s u} h0 hs hu => by
    have q1 : h * B^8 ≤ h*(u + B^12 * |Sn μ N N'|) := mul_le_mul_of_nonneg_left (by linarith [neg_abs_le u]) h0.le
    have q2 : |s*YD| * B^20 ≤ h := by
      rw [abs_mul]
      have : |s| * |YD| ≤ |s| * B^25 := mul_le_mul_of_nonneg_left yD (abs_nonneg _)
      refine le_of_mul_le_mul_left (a := B^15) ?_ (by positivity)
      calc B^15 * (|s| * |YD| * B^20) ≤ B^15 * (|s| * B^25 * B^20) := by gcongr
        _ = |s| * B^60 := by ring
        _ ≤ |s| * lam := mul_le_mul_of_nonneg_left H.lb (abs_nonneg _)
        _ ≤ _ := hs
    have q3 : |s*YD| ≤ h/2 := by
      have : 2 ≤ B^20 := b2.trans (le_self_pow₀ b1 (by norm_num))
      nlinarith [mul_le_mul_of_nonneg_left this (abs_nonneg (s*YD))]
    nlinarith [neg_abs_le (s*YD)]
  have big : ∀ {n : ℕ}, n ≤ 50 → B^n * 4 ≤ lam := fun {n} hn => by
    calc B^n*4 ≤ B^n*B^2 := mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
      _ = B^(n+2) := by ring
      _ ≤ lam := H.pw (by omega)
  have h20 := H.pos H.h20; have h40 := H.pos H.h40; have s0 := H.pos H.s0; have h10 := H.pos H.h10
  intro i; fin_cases i
  · -- the crease
    show _ ≤ bf μ ν (cb s D 0 N) _
    rw [eo, show bf μ ν (cb s D 0 N) (sb o g) + bf μ ν (cb s D 0 N) g + B^12 * bf μ ν (cb s D 0 N) V = s * (bf μ ν D (sb o g) + YD) by simp only [bf_cb, YD]; ring]
    refine H.low (n := 1) (j := 0) ?_ (by norm_num) (by norm_num)
    have : 1 ≤ bf μ ν D (sb o g) + YD := by
      have d := H.βD.1; have y := neg_abs_le YD
      have k1 := big (n := 27) (by norm_num)
      have k2 : lam ≤ lam^2 := by nlinarith
      have : B^2 * (1 + B^25) ≤ B^2 * bf μ ν D (sb o g) := by
        refine le_trans ?_ d
        have e1 : B^2 ≤ B^27 := pow_le_pow_right₀ b1 (by norm_num)
        have e2 : B^2 * B^25 = B^27 := by ring
        linarith [pow_pos (by linarith : 0 < B) 27]
      have := le_of_mul_le_mul_left this (by positivity); linarith
    rw [pow_one, pow_zero, mul_one]
    calc 1 ≤ (B*s) * _ := one_le_mul_of_one_le_of_one_le H.s0 this
      _ = _ := by ring
  · show _ ≤ bf μ ν (cb s1 D h1 N) _
    rw [eo, show bf μ ν (cb s1 D h1 N) (sb o g) + bf μ ν (cb s1 D h1 N) g + B^12 * bf μ ν (cb s1 D h1 N) V =
      (s1 * bf μ ν D (sb o g) + h1 * bf μ ν N (sb o g)) + s1*YD + h1*(bf μ ν N g + B^12 * |Sn μ N N'|) by simp only [bf_cb, YD, m1]; ring]
    refine H.low (n := 1) (j := 0) ?_ (by norm_num) (by norm_num)
    have q1 : 0 ≤ h1*(bf μ ν N g + B^12 * |Sn μ N N'|) := mul_nonneg h10.le (by linarith [neg_abs_le (bf μ ν N g), yN H.bN])
    have q2 : |s1*YD| ≤ B^26 := by
      have q := H.s1B; unfold Ob at q
      rw [abs_mul]; calc _ ≤ (B^1*lam^0) * B^25 := mul_le_mul q yD (abs_nonneg _) (by positivity)
                      _ = _ := by ring
    have q3 := neg_abs_le (s1*YD)
    have k1 := big (n := 27) (by norm_num)
    have k2 : lam ≤ lam^2 := by nlinarith
    have e2 : B * B^26 = B^27 := by ring
    have p1 := H.p1
    have e1 : 1 ≤ B^27 := one_le_pow₀ b1
    rw [pow_one, pow_zero, mul_one]
    have : B * (s1*YD) ≥ -B^27 := by rw [← e2]; nlinarith
    have := mul_nonneg (by linarith : 0 ≤ B) q1
    linarith
  · show _ ≤ bf μ ν (cb s2 D h2 N) _
    rw [eo, show bf μ ν (cb s2 D h2 N) (sb o g) + bf μ ν (cb s2 D h2 N) g + B^12 * bf μ ν (cb s2 D h2 N) V =
      (s2 * bf μ ν D (sb o g) + h2 * bf μ ν N (sb o g)) + (h2*(bf μ ν N g + B^12 * |Sn μ N N'|) + s2*YD) by simp only [bf_cb, YD, m1]; ring, H.e2, zero_add]
    refine H.low (n := 2) (j := 0) ?_ (by norm_num) (by norm_num)
    have := edg h20 H.E2.2 (yN H.bN); have q := H.h20
    rw [pow_zero, mul_one]
    calc 1 ≤ B*h2 := q
      _ ≤ B*(B*(h2/2)) := by nlinarith [mul_pos (by linarith : 0 < B) h20]
      _ ≤ B*(B*(h2*(bf μ ν N g + B^12 * |Sn μ N N'|) + s2*YD)) := by gcongr
      _ = _ := by ring
  · show _ ≤ bf μ ν (sb o g) _
    rw [eo, H.qo, zero_add]
    have e1 : bf μ ν (sb o g) g + B^12 * bf μ ν (sb o g) V = o.X*g.a + ((((o.Y*g.b + o.Z*g.Z) + μ*(o.Y*g.Y)) + (ν*o.X)*g.X - bf μ ν g g) +
        B^12*((-g.b*V.Y + (o.Z-g.Z)*V.Z) + μ*((o.Y-g.Y)*V.Y))) := by
      unfold bf sb; simp only [H.oa, H.ob, show V.a = 0 from rfl, show V.b = 0 from rfl, show V.X = 0 from rfl]; ring
    rw [e1]
    obtain ⟨-, -, -, v3, v4⟩ := bV
    obtain ⟨g0, g1, g2, g3, g4⟩ := H.bg
    have E : Ob B lam 30 1 ((((o.Y*g.b + o.Z*g.Z) + μ*(o.Y*g.Y)) + (ν*o.X)*g.X - bf μ ν g g) + B^12*((-g.b*V.Y + (o.Z-g.Z)*V.Z) + μ*((o.Y-g.Y)*V.Y))) := by
      refine (A b2 l1 (S b2 l1 (A b2 l1 (A b2 l1 (A b2 l1 (MM b1 l1 H.oY g1) (MM b1 l1 H.oZ g4)) (MM b1 l1 H.mo (MM b1 l1 H.oY g3))) (MM b1 l1 H.nX g2)) (Lb.bf b2 l1 H.mo H.no H.bg H.bg))
        (MM b1 l1 K0 (A b2 l1 (A b2 l1 (MM b1 l1 g1.neg v3) (MM b1 l1 (S b2 l1 H.oZ g4) v4)) (MM b1 l1 H.mo (MM b1 l1 (S b2 l1 H.oY g3) v3))))).mono b1 l1 ?_ ?_ <;> norm_num
    have x0 : lam^(1+1) ≤ B^2 * (o.X*g.a) := by
      calc lam^(1+1) ≤ (B*o.X) * 1 := by simpa using H.oX
        _ ≤ (B*o.X)*(B*g.a) := mul_le_mul_of_nonneg_left H.ga (le_trans (by positivity) H.oX)
        _ = _ := by ring
    have := (H.dom x0 E (by norm_num)).1
    refine H.low (n := 3) (j := 0) ?_ (by norm_num) (by norm_num)
    rw [pow_zero, mul_one]
    exact (one_le_pow₀ l1).trans this
  · show _ ≤ bf μ ν (cb s4 D (-h4) N') _
    rw [eo, show bf μ ν (cb s4 D (-h4) N') (sb o g) + bf μ ν (cb s4 D (-h4) N') g + B^12 * bf μ ν (cb s4 D (-h4) N') V =
      (s4 * bf μ ν D (sb o g) - h4 * bf μ ν N' (sb o g)) + (h4*(-bf μ ν N' g + B^12 * |Sn μ N N'|) + s4*YD) by simp only [bf_cb, YD, m2]; ring, H.e4, zero_add]
    refine H.low (n := 2) (j := 0) ?_ (by norm_num) (by norm_num)
    have := edg h40 H.E4.2 (by rw [abs_neg]; exact yN H.bN'); have q := H.h40
    rw [pow_zero, mul_one]
    calc 1 ≤ B*h4 := q
      _ ≤ B*(B*(h4/2)) := by nlinarith [mul_pos (by linarith : 0 < B) h40]
      _ ≤ B*(B*(h4*(-bf μ ν N' g + B^12 * |Sn μ N N'|) + s4*YD)) := by gcongr
      _ = _ := by ring
end GR
open GR
variable {r : Prop} {B lam θ l : ℝ} {D N N' g o : L5} {s s1 h1 s2 h2 s4 h4 : ℝ}
/-- the star of a point of the edge of the hole -/
def gst (r : Prop) (D N N' g o : L5) (s s1 h1 s2 h2 s4 h4 : ℝ) : Star := stq (gre r) (gQ D N N' g o s s1 h1 s2 h2 s4 h4)
theorem gst_mg (H : GR r B lam (θ^2) (θ^2/l^2) D N N' g o s s1 h1 s2 h2 s4 h4) (θ1 : θ ≤ 1) (l1 : 1 ≤ l) :
    (gst r D N N' g o s s1 h1 s2 h2 s4 h4).Mg (lam^6)⁻¹ θ l := by
  have b1 := H.B1; have la := H.l1; have b2 := H.B2
  have p : (0:ℝ) < lam := by linarith
  have big : ∀ {n : ℕ}, n ≤ 60 → B^n ≤ lam := fun h => H.pw h
  have c1 : (lam^6)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ la)
  have d0 := H.βD0; have d1 := H.βD.1
  have low0 : ∀ {x : ℝ} {n : ℕ}, 1 ≤ B^n * x → n ≤ 60 → (lam^6)⁻¹ ≤ x := fun {x n} h hn => H.low (n := n) (j := 0) (by simpa using h) hn (by norm_num)
  have conv : ∀ P : L5, θ^2 * (P.a^2 + P.b^2/l^2) = θ^2*P.a^2 + θ^2/l^2*P.b^2 := fun P => by ring
  have A0 : d2 (cb s D 0 N) (cb s1 D h1 N) = s*h1 := by unfold d2 cb; simp only [H.Da, H.Na, H.Nb]; ring
  have A1 : d2 (cb s1 D h1 N) (cb s2 D h2 N) = s1*h2-h1*s2 := by unfold d2 cb; simp only [H.Da, H.Na, H.Nb]; ring
  have A4 : d2 (cb s4 D (-h4) N') (cb s D 0 N) = s*h4 := by unfold d2 cb; simp only [H.Da, H.Na, H.Nb, H.Na', H.Nb']; ring
  have n0 : NN (θ^2) (θ^2/l^2) (cb s4 D (-h4) N') (cb s1 D h1 N) = -(h1*h4*et (θ^2) (θ^2/l^2) N N') := by
    rw [NN_symm, NN_fold H.Na H.Nb H.Na' H.Nb' H.qD H.qN H.qN' H.DN H.DN']
  have n3 : NN (θ^2) (θ^2/l^2) (cb s2 D h2 N) (cb s4 D (-h4) N') = -(h2*h4*et (θ^2) (θ^2/l^2) N N') := NN_fold H.Na H.Nb H.Na' H.Nb' H.qD H.qN H.qN' H.DN H.DN' _ _ _ _
  refine ⟨θ1, l1, ?_, fun v => ?_, fun v => ⟨c1, le_rfl⟩, fun v => ?_, fun v hv => ?_, fun v hv => ?_, fun v hv => ?_, fun v hv => ?_⟩
  · show ((Fintype.card (Fin 5) : ℕ) : ℝ) ≤ _
    rw [inv_inv, Fintype.card_fin]; push_cast
    have : (5:ℝ) ≤ B^3 := by nlinarith
    calc (5:ℝ) ≤ B^3 := this
      _ ≤ lam := big (by norm_num)
      _ ≤ lam^6 := le_self_pow₀ la (by norm_num)
  · obtain ⟨a, b, c, d, e⟩ := H.comps v
    exact ⟨H.up a (by norm_num) (by norm_num), H.up b (by norm_num) (by norm_num), H.up c (by norm_num) (by norm_num), H.up d (by norm_num) (by norm_num), H.up e (by norm_num) (by norm_num)⟩
  · change Fin 5 at v; fin_cases v
    · show _ ≤ d2 (cb s D 0 N) (cb s1 D h1 N); rw [A0]; exact low0 (mul3 H.s0 H.h10) (by norm_num)
    · show _ ≤ d2 (cb s1 D h1 N) (cb s2 D h2 N); rw [A1]; exact low0 H.ar1 (by norm_num)
    · exact low0 H.ar2 (by norm_num)
    · exact low0 H.ar3 (by norm_num)
    · show _ ≤ d2 (cb s4 D (-h4) N') (cb s D 0 N); rw [A4]; exact low0 (mul3 H.s0 H.h40) (by norm_num)
  · change Fin 5 at v
    have e : ∀ {s h : ℝ} {F : L5}, F.a = 0 → (cb s D h F).a = s := fun {s h F} hF => by unfold cb; simp only [H.Da, hF]; ring
    have ed : ∀ {s h : ℝ}, 1 ≤ B*h → h ≤ B^4*lam*|s| → (lam^6)⁻¹ ≤ |s| := fun {s h} h0 h' => by
      refine H.low (n := 5) (j := 1) ?_ (by norm_num) (by norm_num)
      calc 1 ≤ B*h := h0
        _ ≤ B*(B^4*lam*|s|) := by gcongr
        _ = _ := by ring
    fin_cases v
    · show _ ≤ |(cb s D 0 N).a|; rw [e H.Na, abs_of_pos (H.pos H.s0)]; exact low0 (n := 1) (by simpa using H.s0) (by norm_num)
    · exact hv.elim
    · show _ ≤ |(cb s2 D h2 N).a|; rw [e H.Na]; exact ed H.h20 H.E2.1
    · show _ ≤ |(sb o g).a|; rw [show (sb o g).a = -g.a by unfold sb; simp only [H.oa]; ring, abs_neg, abs_of_pos (H.pos H.ga)]; exact low0 (n := 1) (by simpa using H.ga) (by norm_num)
    · show _ ≤ |(cb s4 D (-h4) N').a|; rw [e H.Na']; exact ed H.h40 H.E4.1
  · change Fin 5 at v; fin_cases v
    · show _ ≤ -NN _ _ (cb s4 D (-h4) N') (cb s1 D h1 N); rw [n0, neg_neg]
      exact low0 (n := 3) (by have := one_le_mul_of_one_le_of_one_le (mul3 H.h10 H.h40) (H.f1 hv); calc 1 ≤ _ := this
                                                                                                    _ = _ := by ring) (by norm_num)
    · exact hv.elim
    · show _ ≤ -NN _ _ (cb s1 D h1 N) (sb o g); rw [H.nn1]
      refine low0 (n := 1) ?_ (by norm_num)
      have := H.p1; have := one_le_pow₀ la (n := 2); rw [pow_one]; linarith
    · show _ ≤ -NN _ _ (cb s2 D h2 N) (cb s4 D (-h4) N'); rw [n3, neg_neg]
      exact low0 (n := 3) (by have := one_le_mul_of_one_le_of_one_le (mul3 H.h20 H.h40) (H.f1 hv); calc 1 ≤ _ := this
                                                                                                    _ = _ := by ring) (by norm_num)
    · show _ ≤ -NN _ _ (sb o g) (cb s D 0 N); rw [H.nn4]
      refine low0 (n := 3) ?_ (by norm_num)
      have := one_le_mul_of_one_le_of_one_le H.s0 ((one_le_pow₀ la (n := 2)).trans d1)
      have k := mul_pos (H.pos H.s0) d0
      calc 1 ≤ _ := this
        _ = B^3 * (s * bf (θ^2) (θ^2/l^2) D (sb o g)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  · change Fin 5 at v; fin_cases v
    · show _ ≤ 4*(d2 (cb s4 D (-h4) N') (cb s D 0 N) * d2 (cb s D 0 N) (cb s1 D h1 N)) + θ^2*((cb s D 0 N).a^2+(cb s D 0 N).b^2/l^2)*NN _ _ (cb s4 D (-h4) N') (cb s1 D h1 N)
      rw [A0, A4, n0, conv, show (cb s D 0 N).a = s by unfold cb; simp only [H.Da]; ring, show (cb s D 0 N).b = s*D.b by unfold cb; ring]
      refine low0 (n := 5) ?_ (by norm_num)
      have := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (mul3 H.s0 H.s0) (mul3 H.h10 H.h40)) (H.f2 hv)
      calc 1 ≤ _ := this
        _ = _ := by ring
    · exact hv.elim
    · show _ ≤ 4*(d2 (cb s1 D h1 N) (cb s2 D h2 N) * d2 (cb s2 D h2 N) (sb o g)) + θ^2*((cb s2 D h2 N).a^2+(cb s2 D h2 N).b^2/l^2)*NN _ _ (cb s1 D h1 N) (sb o g)
      rw [A1, conv]; exact H.low H.hi2 (by norm_num) (by norm_num)
    · show _ ≤ 4*(d2 (cb s2 D h2 N) (sb o g) * d2 (sb o g) (cb s4 D (-h4) N')) + θ^2*((sb o g).a^2+(sb o g).b^2/l^2)*NN _ _ (cb s2 D h2 N) (cb s4 D (-h4) N')
      rw [conv]; exact H.low (H.hi3 hv) (by norm_num) (by norm_num)
    · show _ ≤ 4*(d2 (sb o g) (cb s4 D (-h4) N') * d2 (cb s4 D (-h4) N') (cb s D 0 N)) + θ^2*((cb s4 D (-h4) N').a^2+(cb s4 D (-h4) N').b^2/l^2)*NN _ _ (sb o g) (cb s D 0 N)
      rw [A4, conv]; exact H.low H.hi4 (by norm_num) (by norm_num)
  · change Fin 5 at v; fin_cases v
    · show NN _ _ (cb s4 D (-h4) N') (cb s1 D h1 N) = 0; rw [n0, H.fl hv]; ring
    · exact NN_cb H.qD H.qN H.DN _ _ _ _
    · exact absurd trivial hv
    · show NN _ _ (cb s2 D h2 N) (cb s4 D (-h4) N') = 0; rw [n3, H.fl hv]; ring
    · exact absurd trivial hv
theorem gst_cls (H : GR r B lam (θ^2) (θ^2/l^2) D N N' g o s s1 h1 s2 h2 s4 h4) (θ1 : θ ≤ 1) (l1 : 1 ≤ l) (hr : r) (h : (gst r D N N' g o s s1 h1 s2 h2 s4 h4).Val θ l) :
    (gst r D N N' g o s s1 h1 s2 h2 s4 h4).Cls ((lam^6)⁻¹^4/2) θ l := by
  have la := H.l1
  refine (gst_mg H θ1 l1).cls h (by positivity) (inv_le_one_of_one_le₀ (one_le_pow₀ la)) ⟨(2 : Fin 5), trivial⟩ ?_
  obtain ⟨C, a, b, x, y, z, k⟩ := H.hem hr
  refine ⟨C, a, b, x, y, z, fun v => (k v).trans (le_of_eq ?_)⟩
  rw [show (gst r D N N' g o s s1 h1 s2 h2 s4 h4).P v = gQ D N N' g o s s1 h1 s2 h2 s4 h4 v from rfl]
  unfold bf; rw [a, b]; ring
end Crumple
