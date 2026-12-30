import Crumple2.TriE
import Crumple2.CascLim
/-! # Limits of the relative positions in the cascade -/
open Real Set Filter Topology MeasureTheory
noncomputable section
namespace Crumple.Casc

/-- difference of lifted points -/
def sb (P Q : L5) : L5 := ⟨P.a - Q.a, P.b - Q.b, P.X - Q.X, P.Y - Q.Y, P.Z - Q.Z⟩
/-- the previous row -/
def dn (P : L5) : L5 := ⟨(P.a - 23/64) * (6/5), 2 * P.b, 40/3 * P.X, 8 * P.Y, 4 * P.Z⟩
lemma up_dn (P : L5) : up (dn P) = P := by unfold up dn; ext <;> simp only <;> ring
/-- rotation about the axis of the bent sheet by the angle `-φ` -/
def rr (b φ : ℝ) (P : L5) : L5 := ⟨P.a, P.b - φ/b, P.X,
  ((b^3*P.Y + b*P.b) * cos φ - (1 - b^2*P.Z) * sin φ - (b*P.b - φ))/b^3, (1 - (1 - b^2*P.Z) * cos φ - (b^3*P.Y + b*P.b) * sin φ)/b^2⟩
lemma rr_ring {b : ℝ} (hb : b ≠ 0) (φ r f a y X : ℝ) : rr b φ (ring b r f a y X) = ring b r (f - φ) a (y - φ/b) X := by
  unfold rr ring; rw [sin_sub, cos_sub]; ext <;> simp only <;> field_simp <;> ring
lemma rr_zero {b : ℝ} (hb : b ≠ 0) (P : L5) : rr b 0 P = P := by
  unfold rr; rw [cos_zero, sin_zero]; ext <;> simp only <;> field_simp <;> ring
lemma rr_lp {b : ℝ} (hb : b ≠ 0) (φ s : ℝ) (P Q : L5) : rr b φ (lp s P Q) = lp s (rr b φ P) (rr b φ Q) := by
  unfold rr lp; ext <;> simp only <;> field_simp <;> ring

/-- limits of lifted points -/
structure TL {T : Type*} (F : Filter T) (f : T → L5) (P : L5) : Prop where
  a : Tendsto (fun z => (f z).a) F (𝓝 P.a)
  b : Tendsto (fun z => (f z).b) F (𝓝 P.b)
  X : Tendsto (fun z => (f z).X) F (𝓝 P.X)
  Y : Tendsto (fun z => (f z).Y) F (𝓝 P.Y)
  Z : Tendsto (fun z => (f z).Z) F (𝓝 P.Z)
namespace TL
variable {T : Type*} {F : Filter T} {f g : T → L5} {P Q : L5}
lemma congr (h : TL F f P) (e : P = Q) : TL F f Q := e ▸ h
lemma const (P : L5) : TL F (fun _ => P) P := ⟨tendsto_const_nhds, tendsto_const_nhds, tendsto_const_nhds, tendsto_const_nhds, tendsto_const_nhds⟩
lemma up (h : TL F f P) : TL F (fun z => up (f z)) (up P) :=
  ⟨tendsto_const_nhds.add (h.a.const_mul _), h.b.div_const _, h.X.const_mul _, h.Y.div_const _, h.Z.div_const _⟩
lemma dn (h : TL F f P) : TL F (fun z => dn (f z)) (dn P) :=
  ⟨(h.a.sub_const _).mul_const _, h.b.const_mul _, h.X.const_mul _, h.Y.const_mul _, h.Z.const_mul _⟩
lemma sb (h : TL F f P) (k : TL F g Q) : TL F (fun z => sb (f z) (g z)) (sb P Q) :=
  ⟨h.a.sub k.a, h.b.sub k.b, h.X.sub k.X, h.Y.sub k.Y, h.Z.sub k.Z⟩
lemma lp {s : T → ℝ} {s₀ : ℝ} (hs : Tendsto s F (𝓝 s₀)) (h : TL F f P) (k : TL F g Q) : TL F (fun z => lp (s z) (f z) (g z)) (lp s₀ P Q) := by
  have m := tendsto_const_nhds (x := (1:ℝ)).sub hs
  exact ⟨(m.mul h.a).add (hs.mul k.a), (m.mul h.b).add (hs.mul k.b), (m.mul h.X).add (hs.mul k.X), (m.mul h.Y).add (hs.mul k.Y),
    (m.mul h.Z).add (hs.mul k.Z)⟩
/-- the parameter at which the abscissa is `e` -/
lemma par {e : ℝ} (h : TL F f P) (k : TL F g Q) (hd : Q.a - P.a ≠ 0) :
    Tendsto (fun z => (e - (f z).a) / ((g z).a - (f z).a)) F (𝓝 ((e - P.a) / (Q.a - P.a))) :=
  (h.a.const_sub e).div (k.a.sub h.a) hd
lemma CC {u : T → V4} (h : Tendsto u F (𝓝 0)) : TL F (fun z => CC (u z)) (CC 0) := by
  have k := LC.CC (f := fun v : V4 => v) (x := 0) continuousAt_id
  exact ⟨k.a.tendsto.comp h, k.b.tendsto.comp h, k.X.tendsto.comp h, k.Y.tendsto.comp h, k.Z.tendsto.comp h⟩
lemma PP {m n : T → ℝ} (hm : Tendsto m F (𝓝 0)) (hn : Tendsto n F (𝓝 0)) (h : TL F f P) (k : TL F g Q) (h0 : dt P Q ≠ 0) :
    TL F (fun z => PP (m z) (n z) (f z) (g z)) (PP 0 0 P Q) := by
  have hr : ∀ {f : T → L5} {P : L5}, TL F f P → Tendsto (fun z => rh (m z) (n z) (f z)) F (𝓝 (rh 0 0 P)) := fun h =>
    ((h.X.mul h.a).add (h.Y.mul h.b)).add ((((h.Z.pow 2).add (hm.mul (h.Y.pow 2))).add (hn.mul (h.X.pow 2))).div_const 2)
  have hd : Tendsto (fun z => dt (f z) (g z)) F (𝓝 (dt P Q)) := (h.X.mul k.Y).sub (h.Y.mul k.X)
  exact ⟨(((hr h).mul k.Y).sub ((hr k).mul h.Y)).div hd h0, ((h.X.mul (hr k)).sub (k.X.mul (hr h))).div hd h0,
    tendsto_const_nhds, tendsto_const_nhds, tendsto_const_nhds⟩
lemma near (h : TL F f P) {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ z in F, Star.Near δ (f z) P := by
  have k : ∀ {g : T → ℝ} {x : ℝ}, Tendsto g F (𝓝 x) → ∀ᶠ z in F, |g z - x| ≤ δ := fun h => by
    filter_upwards [h.eventually (Metric.closedBall_mem_nhds _ hδ)] with z hz
    rwa [Real.dist_eq] at hz
  filter_upwards [k h.a, k h.b, k h.X, k h.Y, k h.Z] with z a b c d e using ⟨a, b, c, d, e⟩
end TL

/-- row data: half angle, `ν`, edge data of the rows `J-1, J, J+1, J+2` -/
abbrev ZZ := ℝ × ℝ × (Fin 4 → V4)
def FF : Filter ZZ := 𝓝[>] (0:ℝ) ×ˢ (𝓝 (0:ℝ) ×ˢ 𝓝 (0 : Fin 4 → V4))
lemma FF_b : Tendsto (fun z : ZZ => z.1) FF (𝓝[>] 0) := tendsto_fst
lemma FF_b0 : Tendsto (fun z : ZZ => z.1) FF (𝓝 0) := FF_b.mono_right nhdsWithin_le_nhds
lemma FF_n : Tendsto (fun z : ZZ => z.2.1) FF (𝓝 0) := tendsto_fst.comp tendsto_snd
lemma FF_u (i : Fin 4) : Tendsto (fun z : ZZ => z.2.2 i) FF (𝓝 0) := by
  have h : Tendsto (fun z : ZZ => z.2.2) FF (𝓝 0) := tendsto_snd.comp tendsto_snd
  exact (tendsto_pi_nhds.1 h) i
lemma FF_sc {f : ℝ → ℝ} {c x : ℝ} (hc : 0 < c) (h : Tendsto f (𝓝[>] 0) (𝓝 x)) : Tendsto (fun z : ZZ => f (c * z.1)) FF (𝓝 x) := by
  refine h.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
  · have := FF_b0.const_mul c; rwa [mul_zero] at this
  · filter_upwards [FF_b.eventually self_mem_nhdsWithin] with z hz
    exact mul_pos hc hz

/-- limit value of `(1-r)/b²` -/
def Ze (r : ℝ → ℝ) (ζ : ℝ) : Prop := Tendsto (fun b => (1 - r b)/b^2) (𝓝[>] 0) (𝓝 ζ)
lemma ze_rv : Ze rv (-1/6) := by
  refine small_sq (K := 4) fun b h0 h1 => ?_
  have := ww_aux (S := sin b) (C := 1) (c := 0) (B := 0) h0 h1 (sinb h0 h1) (by simp) le_rfl (by norm_num)
  unfold rv; rw [mul_one] at this; convert this using 2 <;> norm_num
lemma ze_rm : Ze rm (1/3) := by
  refine small_sq (K := 2*(5/96)+4) fun b h0 h1 => ?_
  have := ww_aux (S := sin b) (C := cos b) (c := 1/2) (B := 5/96) h0 h1 (sinb h0 h1) (by
    have := cosb h0 h1; rw [mul_comm (5/96:ℝ)]; convert this using 2; ring) (by norm_num) (by norm_num [abs_of_pos])
  unfold rm; convert this using 2; norm_num
lemma Ze.half {r : ℝ → ℝ} {ζ : ℝ} (h : Ze r ζ) : Ze (fun b => r (b/2)) (ζ/4) := by
  have := (h.comp half_lim).div_const 4
  refine this.congr fun b => ?_
  simp only [Function.comp]
  rcases eq_or_ne b 0 with rfl | hb
  · simp
  · field_simp; ring
lemma Ze.one {r : ℝ → ℝ} {ζ : ℝ} (h : Ze r ζ) : Tendsto r (𝓝[>] 0) (𝓝 1) := by
  have h1 : Tendsto (fun b : ℝ => b^2) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun b : ℝ => b^2) (𝓝 0) (𝓝 (0^2)) := (continuous_pow 2).tendsto 0
    rw [zero_pow two_ne_zero] at this; exact this.mono_left nhdsWithin_le_nhds
  have := (h.mul h1).const_sub 1
  rw [mul_zero, sub_zero] at this
  refine this.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with b hb
  have : b ≠ 0 := (mem_Ioi.1 hb).ne'
  field_simp; ring
lemma sin_l1 (k : ℝ) : Tendsto (fun b : ℝ => sin (k*b)/b) (𝓝[>] 0) (𝓝 k) := by
  have h : HasDerivAt (fun b : ℝ => sin (k*b)) (cos (k*0) * (k*1)) 0 := ((hasDerivAt_id (0:ℝ)).const_mul k).sin
  have := h.tendsto_slope_zero_right
  simpa [div_eq_inv_mul] using this
lemma cos_l1 (k : ℝ) : Tendsto (fun b : ℝ => cos (k*b)) (𝓝[>] 0) (𝓝 1) := by
  have : Tendsto (fun b : ℝ => cos (k*b)) (𝓝 0) (𝓝 (cos (k*0))) := (by fun_prop : Continuous fun b : ℝ => cos (k*b)).tendsto 0
  rw [mul_zero, cos_zero] at this; exact this.mono_left nhdsWithin_le_nhds
lemma abs_scale {f : ℝ → ℝ} {c : ℝ} (h : Tendsto (fun x : ℝ => f x) (𝓝[>] 0) (𝓝 c)) {k : ℝ} (hk : 0 < k) :
    Tendsto (fun b : ℝ => f (k*b)) (𝓝[>] 0) (𝓝 c) := by
  refine h.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
  · have : Tendsto (fun b : ℝ => k*b) (𝓝 0) (𝓝 (k*0)) := (continuous_const.mul continuous_id).tendsto 0
    rw [mul_zero] at this; exact this.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with b hb using mul_pos hk (mem_Ioi.1 hb)
lemma cos_l2 (k : ℝ) : Tendsto (fun b : ℝ => (1 - cos (k*b))/b^2) (𝓝[>] 0) (𝓝 (k^2/2)) := by
  have key : ∀ k : ℝ, 0 < k → Tendsto (fun b : ℝ => (1 - cos (k*b))/b^2) (𝓝[>] 0) (𝓝 (k^2/2)) := fun k hk => by
    have := (abs_scale hh1_lim hk).const_mul (-k^2)
    rw [show -k^2 * (-1/2) = k^2/2 by ring] at this
    refine this.congr fun b => ?_
    unfold hh1; rcases eq_or_ne b 0 with rfl | hb
    · simp
    · field_simp; ring
  rcases lt_trichotomy k 0 with h | rfl | h
  · have := key (-k) (by linarith)
    simpa [neg_mul, cos_neg] using this
  · simp
  · exact key k h
lemma sin_l3 (k : ℝ) : Tendsto (fun b : ℝ => (sin (k*b) - k*b)/b^3) (𝓝[>] 0) (𝓝 (-k^3/6)) := by
  have base : Tendsto (fun b : ℝ => (sin b - b)/b^3) (𝓝[>] 0) (𝓝 (-1/6)) := by
    refine small_sq (K := 1) fun b h0 h1 => ?_
    have s := sinb h0 h1
    have e : (sin b - b)/b^3 - (-1/6) = (sin b - (b - b^3/6))/b^3 := by field_simp; ring
    rw [e, abs_div, abs_of_pos (by positivity : 0 < b^3), div_le_iff₀ (by positivity)]
    nlinarith [pow_pos h0 4]
  have key : ∀ k : ℝ, 0 < k → Tendsto (fun b : ℝ => (sin (k*b) - k*b)/b^3) (𝓝[>] 0) (𝓝 (-k^3/6)) := fun k hk => by
    have := (abs_scale base hk).const_mul (k^3)
    rw [show k^3 * (-1/6) = -k^3/6 by ring] at this
    refine this.congr fun b => ?_
    rcases eq_or_ne b 0 with rfl | hb
    · simp
    · field_simp
  rcases lt_trichotomy k 0 with h | rfl | h
  · have := (key (-k) (by linarith)).neg
    rw [show -(-(-k)^3/6) = -k^3/6 by ring] at this
    refine this.congr fun b => ?_
    rw [neg_mul, sin_neg]; ring
  · simp
  · exact key k h

/-- limit of a vertex of the bent sheet at the relative height `k` -/
def rl (a k X ζ : ℝ) : L5 := ⟨a, k, X, -k^3/6 - k*ζ, k^2/2 + ζ⟩
lemma TL_ring {r : ℝ → ℝ} {ζ : ℝ} (h : Ze r ζ) {a : ZZ → ℝ} {a₀ : ℝ} (ha : Tendsto a FF (𝓝 a₀)) (k X : ℝ) :
    TL FF (fun z => ring z.1 (r z.1) (k*z.1) (a z) k X) (rl a₀ k X ζ) := by
  refine ⟨ha, tendsto_const_nhds, tendsto_const_nhds, ?_, ?_⟩
  · have h1 : Tendsto (fun b : ℝ => (r b * sin (k*b) - b*k)/b^3) (𝓝[>] 0) (𝓝 (-k^3/6 - k*ζ)) := by
      have := (sin_l3 k).sub ((sin_l1 k).mul h)
      refine this.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with b hb
      have : b ≠ 0 := (mem_Ioi.1 hb).ne'
      field_simp; ring
    exact h1.comp FF_b
  · have h1 : Tendsto (fun b : ℝ => (1 - r b * cos (k*b))/b^2) (𝓝[>] 0) (𝓝 (k^2/2 + ζ)) := by
      have := (cos_l2 k).add (h.mul (cos_l1 k))
      rw [mul_one] at this
      refine this.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with b hb
      have : b ≠ 0 := (mem_Ioi.1 hb).ne'
      field_simp; ring
    exact h1.comp FF_b

/-- abscissae with a scaled row -/
lemma FF_ab {f : ℝ → ℝ → ℝ} {x : ℝ} (h : Tendsto (fun q : ℝ × ℝ => f q.1 q.2) (𝓝[>] 0 ×ˢ 𝓝 0) (𝓝 x)) {c d : ℝ} (hc : 0 < c) :
    Tendsto (fun z : ZZ => f (c * z.1) (d * z.2.1)) FF (𝓝 x) := by
  refine h.comp (Tendsto.prodMk (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩) ?_)
  · have := FF_b0.const_mul c; rwa [mul_zero] at this
  · filter_upwards [FF_b.eventually self_mem_nhdsWithin] with z hz using mul_pos hc hz
  · have := FF_n.const_mul d; rwa [mul_zero] at this
lemma aA'_l : Tendsto (fun q : ℝ × ℝ => aA' q.1 q.2) (𝓝[>] 0 ×ˢ 𝓝 0) (𝓝 (9/128)) := by
  have := ((tendsto_pi_nhds.1 rowPar_lim) 4).const_add (9/128)
  rw [show (9/128 : ℝ) + (0 : Par) 4 = 9/128 by simp] at this
  exact this
lemma aB'_l : Tendsto (fun q : ℝ × ℝ => aB' q.1 q.2) (𝓝[>] 0 ×ˢ 𝓝 0) (𝓝 (-15/128)) := by
  have := aB'_lim.sub_const (15/128); simp only [add_sub_cancel_right] at this; convert this using 2; norm_num
lemma aB_l : Tendsto (fun q : ℝ × ℝ => aB q.1 q.2) (𝓝[>] 0 ×ˢ 𝓝 0) (𝓝 (-1/8)) := by
  have := aB_lim.sub_const (1/8); simp only [add_sub_cancel_right] at this; convert this using 2; norm_num
end Crumple.Casc
