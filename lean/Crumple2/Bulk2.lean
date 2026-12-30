import Crumple2.Plate
/-! # Bulk vertices `B, B'` and the isometric edges of the bulk -/
open Real Set Filter Topology
noncomputable section
namespace Crumple.Casc

/-- the lifted point over `(a, y)` whose cross-section is the point at angle `f`, distance `r` from the cylinder axis -/
def ring (b r f a y X : ℝ) : L5 := ⟨a, y, X, (r * sin f - b * y) / b ^ 3, (1 - r * cos f) / b ^ 2⟩

lemma NN_ring {b : ℝ} (hb : b ≠ 0) (ν r f a y X r' f' a' y' X' : ℝ) :
    NN (b^2) ν (ring b r f a y X) (ring b r' f' a' y' X') = 2 * (a - a') * (X - X') + ν * (X - X')^2
      + (r^2 + r'^2 - 2 * r * r' * cos (f - f') - b^2 * (y - y')^2) / b^4 := by
  have s1 : sin f ^ 2 = 1 - cos f ^ 2 := by rw [sin_sq]
  have s2 : sin f' ^ 2 = 1 - cos f' ^ 2 := by rw [sin_sq]
  unfold NN ring; rw [cos_sub]; simp only
  field_simp
  linear_combination r^2 * s1 + r'^2 * s2

def rm (b : ℝ) : ℝ := b * cos b / sin b
def rv (b : ℝ) : ℝ := b / sin b

lemma A1_ring {b : ℝ} (hb : b ≠ 0) : A1 (hh1 b + 1/2) (ww1 b - 5/6) = ring b (rm b) b 0 1 (40/37) ∨ sin b = 0 := by
  by_cases h : sin b = 0
  · exact Or.inr h
  left; unfold A1 ring rm hh1 ww1; ext <;> simp only <;> field_simp <;> ring
lemma A2_ring {b : ℝ} (hb : b ≠ 0) (h : sin (b/2) ≠ 0) (a : ℝ) :
    A2 a (hh2 b + 1/8) (ww2 b - 11/24) = ring b (rv (b/2)) b (9/128 + a) 1 (3/37) := by
  have s : sin b = 2 * sin (b/2) * cos (b/2) := by rw [← sin_two_mul]; congr 1; ring
  unfold A2 ring rv hh2 ww2; ext <;> simp only
  · rw [s]; field_simp; ring
  · field_simp; ring
lemma up_ring {b : ℝ} (hb : b ≠ 0) (r f a y X : ℝ) :
    up (ring (b/2) r f a y X) = ring b r f (23/64 + 5/6 * a) (y/2) (3/40 * X) := by
  unfold up ring; ext <;> simp only <;> field_simp <;> ring

/-- squared chords -/
lemma ch1 {b : ℝ} (h : sin b ≠ 0) : rm b ^ 2 + rv b ^ 2 - 2 * rm b * rv b * cos (b - 2 * b) = b ^ 2 := by
  have e : b - 2 * b = -b := by ring
  have s := sin_sq b
  rw [e, cos_neg]; unfold rm rv; field_simp; linear_combination (-b^2) * s
lemma ch2 {b : ℝ} (h : sin (b/2) ≠ 0) : rv (b/2) ^ 2 + rv (b/2) ^ 2 - 2 * rv (b/2) * rv (b/2) * cos (b - 2 * b) = b ^ 2 := by
  have e : b - 2 * b = -(2 * (b/2)) := by ring
  have s := sin_sq (b/2)
  rw [e, cos_neg, cos_two_mul]; unfold rv; field_simp; linear_combination (-4 * b^2) * s
lemma ch3 {b : ℝ} (h : sin (b/2) ≠ 0) : rv (b/2) ^ 2 + rm (b/2) ^ 2 - 2 * rv (b/2) * rm (b/2) * cos (b - b/2) = (b/2) ^ 2 := by
  have e : b - b/2 = b/2 := by ring
  have s := sin_sq (b/2)
  rw [e]; unfold rm rv; field_simp; linear_combination (-b^2) * s

/-- squared radial or skew distances, divided by `b⁴` -/
def q1 (b : ℝ) : ℝ := (rm b ^ 2 + rv (b/2) ^ 2 - 2 * rm b * rv (b/2) * cos (b - 2 * b) - b ^ 2) / b ^ 4
def q2 (b : ℝ) : ℝ := (rv b - rv (b/2)) ^ 2 / b ^ 4
/-- abscissae of `B'`, `B` -/
def aB' (b ν : ℝ) : ℝ := (ν + q1 b) / 2
def aB (b ν : ℝ) : ℝ := aB' b ν - (ν + q2 b) / 2

def Bp (b ν : ℝ) : L5 := ring b (rv b) (2*b) (aB b ν) 2 (40/37)
def Bp' (b ν : ℝ) : L5 := ring b (rv (b/2)) (2*b) (aB' b ν) 2 (3/37)
/-- the vertex `B` of the next row, at height `2` -/
def Dp (b ν : ℝ) : L5 := ring b (rv (b/2)) (2*b) (23/64 + 5/6 * aB (b/2) (9/100 * ν)) 2 (3/37)

section
variable {b : ℝ} (hb : b ≠ 0) (h1 : sin b ≠ 0) (h2 : sin (b/2) ≠ 0) (ν : ℝ)
include hb h1 h2
abbrev A1b (b : ℝ) : L5 := A1 (hh1 b + 1/2) (ww1 b - 5/6)
abbrev A2b (b ν : ℝ) : L5 := A2 ((ν + b^2 * (hh1 b - hh2 b)^2 + (ww1 b - ww2 b)^2) / 2 - 9/128) (hh2 b + 1/8) (ww2 b - 11/24)

lemma A1b_ring : A1b b = ring b (rm b) b 0 1 (40/37) := (A1_ring hb).resolve_right h1
omit h1 in
lemma A2b_ring : A2b b ν = ring b (rv (b/2)) b (9/128 + ((ν + b^2 * (hh1 b - hh2 b)^2 + (ww1 b - ww2 b)^2) / 2 - 9/128)) 1 (3/37) :=
  A2_ring hb h2 _
omit h1 in
lemma nA1b_ring : up (A1b (b/2)) = ring b (rm (b/2)) (b/2) (23/64) (1/2) (3/37) := by
  have hb' : b/2 ≠ 0 := div_ne_zero hb two_ne_zero
  unfold A1b; rw [(A1_ring hb').resolve_right h2, up_ring hb]; congr 1 <;> ring
omit h1 h2 in
lemma nB_ring : up (Bp (b/2) (9/100*ν)) = ring b (rv (b/2)) b (23/64 + 5/6 * aB (b/2) (9/100 * ν)) 1 (3/37) := by
  unfold Bp; rw [up_ring hb]; congr 1 <;> ring

lemma b_AB : NN (b^2) ν (A1b b) (Bp b ν) = 0 := by
  rw [A1b_ring hb h1 h2]; unfold Bp; rw [NN_ring hb, ch1 h1]; ring
lemma b_AB' : NN (b^2) ν (A1b b) (Bp' b ν) = 0 := by
  rw [A1b_ring hb h1 h2]; unfold Bp'; rw [NN_ring hb]
  have : (rm b ^ 2 + rv (b/2) ^ 2 - 2 * rm b * rv (b/2) * cos (b - 2 * b) - b ^ 2 * (1 - 2)^2) / b ^ 4 = q1 b := by unfold q1; ring
  rw [this]; unfold aB'; ring
lemma b_BB' : NN (b^2) ν (Bp b ν) (Bp' b ν) = 0 := by
  unfold Bp Bp'; rw [NN_ring hb, sub_self (2*b), cos_zero]
  have : (rv b ^ 2 + rv (b/2) ^ 2 - 2 * rv b * rv (b/2) * 1 - b ^ 2 * (2 - 2)^2) / b ^ 4 = q2 b := by unfold q2; ring
  rw [this]; unfold aB; ring
omit h1 in
lemma b_A'B' : NN (b^2) ν (A2b b ν) (Bp' b ν) = 0 := by
  rw [A2b_ring hb h2]; unfold Bp'; rw [NN_ring hb, ch2 h2]; ring
omit h1 in
lemma b_A'D : NN (b^2) ν (A2b b ν) (Dp b ν) = 0 := by
  rw [A2b_ring hb h2]; unfold Dp; rw [NN_ring hb, ch2 h2]; ring
omit h1 h2 in
lemma b_B'D : NN (b^2) ν (Bp' b ν) (Dp b ν) = 0 := by
  unfold Bp' Dp; rw [NN_ring hb, sub_self (2*b), cos_zero]; ring
omit h1 in
lemma b_A'nA : NN (b^2) ν (A2b b ν) (up (A1b (b/2))) = 0 := by
  rw [A2b_ring hb h2, nA1b_ring hb h2, NN_ring hb, ch3 h2]; ring
omit h1 in
lemma b_A'nB : NN (b^2) ν (A2b b ν) (up (Bp (b/2) (9/100*ν))) = 0 := by
  rw [A2b_ring hb h2, nB_ring hb, NN_ring hb, sub_self b, cos_zero]; ring
end

lemma q1_eq {b : ℝ} (hb : b ≠ 0) (h2 : sin (b/2) ≠ 0) (hc : cos b ≠ 0) :
    q1 b = ((ww1 b - ww2 b) / cos b) ^ 2 - 2 * ((ww1 b - ww2 b) / cos b) * (sin (b/2) / b) := by
  have d : (ww1 b - ww2 b) / cos b = (rv (b/2) - rm b) / b^2 := by
    unfold ww1 ww2 rv rm; field_simp; ring
  have c : cos (b - 2*b) = 1 - 2 * sin (b/2)^2 := by
    have e : b - 2 * b = -(2 * (b/2)) := by ring
    rw [e, cos_neg, cos_two_mul, cos_sq']; ring
  have r : b = 2 * rv (b/2) * sin (b/2) := by unfold rv; field_simp
  rw [d]; unfold q1; rw [c]
  set R := rv (b/2)
  set S := sin (b/2)
  set m := rm b
  have : m^2 + R^2 - 2 * m * R * (1 - 2 * S^2) - b^2 = (R - m)^2 - 2 * (R - m) * b * S := by
    linear_combination (-(b + 2*R*S) + 2 * (R - m) * S) * r
  rw [this]; field_simp
lemma q2_eq {b : ℝ} (hb : b ≠ 0) (h1 : sin b ≠ 0) (h2 : sin (b/2) ≠ 0) (hc : cos b ≠ 0) :
    q2 b = ((-hh1 b - ww1 b + ww2 b * cos b) / cos b ^ 2) ^ 2 := by
  have d : (-hh1 b - ww1 b + ww2 b * cos b) / cos b ^ 2 = (rv b - rv (b/2)) / b^2 := by
    unfold ww1 ww2 rv hh1; field_simp; ring
  rw [d]; unfold q2; rw [div_pow]; congr 1; ring

lemma cos_lim : Tendsto cos (𝓝[>] 0) (𝓝 1) := by
  have := continuous_cos.tendsto 0
  rw [cos_zero] at this; exact this.mono_left nhdsWithin_le_nhds
lemma sin_lim : Tendsto (fun b => sin (b/2) / b) (𝓝[>] 0) (𝓝 (1/2)) := by
  refine small_sq (K := 1) fun b h0 h1 => ?_
  have s := abs_le.1 (sinb (x := b/2) (by linarith) (by linarith))
  have p2 : b^2 ≤ b := by nlinarith
  have p3 : b^3 ≤ b^2 := by nlinarith [pow_pos h0 2]
  have p4 : b^4 ≤ b^2 := by nlinarith [pow_pos h0 3]
  have e : sin (b/2) / b - 1/2 = (sin (b/2) - b/2) / b := by field_simp
  rw [e, abs_div, abs_of_pos h0, div_le_iff₀ h0, abs_le]
  constructor <;> nlinarith [s.1, s.2, pow_pos h0 3]

lemma good_b : ∀ᶠ b : ℝ in 𝓝[>] 0, b ≠ 0 ∧ sin b ≠ 0 ∧ sin (b/2) ≠ 0 ∧ cos b ≠ 0 := by
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one (α := ℝ))] with b hb
  have p := pi_gt_three
  exact ⟨hb.1.ne', (sin_pos_of_pos_of_lt_pi hb.1 (by linarith [hb.2])).ne',
    (sin_pos_of_pos_of_lt_pi (by linarith [hb.1]) (by linarith [hb.2])).ne',
    (cos_pos_of_mem_Ioo ⟨by linarith [hb.1], by linarith [hb.2]⟩).ne'⟩
lemma q1_lim : Tendsto q1 (𝓝[>] 0) (𝓝 (-15/64)) := by
  have a := (ww1_lim.sub ww2_lim).div cos_lim one_ne_zero
  have := (a.pow 2).sub ((a.const_mul 2).mul sin_lim)
  have e : ((5/6 - 11/24 : ℝ)/1)^2 - 2 * ((5/6 - 11/24)/1) * (1/2) = -15/64 := by norm_num
  rw [e] at this
  refine this.congr' ?_
  filter_upwards [good_b] with b h
  exact (q1_eq h.1 h.2.2.1 h.2.2.2).symm
lemma q2_lim : Tendsto q2 (𝓝[>] 0) (𝓝 (1/64)) := by
  have := (((hh1_lim.neg.sub ww1_lim).add (ww2_lim.mul cos_lim)).div (cos_lim.pow 2) (by norm_num)).pow 2
  have e : ((-(-1/2) - 5/6 + 11/24 * 1 : ℝ)/1^2)^2 = 1/64 := by norm_num
  rw [e] at this
  refine this.congr' ?_
  filter_upwards [good_b] with b h
  exact (q2_eq h.1 h.2.1 h.2.2.1 h.2.2.2).symm
lemma aB'_lim : Tendsto (fun q : ℝ × ℝ => aB' q.1 q.2 + 15/128) (𝓝[>] 0 ×ˢ 𝓝 0) (𝓝 0) := by
  have n : Tendsto (fun q : ℝ × ℝ => q.2) (𝓝[>] (0:ℝ) ×ˢ 𝓝 (0:ℝ)) (𝓝 0) := tendsto_snd
  exact lim_to (((n.add (q1_lim.comp tendsto_fst)).div_const 2).add_const (15/128)) (by norm_num)
lemma aB_lim : Tendsto (fun q : ℝ × ℝ => aB q.1 q.2 + 1/8) (𝓝[>] 0 ×ˢ 𝓝 0) (𝓝 0) := by
  have n : Tendsto (fun q : ℝ × ℝ => q.2) (𝓝[>] (0:ℝ) ×ˢ 𝓝 (0:ℝ)) (𝓝 0) := tendsto_snd
  exact lim_to ((((n.add (q1_lim.comp tendsto_fst)).div_const 2).sub
    ((n.add (q2_lim.comp tendsto_fst)).div_const 2)).add_const (1/8)) (by norm_num)
end Crumple.Casc
#print axioms Crumple.Casc.aB_lim
#print axioms Crumple.Casc.b_A'D
