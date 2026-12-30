import Crumple2.Casc
/-! # The bulk vertices: regular polygons inscribed in the wedge; their scaled coordinates tend to the limit values -/
open Real Set Filter Topology
noncomputable section
namespace Crumple.Casc

/-- `b` is half the fold angle of the row -/
def hh1 (b : ℝ) : ℝ := (cos b - 1) / b ^ 2
def ww1 (b : ℝ) : ℝ := (1 - b * cos b ^ 2 / sin b) / b ^ 2
def hh2 (b : ℝ) : ℝ := (cos (b/2) - 1) / b ^ 2
def ww2 (b : ℝ) : ℝ := (1 - (b/2) * cos b / sin (b/2)) / b ^ 2

/-- parameters of the row with half fold angle `b` and `ν = b⁴/l²` -/
def rowPar (b ν : ℝ) : Par :=
  ![b^2, ν, hh1 b + 1/2, ww1 b - 5/6,
    (ν + b^2 * (hh1 b - hh2 b)^2 + (ww1 b - ww2 b)^2) / 2 - 9/128, hh2 b + 1/8, ww2 b - 11/24,
    hh1 (b/2) + 1/2, ww1 (b/2) - 5/6]

lemma small_sq {f : ℝ → ℝ} {c K : ℝ} (h : ∀ b, 0 < b → b ≤ 1 → |f b - c| ≤ K * b) :
    Tendsto f (𝓝[>] 0) (𝓝 c) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have m : Tendsto (fun b : ℝ => K * b) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun b : ℝ => K * b) (𝓝 0) (𝓝 (K * 0)) := (continuous_const.mul continuous_id).tendsto 0
    rw [mul_zero] at this; exact this.mono_left nhdsWithin_le_nhds
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ m
  filter_upwards [Ioc_mem_nhdsGT (zero_lt_one (α := ℝ))] with b hb
  exact h b hb.1 hb.2

lemma cosb {x : ℝ} (h0 : 0 < x) (h1 : x ≤ 1) : |cos x - (1 - x^2/2)| ≤ x^4 * (5/96) := by
  have := Real.cos_bound (x := x) (by rw [abs_of_pos h0]; exact h1)
  rwa [abs_of_pos h0] at this
lemma sinb {x : ℝ} (h0 : 0 < x) (h1 : x ≤ 1) : |sin x - (x - x^3/6)| ≤ x^4 * (5/96) := by
  have := Real.sin_bound (x := x) (by rw [abs_of_pos h0]; exact h1)
  rw [abs_of_pos h0] at this
  have h5 : x^5 ≤ x^4 := pow_le_pow_of_le_one h0.le h1 (by norm_num)
  nlinarith [pow_pos h0 4]

lemma hh1_lim : Tendsto hh1 (𝓝[>] 0) (𝓝 (-1/2)) := by
  refine small_sq (K := 1) fun b h0 h1 => ?_
  have c := cosb h0 h1
  have e : hh1 b - (-1/2) = (cos b - (1 - b^2/2)) / b^2 := by unfold hh1; field_simp; ring
  rw [e, abs_div, abs_of_pos (by positivity : (0:ℝ) < b^2), div_le_iff₀ (by positivity)]
  have : b^4 ≤ b^3 := pow_le_pow_of_le_one h0.le h1 (by norm_num)
  nlinarith [pow_pos h0 3]

lemma hh2_eq (b : ℝ) : hh2 b = hh1 (b/2) / 4 := by
  unfold hh2 hh1; rcases eq_or_ne b 0 with rfl | h
  · simp
  · field_simp; ring

lemma half_lim : Tendsto (fun b : ℝ => b/2) (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · have : Tendsto (fun b : ℝ => b/2) (𝓝 0) (𝓝 (0/2)) := (continuous_id.div_const 2).tendsto 0
    rw [zero_div] at this; exact this.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with b hb
    have := mem_Ioi.1 hb
    exact mem_Ioi.2 (by linarith)

/-- `x cos² x / sin x`-type limit, general numerator -/
lemma ww_aux {x S C c B : ℝ} (h0 : 0 < x) (h1 : x ≤ 1) (hS : |S - (x - x^3/6)| ≤ x^4 * (5/96)) (hC : |C - (1 - c * x^2)| ≤ B * x^4)
    (hB : 0 ≤ B) (hc : |c| ≤ 2) : |(1 - x * C / S) / x^2 - (c - 1/6)| ≤ (2 * B + 4) * x := by
  have x3 : x^3 ≤ x := by nlinarith [pow_pos h0 2, pow_pos h0 3, mul_pos h0 h0]
  have x4 : x^4 ≤ x := by calc x^4 ≤ x^1 := pow_le_pow_of_le_one h0.le h1 (by norm_num)
                          _ = x := pow_one x
  have Sl : x/2 ≤ S := by have := (abs_le.1 hS).1; nlinarith
  have S0 : 0 < S := by linarith
  set u := S - (x - x^3/6) with hu
  set v := C - (1 - c * x^2) with hv
  have e : (1 - x * C / S) / x^2 - (c - 1/6) = (u * (1 - (c - 1/6) * x^2) - x * v + (c-1/6) * x^5/6) / (x^2 * S) := by
    simp only [hu, hv]; field_simp; ring
  have d0 : 0 < x^2 * S := by positivity
  rw [e, abs_div, abs_of_pos d0, div_le_iff₀ d0]
  have c1 := abs_le.1 hc
  have a1 : |1 - (c - 1/6) * x^2| ≤ 4 := by rw [abs_le]; constructor <;> nlinarith [pow_pos h0 2]
  have a2 : |c - 1/6| ≤ 3 := by rw [abs_le]; constructor <;> linarith
  have t1 : |u * (1 - (c - 1/6) * x^2)| ≤ x^4 * (5/96) * 4 := by
    rw [abs_mul]; exact mul_le_mul hS a1 (abs_nonneg _) (by positivity)
  have t2 : |x * v| ≤ x * (B * x^4) := by rw [abs_mul, abs_of_pos h0]; gcongr
  have t3 : |(c-1/6) * x^5/6| ≤ 3 * x^5 / 6 := by
    rw [abs_div, abs_mul, abs_of_pos (by positivity : (0:ℝ) < x^5), abs_of_pos (by norm_num : (0:ℝ) < 6)]; gcongr
  have t := (abs_add_le (u * (1 - (c - 1/6) * x^2) - x * v) ((c-1/6) * x^5/6)).trans
    (add_le_add_left (abs_sub (u * (1 - (c - 1/6) * x^2)) (x * v)) _)
  have x5 : x^5 ≤ x^4 := pow_le_pow_of_le_one h0.le h1 (by norm_num)
  have r : (2 * B + 4) * x * (x^2 * (x/2)) ≤ (2 * B + 4) * x * (x^2 * S) := by gcongr
  have b5 : B * x^5 ≤ B * x^4 := by gcongr
  nlinarith [pow_pos h0 4]

lemma ww1_lim : Tendsto ww1 (𝓝[>] 0) (𝓝 (5/6)) := by
  refine small_sq (K := 2 * 1 + 4) fun b h0 h1 => ?_
  have c := cosb h0 h1
  have k : |cos b ^ 2 - (1 - 1 * b^2)| ≤ 1 * b^4 := by
    set d := cos b - (1 - b^2/2)
    have : cos b ^ 2 - (1 - 1 * b^2) = b^4/4 + d * (cos b + (1 - b^2/2)) := by simp only [d]; ring
    rw [this]
    have m : |cos b + (1 - b^2/2)| ≤ 2 := by
      have := abs_le.1 (abs_cos_le_one b); rw [abs_le]; constructor <;> nlinarith [pow_pos h0 2]
    have := abs_add_le (b^4/4) (d * (cos b + (1 - b^2/2)))
    have m2 : |d * (cos b + (1 - b^2/2))| ≤ b^4*(5/96) * 2 := by rw [abs_mul]; exact mul_le_mul c m (abs_nonneg _) (by positivity)
    rw [abs_of_pos (by positivity : (0:ℝ) < b^4/4)] at this
    nlinarith [pow_pos h0 4]
  have := ww_aux h0 h1 (sinb h0 h1) k (by norm_num) (by norm_num)
  convert this using 2
  unfold ww1; ring

lemma ww2_lim : Tendsto ww2 (𝓝[>] 0) (𝓝 (11/24)) := by
  refine small_sq (K := 2 * 1 + 4) fun b h0 h1 => ?_
  have x0 : 0 < b/2 := by linarith
  have x1 : b/2 ≤ 1 := by linarith
  have c := cosb h0 h1
  have k : |cos b - (1 - 2 * (b/2)^2)| ≤ 1 * (b/2)^4 := by
    have : 1 - 2 * (b/2)^2 = 1 - b^2/2 := by ring
    rw [this]; nlinarith [pow_pos h0 4]
  have := ww_aux x0 x1 (sinb x0 x1) k (by norm_num) (by norm_num)
  have e : ww2 b - 11/24 = ((1 - (b/2) * cos b / sin (b/2)) / (b/2)^2 - (2 - 1/6)) / 4 := by
    unfold ww2; field_simp; ring
  rw [e, abs_div, abs_of_pos (by norm_num : (0:ℝ) < 4)]
  linarith

lemma lim_to {α : Type*} {f : α → ℝ} {l : Filter α} {c : ℝ} (h : Tendsto f l (𝓝 c)) (e : c = 0) :
    Tendsto f l (𝓝 0) := e ▸ h

lemma rowPar_lim : Tendsto (fun q : ℝ × ℝ => rowPar q.1 q.2) (𝓝[>] 0 ×ˢ 𝓝 0) (𝓝 0) := by
  have f1 : Tendsto (fun q : ℝ × ℝ => q.1) (𝓝[>] 0 ×ˢ 𝓝 (0:ℝ)) (𝓝[>] 0) := tendsto_fst
  have n : Tendsto (fun q : ℝ × ℝ => q.2) (𝓝[>] (0:ℝ) ×ˢ 𝓝 (0:ℝ)) (𝓝 0) := tendsto_snd
  have b : Tendsto (fun q : ℝ × ℝ => q.1) (𝓝[>] 0 ×ˢ 𝓝 (0:ℝ)) (𝓝 0) := f1.mono_right nhdsWithin_le_nhds
  have H1 := hh1_lim.comp f1
  have W1 := ww1_lim.comp f1
  have W2 := ww2_lim.comp f1
  have H1' := hh1_lim.comp (half_lim.comp f1)
  have W1' := ww1_lim.comp (half_lim.comp f1)
  have H2 : Tendsto (fun q : ℝ × ℝ => hh2 q.1) (𝓝[>] 0 ×ˢ 𝓝 (0:ℝ)) (𝓝 (-1/8)) := by
    have := H1'.div_const 4
    simp only [Function.comp_def, ← hh2_eq] at this
    convert this using 2; norm_num
  simp only [Function.comp_def] at H1 W1 W2 H1' W1'
  rw [tendsto_pi_nhds]
  intro i
  fin_cases i
  · exact lim_to (b.pow 2) (by norm_num)
  · exact n
  · exact lim_to (H1.add_const (1/2)) (by norm_num)
  · exact lim_to (W1.sub_const (5/6)) (by norm_num)
  · exact lim_to ((((n.add ((b.pow 2).mul ((H1.sub H2).pow 2))).add ((W1.sub W2).pow 2)).div_const 2).sub_const (9/128)) (by norm_num)
  · exact lim_to (H2.add_const (1/8)) (by norm_num)
  · exact lim_to (W2.sub_const (11/24)) (by norm_num)
  · exact lim_to (H1'.add_const (1/2)) (by norm_num)
  · exact lim_to (W1'.sub_const (5/6)) (by norm_num)
end Crumple.Casc
