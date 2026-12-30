import Crumple2.CascMap
/-! # The limit of the cascade is the exact cylinder -/
open Real Set Filter Topology
noncomputable section
namespace Crumple.Casc

/-- cross-section: straight line, then arc of radius `1/θ` -/
def arc (θ y : ℝ) : ℝ × ℝ := if y ≤ 0 then (y, 0) else (sin (θ*y)/θ, (1 - cos (θ*y))/θ)
/-- the bent sheet with rulings along the axis -/
def cyl (θ l : ℝ) (z : E2) : E3 := !₂[l * z 0, (arc θ (z 1)).1, (arc θ (z 1)).2]

lemma arc_dist {θ : ℝ} (h : 0 < θ) (x y : ℝ) : ((arc θ x).1 - (arc θ y).1)^2 + ((arc θ x).2 - (arc θ y).2)^2 ≤ (x - y)^2 := by
  have s1 : ∀ x, sin x ^ 2 = 1 - cos x ^ 2 := sin_sq
  have c1 : ∀ x : ℝ, 1 - x^2/2 ≤ cos x := fun x => one_sub_sq_div_two_le_cos
  have pos : ∀ x y : ℝ, (sin (θ*x)/θ - sin (θ*y)/θ)^2 + ((1 - cos (θ*x))/θ - (1 - cos (θ*y))/θ)^2 ≤ (x-y)^2 := by
    intro x y
    have k := c1 (θ*x - θ*y)
    rw [cos_sub] at k
    have e : (sin (θ*x)/θ - sin (θ*y)/θ)^2 + ((1 - cos (θ*x))/θ - (1 - cos (θ*y))/θ)^2
      = (2 - 2 * (cos (θ*x) * cos (θ*y) + sin (θ*x) * sin (θ*y))) / θ^2 := by
      field_simp; linear_combination s1 (θ*x) + s1 (θ*y)
    rw [e, div_le_iff₀ (by positivity)]; nlinarith
  have mix : ∀ x y : ℝ, x ≤ 0 → 0 < y → (x - sin (θ*y)/θ)^2 + (0 - (1 - cos (θ*y))/θ)^2 ≤ (x-y)^2 := by
    intro x y hx hy
    have k := pos y 0
    simp only [mul_zero, sin_zero, zero_div, cos_zero, sub_self, sub_zero] at k
    have k2 : sin (θ*y)/θ ≤ y := by rw [div_le_iff₀ h, mul_comm y]; exact sin_le (by positivity)
    nlinarith [mul_nonneg (neg_nonneg.2 hx) (sub_nonneg.2 k2)]
  unfold arc
  split_ifs with hx hy hy
  · simp
  · exact mix x y hx (not_le.1 hy)
  · have := mix y x hy (not_le.1 hx); simp only at this ⊢; nlinarith
  · exact pos x y

lemma cyl_lip {θ l : ℝ} (h : 0 < θ) (z w : E2) : ‖cyl θ l z - cyl θ l w‖ ≤ ‖Dl l (z - w)‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [Dl_norm, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  have := arc_dist h (z 1) (w 1)
  simp [cyl, sq_abs]
  nlinarith

/-- a point almost at the prescribed distances from two points on a line is almost at its place -/
lemma stewart (A B Q : E3) {s t : ℝ} (h : s + t ≠ 0) :
    ‖Q - ((t/(s+t)) • A + (s/(s+t)) • B)‖^2 = (t * ‖Q - A‖^2 + s * ‖Q - B‖^2)/(s+t) - s*t/(s+t)^2 * ‖A - B‖^2 := by
  simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Real.norm_eq_abs, sq_abs, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  field_simp; ring

lemma rm_lim : Tendsto rm (𝓝[>] 0) (𝓝 1) := by
  have h : Tendsto (fun x : ℝ => cos x * (sin x / x)⁻¹) (𝓝[>] 0) (𝓝 (1 * 1⁻¹)) := by
    refine cos_lim.mul (Tendsto.inv₀ ?_ one_ne_zero)
    have := (hasDerivAt_sin 0).tendsto_slope_zero_right
    simp at this
    refine this.congr fun x => by ring
  rw [inv_one, mul_one] at h
  refine h.congr fun x => ?_
  unfold rm; rw [inv_div]; ring

lemma it_a' (j : ℕ) (P : L5) : (up^[j] P).a = 69/32 + (5/6)^j * (P.a - 69/32) := by
  induction j with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', pow_succ, show ∀ Q, (up Q).a = 23/64 + 5/6 * Q.a from fun _ => rfl, ih]; ring
lemma it_X (j : ℕ) (P : L5) : (up^[j] P).X = (3/40)^j * P.X := by
  induction j with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', pow_succ, show ∀ Q, (up Q).X = 3/40 * Q.X from fun _ => rfl, ih]; ring
lemma it_Y (j : ℕ) (P : L5) : (up^[j] P).Y = (1/8)^j * P.Y := by
  induction j with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', pow_succ, show ∀ Q, (up Q).Y = Q.Y / 8 from fun _ => rfl, ih]; ring
lemma it_Z (j : ℕ) (P : L5) : (up^[j] P).Z = (1/4)^j * P.Z := by
  induction j with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', pow_succ, show ∀ Q, (up Q).Z = Q.Z / 4 from fun _ => rfl, ih]; ring

lemma pow2_lim : Tendsto (fun j : ℕ => (1:ℝ)/2^(j+1)) atTop (𝓝 0) := by
  have := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1/2:ℝ)) (by norm_num) (by norm_num)).comp (tendsto_add_atTop_nat 1)
  refine this.congr fun j => ?_
  simp

lemma arr3 {f g h : ℕ → ℝ} {x y z : ℝ} (hf : Tendsto f atTop (𝓝 x)) (hg : Tendsto g atTop (𝓝 y)) (hh : Tendsto h atTop (𝓝 z)) :
    Tendsto (fun j => (!₂[f j, g j, h j] : E3)) atTop (𝓝 !₂[x, y, z]) := by
  refine (PiLp.continuous_toLp 2 _).tendsto _ |>.comp ?_
  rw [tendsto_pi_nhds]; intro i; fin_cases i <;> assumption
lemma arr2 {f g : ℕ → ℝ} {x y : ℝ} (hf : Tendsto f atTop (𝓝 x)) (hg : Tendsto g atTop (𝓝 y)) :
    Tendsto (fun j => pt (f j) (g j)) atTop (𝓝 (pt x y)) := by
  refine (PiLp.continuous_toLp 2 _).tendsto _ |>.comp ?_
  rw [tendsto_pi_nhds]; intro i; fin_cases i <;> assumption

namespace Cas
variable {b l : ℝ} {s : ℕ → V4} (S : Cas b (b^2/l^2)) (hV : ∀ j i, S.V (Vt.A (j+1) i) = VV b (b^2/l^2) s (Vt.A (j+1) i))
include hV
lemma xA_eq (j : ℕ) : S.xA (j+1) = 69/32 - (5/6)^(j+1) * (69/32) := by
  rw [← S.aA j 0, hV]; show (up^[j+1] _).a = _; rw [it_a']; unfold rA ring; ring
lemma xA_lt (j : ℕ) : S.xA (j+1) < 69/32 := by
  have : (0:ℝ) < (5/6)^(j+1) * (69/32) := by positivity
  rw [S.xA_eq hV]; linarith
lemma xA_lim : Tendsto S.xA atTop (𝓝 (69/32)) := by
  rw [← tendsto_add_atTop_iff_nat 1]
  have h := ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (5/6:ℝ)) (by norm_num) (by norm_num)).comp (tendsto_add_atTop_nat 1)).mul_const (69/32)
  have := h.const_sub (69/32)
  rw [zero_mul, sub_zero] at this
  exact this.congr fun j => (S.xA_eq hV j).symm

/-- image of `A j i` against the cylinder -/
lemma A_cyl (hb : 0 < b) (j i : ℕ) : sp b l (S.V (Vt.A (j+1) i)) = !₂[l * S.xA (j+1) + b^2/l * ((3/40)^(j+1) * (40/37)),
    rm (b/2^(j+1)) * sin (b * ((2*i+1)/2^(j+1))) / b, (1 - rm (b/2^(j+1)) * cos (b * ((2*i+1)/2^(j+1)))) / b] := by
  have ha := S.aA j i
  have hY : (S.V (Vt.A (j+1) i)).Y = (1/8)^(j+1) * (rA (b/2^(j+1)) i).Y := by rw [hV]; exact it_Y (j+1) _
  have hZ : (S.V (Vt.A (j+1) i)).Z = (1/4)^(j+1) * (rA (b/2^(j+1)) i).Z := by rw [hV]; exact it_Z (j+1) _
  have hX : (S.V (Vt.A (j+1) i)).X = (3/40)^(j+1) * (40/37) := by rw [hV]; exact it_X (j+1) _
  have hB := S.bA j i
  have e : b * ((2*i+1)/2^(j+1)) = (2*i+1) * (b/2^(j+1)) := by ring
  have p8 : (1/8:ℝ)^(j+1) = 1/(2^(j+1))^3 := by rw [one_div_pow, ← pow_mul, mul_comm, pow_mul]; norm_num
  have p4 : (1/4:ℝ)^(j+1) = 1/(2^(j+1))^2 := by rw [one_div_pow, ← pow_mul, mul_comm, pow_mul]; norm_num
  unfold sp; rw [ha, hB, hX, hY, hZ, e, p8, p4]
  unfold rA ring; simp only
  have : (0:ℝ) < 2^(j+1) := by positivity
  congr 1
  ext k; fin_cases k <;> simp <;> field_simp <;> ring

/-- the vertices `A` converge to the cylinder -/
lemma A_lim (hb : 0 < b) {m : ℕ → ℕ} {y : ℝ} (hm : Tendsto (fun j => (2*(m j:ℝ)+1)/2^(j+1)) atTop (𝓝 y)) :
    Tendsto (fun j => sp b l (S.V (Vt.A (j+1) (m j)))) atTop (𝓝 !₂[l * (69/32), sin (b*y)/b, (1 - cos (b*y))/b]) := by
  have h1 := (S.xA_lim hV).comp (tendsto_add_atTop_nat 1)
  have h2 := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (3/40:ℝ)) (by norm_num) (by norm_num)).comp (tendsto_add_atTop_nat 1)
  have h3 : Tendsto (fun j : ℕ => rm (b/2^(j+1))) atTop (𝓝 1) := by
    refine rm_lim.comp (tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun j => by show 0 < b/2^(j+1); positivity⟩)
    have := (pow2_lim).const_mul b
    rw [mul_zero] at this; exact this.congr fun j => by ring
  have h4 := hm.const_mul b
  have h5 := (continuous_sin.tendsto _).comp h4
  have h6 := (continuous_cos.tendsto _).comp h4
  have r1 := (h1.const_mul l).add ((h2.mul_const (40/37)).const_mul (b^2/l))
  have r2 := (h3.mul h5).div_const b
  have r3 := ((h3.mul h6).const_sub 1).div_const b
  rw [zero_mul, mul_zero, add_zero] at r1
  rw [one_mul] at r2 r3
  refine (arr3 r1 r2 r3).congr fun j => ?_
  rw [S.A_cyl hV hb]; rfl

omit hV in
lemma pA_eq (j m : ℕ) : S.p (Vt.A (j+1) m) = pt (S.xA (j+1)) ((2*m+1)/2^(j+1)) := by unfold p; rw [S.aA, S.bA]

omit hV in
lemma xA_dom (j : ℕ) {y : ℝ} (hy : -3 ≤ y) : pt (S.xA (j+1)) y ∈ S.dom :=
  ⟨⟨(S.xA'_mono (Nat.zero_le j)).trans ((S.o6 j).trans ((S.o1 _).trans ((S.o2 _).trans ((S.o3 _).trans (S.o4 _))))).le, j+1, (S.o5 _).le⟩, hy⟩

/-- every point of the limit line is the limit of points where the cascade is close to the cylinder -/
lemma lim_pt (hb : 0 < b) (hl : 0 < l) {y : ℝ} (hy : -3 ≤ y) : ∃ w : ℕ → E2, (∀ j, w j ∈ S.dom) ∧
    Tendsto w atTop (𝓝 (pt (69/32) y)) ∧ Tendsto (fun j => S.Φ (w j)) atTop (𝓝 (cyl b l (pt (69/32) y))) := by
  have h1 := (S.xA_lim hV).comp (tendsto_add_atTop_nat 1)
  rcases le_or_gt 0 y with h | h
  · let m : ℕ → ℕ := fun j => ⌊y * 2^(j+1) / 2⌋₊
    have hm : Tendsto (fun j => (2*(m j:ℝ)+1)/2^(j+1)) atTop (𝓝 y) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ => norm_nonneg _) (fun j => ?_) pow2_lim
      have k1 := Nat.floor_le (show 0 ≤ y * 2^(j+1) / 2 by positivity)
      have k2 := Nat.lt_floor_add_one (y * 2^(j+1) / 2)
      have q : (0:ℝ) < 2^(j+1) := by positivity
      have e : (2*(m j:ℝ)+1)/2^(j+1) - y = (2*(m j:ℝ)+1 - y * 2^(j+1))/2^(j+1) := by field_simp
      rw [e, norm_div, Real.norm_of_nonneg q.le]
      refine div_le_div_of_nonneg_right ?_ q.le
      rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith
    refine ⟨fun j => S.p (Vt.A (j+1) (m j)), fun j => ?_, ?_, ?_⟩
    · show S.p _ ∈ _; rw [S.pA_eq]; exact S.xA_dom j ((by norm_num : (-3:ℝ) ≤ 0).trans (by positivity))
    · exact (arr2 h1 hm).congr fun j => (S.pA_eq _ _).symm
    · have := S.A_lim hV hb hm
      have e : cyl b l (pt (69/32) y) = !₂[l * (69/32), sin (b*y)/b, (1 - cos (b*y))/b] := by
        unfold cyl arc
        show !₂[l * (69/32), (if y ≤ 0 then (y, 0) else (sin (b*y)/b, (1 - cos (b*y))/b)).1, (if y ≤ 0 then (y, 0) else (sin (b*y)/b, (1 - cos (b*y))/b)).2] = _
        split_ifs with h0
        · have : y = 0 := le_antisymm h0 h
          subst this; simp
        · rfl
      rw [e]; exact this.congr fun j => (S.Φ_A _ _).symm
  · have hw : ∀ j, pt (S.xA (j+1)) y ∈ S.dom := fun j => S.xA_dom j hy
    refine ⟨fun j => pt (S.xA (j+1)) y, hw, arr2 h1 tendsto_const_nhds, ?_⟩
    have z0 : Tendsto (fun j : ℕ => (2*((0:ℕ):ℝ)+1)/2^(j+1)) atTop (𝓝 0) := pow2_lim.congr fun j => by simp
    have hB := S.A_lim hV hb z0
    simp only [mul_zero, sin_zero, zero_div, cos_zero, sub_self] at hB
    have hA : Tendsto (fun j => (!₂[l * S.xA (j+1), -3, 0] : E3)) atTop (𝓝 !₂[l * (69/32), -3, 0]) :=
      arr3 (h1.const_mul l) tendsto_const_nhds tendsto_const_nhds
    have eA := S.Φ_F
    have dA : ∀ j, ‖S.Φ (pt (S.xA (j+1)) y) - !₂[l * S.xA (j+1), -3, 0]‖ ≤ y + 3 := fun j => by
      rw [← eA]; refine (S.Φ_lip hl.ne' _ (S.xA_dom j le_rfl) _ (hw j)).trans ?_
      refine abs_le_of_sq_le_sq' (a := ‖_‖) (b := y + 3) ?_ (by linarith) |>.2
      rw [Dl_norm]; simp [pt]
    have dB : ∀ j, ‖S.Φ (pt (S.xA (j+1)) y) - sp b l (S.V (Vt.A (j+1) 0))‖ ≤ (2*((0:ℕ):ℝ)+1)/2^(j+1) - y := fun j => by
      rw [← S.Φ_A, S.pA_eq]
      have k : (0:ℝ) ≤ (2*((0:ℕ):ℝ)+1)/2^(j+1) := by positivity
      refine (S.Φ_lip hl.ne' _ (S.xA_dom j (by linarith)) _ (hw j)).trans ?_
      refine abs_le_of_sq_le_sq' (a := ‖_‖) (b := _ - y) ?_ (by linarith) |>.2
      rw [Dl_norm]; simp [pt]; nlinarith
    let G : ℕ → E3 := fun j => (-y/(y+3 + -y)) • !₂[l * S.xA (j+1), -3, 0] + ((y+3)/(y+3 + -y)) • sp b l (S.V (Vt.A (j+1) 0))
    have hG : Tendsto G atTop (𝓝 (cyl b l (pt (69/32) y))) := by
      have := (hA.const_smul (-y/(y+3 + -y))).add (hB.const_smul ((y+3)/(y+3 + -y)))
      convert this using 2
      unfold cyl arc
      show !₂[l * (69/32), (if y ≤ 0 then (y, 0) else (sin (b*y)/b, (1 - cos (b*y))/b)).1, (if y ≤ 0 then (y, 0) else (sin (b*y)/b, (1 - cos (b*y))/b)).2] = _
      rw [ite_eq_left h.le]
      ext k; fin_cases k <;> simp <;> ring
    have hd : Tendsto (fun j => ‖S.Φ (pt (S.xA (j+1)) y) - G j‖^2) atTop (𝓝 0) := by
      have u : Tendsto (fun j : ℕ => (-y * (y+3)^2 + (y+3) * ((2*((0:ℕ):ℝ)+1)/2^(j+1) - y)^2)/(y+3 + -y)
          - (y+3) * -y/(y+3 + -y)^2 * ‖(!₂[l * S.xA (j+1), -3, 0] : E3) - sp b l (S.V (Vt.A (j+1) 0))‖^2) atTop
          (𝓝 ((-y * (y+3)^2 + (y+3) * (0 - y)^2)/(y+3 + -y) - (y+3) * -y/(y+3 + -y)^2 * ‖(!₂[l * (69/32), -3, 0] : E3) - !₂[l * (69/32), 0, 0]‖^2)) :=
        (((((z0.sub_const y).pow 2).const_mul (y+3)).const_add _).div_const _).sub (((hA.sub hB).norm.pow 2).const_mul _)
      have e : (-y * (y+3)^2 + (y+3) * (0 - y)^2)/(y+3 + -y) - (y+3) * -y/(y+3 + -y)^2 * ‖(!₂[l * (69/32), -3, 0] : E3) - !₂[l * (69/32), 0, 0]‖^2 = 0 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp; ring
      rw [e] at u
      refine squeeze_zero (fun _ => by positivity) (fun j => ?_) u
      have := stewart !₂[l * S.xA (j+1), -3, 0] (sp b l (S.V (Vt.A (j+1) 0))) (S.Φ (pt (S.xA (j+1)) y)) (s := y+3) (t := -y) (by norm_num)
      show ‖_ - ((-y/(y+3 + -y)) • _ + ((y+3)/(y+3 + -y)) • _)‖^2 ≤ _
      rw [this]
      have a1 := pow_le_pow_left₀ (norm_nonneg _) (dA j) 2
      have a2 := pow_le_pow_left₀ (norm_nonneg _) (dB j) 2
      have p1 : 0 < y+3 + -y := by norm_num
      have p2 : 0 ≤ y + 3 := by linarith
      have p3 : 0 ≤ -y := by linarith
      gcongr
    have hd' : Tendsto (fun j => S.Φ (pt (S.xA (j+1)) y) - G j) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have := hd.sqrt; rw [sqrt_zero] at this
      exact this.congr fun j => sqrt_sq (norm_nonneg _)
    have := hd'.add hG
    rw [zero_add] at this
    exact this.congr fun j => by simp

/-- the cascade continued by the cylinder -/
def Ψ (z : E2) : E3 := if z 0 < 69/32 then S.Φ z else cyl b l z

/-- The cascade together with its limit cylinder does not stretch. -/
theorem Ψ_lip (hb : 0 < b) (hl : 0 < l) {x y : E2} (hx : S.xA' 0 ≤ x 0) (hx1 : -3 ≤ x 1) (hy : S.xA' 0 ≤ y 0) (hy1 : -3 ≤ y 1) :
    ‖S.Ψ y - S.Ψ x‖ ≤ ‖Dl l (y - x)‖ := by
  have mem : ∀ z : E2, S.xA' 0 ≤ z 0 → -3 ≤ z 1 → z 0 < 69/32 → z ∈ S.dom := by
    intro z h0 h1 h2
    obtain ⟨j, hj⟩ := (((S.xA_lim hV).comp (tendsto_add_atTop_nat 1)).eventually (lt_mem_nhds h2)).exists
    exact ⟨⟨h0, j+1, (hj.trans (S.o5 j)).le⟩, h1⟩
  have a1 : ∀ z ∈ S.dom, ∀ w : E2, w 0 = 69/32 → -3 ≤ w 1 → ‖cyl b l w - S.Φ z‖ ≤ ‖Dl l (w - z)‖ := by
    intro z hz w h0 h1
    obtain ⟨v, v1, v2, v3⟩ := S.lim_pt hV hb hl h1
    have e : pt (69/32) (w 1) = w := by rw [← h0]; exact pt_eta w
    rw [e] at v2 v3
    refine le_of_tendsto_of_tendsto (v3.sub_const _).norm ?_ (Eventually.of_forall fun j => S.Φ_lip hl.ne' z hz (v j) (v1 j))
    exact (((Dl l).continuous.tendsto _).comp (v2.sub_const z)).norm
  have a2 : ∀ z ∈ S.dom, z 0 < 69/32 → ∀ w : E2, 69/32 ≤ w 0 → -3 ≤ w 1 → ‖cyl b l w - S.Φ z‖ ≤ ‖Dl l (w - z)‖ := by
    intro z hz hz0 w h0 h1
    let t := (69/32 - z 0) / (w 0 - z 0)
    have p : 0 < w 0 - z 0 := by linarith
    have t0 : 0 ≤ t := div_nonneg (by linarith) p.le
    have t1 : t ≤ 1 := (div_le_one p).2 (by linarith)
    let c : E2 := z + t • (w - z)
    have c0 : c 0 = 69/32 := by
      show z 0 + t * (w 0 - z 0) = _; rw [div_mul_cancel₀ _ p.ne']; ring
    have c1 : -3 ≤ c 1 := by
      show _ ≤ z 1 + t * (w 1 - z 1)
      have := cv (sub_nonneg.2 t1) t0 (by ring) hz.2 h1
      linarith
    have k1 := a1 z hz c c0 c1
    have k2 := cyl_lip (l := l) hb w c
    have e1 : c - z = t • (w - z) := by simp [c]
    have e2 : w - c = (1 - t) • (w - z) := by simp only [c, sub_smul, one_smul]; abel
    rw [e1, map_smul, norm_smul, Real.norm_of_nonneg t0] at k1
    rw [e2, map_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.2 t1)] at k2
    have := norm_add_le (cyl b l w - cyl b l c) (cyl b l c - S.Φ z)
    rw [sub_add_sub_cancel] at this
    linarith
  unfold Ψ
  split_ifs with h h' h'
  · exact S.Φ_lip hl.ne' _ (mem x hx hx1 h') _ (mem y hy hy1 h)
  · rw [norm_sub_rev, ← norm_neg (Dl l _), ← map_neg, neg_sub]
    exact a2 y (mem y hy hy1 h) h x (not_lt.1 h') hx1
  · exact a2 x (mem x hx hx1 h') h' y (not_lt.1 h) hy1
  · exact cyl_lip hb _ _
end Cas

/-- Existence, with all rows as close to the limit row as desired. -/
theorem casc_exists {r₀ : ℝ} (hr₀ : 0 < r₀) : ∃ β > 0, ∀ b l : ℝ, 0 < b → b ≤ β → 0 < l → b^2/l^2 ≤ β →
    ∃ s : ℕ → V4, ∃ S : Cas0 b (b^2/l^2), S.V = VV b (b^2/l^2) s ∧ ∀ j, ‖s j‖ ≤ r₀ := by
  obtain ⟨c, c0, r, r0, h⟩ := shape2
  obtain ⟨β, β0, H⟩ := seq_exists (lt_min hr₀ r0)
  refine ⟨β, β0, fun b l b0 b1 l0 h1 => ?_⟩
  obtain ⟨s, hs⟩ := H b (b^2/l^2) b0 b1 (by positivity) h1
  obtain ⟨S, hS⟩ := Cas0_of_rows b0 s (fun j => (hs j).2.1) (fun j => (hs j).2.2)
    (fun j => by
      have := h _ ((hs j).1.trans (min_le_right _ _))
      exact ⟨fun i => c0.trans_le (this.1 i), fun i => c0.trans_le (this.2 i)⟩)
  refine ⟨s, S, hS, fun j => ?_⟩
  have k := (hs j).1.trans (min_le_left _ _)
  unfold rowDat at k
  exact (norm_fst_le _).trans ((norm_snd_le _).trans ((norm_fst_le _).trans k))

lemma LD.hV {b l : ℝ} {s : ℕ → V4} {S : Cas0 b (b^2/l^2)} (h : S.V = VV b (b^2/l^2) s) (D : LD S) :
    ∀ j i, D.cas.V (Vt.A (j+1) i) = VV b (b^2/l^2) s (Vt.A (j+1) i) := fun _ _ => by rw [← h]; rfl
end Crumple.Casc
#print axioms Crumple.Casc.casc_exists
#print axioms Crumple.Casc.Cas.Ψ_lip
