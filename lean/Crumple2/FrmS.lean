import Crumple2.Gen
/-! # The frames of the rays of a star -/
open Real Set Filter Topology MeasureTheory
open scoped InnerProductSpace
noncomputable section
namespace Crumple
open Crumple.Star Casc

lemma inner_sp {θ l : ℝ} (l0 : l ≠ 0) (P C : L5) (h : C.a = 0) (h' : C.b = 0) : ⟪Casc.sp θ l P, Casc.sp θ l C⟫_ℝ = θ^2 * bf (θ^2) (θ^2/l^2) P C := by
  rw [inner3, bf_hem _ _ _ _ h h']; simp [Casc.sp, h, h']; field_simp; ring
lemma nn_of {a x t : ℝ} (a0 : 0 < a) (t0 : 0 < t) (h : t ≤ a * x) : 0 ≤ x := by by_contra k; push Not at k; nlinarith
namespace RS
variable {A θ l : ℝ} {V : Type} [Fintype V] {nx : Equiv.Perm V} {real : V → Prop} {Q : V → L5} {L : V → E2 →ₗᵢ[ℝ] E3} {C : L5} (H : RS A θ l nx real Q L C)
include H
lemma A0 : 0 < A := by linarith [H.A1]
lemma l0 : 0 < l := by linarith [H.l1]
lemma q_lo (v) : l ≤ A * ‖ph l (Q v)‖ := by
  have a := EuclideanSpace.norm_eq (ph l (Q v))
  have : |l * (Q v).a| ≤ ‖ph l (Q v)‖ := by simpa [ph, pt] using PiLp.norm_apply_le (ph l (Q v)) 0
  rw [abs_mul, abs_of_pos H.l0] at this
  have := mul_le_mul_of_nonneg_left (H.a0 v) H.l0.le
  have := mul_le_mul_of_nonneg_left ‹l * |(Q v).a| ≤ _› H.A0.le
  nlinarith
omit H in
lemma _root_.Crumple.n2_le (x : E2) : ‖x‖ ≤ |x 0| + |x 1| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs]
  refine Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith [abs_nonneg (x 0), abs_nonneg (x 1)]⟩
omit H in
lemma _root_.Crumple.n3_le (x : E3) : ‖x‖ ≤ |x 0| + |x 1| + |x 2| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_three, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs]
  refine Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith [abs_nonneg (x 0), abs_nonneg (x 1), abs_nonneg (x 2), mul_nonneg (abs_nonneg (x 0)) (abs_nonneg (x 1)), mul_nonneg (abs_nonneg (x 0)) (abs_nonneg (x 2)), mul_nonneg (abs_nonneg (x 1)) (abs_nonneg (x 2))]⟩
lemma q_hi (v) : ‖ph l (Q v)‖ ≤ 2 * A * l := by
  obtain ⟨a, b, -⟩ := H.bd v
  refine (n2_le _).trans ?_
  have : |(ph l (Q v)) 0| = l * |(Q v).a| := by simp [ph, pt, abs_mul, abs_of_pos H.l0]
  have e : |(ph l (Q v)) 1| = |(Q v).b| := by simp [ph, pt]
  rw [this, e]; nlinarith [mul_le_mul_of_nonneg_left a H.l0.le, H.l1, H.A0]
lemma q0 (v) : 0 < ‖ph l (Q v)‖ := by have := H.q_lo v; have := H.l0; have := H.A0; by_contra k; push Not at k; nlinarith
/-- the fold at a ray -/
def fold (v : V) : Fold where
  x0 := 0
  y0 := 0
  e := ‖ph l (Q v)‖⁻¹ • ph l (Q v)
  Lp := L v
  Lm := L (nx.symm v)
  he := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (H.q0 v).ne']
  hL := by
    have := H.LQ' (nx.symm v); rw [Equiv.apply_symm_apply] at this
    rw [map_smul, map_smul, H.LQ, this]
lemma hem_hi (P : L5) (hP : |P.a| ≤ A ∧ |P.b| ≤ A ∧ |P.X| ≤ A ∧ |P.Y| ≤ A ∧ |P.Z| ≤ A) : |bf (θ^2) (θ^2/l^2) P C| ≤ 5 * A^2 := by
  obtain ⟨a, b, c, d, e⟩ := hP; obtain ⟨x, y, z⟩ := H.CB
  have A0 := H.A0
  have t1 : θ^2 ≤ 1 := pow_le_one₀ H.θ0.le H.θ1
  have t2 : θ^2/l^2 ≤ 1 := by rw [div_le_one (by have := H.l0; positivity)]; exact t1.trans (one_le_pow₀ H.l1)
  have t0 : 0 ≤ θ^2/l^2 := by positivity
  have m : ∀ u v : ℝ, |u| ≤ A → |v| ≤ A → |u*v| ≤ A^2 := fun u v hu hv => by rw [abs_mul, sq]; gcongr
  have m' : ∀ s u v : ℝ, 0 ≤ s → s ≤ 1 → |u| ≤ A → |v| ≤ A → |s*(u*v)| ≤ A^2 := fun s u v h0 h1 hu hv => by
    rw [abs_mul, abs_of_nonneg h0]; exact (mul_le_of_le_one_left (abs_nonneg _) h1).trans (m u v hu hv)
  rw [bf_hem _ _ _ _ H.Ca H.Cb]
  have := m _ _ a x; have := m _ _ b y; have := m _ _ e z; have := m' _ _ _ (sq_nonneg θ) t1 d y; have := m' _ _ _ t0 t2 c x
  simp only [abs_le] at *; constructor <;> linarith
/-- the normal in terms of a neighbouring ray -/
lemma n_comb (v u : V) (hdd : 1 ≤ A * |d2 (Q v) (Q u)|) : ∃ α β : ℝ, |α| ≤ 2*A^4 ∧ |β| ≤ 2*A^2 ∧ (H.fold v).n = α • ph l (Q v) + β • ph l (Q u) := by
  have l0 := H.l0; have A0 := H.A0; have p0 := H.q0 v; have p1 := H.q_lo v; have p2 := H.q_hi v
  set p := ‖ph l (Q v)‖ with hp
  set d := d2 (Q v) (Q u) with hdd'
  have d0 : d ≠ 0 := by rintro e; rw [e] at hdd; simp at hdd; linarith
  have ida : |d|⁻¹ ≤ A := by rw [inv_le_iff_one_le_mul₀ (by positivity)]; linarith
  have pp : p^2 = (l*(Q v).a)^2 + (Q v).b^2 := by rw [hp, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [ph, pt, mul_pow, sq_abs]
  refine ⟨-((l*(Q v).a)*(l*(Q u).a) + (Q v).b*(Q u).b)/(p*(l*d)), p/(l*d), ?_, ?_, ?_⟩
  · obtain ⟨a, b, -⟩ := H.bd v; obtain ⟨a', b', -⟩ := H.bd u
    rw [abs_div, abs_neg, abs_mul, abs_mul, abs_of_pos p0, abs_of_pos l0]
    have n : |(l*(Q v).a)*(l*(Q u).a) + (Q v).b*(Q u).b| ≤ 2*A^2*l^2 := by
      calc _ ≤ |(l*(Q v).a)*(l*(Q u).a)| + |(Q v).b*(Q u).b| := abs_add_le _ _
        _ = l*|(Q v).a| * (l*|(Q u).a|) + |(Q v).b| * |(Q u).b| := by simp only [abs_mul, abs_of_pos l0]
        _ ≤ l*A*(l*A) + A*A := by gcongr
        _ ≤ _ := by nlinarith [one_le_pow₀ (n := 2) H.l1, sq_nonneg A]
    rw [div_le_iff₀ (by positivity)]
    refine n.trans ?_
    have : l * l ≤ A * p * (l * (A * |d|)) := mul_le_mul p1 (by nlinarith) l0.le (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ 2*A^2)]
  · rw [abs_div, abs_mul, abs_of_pos p0, abs_of_pos l0, div_le_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_left hdd (by positivity : 0 ≤ 2*A*l)
    nlinarith
  · show rot (p⁻¹ • ph l (Q v)) = _
    have d1 : d = (Q v).a*(Q u).b - (Q v).b*(Q u).a := rfl
    ext i; fin_cases i <;> simp [rot, ph, pt] <;> field_simp <;> rw [d1, pp] <;> ring
/-- the normal, seen by one of the plates -/
lemma n_img (v u : V) (hdd : 1 ≤ A * |d2 (Q v) (Q u)|) (Lq : E2 →ₗᵢ[ℝ] E3) (h1 : Lq (ph l (Q v)) = Casc.sp θ l (Q v)) (h2 : Lq (ph l (Q u)) = Casc.sp θ l (Q u)) :
    |⟪Lq (H.fold v).n, Casc.sp θ l C⟫_ℝ| ≤ 20*A^6 * θ^2 ∧ |(Lq (H.fold v).n) 2| ≤ 4*A^5 * θ ∧ ‖Lq (H.fold v).n - Jm (H.fold v).n‖ ≤ 12*A^5 * θ := by
  obtain ⟨α, β, hα, hβ, e⟩ := H.n_comb v u hdd
  have A0 := H.A0; have θ0 := H.θ0
  have hβ' : |β| ≤ 2*A^4 := hβ.trans (by have := pow_le_pow_right₀ H.A1 (show 2 ≤ 4 by norm_num); linarith)
  have m : ∀ x y D : ℝ, |x| ≤ D → |y| ≤ D → |α*x+β*y| ≤ 4*A^4*D := fun x y D hx hy => by
    calc _ ≤ |α*x| + |β*y| := abs_add_le _ _
      _ = |α| * |x| + |β| * |y| := by rw [abs_mul, abs_mul]
      _ ≤ 2*A^4*D + 2*A^4*D := by gcongr
      _ = _ := by ring
  have dj : ∀ w, ‖Casc.sp θ l (Q w) - Jm (ph l (Q w))‖ ≤ 3*A*θ := fun w => by
    obtain ⟨-, -, b1, b2, b3⟩ := H.bd w
    refine (n3_le _).trans ?_
    have t : θ^2 ≤ θ := by nlinarith [H.θ1]
    have x0 : (Casc.sp θ l (Q w) - Jm (ph l (Q w))) 0 = θ^2/l*(Q w).X := by simp [Casc.sp, Jm, ph, pt]
    have x1 : (Casc.sp θ l (Q w) - Jm (ph l (Q w))) 1 = θ^2*(Q w).Y := by simp [Casc.sp, Jm, ph, pt]
    have x2 : (Casc.sp θ l (Q w) - Jm (ph l (Q w))) 2 = θ*(Q w).Z := by simp [Casc.sp, Jm, ph, pt]
    have t' : θ^2/l ≤ θ := (div_le_self (sq_nonneg _) H.l1).trans t
    have := H.l0
    rw [x0, x1, x2, abs_mul, abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ θ^2/l), abs_of_nonneg (sq_nonneg θ), abs_of_pos θ0]
    calc _ ≤ θ*A + θ*A + θ*A := by gcongr
      _ = _ := by ring
  refine ⟨?_, ?_, ?_⟩
  · rw [e, map_add, map_smul, map_smul, h1, h2, inner_add_left, real_inner_smul_left, real_inner_smul_left, inner_sp H.l0.ne' _ _ H.Ca H.Cb, inner_sp H.l0.ne' _ _ H.Ca H.Cb]
    refine (m _ _ (θ^2*(5*A^2)) ?_ ?_).trans (le_of_eq (by ring)) <;> rw [abs_mul, abs_of_nonneg (sq_nonneg θ)]
    · gcongr; exact H.hem_hi _ (H.bd v)
    · gcongr; exact H.hem_hi _ (H.bd u)
  · rw [e, map_add, map_smul, map_smul, h1, h2]
    have z : ∀ w, (Casc.sp θ l (Q w)) 2 = θ * (Q w).Z := fun w => by simp [Casc.sp]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, z]
    refine (m _ _ (θ*A) ?_ ?_).trans (le_of_eq (by ring)) <;> rw [abs_mul, abs_of_pos θ0]
    · gcongr; exact (H.bd v).2.2.2.2
    · gcongr; exact (H.bd u).2.2.2.2
  · rw [e, map_add, map_smul, map_smul, map_add, map_smul, map_smul, h1, h2]
    have : α • Casc.sp θ l (Q v) + β • Casc.sp θ l (Q u) - (α • Jm (ph l (Q v)) + β • Jm (ph l (Q u))) = α • (Casc.sp θ l (Q v) - Jm (ph l (Q v))) + β • (Casc.sp θ l (Q u) - Jm (ph l (Q u))) := by module
    rw [this]
    calc _ ≤ |α| * ‖Casc.sp θ l (Q v) - Jm (ph l (Q v))‖ + |β| * ‖Casc.sp θ l (Q u) - Jm (ph l (Q u))‖ := by
          refine (norm_add_le _ _).trans (le_of_eq ?_); rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
      _ ≤ 2*A^4 * (3*A*θ) + 2*A^4 * (3*A*θ) := by gcongr <;> exact dj _
      _ = _ := by ring
lemma pinv (v : V) : 0 < ‖ph l (Q v)‖⁻¹ ∧ ‖ph l (Q v)‖⁻¹ * l ≤ A ∧ ‖ph l (Q v)‖⁻¹ ≤ A := by
  have p0 := H.q0 v
  have ip : ‖ph l (Q v)‖⁻¹ * l ≤ A := by rw [inv_mul_le_iff₀ p0, mul_comm]; exact H.q_lo v
  exact ⟨by positivity, ip, (le_mul_of_one_le_right (by positivity) H.l1).trans ip⟩
lemma foldE (v : V) : (H.fold v).Lp (H.fold v).e = ‖ph l (Q v)‖⁻¹ • Casc.sp θ l (Q v) := by
  show L v (‖ph l (Q v)‖⁻¹ • ph l (Q v)) = _; rw [map_smul, H.LQ]
lemma tθ : θ^2 ≤ θ := by nlinarith [H.θ1, H.θ0]
lemma cE (v : V) : θ^2 ≤ 2*A^2 * (l * ⟪(H.fold v).Lp (H.fold v).e, Casc.sp θ l C⟫_ℝ) ∧ l * ⟪(H.fold v).Lp (H.fold v).e, Casc.sp θ l C⟫_ℝ ≤ 5*A^3 * θ^2 := by
  obtain ⟨i0, i1, -⟩ := H.pinv v
  have p0 := H.q0 v; have ph' := H.q_hi v
  have hh := H.hem v
  have hu := (abs_le.1 (H.hem_hi _ (H.bd v))).2
  have A0 := H.A0; have l0 := H.l0
  rw [H.foldE, real_inner_smul_left, inner_sp l0.ne' _ _ H.Ca H.Cb]
  generalize ‖ph l (Q v)‖ = p at *
  generalize bf (θ^2) (θ^2/l^2) (Q v) C = q at *
  have θθ : 0 ≤ θ^2 := sq_nonneg θ
  have q0 : 0 ≤ q := by by_contra k; push Not at k; nlinarith
  constructor
  · have e : 2*A^2 * (l * (p⁻¹ * (θ^2 * q))) = θ^2 * (2*A*l*(A*q)/p) := by field_simp
    rw [e]; refine le_mul_of_one_le_right θθ ?_
    rw [le_div_iff₀ p0, one_mul]
    exact ph'.trans (le_mul_of_one_le_right (by positivity) hh)
  · calc _ = (p⁻¹ * l) * (θ^2 * q) := by ring
      _ ≤ A * (θ^2 * (5*A^2)) := by gcongr
      _ = _ := by ring
lemma cC : ‖Casc.sp θ l C‖ ≤ 3*A*θ := by
  obtain ⟨x, y, z⟩ := H.CB
  have t := H.tθ; have θ0 := H.θ0; have l0 := H.l0
  refine (n3_le _).trans ?_
  have x0 : (Casc.sp θ l C) 0 = θ^2/l*C.X := by simp [Casc.sp, H.Ca]
  have x1 : (Casc.sp θ l C) 1 = θ^2*C.Y := by simp [Casc.sp, H.Cb]
  have x2 : (Casc.sp θ l C) 2 = θ*C.Z := by simp [Casc.sp]
  have t' : θ^2/l ≤ θ := (div_le_self (sq_nonneg _) H.l1).trans t
  rw [x0, x1, x2, abs_mul, abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ θ^2/l), abs_of_nonneg (sq_nonneg θ), abs_of_pos θ0]
  calc _ ≤ θ*A + θ*A + θ*A := by gcongr
    _ = 3*A*θ := by ring
lemma eZ (v : V) : |((H.fold v).Lp (H.fold v).e) 2| ≤ A^2*θ := by
  obtain ⟨i0, -, i1⟩ := H.pinv v
  have θ0 := H.θ0; have A0 := H.A0
  rw [H.foldE]; simp only [PiLp.smul_apply, smul_eq_mul]
  rw [show (Casc.sp θ l (Q v)) 2 = θ * (Q v).Z by simp [Casc.sp], abs_mul, abs_mul, abs_of_pos θ0, abs_of_pos i0]
  calc _ ≤ A * (θ * A) := by gcongr; exact (H.bd v).2.2.2.2
    _ = _ := by ring
lemma eX (v : V) (hl : 2*A ≤ l) : 1 ≤ 4*A^2 * |((H.fold v).Lp (H.fold v).e) 0| := by
  obtain ⟨i0, -, -⟩ := H.pinv v
  have θ0 := H.θ0; have A0 := H.A0; have A1 := H.A1; have l0 := H.l0; have p0 := H.q0 v; have ph' := H.q_hi v
  rw [H.foldE]; simp only [PiLp.smul_apply, smul_eq_mul]
  have x0 : (Casc.sp θ l (Q v)) 0 = l*(Q v).a + θ^2/l*(Q v).X := by simp [Casc.sp]
  rw [x0, abs_mul, abs_of_pos i0]
  have h1 : l ≤ A * |l*(Q v).a| := by rw [abs_mul, abs_of_pos l0]; have := mul_le_mul_of_nonneg_left (H.a0 v) l0.le; linarith
  have h2 : |θ^2/l*(Q v).X| ≤ A/l := by
    rw [abs_mul, abs_of_nonneg (by positivity)]
    calc _ ≤ 1/l * A := by gcongr; exact H.tθ.trans H.θ1; exact (H.bd v).2.2.1
      _ = _ := by ring
  have h3 := abs_sub_abs_le_abs_sub (l*(Q v).a) (-(θ^2/l*(Q v).X))
  rw [abs_neg, sub_neg_eq_add] at h3
  generalize |l*(Q v).a + θ^2/l*(Q v).X| = z at *
  generalize |l*(Q v).a| = y at *
  generalize |θ^2/l*(Q v).X| = x at *
  have h2' : A * x ≤ l/2 := by
    calc A * x ≤ A * (A/l) := by gcongr
      _ = A^2/l := by ring
      _ ≤ l/2 := by rw [div_le_iff₀ l0]; nlinarith
  have h4 : l/2 ≤ A * z := by
    have : A * (y - x) ≤ A * z := by gcongr
    linarith
  have h5 : ‖ph l (Q v)‖ ≤ 4*A^2 * z := by
    calc _ ≤ 4*A*(l/2) := by linarith
      _ ≤ 4*A*(A*z) := by gcongr
      _ = _ := by ring
  calc (1:ℝ) = ‖ph l (Q v)‖⁻¹ * ‖ph l (Q v)‖ := by field_simp
    _ ≤ ‖ph l (Q v)‖⁻¹ * (4*A^2 * z) := by gcongr
    _ = _ := by ring
lemma cφ (v : V) (hr : real v → 0 < (H.fold v).φ ∧ (H.fold v).φ ≤ π - 1/A) : 1 ≤ 4*A*cos ((H.fold v).φ/2) := by
  have A0 := H.A0; have A1 := H.A1
  by_cases r : real v
  · obtain ⟨h1, h2⟩ := hr r
    have i1 : 1/A ≤ 1 := by rw [div_le_one A0]; exact A1
    have i0 : 0 < 1/A := by positivity
    have : sin (1/A/2) ≤ cos ((H.fold v).φ/2) := by
      rw [← cos_pi_div_two_sub]
      exact cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith [pi_pos]) (by linarith)
    have s := mul_le_sin (x := 1/A/2) (by positivity) (by linarith [pi_gt_three])
    have e : 1/(4*A) ≤ 2/π * (1/A/2) := by rw [show 2/π * (1/A/2) = 1/(π*A) by field_simp]; gcongr; exact pi_le_four
    calc (1:ℝ) = 4*A*(1/(4*A)) := by field_simp
      _ ≤ _ := by gcongr; exact e.trans (s.trans this)
  · have e : (H.fold v).φ = 0 := by
      have : (H.fold v).Lp = (H.fold v).Lm := H.flat v r
      unfold Fold.φ; rw [← this, Fold.n1, arccos_one]
    rw [e]; simp; linarith
theorem frame (v : V) {κ : ℝ} (κ0 : 1 ≤ A * κ) (κ1 : κ ≤ 1) (hr : real v → 0 < (H.fold v).φ ∧ (H.fold v).φ ≤ π - 1/A) :
    ∃ F : Sim, F.t = κ ∧ F.g = gf (H.fold v).e (H.fold v).he ∧
      ((H.fold v).Ok → ∀ x, F.G x = x 0 • (H.fold v).Lp (H.fold v).e + (x 1 • (H.fold v).m + x 2 • (H.fold v).k)) ∧
      ∀ C, RS A θ l nx real Q L C → Frm (4*(24*A^6)^2) θ l (H.fold v).Lm (H.fold v).Lp (ph l (Q v)) (Casc.sp θ l C) F (H.fold v).φ := by
  have A0 := H.A0; have θ0 := H.θ0
  have pw : ∀ (a : ℝ) (n : ℕ), a ≤ 24 → n ≤ 6 → a*A^n ≤ 24*A^6 := fun a n ha hn => mul_le_mul ha (pow_le_pow_right₀ H.A1 hn) (by positivity) (by norm_num)
  have θθ : 0 ≤ θ^2 := sq_nonneg θ
  have ar : 1 ≤ A * |d2 (Q v) (Q (nx v))| := (H.ar v).trans (mul_le_mul_of_nonneg_left (le_abs_self _) A0.le)
  have ar' : 1 ≤ A * |d2 (Q v) (Q (nx.symm v))| := by
    have := H.ar (nx.symm v); rw [Equiv.apply_symm_apply] at this
    rw [show d2 (Q v) (Q (nx.symm v)) = - d2 (Q (nx.symm v)) (Q v) by unfold d2; ring, abs_neg]
    exact this.trans (mul_le_mul_of_nonneg_left (le_abs_self _) A0.le)
  have lq' := H.LQ' (nx.symm v); rw [Equiv.apply_symm_apply] at lq'
  obtain ⟨b1, b2, b3⟩ := H.n_img v (nx v) ar (H.fold v).Lp (H.LQ v) (H.LQ' v)
  obtain ⟨c1, c2, c3⟩ := H.n_img v (nx.symm v) ar' (H.fold v).Lm lq' (H.LQ _)
  have p0 := H.q0 v
  have hE : ∀ {x y : ℝ} {a : ℝ} {n : ℕ}, x ≤ a*A^n*y → 0 ≤ y → a ≤ 24 → n ≤ 6 → x ≤ 24*A^6*y := fun h hy ha hn => h.trans (mul_le_mul_of_nonneg_right (pw _ _ ha hn) hy)
  have l0 := H.l0
  have d : ‖(H.fold v).Lp (H.fold v).n - (H.fold v).Lm (H.fold v).n‖ ≤ 24*A^5*θ := by
    have := norm_sub_le ((H.fold v).Lp (H.fold v).n - Jm (H.fold v).n) ((H.fold v).Lm (H.fold v).n - Jm (H.fold v).n)
    rw [sub_sub_sub_cancel_right] at this
    exact this.trans ((add_le_add b3 c3).trans (le_of_eq (by ring)))
  have f1 : (1:ℝ) ≤ 24*A^6 := by have := pw 1 0 (by norm_num) (by norm_num); simpa using this
  have f2 : 1 ≤ 24*A^6*κ := by
    have : 0 ≤ κ := by by_contra k; push Not at k; nlinarith
    exact hE (a := 1) (n := 1) (by simpa using κ0) this (by norm_num) (by norm_num)
  have f3 : ph l (Q v) = ‖ph l (Q v)‖ • (H.fold v).e := by
    show _ = ‖ph l (Q v)‖ • (‖ph l (Q v)‖⁻¹ • ph l (Q v)); rw [smul_smul, mul_inv_cancel₀ p0.ne', one_smul]
  have f4 : 1 ≤ 24*A^6*cos ((H.fold v).φ/2) := by
    have h := H.cφ v hr
    refine hE (a := 4) (n := 1) (by simpa using h) ?_ (by norm_num) (by norm_num)
    exact nn_of (a := 4*A) (by positivity) one_pos h
  have f5 : 24*A^6 ≤ l → 1 ≤ 24*A^6*|((H.fold v).Lp (H.fold v).e) 0| := fun hl =>
    hE (H.eX v ((by simpa using pw 2 1 (by norm_num) (by norm_num) : 2*A ≤ 24*A^6).trans hl)) (abs_nonneg _) (by norm_num) (by norm_num)
  have f6 : (H.fold v).Ok ∨ (H.fold v).Lp = (H.fold v).Lm := by
    by_cases r : real v
    · obtain ⟨h1, h2⟩ := hr r
      have : 0 < 1/A := by positivity
      exact .inl ⟨h1, by linarith⟩
    · exact .inr (H.flat v r)
  obtain ⟨F, F1, F2, F3, F4⟩ := frm_of (κ := κ) (p := ‖ph l (Q v)‖) (F := H.fold v) (q := ph l (Q v)) f1 θ0 H.θ1 H.l1 f2 κ1 f3 (hE (a := 1) (n := 1) (by simpa using H.q_lo v) p0.le (by norm_num) (by norm_num)) (hE (a := 2) (n := 1) (by simpa using H.q_hi v) l0.le (by norm_num) (by norm_num))
    (hE (a := 1) (n := 2) (by simpa using H.eZ v) θ0.le (by norm_num) (by norm_num)) (hE b2 θ0.le (by norm_num) (by norm_num)) (hE c2 θ0.le (by norm_num) (by norm_num)) (hE d θ0.le (by norm_num) (by norm_num)) f4 f5 f6
  refine ⟨F, F1, F2, F3, fun C H' => ?_⟩
  obtain ⟨e1, e2⟩ := H'.cE v
  obtain ⟨b1, -, -⟩ := H'.n_img v (nx v) ar (H.fold v).Lp (H.LQ v) (H.LQ' v)
  obtain ⟨c1, -, -⟩ := H'.n_img v (nx.symm v) ar' (H.fold v).Lm lq' (H.LQ _)
  refine F4 _ (hE e1 (nn_of (by positivity) (sq_pos_of_pos θ0) e1) (by norm_num) (by norm_num)) (hE e2 θθ (by norm_num) (by norm_num)) (hE b1 θθ (by norm_num) (by norm_num)) (hE c1 θθ (by norm_num) (by norm_num)) (hE (a := 3) (n := 1) (by simpa using H'.cC) θ0.le (by norm_num) (by norm_num))
omit H in
/-- a small change of the apex vector -/
lemma pert (H : RS A θ l nx real Q L C) {x y z : ℝ} (hx : |x| ≤ 1/(12*A^2)) (hy : |y| ≤ 1/(12*A^2)) (hz : |z| ≤ 1/(12*A^2)) :
    RS (2*A) θ l nx real Q L ⟨0, 0, C.X+x, C.Y+y, C.Z+z⟩ := by
  have A0 := H.A0; have A1 := H.A1
  have AA : A ≤ 2*A := by linarith
  have s1 : 1/(12*A^2) ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith
  have g : ∀ x : ℝ, 1 ≤ A * x → 1 ≤ 2*A*x := fun x h => by nlinarith
  obtain ⟨c1, c2, c3⟩ := H.CB
  have t : ∀ u v : ℝ, |u| ≤ A → |v| ≤ 1/(12*A^2) → |u+v| ≤ 2*A := fun u v a b => (abs_add_le _ _).trans (by linarith)
  exact
  { A1 := by linarith
    θ0 := H.θ0
    θ1 := H.θ1
    l1 := H.l1
    card := H.card.trans AA
    bd := fun v => by obtain ⟨a, b, c, d, e⟩ := H.bd v; exact ⟨a.trans AA, b.trans AA, c.trans AA, d.trans AA, e.trans AA⟩
    a0 := fun v => g _ (H.a0 v)
    ar := fun v => g _ (H.ar v)
    LQ := H.LQ
    LQ' := H.LQ'
    flat := H.flat
    Ca := rfl
    Cb := rfl
    CB := ⟨t _ _ c1 hx, t _ _ c2 hy, t _ _ c3 hz⟩
    hem := fun v => by
      have h := H.hem v
      rw [bf_hem _ _ _ _ H.Ca H.Cb] at h
      rw [bf_hem _ _ _ _ rfl rfl]
      obtain ⟨a, b, c, d, e⟩ := H.bd v
      have t1 : θ^2 ≤ 1 := H.tθ.trans H.θ1
      have t2 : θ^2/l^2 ≤ 1 := by rw [div_le_one (by have := H.l0; positivity)]; exact t1.trans (one_le_pow₀ H.l1)
      have t0 : 0 ≤ θ^2/l^2 := by positivity
      have m : ∀ s u v : ℝ, 0 ≤ s → s ≤ 1 → |u| ≤ A → |v| ≤ 1/(12*A^2) → -(1/(12*A)) ≤ s*(u*v) := fun s u v h0 h1 hu hv => by
        have : |s*(u*v)| ≤ 1*(A*(1/(12*A^2))) := by rw [abs_mul, abs_mul, abs_of_nonneg h0]; gcongr
        rw [show 1*(A*(1/(12*A^2))) = 1/(12*A) by field_simp] at this
        exact (abs_le.1 this).1
      have m1 := m 1 _ _ zero_le_one le_rfl a hx; have m2 := m 1 _ _ zero_le_one le_rfl b hy; have m3 := m 1 _ _ zero_le_one le_rfl e hz
      have e6 : A * (1/(12*A)) = 1/12 := by field_simp
      have m4 := m _ _ _ (sq_nonneg θ) t1 d hy; have m5 := m _ _ _ t0 t2 c hx
      simp only
      generalize 1/(12*A) = s at *
      nlinarith [mul_le_mul_of_nonneg_left m1 A0.le, mul_le_mul_of_nonneg_left m2 A0.le, mul_le_mul_of_nonneg_left m3 A0.le, mul_le_mul_of_nonneg_left m4 A0.le, mul_le_mul_of_nonneg_left m5 A0.le]
    w := H.w }
/-- the apex vector can be chosen with a vertical part -/
lemma vert (H : RS A θ l nx real Q L C) : ∃ C', RS (2*A) θ l nx real Q L C' ∧ 1 ≤ 24*A^2*|C'.Z| := by
  have A0 := H.A0
  have p : 0 < 1/(12*A^2) := by positivity
  have ob : ∀ z : ℝ, 1/(24*A^2) ≤ |z| → 1 ≤ 24*A^2*|z| := fun z h => by rw [div_le_iff₀ (by positivity)] at h; linarith
  rcases two_val (t := C.Z) (s := 1/(12*A^2)) (D := 1/(24*A^2)) (by rw [abs_of_pos p]; exact le_of_eq (by field_simp; norm_num)) with h | h
  · refine ⟨_, H.pert (x := 0) (y := 0) (z := 0) (by simpa using p.le) (by simpa using p.le) (by simpa using p.le), ob _ (by simpa using h)⟩
  · exact ⟨_, H.pert (x := 0) (y := 0) (z := 1/(12*A^2)) (by simpa using p.le) (by simpa using p.le) (by rw [abs_of_pos p]), ob _ h⟩
end RS
end Crumple
