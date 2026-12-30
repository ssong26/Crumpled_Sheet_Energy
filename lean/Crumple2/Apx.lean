import Crumple2.Blk
/-! # The choice of the apex vector -/
open Real Set Filter Topology MeasureTheory
open scoped InnerProductSpace
noncomputable section
namespace Crumple
open Crumple.Star Casc

/-- the square of the height of the apex -/
def Sq (μ ν : ℝ) (o : L5) : ℝ := o.Z^2 + μ*o.Y^2 + ν*o.X^2
lemma Sq_oL {lam κ b k : ℝ} (κ0 : κ ≠ 0) (b0 : b ≠ 0) (k0 : k ≠ 0) (G : E3 ≃ₗᵢ[ℝ] E3) (c : E3) : Sq (b^2) (b^2/k^2) (oL lam κ b k (G.symm c)) = lam^2 * ‖c‖^2/(κ^2*b^2) := by
  have : ‖c‖^2 = (G.symm c) 0^2 + (G.symm c) 1^2 + (G.symm c) 2^2 := by
    rw [← G.symm.norm_map c, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp [sq_abs]
  rw [this]; unfold Sq oL; simp only; field_simp; ring
lemma win_of {N N' c c' lam κ b k : ℝ} (N0 : 0 < N) (c0 : 0 < c) (l0 : 0 < lam) (κ0 : 0 < κ) (b0 : 0 < b) (hk : k = 5*lam*N/(κ*c)) (h1 : |N'-N| ≤ N/100) (h2 : |c'-c| ≤ c/100) :
    |lam^2*N'/(κ^2*b^2) - lam*k*c'/(κ*b^2)/5| ≤ lam*k*c'/(κ*b^2)/100 := by
  have a := abs_le.1 h1; have b' := abs_le.1 h2
  set W := lam^2/(κ^2*b^2) with hW
  have W0 : 0 < W := by positivity
  have e1 : lam^2*N'/(κ^2*b^2) = W * N' := by rw [hW]; ring
  have e2 : lam*k*c'/(κ*b^2) = W * (5*N*(c'/c)) := by rw [hW, hk]; field_simp
  have q : |c'/c - 1| ≤ 1/100 := by rw [show c'/c - 1 = (c'-c)/c by field_simp, abs_div, abs_of_pos c0, div_le_iff₀ c0]; linarith
  have q := abs_le.1 q
  rw [e1, e2, show W*N' - W*(5*N*(c'/c))/5 = W*(N' - N*(c'/c)) by ring, show W*(5*N*(c'/c))/100 = W*(N*(c'/c)/20) by ring, abs_mul, abs_of_pos W0]
  gcongr
  generalize c'/c = r at *
  rw [abs_le]; constructor <;> nlinarith [mul_le_mul_of_nonneg_left q.1 N0.le, mul_le_mul_of_nonneg_left q.2 N0.le]
namespace RS
variable {A θ l : ℝ} {V : Type} [Fintype V] {nx : Equiv.Perm V} {real : V → Prop} {Q : V → L5} {L : V → E2 →ₗᵢ[ℝ] E3} {C : L5} (H : RS A θ l nx real Q L C)
include H
lemma mono2 : RS (2*A) θ l nx real Q L C := by
  have A0 := H.A0
  have p : |(0:ℝ)| ≤ 1/(12*A^2) := by rw [abs_zero]; positivity
  have := H.pert p p p
  have e : (⟨0, 0, C.X+0, C.Y+0, C.Z+0⟩ : L5) = C := by ext <;> simp [H.Ca, H.Cb]
  rwa [e] at this
/-- the change of the vector in the frames -/
lemma pert_c {x y z d : ℝ} (hx : |x| ≤ d) (hy : |y| ≤ d) (hz : |z| ≤ d) (hd1 : 500*A^2*d ≤ 1) (v : V) {F : Sim} {κ : ℝ}
    (hG : ∀ C, ((F.G.symm C) 0) = ⟪(H.fold v).Lp (H.fold v).e, C⟫_ℝ) :
    |(F.G.symm (Casc.sp θ l ⟨0, 0, C.X+x, C.Y+y, C.Z+z⟩)) 0 - (F.G.symm (Casc.sp θ l C)) 0| ≤ (F.G.symm (Casc.sp θ l C)) 0/100 := by
  obtain ⟨i0, -, -⟩ := H.pinv v
  have l0 := H.l0; have A0 := H.A0
  rw [hG, hG, H.foldE, real_inner_smul_left, real_inner_smul_left, inner_sp l0.ne' _ _ H.Ca H.Cb, inner_sp l0.ne' _ _ rfl rfl, bf_hem _ _ _ _ H.Ca H.Cb, bf_hem _ _ _ _ rfl rfl]
  have h := H.hem v
  rw [bf_hem _ _ _ _ H.Ca H.Cb] at h
  simp only
  obtain ⟨a, b, c, d', e⟩ := H.bd v
  have t1 : θ^2 ≤ 1 := H.tθ.trans H.θ1
  have t2 : θ^2/l^2 ≤ 1 := by rw [div_le_one (by positivity)]; exact t1.trans (one_le_pow₀ H.l1)
  have t0 : 0 ≤ θ^2/l^2 := by positivity
  have m : ∀ s u v : ℝ, 0 ≤ s → s ≤ 1 → |u| ≤ A → |v| ≤ d → |s*(u*v)| ≤ A*d := fun s u v h0 h1 hu hv => by
    rw [abs_mul, abs_mul, abs_of_nonneg h0]
    calc _ ≤ 1*(A*d) := by gcongr
      _ = _ := one_mul _
  have m1 := m 1 _ _ zero_le_one le_rfl a hx; have m2 := m 1 _ _ zero_le_one le_rfl b hy; have m3 := m 1 _ _ zero_le_one le_rfl e hz
  have m4 := m _ _ _ (sq_nonneg θ) t1 d' hy; have m5 := m _ _ _ t0 t2 c hx
  set g := (Q v).a*C.X + (Q v).b*C.Y + (Q v).Z*C.Z + θ^2*((Q v).Y*C.Y) + θ^2/l^2*((Q v).X*C.X) with hg
  set D := 1*((Q v).a*x) + 1*((Q v).b*y) + 1*((Q v).Z*z) + θ^2*((Q v).Y*y) + θ^2/l^2*((Q v).X*x) with hD
  have hDb : |D| ≤ g/100 := by
    have : |D| ≤ 5*(A*d) := by simp only [abs_le] at *; constructor <;> linarith [m1.1, m1.2, m2.1, m2.2, m3.1, m3.2, m4.1, m4.2, m5.1, m5.2]
    have : A * (5*(A*d)) ≤ A * (g/100) := by nlinarith
    exact ‹|D| ≤ 5*(A*d)›.trans (le_of_mul_le_mul_left this A0)
  have θθ : 0 ≤ θ^2 := sq_nonneg θ
  rw [show ‖ph l (Q v)‖⁻¹ * (θ^2 * ((Q v).a*(C.X+x) + (Q v).b*(C.Y+y) + (Q v).Z*(C.Z+z) + θ^2*((Q v).Y*(C.Y+y)) + θ^2/l^2*((Q v).X*(C.X+x)))) - ‖ph l (Q v)‖⁻¹ * (θ^2 * g) = ‖ph l (Q v)‖⁻¹ * θ^2 * D by rw [hg, hD]; ring,
    abs_mul, abs_of_nonneg (by positivity)]
  calc _ ≤ ‖ph l (Q v)‖⁻¹ * θ^2 * (g/100) := by gcongr
    _ = _ := by ring
omit H in
lemma norm_dv (θ0 : 0 < θ) (θ1 : θ ≤ 1) (l1 : 1 ≤ l) {x y z d : ℝ} (hx : |x| ≤ d) (hy : |y| ≤ d) (hz : |z| ≤ d) : ‖dv θ l (x, y, z)‖ ≤ 3*d*θ := by
  have t : θ^2 ≤ θ := by nlinarith
  have t' : θ^2/l ≤ θ := (div_le_self (sq_nonneg _) l1).trans t
  have l0 : 0 < l := by linarith
  refine (n3_le _).trans ?_
  have d0 : 0 ≤ d := (abs_nonneg _).trans hx
  simp only [dv, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ θ^2/l), abs_of_nonneg (sq_nonneg θ), abs_of_pos θ0]
  calc _ ≤ θ*d + θ*d + θ*d := by gcongr
    _ = _ := by ring
lemma sp_dv (x y z : ℝ) : Casc.sp θ l ⟨0, 0, C.X+x, C.Y+y, C.Z+z⟩ = Casc.sp θ l C + dv θ l (x, y, z) := by
  unfold Casc.sp dv; ext i; fin_cases i <;> simp [H.Ca, H.Cb] <;> ring
lemma pert_n {x y z d w : ℝ} (hx : |x| ≤ d) (hy : |y| ≤ d) (hz : |z| ≤ d) (w0 : 0 < w) (hw : 1 ≤ w*|C.Z|) (hd1 : 1000*w*d ≤ 1) :
    |‖Casc.sp θ l ⟨0, 0, C.X+x, C.Y+y, C.Z+z⟩‖^2 - ‖Casc.sp θ l C‖^2| ≤ ‖Casc.sp θ l C‖^2/100 := by
  have θ0 := H.θ0
  have n1 : θ ≤ w * ‖Casc.sp θ l C‖ := by
    have : |(Casc.sp θ l C) 2| ≤ ‖Casc.sp θ l C‖ := by simpa using PiLp.norm_apply_le (Casc.sp θ l C) 2
    rw [show (Casc.sp θ l C) 2 = θ*C.Z by simp [Casc.sp], abs_mul, abs_of_pos θ0] at this
    calc θ ≤ θ*(w*|C.Z|) := le_mul_of_one_le_right θ0.le hw
      _ = w*(θ*|C.Z|) := by ring
      _ ≤ _ := by gcongr
  have n2 := norm_dv θ0 H.θ1 H.l1 hx hy hz
  rw [H.sp_dv]
  set n := ‖Casc.sp θ l C‖
  have n3 : ‖dv θ l (x, y, z)‖ ≤ 3*n/1000 := by
    have d0 : 0 ≤ d := (abs_nonneg _).trans hx
    calc _ ≤ 3*d*(w*n) := n2.trans (by gcongr)
      _ = 3*n/1000*(1000*w*d) := by ring
      _ ≤ 3*n/1000*1 := by gcongr
      _ = _ := mul_one _
  have a := norm_add_le (Casc.sp θ l C) (dv θ l (x,y,z))
  have b := norm_sub_norm_le (Casc.sp θ l C) (-(dv θ l (x,y,z)))
  rw [norm_neg, sub_neg_eq_add] at b
  have n0 : 0 ≤ n := norm_nonneg _
  change _ ≤ n + _ at a; change n - _ ≤ _ at b
  generalize ‖Casc.sp θ l C + dv θ l (x, y, z)‖ = m at *
  have m0 : 0 ≤ m := by linarith
  rw [abs_le]; constructor <;> nlinarith
end RS
end Crumple
