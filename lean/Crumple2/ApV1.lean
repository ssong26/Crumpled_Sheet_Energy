import Crumple2.EdS
/-! # The apex vertex: columns of a frame -/
open Real Set Filter Topology MeasureTheory
open scoped InnerProductSpace
noncomputable section
namespace Crumple
open Crumple.Star Casc
/-- in an orthonormal frame a column is a cross product of the others -/
lemma col_x {E m k : E3} (h1 : ⟪E, E⟫_ℝ = 1) (h2 : ⟪m, m⟫_ℝ = 1) (h3 : ⟪k, k⟫_ℝ = 1) (h4 : ⟪E, m⟫_ℝ = 0) (h5 : ⟪E, k⟫_ℝ = 0) (h6 : ⟪m, k⟫_ℝ = 0) :
    |k 0| ≤ |E 1| * |m 2| + |E 2| * |m 1| ∧ |k 1| ≤ |E 2| * |m 0| + |E 0| * |m 2| ∧ |k 2| ≤ |E 0| * |m 1| + |E 1| * |m 0| := by
  rw [inner3] at h1 h2 h3 h4 h5 h6
  set w0 := E 1 * m 2 - E 2 * m 1 with e0
  set w1 := E 2 * m 0 - E 0 * m 2 with e1
  set w2 := E 0 * m 1 - E 1 * m 0 with e2
  set s := k 0 * w0 + k 1 * w1 + k 2 * w2 with es
  have k0 : k 0 = s * w0 := by
    rw [es, e0, e1, e2]
    linear_combination (-(k 0) * (m 0 * m 0 + m 1 * m 1 + m 2 * m 2)) * h1 - k 0 * h2 + (k 0 * (E 0 * m 0 + E 1 * m 1 + E 2 * m 2)) * h4 +
      ((m 0 * m 0 + m 1 * m 1 + m 2 * m 2) * E 0 - (E 0 * m 0 + E 1 * m 1 + E 2 * m 2) * m 0) * h5 + ((E 0 * E 0 + E 1 * E 1 + E 2 * E 2) * m 0 - (E 0 * m 0 + E 1 * m 1 + E 2 * m 2) * E 0) * h6
  have k1 : k 1 = s * w1 := by
    rw [es, e0, e1, e2]
    linear_combination (-(k 1) * (m 0 * m 0 + m 1 * m 1 + m 2 * m 2)) * h1 - k 1 * h2 + (k 1 * (E 0 * m 0 + E 1 * m 1 + E 2 * m 2)) * h4 +
      ((m 0 * m 0 + m 1 * m 1 + m 2 * m 2) * E 1 - (E 0 * m 0 + E 1 * m 1 + E 2 * m 2) * m 1) * h5 + ((E 0 * E 0 + E 1 * E 1 + E 2 * E 2) * m 1 - (E 0 * m 0 + E 1 * m 1 + E 2 * m 2) * E 1) * h6
  have k2 : k 2 = s * w2 := by
    rw [es, e0, e1, e2]
    linear_combination (-(k 2) * (m 0 * m 0 + m 1 * m 1 + m 2 * m 2)) * h1 - k 2 * h2 + (k 2 * (E 0 * m 0 + E 1 * m 1 + E 2 * m 2)) * h4 +
      ((m 0 * m 0 + m 1 * m 1 + m 2 * m 2) * E 2 - (E 0 * m 0 + E 1 * m 1 + E 2 * m 2) * m 2) * h5 + ((E 0 * E 0 + E 1 * E 1 + E 2 * E 2) * m 2 - (E 0 * m 0 + E 1 * m 1 + E 2 * m 2) * E 2) * h6
  have ss : s * s = 1 := by
    have : s = k 0 * w0 + k 1 * w1 + k 2 * w2 := es
    calc s * s = s * (k 0 * w0 + k 1 * w1 + k 2 * w2) := by rw [← this]
      _ = k 0 * (s*w0) + k 1 * (s*w1) + k 2 * (s*w2) := by ring
      _ = 1 := by rw [← k0, ← k1, ← k2]; exact h3
  have s1 : |s| = 1 := by rw [← sq_eq_sq₀ (abs_nonneg _) zero_le_one, sq_abs]; linarith
  have key : ∀ a b c d x : ℝ, x = s * (a*b - c*d) → |x| ≤ |a| * |b| + |c| * |d| := fun a b c d x h => by
    rw [h, abs_mul, s1, one_mul, ← abs_mul, ← abs_mul]; exact abs_sub _ _
  exact ⟨key _ _ _ _ _ k0, key _ _ _ _ _ k1, key _ _ _ _ _ k2⟩
lemma G_dec (G : E3 ≃ₗᵢ[ℝ] E3) (u : E3) : G u = u 0 • G !₂[1,0,0] + (u 1 • G !₂[0,1,0] + u 2 • G !₂[0,0,1]) := by
  rw [← map_smul, ← map_smul, ← map_smul, ← map_add, ← map_add]; congr 1; ext i; fin_cases i <;> simp
section
variable {θ l B X Y Z x a b c E m k : ℝ}
lemma ab3 (h : x = a * E + (b * m + c * k)) : |x| ≤ |a| * |E| + (|b| * |m| + |c| * |k|) := by
  rw [h, ← abs_mul, ← abs_mul, ← abs_mul]; exact (abs_add_le _ _).trans (by gcongr; exact abs_add_le _ _)
lemma abc0 (θ0 : 0 < θ) (l0 : 0 < l) (B0 : 0 < B) (h : x = a * E + (b * m + c * k)) (h0 : |a| ≤ X * (θ^2/l)) (h1 : |b| ≤ Y * θ^2) (h2 : |c| ≤ Z * θ)
    (e : |E| ≤ 1) (f : |m| ≤ 4*B^4/l) (g : |k| ≤ 3*B^3*(θ/l)) : |x| ≤ (X + 4*B^4*Y + 3*B^3*Z) * (θ^2/l) := by
  calc _ ≤ _ := ab3 h
    _ ≤ X*(θ^2/l) * 1 + (Y*θ^2 * (4*B^4/l) + Z*θ*(3*B^3*(θ/l))) :=
      add_le_add (mul_le_mul h0 e (abs_nonneg _) ((abs_nonneg _).trans h0)) (add_le_add (mul_le_mul h1 f (abs_nonneg _) ((abs_nonneg _).trans h1)) (mul_le_mul h2 g (abs_nonneg _) ((abs_nonneg _).trans h2)))
    _ = _ := by ring
lemma abc1 (θ0 : 0 < θ) (l1 : 1 ≤ l) (B0 : 0 < B) (h : x = a * E + (b * m + c * k)) (h0 : |a| ≤ X * (θ^2/l)) (h1 : |b| ≤ Y * θ^2) (h2 : |c| ≤ Z * θ)
    (e : |E| ≤ 1) (f : |m| ≤ 1) (g : |k| ≤ 2*B^2*θ) : |x| ≤ (X + Y + 2*B^2*Z) * θ^2 := by
  have p : 0 < θ^2/l := by positivity
  have X0 : 0 ≤ X := by by_contra c; push Not at c; linarith [abs_nonneg a, mul_neg_of_neg_of_pos c p]
  calc _ ≤ _ := ab3 h
    _ ≤ X*(θ^2/l) * 1 + (Y*θ^2 * 1 + Z*θ*(2*B^2*θ)) :=
      add_le_add (mul_le_mul h0 e (abs_nonneg _) ((abs_nonneg _).trans h0)) (add_le_add (mul_le_mul h1 f (abs_nonneg _) ((abs_nonneg _).trans h1)) (mul_le_mul h2 g (abs_nonneg _) ((abs_nonneg _).trans h2)))
    _ ≤ X*(θ^2) * 1 + (Y*θ^2 * 1 + Z*θ*(2*B^2*θ)) := by
      have := mul_le_mul_of_nonneg_left (div_le_self (sq_nonneg θ) l1) X0; linarith
    _ = _ := by ring
lemma abc2 (θ0 : 0 < θ) (θ1 : θ ≤ 1) (l1 : 1 ≤ l) (h : x = a * E + (b * m + c * k)) (h0 : |a| ≤ X * (θ^2/l)) (h1 : |b| ≤ Y * θ^2) (h2 : |c| ≤ Z * θ)
    (e : |E| ≤ 1) (f : |m| ≤ 1) (g : |k| ≤ 1) : |x| ≤ (X + Y + Z) * θ := by
  have p : 0 < θ^2/l := by positivity
  have X0 : 0 ≤ X := by by_contra c; push Not at c; linarith [abs_nonneg a, mul_neg_of_neg_of_pos c p]
  have Y0 : 0 ≤ Y := by by_contra c; push Not at c; linarith [abs_nonneg b, mul_neg_of_neg_of_pos c (sq_pos_of_pos θ0)]
  have tt : θ^2 ≤ θ := by nlinarith
  calc _ ≤ _ := ab3 h
    _ ≤ X*(θ^2/l) * 1 + (Y*θ^2 * 1 + Z*θ*1) :=
      add_le_add (mul_le_mul h0 e (abs_nonneg _) ((abs_nonneg _).trans h0)) (add_le_add (mul_le_mul h1 f (abs_nonneg _) ((abs_nonneg _).trans h1)) (mul_le_mul h2 g (abs_nonneg _) ((abs_nonneg _).trans h2)))
    _ ≤ X*θ * 1 + (Y*θ * 1 + Z*θ*1) := by
      have := mul_le_mul_of_nonneg_left ((div_le_self (sq_nonneg θ) l1).trans tt) X0; have := mul_le_mul_of_nonneg_left tt Y0; linarith
    _ = _ := by ring
end
set_option maxHeartbeats 1000000 in
/-- the columns of the frame of a ray -/
lemma frm_col {B θ l : ℝ} {Lm Lp : E2 →ₗᵢ[ℝ] E3} {Q : L5} {C : E3} {A : Sim} {φ : ℝ} (F : Frm B θ l Lm Lp (ph l Q) C A φ) (θ0 : 0 < θ) (θ1 : θ ≤ 1) (l1 : 1 ≤ l)
    (hQ : |Q.b| ≤ B ∧ |Q.Y| ≤ B ∧ |Q.Z| ≤ B) (LQ : Lp (ph l Q) = sp θ l Q) {u : E3} {X Y Z : ℝ} (h0 : |u 0| ≤ X * (θ^2/l)) (h1 : |u 1| ≤ Y * θ^2) (h2 : |u 2| ≤ Z * θ) :
    |(A.G u) 0| ≤ (X + 4*B^4*Y + 3*B^3*Z) * (θ^2/l) ∧ |(A.G u) 1| ≤ (X + Y + 2*B^2*Z) * θ^2 ∧ |(A.G u) 2| ≤ (X+Y+Z) * θ := by
  obtain ⟨p, p1, p2, hp⟩ := F.dir
  have B1 := F.B1; have B0 : 0 < B := by linarith
  have l0 : 0 < l := by linarith
  have p0 : 0 < p := by by_contra c; push Not at c; nlinarith
  set E := A.G !₂[1,0,0]; set m := A.G !₂[0,1,0]; set k := A.G !₂[0,0,1]
  have i1 : ⟪E, E⟫_ℝ = 1 := by rw [A.G.inner_map_map, inner3]; simp
  have i2 : ⟪m, m⟫_ℝ = 1 := by rw [A.G.inner_map_map, inner3]; simp
  have i3 : ⟪k, k⟫_ℝ = 1 := by rw [A.G.inner_map_map, inner3]; simp
  have i4 : ⟪E, m⟫_ℝ = 0 := by rw [A.G.inner_map_map, inner3]; simp
  have i5 : ⟪E, k⟫_ℝ = 0 := by rw [A.G.inner_map_map, inner3]; simp
  have i6 : ⟪m, k⟫_ℝ = 0 := by rw [A.G.inner_map_map, inner3]; simp
  have le1 : ∀ v : E3, ⟪v, v⟫_ℝ = 1 → ∀ i, |v i| ≤ 1 := fun v h i => by
    rw [inner3] at h
    rw [abs_le_one_iff_mul_self_le_one]; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> nlinarith [mul_self_nonneg (v 0), mul_self_nonneg (v 1), mul_self_nonneg (v 2)]
  have e : sp θ l Q = p • E := by
    rw [← LQ, F.lp, hp, ← map_smul]; congr 1; ext i; fin_cases i <;> simp [Pl, pt]
  have ip : p⁻¹ ≤ B/l := by rw [inv_le_comm₀ p0 (by positivity), inv_div, div_le_iff₀ B0]; linarith
  have E1 : |E 1| ≤ 2*B^2/l := by
    have : p * E 1 = Q.b + θ^2*Q.Y := by have := congrArg (fun v : E3 => v 1) e; simp [sp] at this; linarith
    have : E 1 = p⁻¹ * (Q.b + θ^2*Q.Y) := by rw [← this]; field_simp
    rw [this, abs_mul, abs_of_pos (inv_pos.2 p0)]
    have : |Q.b + θ^2*Q.Y| ≤ 2*B := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_nonneg (sq_nonneg θ)]
      have : θ^2 * |Q.Y| ≤ 1*B := mul_le_mul (pow_le_one₀ θ0.le θ1) hQ.2.1 (abs_nonneg _) zero_le_one
      linarith [hQ.1]
    calc _ ≤ B/l * (2*B) := by gcongr
      _ = _ := by ring
  have E2' : |E 2| ≤ B^2*(θ/l) := by
    have : p * E 2 = θ*Q.Z := by have := congrArg (fun v : E3 => v 2) e; simp [sp] at this; linarith
    have : E 2 = p⁻¹ * (θ*Q.Z) := by rw [← this]; field_simp
    rw [this, abs_mul, abs_mul, abs_of_pos (inv_pos.2 p0), abs_of_pos θ0]
    calc _ ≤ B/l * (θ*B) := by gcongr; exact hQ.2.2
      _ = _ := by ring
  have m2 : |m 2| ≤ B*θ := F.z1
  obtain ⟨k0, k1, -⟩ := col_x i1 i2 i3 i4 i5 i6
  have i5' : ⟪k, E⟫_ℝ = 0 := by rw [real_inner_comm]; exact i5
  have i6' : ⟪k, m⟫_ℝ = 0 := by rw [real_inner_comm]; exact i6
  obtain ⟨m0, -, -⟩ := col_x i3 i1 i2 i5' i6' i4
  have k0' : |k 0| ≤ 3*B^3*(θ/l) := by
    calc _ ≤ _ := k0
      _ ≤ 2*B^2/l * (B*θ) + B^2*(θ/l) * 1 := by gcongr; exact le1 m i2 1
      _ = (2*B^3 + B^2)*(θ/l) := by ring
      _ ≤ _ := by gcongr; nlinarith [sq_nonneg B]
  have k1' : |k 1| ≤ 2*B^2*θ := by
    calc _ ≤ _ := k1
      _ ≤ B^2*(θ/l)*1 + 1 * (B*θ) := by gcongr; exacts [le1 m i2 0, le1 E i1 0]
      _ ≤ B^2*θ*1 + 1*(B^2*θ) := by gcongr; exacts [div_le_self θ0.le l1, by nlinarith]
      _ = _ := by ring
  have m0' : |m 0| ≤ 4*B^4/l := by
    calc _ ≤ _ := m0
      _ ≤ 2*B^2*θ * (B^2*(θ/l)) + 1 * (2*B^2/l) := by gcongr; exact le1 k i3 2
      _ = (2*B^4*θ^2 + 2*B^2)/l := by ring
      _ ≤ _ := by
        gcongr
        have := pow_le_one₀ (n := 2) θ0.le θ1; have b2 : 1 ≤ B^2 := one_le_pow₀ B1
        nlinarith [mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ 2*B^4)]
  have cmp : ∀ i, (A.G u) i = u 0 * E i + (u 1 * m i + u 2 * k i) := fun i => by rw [G_dec A.G u]; simp [E, m, k]
  exact ⟨abc0 θ0 l0 B0 (cmp 0) h0 h1 h2 (le1 E i1 0) m0' k0', abc1 θ0 l1 B0 (cmp 1) h0 h1 h2 (le1 E i1 1) (le1 m i2 1) k1', abc2 θ0 θ1 l1 (cmp 2) h0 h1 h2 (le1 E i1 2) (le1 m i2 2) (le1 k i3 2)⟩
end Crumple
