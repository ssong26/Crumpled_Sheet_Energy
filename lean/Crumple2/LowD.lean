import Crumple2.LowC
/-! # The list of the lower half of a bend: triangles, bounds -/
open Real Set Filter Topology MeasureTheory
noncomputable section
namespace Crumple.Casc
open Crumple Crumple.Star Vt

def gN (b ψ : ℝ) : L5 := ⟨0, 1, 0, (cos ψ - 1)/b^2, sin ψ/b⟩
section
variable {b : ℝ} (b0 : 0 < b) (b1 : b ≤ 1/10)
include b0 b1
lemma ρ_sin : ρr b * sin (b/2) = b/2 := by
  unfold ρr rv; have : 0 < sin (b/2) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [pi_gt_three])
  field_simp
lemma cN_gr (a n : ℝ) : cN (gr b (ρr b) a n) (gr b (ρr b) a (n+1)) = gN b ((n+1/2)*b) := by
  have h := ρ_sin b0 b1
  have e1 : n*b = (n+1/2)*b - b/2 := by ring
  have e2 : (n+1)*b = (n+1/2)*b + b/2 := by ring
  unfold cN gr gN; ext <;> simp only
  · rw [sub_self, zero_div]
  · rw [e1, e2, sin_sub, sin_add, add_sub_cancel_left, div_one]; generalize (n+1/2)*b = ψ
    rw [show ∀ S C r t : ℝ, (r*(S*C + cos ψ*t) - (ψ+b/2))/b^3 - (r*(S*C - cos ψ*t) - (ψ-b/2))/b^3 = (2*cos ψ*(r*t) - b)/b^3 from fun _ _ _ _ => by ring, h]; field_simp
  · rw [e1, e2, cos_sub, cos_add, add_sub_cancel_left, div_one]; generalize (n+1/2)*b = ψ
    rw [show ∀ S C r t : ℝ, (1 - r*(S*C - sin ψ*t))/b^2 - (1 - r*(S*C + sin ψ*t))/b^2 = (2*sin ψ*(r*t))/b^2 from fun _ _ _ _ => by ring, h]; field_simp
lemma NN_gr (ν a a' n : ℝ) : NN (b^2) ν (gr b (ρr b) a n) (gr b (ρr b) a' (n+1)) = 0 := by
  have h := cN_gr b0 b1 a n
  have hY : (gr b (ρr b) a (n+1)).Y - (gr b (ρr b) a n).Y = (cos ((n+1/2)*b) - 1)/b^2 := by
    have := congrArg L5.Y h; unfold cN gN at this; simp only [show (gr b (ρr b) a (n+1)).b - (gr b (ρr b) a n).b = 1 by simp [gr], div_one] at this; exact this
  have hZ : (gr b (ρr b) a (n+1)).Z - (gr b (ρr b) a n).Z = sin ((n+1/2)*b)/b := by
    have := congrArg L5.Z h; unfold cN gN at this; simp only [show (gr b (ρr b) a (n+1)).b - (gr b (ρr b) a n).b = 1 by simp [gr], div_one] at this; exact this
  have e : NN (b^2) ν (gr b (ρr b) a n) (gr b (ρr b) a' (n+1)) = 2 * ((gr b (ρr b) a (n+1)).Y - (gr b (ρr b) a n).Y) + ((gr b (ρr b) a (n+1)).Z - (gr b (ρr b) a n).Z)^2 +
      b^2 * ((gr b (ρr b) a (n+1)).Y - (gr b (ρr b) a n).Y)^2 := by unfold NN gr; ring
  rw [e, hY, hZ]; generalize (n+1/2)*b = ψ; field_simp; linear_combination sin_sq_add_cos_sq ψ
omit b0 b1 in
lemma NN_gr0 (ν r a a' n : ℝ) : NN (b^2) ν (gr b r a n) (gr b r a' n) = 0 := by unfold NN gr; ring
omit b1 in
lemma gN_B {k : ℝ} (k0 : 0 ≤ k) : Lb (1+k^2) 1 1 0 (gN b (k*b)) := by
  have a := one_sub_sq_div_two_le_cos (x := k*b); have a' := cos_le_one (k*b)
  have s : |sin (k*b)| ≤ k*b := by have := abs_sin_le_abs (x := k*b); rwa [abs_of_nonneg (mul_nonneg k0 b0.le : 0 ≤ k*b)] at this
  unfold Lb Ob gN; simp only [pow_one, one_pow, mul_one, pow_zero, abs_zero, abs_one]
  refine ⟨by positivity, by nlinarith [sq_nonneg k], by positivity, ?_, ?_⟩
  · rw [abs_div, abs_of_pos (by positivity : 0 < b^2), div_le_iff₀ (by positivity), abs_le]; constructor <;> nlinarith [sq_nonneg (k*b), sq_nonneg b]
  · rw [abs_div, abs_of_pos b0, div_le_iff₀ b0]; nlinarith [sq_nonneg (k-1), sq_nonneg k]
lemma sin_low {x : ℝ} (x0 : 0 < x) (x1 : x ≤ 1) : x * (1 - x^2/4) ≤ sin x := by have := sin_gt_sub_cube x0; nlinarith [pow_pos x0 3]
/-- fold between two neighbouring strips of the cylinder -/
lemma et_gN (ψ ν : ℝ) : 1/2 ≤ et (b^2) ν (gN b (ψ+b)) (gN b ψ) := by
  have s := sin_low b0 b1 (x := b/2) (by linarith) (by linarith)
  have e : et (b^2) ν (gN b (ψ+b)) (gN b ψ) = (2 - 2*cos b)/b^2 := by
    unfold et gN; rw [cos_add, sin_add]; simp only; field_simp
    linear_combination (sin b^2 + (1-cos b)^2) * sin_sq_add_cos_sq ψ + sin_sq_add_cos_sq b
  rw [e, show 2 - 2*cos b = 4 * sin (b/2)^2 by rw [show b = 2*(b/2) by ring, cos_two_mul, cos_sq']; ring_nf, le_div_iff₀ (by positivity)]
  have : b/2*(9/10) ≤ sin (b/2) := by refine le_trans ?_ s; gcongr; nlinarith
  nlinarith [mul_self_le_mul_self (by positivity) this]
end
variable {c b l : ℝ} {S : Cas b (b^2/l^2)}
/-- the list of rungs -/
def lqa (S : Cas b (b^2/l^2)) : ℕ → Option (ℝ × ℝ)
  | 1 => some ((S.V (Rt 2)).a - 1/8, ((S.V (Lf 2)).b - (S.V (Lf 1)).b) + ((S.V (Rt 2)).a - 1/8) * ((cD (S.V (Lf 2)) (S.V (Rt 2))).b - (cD (S.V (Lf 1)) (S.V (Rt 1))).b))
  | 5 => some ((S.V (Rt 6)).a - 1/8, ((S.V (Lf 6)).b - (S.V (Lf 5)).b) + ((S.V (Rt 6)).a - 1/8) * ((cD (S.V (Lf 6)) (S.V (Rt 6))).b - (cD (S.V (Lf 5)) (S.V (Rt 5))).b))
  | _+6 => some (15/64, 1/2)
  | _ => none
def lqb (S : Cas b (b^2/l^2)) : ℕ → Option (ℝ × ℝ)
  | 4 => some ((S.V (Rt 3)).a - 1/8, ((S.V (Lf 4)).b - (S.V (Lf 3)).b) + ((S.V (Rt 3)).a - 1/8) * ((cD (S.V (Lf 4)) (S.V (Rt 4))).b - (cD (S.V (Lf 3)) (S.V (Rt 3))).b))
  | _+7 => some (15/64, 1/2)
  | _ => none
def lowL (S : Cas b (b^2/l^2)) : RL := ofUW (fun i => S.V (Lf i)) (fun i => S.V (Rt i)) (fun i => i ≠ 0) (lqa S) (lqb S)
namespace LowS
variable (L : LowS b l S)
include L
lemma near_lt {i : ℕ} (hi : i ≤ 6) : |(S.V (Lf i)).b - (Ul i).b| ≤ 1/1000 := (L.U i hi).2.1
lemma q4 (i : ℕ) : Q4 (b^2) (b^2/l^2) (S.V (Lf i)) (S.V (Rt i)) (S.V (Lf (i+1))) (S.V (Rt (i+1))) := by
  have aU : ∀ i, (S.V (Lf i)).a = 1/8 := fun i => by
    rcases Nat.lt_or_ge i 6 with h | h
    · exact L.Ua i (by omega)
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' h; rw [L.gU]; rfl
  have aW : ∀ i, 1/8 < (S.V (Rt i)).a := fun i => by
    rcases Nat.lt_or_ge i 6 with h | h
    · have := abs_le.1 (L.W i (by omega))
      interval_cases i <;> simp only [Wl] at this <;> linarith [this.1]
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' h
      obtain ⟨x, h1, h2⟩ := L.gW
      show 1/8 < (S.V (B 1 (j+1))).a; rw [h2]; show 1/8 < x; have := abs_le.1 h1; simp only [Wl] at this; linarith [this.1]
  have gp : ∀ i, 0 < (S.V (Lf (i+1))).b - (S.V (Lf i)).b := fun i => by
    rcases Nat.lt_or_ge i 6 with h | h
    · have a := abs_le.1 (L.near_lt (i := i) (by omega)); have a' := abs_le.1 (L.near_lt (i := i+1) (by omega))
      interval_cases i <;> simp only [Ul] at a a' <;> linarith [a.1, a.2, a'.1, a'.2]
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' h
      rw [L.gU j, show j+6+1 = (j+1)+6 by ring, L.gU (j+1)]; simp only [gr]; push_cast; linarith
  have hnn : S.ok (Lf i) (Rt i) ∧ S.ok (Lf i) (Lf (i+1)) ∧ S.ok (Lf i) (Rt (i+1)) ∧ S.ok (Rt i) (Lf (i+1)) ∧ S.ok (Rt i) (Rt (i+1)) ∧ S.ok (Lf (i+1)) (Rt (i+1)) := by
    rcases Nat.lt_or_ge i 6 with h | h
    · interval_cases i
      · exact ⟨S.k0 0 1, S.k1 0 0, S.k1 0 1, S.k1 1 0, S.k1 1 1, S.k2 0 1⟩
      · exact ⟨S.k2 0 1, S.PP', S.PnC 0, L.q1, S.PC 0, S.P'C1⟩
      · exact ⟨S.P'C1, S.P'C0, S.P'C1, S.ok_symm _ _ (S.CnC 0), S.ok_refl _, S.CnC 0⟩
      · exact ⟨S.CnC 0, S.CC', S.CnA 0, S.ok_symm _ _ (S.c2C 0), S.CA 0, S.c2A 0⟩
      · exact ⟨S.c2A 0, S.c2a2 0, S.c2A 0, S.ok_symm _ _ (S.a2A 0), S.ok_refl _, S.a2A 0⟩
      · exact ⟨S.a2A 0, S.A''A', S.a2B 0, S.ok_symm _ _ (S.A'A0 0 0), S.AB1 0 0, S.A'B 0 0⟩
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' h
      obtain ⟨x, -, hx⟩ := L.gW
      have w : ∀ j : ℕ, S.V (Rt (j+6)) = gr b (ρr b) x (j+1) := fun j => (hx (j+1)).trans (by push_cast; rfl)
      unfold Cas.ok; rw [show j+6+1 = (j+1)+6 by ring, w, w, L.gU, L.gU]; push_cast
      exact ⟨NN_gr0 _ _ _ _ _, NN_gr L.b0 L.b1 _ _ _ _, NN_gr L.b0 L.b1 _ _ _ _, NN_gr L.b0 L.b1 _ _ _ _, NN_gr L.b0 L.b1 _ _ _ _, NN_gr0 _ _ _ _ _⟩
  exact ⟨(aU i).trans (aU _).symm, by rw [aU]; linarith [aW i], by rw [aU]; linarith [aW (i+1)], gp i, hnn.1, hnn.2.1, hnn.2.2.1, hnn.2.2.2.1, hnn.2.2.2.2.1, hnn.2.2.2.2.2⟩
/-- triangles -/
lemma tri {M : ℕ} (hM : 2 ≤ M) {u v w : Vt} (f : Tr u v w) (o1 : S.ok u v) (o2 : S.ok v w) (o3 : S.ok w u) (h1 : (S.V u).b ≤ 2*M-1) (h2 : (S.V v).b ≤ 2*M-1) (h3 : (S.V w).b ≤ 2*M-1) :
    S.TB M (ph l (S.V u)) (ph l (S.V v)) (ph l (S.V w)) := .inl ⟨u, v, w, f, ⟨o1, o2, o3⟩, ⟨h1, h2, h3⟩, rfl, rfl, rfl⟩
end LowS
/-- `W⁺` seen from `U` -/
lemma pp_up {μ ν : ℝ} (hμ : 0 < μ) (hν : 0 < ν) {U W U' W' : L5} (H : Q4 μ ν U W U' W') :
    pp U (W'.a-U'.a) (cD U W) ((U'.b-U.b) + (W'.a-U'.a) * ((cD U' W').b - (cD U W).b)) (cN U U') = W' := by
  have e := H.link hμ hν
  have h1 := pp_W H.p'.ne' (cN U U'); have h2 := pp_U H.g.ne' H.aU (cD U W)
  calc _ = pp (pp U 0 (cD U W) (U'.b-U.b) (cN U U')) (W'.a-U'.a) (cb 1 (cD U W) ((cD U' W').b - (cD U W).b) (cN U U')) 0 (cN U U') := by
        unfold pp cb; ext <;> simp only <;> ring
    _ = W' := by rw [← e, h2, h1]
/-- `W` seen from `U⁺` -/
lemma pp_dn {μ ν : ℝ} (hμ : 0 < μ) (hν : 0 < ν) {U W U' W' : L5} (H : Q4 μ ν U W U' W') :
    pp U' (W.a-U.a) (cD U' W') (-((U'.b-U.b) + (W.a-U.a) * ((cD U' W').b - (cD U W).b))) (cN U U') = W := by
  have e := H.link hμ hν
  have h1 := pp_W H.p.ne' (cN U U'); have h2 := pp_U H.g.ne' H.aU (cD U W)
  rw [e]
  calc _ = pp (pp U' 0 (cD U W) (-(U'.b-U.b)) (cN U U')) (W.a-U.a) (cD U W) 0 (cN U U') := by
        unfold pp cb; ext <;> simp only [show (cD U W).a = 1 from rfl, show (cD U W).b = (cD U W).b from rfl, show (cN U U').b = 1 from rfl] <;> ring
    _ = pp U (W.a-U.a) (cD U W) 0 (cN U U') := by
        have k : ∀ (D N : L5) (g : ℝ), pp (pp U 0 D g N) 0 D (-g) N = U := fun D N g => by unfold pp; ext <;> simp only <;> ring
        have := k (cD U W) (cN U U') (U'.b-U.b); rw [h2] at this; rw [this]
    _ = W := h1
end Crumple.Casc
