import Crumple2.BendM
import Crumple2.Str3
/-! # The rungs of a strip: ends of the bends and plates between them -/
open Real Set Filter Topology MeasureTheory
open scoped InnerProductSpace
noncomputable section
namespace Crumple
open Crumple.Star Casc Vt

lemma gN0 (b : ℝ) : gN b 0 = pl 0 1 := by unfold gN pl; simp
lemma ro_gN' {b : ℝ} (b0 : b ≠ 0) (σ : Bool) (ψ φ : ℝ) : ro b (bsg σ) ψ (gN b φ) = gN b (ψ + bsg σ * φ) := by
  have h : cos (ψ + bsg σ * φ) = cos ψ * cos φ - bsg σ * sin ψ * sin φ ∧ sin (ψ + bsg σ * φ) = sin ψ * cos φ + bsg σ * cos ψ * sin φ := by
    rcases bsg_or σ with q | q <;> rw [q] <;> constructor <;> simp [cos_add, sin_add]
  unfold ro gN; rw [h.1, h.2]; ext <;> simp only <;> field_simp <;> ring
lemma nn2_gN (b φ : ℝ) : Crumple.nn2 (gN b φ) = gN b φ := by unfold Crumple.nn2 gN; ext <;> simp
/-- a direction in a plate -/
def eN (d : ℝ) (N : L5) : L5 := cb 1 (pl 1 0) d N
lemma ro_eN (b s ψ d : ℝ) (N : L5) : ro b s ψ (eN d N) = eN d (ro b s ψ N) := by unfold eN ro cb pl; ext <;> simp only <;> ring
lemma ng_eN (d : ℝ) (N : L5) : ng (eN d N) = eN (-d) (Crumple.nn2 N) := by unfold eN ng Crumple.nn2 cb pl; ext <;> simp only <;> ring

namespace Prof
variable {M φ : ℝ}
lemma psi_bd (hM : 0 < M) (h0 : 0 < φ) (hdd : 0 ≤ dd M φ) (y : ℝ) : |psi M φ y| ≤ 5/4*φ := by
  unfold psi
  rw [abs_mul, abs_of_pos (by positivity)]
  have k : |max 0 (min (2*M) (y - 6*M - dd M φ)) + min 0 (max (-(2*M)) (y + 6*M + dd M φ)) - max (-(6*M)) (min (6*M) y)| ≤ 10*M := by
    have a1 : 0 ≤ max 0 (min (2*M) (y - 6*M - dd M φ)) := le_max_left _ _
    have a2 : max 0 (min (2*M) (y - 6*M - dd M φ)) ≤ 2*M := max_le (by linarith) (min_le_left _ _)
    have b1 : min 0 (max (-(2*M)) (y + 6*M + dd M φ)) ≤ 0 := min_le_left _ _
    have b2 : -(2*M) ≤ min 0 (max (-(2*M)) (y + 6*M + dd M φ)) := le_min (by linarith) (le_max_left _ _)
    have c1 : -(6*M) ≤ max (-(6*M)) (min (6*M) y) := le_max_left _ _
    have c2 : max (-(6*M)) (min (6*M) y) ≤ 6*M := max_le (by linarith) (min_le_left _ _)
    rw [abs_le]; constructor <;> linarith
  calc _ ≤ φ/(8*M) * (10*M) := by gcongr
    _ = _ := by field_simp; norm_num
lemma gx_bd (hM : 0 < M) (h0 : 0 < φ) (hdd : 0 ≤ dd M φ) (y : ℝ) : |gx M φ y - y| ≤ φ^2 * |y| := by
  have := (convex_univ).norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun y => gx M φ y - y) (f' := fun y => cos (psi M φ y) - 1) (C := φ^2) (s := univ)
    (fun x _ => ((gx_deriv x).sub (hasDerivAt_id x)).hasDerivWithinAt) (fun x _ => by
      have p := psi_bd hM h0 hdd x
      have a := one_sub_sq_div_two_le_cos (x := psi M φ x); have a' := cos_le_one (psi M φ x)
      have : psi M φ x^2 ≤ (5/4*φ)^2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) p 2
      rw [Real.norm_eq_abs, abs_le]; constructor <;> nlinarith [sq_nonneg φ]) (mem_univ 0) (mem_univ y)
  simpa [gx_zero] using this
lemma gz_bd (hM : 0 < M) (h0 : 0 < φ) (h1 : φ < π) (hdd : 0 ≤ dd M φ) (y : ℝ) : |gz M φ y| ≤ 5/4*φ * |y - WW M φ| + φ * WW M φ := by
  have := (convex_univ).norm_image_sub_le_of_norm_hasDerivWithin_le (f := gz M φ) (f' := fun y => sin (psi M φ y)) (C := 5/4*φ) (s := univ)
    (fun x _ => (gz_deriv x).hasDerivWithinAt) (fun x _ => by rw [Real.norm_eq_abs]; exact abs_sin_le_abs.trans (psi_bd hM h0 hdd x)) (mem_univ (WW M φ)) (mem_univ y)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, gz_far hM h0 h1 le_rfl] at this
  have W0 : 0 ≤ WW M φ := by unfold WW; linarith
  have s0 : 0 ≤ sin (φ/2) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have s1 : sin (φ/2) ≤ φ/2 := sin_le (by linarith)
  have := abs_le.1 this
  rw [abs_le]; constructor <;> nlinarith [mul_nonneg s0 W0, mul_le_mul_of_nonneg_right s1 W0]
end Prof
open Prof
/-- point of the profile on the line of the left ends -/
def pf (M φ b y : ℝ) : L5 := ⟨1/8, y, 0, (Prof.gx M φ y - y)/b^2, Prof.gz M φ y/b⟩
lemma pf_step {M φ b α y y' : ℝ} (b0 : b ≠ 0) (h : y ≤ y') (hα : ∀ x ∈ Icc y y', Prof.psi M φ x = α) (D : L5) : pf M φ b y' = pp (pf M φ b y) 0 D (y'-y) (gN b α) := by
  have e1 := eq_of_deriv (a := y) (b := y') (fun x _ => gx_deriv (M := M) (φ := φ) x) (g := fun y => y * cos α)
      (fun x hx => by rw [hα x hx]; simpa using (hasDerivAt_id x).mul_const (cos α)) (y := y') ⟨h, le_rfl⟩
  have e2 := eq_of_deriv (a := y) (b := y') (fun x _ => gz_deriv (M := M) (φ := φ) x) (g := fun y => y * sin α)
      (fun x hx => by rw [hα x hx]; simpa using (hasDerivAt_id x).mul_const (sin α)) (y := y') ⟨h, le_rfl⟩
  unfold pf pp gN; ext <;> simp only
  · ring
  · ring
  · ring
  · field_simp; linarith
  · field_simp; linarith
end Crumple
