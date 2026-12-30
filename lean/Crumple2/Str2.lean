import Crumple2.Str1
/-! # Three bends in a row -/
open Real Set Filter Topology MeasureTheory
open scoped InnerProductSpace
noncomputable section
namespace Crumple
open Casc Prof

lemma nsq3 (v : E3) : ‖v‖^2 = v 0 ^2 + v 1 ^2 + v 2 ^2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp only [Real.norm_eq_abs, sq_abs]
lemma nsq2 (v : E2) : ‖v‖^2 = v 0 ^2 + v 1 ^2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp only [Real.norm_eq_abs, sq_abs]
/-- the cylinder over the profile -/
def PF (M φ : ℝ) (x : E2) : E3 := !₂[x 0, gx M φ (x 1), gz M φ (x 1)]
lemma PF_lip (M φ : ℝ) (x y : E2) : ‖PF M φ x - PF M φ y‖ ≤ ‖x - y‖ := by
  have key : ∀ a b : ℝ, ‖(!₂[gx M φ a, gz M φ a] : E2) - !₂[gx M φ b, gz M φ b]‖ ≤ ‖a - b‖ := fun a b => by
    set u : E2 := (!₂[gx M φ a, gz M φ a] : E2) - !₂[gx M φ b, gz M φ b] with hu
    have d : ∀ t : ℝ, HasDerivAt (fun t => u 0 * gx M φ t + u 1 * gz M φ t) (u 0 * cos (Prof.psi M φ t) + u 1 * sin (Prof.psi M φ t)) t := fun t =>
      ((gx_deriv t).const_mul _).add ((gz_deriv t).const_mul _)
    have := (convex_univ (𝕜 := ℝ) (E := ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le (C := ‖u‖) (fun t _ => (d t).hasDerivWithinAt) (fun t _ => by
      rw [Real.norm_eq_abs]
      refine abs_le_of_sq_le_sq ?_ (norm_nonneg _)
      rw [nsq2]; nlinarith [sq_nonneg (u 0 * sin (Prof.psi M φ t) - u 1 * cos (Prof.psi M φ t)), sin_sq_add_cos_sq (Prof.psi M φ t)]) (mem_univ b) (mem_univ a)
    have e : u 0 * gx M φ a + u 1 * gz M φ a - (u 0 * gx M φ b + u 1 * gz M φ b) = ‖u‖^2 := by
      rw [nsq2]; simp [hu]; ring
    rw [e, Real.norm_eq_abs, abs_of_nonneg (by positivity), sq] at this
    rcases (norm_nonneg u).eq_or_lt with h | h
    · rw [← h]; exact norm_nonneg _
    · exact le_of_mul_le_mul_left this h
  have k := pow_le_pow_left₀ (norm_nonneg _) (key (x 1) (y 1)) 2
  rw [nsq2, Real.norm_eq_abs, sq_abs] at k
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [nsq3, nsq2]
  simp only [PF, PiLp.sub_apply] at k ⊢
  simp at k ⊢; linarith

namespace Casc.Cas
variable {c b l : ℝ} {S : Cas b (b^2/l^2)}
/-- the boundary line of the lower plate -/
lemma Φ_low (D : BD c b l S) {z : E2} (hz : z ∈ S.dom) (h : z 1 = -3) : S.Φ z = !₂[l * z 0, -3, 0] := by
  have hF : ∀ j, S.p (Vt.F j) = pt (S.xF j) (-3) := fun j => by unfold p; rw [S.hF]; rfl
  obtain ⟨⟨j, m, i⟩, hi⟩ := mem_iUnion.1 (S.dom_eq ▸ hz)
  have hm : m = 0 := by
    rcases m with _ | m
    · rfl
    · exfalso
      have := ((S.st_mem j (m+1) i i.2 z).1 hi).2.2.1
      rw [h] at this; unfold lo at this; have : (0:ℝ) ≤ (2*(m+1:ℕ))/2^(j+1) := by positivity
      linarith
  subst hm
  have ha : (S.st j 0 i).a = (Vt.F j, Vt.F (j+1)) := by
    clear hi; obtain ⟨i, hi⟩ := i; have : i < 6 := hi
    interval_cases i
    exacts [S.w1a j, S.w2a j, rfl, rfl, rfl, rfl]
  have he : eh S.p (Vt.F j, Vt.F (j+1)) (z 0) = -3 := Win.eh_const (by rw [hF]; rfl) (by rw [hF]; rfl) _
  rw [S.Φ_crease ⟨j, 0, i⟩ (c := (Vt.F j, Vt.F (j+1))) (by rw [← ha]; exact List.mem_cons_self) hi (by rw [he, h])]
  have h0 : S.xF (j+1) - S.xF j ≠ 0 := (sub_pos.2 (S.xFm j)).ne'
  simp only [S.hF, sp_pl, es, hF]
  ext k; fin_cases k <;> simp [pt] <;> field_simp <;> ring
lemma dom_of (D : BD c b l S) {z : E2} (h0 : 1/8 ≤ z 0) (h1 : -3 ≤ z 1) (h2 : z 0 < 69/32) : z ∈ S.dom := by
  obtain ⟨s, hV⟩ := D.hV
  obtain ⟨j, hj⟩ := (((S.xA_lim hV).comp (tendsto_add_atTop_nat 1)).eventually (lt_mem_nhds h2)).exists
  exact ⟨⟨by rw [D.x0]; exact h0, j+1, (hj.trans (S.o5 j)).le⟩, h1⟩
lemma KB_plate (D : BD c b l S) {N : ℕ} {x : E2} (h0 : l/8 ≤ x 0) (h1 : x 1 = -3) : S.KB N x = !₂[x 0, -3, 0] := by
  have l0 : 0 < l := by linarith [D.l1]
  have N0 : (0:ℝ) ≤ N := by positivity
  have g : 1/8 ≤ x 0 / l := by rw [le_div_iff₀ l0]; linarith
  unfold KB bend mext
  show (if x 1 ≤ N then S.Ψ (pt (x 0/l) (x 1)) else _) = _
  rw [ite_eq_left (by linarith), h1]; unfold Ψ
  split_ifs with h
  · rw [S.Φ_low D (S.dom_of D g (le_refl (-3:ℝ)) h) rfl]
    show !₂[l * (x 0/l), -3, 0] = _; rw [mul_div_cancel₀ _ l0.ne']
  · show !₂[l * (x 0/l), (arc b (-3)).1, (arc b (-3)).2] = _
    rw [mul_div_cancel₀ _ l0.ne']; unfold arc; rw [ite_eq_left (by norm_num)]
lemma refl_calc (b0 : b ≠ 0) (N x y : ℝ) (h : 2*N < y) : rflS (nrm (b*N)) (sin (b*N)/b) !₂[x, 2*N - y, 0] = !₂[x, (cvB N b y).1, (cvB N b y).2] := by
  unfold cvB; rw [ite_eq_right (not_le.2 h)]
  unfold rflS; rw [nrm_inner]
  have e1 : sin (2*N*b) = 2 * sin (b*N) * cos (b*N) := by rw [← sin_two_mul]; congr 1; ring
  have e2 : cos (2*N*b) = 2 * cos (b*N)^2 - 1 := by rw [← cos_two_mul]; congr 1; ring
  have q := sin_sq_add_cos_sq (b*N)
  rw [e1, e2]
  ext i; fin_cases i
  · simp [nrm]
  · simp [nrm]; field_simp; ring
  · simp [nrm]; field_simp; linear_combination 2 * q
lemma KB_plate' (D : BD c b l S) {N : ℕ} (hN : 0 < N) {x : E2} (h0 : l/8 ≤ x 0) (h1 : x 1 = 2*N+3) :
    S.KB N x = !₂[x 0, (cvB N b (x 1)).1, (cvB N b (x 1)).2] := by
  have e := S.KB_sym D hN (z := rflP N x) h0
  rw [rflP_rflP, S.KB_plate D (x := rflP N x) h0 (by show 2*(N:ℝ) - x 1 = -3; rw [h1]; ring)] at e
  rw [e, ← refl_calc D.b0.ne' N (x 0) (x 1) (by rw [h1]; linarith), h1]; congr 2; ring_nf; rfl
/-- the bend does not stretch -/
lemma KB_lip (D : BD c b l S) {N : ℕ} (hN : 0 < N) {x y : E2} (hx : l/8 ≤ x 0) (hx1 : -3 ≤ x 1) (hx2 : x 1 ≤ 2*N+3) (hy : l/8 ≤ y 0) (hy1 : -3 ≤ y 1) (hy2 : y 1 ≤ 2*N+3) :
    ‖S.KB N x - S.KB N y‖ ≤ ‖x - y‖ := by
  have l0 : 0 < l := by linarith [D.l1]
  obtain ⟨s, hV⟩ := D.hV
  have g : ∀ z : E2, l/8 ≤ z 0 → S.xA' 0 ≤ z 0 / l := fun z h => by rw [D.x0, le_div_iff₀ l0]; linarith
  have := S.bend_lip hV D.pl D.b0 l0 hN (x := pt (y 0/l) (y 1)) (y := pt (x 0/l) (x 1)) (g y hy) hy1 hy2 (g x hx) hx1 hx2
  refine this.trans (le_of_eq ?_)
  congr 1; ext i; fin_cases i
  · simp [Dl_apply, pt]; field_simp
  · simp [Dl_apply, pt]
end Casc.Cas
end Crumple
