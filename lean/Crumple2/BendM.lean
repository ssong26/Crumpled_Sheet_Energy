import Crumple2.BendL
/-! # The rungs of a whole bend: gluing of the halves -/
open Real Set Filter Topology MeasureTheory
open scoped InnerProductSpace
noncomputable section
namespace Crumple.Casc
open Crumple Crumple.Star Vt
variable {c b l : ℝ} {S : Cas b (b^2/l^2)}
lemma ro_gN {b : ℝ} (b0 : b ≠ 0) (ψ φ : ℝ) : ro b (-1) ψ (Crumple.nn2 (gN b φ)) = gN b (ψ - φ) := by
  unfold ro Crumple.nn2 gN; ext <;> simp only
  · simp
  · simp
  · rw [cos_sub]; field_simp; ring
  · rw [sin_sub]; field_simp; ring
lemma ro_gr {b : ℝ} (b0 : b ≠ 0) (r a M n : ℝ) : tr (2*M) ((sin (2*M*b)/b - 2*M)/b^2) ((1-cos (2*M*b))/b^2) (ro b (-1) (2*M*b) (ng (gr b r a n))) = gr b r a (2*M-n) := by
  have e : (2*M-n)*b = 2*M*b - n*b := by ring
  unfold tr ro ng gr; ext <;> simp only
  · ring
  · rw [e, sin_sub]; field_simp; ring
  · rw [e, cos_sub]; field_simp; ring
lemma ro_e {b : ℝ} (ψ : ℝ) : ro b (-1) ψ (ng (pl 1 0)) = pl 1 0 := by unfold ro ng pl; simp
def benL (S : Cas b (b^2/l^2)) (M : ℕ) : RL := RL.gl (2*M+5) (lowL S) (upL S M)
lemma Bl_Bu (M : ℕ) : Bl M ≤ Bu M := by
  have := Bl_50 M; have : 0 ≤ Bq M := by unfold Bq; positivity
  unfold Bu; nlinarith [mul_nonneg (by linarith : 0 ≤ Bl M) this, mul_nonneg (by linarith : 0 ≤ Bl M) (sq_nonneg (Bq M))]
theorem ben_ok (D : BD c b l S) (L : LowS b l S) {M : ℕ} (hM : 2 ≤ M) : (benL S M).ok (Bu M) b l (S.KB M) (S.TB M) (2*M+11) := by
  have b0 := L.b0.ne'
  obtain ⟨j, rfl⟩ : ∃ j, M = j+2 := ⟨M-2, by omega⟩
  have e : 2*(j+2)+5-1 = (2*j+2)+6 := by omega
  have e' : 2*(j+2)+5 = (2*j+2)+6+1 := by omega
  have H1 := (low_ok D L hM).mono (Bl_Bu _)
  have H2 := up_ok D L hM
  have N0 : ∀ i, (lowL S).N (i+1) = cN (S.V (Lf i)) (S.V (Lf (i+1))) := fun _ => rfl
  have := RL.gl_ok H1 H2 (by omega) (by omega) ?_ ?_ ?_ ?_ ?_ ?_
  · exact this
  · rw [e]; show S.V (Lf (2*j+2+6)) = tr _ _ _ (ro _ _ _ (ng (S.V (Lf 6))))
    rw [L.U6, L.gU, ro_gr b0]; congr 1; push_cast; ring
  · rw [e]; show cD (S.V (Lf (2*j+2+6))) (S.V (Rt (2*j+2+6))) = ro _ _ _ (ng (cD (S.V (Lf (0+6))) (S.V (Rt (0+6)))))
    rw [L.gD, L.gD, ro_e]
  · rw [e, show 2*j+2+6 = (2*j+1+6)+1 by ring, N0, L.gNN]
    show _ = ro _ _ _ (Crumple.nn2 (cN (S.V (Lf (0+6))) (S.V (Lf (0+6+1)))))
    rw [L.gNN, ro_gN b0]; congr 1; push_cast; ring
  · rw [e', N0, L.gNN]
    show _ = ro _ _ _ (Crumple.nn2 (cN (S.V (Lf 5)) (S.V (Lf 6))))
    rw [L.N6 D.l1, ro_gN b0]; congr 1; push_cast; ring
  · rw [e]; obtain ⟨x, -, hx⟩ := L.gW
    show (S.V (B 1 (2*j+2+1))).a - (S.V (Lf (2*j+2+6))).a = (S.V (B 1 1)).a - (S.V (Lf 6)).a
    rw [hx, hx, L.gU, L.U6]; rfl
  · rw [e]; show ((2*j+2+6 ≠ 0) = (6 ≠ 0)); simp
end Crumple.Casc
