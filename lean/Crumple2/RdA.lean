import Crumple2.Rd
/-! # Reversal, rigid motion, gluing of lists of rungs -/
open Real Set Filter Topology MeasureTheory
noncomputable section
namespace Crumple
open Casc Crumple.Star
namespace RD
variable {B b l : ℝ} {K : E2 → E3} {T : E2 → E2 → E2 → Prop} {n : ℕ} {U D N : ℕ → L5} {w g m : ℕ → ℝ} {r : ℕ → Prop} {qa qb : ℕ → Option (ℝ × ℝ)}

theorem rev (H : RD B b l K T n U D N w g m r qa qb) {K' : E2 → E3} {T' : E2 → E2 → E2 → Prop} (hK : ∀ x, K' (r2 x) = r3 (K x))
    (hT : ∀ x y z, T x y z → T' (r2 z) (r2 y) (r2 x)) (hr : ∀ x y z, T' x y z → T' y z x) :
    RD B b l K' T' n (fun i => ng (U (n-1-i))) (fun i => ng (D (n-1-i))) (fun i => nn2 (N (n-i))) (fun i => w (n-1-i)) (fun i => g (n-2-i)) (fun i => m (n-2-i))
      (fun i => r (n-1-i)) (fun i => qb (n-1-i)) (fun i => qa (n-1-i)) := by
  have e1 : ∀ i < n, n - (i+1) = n-1-i := fun i h => by omega
  have e2 : ∀ i < n, n - i = (n-1-i)+1 := fun i h => by omega
  have e3 : ∀ i, i+1 < n → n-1-i = (n-2-i)+1 := fun i h => by omega
  have e4 : ∀ i, i+1 < n → n-1-(i+1) = n-2-i := fun i h => by omega
  have back : ∀ j, j+1 < n → ∀ t : ℝ, pp (U (j+1)) 0 (D (j+1)) (-(t * g j)) (N (j+1)) = pp (U j) 0 (D j) ((1-t) * g j) (N (j+1)) := fun j h t => by
    rw [H.nU j h]; unfold pp; ext <;> simp only <;> ring
  exact
  { B2 := H.B2
    Ua := fun i h => H.Ua _ (by omega)
    UB := fun i h => (H.UB _ (by omega)).ng
    Da := fun i h => H.Da _ (by omega)
    DB := fun i h => (H.DB _ (by omega)).ng
    Na := fun i h => by show -(N _).a = 0; rw [H.Na _ (by omega), neg_zero]
    Nb := fun i h => H.Nb _ (by omega)
    NB := fun i h => (H.NB _ (by omega)).nn2
    qD := fun i h => by rw [bf_ng]; exact H.qD _ (by omega)
    qN := fun i h => by rw [bf_nn2]; exact H.qN _ (by omega)
    DN := fun i h => by beta_reduce; rw [bf_ng2, e2 i h, H.DN' _ (by omega), neg_zero]
    DN' := fun i h => by beta_reduce; rw [bf_ng2, e1 i h, H.DN _ (by omega), neg_zero]
    f1 := fun i h k => by beta_reduce; rw [et_nn2, e1 i h, e2 i h]; exact H.f1 _ (by omega) k
    f0 := fun i h k => by beta_reduce; rw [e1 i h, e2 i h, H.f0 _ (by omega) k]
    f2 := fun i h => by
      beta_reduce; rw [et_nn2, e1 i h, e2 i h]; have := H.f2 (n-1-i) (by omega)
      simpa only [ng, neg_sq] using this
    w0 := fun i h => H.w0 _ (by omega)
    wB := fun i h => H.wB _ (by omega)
    gB := fun i h => H.gB _ (by omega)
    mB := fun i h => H.mB _ (by omega)
    win := fun i h => H.win _ (by omega)
    nU := fun i h => by
      beta_reduce; rw [pp_ng, e1 i (by omega), e4 i h, e3 i h]; congr 1
      have := back (n-2-i) (by omega) 1; rw [one_mul, sub_self, zero_mul] at this
      rw [this]; unfold pp; ext <;> simp only <;> ring
    nD := fun i h => by
      beta_reduce; rw [e1 i (by omega), e4 i h, e3 i h, H.nD _ (by omega)]; unfold ng nn2 cb; ext <;> simp only <;> ring
    kU := fun i h => by beta_reduce; rw [ph_ng, sp_ng, hK, H.kU _ (by omega)]
    kS := fun i h t ht => by
      beta_reduce; rw [pp_ng, e1 i (by omega), e3 i h, back _ (by omega), ph_ng, sp_ng, hK, H.kS _ (by omega) _ ⟨by linarith [ht.2], by linarith [ht.1]⟩]
    ta0 := fun i h k q => by
      beta_reduce; rw [pp_ng, ph_ng, ph_ng, ph_ng, neg_zero, e4 i h]
      have := H.tb0 (n-2-i) (by omega) (by rw [← e3 i h]; exact k) (by rw [← e3 i h]; exact q)
      have := hr _ _ _ (hr _ _ _ (hT _ _ _ this))
      rw [e3 i h, pp_0 _ _ _ _ (N (n-2-i+1))]; exact this
    ta1 := fun i h k s h' q => by
      obtain ⟨a, t1, t2⟩ := H.tb1 (n-2-i) (by omega) (by rw [← e3 i h]; exact k) s h' (by rw [← e3 i h]; exact q)
      refine ⟨a, ?_, ?_⟩
      · beta_reduce; rw [pp_ng, pp_ng, ph_ng, ph_ng, ph_ng, neg_zero, e1 i (by omega), e3 i h, pp_0 _ _ _ _ (N (n-2-i+1))]
        exact hr _ _ _ (hr _ _ _ (hT _ _ _ t2))
      · beta_reduce; rw [pp_ng, ph_ng, ph_ng, ph_ng, e1 i (by omega), e4 i h, e3 i h]
        exact hr _ _ _ (hr _ _ _ (hT _ _ _ t1))
    tb0 := fun i h k q => by
      beta_reduce at k q ⊢; rw [e4 i h] at k q ⊢
      rw [pp_ng, ph_ng, ph_ng, ph_ng, neg_zero]
      have := H.ta0 (n-2-i) (by omega) k q
      have := hr _ _ _ (hr _ _ _ (hT _ _ _ this))
      rw [e3 i h, pp_0 _ _ _ _ (N (n-2-i))]; exact this
    tb1 := fun i h k s h' q => by
      beta_reduce at k q ⊢; rw [e4 i h] at k q ⊢
      obtain ⟨a, t1, t2⟩ := H.ta1 (n-2-i) (by omega) k s h' q
      refine ⟨a, ?_, ?_⟩
      · rw [pp_ng, ph_ng, ph_ng, ph_ng, neg_neg, e1 i (by omega), e3 i h]
        exact hr _ _ _ (hr _ _ _ (hT _ _ _ t2))
      · rw [pp_ng, pp_ng, ph_ng, ph_ng, ph_ng, neg_neg, neg_zero, e1 i (by omega), e3 i h, pp_0 _ _ _ _ (N (n-2-i))]
        exact hr _ _ _ (hr _ _ _ (hT _ _ _ t1)) }
end RD
end Crumple
