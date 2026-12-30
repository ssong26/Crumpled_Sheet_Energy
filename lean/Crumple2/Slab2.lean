import Crumple2.Slab
/-! # Neighbouring windows of the cascade fit together (generated case lists, see numerics/gen.py) -/
open Real Set Filter Topology
noncomputable section
namespace Crumple
namespace Win
variable {W : Type*} [DecidableEq W] {p : W → E2} {ok : W → W → Prop}
lemma ends_sub {c d : W × W} {s : Set W} (h1 : c.1 ∈ s) (h2 : c.2 ∈ s) (h3 : d.1 ∈ s) (h4 : d.2 ∈ s) : ends c d ⊆ s := by
  rintro v (rfl | rfl | rfl | rfl) <;> assumption
lemma nth_mem (Q : Win p ok) (k : ℕ) (_ : k < (Q.a :: Q.L).length) : Q.e k ∈ Q.a :: Q.L := Q.e_mem k
end Win
namespace Casc
open Vt
namespace Cas
variable {b ν : ℝ} (S : Cas b ν)
lemma q_even (j m : ℕ) : q j (2*m) = B' j m := by
  unfold q; rw [show 2*m % 2 = 0 by omega, show 2*m/2 = m by omega]; rfl
lemma q_odd (j m : ℕ) : q j (2*m+1) = A' j m := by
  unfold q; rw [show (2*m+1) % 2 = 1 by omega, show (2*m+1)/2 = m by omega]; rfl
lemma q_even2 (j m : ℕ) : q j (2*m+1+1) = B' j (m+1) := q_even j (m+1)

lemma n1z  : Win.Next S.w1z (fun _ : Unit => S.w2z) := by
  intro i hi
  have hi : i < 12 := hi
  interval_cases i
  · exact Or.inl ⟨(), 0, (by decide : 0 < 13), Win.ends_sub (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inl rfl) (Or.inr (Or.inr (Or.inr rfl))), Or.inl rfl, Or.inl rfl⟩
  · exact Or.inl ⟨(), 1, (by decide : 1 < 13), Win.ends_sub (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inl rfl)), Or.inl rfl, Or.inl rfl⟩
  · exact Or.inl ⟨(), 2, (by decide : 2 < 13), Win.ends_sub (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inl rfl) (Or.inr (Or.inr (Or.inr rfl))), Or.inl rfl, Or.inl rfl⟩
  · exact Or.inl ⟨(), 3, (by decide : 3 < 13), Win.ends_sub (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inl rfl)), Or.inl rfl, Or.inl rfl⟩
  · exact Or.inl ⟨(), 4, (by decide : 4 < 13), Win.ends_sub (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inl rfl) (Or.inr (Or.inr (Or.inl rfl))), Or.inl rfl, Or.inr ⟨_, S.aC _, Or.inr rfl, Or.inl (rfl)⟩⟩
  · exact Or.inr ⟨rfl, S.aC _, (), _, Win.nth_mem _ 5 (by decide : 5 < 14), Or.inl (rfl)⟩
  · exact Or.inr ⟨rfl, S.aC _, (), _, Win.nth_mem _ 5 (by decide : 5 < 14), Or.inl (rfl)⟩
  · exact Or.inr ⟨rfl, S.aC _, (), _, Win.nth_mem _ 5 (by decide : 5 < 14), Or.inl (rfl)⟩
  · exact Or.inl ⟨(), 9, (by decide : 9 < 13), Win.ends_sub (Or.inr (Or.inr (Or.inl rfl))) (Or.inl rfl) (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inl rfl)), Or.inr ⟨_, S.aC _, Or.inr rfl, Or.inl (rfl)⟩, Or.inl rfl⟩
  · exact Or.inl ⟨(), 10, (by decide : 10 < 13), Win.ends_sub (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inl rfl)), Or.inl rfl, Or.inl rfl⟩
  · exact Or.inl ⟨(), 11, (by decide : 11 < 13), Win.ends_sub (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inl rfl) (Or.inr (Or.inr (Or.inr rfl))), Or.inl rfl, Or.inl rfl⟩
  · exact Or.inl ⟨(), 12, (by decide : 12 < 13), Win.ends_sub (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inl rfl)), Or.inl rfl, Or.inl rfl⟩

lemma n2z  : Win.Next S.w2z (fun _ : Unit => S.w3 0) := by
  intro i hi
  have hi : i < 13 := hi
  interval_cases i
  · exact Or.inl ⟨(), 0, (by decide : 0 < 13), Win.ends_sub (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inl rfl) (Or.inr (Or.inr (Or.inr rfl))), Or.inl rfl, Or.inl rfl⟩
  · exact Or.inl ⟨(), 1, (by decide : 1 < 13), Win.ends_sub (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inl rfl)), Or.inl rfl, Or.inl rfl⟩
  · exact Or.inl ⟨(), 2, (by decide : 2 < 13), Win.ends_sub (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inl rfl) (Or.inr (Or.inr (Or.inr rfl))), Or.inl rfl, Or.inl rfl⟩
  · exact Or.inl ⟨(), 3, (by decide : 3 < 13), Win.ends_sub (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inl rfl)), Or.inl rfl, Or.inl rfl⟩
  · exact Or.inl ⟨(), 4, (by decide : 4 < 13), Win.ends_sub (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inl rfl)), Or.inl rfl, Or.inl rfl⟩
  · exact Or.inl ⟨(), 5, (by decide : 5 < 13), Win.ends_sub (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inl rfl) (Or.inr (Or.inr (Or.inr rfl))), Or.inl rfl, Or.inl rfl⟩
  · exact Or.inl ⟨(), 6, (by decide : 6 < 13), Win.ends_sub (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inl rfl) (Or.inr (Or.inr (Or.inr rfl))), Or.inl rfl, Or.inl rfl⟩
  · exact Or.inl ⟨(), 7, (by decide : 7 < 13), Win.ends_sub (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inl rfl) (Or.inr (Or.inr (Or.inr rfl))), Or.inl rfl, Or.inl rfl⟩
  · exact Or.inl ⟨(), 8, (by decide : 8 < 13), Win.ends_sub (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inl rfl) (Or.inr (Or.inr (Or.inr rfl))), Or.inl rfl, Or.inl rfl⟩
  · exact Or.inl ⟨(), 9, (by decide : 9 < 13), Win.ends_sub (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inl rfl)), Or.inl rfl, Or.inl rfl⟩
  · exact Or.inl ⟨(), 10, (by decide : 10 < 13), Win.ends_sub (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inl rfl)), Or.inl rfl, Or.inl rfl⟩
  · exact Or.inl ⟨(), 11, (by decide : 11 < 13), Win.ends_sub (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inl rfl) (Or.inr (Or.inr (Or.inl rfl))), Or.inl rfl, Or.inr ⟨_, S.aB _ _, Or.inr rfl, Or.inl (rfl)⟩⟩
  · exact Or.inr ⟨rfl, S.aB _ _, (), _, Win.nth_mem _ 12 (by decide : 12 < 14), Or.inl (rfl)⟩

lemma n1s (j : ℕ) : Win.Next (S.w1s j) (fun _ : Unit => S.w2s j) := by
  intro i hi
  have hi : i < 9 := hi
  interval_cases i
  · exact Or.inl ⟨(), 0, (by decide : 0 < 12), Win.ends_sub (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inl rfl) (Or.inr (Or.inr (Or.inr rfl))), Or.inl rfl, Or.inl rfl⟩
  · exact Or.inl ⟨(), 1, (by decide : 1 < 12), Win.ends_sub (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inl rfl)), Or.inl rfl, Or.inl rfl⟩
  · exact Or.inl ⟨(), 2, (by decide : 2 < 12), Win.ends_sub (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inl rfl) (Or.inr (Or.inr (Or.inr rfl))), Or.inl rfl, Or.inl rfl⟩
  · exact Or.inl ⟨(), 3, (by decide : 3 < 12), Win.ends_sub (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inl rfl)), Or.inl rfl, Or.inl rfl⟩
  · exact Or.inl ⟨(), 4, (by decide : 4 < 12), Win.ends_sub (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inl rfl) (Or.inr (Or.inr (Or.inl rfl))), Or.inl rfl, Or.inr ⟨_, S.aC _, Or.inr rfl, Or.inl (rfl)⟩⟩
  · exact Or.inr ⟨rfl, S.aC _, (), _, Win.nth_mem _ 5 (by decide : 5 < 13), Or.inl (rfl)⟩
  · exact Or.inl ⟨(), 9, (by decide : 9 < 12), Win.ends_sub (Or.inr (Or.inr (Or.inl rfl))) (Or.inl rfl) (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inl rfl)), Or.inr ⟨_, S.aC _, Or.inr rfl, Or.inl (rfl)⟩, Or.inl rfl⟩
  · exact Or.inl ⟨(), 10, (by decide : 10 < 12), Win.ends_sub (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inl rfl)), Or.inl rfl, Or.inl rfl⟩
  · exact Or.inl ⟨(), 11, (by decide : 11 < 12), Win.ends_sub (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inl rfl) (Or.inr (Or.inr (Or.inr rfl))), Or.inl rfl, Or.inl rfl⟩

lemma n2s (j : ℕ) : Win.Next (S.w2s j) (fun _ : Unit => S.w3 (j+1)) := by
  intro i hi
  have hi : i < 12 := hi
  interval_cases i
  · exact Or.inl ⟨(), 0, (by decide : 0 < 13), Win.ends_sub (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inl rfl) (Or.inr (Or.inr (Or.inr rfl))), Or.inl rfl, Or.inl rfl⟩
  · exact Or.inl ⟨(), 1, (by decide : 1 < 13), Win.ends_sub (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inl rfl)), Or.inl rfl, Or.inl rfl⟩
  · exact Or.inl ⟨(), 2, (by decide : 2 < 13), Win.ends_sub (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inl rfl) (Or.inr (Or.inr (Or.inr rfl))), Or.inl rfl, Or.inl rfl⟩
  · exact Or.inl ⟨(), 3, (by decide : 3 < 13), Win.ends_sub (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inl rfl)), Or.inl rfl, Or.inl rfl⟩
  · exact Or.inl ⟨(), 4, (by decide : 4 < 13), Win.ends_sub (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inl rfl)), Or.inl rfl, Or.inl rfl⟩
  · exact Or.inl ⟨(), 5, (by decide : 5 < 13), Win.ends_sub (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inl rfl) (Or.inr (Or.inr (Or.inr rfl))), Or.inl rfl, Or.inl rfl⟩
  · exact Or.inl ⟨(), 6, (by decide : 6 < 13), Win.ends_sub (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inl rfl) (Or.inr (Or.inr (Or.inr rfl))), Or.inl rfl, Or.inl rfl⟩
  · exact Or.inl ⟨(), 7, (by decide : 7 < 13), Win.ends_sub (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inl rfl) (Or.inr (Or.inr (Or.inr rfl))), Or.inl rfl, Or.inl rfl⟩
  · exact Or.inl ⟨(), 8, (by decide : 8 < 13), Win.ends_sub (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inl rfl) (Or.inr (Or.inr (Or.inr rfl))), Or.inl rfl, Or.inl rfl⟩
  · exact Or.inl ⟨(), 9, (by decide : 9 < 13), Win.ends_sub (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inl rfl)), Or.inl rfl, Or.inl rfl⟩
  · exact Or.inl ⟨(), 10, (by decide : 10 < 13), Win.ends_sub (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inl rfl)), Or.inl rfl, Or.inl rfl⟩
  · exact Or.inl ⟨(), 11, (by decide : 11 < 13), Win.ends_sub (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inl rfl) (Or.inr (Or.inr (Or.inl rfl))), Or.inl rfl, Or.inr ⟨_, S.aB _ _, Or.inr rfl, Or.inl (rfl)⟩⟩

lemma n3 (j : ℕ) : Win.Next (S.w3 j) (fun _ : Unit => S.w4 j) := by
  intro i hi
  have hi : i < 13 := hi
  interval_cases i
  · exact Or.inl ⟨(), 0, (by decide : 0 < 16), Win.ends_sub (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inl rfl) (Or.inr (Or.inr (Or.inr rfl))), Or.inl rfl, Or.inl rfl⟩
  · exact Or.inl ⟨(), 1, (by decide : 1 < 16), Win.ends_sub (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inl rfl)), Or.inl rfl, Or.inl rfl⟩
  · exact Or.inl ⟨(), 2, (by decide : 2 < 16), Win.ends_sub (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inl rfl) (Or.inr (Or.inr (Or.inr rfl))), Or.inl rfl, Or.inl rfl⟩
  · exact Or.inl ⟨(), 3, (by decide : 3 < 16), Win.ends_sub (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inl rfl)), Or.inl rfl, Or.inl rfl⟩
  · exact Or.inl ⟨(), 4, (by decide : 4 < 16), Win.ends_sub (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inl rfl)), Or.inl rfl, Or.inl rfl⟩
  · exact Or.inl ⟨(), 5, (by decide : 5 < 16), Win.ends_sub (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inl rfl) (Or.inr (Or.inr (Or.inr rfl))), Or.inl rfl, Or.inl rfl⟩
  · exact Or.inl ⟨(), 6, (by decide : 6 < 16), Win.ends_sub (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inl rfl) (Or.inr (Or.inr (Or.inr rfl))), Or.inl rfl, Or.inl rfl⟩
  · exact Or.inl ⟨(), 7, (by decide : 7 < 16), Win.ends_sub (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inl rfl) (Or.inr (Or.inr (Or.inr rfl))), Or.inl rfl, Or.inl rfl⟩
  · exact Or.inl ⟨(), 8, (by decide : 8 < 16), Win.ends_sub (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inl rfl) (Or.inr (Or.inr (Or.inr rfl))), Or.inl rfl, Or.inl rfl⟩
  · exact Or.inl ⟨(), 9, (by decide : 9 < 16), Win.ends_sub (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inl rfl)), Or.inl rfl, Or.inl rfl⟩
  · exact Or.inl ⟨(), 10, (by decide : 10 < 16), Win.ends_sub (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inl rfl)), Or.inl rfl, Or.inl rfl⟩
  · exact Or.inl ⟨(), 11, (by decide : 11 < 16), Win.ends_sub (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inl rfl)), Or.inl rfl, Or.inl rfl⟩
  · exact Or.inl ⟨(), 12, (by decide : 12 < 16), Win.ends_sub (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inl rfl) (Or.inr (Or.inr (Or.inl rfl))), Or.inl rfl, Or.inr ⟨_, S.aB' _ _, Or.inr rfl, Or.inl (rfl)⟩⟩

lemma n4 (j : ℕ) : Win.Next (S.w4 j) (fun _ : Unit => S.w5 j) := by
  intro i hi
  have hi : i < 16 := hi
  interval_cases i
  · exact Or.inl ⟨(), 0, (by decide : 0 < 16), Win.ends_sub (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inl rfl) (Or.inr (Or.inr (Or.inr rfl))), Or.inl rfl, Or.inl rfl⟩
  · exact Or.inl ⟨(), 1, (by decide : 1 < 16), Win.ends_sub (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inl rfl)), Or.inl rfl, Or.inl rfl⟩
  · exact Or.inl ⟨(), 2, (by decide : 2 < 16), Win.ends_sub (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inl rfl) (Or.inr (Or.inr (Or.inl rfl))), Or.inl rfl, Or.inr ⟨_, S.aP _, Or.inr rfl, Or.inl (rfl)⟩⟩
  · exact Or.inr ⟨rfl, S.aP _, (), _, Win.nth_mem _ 3 (by decide : 3 < 17), Or.inl (rfl)⟩
  · exact Or.inr ⟨rfl, S.aP _, (), _, Win.nth_mem _ 3 (by decide : 3 < 17), Or.inl (rfl)⟩
  · exact Or.inl ⟨(), 5, (by decide : 5 < 16), Win.ends_sub (Or.inr (Or.inr (Or.inl rfl))) (Or.inl rfl) (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inl rfl)), Or.inr ⟨_, S.aP _, Or.inr rfl, Or.inl (rfl)⟩, Or.inl rfl⟩
  · exact Or.inl ⟨(), 6, (by decide : 6 < 16), Win.ends_sub (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inl rfl) (Or.inr (Or.inr (Or.inr rfl))), Or.inl rfl, Or.inl rfl⟩
  · exact Or.inl ⟨(), 7, (by decide : 7 < 16), Win.ends_sub (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inl rfl) (Or.inr (Or.inr (Or.inr rfl))), Or.inl rfl, Or.inl rfl⟩
  · exact Or.inl ⟨(), 8, (by decide : 8 < 16), Win.ends_sub (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inl rfl) (Or.inr (Or.inr (Or.inr rfl))), Or.inl rfl, Or.inl rfl⟩
  · exact Or.inl ⟨(), 9, (by decide : 9 < 16), Win.ends_sub (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inl rfl)), Or.inl rfl, Or.inl rfl⟩
  · exact Or.inl ⟨(), 10, (by decide : 10 < 16), Win.ends_sub (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inl rfl)), Or.inl rfl, Or.inl rfl⟩
  · exact Or.inl ⟨(), 11, (by decide : 11 < 16), Win.ends_sub (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inl rfl)), Or.inl rfl, Or.inl rfl⟩
  · exact Or.inl ⟨(), 12, (by decide : 12 < 16), Win.ends_sub (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inl rfl)), Or.inl rfl, Or.inl rfl⟩
  · exact Or.inl ⟨(), 13, (by decide : 13 < 16), Win.ends_sub (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inl rfl) (Or.inr (Or.inr (Or.inr rfl))), Or.inl rfl, Or.inl rfl⟩
  · exact Or.inl ⟨(), 14, (by decide : 14 < 16), Win.ends_sub (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inl rfl) (Or.inr (Or.inr (Or.inr rfl))), Or.inl rfl, Or.inl rfl⟩
  · exact Or.inl ⟨(), 15, (by decide : 15 < 16), Win.ends_sub (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inl rfl) (Or.inr (Or.inr (Or.inr rfl))), Or.inl rfl, Or.inl rfl⟩

lemma n5 (j : ℕ) : Win.Next (S.w5 j) (fun _ : Unit => S.w6 j) := by
  intro i hi
  have hi : i < 16 := hi
  interval_cases i
  · exact Or.inl ⟨(), 0, (by decide : 0 < 12), Win.ends_sub (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inl rfl) (Or.inr (Or.inr (Or.inl rfl))), Or.inl rfl, Or.inr ⟨_, S.aE _, Or.inr rfl, Or.inl (rfl)⟩⟩
  · exact Or.inr ⟨rfl, S.aE _, (), _, Win.nth_mem _ 1 (by decide : 1 < 13), Or.inl (rfl)⟩
  · exact Or.inr ⟨rfl, S.aE _, (), _, Win.nth_mem _ 1 (by decide : 1 < 13), Or.inl (rfl)⟩
  · exact Or.inl ⟨(), 3, (by decide : 3 < 12), Win.ends_sub (Or.inr (Or.inr (Or.inl rfl))) (Or.inl rfl) (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inl rfl)), Or.inr ⟨_, S.aE _, Or.inr rfl, Or.inl (rfl)⟩, Or.inl rfl⟩
  · exact Or.inl ⟨(), 4, (by decide : 4 < 12), Win.ends_sub (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inl rfl) (Or.inr (Or.inr (Or.inr rfl))), Or.inl rfl, Or.inl rfl⟩
  · exact Or.inl ⟨(), 5, (by decide : 5 < 12), Win.ends_sub (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inl rfl)), Or.inl rfl, Or.inl rfl⟩
  · exact Or.inl ⟨(), 6, (by decide : 6 < 12), Win.ends_sub (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inl rfl) (Or.inr (Or.inr (Or.inr rfl))), Or.inl rfl, Or.inl rfl⟩
  · exact Or.inl ⟨(), 7, (by decide : 7 < 12), Win.ends_sub (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inl rfl) (Or.inr (Or.inr (Or.inr rfl))), Or.inl rfl, Or.inl rfl⟩
  · exact Or.inl ⟨(), 8, (by decide : 8 < 12), Win.ends_sub (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inl rfl) (Or.inr (Or.inr (Or.inl rfl))), Or.inl rfl, Or.inr ⟨_, S.aA _ _, Or.inr rfl, Or.inl (rfl)⟩⟩
  · exact Or.inr ⟨rfl, S.aA _ _, (), _, Win.nth_mem _ 9 (by decide : 9 < 13), Or.inl (rfl)⟩
  · exact Or.inr ⟨rfl, S.aA _ _, (), _, Win.nth_mem _ 9 (by decide : 9 < 13), Or.inl (rfl)⟩
  · exact Or.inr ⟨rfl, S.aA _ _, (), _, Win.nth_mem _ 9 (by decide : 9 < 13), Or.inl (rfl)⟩
  · exact Or.inr ⟨rfl, S.aA _ _, (), _, Win.nth_mem _ 9 (by decide : 9 < 13), Or.inl (rfl)⟩
  · exact Or.inl ⟨(), 9, (by decide : 9 < 12), Win.ends_sub (Or.inr (Or.inr (Or.inl rfl))) (Or.inl rfl) (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inl rfl)), Or.inr ⟨_, S.aA _ _, Or.inr rfl, Or.inl (rfl)⟩, Or.inl rfl⟩
  · exact Or.inl ⟨(), 10, (by decide : 10 < 12), Win.ends_sub (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inl rfl) (Or.inr (Or.inr (Or.inr rfl))), Or.inl rfl, Or.inl rfl⟩
  · exact Or.inl ⟨(), 11, (by decide : 11 < 12), Win.ends_sub (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inl rfl) (Or.inr (Or.inr (Or.inr rfl))), Or.inl rfl, Or.inl rfl⟩

lemma m1 (j m : ℕ) : Win.Next (S.s1 j m) (fun _ : Unit => S.s2 j m) := by
  intro i hi
  have hi : i < 3 := hi
  interval_cases i
  · exact Or.inl ⟨(), 1, (by decide : 1 < 5), Win.ends_sub (Or.inr (Or.inr (Or.inl rfl))) (Or.inl rfl) (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inl rfl)), Or.inr ⟨_, S.aB _ _, Or.inr rfl, Or.inl (rfl)⟩, Or.inl rfl⟩
  · exact Or.inl ⟨(), 2, (by decide : 2 < 5), Win.ends_sub (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inl rfl)), Or.inl rfl, Or.inl rfl⟩
  · exact Or.inl ⟨(), 3, (by decide : 3 < 5), Win.ends_sub (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inl rfl) (Or.inr (Or.inr (Or.inl rfl))), Or.inl rfl, Or.inr ⟨_, S.aB _ _, Or.inr rfl, Or.inl (rfl)⟩⟩

lemma m2 (j m : ℕ) : Win.Next (S.s2 j m) (fun _ : Unit => S.s3 j m) := by
  intro i hi
  have hi : i < 5 := hi
  interval_cases i
  · exact Or.inl ⟨(), 3, (by decide : 3 < 11), Win.ends_sub (Or.inr (Or.inr (Or.inl rfl))) (Or.inl rfl) (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inl rfl)), Or.inr ⟨_, S.aB' _ _, Or.inr rfl, Or.inl (rfl)⟩, Or.inl rfl⟩
  · exact Or.inl ⟨(), 4, (by decide : 4 < 11), Win.ends_sub (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inl rfl)), Or.inl rfl, Or.inl rfl⟩
  · exact Or.inl ⟨(), 5, (by decide : 5 < 11), Win.ends_sub (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inl rfl)), Or.inl rfl, Or.inl rfl⟩
  · exact Or.inl ⟨(), 6, (by decide : 6 < 11), Win.ends_sub (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inl rfl)), Or.inl rfl, Or.inl rfl⟩
  · exact Or.inl ⟨(), 7, (by decide : 7 < 11), Win.ends_sub (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inl rfl) (Or.inr (Or.inr (Or.inl rfl))), Or.inl rfl, Or.inr ⟨_, S.aB' _ _, Or.inr rfl, Or.inl (rfl)⟩⟩

lemma m3 (j m : ℕ) : Win.Next (S.s3 j m) (fun _ : Unit => S.s4 j m) := by
  intro i hi
  have hi : i < 11 := hi
  interval_cases i
  · exact Or.inl ⟨(), 0, (by decide : 0 < 6), Win.ends_sub (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inl rfl) (Or.inr (Or.inr (Or.inr rfl))), Or.inl rfl, Or.inl rfl⟩
  · exact Or.inl ⟨(), 1, (by decide : 1 < 6), Win.ends_sub (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inl rfl) (Or.inr (Or.inr (Or.inr rfl))), Or.inl rfl, Or.inl rfl⟩
  · exact Or.inl ⟨(), 2, (by decide : 2 < 6), Win.ends_sub (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inl rfl) (Or.inr (Or.inr (Or.inl rfl))), Or.inl rfl, Or.inr ⟨_, S.aA _ _, Or.inr rfl, Or.inl (rfl)⟩⟩
  · exact Or.inr ⟨rfl, S.aA _ _, (), _, Win.nth_mem _ 3 (by decide : 3 < 7), Or.inl (rfl)⟩
  · exact Or.inr ⟨rfl, S.aA _ _, (), _, Win.nth_mem _ 3 (by decide : 3 < 7), Or.inl (rfl)⟩
  · exact Or.inr ⟨rfl, S.aA _ _, (), _, Win.nth_mem _ 3 (by decide : 3 < 7), Or.inl (rfl)⟩
  · exact Or.inr ⟨rfl, S.aA _ _, (), _, Win.nth_mem _ 3 (by decide : 3 < 7), Or.inl (rfl)⟩
  · exact Or.inr ⟨rfl, S.aA _ _, (), _, Win.nth_mem _ 3 (by decide : 3 < 7), Or.inl (rfl)⟩
  · exact Or.inl ⟨(), 3, (by decide : 3 < 6), Win.ends_sub (Or.inr (Or.inr (Or.inl rfl))) (Or.inl rfl) (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inl rfl)), Or.inr ⟨_, S.aA _ _, Or.inr rfl, Or.inl (rfl)⟩, Or.inl rfl⟩
  · exact Or.inl ⟨(), 4, (by decide : 4 < 6), Win.ends_sub (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inl rfl) (Or.inr (Or.inr (Or.inr rfl))), Or.inl rfl, Or.inl rfl⟩
  · exact Or.inl ⟨(), 5, (by decide : 5 < 6), Win.ends_sub (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inl rfl) (Or.inr (Or.inr (Or.inr rfl))), Or.inl rfl, Or.inl rfl⟩

lemma n6 (j : ℕ) : Win.Next (S.w6 j) (fun a : Bool => cond a (S.s1 (j+1) 1) (S.w1s j)) := by
  intro i hi
  have hi : i < 12 := hi
  interval_cases i
  · exact Or.inr ⟨rfl, (S.aF _).trans (S.xF' _), false, _, Win.nth_mem _ 0 (by decide : 0 < 10), Or.inl (rfl)⟩
  · exact Or.inl ⟨false, 1, (by decide : 1 < 9), Win.ends_sub (Or.inr (Or.inr (Or.inl rfl))) (Or.inl rfl) (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inl rfl)), Or.inr ⟨_, (S.aF _).trans (S.xF' _), Or.inr rfl, Or.inl (rfl)⟩, Or.inl rfl⟩
  · exact Or.inl ⟨false, 2, (by decide : 2 < 9), Win.ends_sub (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inl rfl) (Or.inr (Or.inr (Or.inr rfl))), Or.inl rfl, Or.inl rfl⟩
  · exact Or.inl ⟨false, 3, (by decide : 3 < 9), Win.ends_sub (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inl rfl)), Or.inl rfl, Or.inl rfl⟩
  · exact Or.inl ⟨false, 4, (by decide : 4 < 9), Win.ends_sub (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inl rfl) (Or.inr (Or.inr (Or.inr rfl))), Or.inl rfl, Or.inl rfl⟩
  · exact Or.inl ⟨false, 5, (by decide : 5 < 9), Win.ends_sub (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inl rfl)), Or.inl rfl, Or.inl rfl⟩
  · exact Or.inl ⟨false, 6, (by decide : 6 < 9), Win.ends_sub (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inl rfl) (Or.inr (Or.inr (Or.inr rfl))), Or.inl rfl, Or.inl rfl⟩
  · exact Or.inl ⟨false, 7, (by decide : 7 < 9), Win.ends_sub (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inl rfl) (Or.inr (Or.inr (Or.inl rfl))), Or.inl rfl, Or.inr ⟨_, S.aA' _ _, Or.inr rfl, Or.inl (rfl)⟩⟩
  · exact Or.inr ⟨rfl, S.aA' _ _, false, _, Win.nth_mem _ 8 (by decide : 8 < 10), Or.inl (rfl)⟩
  · exact Or.inr ⟨rfl, S.aA' _ _, false, _, Win.nth_mem _ 8 (by decide : 8 < 10), Or.inl (rfl)⟩
  · exact Or.inl ⟨true, 1, (by decide : 1 < 3), Win.ends_sub (Or.inr (Or.inr (Or.inl rfl))) (Or.inl rfl) (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inl rfl)), Or.inr ⟨_, S.aA' _ _, Or.inr rfl, Or.inl (rfl)⟩, Or.inl rfl⟩
  · exact Or.inl ⟨true, 2, (by decide : 2 < 3), Win.ends_sub (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inl rfl) (Or.inr (Or.inr (Or.inr rfl))), Or.inl rfl, Or.inl rfl⟩

lemma m4 (j m : ℕ) : Win.Next (S.s4 j m) (fun a : Bool => cond a (S.s1 (j+1) (2*m+1)) (S.s1 (j+1) (2*m))) := by
  intro i hi
  have hi : i < 6 := hi
  interval_cases i
  · exact Or.inl ⟨false, 0, (by decide : 0 < 3), Win.ends_sub (Or.inl (q_even _ _).symm) (Or.inr (Or.inl rfl)) (Or.inl (q_even _ _).symm) (Or.inr (Or.inr (Or.inr rfl))), Or.inl (Prod.ext ((q_even _ _).symm) (rfl)), Or.inl (Prod.ext ((q_even _ _).symm) (rfl))⟩
  · exact Or.inl ⟨false, 1, (by decide : 1 < 3), Win.ends_sub (Or.inl (q_even _ _).symm) (Or.inr (Or.inl rfl)) (Or.inl (q_even _ _).symm) (Or.inr (Or.inr (Or.inl (q_odd _ _).symm))), Or.inl (Prod.ext ((q_even _ _).symm) (rfl)), Or.inr ⟨_, S.aA' _ _, Or.inr rfl, Or.inl (((q_odd _ _).symm).symm)⟩⟩
  · exact Or.inr ⟨rfl, S.aA' _ _, false, _, Win.nth_mem _ 2 (by decide : 2 < 4), Or.inl (((q_odd _ _).symm).symm)⟩
  · exact Or.inr ⟨rfl, S.aA' _ _, false, _, Win.nth_mem _ 2 (by decide : 2 < 4), Or.inl (((q_odd _ _).symm).symm)⟩
  · exact Or.inl ⟨true, 1, (by decide : 1 < 3), Win.ends_sub (Or.inr (Or.inr (Or.inl (q_even2 _ _).symm))) (Or.inl (q_odd _ _).symm) (Or.inr (Or.inr (Or.inl (q_even2 _ _).symm))) (Or.inr (Or.inl rfl)), Or.inr ⟨_, S.aA' _ _, Or.inr rfl, Or.inl (((q_odd _ _).symm).symm)⟩, Or.inl (Prod.ext ((q_even2 _ _).symm) (rfl))⟩
  · exact Or.inl ⟨true, 2, (by decide : 2 < 3), Win.ends_sub (Or.inl (q_even2 _ _).symm) (Or.inr (Or.inl rfl)) (Or.inl (q_even2 _ _).symm) (Or.inr (Or.inr (Or.inr rfl))), Or.inl (Prod.ext ((q_even2 _ _).symm) (rfl)), Or.inl (Prod.ext ((q_even2 _ _).symm) (rfl))⟩

lemma n1 (j : ℕ) : Win.Next (S.w1 j) (fun _ : Unit => S.w2 j) := by
  rcases j with _ | j; exacts [S.n1z, S.n1s j]
lemma n2 (j : ℕ) : Win.Next (S.w2 j) (fun _ : Unit => S.w3 j) := by
  rcases j with _ | j; exacts [S.n2z, S.n2s j]
end Cas
end Casc
end Crumple
