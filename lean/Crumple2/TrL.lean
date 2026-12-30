import Crumple2.FullC
/-! # The list of the triangles of the cascade -/
open Real Set Filter Topology
noncomputable section
namespace Crumple.Casc
open Vt
/-- the triangles, one representative each -/
inductive Tr0 : Vt → Vt → Vt → Prop
  | t1 (j : ℕ) : Tr0 (E j) (E (j+1)) (P (j+1))
  | t2 (j : ℕ) : Tr0 (E j) (P (j+1)) (P j)
  | t3 (j : ℕ) : Tr0 (P j) (P (j+1)) (C (j+1))
  | t4 (j : ℕ) : Tr0 (P (j+1)) (C (j+1+1)) (C (j+1))
  | z4a : Tr0 (P 0) (C 1) P'
  | z4b : Tr0 P' (C 1) (C 0)
  | t5 (j : ℕ) : Tr0 (C (j+1)) (C (j+1+1)) (A (j+1+1) 0)
  | z5a : Tr0 (C 0) (C 1) C'
  | z5b : Tr0 C' (C 1) (A 1 0)
  | t6 (j : ℕ) : Tr0 (C (j+1)) (A (j+1+1) 0) (A' (j+1) 0)
  | z6 : Tr0 C' (A 1 0) A''
  | z7a : Tr0 A'' (A 1 0) (B 1 1)
  | z7b : Tr0 A'' (B 1 1) (A' 0 0)
  | r1 (j : ℕ) : Tr0 (C (j+1)) (A' (j+1) 0) (A (j+1) 0)
  | b4 (j m : ℕ) : Tr0 (B (j+1) (m+1)) (B' (j+1) (m+1)) (A (j+1) (m+1))
  | b5 (j m : ℕ) : Tr0 (B' (j+1) (m+1)) (A' (j+1) (m+1)) (A (j+1) (m+1))
  | b6 (j m : ℕ) : Tr0 (A (j+1) m) (A' (j+1) m) (B' (j+1) (m+1))
  | b7 (j m : ℕ) : Tr0 (A (j+1) m) (B' (j+1) (m+1)) (B (j+1) (m+1))
  | b1e (j k : ℕ) : Tr0 (B' j (k+1)) (B (j+1) (2*k+1+1)) (A (j+1) (2*k+1+1))
  | b2e (j k : ℕ) : Tr0 (B' j (k+1)) (A (j+1) (2*k+1+1)) (A' j (k+1))
  | b3e (j k : ℕ) (h : j ≠ 0 ∨ k ≠ 0) : Tr0 (A' j k) (A (j+1) (2*k)) (B (j+1) (2*k+1))
  | b1o (j k : ℕ) : Tr0 (A' j k) (B (j+1) (2*k+1)) (A (j+1) (2*k+1))
  | b2o (j k : ℕ) : Tr0 (A' j k) (A (j+1) (2*k+1)) (B' j (k+1))
  | b3o (j k : ℕ) : Tr0 (B' j (k+1)) (A (j+1) (2*k+1)) (B (j+1) (2*k+1+1))
def Tr (u v w : Vt) : Prop := Tr0 u v w ∨ Tr0 v w u ∨ Tr0 w u v
namespace Tr
lemma rot {u v w : Vt} (h : Tr u v w) : Tr v w u := by
  rcases h with h | h | h; exacts [.inr (.inr h), .inl h, .inr (.inl h)]
lemma f_t1 (j) : Tr (E (j+1)) (E (j+1+1)) (P (j+1+1)) := .inl (.t1 _)
lemma f_z1 : Tr (E 0) (E 1) (P 1) := .inl (.t1 0)
lemma f_t2 (j) : Tr (E (j+1)) (P (j+1+1)) (P (j+1)) := .inl (.t2 _)
lemma f_z2 : Tr (E 0) (P 1) (P 0) := .inl (.t2 0)
lemma f_t3 (j) : Tr (P (j+1)) (P (j+1+1)) (C (j+1+1)) := .inl (.t3 _)
lemma f_z3 : Tr (P 0) (P 1) (C 1) := .inl (.t3 0)
lemma f_t4 (j) : Tr (P (j+1)) (C (j+1+1)) (C (j+1)) := .inl (.t4 _)
lemma f_z4a : Tr (P 0) (C 1) P' := .inl .z4a
lemma f_z4b : Tr P' (C 1) (C 0) := .inl .z4b
lemma f_t5 (j) : Tr (C (j+1)) (C (j+1+1)) (A (j+1+1) 0) := .inl (.t5 _)
lemma f_z5a : Tr (C 0) (C 1) C' := .inl .z5a
lemma f_z5b : Tr C' (C 1) (A 1 0) := .inl .z5b
lemma f_t6 (j) : Tr (C (j+1)) (A (j+1+1) 0) (A' (j+1) 0) := .inl (.t6 _)
lemma f_z6 : Tr C' (A 1 0) A'' := .inl .z6
lemma f_z7a : Tr A'' (A 1 0) (B 1 1) := .inl .z7a
lemma f_z7b : Tr A'' (B 1 1) (A' 0 0) := .inl .z7b
lemma f_r1 (j) : Tr (C (j+1)) (A' (j+1) 0) (A (j+1) 0) := .inl (.r1 _)
lemma f_b4 (j m) : Tr (B (j+1) (m+1)) (B' (j+1) (m+1)) (A (j+1) (m+1)) := .inl (.b4 _ _)
lemma f_b5 (j m) : Tr (B' (j+1) (m+1)) (A' (j+1) (m+1)) (A (j+1) (m+1)) := .inl (.b5 _ _)
lemma g_b6 (j m) : Tr (A (j+1) m) (A' (j+1) m) (B' (j+1) (m+1)) := .inl (.b6 _ _)
lemma g_b7 (j m) : Tr (A (j+1) m) (B' (j+1) (m+1)) (B (j+1) (m+1)) := .inl (.b7 _ _)
lemma f_b1e (j k) : Tr (B' (j+1) (k+1)) (B (j+1+1) (2*k+1+1)) (A (j+1+1) (2*k+1+1)) := .inl (.b1e _ _)
lemma f_b1ez (k) : Tr (B' 0 (k+1)) (B 1 (2*k+1+1)) (A 1 (2*k+1+1)) := .inl (.b1e 0 _)
lemma f_b2e (j k) : Tr (B' (j+1) (k+1)) (A (j+1+1) (2*k+1+1)) (A' (j+1) (k+1)) := .inl (.b2e _ _)
lemma f_b2ez (k) : Tr (B' 0 (k+1)) (A 1 (2*k+1+1)) (A' 0 (k+1)) := .inl (.b2e 0 _)
lemma f_b3ez (k) : Tr (A' 0 (k+1)) (A 1 (2*k+1+1)) (B 1 (2*k+1+1+1)) := .inl (.b3e 0 (k+1) (.inr (by omega)))
lemma g_b3e (j k) : Tr (A' (j+1) k) (A (j+1+1) (2*k)) (B (j+1+1) (2*k+1)) := .inl (.b3e _ _ (.inl (by omega)))
lemma g_b1o (j k) : Tr (A' (j+1) k) (B (j+1+1) (2*k+1)) (A (j+1+1) (2*k+1)) := .inl (.b1o _ _)
lemma f_b1oz (k) : Tr (A' 0 k) (B 1 (2*k+1)) (A 1 (2*k+1)) := .inl (.b1o 0 _)
lemma g_b2o (j k) : Tr (A' (j+1) k) (A (j+1+1) (2*k+1)) (B' (j+1) (k+1)) := .inl (.b2o _ _)
lemma f_b2oz (k) : Tr (A' 0 k) (A 1 (2*k+1)) (B' 0 (k+1)) := .inl (.b2o 0 _)
lemma g_b3o (j k) : Tr (B' (j+1) (k+1)) (A (j+1+1) (2*k+1)) (B (j+1+1) (2*k+1+1)) := .inl (.b3o _ _)
lemma f_b3oz (k) : Tr (B' 0 (k+1)) (A 1 (2*k+1)) (B 1 (2*k+1+1)) := .inl (.b3o 0 _)
end Tr
namespace Cas
variable {b ν : ℝ} (S : Cas b ν)
lemma g_b1o (j k : ℕ) : S.cx.Full (A' (j+1) k) (B (j+1+1) (2*k+1)) (A (j+1+1) (2*k+1)) := by cases k; exacts [S.f_b1i j, S.f_b1o j _]
lemma g_b2o (j k : ℕ) : S.cx.Full (A' (j+1) k) (A (j+1+1) (2*k+1)) (B' (j+1) (k+1)) := by cases k; exacts [S.f_b2i j, S.f_b2o j _]
lemma g_b3o (j k : ℕ) : S.cx.Full (B' (j+1) (k+1)) (A (j+1+1) (2*k+1)) (B (j+1+1) (2*k+1+1)) := by cases k; exacts [S.f_b3i j, S.f_b3o j _]
lemma g_b3e (j k : ℕ) : S.cx.Full (A' (j+1) k) (A (j+1+1) (2*k)) (B (j+1+1) (2*k+1)) := by cases k; exacts [S.f_t7 j, S.f_b3e j _]
lemma g_b6 (j m : ℕ) : S.cx.Full (A (j+1) m) (A' (j+1) m) (B' (j+1) (m+1)) := by cases m; exacts [S.f_r2 j, S.f_b6 j _]
lemma g_b7 (j m : ℕ) : S.cx.Full (A (j+1) m) (B' (j+1) (m+1)) (B (j+1) (m+1)) := by cases m; exacts [S.f_r3 j, S.f_b7 j _]
variable {S}
lemma _root_.Crumple.Casc.Tr0.full (h0 : S.V0) {u v w : Vt} (h : Tr0 u v w) : S.cx.Full u v w := by
  cases h with
  | t1 j => cases j; exacts [S.f_z1 h0, S.f_t1 _]
  | t2 j => cases j; exacts [S.f_z2 h0, S.f_t2 _]
  | t3 j => cases j; exacts [S.f_z3 h0, S.f_t3 _]
  | t4 j => exact S.f_t4 j
  | z4a => exact S.f_z4a h0
  | z4b => exact S.f_z4b h0
  | t5 j => exact S.f_t5 j
  | z5a => exact S.f_z5a h0
  | z5b => exact S.f_z5b h0
  | t6 j => exact S.f_t6 j
  | z6 => exact S.f_z6 h0
  | z7a => exact S.f_z7a h0
  | z7b => exact S.f_z7b h0
  | r1 j => exact S.f_r1 j
  | b4 j m => exact S.f_b4 j m
  | b5 j m => exact S.f_b5 j m
  | b6 j m => exact S.g_b6 j m
  | b7 j m => exact S.g_b7 j m
  | b1e j k => cases j; exacts [S.f_b1ez h0 _, S.f_b1e _ _]
  | b2e j k => cases j; exacts [S.f_b2ez h0 _, S.f_b2e _ _]
  | b3e j k h =>
    cases j
    · cases k
      · simp at h
      · exact S.f_b3ez h0 _
    · exact S.g_b3e _ _
  | b1o j k => cases j; exacts [S.f_b1oz h0 _, S.g_b1o _ _]
  | b2o j k => cases j; exacts [S.f_b2oz h0 _, S.g_b2o _ _]
  | b3o j k => cases j; exacts [S.f_b3oz h0 _, S.g_b3o _ _]
lemma _root_.Crumple.Casc.Tr.full (h0 : S.V0) {u v w : Vt} (h : Tr u v w) : S.cx.Full u v w := by
  rcases h with h | h | h; exacts [h.full h0, (h.full h0).rot.rot, (h.full h0).rot]
end Cas
end Crumple.Casc
