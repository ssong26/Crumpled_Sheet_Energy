import Crumple2.Tab
/-! # The windows between the rows `j` and `j+1` of the cascade -/
open Real Set Filter Topology
noncomputable section
namespace Crumple.Casc
open Vt
namespace Cas
variable {b ν : ℝ} (S : Cas b ν)

lemma aE (j) : (S.V (E j)).a = S.xA j := by rw [S.hE]; rfl
lemma aF (j) : (S.V (F j)).a = S.xF j := by rw [S.hF]; rfl

lemma kPE (j k : ℕ) : S.ok (P j) (E k) := S.ok_symm _ _ (S.okEP k j)
lemma kFF (j k : ℕ) : S.ok (F j) (F k) := S.okFF j k
lemma kEF (j k : ℕ) : S.ok (E j) (F k) := S.ok_symm _ _ (S.okFE k j)
lemma kFE (j k : ℕ) : S.ok (F j) (E k) := S.okFE j k
lemma k0 (j k : ℕ) : S.ok (E j) (E k) := S.okE j k
lemma k1 (j k : ℕ) : S.ok (E j) (P k) := S.okEP j k
lemma k2 (j k : ℕ) : S.ok (P j) (P k) := S.okP j k
lemma k3 (j : ℕ) : S.ok (P j) (C (j+1)) := S.PnC j
lemma k4 (j : ℕ) : S.ok (C (j+1)) (P (j+1)) := S.ok_symm _ _ (S.PC j)
lemma k5 (j : ℕ) : S.ok (C j) (C (j+1)) := S.CnC j
lemma k6 (j : ℕ) : S.ok (C j) (A (j+1) 0) := S.CnA j
lemma k7 (j : ℕ) : S.ok (C (j+1)) (A (j+1) 0) := S.CA j
lemma k8 (j : ℕ) : S.ok (C (j+1)) (A' (j+1) 0) := S.CA' j
lemma k9 (j i : ℕ) : S.ok (A (j+1) i) (A' (j+1) i) := S.AA' j i
lemma k10 (j : ℕ) : S.ok (A' j 0) (A (j+1) 0) := S.A'A0 j 0
lemma k11 (j : ℕ) : S.ok (A' j 0) (B (j+1) 1) := S.A'B j 0
lemma k12 (j i : ℕ) : S.ok (B (j+1) i) (B' (j+1) i) := S.BB' j i
lemma k13 (j i : ℕ) : S.ok (B (j+1) i) (A (j+1) i) := S.ok_symm _ _ (S.AB0 j i)
lemma k14 (j i : ℕ) : S.ok (B (j+1) (i+1)) (A (j+1) i) := S.ok_symm _ _ (S.AB1 j i)
lemma k15 (j i : ℕ) : S.ok (B' (j+1) i) (A (j+1) i) := S.ok_symm _ _ (S.AB'0 j i)
lemma k16 (j i : ℕ) : S.ok (B' (j+1) (i+1)) (A (j+1) i) := S.ok_symm _ _ (S.AB'1 j i)
lemma k17 (j i : ℕ) : S.ok (B' j i) (A' j i) := S.ok_symm _ _ (S.A'B'0 j i)
lemma k18 (j i : ℕ) : S.ok (B' j (i+1)) (A' j i) := S.ok_symm _ _ (S.A'B'1 j i)
lemma k19 (j i : ℕ) : S.ok (B' j i) (A (j+1) (2*i)) := S.B'A1 j i
lemma k20 (j i : ℕ) : S.ok (B' j (i+1)) (A (j+1) (2*i+1)) := S.B'A0 j i
lemma k21 (j i : ℕ) : S.ok (B' j i) (B (j+1) (2*i)) := S.B'B j i
lemma k22 (j i : ℕ) : S.ok (B' j (i+1)) (B (j+1) (2*i+2)) := S.B'B j (i+1)
lemma k23 (j m : ℕ) : S.ok (q j m) (B (j+1) m) := S.okqB j m
lemma k24 (j m : ℕ) : S.ok (q j m) (A (j+1) m) := S.okqA j m
lemma k25 (j m : ℕ) : S.ok (q j (m+1)) (A (j+1) m) := S.okqA' j m
lemma k26 (j : ℕ) : S.ok (B (j+1) 1) (A (j+1) 0) := S.ok_symm _ _ (S.AB1 j 0)
lemma k27 (j : ℕ) : S.ok (B' (j+1) 1) (A (j+1) 0) := S.ok_symm _ _ (S.AB'1 j 0)
lemma k28 (j : ℕ) : S.ok (B' j 1) (A' j 0) := S.ok_symm _ _ (S.A'B'1 j 0)
lemma k29 (j : ℕ) : S.ok (B' j 1) (A (j+1) 1) := S.B'A0 j 0
lemma k30 (j : ℕ) : S.ok (B' j 1) (B (j+1) 2) := S.B'B j 1
lemma k31 (j : ℕ) : S.ok (lc j) (A (j+1) 0) := S.c2A j
lemma k32 (j : ℕ) : S.ok (la j) (A (j+1) 0) := S.a2A j
lemma k33 (j : ℕ) : S.ok (la j) (B (j+1) 1) := S.a2B j
lemma k34 : S.ok P' (C 1) := S.P'C1
lemma k35 : S.ok C' (A 1 0) := S.c2A 0
lemma k36 : S.ok A'' (A 1 0) := S.a2A 0
lemma k37 : S.ok A'' (B 1 1) := S.a2B 0
lemma k38 : S.ok (P 0) (C 1) := S.PnC 0
lemma k39 : S.ok (C 0) (C 1) := S.CnC 0
lemma k40 : S.ok C' (C 1) := S.c2C 0
lemma k41 : S.ok (A' 0 0) (B 1 1) := S.A'B 0 0
lemma lc0 : lc 0 = C' := rfl
lemma lcs (j : ℕ) : lc (j+1) = C (j+1) := rfl
lemma la0 : la 0 = A'' := rfl
lemma las (j : ℕ) : la (j+1) = A' (j+1) 0 := rfl
attribute [local irreducible] ok

/-- end points and lengths of all creases of a list -/
macro "rngs" S:ident j:term : tactic => `(tactic| (
  have := Cas.wC $S $j; have := Cas.wP $S $j; have := Cas.wA $S $j; have := Cas.wc2 $S $j; have := Cas.wa2 $S $j; have := Cas.wP' $S; have := Cas.o6 $S $j
  have := Cas.wF $S $j; have := Cas.xF' $S $j; have := Cas.wc2 $S 0; have := Cas.wa2 $S 0; have := Cas.aA'le $S $j 0
  have := Cas.o1 $S $j; have := Cas.o2 $S $j; have := Cas.o3 $S $j; have := Cas.o4 $S $j; have := Cas.o5 $S $j; have := Cas.o6 $S ($j+1)
  have := Cas.o1 $S ($j+1); have := Cas.o2 $S ($j+1); have := Cas.o3 $S ($j+1); have := Cas.o4 $S ($j+1)
  simp only [zero_add, lc0, lcs, la0, las] at *
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, imp_true_iff, implies_true, and_true, Cas.p0, Cas.aF, Cas.aE, Cas.aP, Cas.aC, Cas.aA, Cas.aA', Cas.aB, Cas.aB', Cas.aq,
    Cas.kPE $S, Cas.kFF $S, Cas.kEF $S, Cas.kFE $S, Cas.k0 $S, Cas.k1 $S, Cas.k2 $S, Cas.k3 $S, Cas.k4 $S, Cas.k5 $S, Cas.k6 $S, Cas.k7 $S, Cas.k8 $S, Cas.k9 $S, Cas.k10 $S, Cas.k11 $S, Cas.k12 $S, Cas.k13 $S, Cas.k14 $S, Cas.k15 $S, Cas.k16 $S, Cas.k17 $S, Cas.k18 $S, Cas.k19 $S, Cas.k20 $S, Cas.k21 $S, Cas.k22 $S, Cas.k23 $S, Cas.k24 $S, Cas.k25 $S, Cas.k26 $S, Cas.k27 $S, Cas.k28 $S, Cas.k29 $S, Cas.k30 $S, Cas.k31 $S, Cas.k32 $S, Cas.k33 $S, Cas.k34 $S, Cas.k35 $S, Cas.k36 $S, Cas.k37 $S, Cas.k38 $S, Cas.k39 $S, Cas.k40 $S, Cas.k41 $S]
  and_intros <;> first
    | linarith
    | exact (Cas.xq_le $S _ _)
    | exact (Cas.xq_le $S _ _).trans (by linarith)))

macro "chn" : tactic => `(tactic| simp only [List.isChain_cons_cons, List.isChain_singleton, and_true])

def w1z : Win S.p S.ok where
  a := (F 0, F 1)
  L := [(F 0, E 1), (E 0, E 1), (E 0, P 1), (P 0, P 1), (P 0, C 1), (P', C 1), (C 0, C 1), (C', C 1), (C', A 1 0), (A'', A 1 0), (A'', B 1 1), (A' 0 0, B 1 1)]
  x₀ := S.xA' 0
  x₁ := S.xC 1
  ne := by simp
  lt := S.o6 0
  chain := by chn; exact ⟨S.f1 0, S.f2 0, S.a1 0, S.a2 0, S.a3 0, S.a4a, S.a4b, S.a5', S.a5'', S.a6 0, S.a11 0, S.a12⟩
  rng := by rngs S 0

def w1s (j : ℕ) : Win S.p S.ok where
  a := (F (j+1), F (j+1+1))
  L := [(F (j+1), E (j+1+1)), (E (j+1), E (j+1+1)), (E (j+1), P (j+1+1)), (P (j+1), P (j+1+1)), (P (j+1), C (j+1+1)), (C (j+1), C (j+1+1)), (C (j+1), A (j+1+1) 0), (A' (j+1) 0, A (j+1+1) 0), (A' (j+1) 0, B (j+1+1) 1)]
  x₀ := S.xA' (j+1)
  x₁ := S.xC (j+1+1)
  ne := by simp
  lt := S.o6 (j+1)
  chain := by chn; exact ⟨S.f1 _, S.f2 _, S.a1 _, S.a2 _, S.a3 (j+1), S.a4 j, S.a5 (j+1), S.a6 (j+1), S.a11 (j+1)⟩
  rng := by rngs S (j+1)

def w1 : ℕ → Win S.p S.ok
  | 0 => S.w1z
  | j+1 => S.w1s j

def w2z : Win S.p S.ok where
  a := (F 0, F 1)
  L := [(F 0, E 1), (E 0, E 1), (E 0, P 1), (P 0, P 1), (C 1, P 1), (C 1, C 2), (C 1, A 2 0), (C 1, A' 1 0), (C 1, A 1 0), (C', A 1 0), (A'', A 1 0), (A'', B 1 1), (A' 0 0, B 1 1)]
  x₀ := S.xC 1
  x₁ := S.xB 1
  ne := by simp
  lt := S.o1 0
  chain := by chn; exact ⟨S.f1 0, S.f2 0, S.a1 0, S.a2 0, S.a7 0, S.a8 0, S.a5 _, S.a6' 0, S.a9 0, S.a10 0, S.a6 0, S.a11 0, S.a12⟩
  rng := by rngs S 0

def w2s (j : ℕ) : Win S.p S.ok where
  a := (F (j+1), F (j+1+1))
  L := [(F (j+1), E (j+1+1)), (E (j+1), E (j+1+1)), (E (j+1), P (j+1+1)), (P (j+1), P (j+1+1)), (C (j+1+1), P (j+1+1)), (C (j+1+1), C (j+1+1+1)), (C (j+1+1), A (j+1+1+1) 0), (C (j+1+1), A' (j+1+1) 0), (C (j+1+1), A (j+1+1) 0), (C (j+1), A (j+1+1) 0), (A' (j+1) 0, A (j+1+1) 0), (A' (j+1) 0, B (j+1+1) 1)]
  x₀ := S.xC (j+1+1)
  x₁ := S.xB (j+1+1)
  ne := by simp
  lt := S.o1 (j+1)
  chain := by chn; exact ⟨S.f1 (j+1), S.f2 (j+1), S.a1 (j+1), S.a2 (j+1), S.a7 (j+1), S.a8 (j+1), S.a5 _, S.a6' (j+1), S.a9 (j+1), S.a10 (j+1), S.a6 (j+1), S.a11 (j+1)⟩
  rng := by rngs S (j+1)

def w2 : ℕ → Win S.p S.ok
  | 0 => S.w2z
  | j+1 => S.w2s j

def w3 (j : ℕ) : Win S.p S.ok where
  a := (F j, F (j+1))
  L := [(F j, E (j+1)), (E j, E (j+1)), (E j, P (j+1)), (P j, P (j+1)), (C (j+1), P (j+1)), (C (j+1), C (j+1+1)), (C (j+1), A (j+1+1) 0), (C (j+1), A' (j+1) 0), (C (j+1), A (j+1) 0), (lc j, A (j+1) 0), (la j, A (j+1) 0), (B (j+1) 1, A (j+1) 0), (B (j+1) 1, B' (j+1) 1)]
  x₀ := S.xB (j+1)
  x₁ := S.xB' (j+1)
  ne := by simp
  lt := S.o2 j
  chain := by chn; exact ⟨S.f1 j, S.f2 j, S.a1 j, S.a2 j, S.a7 j, S.a8 j, S.a5 _, S.a6' j, S.a9 j, S.a10 j, S.a6 j, S.a13 j, S.b7 j 0⟩
  rng := by rngs S j

def w4 (j : ℕ) : Win S.p S.ok where
  a := (F j, F (j+1))
  L := [(F j, E (j+1)), (E j, E (j+1)), (E j, P (j+1)), (P j, P (j+1)), (C (j+1), P (j+1)), (C (j+1), C (j+1+1)), (C (j+1), A (j+1+1) 0), (C (j+1), A' (j+1) 0), (C (j+1), A (j+1) 0), (lc j, A (j+1) 0), (la j, A (j+1) 0), (B (j+1) 1, A (j+1) 0), (B' (j+1) 1, A (j+1) 0), (B' (j+1) 1, A' (j+1) 0), (B' (j+1) 1, A (j+1+1) 1), (B' (j+1) 1, B (j+1+1) 2)]
  x₀ := S.xB' (j+1)
  x₁ := S.xP (j+1)
  ne := by simp
  lt := S.o3 j
  chain := by chn; exact ⟨S.f1 j, S.f2 j, S.a1 j, S.a2 j, S.a7 j, S.a8 j, S.a5 _, S.a6' j, S.a9 j, S.a10 j, S.a6 j, S.a13 j, S.b12 j 0, S.b13 j 0, S.b14 j 0, S.b15 j 0⟩
  rng := by rngs S j

def w5 (j : ℕ) : Win S.p S.ok where
  a := (F j, F (j+1))
  L := [(F j, E (j+1)), (E j, E (j+1)), (P (j+1), E (j+1)), (P (j+1), P (j+1+1)), (P (j+1), C (j+1+1)), (C (j+1), C (j+1+1)), (C (j+1), A (j+1+1) 0), (C (j+1), A' (j+1) 0), (C (j+1), A (j+1) 0), (lc j, A (j+1) 0), (la j, A (j+1) 0), (B (j+1) 1, A (j+1) 0), (B' (j+1) 1, A (j+1) 0), (B' (j+1) 1, A' (j+1) 0), (B' (j+1) 1, A (j+1+1) 1), (B' (j+1) 1, B (j+1+1) 2)]
  x₀ := S.xP (j+1)
  x₁ := S.xA (j+1)
  ne := by simp
  lt := S.o4 j
  chain := by chn; exact ⟨S.f1 j, S.f2 j, S.a2' j, S.a3' (j+1), S.a3 (j+1), S.a4 j, S.a5 _, S.a6' j, S.a9 j, S.a10 j, S.a6 j, S.a13 j, S.b12 j 0, S.b13 j 0, S.b14 j 0, S.b15 j 0⟩
  rng := by rngs S j

def w6 (j : ℕ) : Win S.p S.ok where
  a := (F j, F (j+1))
  L := [(E (j+1), F (j+1)), (E (j+1), E (j+1+1)), (E (j+1), P (j+1+1)), (P (j+1), P (j+1+1)), (P (j+1), C (j+1+1)), (C (j+1), C (j+1+1)), (C (j+1), A (j+1+1) 0), (C (j+1), A' (j+1) 0), (A (j+1) 0, A' (j+1) 0), (B' (j+1) 1, A' (j+1) 0), (B' (j+1) 1, A (j+1+1) 1), (B' (j+1) 1, B (j+1+1) 2)]
  x₀ := S.xA (j+1)
  x₁ := S.xA' (j+1)
  ne := by simp
  lt := S.o5 j
  chain := by chn; exact ⟨S.f3 _, S.f4 _, S.a1 _, S.a2 _, S.a3 (j+1), S.a4 j, S.a5 _, S.a6' _, S.a9' _, S.b13' j 0, S.b14 j 0, S.b15 j 0⟩
  rng := by rngs S j

/-! strips -/
def s1 (j m : ℕ) : Win S.p S.ok where
  a := (q j m, B (j+1) m)
  L := [(q j m, A (j+1) m), (q j (m+1), A (j+1) m), (q j (m+1), B (j+1) (m+1))]
  x₀ := S.xA' j
  x₁ := S.xB (j+1)
  ne := by simp
  lt := S.xA'B j
  chain := by chn; exact ⟨S.b1 _ _, S.b2 _ _, S.b3 _ _⟩
  rng := by rngs S j
def s2 (j m : ℕ) : Win S.p S.ok where
  a := (B (j+1) m, B' (j+1) m)
  L := [(B (j+1) m, A (j+1) m), (q j m, A (j+1) m), (q j (m+1), A (j+1) m), (B (j+1) (m+1), A (j+1) m), (B (j+1) (m+1), B' (j+1) (m+1))]
  x₀ := S.xB (j+1)
  x₁ := S.xB' (j+1)
  ne := by simp
  lt := S.o2 _
  chain := by chn; exact ⟨S.b4 _ _, S.b5 _ _, S.b2 _ _, S.b6 _ _, S.b7 _ _⟩
  rng := by rngs S j
def s3 (j m : ℕ) : Win S.p S.ok where
  a := (B' (j+1) m, B (j+1+1) (2*m))
  L := [(B' (j+1) m, A (j+1+1) (2*m)), (B' (j+1) m, A' (j+1) m), (B' (j+1) m, A (j+1) m), (B (j+1) m, A (j+1) m), (q j m, A (j+1) m),
    (q j (m+1), A (j+1) m), (B (j+1) (m+1), A (j+1) m), (B' (j+1) (m+1), A (j+1) m), (B' (j+1) (m+1), A' (j+1) m),
    (B' (j+1) (m+1), A (j+1+1) (2*m+1)), (B' (j+1) (m+1), B (j+1+1) (2*m+2))]
  x₀ := S.xB' (j+1)
  x₁ := S.xA (j+1)
  ne := by simp
  lt := S.xB'A _
  chain := by
    chn; exact ⟨S.b8 _ _, S.b9 _ _, S.b10 _ _, S.b11 _ _, S.b5 _ _, S.b2 _ _, S.b6 _ _, S.b12 _ _, S.b13 _ _, S.b14 _ _, S.b15 _ _⟩
  rng := by rngs S j
def s4 (j m : ℕ) : Win S.p S.ok where
  a := (B' (j+1) m, B (j+1+1) (2*m))
  L := [(B' (j+1) m, A (j+1+1) (2*m)), (B' (j+1) m, A' (j+1) m), (A (j+1) m, A' (j+1) m), (B' (j+1) (m+1), A' (j+1) m),
    (B' (j+1) (m+1), A (j+1+1) (2*m+1)), (B' (j+1) (m+1), B (j+1+1) (2*m+2))]
  x₀ := S.xA (j+1)
  x₁ := S.xA' (j+1)
  ne := by simp
  lt := S.o5 _
  chain := by chn; exact ⟨S.b8 _ _, S.b9 _ _, S.b10' _ _, S.b13' _ _, S.b14 _ _, S.b15 _ _⟩
  rng := by rngs S j
end Cas
end Crumple.Casc
