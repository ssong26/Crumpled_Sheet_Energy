import Crumple2.CascRows
/-! # Plate vertices of the cascade and orientation of the triangles at the edge -/
open Real Set Filter Topology
noncomputable section
namespace Crumple.Casc

/-- a point of the plate (which does not move) -/
def pl (a b : ℝ) : L5 := ⟨a, b, 0, 0, 0⟩

/-- right-hand side of the line of plate points joined to `C` by an isometric segment -/
def rh (μ ν : ℝ) (C : L5) : ℝ := C.X * C.a + C.Y * C.b + (C.Z ^ 2 + μ * C.Y ^ 2 + ν * C.X ^ 2) / 2
def dt (C D : L5) : ℝ := C.X * D.Y - C.Y * D.X

/-- on the plate, `NN` is affine -/
lemma NN_pl (μ ν a b : ℝ) (C : L5) : NN μ ν (pl a b) C = 2 * (rh μ ν C - (C.X * a + C.Y * b)) := by
  unfold NN pl rh; ring

/-- plate vertex joined to `C` and `D` -/
def PP (μ ν : ℝ) (C D : L5) : L5 :=
  pl ((rh μ ν C * D.Y - rh μ ν D * C.Y) / dt C D) ((C.X * rh μ ν D - D.X * rh μ ν C) / dt C D)

lemma PP_left {μ ν : ℝ} {C D : L5} (h : dt C D ≠ 0) : NN μ ν (PP μ ν C D) C = 0 := by
  unfold PP; rw [NN_pl]
  have : C.X * ((rh μ ν C * D.Y - rh μ ν D * C.Y) / dt C D) + C.Y * ((C.X * rh μ ν D - D.X * rh μ ν C) / dt C D)
      = rh μ ν C * dt C D / dt C D := by unfold dt; ring
  rw [this, mul_div_cancel_right₀ _ h]; ring
lemma PP_right {μ ν : ℝ} {C D : L5} (h : dt C D ≠ 0) : NN μ ν (PP μ ν C D) D = 0 := by
  unfold PP; rw [NN_pl]
  have : D.X * ((rh μ ν C * D.Y - rh μ ν D * C.Y) / dt C D) + D.Y * ((C.X * rh μ ν D - D.X * rh μ ν C) / dt C D)
      = rh μ ν D * dt C D / dt C D := by unfold dt; ring
  rw [this, mul_div_cancel_right₀ _ h]; ring
lemma pl_pl (μ ν a b a' b' : ℝ) : NN μ ν (pl a b) (pl a' b') = 0 := by unfold NN pl; ring

/-- twice the signed area on paper -/
def ar (P Q R : L5) : ℝ := (Q.a - P.a) * (R.b - P.b) - (Q.b - P.b) * (R.a - P.a)

abbrev V4 := Fin 4 → ℝ
/-- data seen by one row: parameters of rows `j, j+1`, edge vertices of rows `j, j+1, j+2` -/
abbrev Dat := (Par × Par) × (V4 × V4 × V4)

def dC (z : Dat) : L5 := CC z.2.1
def dD (z : Dat) : L5 := up (CC z.2.2.1)
def dA (z : Dat) : L5 := A1 (z.1.1 2) (z.1.1 3)
def dA' (z : Dat) : L5 := A2 (z.1.1 4) (z.1.1 5) (z.1.1 6)
def dA2 (z : Dat) : L5 := up (A1 (z.1.1 7) (z.1.1 8))
def dP (z : Dat) : L5 := PP (z.1.1 0) (z.1.1 1) (CC z.2.1) (up (CC z.2.2.1))
def dP' (z : Dat) : L5 := up (PP (z.1.2 0) (z.1.2 1) (CC z.2.2.1) (up (CC z.2.2.2)))

/-- all quantities that have to be positive -/
def pos (z : Dat) : Fin 11 → ℝ :=
  ![-dt (dC z) (dD z), ar (dP z) (dD z) (dC z), ar (dP z) (dP' z) (dD z), ar (dC z) (dA' z) (dA z),
    ar (dC z) (dA2 z) (dA' z), ar (dC z) (dD z) (dA2 z), (dP' z).a - (dP z).a, (dD z).a - (dC z).a,
    (dA' z).a - (dA z).a, (dA2 z).a - (dA' z).a, -(dP z).b]

lemma dt0 : dt (CC 0) (up (CC 0)) ≠ 0 := by
  simp [dt, CC, up]; norm_num

/-- continuity of a lifted point, coordinate by coordinate -/
structure LC {T : Type*} [TopologicalSpace T] (f : T → L5) (x : T) : Prop where
  a : ContinuousAt (fun z => (f z).a) x
  b : ContinuousAt (fun z => (f z).b) x
  X : ContinuousAt (fun z => (f z).X) x
  Y : ContinuousAt (fun z => (f z).Y) x
  Z : ContinuousAt (fun z => (f z).Z) x

section
variable {T : Type*} [TopologicalSpace T] {x : T}
lemma LC.up {f : T → L5} (h : LC f x) : LC (fun z => up (f z)) x :=
  ⟨continuousAt_const.add (continuousAt_const.mul h.a), h.b.div_const 2, continuousAt_const.mul h.X, h.Y.div_const 8,
    h.Z.div_const 4⟩
lemma LC.CC {f : T → V4} (h : ContinuousAt f x) : LC (fun z => CC (f z)) x := by
  have k := continuousAt_pi.1 h
  have k0 := k 0; have k1 := k 1; have k2 := k 2; have k3 := k 3
  constructor <;> simp only [Casc.CC] <;> fun_prop
lemma LC.dt {f g : T → L5} (h : LC f x) (k : LC g x) : ContinuousAt (fun z => Casc.dt (f z) (g z)) x :=
  (h.X.mul k.Y).sub (h.Y.mul k.X)
lemma LC.ar {f g e : T → L5} (h : LC f x) (k : LC g x) (l : LC e x) : ContinuousAt (fun z => Casc.ar (f z) (g z) (e z)) x :=
  ((k.a.sub h.a).mul (l.b.sub h.b)).sub ((k.b.sub h.b).mul (l.a.sub h.a))
lemma LC.rh {f : T → L5} {m n : T → ℝ} (h : LC f x) (hm : ContinuousAt m x) (hn : ContinuousAt n x) :
    ContinuousAt (fun z => Casc.rh (m z) (n z) (f z)) x :=
  ((h.X.mul h.a).add (h.Y.mul h.b)).add
    ((((h.Z.pow 2).add (hm.mul (h.Y.pow 2))).add (hn.mul (h.X.pow 2))).div_const 2)
lemma LC.PP {f g : T → L5} {m n : T → ℝ} (h : LC f x) (k : LC g x) (hm : ContinuousAt m x) (hn : ContinuousAt n x)
    (h0 : Casc.dt (f x) (g x) ≠ 0) : LC (fun z => PP (m z) (n z) (f z) (g z)) x :=
  ⟨(((h.rh hm hn).mul k.Y).sub ((k.rh hm hn).mul h.Y)).div (h.dt k) h0,
    ((h.X.mul (k.rh hm hn)).sub (k.X.mul (h.rh hm hn))).div (h.dt k) h0, continuousAt_const, continuousAt_const,
    continuousAt_const⟩
end

lemma pos_cont : ContinuousAt pos 0 := by
  have e1 : ∀ i, ContinuousAt (fun z : Dat => z.1.1 i) 0 := fun i => by fun_prop
  have e2 : ∀ i, ContinuousAt (fun z : Dat => z.1.2 i) 0 := fun i => by fun_prop
  have cC : LC dC 0 := LC.CC (by fun_prop)
  have cE : LC (fun z : Dat => CC z.2.2.1) 0 := LC.CC (by fun_prop)
  have cF : LC (fun z : Dat => CC z.2.2.2) 0 := LC.CC (by fun_prop)
  have cD : LC dD 0 := cE.up
  have cA : LC dA 0 := ⟨continuousAt_const, continuousAt_const, continuousAt_const, continuousAt_const.add (e1 2),
    continuousAt_const.add (e1 3)⟩
  have cA' : LC dA' 0 := ⟨continuousAt_const.add (e1 4), continuousAt_const, continuousAt_const,
    continuousAt_const.add (e1 5), continuousAt_const.add (e1 6)⟩
  have cA2 : LC dA2 0 := LC.up (f := fun z : Dat => A1 (z.1.1 7) (z.1.1 8))
    ⟨continuousAt_const, continuousAt_const, continuousAt_const, continuousAt_const.add (e1 7), continuousAt_const.add (e1 8)⟩
  have cP : LC dP 0 := cC.PP cD (e1 0) (e1 1) dt0
  have cP' : LC dP' 0 := (cE.PP cF.up (e2 0) (e2 1) dt0).up
  rw [continuousAt_pi]
  intro i
  fin_cases i
  · exact (cC.dt cD).neg
  · exact cP.ar cD cC
  · exact cP.ar cP' cD
  · exact cC.ar cA' cA
  · exact cC.ar cA2 cA'
  · exact cC.ar cD cA2
  · exact cP'.a.sub cP.a
  · exact cD.a.sub cC.a
  · exact cA'.a.sub cA.a
  · exact cA2.a.sub cA'.a
  · exact cP.b.neg

lemma pos_zero (i) : 0 < pos 0 i := by
  fin_cases i <;> simp [pos, ar, dP, dP', dC, dD, dA, dA', dA2, PP, pl, rh, dt, CC, up, A1, A2] <;> norm_num

/-- for small data all of them are bounded below by one constant -/
theorem shape : ∃ c > 0, ∃ r > 0, ∀ z : Dat, ‖z‖ ≤ r → ∀ i, c ≤ pos z i := by
  obtain ⟨c, c0, hc⟩ : ∃ c > 0, ∀ i, c < pos 0 i := by
    refine ⟨(Finset.univ.inf' Finset.univ_nonempty (pos 0)) / 2, ?_, fun i => ?_⟩
    · exact half_pos ((Finset.lt_inf'_iff _).2 fun i _ => pos_zero i)
    · have h1 := Finset.inf'_le (pos 0) (Finset.mem_univ i)
      have h2 : 0 < Finset.univ.inf' Finset.univ_nonempty (pos 0) := (Finset.lt_inf'_iff _).2 fun i _ => pos_zero i
      linarith
  have h : ∀ᶠ z in 𝓝 (0 : Dat), ∀ i, c < pos z i := by
    rw [eventually_all]; intro i
    exact ((continuousAt_pi.1 pos_cont) i).eventually_const_lt (hc i)
  obtain ⟨δ, δ0, hδ⟩ := Metric.eventually_nhds_iff.1 h
  exact ⟨c, c0, δ/2, by positivity, fun z hz i => (hδ (by rw [dist_zero_right]; linarith) i).le⟩
end Crumple.Casc
#print axioms Crumple.Casc.shape
