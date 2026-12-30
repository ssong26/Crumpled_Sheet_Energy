import Crumple2.RdC
/-! # The special creases at the edge of the hole: limits -/
open Real Set Filter Topology MeasureTheory
noncomputable section
namespace Crumple.Casc
open Crumple Crumple.Star

lemma TL.cD {T : Type*} {F : Filter T} {f g : T → L5} {P Q : L5} (h : TL F f P) (k : TL F g Q) (d : Q.a - P.a ≠ 0) :
    TL F (fun z => cD (f z) (g z)) (cD P Q) :=
  ⟨tendsto_const_nhds, (k.b.sub h.b).div (k.a.sub h.a) d, (k.X.sub h.X).div (k.a.sub h.a) d, (k.Y.sub h.Y).div (k.a.sub h.a) d, (k.Z.sub h.Z).div (k.a.sub h.a) d⟩
lemma TL.cN {T : Type*} {F : Filter T} {f g : T → L5} {P Q : L5} (h : TL F f P) (k : TL F g Q) (d : Q.b - P.b ≠ 0) :
    TL F (fun z => cN (f z) (g z)) (cN P Q) :=
  ⟨tendsto_const_nhds, tendsto_const_nhds, (k.X.sub h.X).div (k.b.sub h.b) d, (k.Y.sub h.Y).div (k.b.sub h.b) d, (k.Z.sub h.Z).div (k.b.sub h.b) d⟩
/-- left and right end points in the coordinates of row `1` -/
def eU (z : ZZ) : ℕ → L5
  | 0 => eE | 1 => eP z | 2 => eP' z | 3 => eC z | 4 => eC' z | 5 => eA'' z | _ => eA' z 2
def eW (z : ZZ) : ℕ → L5
  | 0 => qE | 1 => qP z | 2 => qC z | 3 => qC z | 4 => qA z 1 | 5 => qA z 1 | _ => qB z 2
def Ul : ℕ → L5
  | 0 => ⟨1/8, -2, 0, 0, 0⟩ | 1 => ⟨1/8, -751/888, 0, 0, 0⟩ | 2 => ⟨1/8, -1761/12728, 1679/79550, -73/5160, 73/516⟩ | 3 => ⟨1/8, 3/8, 299/2775, -1/20, 1/3⟩
  | 4 => ⟨1/8, 31/56, 58/259, -3/28, 10/21⟩ | 5 => ⟨1/8, 67/74, 3/37, -67/592, 365/888⟩ | _ => ⟨1/8, 1, 3/37, -1/8, 11/24⟩
def Wl : ℕ → ℝ
  | 0 => 1/8+15/64 | 1 => 1/8+665/3312 | 2 => 1/8+5/64 | 3 => 1/8+5/64 | 4 => 1/8+15/64 | 5 => 1/8+15/64 | _ => 1/8+25/192
def Dl : ℕ → L5
  | 0 => ⟨1, 64/15, 0, 0, 0⟩ | 1 => ⟨1, 276/185, 0, 0, 0⟩ | 2 => ⟨1, 45908/7955, 25392/198875, -92/1075, 184/215⟩ | 3 => ⟨1, -4/5, -368/375, 28/75, -8/5⟩
  | 4 => ⟨1, -8/35, -64/105, 4/21, -8/7⟩ | 5 => ⟨1, -64/37, 0, 8/37, -32/37⟩ | _ => ⟨1, 0, 0, 0, 0⟩
def Nl : ℕ → L5
  | 0 => ⟨0, 1, 0, 0, 0⟩ | 1 => ⟨0, 1, 138/4625, -1/50, 1/5⟩ | 2 => ⟨0, 1, 41354/245025, -1369/19602, 37/99⟩ | 3 => ⟨0, 1, 244/375, -8/25, 4/5⟩
  | 4 => ⟨0, 1, -296/729, -25/1458, -5/27⟩ | _ => ⟨0, 1, 0, -1/8, 1/2⟩
lemma TL.up_ {T : Type*} {F : Filter T} {f : T → L5} {P Q : L5} (h : TL F f P) (e : Casc.up P = Q) : TL F (fun z => Casc.up (f z)) Q := e ▸ h.up
/-- limits of the end points -/
lemma tU : ∀ i ≤ 6, TL FF (fun z => up (eU z i)) (Ul i) := by
  intro i hi
  have c1 := TL.cut t_pP t_qP (by rw [P00_eq]; unfold dn pl; norm_num)
  have c2 := TL.cut t_pP t_qC (by rw [P00_eq]; unfold dn pl CC; norm_num)
  have c3 := TL.cut t_pC t_qC (by unfold dn CC; norm_num)
  have c4 := TL.cut t_pC (t_qA 1) (by unfold dn CC rl; norm_num)
  have c5 := TL.cut (t_pA' 2) (t_qA 1) (by unfold rl; norm_num)
  have c6 := TL.cut (t_pA' 2) (t_qB 2) (by unfold rl; norm_num)
  interval_cases i
  · exact (TL.const eE).up_ (by unfold up eE pl Ul; ext <;> simp only <;> norm_num)
  · exact c1.up_ (by rw [P00_eq]; unfold up cut lp dn pl Ul; ext <;> simp only <;> norm_num)
  · exact c2.up_ (by rw [P00_eq]; unfold up cut lp dn pl CC Ul; ext <;> simp only [Pi.zero_apply] <;> norm_num)
  · exact c3.up_ (by unfold up cut lp dn CC Ul; ext <;> simp only [Pi.zero_apply] <;> norm_num)
  · exact c4.up_ (by unfold up cut lp dn CC rl Ul; ext <;> simp only [Pi.zero_apply] <;> norm_num)
  · exact c5.up_ (by unfold up cut lp rl Ul; ext <;> simp only <;> norm_num)
  · exact c6.up_ (by unfold up cut lp rl Ul; ext <;> simp only <;> norm_num)
/-- limits of the right end points -/
def Wq : ℕ → L5
  | 0 => pl 0 (-2) | 1 => pl (-89/2208) (-485/444) | 2 => CC 0 | 3 => CC 0 | 4 => rl 0 1 (40/37) (1/3) | 5 => rl 0 1 (40/37) (1/3) | _ => rl (-1/8) 2 (40/37) (-1/6)
lemma tW : ∀ i ≤ 6, TL FF (fun z => up (eW z i)) (up (Wq i)) := by
  intro i hi
  interval_cases i
  exacts [(TL.const _).up, (t_qP.congr P00_eq).up, t_qC.up, t_qC.up, (t_qA 1).up, (t_qA 1).up, (t_qB 2).up]
lemma tD : ∀ i ≤ 6, TL FF (fun z => cD (up (eU z i)) (up (eW z i))) (Dl i) := by
  intro i hi
  have k : ∀ i ≤ 6, (up (Wq i)).a - (Ul i).a ≠ 0 ∧ cD (Ul i) (up (Wq i)) = Dl i := by
    intro i hi
    interval_cases i <;> refine ⟨by unfold up Wq Ul; norm_num [pl, CC, rl], ?_⟩ <;> unfold cD up Wq Ul Dl <;> ext <;> norm_num [pl, CC, rl]
  exact ((tU i hi).cD (tW i hi) (k i hi).1).congr (k i hi).2
lemma tN : ∀ i ≤ 5, TL FF (fun z => cN (up (eU z i)) (up (eU z (i+1)))) (Nl i) := by
  intro i hi
  have k : ∀ i ≤ 5, (Ul (i+1)).b - (Ul i).b ≠ 0 ∧ cN (Ul i) (Ul (i+1)) = Nl i := by
    intro i hi
    interval_cases i <;> refine ⟨by unfold Ul; norm_num, ?_⟩ <;> unfold cN Ul Nl <;> ext <;> norm_num
  exact ((tU i (by omega)).cN (tU (i+1) (by omega)) (k i hi).1).congr (k i hi).2
/-- the special creases are close to the limit -/
structure LN (z : ZZ) : Prop where
  U : ∀ i ≤ 6, Near (1/1000) (up (eU z i)) (Ul i)
  W : ∀ i ≤ 6, |(up (eW z i)).a - Wl i| ≤ 1/1000
  D : ∀ i ≤ 6, Near (1/1000) (cD (up (eU z i)) (up (eW z i))) (Dl i)
  N : ∀ i ≤ 5, Near (1/1000) (cN (up (eU z i)) (up (eU z (i+1)))) (Nl i)
theorem ln_ev : ∀ᶠ z in FF, LN z := by
  have f : ∀ {Q : ℕ → ZZ → Prop} (n : ℕ), (∀ i ≤ n, ∀ᶠ z in FF, Q i z) → ∀ᶠ z in FF, ∀ i ≤ n, Q i z := fun n h => by
    have := (Set.finite_Iic n).eventually_all.2 (fun i hi => h i hi); simpa using this
  have w : ∀ i ≤ 6, (up (Wq i)).a = Wl i := by
    intro i hi; interval_cases i <;> unfold up Wq Wl <;> norm_num [pl, CC, rl]
  filter_upwards [f 6 fun i h => (tU i h).near (show (0:ℝ) < 1/1000 by norm_num), f 6 fun i h => (tW i h).near (show (0:ℝ) < 1/1000 by norm_num),
    f 6 fun i h => (tD i h).near (show (0:ℝ) < 1/1000 by norm_num), f 5 fun i h => (tN i h).near (show (0:ℝ) < 1/1000 by norm_num)] with z h1 h2 h3 h4
  exact ⟨h1, fun i h => by rw [← w i h]; exact (h2 i h).1, h3, h4⟩
end Crumple.Casc
