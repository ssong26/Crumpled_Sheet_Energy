import Crumple2.Kas
/-! # Row coordinates of all neighbours of a vertex, and their limits -/
open Real Set Filter Topology MeasureTheory
noncomputable section
namespace Crumple.Casc

section
variable (z : ZZ) (k : ℝ)
def qA : L5 := ring z.1 (rm z.1) (k*z.1) 0 k (40/37)
def qA' : L5 := ring z.1 (rv (z.1/2)) (k*z.1) (aA' z.1 z.2.1) k (3/37)
def qB : L5 := ring z.1 (rv z.1) (k*z.1) (aB z.1 z.2.1) k (40/37)
def qB' : L5 := ring z.1 (rv (z.1/2)) (k*z.1) (aB' z.1 z.2.1) k (3/37)
def nA : L5 := ring z.1 (rm (z.1/2)) (k*z.1) (23/64) k (3/37)
def nB : L5 := ring z.1 (rv (z.1/2)) (k*z.1) (23/64 + 5/6 * aB (1/2*z.1) (9/100*z.2.1)) k (3/37)
def pA' : L5 := ring z.1 (rv z.1) (k*z.1) ((aA' (2*z.1) (100/9*z.2.1) - 23/64)*(6/5)) k (40/37)
def pB' : L5 := ring z.1 (rv z.1) (k*z.1) ((aB' (2*z.1) (100/9*z.2.1) - 23/64)*(6/5)) k (40/37)
def qC : L5 := CC (z.2.2 1)
def nC : L5 := up (CC (z.2.2 2))
def pC : L5 := dn (CC (z.2.2 0))
def qP : L5 := PP (z.1^2) z.2.1 (CC (z.2.2 1)) (up (CC (z.2.2 2)))
def nP : L5 := up (PP ((1/2*z.1)^2) (9/100*z.2.1) (CC (z.2.2 2)) (up (CC (z.2.2 3))))
def pP : L5 := dn (PP ((2*z.1)^2) (100/9*z.2.1) (CC (z.2.2 0)) (up (CC (z.2.2 1))))
def qE : L5 := pl 0 (-2)
def nE : L5 := up (pl 0 (-2))
def pE : L5 := dn (pl 0 (-2))
end
/-- the left end points of row `0`, in the coordinates of row `1` -/
def cut (u w : L5) : L5 := lp ((-9/32 - u.a)/(w.a - u.a)) u w
def eE : L5 := pl (-9/32) (-4)
def eP (z : ZZ) : L5 := cut (pP z) (qP z)
def eP' (z : ZZ) : L5 := cut (pP z) (qC z)
def eC (z : ZZ) : L5 := cut (pC z) (qC z)
def eC' (z : ZZ) : L5 := cut (pC z) (qA z 1)
def eA'' (z : ZZ) : L5 := cut (pA' z 2) (qA z 1)
/-- end points in the bent part, turned back by the height `y` -/
def eA' (z : ZZ) (k : ℝ) : L5 := cut (pA' z k) (qB z k)
def eB' (z : ZZ) (k : ℝ) : L5 := cut (pB' z k) (qB z k)

section
variable (k : ℝ)
lemma t_qA : TL FF (fun z => qA z k) (rl 0 k (40/37) (1/3)) := TL_ring ze_rm tendsto_const_nhds k _
lemma ab1 {f : ℝ → ℝ → ℝ} {x : ℝ} (h : Tendsto (fun q : ℝ × ℝ => f q.1 q.2) (𝓝[>] 0 ×ˢ 𝓝 0) (𝓝 x)) : Tendsto (fun z : ZZ => f z.1 z.2.1) FF (𝓝 x) := by
  have := FF_ab h (c := 1) (d := 1) one_pos; simpa using this
lemma t_qA' : TL FF (fun z => qA' z k) (rl (9/128) k (3/37) (-1/6/4)) := TL_ring ze_rv.half (ab1 aA'_l) k _
lemma t_qB : TL FF (fun z => qB z k) (rl (-1/8) k (40/37) (-1/6)) := TL_ring ze_rv (ab1 aB_l) k _
lemma t_qB' : TL FF (fun z => qB' z k) (rl (-15/128) k (3/37) (-1/6/4)) := TL_ring ze_rv.half (ab1 aB'_l) k _
lemma t_nA : TL FF (fun z => nA z k) (rl (23/64) k (3/37) (1/3/4)) := TL_ring ze_rm.half tendsto_const_nhds k _
lemma t_nB : TL FF (fun z => nB z k) (rl (23/64 + 5/6*(-1/8)) k (3/37) (-1/6/4)) :=
  TL_ring ze_rv.half (((FF_ab aB_l (by norm_num)).const_mul _).const_add _) k _
lemma t_pA' : TL FF (fun z => pA' z k) (rl ((9/128 - 23/64)*(6/5)) k (40/37) (-1/6)) :=
  TL_ring ze_rv (((FF_ab aA'_l (by norm_num)).sub_const _).mul_const _) k _
lemma t_pB' : TL FF (fun z => pB' z k) (rl ((-15/128 - 23/64)*(6/5)) k (40/37) (-1/6)) :=
  TL_ring ze_rv (((FF_ab aB'_l (by norm_num)).sub_const _).mul_const _) k _
end
lemma t_c (i : Fin 4) : TL FF (fun z : ZZ => CC (z.2.2 i)) (CC 0) := TL.CC (FF_u i)
lemma t_qC : TL FF qC (CC 0) := t_c 1
lemma t_nC : TL FF nC (up (CC 0)) := (t_c 2).up
lemma t_pC : TL FF pC (dn (CC 0)) := (t_c 0).dn
lemma FF_m (c : ℝ) : Tendsto (fun z : ZZ => (c*z.1)^2) FF (𝓝 0) := by
  have := (FF_b0.const_mul c).pow 2; simpa using this
lemma FF_m1 : Tendsto (fun z : ZZ => z.1^2) FF (𝓝 0) := by simpa using FF_b0.pow 2
lemma FF_nc (c : ℝ) : Tendsto (fun z : ZZ => c*z.2.1) FF (𝓝 0) := by simpa using FF_n.const_mul c
lemma dtC : dt (CC 0) (up (CC 0)) ≠ 0 := by unfold dt up CC; simp only [Pi.zero_apply]; norm_num
def P00 : L5 := PP 0 0 (CC 0) (up (CC 0))
lemma t_qP : TL FF qP P00 := TL.PP FF_m1 FF_n (t_c 1) (t_c 2).up dtC
lemma t_nP : TL FF nP (up P00) := (TL.PP (FF_m _) (FF_nc _) (t_c 2) (t_c 3).up dtC).up
lemma t_pP : TL FF pP (dn P00) := (TL.PP (FF_m _) (FF_nc _) (t_c 0) (t_c 1).up dtC).dn
lemma TL.cut {T : Type*} {F : Filter T} {f g : T → L5} {P Q : L5} (h : TL F f P) (k : TL F g Q) (hd : Q.a - P.a ≠ 0) :
    TL F (fun z => cut (f z) (g z)) (cut P Q) := TL.lp (TL.par h k hd) h k
lemma P00_eq : P00 = pl (-89/2208) (-485/444) := by
  unfold P00 PP pl rh dt up CC; simp only [Pi.zero_apply]; ext <;> simp only <;> norm_num
/-- limit stars: inequalities, injectivity -/
structure LimT (n : ℕ) [NeZero n] (re : Fin n → Prop) (P : Fin n → L5) (X Y Z : ℝ) : Prop where
  S : Star.LimS (Fin n) (Equiv.addRight 1) re P X Y Z
  inj : ∀ u v, u ≠ v → (P u).a ≠ (P v).a ∨ (P u).b ≠ (P v).b
  ex : ∃ v, re v
/-- the star with these rays -/
def stq {n : ℕ} [NeZero n] (re : Fin n → Prop) (Q : Fin n → L5) : Star := ⟨Fin n, Equiv.addRight 1, Q, fun _ => 1, re⟩
/-- what is needed to make a vertex -/
structure OK {n : ℕ} [NeZero n] (re : Fin n → Prop) (c : ℝ) (Q : Fin n → L5) (θ : ℝ) : Prop where
  ar : ∀ v : Fin n, 0 < (Q v).a * (Q (v+1)).b - (Q v).b * (Q (v+1)).a
  inj : ∀ u v, (Q u).a = (Q v).a → (Q u).b = (Q v).b → u = v
  cls : ∀ l, 1 ≤ l → (stq re Q).Val θ l → (∀ v, ¬ re v → Star.nn (stq re Q) θ l v = 0) → (stq re Q).Cls c θ l
theorem LimT.ev {n : ℕ} [NeZero n] {re : Fin n → Prop} {P : Fin n → L5} {X Y Z : ℝ} (H : LimT n re P X Y Z) {Q : Fin n → ZZ → L5}
    (t : ∀ i, TL FF (Q i) (P i)) : ∃ c > 0, c ≤ 1 ∧ ∀ᶠ z in FF, OK re c (fun i => Q i z) z.1 := by
  obtain ⟨c, c0, c1, δ, d0, h⟩ := H.S.cls one_pos le_rfl H.ex
  refine ⟨c, c0, c1, ?_⟩
  have e1 := Filter.eventually_all.2 fun i => (t i).near d0
  have e2 : ∀ᶠ z in FF, ∀ v : Fin n, 0 < (Q v z).a * (Q (v+1) z).b - (Q v z).b * (Q (v+1) z).a :=
    Filter.eventually_all.2 fun v => (((t v).a.mul (t (v+1)).b).sub ((t v).b.mul (t (v+1)).a)).eventually_const_lt (H.S.ar v)
  have e3 : ∀ᶠ z in FF, ∀ u v : Fin n, u ≠ v → (Q u z).a ≠ (Q v z).a ∨ (Q u z).b ≠ (Q v z).b := by
    refine Filter.eventually_all.2 fun u => Filter.eventually_all.2 fun v => ?_
    by_cases e : u = v
    · exact Eventually.of_forall fun z k => absurd e k
    · rcases H.inj u v e with k | k
      · have := ((t u).a.sub (t v).a).eventually_ne (sub_ne_zero.2 k)
        filter_upwards [this] with z hz _ using Or.inl (sub_ne_zero.1 hz)
      · have := ((t u).b.sub (t v).b).eventually_ne (sub_ne_zero.2 k)
        filter_upwards [this] with z hz _ using Or.inr (sub_ne_zero.1 hz)
  have e4 : ∀ᶠ z in FF, z.1 ≤ δ := FF_b0.eventually_le_const d0
  filter_upwards [e1, e2, e3, e4] with z h1 h2 h3 h4
  refine ⟨h2, fun u v a b => ?_, fun l hl hv hf => h _ _ _ h1 hl h4 hv hf⟩
  by_contra k; rcases h3 u v k with h | h; exacts [h a, h b]
end Crumple.Casc
