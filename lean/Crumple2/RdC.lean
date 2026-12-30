import Crumple2.RdB
/-! # Lists of rungs from pairs of neighbours -/
open Real Set Filter Topology MeasureTheory
noncomputable section
namespace Crumple
open Casc Crumple.Star
/-- the data of a list of rungs -/
structure RL where
  U : ℕ → L5
  D : ℕ → L5
  N : ℕ → L5
  w : ℕ → ℝ
  g : ℕ → ℝ
  m : ℕ → ℝ
  r : ℕ → Prop
  qa : ℕ → Option (ℝ × ℝ)
  qb : ℕ → Option (ℝ × ℝ)
namespace RL
abbrev ok (L : RL) (B b l : ℝ) (K : E2 → E3) (T : E2 → E2 → E2 → Prop) (n : ℕ) : Prop := RD B b l K T n L.U L.D L.N L.w L.g L.m L.r L.qa L.qb
def sh (L : RL) (k : ℕ) : RL := ⟨fun i => L.U (k+i), fun i => L.D (k+i), fun i => L.N (k+i), fun i => L.w (k+i), fun i => L.g (k+i), fun i => L.m (k+i),
  fun i => L.r (k+i), fun i => L.qa (k+i), fun i => L.qb (k+i)⟩
variable {L L' : RL} {B b l : ℝ} {K : E2 → E3} {T : E2 → E2 → E2 → Prop} {n : ℕ}
lemma ok.sh (H : L.ok B b l K T n) {k n' : ℕ} (h : k + n' ≤ n) : (L.sh k).ok B b l K T n' where
  B2 := H.B2
  Ua := fun i q => H.Ua (k+i) (by omega)
  UB := fun i q => H.UB (k+i) (by omega)
  Da := fun i q => H.Da (k+i) (by omega)
  DB := fun i q => H.DB (k+i) (by omega)
  Na := fun i q => H.Na (k+i) (by omega)
  Nb := fun i q => H.Nb (k+i) (by omega)
  NB := fun i q => H.NB (k+i) (by omega)
  qD := fun i q => H.qD (k+i) (by omega)
  qN := fun i q => H.qN (k+i) (by omega)
  DN := fun i q => H.DN (k+i) (by omega)
  DN' := fun i q => H.DN' (k+i) (by omega)
  f1 := fun i q => H.f1 (k+i) (by omega)
  f0 := fun i q => H.f0 (k+i) (by omega)
  f2 := fun i q => H.f2 (k+i) (by omega)
  w0 := fun i q => H.w0 (k+i) (by omega)
  wB := fun i q => H.wB (k+i) (by omega)
  gB := fun i q => H.gB (k+i) (by omega)
  mB := fun i q => H.mB (k+i) (by omega)
  win := fun i q => H.win (k+i) (by omega)
  nU := fun i q => H.nU (k+i) (by omega)
  nD := fun i q => H.nD (k+i) (by omega)
  kU := fun i q => H.kU (k+i) (by omega)
  kS := fun i q => H.kS (k+i) (by omega)
  ta0 := fun i q => H.ta0 (k+i) (by omega)
  ta1 := fun i q => H.ta1 (k+i) (by omega)
  tb0 := fun i q => H.tb0 (k+i) (by omega)
  tb1 := fun i q => H.tb1 (k+i) (by omega)
theorem of_pairs (n2 : 2 ≤ n) (H : ∀ i, i+1 < n → (L.sh i).ok B b l K T 2) : L.ok B b l K T n := by
  have a : ∀ {Q : ℕ → Prop}, (∀ i, i+1 < n → Q (i+0)) → (∀ i, i+1 < n → Q (i+1)) → ∀ i < n, Q i := fun {Q} h h' i q => by
    rcases i with _ | i
    · exact h 0 (by omega)
    · exact h' i q
  have a' : ∀ {Q : ℕ → Prop}, (∀ i, i+1 < n → Q (i+0)) → (∀ i, i+1 < n → Q (i+1)) → (∀ i, i+1 < n → Q (i+2)) → ∀ i ≤ n, Q i := fun {Q} h h' h2 i q => by
    rcases i with _ | _ | i
    · exact h 0 (by omega)
    · exact h' 0 (by omega)
    · exact h2 i (by omega)
  exact
  { B2 := (H 0 (by omega)).B2
    Ua := a (fun i q => (H i q).Ua 0 (by omega)) (fun i q => (H i q).Ua 1 (by omega))
    UB := a (fun i q => (H i q).UB 0 (by omega)) (fun i q => (H i q).UB 1 (by omega))
    Da := a (fun i q => (H i q).Da 0 (by omega)) (fun i q => (H i q).Da 1 (by omega))
    DB := a (fun i q => (H i q).DB 0 (by omega)) (fun i q => (H i q).DB 1 (by omega))
    Na := a' (fun i q => (H i q).Na 0 (by omega)) (fun i q => (H i q).Na 1 (by omega)) (fun i q => (H i q).Na 2 (by omega))
    Nb := a' (fun i q => (H i q).Nb 0 (by omega)) (fun i q => (H i q).Nb 1 (by omega)) (fun i q => (H i q).Nb 2 (by omega))
    NB := a' (fun i q => (H i q).NB 0 (by omega)) (fun i q => (H i q).NB 1 (by omega)) (fun i q => (H i q).NB 2 (by omega))
    qD := a (fun i q => (H i q).qD 0 (by omega)) (fun i q => (H i q).qD 1 (by omega))
    qN := a' (fun i q => (H i q).qN 0 (by omega)) (fun i q => (H i q).qN 1 (by omega)) (fun i q => (H i q).qN 2 (by omega))
    DN := a (fun i q => (H i q).DN 0 (by omega)) (fun i q => (H i q).DN 1 (by omega))
    DN' := a (fun i q => (H i q).DN' 0 (by omega)) (fun i q => (H i q).DN' 1 (by omega))
    f1 := a (fun i q => (H i q).f1 0 (by omega)) (fun i q => (H i q).f1 1 (by omega))
    f0 := a (fun i q => (H i q).f0 0 (by omega)) (fun i q => (H i q).f0 1 (by omega))
    f2 := a (fun i q => (H i q).f2 0 (by omega)) (fun i q => (H i q).f2 1 (by omega))
    w0 := a (fun i q => (H i q).w0 0 (by omega)) (fun i q => (H i q).w0 1 (by omega))
    wB := a (fun i q => (H i q).wB 0 (by omega)) (fun i q => (H i q).wB 1 (by omega))
    gB := fun i q => (H i q).gB 0 (by omega)
    mB := fun i q => (H i q).mB 0 (by omega)
    win := fun i q => (H i q).win 0 (by omega)
    nU := fun i q => (H i q).nU 0 (by omega)
    nD := fun i q => (H i q).nD 0 (by omega)
    kU := a (fun i q => (H i q).kU 0 (by omega)) (fun i q => (H i q).kU 1 (by omega))
    kS := fun i q => (H i q).kS 0 (by omega)
    ta0 := fun i q => (H i q).ta0 0 (by omega)
    ta1 := fun i q => (H i q).ta1 0 (by omega)
    tb0 := fun i q => (H i q).tb0 0 (by omega)
    tb1 := fun i q => (H i q).tb1 0 (by omega) }
/-- agreement of two lists on the first pair -/
structure Eq2 (L L' : RL) : Prop where
  U0 : L.U 0 = L'.U 0
  U1 : L.U 1 = L'.U 1
  D0 : L.D 0 = L'.D 0
  D1 : L.D 1 = L'.D 1
  N0 : L.N 0 = L'.N 0
  N1 : L.N 1 = L'.N 1
  N2 : L.N 2 = L'.N 2
  w0 : L.w 0 = L'.w 0
  w1 : L.w 1 = L'.w 1
  g0 : L.g 0 = L'.g 0
  m0 : L.m 0 = L'.m 0
  r0 : L.r 0 = L'.r 0
  r1 : L.r 1 = L'.r 1
  a0 : L.qa 0 = L'.qa 0
  b1 : L.qb 1 = L'.qb 1
lemma ok.congr (H : L'.ok B b l K T 2) (E : Eq2 L L') : L.ok B b l K T 2 := by
  have c : ∀ {Q : ℕ → Prop}, Q 0 → Q 1 → ∀ i < 2, Q i := fun h h' i q => by
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    exacts [h, h']
  have c' : ∀ {Q : ℕ → Prop}, Q 0 → Q 1 → Q 2 → ∀ i ≤ 2, Q i := fun h h' h2 i q => by
    obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    exacts [h, h', h2]
  have d : ∀ {Q : ℕ → Prop}, Q 0 → ∀ i, i+1 < 2 → Q i := fun h i q => by
    obtain rfl : i = 0 := by omega
    exact h
  obtain ⟨U0, U1, D0, D1, N0, N1, N2, w0, w1, g0, m0, r0, r1, a0, b1⟩ := E
  exact
  { B2 := H.B2
    Ua := c (by rw [U0]; exact H.Ua 0 (by omega)) (by rw [U1]; exact H.Ua 1 (by omega))
    UB := c (by rw [U0]; exact H.UB 0 (by omega)) (by rw [U1]; exact H.UB 1 (by omega))
    Da := c (by rw [D0]; exact H.Da 0 (by omega)) (by rw [D1]; exact H.Da 1 (by omega))
    DB := c (by rw [D0]; exact H.DB 0 (by omega)) (by rw [D1]; exact H.DB 1 (by omega))
    Na := c' (by rw [N0]; exact H.Na 0 (by omega)) (by rw [N1]; exact H.Na 1 (by omega)) (by rw [N2]; exact H.Na 2 (by omega))
    Nb := c' (by rw [N0]; exact H.Nb 0 (by omega)) (by rw [N1]; exact H.Nb 1 (by omega)) (by rw [N2]; exact H.Nb 2 (by omega))
    NB := c' (by rw [N0]; exact H.NB 0 (by omega)) (by rw [N1]; exact H.NB 1 (by omega)) (by rw [N2]; exact H.NB 2 (by omega))
    qD := c (by rw [D0]; exact H.qD 0 (by omega)) (by rw [D1]; exact H.qD 1 (by omega))
    qN := c' (by rw [N0]; exact H.qN 0 (by omega)) (by rw [N1]; exact H.qN 1 (by omega)) (by rw [N2]; exact H.qN 2 (by omega))
    DN := c (by rw [D0, N0]; exact H.DN 0 (by omega)) (by rw [D1, N1]; exact H.DN 1 (by omega))
    DN' := c (by rw [D0, N1]; exact H.DN' 0 (by omega)) (by rw [D1, N2]; exact H.DN' 1 (by omega))
    f1 := c (by rw [N0, N1, r0]; exact H.f1 0 (by omega)) (by rw [N1, N2, r1]; exact H.f1 1 (by omega))
    f0 := c (by rw [N0, N1, r0]; exact H.f0 0 (by omega)) (by rw [N1, N2, r1]; exact H.f0 1 (by omega))
    f2 := c (by rw [N0, N1, D0]; exact H.f2 0 (by omega)) (by rw [N1, N2, D1]; exact H.f2 1 (by omega))
    w0 := c (by rw [w0]; exact H.w0 0 (by omega)) (by rw [w1]; exact H.w0 1 (by omega))
    wB := c (by rw [w0]; exact H.wB 0 (by omega)) (by rw [w1]; exact H.wB 1 (by omega))
    gB := d (by rw [g0]; exact H.gB 0 (by omega))
    mB := d (by rw [m0]; exact H.mB 0 (by omega))
    win := d (by rw [m0, g0]; exact H.win 0 (by omega))
    nU := d (by rw [U1, U0, D0, g0, N1]; exact H.nU 0 (by omega))
    nD := d (by rw [D1, D0, m0, N1]; exact H.nD 0 (by omega))
    kU := c (by rw [U0]; exact H.kU 0 (by omega)) (by rw [U1]; exact H.kU 1 (by omega))
    kS := d (by rw [U0, D0, g0, N1]; exact H.kS 0 (by omega))
    ta0 := d (by rw [r0, a0, U0, U1, D0, N0, w0]; exact H.ta0 0 (by omega))
    ta1 := d (by rw [r0, a0, U0, U1, D0, N0, N1, w0]; exact H.ta1 0 (by omega))
    tb0 := d (by rw [r1, b1, U0, U1, D1, N1, w1]; exact H.tb0 0 (by omega))
    tb1 := d (by rw [r1, b1, U0, U1, D1, N1, w1]; exact H.tb1 0 (by omega)) }
/-- two lists with a common rung `n₁ - 1` -/
def gl (n₁ : ℕ) (L₁ L₂ : RL) : RL where
  U := fun i => if i < n₁ then L₁.U i else L₂.U (i+1-n₁)
  D := fun i => if i < n₁ then L₁.D i else L₂.D (i+1-n₁)
  N := fun i => if i ≤ n₁ then L₁.N i else L₂.N (i+1-n₁)
  w := fun i => if i < n₁ then L₁.w i else L₂.w (i+1-n₁)
  g := fun i => if i+1 < n₁ then L₁.g i else L₂.g (i+1-n₁)
  m := fun i => if i+1 < n₁ then L₁.m i else L₂.m (i+1-n₁)
  r := fun i => if i < n₁ then L₁.r i else L₂.r (i+1-n₁)
  qa := fun i => if i+1 < n₁ then L₁.qa i else L₂.qa (i+1-n₁)
  qb := fun i => if i < n₁ then L₁.qb i else L₂.qb (i+1-n₁)
theorem gl_ok {n₁ n₂ : ℕ} {L₁ L₂ : RL} (H₁ : L₁.ok B b l K T n₁) (H₂ : L₂.ok B b l K T n₂) (h₁ : 2 ≤ n₁) (h₂ : 2 ≤ n₂) (eU : L₁.U (n₁-1) = L₂.U 0) (eD : L₁.D (n₁-1) = L₂.D 0)
    (eN : L₁.N (n₁-1) = L₂.N 0) (eN' : L₁.N n₁ = L₂.N 1) (ew : L₁.w (n₁-1) = L₂.w 0) (er : L₁.r (n₁-1) = L₂.r 0) : (gl n₁ L₁ L₂).ok B b l K T (n₁+n₂-1) := by
  refine of_pairs (by omega) fun i hi => ?_
  by_cases h : i + 1 < n₁
  · refine (H₁.sh (k := i) (n' := 2) (by omega)).congr ?_
    constructor <;> simp only [gl, sh] <;> first | rw [if_pos (by omega)] | skip
  · refine (H₂.sh (k := i+1-n₁) (n' := 2) (by omega)).congr ?_
    have e : i + 1 + 1 - n₁ = i+1-n₁+1 := by omega
    have e2 : i + 2 + 1 - n₁ = i+1-n₁+2 := by omega
    by_cases k : i + 1 = n₁
    · have z : i + 1 - n₁ = 0 := by omega
      have y : i = n₁ - 1 := by omega
      constructor <;> simp only [gl, sh, add_zero, e, e2]
      · rw [if_pos (by omega), z, y, eU]
      · rw [if_neg (by omega)]
      · rw [if_pos (by omega), z, y, eD]
      · rw [if_neg (by omega)]
      · rw [if_pos (by omega), z, y, eN]
      · rw [if_pos (by omega), z, k, eN']
      · rw [if_neg (by omega)]
      · rw [if_pos (by omega), z, y, ew]
      · rw [if_neg (by omega)]
      · rw [if_neg (by omega)]
      · rw [if_neg (by omega)]
      · rw [if_pos (by omega), z, y, er]
      · rw [if_neg (by omega)]
      · rw [if_neg (by omega)]
      · rw [if_neg (by omega)]
    · constructor <;> simp only [gl, sh, add_zero, e, e2] <;> (try rw [if_neg (by omega)])
      split_ifs with q
      · obtain rfl : i = n₁ := by omega
        rw [eN']; congr 1; omega
      · rfl
/-- two lists one after the other, with a common flat facet between -/
def jn (n₁ : ℕ) (g m : ℝ) (L₁ L₂ : RL) : RL where
  U := fun i => if i < n₁ then L₁.U i else L₂.U (i-n₁)
  D := fun i => if i < n₁ then L₁.D i else L₂.D (i-n₁)
  N := fun i => if i ≤ n₁ then L₁.N i else L₂.N (i-n₁)
  w := fun i => if i < n₁ then L₁.w i else L₂.w (i-n₁)
  g := fun i => if i+1 < n₁ then L₁.g i else if i < n₁ then g else L₂.g (i-n₁)
  m := fun i => if i+1 < n₁ then L₁.m i else if i < n₁ then m else L₂.m (i-n₁)
  r := fun i => if i < n₁ then L₁.r i else L₂.r (i-n₁)
  qa := fun i => if i < n₁ then L₁.qa i else L₂.qa (i-n₁)
  qb := fun i => if i < n₁ then L₁.qb i else L₂.qb (i-n₁)
theorem jn_ok {n₁ n₂ : ℕ} {L₁ L₂ : RL} {g m : ℝ} (H₁ : L₁.ok B b l K T n₁) (H₂ : L₂.ok B b l K T n₂) (h₁ : 2 ≤ n₁) (h₂ : 2 ≤ n₂)
    (eN : L₁.N n₁ = L₂.N 0) (r1 : ¬ L₁.r (n₁-1)) (r2 : ¬ L₂.r 0) (gB : g ≤ B) (mB : |m| ≤ B) (win : ∀ t ∈ Icc (-1/25:ℝ) 0, 1 ≤ B * (g + t * m))
    (nU : L₂.U 0 = pp (L₁.U (n₁-1)) 0 (L₁.D (n₁-1)) g (L₂.N 0)) (nD : L₂.D 0 = cb 1 (L₁.D (n₁-1)) m (L₂.N 0))
    (kS : ∀ t ∈ Icc (0:ℝ) 1, K (ph l (pp (L₁.U (n₁-1)) 0 (L₁.D (n₁-1)) (t * g) (L₂.N 0))) = sp b l (pp (L₁.U (n₁-1)) 0 (L₁.D (n₁-1)) (t * g) (L₂.N 0))) :
    (jn n₁ g m L₁ L₂).ok B b l K T (n₁+n₂) := by
  refine of_pairs (by omega) fun i hi => ?_
  by_cases h : i + 1 < n₁
  · refine (H₁.sh (k := i) (n' := 2) (by omega)).congr ?_
    constructor <;> simp only [jn, sh] <;> rw [if_pos (by omega)]
  · by_cases k : i + 1 = n₁
    · let L₀ : RL := ⟨fun j => if j = 0 then L₁.U (n₁-1) else L₂.U 0, fun j => if j = 0 then L₁.D (n₁-1) else L₂.D 0, fun j => if j = 0 then L₁.N (n₁-1) else if j = 1 then L₂.N 0 else L₂.N 1,
        fun j => if j = 0 then L₁.w (n₁-1) else L₂.w 0, fun _ => g, fun _ => m, fun _ => False, fun _ => none, fun _ => none⟩
      have c : ∀ {Q : ℕ → Prop}, Q 0 → Q 1 → ∀ i < 2, Q i := fun h h' i q => by
        obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
        exacts [h, h']
      have c' : ∀ {Q : ℕ → Prop}, Q 0 → Q 1 → Q 2 → ∀ i ≤ 2, Q i := fun h h' h2 i q => by
        obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by omega
        exacts [h, h', h2]
      have d : ∀ {Q : ℕ → Prop}, Q 0 → ∀ i, i+1 < 2 → Q i := fun h i q => by
        obtain rfl : i = 0 := by omega
        exact h
      have z : n₁ - 1 + 1 = n₁ := by omega
      have s : L₀.ok B b l K T 2 :=
      { B2 := H₁.B2
        Ua := c (H₁.Ua _ (by omega)) (H₂.Ua _ (by omega))
        UB := c (H₁.UB _ (by omega)) (H₂.UB _ (by omega))
        Da := c (H₁.Da _ (by omega)) (H₂.Da _ (by omega))
        DB := c (H₁.DB _ (by omega)) (H₂.DB _ (by omega))
        Na := c' (H₁.Na _ (by omega)) (H₂.Na _ (by omega)) (H₂.Na _ (by omega))
        Nb := c' (H₁.Nb _ (by omega)) (H₂.Nb _ (by omega)) (H₂.Nb _ (by omega))
        NB := c' (H₁.NB _ (by omega)) (H₂.NB _ (by omega)) (H₂.NB _ (by omega))
        qD := c (H₁.qD _ (by omega)) (H₂.qD _ (by omega))
        qN := c' (H₁.qN _ (by omega)) (H₂.qN _ (by omega)) (H₂.qN _ (by omega))
        DN := c (H₁.DN _ (by omega)) (H₂.DN _ (by omega))
        DN' := c (by have := H₁.DN' (n₁-1) (by omega); rw [z, eN] at this; exact this) (H₂.DN' _ (by omega))
        f1 := fun _ _ k => k.elim
        f0 := c (fun _ => by have := H₁.f0 (n₁-1) (by omega) r1; rw [z, eN] at this; exact this) (fun _ => H₂.f0 0 (by omega) r2)
        f2 := c (by have := H₁.f2 (n₁-1) (by omega); rw [z, eN] at this; exact this) (H₂.f2 0 (by omega))
        w0 := c (H₁.w0 _ (by omega)) (H₂.w0 _ (by omega))
        wB := c (H₁.wB _ (by omega)) (H₂.wB _ (by omega))
        gB := fun _ _ => gB
        mB := fun _ _ => mB
        win := fun _ _ => win
        nU := d nU
        nD := d nD
        kU := c (H₁.kU _ (by omega)) (H₂.kU _ (by omega))
        kS := d kS
        ta0 := fun _ _ k => k.elim
        ta1 := fun _ _ k => k.elim
        tb0 := fun _ _ k => k.elim
        tb1 := fun _ _ k => k.elim }
      have y : i = n₁ - 1 := by omega
      have s' : RD B b l K T 2 ((jn n₁ g m L₁ L₂).sh i).U ((jn n₁ g m L₁ L₂).sh i).D ((jn n₁ g m L₁ L₂).sh i).N ((jn n₁ g m L₁ L₂).sh i).w
          ((jn n₁ g m L₁ L₂).sh i).g ((jn n₁ g m L₁ L₂).sh i).m (fun _ => False) (fun _ => none) (fun _ => none) := by
        have x1 : i + 1 - n₁ = 0 := by omega
        have x2 : i + 2 - n₁ = 1 := by omega
        refine ok.congr (L := ⟨((jn n₁ g m L₁ L₂).sh i).U, ((jn n₁ g m L₁ L₂).sh i).D, ((jn n₁ g m L₁ L₂).sh i).N, ((jn n₁ g m L₁ L₂).sh i).w,
          ((jn n₁ g m L₁ L₂).sh i).g, ((jn n₁ g m L₁ L₂).sh i).m, fun _ => False, fun _ => none, fun _ => none⟩) s ?_
        constructor <;> simp only [jn, sh, L₀, add_zero]
        · rw [if_pos (by omega), y]; rfl
        · rw [if_neg (by omega), x1]; rfl
        · rw [if_pos (by omega), y]; rfl
        · rw [if_neg (by omega), x1]; rfl
        · rw [if_pos (by omega), y]; rfl
        · rw [if_pos (by omega), k, eN]; rfl
        · rw [if_neg (by omega), x2]; rfl
        · rw [if_pos (by omega), y]; rfl
        · rw [if_neg (by omega), x1]; rfl
        · rw [if_neg (by omega), if_pos (by omega)]
        · rw [if_neg (by omega), if_pos (by omega)]
      have nr : ∀ j < 2, ¬ ((jn n₁ g m L₁ L₂).sh i).r j := c (by simp only [jn, sh, add_zero]; rw [if_pos (by omega), y]; exact r1)
        (by simp only [jn, sh]; rw [if_neg (by omega), show i + 1 - n₁ = 0 by omega]; exact r2)
      exact { s' with
        f1 := fun j h k => absurd k (nr j h)
        f0 := fun j h _ => s'.f0 j h id
        ta0 := fun j h k => absurd k (nr j (by omega))
        ta1 := fun j h k => absurd k (nr j (by omega))
        tb0 := fun j h k => absurd k (nr _ h)
        tb1 := fun j h k => absurd k (nr _ h) }
    · refine (H₂.sh (k := i-n₁) (n' := 2) (by omega)).congr ?_
      have e : i + 1 - n₁ = i-n₁+1 := by omega
      have e2 : i + 2 - n₁ = i-n₁+2 := by omega
      constructor <;> simp only [jn, sh, add_zero, e, e2] <;> (try rw [if_neg (by omega)]) <;> (try rw [if_neg (by omega)])
      split_ifs with q
      · obtain rfl : i = n₁ := by omega
        rw [eN]; congr 1; omega
      · rfl
end RL
end Crumple
