import Crumple2.BdV
import Crumple2.HS
/-! # The vertices at the left ends of the folded creases of the bends: general part -/
open Real Set Filter Topology MeasureTheory
open scoped InnerProductSpace
noncomputable section
namespace Crumple
open Crumple Crumple.Star Casc RL
theorem VxE.nbG {K : E2 → E3} {T : E2 → E2 → E2 → Prop} {w : E2} (X : VxE K T w) (v0 : X.S.Val X.θ X.l) {ι : Type*} (D : ι → Set E2) (J : Finset ι)
    (hD : ∀ v, ∀ α β γ : ℝ, 0 ≤ α → 0 ≤ β → 0 ≤ γ → α + β + γ = 1 → ∃ i ∈ J, α • w + β • X.q v + γ • X.q (X.S.nx v) ∈ D i) : (⋃ j ∈ J, D j) ∈ 𝓝 w := by
  have z0 : X.A.z w = 0 := (congrArg X.A.z X.zinv0).symm.trans (X.A.z_zinv 0)
  have k : ∀ᶠ x in 𝓝 w, ∃ v, ∃ α ≥ (0:ℝ), ∃ β ≥ (0:ℝ), α + β ≤ 1 ∧ X.A.z x = α • ph X.l (X.S.P v) + β • ph X.l (X.S.P (X.S.nx v)) := by
    have := v0.nea2; rw [← z0] at this; exact X.A.z_cont.continuousAt.eventually this
  filter_upwards [k] with x hx
  obtain ⟨v, α, a, β, b, s, e⟩ := hx
  obtain ⟨i, hi, h⟩ := hD v _ _ _ (by linarith : 0 ≤ 1-α-β) a b (by ring)
  refine mem_iUnion₂.2 ⟨i, hi, ?_⟩
  have : x = (1-α-β) • w + α • X.q v + β • X.q (X.S.nx v) := by
    rw [← X.A.zinv_z x, e]; unfold VxE.q Sim.zinv; rw [X.aw]
    simp only [smul_add, map_add, map_smul]; module
  rw [this]; exact h
lemma RD.mono_s {B b l : ℝ} {K : E2 → E3} {T : E2 → E2 → E2 → Prop} {n : ℕ} {L : RL} (H : L.ok B b l K T n) {i j : ℕ} (h : i < j) (hj : j < n) : (L.U i).b < (L.U j).b := by
  have B0 : 0 < B := by linarith [H.B2]
  have g0 : 0 < L.g i := by
    have h := H.win i (by omega) 0 ⟨by norm_num, le_rfl⟩
    rw [zero_mul, add_zero] at h; by_contra k; push Not at k; nlinarith
  refine lt_of_lt_of_le ?_ (H.mono_b (show i+1 ≤ j from h) hj)
  rw [H.nU i (by omega)]; show _ < (L.U i).b + (0*_ + L.g i * (L.N (i+1)).b); rw [H.Nb _ (by omega)]; linarith
lemma RD.inj_U {B b l : ℝ} {K : E2 → E3} {T : E2 → E2 → E2 → Prop} {n : ℕ} {L : RL} (H : L.ok B b l K T n) {i j : ℕ} (hi : i < n) (hj : j < n) (e : ph l (L.U i) = ph l (L.U j)) : i = j := by
  have e : (L.U i).b = (L.U j).b := congrArg (fun z : E2 => z 1) e
  rcases lt_trichotomy i j with h | h | h
  · have := RD.mono_s H h hj; linarith
  · exact h
  · have := RD.mono_s H h hi; linarith
namespace Sys
variable {S : Star} {Y : Sys S} {θ l : ℝ} {M : ℕ} {c₀ c B lam : ℝ} {hS : S.Cls c θ l} {H : Y.Ok M c₀ c B lam θ l hS} {K : E2 → E3} {A F : Y.J → AI} {E : S.V → E2 → E2 → Prop}
/-- constant of the stars at `xH j` -/
def Bh (B : ℝ) : ℝ := B^20
lemma Bh_le {B : ℝ} (B1 : 1 ≤ B) {k : ℕ} (h : k ≤ 20) : B^k ≤ Bh B := pow_le_pow_right₀ B1 h
attribute [irreducible] Bh
/-- triangles at `xH j` -/
def TH (H : Y.Ok M c₀ c B lam θ l hS) (j : Y.J) (x y : E2) : Prop :=
  (∃ q : Y.J × Fin 3, (q = (j,1) ∨ q = (H.su.symm j,1) ∨ q = (H.su.symm j,2)) ∧ Rot3 (Lad.lv H.su (xG θ l) xH q.1 q.2) (xH j) x y) ∨ Y.T j.1 ((Y.A j.1).z (xH j)) ((Y.A j.1).z x) ((Y.A j.1).z y)
lemma TH.st {j : Y.J} {x y : E2} (h : TH H j x y) : ST H (xH j) x y := by
  rcases h with ⟨q, -, h⟩ | h
  exacts [.inl ⟨q.1, q.2, h⟩, .inr ⟨_, h⟩]
/-- the star at `xH j` -/
structure HP (H : Y.Ok M c₀ c B lam θ l hS) (K : E2 → E3) (j : Y.J) {n : ℕ} [NeZero n] (m : Fin n) (s h : Fin n → ℝ) (up : Fin n → Bool) (p : Fin n → E2) : Prop where
  hc : HC (Bh B) m (fun i => 2 * s i) (fun i => 2 * h i) up
  inj : ∀ u v, s u = s v → h u = h v → u = v
  li : ∀ i, LI j (pp (U j) (s i) (D j) (h i) (if up i then N j else N' j)) (p i) (K (p i))
  tri : ∀ i, TH H j (p i) (p (i+1))
  p0 : p 0 = xW j
  pm : p m = xG θ l j
section
variable {j : Y.J} {n : ℕ} [NeZero n] {m : Fin n} {s h : Fin n → ℝ} {up : Fin n → Bool} {p : Fin n → E2}
lemma Ok.cr (H : Y.Ok M c₀ c B lam θ l hS) (r : rr j) : CR (Bh B) (μ j) (ν j) (D j) (N j) (N' j) := by
  have R := (H.blk j.1).ok; have B1 := H.B1; have B0 := H.B0
  have hi := j.2.isLt
  have b0 := (H.blk j.1).b0; have b1 := (H.blk j.1).b1; have k1 := (H.blk j.1).k1
  have hB : B ≤ Bh B := by have := Bh_le B1 (k := 1) (by norm_num); rwa [pow_one] at this
  have f := R.f2 _ hi; change (μ j + ν j*(D j).b^2) * et (μ j) (ν j) (N j) (N' j) ≤ 3 at f
  have m0 : 0 < μ j := by positivity
  have m1 : μ j ≤ 1 := pow_le_one₀ b0.le b1
  have k0 : 0 < Y.k j.1 := by linarith
  exact {
    B2 := H.B2.trans hB
    μ0 := m0
    μ1 := m1
    ν0 := by positivity
    ν1 := (div_le_self m0.le (one_le_pow₀ k1)).trans m1
    Da := R.Da _ hi, Na := R.Na _ (by omega), Nb := R.Nb _ (by omega), Na' := R.Na _ (by omega), Nb' := R.Nb _ (by omega)
    bD := (R.DB _ hi).up1 hB, bN := (R.NB _ (by omega)).up1 hB, bN' := (R.NB _ (by omega)).up1 hB
    qD := R.qD _ hi, qN := R.qN _ (by omega), qN' := R.qN _ (by omega), DN := R.DN' _ hi, DN' := R.DN _ hi
    f1 := one_up B0 (R.f1 _ hi r) hB
    f2 := by
      have : 1 ≤ 4 - (μ j + ν j*(D j).b^2) * et (μ j) (ν j) (N j) (N' j) := by linarith
      exact one_le_mul_of_one_le_of_one_le (B1.trans hB) this }
/-- the chart at `xH j` -/
def AH (H : Y.Ok M c₀ c B lam θ l hS) (j : Y.J) : Sim := (Y.A j.1).mv (half_pos (Y.A j.1).t0) (xH j) (yH j)
lemma sb_pp (U D N N' : L5) (s h : ℝ) (up : Bool) : sc 2 (sb (pp U s D h (if up then N else N')) U) = cb (2*s) D (2*h) (if up then N else N') := by
  unfold sc sb pp cb; ext <;> simp only <;> ring
lemma AH_q (P : HP H K j m s h up p) (i : Fin n) : (AH H j).zinv (ph (Y.k j.1) (hR (D j) (N j) (N' j) (fun i => 2*s i) (fun i => 2*h i) up i)) = p i ∧
    K (p i) = (AH H j).b + (AH H j).t • (AH H j).G (sp (Y.b j.1) (Y.k j.1) (hR (D j) (N j) (N' j) (fun i => 2*s i) (fun i => 2*h i) up i)) := by
  have t0 := (Y.A j.1).t0
  have e : (Y.A j.1).t/((Y.A j.1).t/2) = 2 := by field_simp
  have a := (Y.A j.1).mv_x (half_pos t0) (Y.k j.1) (pp (U j) (s i) (D j) (h i) (if up i then N j else N' j)) (U j) (yH j)
  have b := (Y.A j.1).mv_y (half_pos t0) (Y.b j.1) (Y.k j.1) (pp (U j) (s i) (D j) (h i) (if up i then N j else N' j)) (U j) (xH j)
  rw [e, sb_pp] at a b
  exact ⟨a.trans (P.li i).1.symm, (P.li i).2.trans b.symm⟩
lemma VH_ar (r : rr j) (P : HP H K j m s h up p) (i : Fin n) : 0 < d2 (hR (D j) (N j) (N' j) (fun i => 2*s i) (fun i => 2*h i) up i) (hR (D j) (N j) (N' j) (fun i => 2*s i) (fun i => 2*h i) up (i+1)) := by
  rw [hR_d2 (H.cr r)]
  have := P.hc.ar i
  have b2 := (H.cr r).B2
  by_contra k; push Not at k
  have := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (Bh B)) k
  linarith
lemma VH_tri (P : HP H K j m s h up p) (i : Fin n) : ST H (xH j) ((AH H j).zinv (ph (Y.k j.1) (hR (D j) (N j) (N' j) (fun i => 2*s i) (fun i => 2*h i) up i)))
    ((AH H j).zinv (ph (Y.k j.1) (hR (D j) (N j) (N' j) (fun i => 2*s i) (fun i => 2*h i) up (i+1)))) := by
  have := (P.tri i).st; rw [← (AH_q P i).1, ← (AH_q P (i+1)).1] at this; exact this
/-- the vertex -/
def VH (hL : Big B lam) (Q : Glu H K A F) (r : rr j) (P : HP H K j m s h up p) : VxE K (ST H) (xH j) where
  A := AH H j
  S := hst m (D j) (N j) (N' j) (fun i => 2*s i) (fun i => 2*h i) up
  θ := Y.b j.1
  l := Y.k j.1
  θ0 := (H.blk j.1).b0
  l0 := H.k0 j.1
  ne := ⟨(0 : Fin n)⟩
  ar := VH_ar r P
  inj := fun (u v : Fin n) a b => by
    have C := H.cr r
    have Fa : ∀ i, (if up i then N j else N' j).a = 0 ∧ (if up i then N j else N' j).b = 1 := fun i => by split_ifs; exacts [⟨C.Na, C.Nb⟩, ⟨C.Na', C.Nb'⟩]
    change 2*s u * (D j).a + 2*h u * (if up u then N j else N' j).a = 2*s v * (D j).a + 2*h v * (if up v then N j else N' j).a at a
    change 2*s u * (D j).b + 2*h u * (if up u then N j else N' j).b = 2*s v * (D j).b + 2*h v * (if up v then N j else N' j).b at b
    rw [(Fa u).1, (Fa v).1, C.Da] at a; rw [(Fa u).2, (Fa v).2] at b
    have e : s u = s v := by linarith
    rw [e] at b
    exact P.inj u v e (by linarith)
  aw := rfl
  bw := (Q.KH hL j).symm
  hq := fun i => (congrArg K (AH_q P i).1).trans (AH_q P i).2
  tri := VH_tri P
/-- cells through `xH j` -/
theorem jH (hL : Big B lam) (Q : Glu H K A F) (r : rr j) (P : HP H K j m s h up p) {i : Y.J × Fin 4} (hi : xH j ∈ CE H i) :
    i = (j,1) ∨ i = (H.su.symm j,1) ∨ i = (H.su.symm j,2) ∨ (i.2 = 3 ∧ i.1.1 = j.1) := by
  have L := H.lad hL
  let X := VH hL Q r P
  have q : ∀ i : Fin n, X.q i = p i := fun i => (AH_q P i).1
  have nb := X.nbG (X.val (H.ST_tge hL Q)) (CE H) (Set.toFinite {i : Y.J × Fin 4 | i = (j,1) ∨ i = (H.su.symm j,1) ∨ i = (H.su.symm j,2) ∨ (i.2 = 3 ∧ i.1.1 = j.1)}).toFinset
    (fun (v : Fin n) α β γ a b c s => by
      have q1 := q v; have q2 : X.q (X.S.nx v) = p (v+1) := q (v+1)
      rw [q1, q2]
      have rp : Rp (xH j) (p v) (p (v+1)) _ (α • xH j + β • p v + γ • p (v+1)) := ⟨α, β, γ, a, b, c, s, rfl, rfl⟩
      rcases P.tri v with ⟨q, hq, h⟩ | h
      · refine ⟨(q.1, q.2.castSucc), ?_, (L.loc_l (h.rp rp)).c⟩
        rw [Set.Finite.mem_toFinset]
        rcases hq with rfl | rfl | rfl
        exacts [.inl rfl, .inr (.inl rfl), .inr (.inr (.inl rfl))]
      · obtain ⟨j', e, -, F⟩ := H.loc_b h rp
        exact ⟨(j',3), by rw [Set.Finite.mem_toFinset]; exact .inr (.inr (.inr ⟨rfl, e⟩)), F.c⟩)
  have := (H.ltile hL).only nb hi
  rwa [Set.Finite.mem_toFinset] at this
/-- constant of the classes -/
def cH (B : ℝ) : ℝ := ((Bh B)^6)⁻¹^4/2
theorem Ok.vdH' (H : Y.Ok M c₀ c B lam θ l hS) (hL : Big B lam) (Q : Glu H K A F) (hE : EF Y M c₀ E) (r : rr j) (P : HP H K j m s h up p) :
    Nonempty (VdL True (cH B) K (ST H) (ES H E) (xH j) ((Y.A j.1).t/2) (Y.b j.1) (Y.k j.1)) ∧ ∀ x, ES H E (xH j) x → x = xW j ∨ x = xG θ l j := by
  let X := VH hL Q r P
  have q : ∀ i : Fin n, X.q i = p i := fun i => (AH_q P i).1
  have v := X.val (H.ST_tge hL Q)
  have CB0 := hst_cb (H.cr r) P.hc (H.blk j.1).b1 (H.blk j.1).k1 v
  -- the rung is determined by its place
  have bU : ∀ i i' : Fin (Y.n j.1), ph (Y.k j.1) ((Y.R j.1).U i) = ph (Y.k j.1) ((Y.R j.1).U i') → i = i' := fun i i' e => Fin.ext (RD.inj_U (H.blk j.1).ok i.2 i'.2 e)
  have key : ∀ x, ES H E (xH j) x → x = xW j ∨ x = xG θ l j := fun x hx => by
    have O := fun i => jH hL Q r P (i := i)
    rcases hx with ⟨j', ⟨q, -⟩ | ⟨-, q⟩⟩ | ⟨j', -, ⟨q, -⟩ | ⟨-, q⟩⟩ | ⟨j', r', ⟨q, -⟩ | ⟨q1, q⟩⟩ | ⟨v', q⟩
    · exact (H.GnH hL _ _ q.symm).elim
    · exact (H.GnH hL _ _ q.symm).elim
    · exfalso
      have := O (j,0) (q ▸ ((H.lad hL).lcell1 j 0).1); simp at this
    · exact (H.GnH hL _ _ q.symm).elim
    · exact (H.GnH hL _ _ q.symm).elim
    · right
      have h1 := O (j',1) (q ▸ (H.sH hL j').1)
      have : j' = j := by
        simp only [Prod.mk.injEq, and_true] at h1
        rcases h1 with h1 | h1 | ⟨-, h1⟩ | ⟨h1, -⟩
        · exact h1
        · exfalso
          have e1 : H.su j' = j := by rw [h1, Equiv.apply_symm_apply]
          have h2 : j'.2.1+1 < Y.n j'.1 := by
            have a := (H.blk j'.1).rn; have b := j'.2.isLt
            by_contra k; have : j'.2.1 = Y.n j'.1 - 1 := by omega
            rw [← this] at a; exact a r'
          have e2 := H.suj j' h2
          rw [← e1, e2] at q
          have := congrArg (Y.A j'.1).z q
          rw [zH, show (Y.A j'.1).z (xH ⟨j'.1, ⟨j'.2.1+1, h2⟩⟩) = _ from zH (⟨j'.1, ⟨j'.2.1+1, h2⟩⟩ : Y.J)] at this
          have := RD.inj_U (H.blk j'.1).ok h2 j'.2.isLt this
          omega
        · simp at h1
        · simp at h1
      rw [q1, this]
    · left
      obtain ⟨j', rfl, hj', hc'⟩ := hE.o.cell H q
      have e : j'.1 = j.1 := by have := O _ hc'; simpa using this
      rw [e] at q
      obtain ⟨i, r', a, b⟩ := hE.o.left q (H.zH0 j).le
      rw [zH] at a
      have := bU _ _ a
      subst this
      rw [← (Y.A j.1).zinv_z x, b]; rfl
  exact ⟨⟨{
    X := X
    or := (H.fr j.1).or
    ht := rfl
    hθ := rfl
    hl := rfl
    cb := CB0
    kind := .inr ⟨hst_line (H.cr r) P.hc CB0, trivial⟩
    e1 := fun (i : Fin n) hi => by
      rw [q i]
      rcases hi with rfl | rfl
      · rw [P.p0]; refine .inr (.inr (.inr ⟨j.1, ?_⟩))
        rw [zH]; unfold xW xx; rw [Sim.z_zinv]; exact hE.o.w j.2 r
      · rw [P.pm]; exact .inr (.inr (.inl ⟨j, r, .inr ⟨rfl, rfl⟩⟩))
    e2 := fun x hx => by
      rcases key x hx with e | e
      · exact ⟨(0 : Fin n), .inl rfl, (q 0).trans (P.p0.trans e.symm)⟩
      · exact ⟨m, .inr rfl, (q m).trans (P.pm.trans e.symm)⟩ }⟩, key⟩
end
end Sys
end Crumple
