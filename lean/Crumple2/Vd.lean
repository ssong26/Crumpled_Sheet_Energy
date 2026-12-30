import Crumple2.Casx
/-! # Vertices of the cascade with their class and their real edges -/
open Real Set Filter Topology MeasureTheory
noncomputable section
namespace Crumple
/-- a vertex of the surface with class, size and real edges -/
structure Vd (c : ℝ) (K : E2 → E3) (T : E2 → E2 → E2 → Prop) (Ed : E2 → E2 → Prop) (w : E2) (t θ l : ℝ) where
  X : VxE K T w
  or : X.A.Or
  ht : X.A.t = t
  hθ : X.θ = θ
  hl : X.l = l
  cb : X.S.CB c X.θ X.l
  kind : X.S.Cls c X.θ X.l
  e1 : ∀ v, X.S.real v → Ed w (X.q v)
  e2 : ∀ x, Ed w x → ∃ v, X.S.real v ∧ X.q v = x
/-- the same, but the star may also be one straight fold; then `Ln` holds -/
structure VdL (Ln : Prop) (c : ℝ) (K : E2 → E3) (T : E2 → E2 → E2 → Prop) (Ed : E2 → E2 → Prop) (w : E2) (t θ l : ℝ) where
  X : VxE K T w
  or : X.A.Or
  ht : X.A.t = t
  hθ : X.θ = θ
  hl : X.l = l
  cb : X.S.CB c X.θ X.l
  kind : X.S.Cls c X.θ X.l ∨ (cb.val.Line ∧ Ln)
  e1 : ∀ v, X.S.real v → Ed w (X.q v)
  e2 : ∀ x, Ed w x → ∃ v, X.S.real v ∧ X.q v = x
def Vd.toL {c : ℝ} {K : E2 → E3} {T : E2 → E2 → E2 → Prop} {Ed : E2 → E2 → Prop} {w : E2} {t θ l : ℝ} (V : Vd c K T Ed w t θ l) : VdL False c K T Ed w t θ l :=
  ⟨V.X, V.or, V.ht, V.hθ, V.hl, V.cb, .inl V.kind, V.e1, V.e2⟩
namespace Casc
open Vt

/-- the real edges, in one direction -/
def eV : Vt → Vt → Prop
  | .P j, .P j' => j' = j+1
  | .P j, .C j' => 1 ≤ j ∧ (j' = j+1 ∨ j' = j)
  | .P', .C j' => j' = 1
  | .C j, .C j' => j' = j+1
  | .C j, .A j' i => 1 ≤ j ∧ i = 0 ∧ (j' = j ∨ j' = j+1)
  | .C', .A j' i => i = 0 ∧ j' = 1
  | .A'', .A j' i => i = 0 ∧ j' = 1
  | .A' j i, .A j' i' => 1 ≤ j ∧ ((j' = j ∧ i' = i) ∨ (j' = j+1 ∧ i = 0 ∧ i' = 0))
  | .C j, .A' j' i => 1 ≤ j ∧ j' = j ∧ i = 0
  | .A j i, .B j' i' => 1 ≤ j ∧ j' = j ∧ 1 ≤ i' ∧ (i' = i ∨ i' = i+1)
  | .A j i, .B' j' i' => 1 ≤ j ∧ j' = j ∧ 1 ≤ i' ∧ (i' = i ∨ i' = i+1)
  | .A' j i, .B' j' i' => 1 ≤ j ∧ j' = j ∧ 1 ≤ i' ∧ (i' = i ∨ i' = i+1)
  | .B j i, .B' j' i' => 1 ≤ j ∧ j' = j ∧ i' = i ∧ 1 ≤ i
  | .A' j i, .B j' i' => j' = j+1 ∧ i' = 2*i+1
  | .B' j i, .B j' i' => j' = j+1 ∧ i' = 2*i ∧ 1 ≤ i
  | _, _ => False
def EdV (u v : Vt) : Prop := eV u v ∨ eV v u
/-- the number of the column of a vertex -/
def rk : Vt → ℕ
  | .C j => 6*j+1 | .B j _ => 6*j+2 | .B' j _ => 6*j+3 | .P j => 6*j+4 | .A j _ => 6*j+5 | .A' j _ => 6*j+6
  | _ => 0
/-- row of a vertex -/
def rw' : Vt → ℕ
  | .C j => j | .B j _ => j | .B' j _ => j | .P j => j | .A j _ => j | .A' j _ => j | _ => 0

/-- further isometric segments: the folds along them vanish -/
structure Ex {b ν : ℝ} (S : Cas b ν) : Prop where
  PP1 : S.ok .P' (.P 1)
  B'a : ∀ j i, S.ok (.B' j i) (.B (j+1) (2*i+1))
  B'b : ∀ j i, S.ok (.B' j (i+1)) (.B (j+1) (2*i+1))
  A'a : ∀ j i, S.ok (.A' j i) (.B (j+1) (2*i))
  A'b : ∀ j i, S.ok (.A' j i) (.B (j+1) (2*i+1+1))
lemma ex_cas {b ν : ℝ} {S : Cas0 b ν} (D : LD S) : Ex D.cas where
  PP1 := NN_lp0 (P01 S) (sy (S.PC 1)) (S.PnC 0)
  B'a := fun j i => by
    rcases j with _ | j
    · exact NN_lp0 (S.B'Ba 0 i) (S.BB 0 (2*i)) (S.B'B 0 i)
    · exact S.B'Ba _ _
  B'b := fun j i => by
    rcases j with _ | j
    · exact NN_lp0 (S.B'Bb 0 i) (sy (S.BB 0 (2*i+1))) (S.B'B 0 (i+1))
    · exact S.B'Bb _ _
  A'a := fun j i => by
    rcases j with _ | j
    · exact NN_lp0 (S.A'Ba 0 i) (sy (S.BB 0 (2*i))) (S.A'B 0 i)
    · exact S.A'Ba _ _
  A'b := fun j i => by
    rcases j with _ | j
    · exact NN_lp0 (S.A'Bb 0 i) (S.BB 0 (2*i+1)) (S.A'B 0 i)
    · exact S.A'Bb _ _

lemma rr_qA {z : ZZ} (h : z.1 ≠ 0) (y k : ℝ) : rr z.1 (y*z.1) (qA z k) = qA z (k-y) := by
  unfold qA; rw [rr_ring h]; congr 1 <;> field_simp
lemma rr_qA' {z : ZZ} (h : z.1 ≠ 0) (y k : ℝ) : rr z.1 (y*z.1) (qA' z k) = qA' z (k-y) := by
  unfold qA'; rw [rr_ring h]; congr 1 <;> field_simp
lemma rr_qB {z : ZZ} (h : z.1 ≠ 0) (y k : ℝ) : rr z.1 (y*z.1) (qB z k) = qB z (k-y) := by
  unfold qB; rw [rr_ring h]; congr 1 <;> field_simp
lemma rr_qB' {z : ZZ} (h : z.1 ≠ 0) (y k : ℝ) : rr z.1 (y*z.1) (qB' z k) = qB' z (k-y) := by
  unfold qB'; rw [rr_ring h]; congr 1 <;> field_simp
lemma rr_nA {z : ZZ} (h : z.1 ≠ 0) (y k : ℝ) : rr z.1 (y*z.1) (nA z k) = nA z (k-y) := by
  unfold nA; rw [rr_ring h]; congr 1 <;> field_simp
lemma rr_nB {z : ZZ} (h : z.1 ≠ 0) (y k : ℝ) : rr z.1 (y*z.1) (nB z k) = nB z (k-y) := by
  unfold nB; rw [rr_ring h]; congr 1 <;> field_simp
lemma rr_pA' {z : ZZ} (h : z.1 ≠ 0) (y k : ℝ) : rr z.1 (y*z.1) (pA' z k) = pA' z (k-y) := by
  unfold pA'; rw [rr_ring h]; congr 1 <;> field_simp
lemma rr_pB' {z : ZZ} (h : z.1 ≠ 0) (y k : ℝ) : rr z.1 (y*z.1) (pB' z k) = pB' z (k-y) := by
  unfold pB'; rw [rr_ring h]; congr 1 <;> field_simp
lemma rr_cut {β : ℝ} (h : β ≠ 0) (φ : ℝ) (u w : L5) : rr β φ (cut u w) = cut (rr β φ u) (rr β φ w) := by
  unfold cut; rw [rr_lp h]; rfl
lemma rr_eA' {z : ZZ} (h : z.1 ≠ 0) (y k : ℝ) : rr z.1 (y*z.1) (eA' z k) = eA' z (k-y) := by
  unfold eA'; rw [rr_cut h, rr_pA' h, rr_qB h]
lemma rr_eB' {z : ZZ} (h : z.1 ≠ 0) (y k : ℝ) : rr z.1 (y*z.1) (eB' z k) = eB' z (k-y) := by
  unfold eB'; rw [rr_cut h, rr_pB' h, rr_qB h]

namespace Cas
variable {b l : ℝ} (S : Cas b (b^2/l^2))
def Ed (x y : E2) : Prop := ∃ u v, EdV u v ∧ x = ph l (S.V u) ∧ y = ph l (S.V v)
variable {S}
/-- abscissa by the column number, for the rows `≥ 1` -/
def xk (S : Cas b (b^2/l^2)) (n : ℕ) : ℝ := match n % 6 with
  | 1 => S.xC (n/6) | 2 => S.xB (n/6) | 3 => S.xB' (n/6) | 4 => S.xP (n/6) | 5 => S.xA (n/6) | _ => S.xA' (n/6-1)
lemma xk_succ (n : ℕ) (h : 6 ≤ n) : S.xk n < S.xk (n+1) := by
  obtain ⟨j, r, hr, rfl⟩ : ∃ j r, r < 6 ∧ n = 6*(j+1) + r := ⟨n/6-1, n%6, Nat.mod_lt _ (by norm_num), by omega⟩
  have q : ∀ s, s < 6 → (6*(j+1)+s)%6 = s ∧ (6*(j+1)+s)/6 = j+1 := fun s hs => ⟨by omega, by omega⟩
  interval_cases r
  · unfold xk; rw [(q 0 (by norm_num)).1, (q 0 (by norm_num)).2, (q 1 (by norm_num)).1, (q 1 (by norm_num)).2]; exact S.o6 j
  · unfold xk; rw [(q 1 (by norm_num)).1, (q 1 (by norm_num)).2, show 6*(j+1)+1+1 = 6*(j+1)+2 by ring, (q 2 (by norm_num)).1, (q 2 (by norm_num)).2]; exact S.o1 j
  · unfold xk; rw [(q 2 (by norm_num)).1, (q 2 (by norm_num)).2, show 6*(j+1)+2+1 = 6*(j+1)+3 by ring, (q 3 (by norm_num)).1, (q 3 (by norm_num)).2]; exact S.o2 j
  · unfold xk; rw [(q 3 (by norm_num)).1, (q 3 (by norm_num)).2, show 6*(j+1)+3+1 = 6*(j+1)+4 by ring, (q 4 (by norm_num)).1, (q 4 (by norm_num)).2]; exact S.o3 j
  · unfold xk; rw [(q 4 (by norm_num)).1, (q 4 (by norm_num)).2, show 6*(j+1)+4+1 = 6*(j+1)+5 by ring, (q 5 (by norm_num)).1, (q 5 (by norm_num)).2]; exact S.o4 j
  · unfold xk; rw [(q 5 (by norm_num)).1, (q 5 (by norm_num)).2, show 6*(j+1)+5+1 = 6*(j+1+1)+0 by ring,
      show (6*(j+1+1)+0)%6 = 0 by omega, show (6*(j+1+1)+0)/6 = j+1+1 by omega]; exact S.o5 j
lemma xk_mono {m n : ℕ} (h : 6 ≤ m) (h' : m < n) : S.xk m < S.xk n := by
  induction n, h' using Nat.le_induction with
  | base => exact xk_succ m h
  | succ k hk ih => exact ih.trans (xk_succ k (by omega))
lemma xk_eq (h0 : S.V0) {u v : Vt} (h : EdV u v) : (S.V u).a = S.xk (max 6 (rk u)) := by
  have k : ∀ j, S.xk (6*(j+1)+1) = S.xC (j+1) ∧ S.xk (6*(j+1)+2) = S.xB (j+1) ∧ S.xk (6*(j+1)+3) = S.xB' (j+1) ∧ S.xk (6*(j+1)+4) = S.xP (j+1) ∧
      S.xk (6*(j+1)+5) = S.xA (j+1) ∧ S.xk (6*(j+1)+6) = S.xA' (j+1) := fun j => by
    unfold xk
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [show (6*(j+1)+1)%6 = 1 by omega, show (6*(j+1)+1)/6 = j+1 by omega]; rfl
    · rw [show (6*(j+1)+2)%6 = 2 by omega, show (6*(j+1)+2)/6 = j+1 by omega]; rfl
    · rw [show (6*(j+1)+3)%6 = 3 by omega, show (6*(j+1)+3)/6 = j+1 by omega]; rfl
    · rw [show (6*(j+1)+4)%6 = 4 by omega, show (6*(j+1)+4)/6 = j+1 by omega]; rfl
    · rw [show (6*(j+1)+5)%6 = 5 by omega, show (6*(j+1)+5)/6 = j+1 by omega]; rfl
    · rw [show (6*(j+1)+6)%6 = 0 by omega, show (6*(j+1)+6)/6 = j+1+1 by omega]; rfl
  have k0 : S.xk 6 = S.xA' 0 := rfl
  have big : ∀ j r, max 6 (6*(j+1)+r) = 6*(j+1)+r := fun j r => by omega
  rcases u with j | j | _ | _ | _ | j | j | ⟨j, i⟩ | ⟨j, i⟩ | ⟨j, i⟩ | ⟨j, i⟩
  · cases v <;> simp [EdV, eV] at h
  · cases v <;> simp [EdV, eV] at h
  · exact h0.P'
  · exact h0.C'
  · exact h0.A''
  · rcases j with _ | j
    · exact h0.P
    · unfold rk; rw [big, (k j).2.2.2.1, S.aP]
  · rcases j with _ | j
    · exact h0.C
    · unfold rk; rw [big, (k j).1, S.aC]
  · rcases j with _ | j
    · exfalso; cases v <;> simp [EdV, eV] at h <;> omega
    · unfold rk; rw [big, (k j).2.2.2.2.1, S.aA]
  · rcases j with _ | j
    · rw [show max 6 (rk (.A' 0 i)) = 6 by simp [rk]]; exact h0.A' i
    · unfold rk; rw [big, (k j).2.2.2.2.2, S.aA']
  · rcases j with _ | j
    · exfalso; cases v <;> simp [EdV, eV] at h <;> omega
    · unfold rk; rw [big, (k j).2.1, S.aB]
  · rcases j with _ | j
    · rw [show max 6 (rk (.B' 0 i)) = 6 by simp [rk]]; exact h0.B' i
    · unfold rk; rw [big, (k j).2.2.1, S.aB']
lemma inj (hl : l ≠ 0) (h0 : S.V0) {u v w v' : Vt} (h : EdV u v) (h' : EdV w v') (hw : 7 ≤ rk w) (e : ph l (S.V u) = ph l (S.V w)) : u = w := by
  have ea : (S.V u).a = (S.V w).a := by
    have := congrArg (fun z : E2 => z 0) e; simp [ph, pt, hl] at this; exact this
  have eb : (S.V u).b = (S.V w).b := by
    have := congrArg (fun z : E2 => z 1) e; simp [ph, pt] at this; exact this
  rw [xk_eq h0 h, xk_eq h0 h', max_eq_right (by omega : 6 ≤ rk w)] at ea
  have er0 : max 6 (rk u) = rk w := by
    rcases lt_trichotomy (max 6 (rk u)) (rk w) with k | k | k
    · exact absurd ea (xk_mono (le_max_left _ _) k).ne
    · exact k
    · exact absurd ea (xk_mono (by omega) k).ne'
  have er : rk u = rk w := by omega
  clear er0 ea
  have P : ∀ j : ℕ, (0:ℝ) < 2^j := fun j => by positivity
  cases u <;> cases w <;> simp only [rk] at er hw <;> first | (exfalso; omega) | skip
  · rename_i j j'; rw [show j = j' by omega]
  · rename_i j j'; rw [show j = j' by omega]
  · rename_i j i j' i'; obtain rfl : j = j' := by omega
    rcases j with _ | j
    · omega
    · rw [S.bA, S.bA, div_left_inj₀ (P _).ne'] at eb
      rw [show i = i' by exact_mod_cast (by linarith : (i:ℝ) = i')]
  · rename_i j i j' i'; obtain rfl : j = j' := by omega
    rw [S.bA', S.bA', div_left_inj₀ (P _).ne'] at eb
    rw [show i = i' by exact_mod_cast (by linarith : (i:ℝ) = i')]
  · rename_i j i j' i'; obtain rfl : j = j' := by omega
    rcases j with _ | j
    · omega
    · rw [S.bB, S.bB, div_left_inj₀ (P _).ne'] at eb
      rw [show i = i' by exact_mod_cast (by linarith : (i:ℝ) = i')]
  · rename_i j i j' i'; obtain rfl : j = j' := by omega
    rw [S.bB', S.bB', div_left_inj₀ (P _).ne'] at eb
    rw [show i = i' by exact_mod_cast (by linarith : (i:ℝ) = i')]

lemma NN_sb (μ ν : ℝ) (P Q R : L5) : NN μ ν (sb P R) (sb Q R) = NN μ ν P Q := by unfold NN sb; ring
lemma NN_rr {β : ℝ} (hβ : β ≠ 0) (φ ν : ℝ) (P Q : L5) : NN (β^2) ν (rr β φ P) (rr β φ Q) = NN (β^2) ν P Q := by
  have h : sin φ ^ 2 = 1 - cos φ ^ 2 := by linarith [sin_sq_add_cos_sq φ]
  unfold NN rr; simp only; field_simp; ring_nf; rw [h]; ring
lemma nn_row (hb : 0 < b) (hl : 0 < l) (J : ℕ) (φ : ℝ) (R R' Rw : L5) (h : NN (b^2) (b^2/l^2) (up^[J] R) (up^[J] R') = 0) :
    NN ((b/2^J)^2) ((b/2^J)^2/((5/3)^J*l)^2) (sb (rr (b/2^J) φ R) (rr (b/2^J) φ Rw)) (sb (rr (b/2^J) φ R') (rr (b/2^J) φ Rw)) = 0 := by
  rw [NN_sb, NN_rr (by positivity)]
  rw [it_NN] at h
  have e1 : b^2/4^J = (b/2^J)^2 := by rw [div_pow, ← pow_mul, mul_comm J 2, pow_mul]; norm_num
  have e2 : (9/100:ℝ)^J * (b^2/l^2) = (b/2^J)^2/((5/3)^J*l)^2 := by
    rw [show (9/100:ℝ) = ((1/2) * (3/5))^2 by norm_num, ← pow_mul, mul_comm 2 J, pow_mul, mul_pow, show (3/5:ℝ) = (5/3)⁻¹ by norm_num, inv_pow]
    rw [show (4:ℝ) = 2^2 by norm_num] at *; field_simp; rw [← mul_pow, ← mul_pow]; norm_num
  rw [e1, e2] at h
  exact (mul_eq_zero.1 h).resolve_left (by positivity)
/-- the turning angle `φ` of the chart at `w` in the row `J` is close to the angle of the cylinder -/
def Ph (S : Cas b (b^2/l^2)) (J : ℕ) (w : Vt) (φ : ℝ) : Prop := |φ - b * max 0 (S.V w).b| ≤ 2*(b/2^J) ∨ (φ = 0 ∧ ∃ j, w = .C j ∨ w = .P j)
/-- a vertex together with the position of its chart -/
def Vq (S : Cas b (b^2/l^2)) (c : ℝ) (J : ℕ) (w : Vt) : Prop :=
  ∃ φ, S.Ph J w φ ∧ ∃ V : Vd c S.KK S.TT S.Ed (ph l (S.V w)) (2^J)⁻¹ (b/2^J) ((5/3)^J*l), V.X.A.g = LinearIsometryEquiv.refl ℝ E2 ∧ V.X.A.G = RX φ
lemma Vq.vd {S : Cas b (b^2/l^2)} {c : ℝ} {J : ℕ} {w : Vt} (h : S.Vq c J w) : Nonempty (Vd c S.KK S.TT S.Ed (ph l (S.V w)) (2^J)⁻¹ (b/2^J) ((5/3)^J*l)) := by
  obtain ⟨-, -, V, -⟩ := h; exact ⟨V⟩
lemma ph1 {S : Cas b (b^2/l^2)} {w : Vt} {J : ℕ} {n : ℝ} (m : ℝ) (hb : 0 < b) (h : (S.V w).b = n/2^J) (hn : 0 ≤ n) (hm : |m - n| ≤ 2) : S.Ph J w (m*(b/2^J)) := by
  left
  have p : 0 < b/2^J := by positivity
  rw [h, max_eq_right (by positivity), show m*(b/2^J) - b*(n/2^J) = (m-n)*(b/2^J) by ring, abs_mul, abs_of_pos p]
  exact mul_le_mul_of_nonneg_right hm p.le
lemma ph0 {S : Cas b (b^2/l^2)} {w : Vt} {J : ℕ} {n : ℝ} (hb : 0 < b) (h : (S.V w).b = n/2^J) (hn : 0 ≤ n) (hm : n ≤ 2) : S.Ph J w 0 := by
  have := ph1 (S := S) (w := w) (J := J) 0 hb h hn (by rw [zero_sub, abs_neg, abs_of_nonneg hn]; exact hm)
  rwa [zero_mul] at this
/-- the vertex from its row data -/
theorem vdOf (hb : 0 < b) (hl : 1 ≤ l) (h0 : S.V0) {c : ℝ} (hc : 0 < c) {n : ℕ} [NeZero n] {re : Fin n → Prop} {Q : Fin n → L5} (J : ℕ) (φ : ℝ) (w : Vt) (hr : 7 ≤ rk w) (hφ : S.Ph J w φ) (Rw : L5)
    (hw : S.V w = up^[J] Rw) (nb : Fin n → Vt) (R : Fin n → L5) (hR : ∀ i, S.V (nb i) = up^[J] (R i))
    (hQ : ∀ i, Q i = sb (rr (b/2^J) φ (R i)) (rr (b/2^J) φ Rw))
    (tri : ∀ i : Fin n, Tr w (nb i) (nb (i+1)) ∧ (S.ok w (nb i) ∧ S.ok (nb i) (nb (i+1)) ∧ S.ok (nb (i+1)) w))
    (ok : OK re c Q (b/2^J)) (fl : ∀ i, ¬ re (i+1) → S.ok (nb i) (nb (i+1+1)))
    (e1 : ∀ i, re i → EdV w (nb i)) (e2 : ∀ v, EdV w v → ∃ i, re i ∧ nb i = v) :
    S.Vq c J w := by
  have l0 : 0 < l := by linarith
  let X := S.mkV h0 hb l0 J φ w Rw hw (stq re Q) ⟨(0 : Fin n)⟩ nb R hR hQ tri ok.ar ok.inj
  have hq : ∀ i : Fin n, X.q i = ph l (S.V (nb i)) := fun i => by
    show ph l (S.V w) + ((2:ℝ)^J)⁻¹ • ph ((5/3)^J*l) (Q i) = _
    rw [hQ, ph_rr, ← ph_it, hR, hw]; abel
  have hv := X.val (tge h0 hb l0)
  have l1 : 1 ≤ (5/3)^J*l := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hl
  have hf : ∀ v : Fin n, ¬ re v → Star.nn (stq re Q) (b/2^J) ((5/3)^J*l) v = 0 := fun v hn => by
    have k := fl (v + -1) (by rwa [neg_add_cancel_right])
    rw [neg_add_cancel_right] at k
    unfold Cas.ok at k; rw [hR, hR] at k
    show NN _ _ (Q (v + -1)) (Q (v+1)) = 0
    rw [hQ, hQ]; exact nn_row hb l0 J φ _ _ _ k
  have C := ok.cls ((5/3)^J*l) l1 hv hf
  refine ⟨φ, hφ, {
    X := X
    or := fun _ => rfl
    ht := rfl
    hθ := rfl
    hl := rfl
    cb := C.toCB
    kind := C
    e1 := fun v hv => ⟨w, nb v, e1 v hv, rfl, hq v⟩
    e2 := fun x hx => by
      obtain ⟨u, v, h, e, rfl⟩ := hx
      obtain ⟨i, hi⟩ : ∃ v', EdV w v' := by
        by_contra hn; push Not at hn
        obtain ⟨i, hi⟩ := (C.ex)
        exact hn _ (e1 i hi)
      obtain rfl := inj l0.ne' h0 h hi hr e.symm
      obtain ⟨i, h1, h2⟩ := e2 v h
      exact ⟨i, h1, by rw [← h2]; exact hq i⟩ }, rfl, rfl⟩
end Cas
end Casc
end Crumple
