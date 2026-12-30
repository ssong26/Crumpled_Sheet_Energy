import Crumple2.StripV
import Crumple2.Conv
/-! # Triangles of a strip with a vertex that is no end of an edge -/
open Real Set Filter Topology MeasureTheory
open scoped InnerProductSpace
noncomputable section
namespace Crumple
open Crumple Crumple.Star Casc Vt
namespace Casc
variable {c b l : ℝ} {S : Cas b (b^2/l^2)}
def EP (u : Vt) : Prop := ∃ j, u = .E j ∨ u = .P j
lemma TrE0 {u v w : Vt} (h : Tr0 u v w) (j : ℕ) (k : u = .E j ∨ v = .E j ∨ w = .E j) : EP u ∧ EP v ∧ EP w := by
  cases h <;> simp at k <;> exact ⟨⟨_, by first | exact .inl rfl | exact .inr rfl⟩, ⟨_, by first | exact .inl rfl | exact .inr rfl⟩, ⟨_, by first | exact .inl rfl | exact .inr rfl⟩⟩
lemma TrE {u v w : Vt} (h : Tr u v w) (j : ℕ) (k : u = .E j) : EP u ∧ EP v ∧ EP w := by
  rcases h with h | h | h
  · exact TrE0 h j (.inl k)
  · have := TrE0 h j (.inr (.inr k)); exact ⟨this.2.2, this.1, this.2.1⟩
  · have := TrE0 h j (.inr (.inl k)); exact ⟨this.2.1, this.2.2, this.1⟩
/-- which vertices are ends of edges -/
def Nn (S : Cas b (b^2/l^2)) (u : Vt) : Prop := (∃ q, EdV u q ∧ 7 ≤ rk u) ∨ (S.V u).a ≤ 1/8 ∨ ∃ j, u = .E j
lemma znP (D : BD c b l S) (j : ℕ) : Nn S (.P j) := by
  rcases j with _ | j
  · right; left; rw [S.aP, ← D.x0]; exact S.wP 0
  · exact .inl ⟨.P (j+1+1), .inl rfl, by simp only [rk]; omega⟩
lemma znC (D : BD c b l S) (j : ℕ) : Nn S (.C j) := by
  rcases j with _ | j
  · right; left; rw [S.aC, ← D.x0]; exact S.wC 0
  · exact .inl ⟨.C (j+1+1), .inl rfl, by simp only [rk]; omega⟩
lemma znA (j i : ℕ) : Nn S (.A (j+1) i) := .inl ⟨.B (j+1) (i+1), .inl ⟨by omega, rfl, by omega, .inr rfl⟩, by simp only [rk]; omega⟩
lemma znA' (D : BD c b l S) (j i : ℕ) : Nn S (.A' j i) := by
  rcases j with _ | j
  · right; left; rw [← D.x0]; exact S.wA' i
  · exact .inl ⟨.A (j+1) i, .inl ⟨by omega, .inl ⟨rfl, rfl⟩⟩, by simp only [rk]; omega⟩
lemma znB (j i : ℕ) : Nn S (.B (j+1) (i+1)) := .inl ⟨.B' (j+1) (i+1), .inl ⟨by omega, rfl, rfl, by omega⟩, by simp only [rk]; omega⟩
lemma znB' (D : BD c b l S) (j i : ℕ) : Nn S (.B' j (i+1)) := by
  rcases j with _ | j
  · right; left; rw [← D.x0]; exact S.wB' _
  · exact .inl ⟨.B (j+1) (i+1), .inr ⟨by omega, rfl, rfl, by omega⟩, by simp only [rk]; omega⟩
lemma TrN0 (D : BD c b l S) {u v w : Vt} (h : Tr0 u v w) : Nn S u ∧ Nn S v ∧ Nn S w := by
  have e1 : ∀ j, Nn S (.E j) := fun j => .inr (.inr ⟨j, rfl⟩)
  have e2 : Nn S .P' := .inr (.inl (by rw [← D.x0]; exact S.wP'))
  have e3 : Nn S .C' := .inr (.inl (by rw [← D.x0]; exact S.wc2 0))
  have e4 : Nn S .A'' := .inr (.inl (by rw [← D.x0]; exact S.wa2 0))
  have p := znP D; have q := znC D; have a := znA (S := S); have a' := znA' D; have n := znB (S := S); have n' := znB' D
  cases h <;> refine ⟨?_, ?_, ?_⟩ <;> first | exact e1 _ | exact e2 | exact e3 | exact e4 | exact p _ | exact q _ | exact a _ _ | exact a' _ _ | exact n _ _ | exact n' _ _
lemma TrN (D : BD c b l S) {u v w : Vt} (h : Tr u v w) : Nn S u := by
  rcases h with h | h | h
  exacts [(TrN0 D h).1, (TrN0 D h).2.2, (TrN0 D h).2.1]
/-- the cylinder -/
def CV (M : ℕ) (b : ℝ) (x : E2) : E3 := !₂[x 0, (cvB M b (x 1)).1, (cvB M b (x 1)).2]
/-- the plate at the lower side -/
def Pzl (S : Cas b (b^2/l^2)) (M : ℕ) (x : E2) : Prop := x 1 < 0 ∧ S.KB M x = CV M b x
def Pzu (S : Cas b (b^2/l^2)) (M : ℕ) (x : E2) : Prop := 2*(M:ℝ) < x 1 ∧ S.KB M x = CV M b x
lemma TL_cl (D : BD c b l S) {M : ℕ} (hM : 2 ≤ M) {x y z : E2} (h : S.TL M x y z) : (∃ q, S.EB M x q) ∨ x 0 ≤ l/8 ∨ Pzl S M x ∧ Pzl S M y ∧ Pzl S M z := by
  have l0 : 0 < l := by linarith [D.l1]
  have M2 : (2:ℝ) ≤ M := by exact_mod_cast hM
  obtain ⟨e1, e2, e3, g1, g2, g3⟩ := Cas.TL_v D hM h
  obtain ⟨u, v, w, f, o, hh, rfl, rfl, rfl⟩ := h
  have F := f.full D.h0
  rcases le_or_gt (S.V u).b M with k | k
  · rcases TrN D f with ⟨q, hq, r⟩ | n | ⟨j, n⟩
    · obtain ⟨X⟩ := Cas.bend_vd D hM hq r k
      obtain ⟨i, hi⟩ := X.kind.ex
      exact .inl ⟨_, X.e1 i hi⟩
    · right; left; show l * (S.V u).a ≤ _; nlinarith
    · right; right
      have key : ∀ {t : Vt}, EP t → S.KB M (ph l (S.V t)) = S.KK (ph l (S.V t)) → S.KK (ph l (S.V t)) = sp b l (S.V t) → Pzl S M (ph l (S.V t)) := by
        rintro t ⟨j, ht⟩ h1 h2
        obtain ⟨a, y, e, hy⟩ : ∃ a y, S.V t = pl a y ∧ y < 0 := by
          rcases ht with rfl | rfl
          · exact ⟨_, _, S.hE j, div_neg_of_neg_of_pos (by norm_num) (by positivity)⟩
          · obtain ⟨y, e, -, h2⟩ := S.hP j; exact ⟨_, _, e, h2⟩
        refine ⟨by rw [e]; exact hy, ?_⟩
        rw [h1, h2, e]
        have e1 : (ph l (pl a y)) 1 = y := rfl
        unfold CV cvB arc; rw [e1, ite_eq_left (by linarith), ite_eq_left hy.le]
        ext i; fin_cases i <;> simp [sp, pl, ph, pt]
      obtain ⟨a1, a2, a3⟩ := TrE f j n
      exact ⟨key a1 e1 (Cas.KK_vert l0.ne' F), key a2 e2 (Cas.KK_vert l0.ne' F.rot), key a3 e3 (Cas.KK_vert l0.ne' F.rot.rot)⟩
  · have hi : (M:ℝ) ≤ (S.V u).b ∧ (M:ℝ) ≤ (S.V v).b ∧ (M:ℝ) ≤ (S.V w).b := (Cas.noStr D.ht f (n := M) (by omega)).resolve_left fun ⟨h1, _⟩ => by linarith
    obtain ⟨t, k1, k2, k3⟩ := Cas.tr_mu D.ht f hM ⟨by linarith [hi.1], by linarith [hi.2.1], by linarith [hi.2.2]⟩ hh
    have T := D.tw M u k1
    rcases TrN D t.rot.rot with ⟨q, hq, r⟩ | n | ⟨j, n⟩
    · obtain ⟨X⟩ := Cas.bend_vd' D hM hq r (by rw [T.2.1]; linarith)
      obtain ⟨i, hi⟩ := X.kind.ex
      have := X.e1 i hi
      obtain ⟨q, hq⟩ : ∃ q, S.EB M (rflP M (ph l (S.V (mu M u)))) q := ⟨_, this⟩
      rw [Cas.ph_tw T, rflP_rflP] at hq
      exact .inl ⟨_, hq⟩
    · rw [T.1] at n; right; left; show l * (S.V u).a ≤ _; nlinarith
    · have := mu_bk k1; rw [n] at this; exact this.elim
lemma Pz_rfl (D : BD c b l S) {M : ℕ} (hM : 2 ≤ M) {x : E2} (hx : l/8 ≤ x 0) (h : Pzl S M (rflP M x)) : Pzu S M x := by
  have h1 : 2*(M:ℝ) - x 1 < 0 := h.1
  refine ⟨by linarith, ?_⟩
  have e := S.KB_sym D (M := M) (by omega) (z := rflP M x) hx
  rw [rflP_rflP, h.2] at e
  have a : CV M b (rflP M x) = !₂[x 0, 2*M - x 1, 0] := by
    have e1 : (rflP M x) 1 = 2*M - x 1 := rfl
    unfold CV cvB arc; rw [e1, ite_eq_left (by have : (0:ℝ) ≤ M := by positivity
                                               linarith), ite_eq_left h1.le]; rfl
  rw [e, a, Cas.refl_calc D.b0.ne' M (x 0) (x 1) (by linarith)]; rfl
/-- kinds of vertices of a triangle of the bend -/
theorem TB_cl (D : BD c b l S) {M : ℕ} (hM : 2 ≤ M) {x y z : E2} (h : S.TB M x y z) : (∃ q, S.EB M x q) ∨ x 0 ≤ l/8 ∨ (Pzl S M x ∧ Pzl S M y ∧ Pzl S M z) ∨ (Pzu S M x ∧ Pzu S M y ∧ Pzu S M z) := by
  rcases h with h | h
  · rcases TL_cl D hM h with a | a | a
    exacts [.inl a, .inr (.inl a), .inr (.inr (.inl a))]
  · obtain ⟨-, -, -, g1, g2, g3⟩ := Cas.TL_v D hM h
    rcases TL_cl D hM (Cas.TL_rot (Cas.TL_rot h)) with ⟨q, a⟩ | a | ⟨a1, a2, a3⟩
    · exact .inl ⟨rflP M q, by rw [← Cas.EB_sym, rflP_rflP]; exact a⟩
    · exact .inr (.inl a)
    · exact .inr (.inr (.inr ⟨Pz_rfl D hM g3 a1, Pz_rfl D hM g2 a3, Pz_rfl D hM g1 a2⟩))
lemma CV_low {M : ℕ} {b : ℝ} {x : E2} (h : x 1 < 0) : CV M b x = !₂[x 0, x 1, 0] := by
  have : (0:ℝ) ≤ M := by positivity
  unfold CV cvB arc; rw [ite_eq_left (by linarith), ite_eq_left h.le]
/-- below the axis: triangle or plate -/
lemma low_cl (D : BD c b l S) {M : ℕ} (hM : 2 ≤ M) {z : E2} (h0 : l/8 ≤ z 0) (h1 : z 0 < l*(69/32)) (h2 : -3 ≤ z 1) (h3 : z 1 ≤ M) :
    Pzl S M z ∨ ∃ x y w, S.TL M x y w ∧ ∃ α β γ : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ ∧ α + β + γ = 1 ∧ z = α • x + β • y + γ • w := by
  have l0 : 0 < l := by linarith [D.l1]
  have M2 : (2:ℝ) ≤ M := by exact_mod_cast hM
  obtain ⟨u, v, w, f, o, α, β, γ, a, b', c', s, e, m⟩ := S.cov3 (z := pt (z 0/l) (z 1)) (S.dom_of D (by show 1/8 ≤ z 0/l; rw [le_div_iff₀ l0]; linarith) h2 (by show z 0/l < _; rw [div_lt_iff₀ l0]; linarith))
  have ez : z = α • ph l (S.V u) + β • ph l (S.V v) + γ • ph l (S.V w) := by
    have e0 := congrArg (fun p : E2 => p 0) e; have e1 := congrArg (fun p : E2 => p 1) e
    simp [pt, Cas.p] at e0 e1
    ext i; fin_cases i
    · simp [ph, pt]; field_simp at e0; linarith
    · simp [ph, pt]; linarith
  have z1 : z 1 = α * (S.V u).b + β * (S.V v).b + γ * (S.V w).b := by rw [ez]; simp [ph, pt]
  have cb : ∀ r : ℝ, r ≤ (S.V u).b → r ≤ (S.V v).b → r ≤ (S.V w).b → r ≤ z 1 := fun r k1 k2 k3 => by
    rw [z1]; have := mul_le_mul_of_nonneg_left k1 a; have := mul_le_mul_of_nonneg_left k2 b'; have := mul_le_mul_of_nonneg_left k3 c'
    have : r = α * r + β * r + γ * r := by rw [← add_mul, ← add_mul, s, one_mul]
    linarith
  rcases f with f | ⟨f1, f2, f3⟩
  · right
    refine ⟨_, _, _, ⟨u, v, w, f, o, ?_, rfl, rfl, rfl⟩, α, β, γ, a, b', c', s, ez⟩
    have k : ((2*M-1 : ℕ):ℝ) = 2*M-1 := by rw [Nat.cast_sub (by omega)]; push_cast; ring
    have := (Cas.noStr D.ht f (n := 2*M-1) (by omega)).resolve_right fun ⟨k1, k2, k3⟩ => by
      have := cb _ k1 k2 k3; rw [k] at this; linarith
    rwa [k] at this
  · left
    have key : ∀ {t : Vt}, EFv t → (S.V t).b < 0 ∧ sp b l (S.V t) = !₂[l * (S.V t).a, (S.V t).b, 0] := by
      rintro t ⟨j, rfl | rfl⟩
      · rw [S.hE]; exact ⟨div_neg_of_neg_of_pos (by norm_num) (by positivity), by simp [sp, pl]⟩
      · rw [S.hF]; exact ⟨by show (-3:ℝ) < 0; norm_num, by simp [sp, pl]⟩
    obtain ⟨g1, s1⟩ := key f1; obtain ⟨g2, s2⟩ := key f2; obtain ⟨g3, s3⟩ := key f3
    have zn : z 1 < 0 := by
      rw [z1]
      rcases a.eq_or_lt with a0 | a0
      · rcases b'.eq_or_lt with b0 | b0
        · have : γ = 1 := by linarith
          rw [← a0, ← b0, this]; linarith
        · have := mul_neg_of_pos_of_neg b0 g2; have := mul_nonpos_of_nonneg_of_nonpos c' g3.le; rw [← a0]; linarith
      · have := mul_neg_of_pos_of_neg a0 g1; have := mul_nonpos_of_nonneg_of_nonpos c' g3.le; have := mul_nonpos_of_nonneg_of_nonpos b' g2.le; linarith
    refine ⟨zn, ?_⟩
    rw [CV_low zn, Cas.KB_low h1 l0 h3]; unfold Cas.KK; rw [m, s1, s2, s3, ez]
    ext i; fin_cases i <;> simp [ph, pt]
theorem all_cl (D : BD c b l S) {M : ℕ} (hM : 2 ≤ M) {z : E2} (h0 : l/8 ≤ z 0) (h1 : z 0 < l*(69/32)) (h2 : -3 ≤ z 1) (h3 : z 1 ≤ 2*M+3) :
    S.KB M z = CV M b z ∨ ∃ x y w, S.TB M x y w ∧ ∃ α β γ : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ ∧ α + β + γ = 1 ∧ z = α • x + β • y + γ • w := by
  rcases le_total (z 1) M with k | k
  · rcases low_cl D hM h0 h1 h2 k with h | ⟨x, y, w, t, r⟩
    exacts [.inl h.2, .inr ⟨x, y, w, .inl t, r⟩]
  · have r1 : (rflP M z) 1 = 2*M - z 1 := rfl
    rcases low_cl D hM (z := rflP M z) h0 h1 (by rw [r1]; linarith) (by rw [r1]; linarith) with h | ⟨x, y, w, t, α, β, γ, a, b', c', s, e⟩
    · exact .inl (Pz_rfl D hM h0 h).2
    · refine .inr ⟨rflP M w, rflP M y, rflP M x, .inr (by rwa [rflP_rflP, rflP_rflP, rflP_rflP]), γ, β, α, c', b', a, by linarith, ?_⟩
      rw [← rflP_rflP M z, e, Cas.rflP_comb _ s]; abel
end Casc
section strip
variable {c : ℝ} {M : ℕ} {φ l : ℝ} {S : Cas (φ/(8*M)) ((φ/(8*M))^2/l^2)}
/-- the plates at the bend `k` -/
def PZ (M : ℕ) (φ l : ℝ) (S : Cas (φ/(8*M)) ((φ/(8*M))^2/l^2)) (k : Fin 3) (up : Bool) (x : E2) : Prop :=
  (if up then Yk M φ k + 2 * Nk M k < x 1 else x 1 < Yk M φ k) ∧ KZ M φ l S x = PF M φ x ∧ x ∈ Bd M φ k
variable (P : SP c M φ l S)
include P
theorem TS_cl {x y z : E2} (h : TS M φ l S x y z) : (∃ q, EZ M φ l S x q) ∨ x 0 ≤ l/8 ∨ ∃ k u, PZ M φ l S k u x ∧ PZ M φ l S k u y ∧ PZ M φ l S k u z := by
  obtain ⟨k, h⟩ := h
  have N := hN2 P k
  have r := Cas.TB_rot h
  have key : ∀ {p : E2}, Casc.Rg l (Nk M k) (p - pt 0 (Yk M φ k)) → S.KB (Nk M k) (p - pt 0 (Yk M φ k)) = CV (Nk M k) (φ/(8*M)) (p - pt 0 (Yk M φ k)) → KZ M φ l S p = PF M φ p := fun {p} g e => by
    obtain ⟨-, g1, g2⟩ := g
    have e1 : (p - pt 0 (Yk M φ k)) 1 = p 1 - Yk M φ k := by simp [pt]
    have e2 : pt (p 0) (p 1 - Yk M φ k) = p - pt 0 (Yk M φ k) := by ext i; fin_cases i <;> simp [pt]
    rw [e1] at g1 g2
    have hb : p ∈ Bd M φ k := ⟨by linarith, by linarith⟩
    rw [P.KS_band hb, P.PF_act k hb, SB_act, SB_act, e2, e]; rfl
  have b1 := TB_b P.bd N h; have b2 := TB_b P.bd N r; have b3 := TB_b P.bd N (Cas.TB_rot r)
  have o : ∀ p : E2, (p - pt 0 (Yk M φ k)) 1 = p 1 - Yk M φ k := fun p => by simp [pt]
  rcases TB_cl P.bd N h with ⟨q, a⟩ | a | ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩
  · exact .inl ⟨q + pt 0 (Yk M φ k), k, by rwa [add_sub_cancel_right]⟩
  · right; left; simpa [pt] using a
  · refine .inr (.inr ⟨k, false, ⟨?_, key b1 a1.2, ⟨by have := b1.2.1; rw [o] at this; linarith, by have := b1.2.2; rw [o] at this; linarith⟩⟩, ⟨?_, key b2 a2.2, ⟨by have := b2.2.1; rw [o] at this; linarith, by have := b2.2.2; rw [o] at this; linarith⟩⟩, ⟨?_, key b3 a3.2, ⟨by have := b3.2.1; rw [o] at this; linarith, by have := b3.2.2; rw [o] at this; linarith⟩⟩⟩)
    · have := a1.1; rw [o] at this; simpa using this
    · have := a2.1; rw [o] at this; simpa using this
    · have := a3.1; rw [o] at this; simpa using this
  · refine .inr (.inr ⟨k, true, ⟨?_, key b1 a1.2, ⟨by have := b1.2.1; rw [o] at this; linarith, by have := b1.2.2; rw [o] at this; linarith⟩⟩, ⟨?_, key b2 a2.2, ⟨by have := b2.2.1; rw [o] at this; linarith, by have := b2.2.2; rw [o] at this; linarith⟩⟩, ⟨?_, key b3 a3.2, ⟨by have := b3.2.1; rw [o] at this; linarith, by have := b3.2.2; rw [o] at this; linarith⟩⟩⟩)
    · have := a1.1; rw [o] at this; simp; linarith
    · have := a2.1; rw [o] at this; simp; linarith
    · have := a3.1; rw [o] at this; simp; linarith
/-- a point of the strip: cylinder or in a triangle -/
theorem ZS {z : E2} (h0 : l/8 ≤ z 0) (h1 : z 0 < l*(69/32)) : KZ M φ l S z = PF M φ z ∨ ∃ x y w, TS M φ l S x y w ∧ ∃ α β γ : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ ∧ α + β + γ = 1 ∧ z = α • x + β • y + γ • w := by
  by_cases h' : ∃ k, z ∈ Bd M φ k
  · obtain ⟨k, hb⟩ := h'
    have e1 : (z - pt 0 (Yk M φ k)) 1 = z 1 - Yk M φ k := by simp [pt]
    have e0 : (z - pt 0 (Yk M φ k)) 0 = z 0 := by simp [pt]
    have e2 : pt (z 0) (z 1 - Yk M φ k) = z - pt 0 (Yk M φ k) := by ext i; fin_cases i <;> simp [pt]
    rcases all_cl P.bd (hN2 P k) (z := z - pt 0 (Yk M φ k)) (by rw [e0]; exact h0) (by rw [e0]; exact h1) (by rw [e1]; linarith [hb.1]) (by rw [e1]; linarith [hb.2]) with h | ⟨x, y, w, t, α, β, γ, a, b', c', s, e⟩
    · left; rw [P.KS_band hb, P.PF_act k hb, SB_act, SB_act, e2, h]; rfl
    · refine .inr ⟨x + pt 0 (Yk M φ k), y + pt 0 (Yk M φ k), w + pt 0 (Yk M φ k), ⟨k, by simpa using t⟩, α, β, γ, a, b', c', s, ?_⟩
      have : z = (z - pt 0 (Yk M φ k)) + (α + β + γ) • pt 0 (Yk M φ k) := by rw [s, one_smul]; abel
      rw [this, e]; module
  · left; unfold KZ; rw [dite_eq_right h']
end strip
end Crumple
