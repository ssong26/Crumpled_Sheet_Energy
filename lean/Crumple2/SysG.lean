import Crumple2.SysF
/-! # Existence of the system of strips, third part -/
open Real Set Filter Topology MeasureTheory
open scoped InnerProductSpace
noncomputable section
namespace Crumple
open Crumple.Star Casc RL

/-- simultaneous choice of the perturbation -/
lemma pre_gen {M : ℕ} {A : ℝ} (A1 : 1 ≤ A) {Bq : ℝ} (hq : B1' A ≤ Bq) (Bz : ℝ) {d : ℝ} (d0 : 0 < d) : ∃ η > 0, ∀ {S : Star} {c θ l : ℝ} {hS : S.Cls c θ l} {C1 : L5} {Fr : S.V → Sim} {φ : S.V → ℝ} (_ : Pre S A c θ l hS C1 Fr φ)
    (b k : S.V → ℝ) (K : S.V → E2 → E3) (T : S.V → E2 → E2 → E2 → Prop) (m : S.V → ℕ) (R : S.V → RL) (_ : ∀ v, Blk Bz (b v) (k v) (φ v) (K v) (T v) (m v) (R v)) (_ : ∀ v, m v ≤ nZ M)
    (_ : ∀ v, 2*Bz ≤ k v) (_ : ∀ v, Bz * b v ≤ Bq * θ) (lam : ℝ) (_ : 0 < lam),
    ∃ x y z : ℝ, |x| ≤ d ∧ |y| ≤ d ∧ |z| ≤ d ∧ ∀ v, ∀ i ≤ m v,
      lam*η ≤ Bq^2 * |Ft (b v^2) ((R v).N i) (oL lam (S.κ v) (b v) (k v) ((Fr v).G.symm (Casc.sp θ l ⟨0, 0, C1.X+x, C1.Y+y, C1.Z+z⟩)))| ∧
      lam*η ≤ Bq^2 * |Fn (b v^2) ((R v).N i) (oL lam (S.κ v) (b v) (k v) ((Fr v).G.symm (Casc.sp θ l ⟨0, 0, C1.X+x, C1.Y+y, C1.Z+z⟩)))| := by
  have B11 : 1 ≤ Bq := by
    have : 1 ≤ A^6 := one_le_pow₀ A1
    unfold B1' at hq; nlinarith
  set n := ⌈A⌉₊ * ((nZ M + 1) * 2) with hn
  obtain ⟨η, η0, -, hgen⟩ := gen_fin (show 1 ≤ 192*Bq^2 by nlinarith) n
  have n0 : (0:ℝ) ≤ n := by positivity
  set δ := d/(n+1) with hδ
  have δ0 : 0 < δ := by positivity
  have δn : δ*n ≤ d := by rw [hδ, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith
  refine ⟨δ*η, by positivity, fun {S c θ l hS C1 Fr φ} P b k K T m R hR hm hk hb lam lam0 => ?_⟩
  have θ0 := P.H.θ0
  have Bz2 : ∀ v, 2 ≤ Bz := fun v => (hR v).ok.B2
  have g : ∀ v i, ∃ p : (ℝ × ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ × ℝ), i ≤ m v → (okf (192*Bq^2) p.1 ∧ okf (192*Bq^2) p.2 ∧ ∀ x : ℝ × ℝ × ℝ,
      ((1+b v^2*((R v).N i).Y) * ((Fr v).G.symm (Casc.sp θ l C1 + dv θ l (δ*x.1, δ*x.2.1, δ*x.2.2))) 1 + b v*((R v).N i).Z * ((Fr v).G.symm (Casc.sp θ l C1 + dv θ l (δ*x.1, δ*x.2.1, δ*x.2.2))) 2 = δ*θ^2 * af p.1 x) ∧
      ((1+b v^2*((R v).N i).Y) * ((Fr v).G.symm (Casc.sp θ l C1 + dv θ l (δ*x.1, δ*x.2.1, δ*x.2.2))) 2 - b v*((R v).N i).Z * ((Fr v).G.symm (Casc.sp θ l C1 + dv θ l (δ*x.1, δ*x.2.1, δ*x.2.2))) 1 = δ*θ * af p.2 x)) := fun v i => by
    by_cases hi : i ≤ m v
    · obtain ⟨g1, g2, g3⟩ := (hR v).gh (hk v) hi
      obtain ⟨⟨p, p1, p2⟩, q, q1, q2⟩ := fun_af ((P.fr v _ P.H).mono hq θ0 P.H.l0) (Casc.sp θ l C1) g1 g2 (g3.trans (hb v)) P.H.l1 θ0 P.H.θ1 δ0
      exact ⟨(p, q), fun _ => ⟨p1, q1, fun x => ⟨p2 x, q2 x⟩⟩⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose p hp using g
  obtain ⟨x, ⟨x1, x2, x3⟩, hx⟩ := hgen (S.V × (Fin (nZ M + 1) × Bool)) (fun u => cond u.2.2 (p u.1 (min u.2.1 (m u.1))).1 (p u.1 (min u.2.1 (m u.1))).2) (by
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, hn]
    exact Nat.mul_le_mul_right _ (by exact_mod_cast P.H.card.trans (Nat.le_ceil _))) (by
    rintro ⟨v, i, _ | _⟩
    · exact (hp v _ (min_le_right _ _)).2.1
    · exact (hp v _ (min_le_right _ _)).1)
  have sm : ∀ t : ℝ, |t| ≤ n → |δ*t| ≤ d := fun t ht => by
    rw [abs_mul, abs_of_pos δ0]; exact (by gcongr : δ*|t| ≤ δ*n).trans δn
  refine ⟨_, _, _, sm _ x1, sm _ x2, sm _ x3, fun v i hi => ?_⟩
  have κ0 : 0 < S.κ v := by have := P.κA v; have := P.H.A0; by_contra h; push Not at h; nlinarith
  have b0 := (hR v).b0
  have hb' : b v ≤ Bq * θ := le_trans (le_mul_of_one_le_left b0.le (by linarith [Bz2 v])) (hb v)
  have hi' : ((⟨i, by have := hm v; omega⟩ : Fin (nZ M + 1)) : ℕ) ⊓ m v = i := min_eq_left hi
  have h1 := hx (v, ⟨i, by have := hm v; omega⟩, true)
  have h2 := hx (v, ⟨i, by have := hm v; omega⟩, false)
  simp only [cond_true, cond_false] at h1 h2
  rw [hi'] at h1 h2
  obtain ⟨-, -, e⟩ := hp v i hi
  obtain ⟨e1, e2⟩ := e x
  rw [P.H.sp_dv, (Ft_oL κ0.ne' b0.ne' _ _).1, (Ft_oL κ0.ne' b0.ne' _ _).2, e1, e2]
  exact ⟨(nd_of B11 θ0 b0 hb' κ0 (hS.κ0 v).2 lam0 δ0 η0 h1).1, (nd_of B11 θ0 b0 hb' κ0 (hS.κ0 v).2 lam0 δ0 η0 h2).2⟩
end Crumple
