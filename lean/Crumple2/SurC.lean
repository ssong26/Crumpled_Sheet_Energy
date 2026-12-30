import Crumple2.SurM
/-! # Codes of the vertices: finiteness and sums -/
open Real Set Filter Topology MeasureTheory
open scoped InnerProductSpace ENNReal
noncomputable section
namespace Crumple
open Crumple Crumple.Star Casc RL
namespace Casc
/-- vertices of the rows `≥ 1` by row, type and position -/
def mkV (r : ℕ) (τ : Fin 6) (i : ℕ) : Vt := (![Vt.C r, Vt.B r i, Vt.B' r i, Vt.P r, Vt.A r i, Vt.A' r i] : Fin 6 → Vt) τ
lemma mkV_ex {b ν : ℝ} (S : Cas b ν) {w : Vt} (h : 7 ≤ rk w) {n : ℕ} (hb : (S.V w).b ≤ n) : ∃ τ i, i ≤ 2^(rw' w) * n ∧ w = mkV (rw' w) τ i := by
  have key : ∀ {j i a : ℕ}, i ≤ a → ((a:ℕ):ℝ)/2^j ≤ n → i ≤ 2^j*n := fun {j i a} h1 h2 => h1.trans ((Cas.hle a j n).1 h2)
  rcases w with j | j | _ | _ | _ | j | j | ⟨j, i⟩ | ⟨j, i⟩ | ⟨j, i⟩ | ⟨j, i⟩ <;> try (exfalso; simp [rk] at h; done)
  · exact ⟨3, 0, Nat.zero_le _, rfl⟩
  · exact ⟨0, 0, Nat.zero_le _, rfl⟩
  · obtain ⟨j, rfl⟩ : ∃ j', j = j'+1 := ⟨j-1, by simp only [rk] at h; omega⟩
    rw [(Cas.hgt j i).1] at hb; exact ⟨4, i, key (by omega) hb, rfl⟩
  · rw [(Cas.hgt j i).2.1] at hb; exact ⟨5, i, key (by omega) hb, rfl⟩
  · obtain ⟨j, rfl⟩ : ∃ j', j = j'+1 := ⟨j-1, by simp only [rk] at h; omega⟩
    rw [(Cas.hgt j i).2.2.1] at hb; exact ⟨1, i, key (by omega) hb, rfl⟩
  · rw [(Cas.hgt j i).2.2.2] at hb; exact ⟨2, i, key (by omega) hb, rfl⟩
end Casc
lemma sum_rows {k : ℝ} (k0 : 0 ≤ k) (n : ℕ) : ∑' r : ℕ, ∑' i : ℕ, (if i ≤ 2^r*n then ENNReal.ofReal ((2^r)⁻¹^2*((5/3)^r*k)) else 0) ≤ ENNReal.ofReal (6*(n+1)*k) := by
  have one : ∀ r : ℕ, ∑' i : ℕ, (if i ≤ 2^r*n then ENNReal.ofReal ((2^r)⁻¹^2*((5/3)^r*k)) else 0) ≤ ENNReal.ofReal ((n+1)*k*(5/6)^r) := fun r => by
    rw [tsum_eq_sum (s := Finset.range (2^r*n+1)) (fun i hi => if_neg (by simpa [Nat.lt_succ_iff] using hi))]
    rw [Finset.sum_congr rfl (fun i hi => if_pos (by simpa [Nat.lt_succ_iff] using hi)), Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have p : (1:ℝ) ≤ 2^r := one_le_pow₀ (by norm_num)
    have a : ((2^r*n+1 : ℕ):ℝ) ≤ 2^r*(n+1) := by push_cast; nlinarith
    have e : (5/6:ℝ)^r = 2^r * ((2^r)⁻¹^2*(5/3)^r) := by
      rw [show (5/6:ℝ) = 2⁻¹*(5/3) by norm_num, mul_pow, inv_pow]; field_simp
    calc _ ≤ (2^r*(n+1)) * ((2^r)⁻¹^2*((5/3)^r*k)) := mul_le_mul_of_nonneg_right a (by positivity)
      _ = _ := by rw [e]; ring
  refine (ENNReal.tsum_le_tsum one).trans (le_of_eq ?_)
  have hs : Summable fun r : ℕ => (n+1)*k*(5/6:ℝ)^r := (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun r => by positivity) hs, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  congr 1; norm_num; ring
namespace Sys
variable {S : Star} {Y : Sys S} {θ l : ℝ} {M : ℕ} {c₀ c B lam : ℝ} {hS : S.Cls c θ l} {K : E2 → E3} {A F : Y.J → AI} {E : S.V → E2 → E2 → Prop}
abbrev Cd (Y : Sys S) : Type := (Unit ⊕ Y.J ⊕ Y.J) ⊕ (S.V × (Fin 3 × Bool × Fin 6) × ℕ × ℕ)
/-- place of a code -/
def dec (θ l : ℝ) (M : ℕ) (S0 : ∀ v, Cas (Y.φ v/(8*M)) ((Y.φ v/(8*M))^2/Y.k v^2)) : Cd Y → E2
  | .inl (.inl _) => 0
  | .inl (.inr (.inl j)) => xG θ l j
  | .inl (.inr (.inr j)) => xH j
  | .inr (v, (k, σ, τ), r, i) => (Y.A v).zinv ((if σ then ph (Y.k v) ((S0 v).V (mkV r τ i)) else rflP (Nk M k) (ph (Y.k v) ((S0 v).V (mkV r τ i)))) + pt 0 (Yk M (Y.φ v) k))
/-- scales of a code -/
def Cz (M : ℕ) (l : ℝ) (t l' : ℝ) : Cd Y → Prop
  | .inl (.inl _) => t = 1 ∧ l' = l
  | .inl (.inr (.inl j)) => t = 1 ∧ l' = Y.k j.1
  | .inl (.inr (.inr j)) => t = (Y.A j.1).t/2 ∧ l' = Y.k j.1
  | .inr (v, _, r, i) => t = (Y.A v).t * (2^r)⁻¹ ∧ l' = (5/3)^r*Y.k v ∧ i ≤ 2^r*(6*M)
lemma Ki.code {H : Y.Ok M c₀ c B lam θ l hS} {S0 : ∀ v, Cas (Y.φ v/(8*M)) ((Y.φ v/(8*M))^2/Y.k v^2)} {D : E2 →L[ℝ] E3} {x : E2} {t θ' l' : ℝ} (h : Ki H E S0 D x t θ' l') :
    ∃ d : Cd Y, dec θ l M S0 d = x ∧ Cz M l t l' d := by
  cases h
  case O => exact ⟨.inl (.inl ()), rfl, rfl, rfl⟩
  case G j => exact ⟨.inl (.inr (.inl j)), rfl, rfl, rfl⟩
  case H j _ _ => exact ⟨.inl (.inr (.inr j)), rfl, rfl, rfl⟩
  case B v r k w rv e hx n d =>
    have hb : ((S0 v).V w).b ≤ ((6*M : ℕ):ℝ) := n.b.trans (by
      have : Nk M k ≤ 6*M := by fin_cases k <;> simp [Nk] <;> omega
      exact_mod_cast this)
    obtain ⟨τ, i, hi, e⟩ := mkV_ex (S0 v) n.rk hb
    rw [n.r] at hi e
    rcases n.z with z | z
    · refine ⟨.inr (v, (k, true, τ), r, i), ?_, rfl, rfl, hi⟩
      show (Y.A v).zinv ((if true = true then _ else _) + _) = x
      rw [if_pos rfl, ← e, ← z, Sim.zinv_z]
    · refine ⟨.inr (v, (k, false, τ), r, i), ?_, rfl, rfl, hi⟩
      show (Y.A v).zinv ((if false = true then _ else _) + _) = x
      rw [if_neg (by simp), ← e, ← z, Sim.zinv_z]
section
variable (H : Y.Ok M c₀ c B lam θ l hS) {S0 : ∀ v, Cas (Y.φ v/(8*M)) ((Y.φ v/(8*M))^2/Y.k v^2)} {cc : ℝ} {W : Set E2} (D : ∀ w : W, Dt H K E S0 cc (w : E2))
include H
lemma cd_inj {f : W → Cd Y} (hf : ∀ w, dec θ l M S0 (f w) = (w : E2)) : Function.Injective f := fun a b e => Subtype.ext (by rw [← hf a, ← hf b, e])
include D
lemma cd_countable : Countable W := by
  choose f h1 h2 using fun w => (D w).ki.code
  have : Countable Y.J := Finite.to_countable
  exact (cd_inj H h1).countable
lemma cd_fin {τ : ℝ} (τ0 : 0 < τ) : {w : W | τ ≤ (D w).t}.Finite := by
  choose f h1 h2 using fun w => (D w).ki.code
  obtain ⟨R, hR⟩ : ∃ R : ℕ, (2^R : ℝ)⁻¹ < τ := by
    obtain ⟨R, h⟩ := exists_pow_lt_of_lt_one τ0 (show (1/2:ℝ) < 1 by norm_num)
    exact ⟨R, by rwa [one_div, inv_pow] at h⟩
  let Z : Set (Cd Y) := (Sum.inl '' univ) ∪ Sum.inr '' (univ ×ˢ (univ ×ˢ (Iic R ×ˢ Iic (2^R*(6*M)))))
  have Zf : Z.Finite := by
    refine .union (Set.finite_univ.image _) (.image _ ?_)
    exact finite_univ.prod (finite_univ.prod ((finite_Iic _).prod (finite_Iic _)))
  refine (Zf.preimage (cd_inj H h1).injOn).subset fun w hw => ?_
  show f w ∈ Z
  have c := h2 w
  rcases e : f w with a | ⟨v, k, r, i⟩
  · exact .inl ⟨a, trivial, rfl⟩
  · rw [e] at c
    obtain ⟨c1, -, c3⟩ := c
    have hr : r ≤ R := by
      by_contra q; push Not at q
      have : τ ≤ (Y.A v).t * (2^r)⁻¹ := by rw [← c1]; exact hw
      have a := (H.fr v).t1; have b := (Y.A v).t0
      have : ((2:ℝ)^r)⁻¹ ≤ (2^R)⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) q.le)
      have : 0 < ((2:ℝ)^r)⁻¹ := by positivity
      nlinarith
    refine .inr ⟨(v, k, r, i), ⟨trivial, trivial, hr, c3.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hr))⟩, rfl⟩
/-- constant of the sum -/
def Cs (M : ℕ) (c B lam : ℝ) : ℝ := 1 + 2*(c⁻¹*nZ M)*(B*(B*lam)) + 216*(6*M+1)*c⁻¹*(B*(B*lam))
omit D in
lemma cardJ : (Fintype.card Y.J : ℝ) ≤ c⁻¹ * nZ M := by
  have : Fintype.card Y.J ≤ Fintype.card S.V * nZ M := by
    unfold J; rw [Fintype.card_sigma]
    refine (Finset.sum_le_card_nsmul _ _ (nZ M) fun v _ => ?_).trans (by simp)
    rw [Fintype.card_fin]
    by_cases r : S.real v
    · exact (H.real v r).2.2.1.le
    · rw [(H.flat v r).2.1]; unfold nZ; omega
  calc _ ≤ ((Fintype.card S.V * nZ M : ℕ):ℝ) := by exact_mod_cast this
    _ ≤ _ := by push_cast; exact mul_le_mul_of_nonneg_right hS.card (Nat.cast_nonneg _)
lemma cd_sum (hc : 0 < c) {e : ℝ} (e2 : e ≤ 2) : ∑' w, ENNReal.ofReal ((D w).t^(4-e) * (D w).l') ≤ ENNReal.ofReal (Cs M c B lam * l) := by
  choose f h1 h2 using fun w => (D w).ki.code
  have l0 := hS.val.l0; have B0 := H.B0; have lam0 := H.lam0
  set k1 := B*(B*lam)*l with hk1
  have k10 : 0 ≤ k1 := by positivity
  have kb : ∀ v, 0 ≤ Y.k v ∧ Y.k v ≤ k1 := fun v => ⟨by linarith [H.kp v], (H.kl2 v).trans (by
    have h1 : lam*l ≤ B*(lam*l) := le_mul_of_one_le_left (by positivity) H.B1
    calc _ ≤ B*(B*(lam*l)) := mul_le_mul_of_nonneg_left h1 B0.le
      _ = _ := by rw [hk1]; ring)⟩
  let g : Cd Y → ℝ≥0∞
    | .inl (.inl _) => ENNReal.ofReal l
    | .inl (.inr (.inl j)) => ENNReal.ofReal k1
    | .inl (.inr (.inr j)) => ENNReal.ofReal k1
    | .inr (v, _, r, i) => if i ≤ 2^r*(6*M) then ENNReal.ofReal ((2^r)⁻¹^2*((5/3)^r*k1)) else 0
  have pw : ∀ {t : ℝ}, 0 < t → t ≤ 1 → t^(4-e) ≤ t^2 ∧ t^(4-e) ≤ 1 := fun {t} t0 t1 => by
    have : t^(4-e) ≤ t^(2:ℝ) := rpow_le_rpow_of_exponent_ge t0 t1 (by linarith)
    rw [rpow_two] at this; exact ⟨this, this.trans (pow_le_one₀ t0.le t1)⟩
  have le : ∀ w, ENNReal.ofReal ((D w).t^(4-e) * (D w).l') ≤ g (f w) := fun w => by
    have t0 : 0 < (D w).t := by rw [← (D w).V.ht]; exact (D w).V.X.A.t0
    obtain ⟨-, t1⟩ := (D w).ki.bg
    obtain ⟨p1, p2⟩ := pw t0 t1
    have cz := h2 w
    rcases q : f w with (_ | j | j) | ⟨v, k, r, i⟩ <;> rw [q] at cz
    · rw [cz.2]; exact ENNReal.ofReal_le_ofReal (by nlinarith)
    · rw [cz.2]; exact ENNReal.ofReal_le_ofReal (by nlinarith [kb j.1])
    · rw [cz.2]; exact ENNReal.ofReal_le_ofReal (by nlinarith [kb j.1])
    · obtain ⟨c1, c2, c3⟩ := cz
      show _ ≤ if _ then _ else _
      rw [if_pos c3, c2]; refine ENNReal.ofReal_le_ofReal ?_
      have a := (H.fr v).t1; have b := (Y.A v).t0
      have : (D w).t ≤ (2^r)⁻¹ := by rw [c1]; exact mul_le_of_le_one_left (by positivity) a
      have := pow_le_pow_left₀ t0.le this 2
      exact mul_le_mul (p1.trans this) (mul_le_mul_of_nonneg_left (kb v).2 (by positivity)) (mul_nonneg (by positivity) (kb v).1) (by positivity)
  refine (ENNReal.tsum_le_tsum le).trans ((ENNReal.tsum_comp_le_tsum_of_injective (cd_inj H h1) g).trans ?_)
  have cV := hS.card
  rw [ENNReal.summable.tsum_sum ENNReal.summable, ENNReal.summable.tsum_sum ENNReal.summable, ENNReal.summable.tsum_sum ENNReal.summable]
  have s1 : ∑' x : Unit, g (.inl (.inl x)) ≤ ENNReal.ofReal l := by rw [tsum_fintype]; simp [g]
  have sJ : ∑' x : Y.J, ENNReal.ofReal k1 ≤ ENNReal.ofReal (c⁻¹*nZ M*k1) := by
    rw [tsum_fintype, Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (by simpa using cardJ H) k10)
  have s4 : ∑' x : S.V × (Fin 3 × Bool × Fin 6) × ℕ × ℕ, g (.inr x) ≤ ENNReal.ofReal (216*(6*M+1)*c⁻¹*k1) := by
    rw [ENNReal.tsum_prod']
    have : ∀ v : S.V, ∑' x : (Fin 3 × Bool × Fin 6) × ℕ × ℕ, g (.inr (v, x)) ≤ ENNReal.ofReal (216*(6*M+1)*k1) := fun v => by
      rw [ENNReal.tsum_prod']
      have : ∀ q : Fin 3 × Bool × Fin 6, ∑' x : ℕ × ℕ, g (.inr (v, q, x)) ≤ ENNReal.ofReal (6*(6*M+1)*k1) := fun q => by
        rw [ENNReal.tsum_prod']
        have := sum_rows k10 (6*M); push_cast at this; exact this
      refine (ENNReal.tsum_le_tsum this).trans ?_
      rw [tsum_fintype, Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
      simp [Fintype.card_prod]; ring
    refine (ENNReal.tsum_le_tsum this).trans ?_
    rw [tsum_fintype, Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [Finset.card_univ]
    have : 0 ≤ 216*(6*(M:ℝ)+1)*k1 := by positivity
    nlinarith [mul_le_mul_of_nonneg_right cV this]
  refine (add_le_add (add_le_add s1 (add_le_add sJ sJ)) s4).trans ?_
  have ci : 0 ≤ c⁻¹ := by positivity
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  rw [hk1]; unfold Cs; ring
end
end Sys
end Crumple
