import Crumple2.SysG
/-! # Existence of the system of strips, last part -/
open Real Set Filter Topology MeasureTheory
open scoped InnerProductSpace
noncomputable section
namespace Crumple
open Crumple.Star Casc RL

theorem sys_ex {M : ℕ} {c₀ β : ℝ} (hM : 23 ≤ M) (hβ : π/(8*M) ≤ β) (hbd : ∀ b l : ℝ, 0 < b → b ≤ β → 1 ≤ l → ∃ S : Cas b (b^2/l^2), BD c₀ b l S ∧ LowS b l S) {c : ℝ} (c0 : 0 < c) :
    ∃ B : ℝ, ∀ lam ≥ B, ∀ (θ l : ℝ) (S : Star) (hS : S.Cls c θ l), ∃ Y : Sys S, Y.Ok M c₀ c B lam θ l hS := by
  have M0 : (23:ℝ) ≤ M := by exact_mod_cast hM
  obtain ⟨A', A0', hA'⟩ := pre_ex c0
  by_cases A1 : 1 ≤ A'
  swap
  · refine ⟨0, fun lam _ θ l S hS => absurd ?_ A1⟩
    obtain ⟨C, _, _, P⟩ := hA' θ l S hS
    exact P.H.A1
  generalize A' = A at *
  have B11 : 1 ≤ B1' A := by
    have : 1 ≤ A^6 := one_le_pow₀ A1
    unfold B1'; nlinarith
  set z := |Bs M| + 1 with hz
  have z1 : 1 ≤ z := by rw [hz]; linarith [abs_nonneg (Bs M)]
  have zB : Bs M ≤ z := by rw [hz]; linarith [le_abs_self (Bs M)]
  set d := 1/(24000*A^2) with hdd
  have d0 : 0 < d := by positivity
  obtain ⟨η, η0, hη⟩ := pre_gen (M := M) A1 (Bq := z * B1' A) (le_mul_of_one_le_left (by linarith) z1) (Bs M) d0
  set w := (24*A^2)^2*B1' A with hw
  have w0 : 0 < w := by positivity
  set E := 8*M*(1+1/c) with hE
  have E0 : 0 < E := by positivity
  have p1 : 0 < 15*B1' A^4 := by positivity
  have p2 : 0 < 2*z*w := by positivity
  have p3 : 0 < (z*B1' A)^2/η := by positivity
  set B := 2 + A + B1' A + z + E + w + 15*B1' A^4 + 2*z*w + (z*B1' A)^2/η with hB
  refine ⟨B, fun lam hlam θ l S hS => ?_⟩
  obtain ⟨C1, Fr, φ, P⟩ := hA' θ l S hS
  have lam0 : 0 < lam := by linarith
  have θ0 := P.H.θ0; have θ1 := P.H.θ1; have l1 := P.H.l1; have l0 := P.H.l0
  set k : S.V → ℝ := fun v => 5*lam*‖Casc.sp θ l C1‖^2/(S.κ v*((Fr v).G.symm (Casc.sp θ l C1)) 0) with hk
  have hkb := fun v => pre_k P lam0 v (k := k v) rfl
  have klow : ∀ v, 2*z ≤ k v := fun v => by
    have h := (hkb v).2.2.1
    have : 2*z*w ≤ k v*w := by
      calc _ ≤ lam := by linarith
        _ ≤ lam*l := le_mul_of_one_le_right lam0.le l1
        _ ≤ _ := by rw [mul_comm (k v)]; exact h
    exact le_of_mul_le_mul_right this w0
  choose b K T m R Q1 Q2 Q3 Q4 Q5 Q6 using fun v => blk_ex hM hβ hbd (S.real v) (φ := φ v) θ0 θ1 (le_trans (by linarith) (klow v) : 1 ≤ k v) (fun r => ⟨(P.real v r).1, (P.fr v _ P.H).φπ⟩) (P.flat v)
  have hb := fun v => pre_b M0 c0 P v (Q3 v) (Q4 v)
  obtain ⟨x, y, t, hx, hy, ht, hnd⟩ := hη P b k K T m R Q1 Q2 (fun v => le_trans (by linarith) (klow v)) (fun v => by
    calc Bs M * b v ≤ z * (B1' A * θ) := mul_le_mul zB (hb v).2 (Q1 v).b0.le (by linarith)
      _ = _ := by ring) lam lam0
  have dA : ∀ s : ℝ, |s| ≤ d → |s| ≤ 1/(12*A^2) := fun s hs => hs.trans (by rw [hdd]; gcongr; norm_num)
  have H2 := P.pt x y t (dA _ hx) (dA _ hy) (dA _ ht)
  have hn := P.H.pert_n hx hy ht (w := 24*A^2) (by positivity) P.hZ (by rw [hdd]; apply le_of_eq; field_simp; norm_num)
  have κ0 : ∀ v, 0 < S.κ v := fun v => lt_of_lt_of_le c0 (hS.κ0 v).1
  have ηB : (z*B1' A)^2 ≤ B*η := by
    have : (z*B1' A)^2/η ≤ B := by rw [hB]; linarith
    rwa [div_le_iff₀ η0] at this
  have nd : ∀ s, lam*η ≤ (z*B1' A)^2*|s| → lam ≤ B*|s| := fun s h => by
    have : lam*η ≤ B * |s| * η := h.trans (by calc _ ≤ B*η*|s| := by gcongr
                                              _ = _ := by ring)
    exact le_of_mul_le_mul_right this η0
  refine ⟨⟨⟨0, 0, C1.X+x, C1.Y+y, C1.Z+t⟩, lam, Fr, φ, b, k, K, T, m, R⟩, ?_⟩
  have kl1 : ∀ v, lam*l ≤ B*k v := fun v => (hkb v).2.2.1.trans (mul_le_mul_of_nonneg_right (by rw [hB]; linarith) (by linarith [klow v]))
  have kl2 : ∀ v, k v ≤ B*(lam*l) := fun v => (hkb v).2.2.2.trans (mul_le_mul_of_nonneg_right (by rw [hB]; linarith) (by positivity))
  have B0 : 1 ≤ B := by rw [hB]; linarith
  exact
  { B2 := by rw [hB]; linarith
    ll := hlam
    lmE := rfl
    rs := H2.mono (by rw [hB]; linarith)
    fr := fun v => (P.fr v _ H2).mono (by rw [hB]; linarith) θ0 l0
    t := P.t
    blk := fun v => (Q1 v).mono (by rw [hB]; linarith)
    bθ1 := fun v => (hb v).1.trans (mul_le_mul_of_nonneg_right (by rw [hB]; linarith) (Q1 v).b0.le)
    bθ2 := fun v => (hb v).2.trans (mul_le_mul_of_nonneg_right (by rw [hB]; linarith) θ0.le)
    kl1 := kl1
    kl2 := kl2
    nd1 := fun v i hi => by have := (hnd v i hi).1; unfold Sys.o; simp only [P.t]; exact nd _ this
    nd2 := fun v i hi => by have := (hnd v i hi).2; unfold Sys.o; simp only [P.t]; exact nd _ this
    win := fun v => by
      unfold Sys.o
      have k0 : 0 < k v := by linarith [klow v]
      simp only [P.t]
      rw [Sq_oL (κ0 v).ne' (Q1 v).b0.ne' k0.ne']
      exact win_of (hkb v).2.1 (hkb v).1 lam0 (κ0 v) (Q1 v).b0 rfl hn (P.cx v x y t d hx hy ht (by rw [hdd, mul_one_div, div_le_one (by positivity)]; nlinarith [sq_nonneg A]))
    real := fun v r => by
      obtain ⟨r1, r2, r3, r4⟩ := P.real v r
      exact ⟨⟨r2, r3, r4⟩, Q3 v r, (Q5 v r).1, (Q5 v r).2⟩
    flat := fun v r => ⟨P.flat v r, Q6 v r⟩ }
end Crumple
