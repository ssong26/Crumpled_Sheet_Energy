import Crumple2.Apx
/-! # The system of strips and the apex vector of a star -/
open Real Set Filter Topology MeasureTheory
open scoped InnerProductSpace
noncomputable section
namespace Crumple
open Crumple.Star Casc RL

lemma RS.mono {A A' θ l : ℝ} {V : Type} [Fintype V] {nx : Equiv.Perm V} {real : V → Prop} {Q : V → L5} {L : V → E2 →ₗᵢ[ℝ] E3} {C : L5} (H : RS A θ l nx real Q L C) (h : A ≤ A') :
    RS A' θ l nx real Q L C := by
  have A1 := H.A1
  have g : ∀ x : ℝ, 1 ≤ A * x → 1 ≤ A' * x := fun x hx => by
    have : 0 ≤ x := by by_contra k; push Not at k; nlinarith
    exact hx.trans (mul_le_mul_of_nonneg_right h this)
  exact { H with
    A1 := A1.trans h
    card := H.card.trans h
    bd := fun v => by obtain ⟨a, b, c, d, e⟩ := H.bd v; exact ⟨a.trans h, b.trans h, c.trans h, d.trans h, e.trans h⟩
    a0 := fun v => g _ (H.a0 v)
    ar := fun v => g _ (H.ar v)
    CB := ⟨H.CB.1.trans h, H.CB.2.1.trans h, H.CB.2.2.trans h⟩
    hem := fun v => g _ (H.hem v) }
lemma Frm.mono {B B' θ l : ℝ} {Lm Lp : E2 →ₗᵢ[ℝ] E3} {q : E2} {C : E3} {A : Sim} {φ : ℝ} (H : Frm B θ l Lm Lp q C A φ) (h : B ≤ B') (θ0 : 0 < θ) (l0 : 0 < l) : Frm B' θ l Lm Lp q C A φ := by
  have B0 : 0 < B := by linarith [H.B1]
  have θθ := sq_nonneg θ
  have u : ∀ {x y : ℝ}, 0 ≤ y → x ≤ B * y → x ≤ B' * y := fun hy hx => hx.trans (mul_le_mul_of_nonneg_right h hy)
  exact { H with
    B1 := H.B1.trans h
    t0 := u A.t0.le H.t0
    dir := by obtain ⟨p, a, b, e⟩ := H.dir; exact ⟨p, u (nn_of B0 l0 a) a, u l0.le b, e⟩
    φB := u θ0.le H.φB
    c0 := u (nn_of B0 (by positivity) H.c0) H.c0
    c0' := u θθ H.c0'
    c1 := u θθ H.c1
    c2 := u θ0.le H.c2
    z0 := u θ0.le H.z0
    z1 := u θ0.le H.z1
    e0 := fun hl => u (abs_nonneg _) (H.e0 (h.trans hl)) }
lemma Blk.mono {B B' b k φ : ℝ} {K : E2 → E3} {T : E2 → E2 → E2 → Prop} {n : ℕ} {R : RL} (H : Blk B b k φ K T n R) (h : B ≤ B') : Blk B' b k φ K T n R :=
  { H with ok := H.ok.mono h }

structure Sys (S : Star) where
  C : L5
  lm : ℝ
  A : S.V → Sim
  φ : S.V → ℝ
  b : S.V → ℝ
  k : S.V → ℝ
  K : S.V → E2 → E3
  T : S.V → E2 → E2 → E2 → Prop
  n : S.V → ℕ
  R : S.V → RL
namespace Sys
variable {S : Star} (Y : Sys S)
/-- the apex vector in the frame of the ray `v` -/
def o (θ l : ℝ) (v : S.V) : L5 := oL Y.lm (Y.A v).t (Y.b v) (Y.k v) ((Y.A v).G.symm (Casc.sp θ l Y.C))
structure Ok (M : ℕ) (c₀ c B lam θ l : ℝ) (hS : S.Cls c θ l) : Prop where
  B2 : 2 ≤ B
  ll : B ≤ lam
  lmE : Y.lm = lam
  rs : RS B θ l S.nx S.real (Qs' S c) hS.val.L Y.C
  fr : ∀ v, Frm B θ l (hS.val.L (S.nx.symm v)) (hS.val.L v) (ph l (Qs' S c v)) (Casc.sp θ l Y.C) (Y.A v) (Y.φ v)
  t : ∀ v, (Y.A v).t = S.κ v
  blk : ∀ v, Blk B (Y.b v) (Y.k v) (Y.φ v) (Y.K v) (Y.T v) (Y.n v) (Y.R v)
  bθ1 : ∀ v, θ ≤ B * Y.b v
  bθ2 : ∀ v, Y.b v ≤ B * θ
  kl1 : ∀ v, lam * l ≤ B * Y.k v
  kl2 : ∀ v, Y.k v ≤ B * (lam * l)
  nd1 : ∀ v, ∀ i ≤ Y.n v, lam ≤ B * |Ft (Y.b v^2) ((Y.R v).N i) (Y.o θ l v)|
  nd2 : ∀ v, ∀ i ≤ Y.n v, lam ≤ B * |Fn (Y.b v^2) ((Y.R v).N i) (Y.o θ l v)|
  win : ∀ v, |Sq (Y.b v^2) (Y.b v^2/Y.k v^2) (Y.o θ l v) - (Y.o θ l v).X/5| ≤ (Y.o θ l v).X/100
  real : ∀ v, S.real v → (Y.φ v = (hS.val.F v).φ ∧ (Y.A v).g = gf (hS.val.F v).e (hS.val.F v).he ∧
    (∀ x, (Y.A v).G x = x 0 • (hS.val.F v).Lp (hS.val.F v).e + (x 1 • (hS.val.F v).m + x 2 • (hS.val.F v).k))) ∧ Y.b v = Y.φ v/(8*M) ∧ Y.n v = nZ M ∧
    ∃ S0 : Cas (Y.φ v/(8*M)) ((Y.φ v/(8*M))^2/Y.k v^2), SP c₀ M (Y.φ v) (Y.k v) S0 ∧ LowS (Y.φ v/(8*M)) (Y.k v) S0 ∧ Y.K v = KZ M (Y.φ v) (Y.k v) S0 ∧ Y.T v = TS M (Y.φ v) (Y.k v) S0 ∧
      Y.R v = ZL M (Y.φ v) (Y.k v) S0
  flat : ∀ v, ¬ S.real v → Y.φ v = 0 ∧ Y.n v = 1 ∧ Y.K v = Pl 0 ∧ (Y.T v = fun _ _ _ => False) ∧ Y.R v = RF
end Sys
/-- the block over a ray -/
lemma blk_ex {M : ℕ} {c₀ β : ℝ} (hM : 23 ≤ M) (hβ : π/(8*M) ≤ β) (hbd : ∀ b l : ℝ, 0 < b → b ≤ β → 1 ≤ l → ∃ S : Cas b (b^2/l^2), BD c₀ b l S ∧ LowS b l S)
    (r : Prop) {φ θ k : ℝ} (θ0 : 0 < θ) (θ1 : θ ≤ 1) (k1 : 1 ≤ k) (h1 : r → 0 < φ ∧ φ < π) (h2 : ¬ r → φ = 0) :
    ∃ (b : ℝ) (K : E2 → E3) (T : E2 → E2 → E2 → Prop) (n : ℕ) (R : RL), Blk (Bs M) b k φ K T n R ∧ n ≤ nZ M ∧ (r → b = φ/(8*M)) ∧ (¬ r → b = θ/(8*M)) ∧
      (r → n = nZ M ∧ ∃ S0 : Cas (φ/(8*M)) ((φ/(8*M))^2/k^2), SP c₀ M φ k S0 ∧ LowS (φ/(8*M)) k S0 ∧ K = KZ M φ k S0 ∧ T = TS M φ k S0 ∧ R = ZL M φ k S0) ∧
      (¬ r → n = 1 ∧ K = Pl 0 ∧ (T = fun _ _ _ => False) ∧ R = RF) := by
  have m : (23:ℝ) ≤ M := by exact_mod_cast hM
  by_cases h : r
  · obtain ⟨p0, p1⟩ := h1 h
    obtain ⟨S0, D, L⟩ := hbd (φ/(8*M)) k (by positivity) (le_trans (by gcongr) hβ) k1
    have P : SP c₀ M φ k S0 := ⟨hM, p0, p1, D⟩
    exact ⟨_, _, _, _, _, blk_strip P L, le_rfl, fun _ => rfl, fun q => absurd h q, fun _ => ⟨rfl, S0, P, L, rfl, rfl, rfl⟩, fun q => absurd h q⟩
  · have M0 : (0:ℝ) < M := by linarith
    have B2 : 2 ≤ Bs M := by
      have h1 : 2400*(M:ℝ) ≤ Qs M := by unfold Qs; nlinarith [mul_pos M0 M0, mul_pos (mul_pos M0 M0) M0]
      have h2 : 0 ≤ Bu (6*M) := by have := Bl_50 (6*M); unfold Bu Bq; positivity
      have h4 : 0 ≤ Qs M := by linarith
      have h3 : 0 ≤ Bu (6*M)*(1+3*Qs M+Qs M^2) := by positivity
      unfold Bs; linarith
    refine ⟨θ/(8*M), Pl 0, _, 1, RF, ?_, by unfold nZ; omega, fun q => absurd q h, fun _ => rfl, fun q => absurd q h, fun _ => ⟨rfl, rfl, rfl, rfl⟩⟩
    rw [h2 h]; exact blk_flat B2 (by positivity) (by rw [div_le_one (by positivity)]; linarith) k1
end Crumple
