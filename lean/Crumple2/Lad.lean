import Crumple2.Poly
/-! # The plane as apex triangles, ladder and outer cells -/
open Real Set Filter Topology MeasureTheory
noncomputable section
namespace Crumple

lemma on_line {x y p : E2} (h : x ≠ y) (c : cr x y p = 0) : ∃ t : ℝ, p = x + t • (y - x) := by
  have d : 0 < (y 0 - x 0)^2 + (y 1 - x 1)^2 := by
    by_contra k
    have a := sq_nonneg (y 0 - x 0); have b := sq_nonneg (y 1 - x 1)
    have a' : (y 0 - x 0)^2 = 0 := by linarith [not_lt.1 k]
    have b' : (y 1 - x 1)^2 = 0 := by linarith [not_lt.1 k]
    apply h; ext i; fin_cases i
    · exact (sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 a')).symm
    · exact (sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 b')).symm
  refine ⟨((y 0 - x 0) * (p 0 - x 0) + (y 1 - x 1) * (p 1 - x 1)) / ((y 0 - x 0)^2 + (y 1 - x 1)^2), ?_⟩
  simp only [cr, det2, PiLp.sub_apply] at c
  ext i; fin_cases i
  · simp only [Fin.zero_eta, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    field_simp; linear_combination (-(y 1 - x 1)) * c
  · simp only [Fin.mk_one, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    field_simp; linear_combination (y 0 - x 0) * c
/-- the open edge of a triangle -/
lemma tri_edge {x y z p : E2} (h : 0 < cr x y z) (c : cr x y p = 0) (h1 : 0 ≤ cr y z p) (h2 : 0 ≤ cr z x p) (px : p ≠ x) (py : p ≠ y) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ p = x + t • (y - x) := by
  have xy : x ≠ y := by rintro rfl; simp [cr, det2] at h
  obtain ⟨t, rfl⟩ := on_line xy c
  rw [cr_seg] at h1 h2
  rw [cr_l, mul_zero, add_zero, ← cr_cyc] at h1
  rw [cr_r, mul_zero, zero_add, ← cr_cyc, ← cr_cyc] at h2
  have t1 : 0 ≤ 1 - t := nonneg_of_mul_nonneg_left h1 h
  have t0 : 0 ≤ t := nonneg_of_mul_nonneg_left h2 h
  refine ⟨t, lt_of_le_of_ne t0 ?_, lt_of_le_of_ne (by linarith) ?_, rfl⟩
  · rintro rfl; exact px (by simp)
  · rintro rfl; exact py (by module)
/-- values at the open edge -/
lemma tri_pos {x y z : E2} {t : ℝ} (h : 0 < cr x y z) (t0 : 0 < t) (t1 : t < 1) : 0 < cr y z (x + t • (y - x)) ∧ 0 < cr z x (x + t • (y - x)) := by
  rw [cr_seg, cr_seg, cr_l, cr_r, mul_zero, mul_zero, add_zero, zero_add, ← cr_cyc x y z, ← cr_cyc y z x, ← cr_cyc x y z]
  exact ⟨mul_pos (by linarith) h, mul_pos t0 h⟩

lemma share {x y z w p : E2} (h : 0 < cr x y z) (h' : 0 < cr y x w) (c : cr x y p = 0) (h1 : 0 ≤ cr y z p) (h2 : 0 ≤ cr z x p) (px : p ≠ x) (py : p ≠ y) :
    (0 < cr y z p ∧ 0 < cr z x p) ∧ 0 < cr x w p ∧ 0 < cr w y p := by
  obtain ⟨t, t0, t1, rfl⟩ := tri_edge h c h1 h2 px py
  refine ⟨tri_pos h t0 t1, ?_⟩
  have := tri_pos h' (t := 1 - t) (by linarith) (by linarith)
  rwa [show y + (1-t) • (x - y) = x + t • (y - x) by module] at this
lemma o0 {Q : Fin 3 → Prop} (a : Q 1) (b : Q 2) : ∀ k ≠ 0, Q k := fun k h => by fin_cases k; exacts [absurd rfl h, a, b]
lemma o1 {Q : Fin 3 → Prop} (a : Q 0) (b : Q 2) : ∀ k ≠ 1, Q k := fun k h => by fin_cases k; exacts [a, absurd rfl h, b]
lemma o2 {Q : Fin 3 → Prop} (a : Q 0) (b : Q 1) : ∀ k ≠ 2, Q k := fun k h => by fin_cases k; exacts [a, b, absurd rfl h]
lemma tri_oc {x y z : E2} (h : 0 < cr x y z) : 0 < cr x y ((1/3:ℝ) • (x + y + z)) ∧ 0 < cr y z ((1/3:ℝ) • (x + y + z)) ∧ 0 < cr z x ((1/3:ℝ) • (x + y + z)) := by
  refine ⟨?_, ?_, ?_⟩
  all_goals refine lt_of_lt_of_eq (show 0 < 1/3 * cr x y z by positivity) ?_
  all_goals simp [cr, det2]; ring

/-- rungs `G k`, `H k` around the origin, and outer directions `h k` -/
structure Lad {κ : Type*} (nx : Equiv.Perm κ) (G H h : κ → E2) : Prop where
  g1 : ∀ k, 0 < cr 0 (G k) (G (nx k))
  g2 : ∀ k, 0 < cr (G k) (H k) (H (nx k))
  g3 : ∀ k, 0 < cr (G k) (H (nx k)) (G (nx k))
  g4 : ∀ k, 0 < cr (H k) (H k + h k) (H (nx k))
  g5 : ∀ k, 0 < cr (H (nx k) + h (nx k)) (H (nx k)) (H k)
  g6 : ∀ k, 0 ≤ det2 (h k) (h (nx k))
namespace Lad
variable {κ : Type*} {nx : Equiv.Perm κ} {G H h : κ → E2}
def ed (nx : Equiv.Perm κ) (G H h : κ → E2) : κ × Fin 4 → Fin 3 → E2 × E2
  | (k, 0) => ![(0, G k), (G k, G (nx k)), (G (nx k), 0)]
  | (k, 1) => ![(G k, H k), (H k, H (nx k)), (H (nx k), G k)]
  | (k, 2) => ![(G k, H (nx k)), (H (nx k), G (nx k)), (G (nx k), G k)]
  | (k, 3) => ![(H k, H k + h k), (H (nx k), H k), (H (nx k) + h (nx k), H (nx k))]
def pr (nx : Equiv.Perm κ) : (κ × Fin 4) × Fin 3 → (κ × Fin 4) × Fin 3
  | ((k, 0), 0) => ((nx.symm k, 0), 2) | ((k, 0), 1) => ((k, 2), 2) | ((k, 0), 2) => ((nx k, 0), 0)
  | ((k, 1), 0) => ((nx.symm k, 2), 1) | ((k, 1), 1) => ((k, 3), 1) | ((k, 1), 2) => ((k, 2), 0)
  | ((k, 2), 0) => ((k, 1), 2) | ((k, 2), 1) => ((nx k, 1), 0) | ((k, 2), 2) => ((k, 0), 1)
  | ((k, 3), 0) => ((nx.symm k, 3), 2) | ((k, 3), 1) => ((k, 1), 1) | ((k, 3), 2) => ((nx k, 3), 0)
def Vs (G H : κ → E2) : Set E2 := {0} ∪ (range G ∪ range H)
variable (L : Lad nx G H h)
include L
lemma h0 (k : κ) : h k ≠ 0 := by
  intro e; have := L.g4 k; rw [e] at this; simp [cr, det2] at this
/-- the ray `0` of an outer cell -/
lemma ray0 {k : κ} {p : E2} (c : cr (H k) (H k + h k) p = 0) (h1 : 0 ≤ cr (H (nx k)) (H k) p) (hp : p ≠ H k) : ∃ r : ℝ, 0 < r ∧ p = H k + r • h k := by
  have g := L.g4 k
  obtain ⟨r, rfl⟩ := on_line (fun e => L.h0 k (by simpa using e)) c
  rw [add_sub_cancel_left] at hp h1 ⊢
  have e : cr (H (nx k)) (H k) (H k + r • h k) = r * cr (H k) (H k + h k) (H (nx k)) := by simp [cr, det2]; ring
  rw [e] at h1
  exact ⟨r, lt_of_le_of_ne (nonneg_of_mul_nonneg_left h1 g) (by rintro rfl; simp at hp), rfl⟩
lemma ray2 {k : κ} {p : E2} (c : cr (H (nx k) + h (nx k)) (H (nx k)) p = 0) (h1 : 0 ≤ cr (H (nx k)) (H k) p) (hp : p ≠ H (nx k)) :
    ∃ r : ℝ, 0 < r ∧ p = H (nx k) + r • h (nx k) := by
  have g := L.g5 k
  rw [cr_sw, neg_eq_zero] at c
  obtain ⟨r, rfl⟩ := on_line (fun e => L.h0 (nx k) (by simpa using e)) c
  rw [add_sub_cancel_left] at hp h1 ⊢
  have e : cr (H (nx k)) (H k) (H (nx k) + r • h (nx k)) = r * cr (H (nx k) + h (nx k)) (H (nx k)) (H k) := by simp [cr, det2]; ring
  rw [e] at h1
  exact ⟨r, lt_of_le_of_ne (nonneg_of_mul_nonneg_left h1 g) (by rintro rfl; simp at hp), rfl⟩
/-- positivity on the ray between two outer cells -/
lemma ray_pos (k : κ) {r : ℝ} (r0 : 0 < r) : (0 < cr (H (nx k)) (H k) (H k + r • h k) ∧ 0 < cr (H (nx k) + h (nx k)) (H (nx k)) (H k + r • h k)) ∧
    (0 < cr (H k) (H k + h k) (H (nx k) + r • h (nx k)) ∧ 0 < cr (H (nx k)) (H k) (H (nx k) + r • h (nx k))) := by
  have g4 := L.g4 k; have g5 := L.g5 k; have g6 := L.g6 k
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · have e : cr (H (nx k)) (H k) (H k + r • h k) = r * cr (H k) (H k + h k) (H (nx k)) := by simp [cr, det2]; ring
    rw [e]; positivity
  · have e : cr (H (nx k) + h (nx k)) (H (nx k)) (H k + r • h k) = cr (H (nx k) + h (nx k)) (H (nx k)) (H k) + r * det2 (h k) (h (nx k)) := by simp [cr, det2]; ring
    rw [e]; positivity
  · have e : cr (H k) (H k + h k) (H (nx k) + r • h (nx k)) = cr (H k) (H k + h k) (H (nx k)) + r * det2 (h k) (h (nx k)) := by simp [cr, det2]; ring
    rw [e]; positivity
  · have e : cr (H (nx k)) (H k) (H (nx k) + r • h (nx k)) = r * cr (H (nx k) + h (nx k)) (H (nx k)) (H k) := by simp [cr, det2]; ring
    rw [e]; positivity
/-- the segment between two rungs, seen from the outer cell -/
lemma seg3 {k : κ} {p : E2} (c : cr (H (nx k)) (H k) p = 0) (h1 : 0 ≤ cr (H k) (H k + h k) p) (h2 : 0 ≤ cr (H (nx k) + h (nx k)) (H (nx k)) p)
    (p1 : p ≠ H k) (p2 : p ≠ H (nx k)) : ∃ t : ℝ, 0 < t ∧ t < 1 ∧ p = H (nx k) + t • (H k - H (nx k)) := by
  have g4 := L.g4 k; have g5 := L.g5 k
  obtain ⟨t, rfl⟩ := on_line (fun e => by have := L.g2 k; rw [e] at this; simp [cr, det2] at this; nlinarith) c
  rw [cr_seg, cr_l, mul_zero, add_zero] at h1
  rw [cr_seg, cr_r, mul_zero, zero_add] at h2
  have t1 : 0 ≤ 1 - t := nonneg_of_mul_nonneg_left h1 g4
  have t0 : 0 ≤ t := nonneg_of_mul_nonneg_left h2 g5
  refine ⟨t, lt_of_le_of_ne t0 ?_, lt_of_le_of_ne (by linarith) ?_, rfl⟩
  · rintro rfl; exact p2 (by simp)
  · rintro rfl; exact p1 (by module)
def pair : Pair (ed nx G H h) (Vs G H) where
  pr := pr nx
  inv := by rintro ⟨⟨k, i⟩, m⟩; fin_cases i <;> fin_cases m <;> simp [pr]
  sw := by rintro ⟨⟨k, i⟩, m⟩; fin_cases i <;> fin_cases m <;> simp [pr, ed]
  ne := by
    have g1 := L.g1; have g2 := L.g2; have g3 := L.g3
    have n : ∀ {x y z : E2}, 0 < cr x y z → x ≠ y ∧ y ≠ z ∧ z ≠ x := fun {x y z} h => by
      refine ⟨?_, ?_, ?_⟩ <;> rintro rfl <;> simp [cr, det2] at h
      exact absurd h (by nlinarith)
    rintro ⟨k, i⟩ m; fin_cases i <;> fin_cases m
    exacts [(n (g1 k)).1, (n (g1 k)).2.1, (n (g1 k)).2.2, (n (g2 k)).1, (n (g2 k)).2.1, (n (g2 k)).2.2, (n (g3 k)).1, (n (g3 k)).2.1, (n (g3 k)).2.2,
      fun e => L.h0 k (by simpa [ed] using e), (n (g2 k)).2.1.symm, fun e => L.h0 (nx k) (by simpa [ed] using e)]
  pos := by
    have g1 := L.g1; have g2 := L.g2; have g3 := L.g3
    rintro ⟨k, i⟩; fin_cases i
    · obtain ⟨a, b, c⟩ := tri_oc (g1 k); refine ⟨(1/3:ℝ) • (0 + G k + G (nx k)), fun m => ?_⟩; fin_cases m; exacts [a, b, c]
    · obtain ⟨a, b, c⟩ := tri_oc (g2 k); refine ⟨(1/3:ℝ) • (G k + H k + H (nx k)), fun m => ?_⟩; fin_cases m; exacts [a, b, c]
    · obtain ⟨a, b, c⟩ := tri_oc (g3 k); refine ⟨(1/3:ℝ) • (G k + H (nx k) + G (nx k)), fun m => ?_⟩; fin_cases m; exacts [a, b, c]
    · have g4 := L.g4 k; have g5 := L.g5 k; have g6 := L.g6 k
      refine ⟨(1/2:ℝ) • (H k + H (nx k)) + (h k + h (nx k)), fun m => ?_⟩; fin_cases m
      · refine lt_of_lt_of_eq (show 0 < 1/2 * cr (H k) (H k + h k) (H (nx k)) + det2 (h k) (h (nx k)) by positivity) ?_
        simp [ed, cr, det2]; ring
      · refine lt_of_lt_of_eq (show 0 < cr (H k) (H k + h k) (H (nx k)) + cr (H (nx k) + h (nx k)) (H (nx k)) (H k) by positivity) ?_
        simp [ed, cr, det2]; ring
      · refine lt_of_lt_of_eq (show 0 < 1/2 * cr (H (nx k) + h (nx k)) (H (nx k)) (H k) + det2 (h k) (h (nx k)) by positivity) ?_
        simp [ed, cr, det2]; ring
  edge := by
    have g1 := L.g1; have g2 := L.g2; have g3 := L.g3
    have c1 : ∀ {x y z : E2}, 0 < cr x y z → 0 < cr y z x := fun h => by rwa [← cr_cyc]
    have c2 : ∀ {x y z : E2}, 0 < cr x y z → 0 < cr z x y := fun h => c1 (c1 h)
    have b1 : ∀ k, 0 < cr 0 (G (nx.symm k)) (G k) := fun k => by have := g1 (nx.symm k); rwa [Equiv.apply_symm_apply] at this
    have b3 : ∀ k, 0 < cr (G (nx.symm k)) (H k) (G k) := fun k => by have := g3 (nx.symm k); rwa [Equiv.apply_symm_apply] at this
    rintro ⟨k, i⟩ m p hp hi hk
    have n0 : p ≠ 0 := fun e => hp (.inl e)
    have nG : ∀ k, p ≠ G k := fun k e => hp (.inr (.inl ⟨k, e.symm⟩))
    have nH : ∀ k, p ≠ H k := fun k e => hp (.inr (.inr ⟨k, e.symm⟩))
    have q0 := hi 0; have q1 := hi 1; have q2 := hi 2
    fin_cases i <;> fin_cases m
    · obtain ⟨⟨a, b⟩, c, d⟩ := share (g1 k) (c2 (b1 k)) hk q1 q2 n0 (nG _)
      refine ⟨o0 a b, o2 c ?_⟩
      show 0 < cr (G (nx.symm k)) (G (nx (nx.symm k))) p; rwa [Equiv.apply_symm_apply]
    · obtain ⟨⟨a, b⟩, c, d⟩ := share (c1 (g1 k)) (c2 (g3 k)) hk q2 q0 (nG _) (nG _)
      exact ⟨o1 b a, o2 c d⟩
    · obtain ⟨⟨a, b⟩, c, d⟩ := share (c2 (g1 k)) (g1 (nx k)) hk q0 q1 (nG _) n0
      exact ⟨o2 a b, o0 c d⟩
    · obtain ⟨⟨a, b⟩, c, d⟩ := share (g2 k) (c1 (b3 k)) hk q1 q2 (nG _) (nH _)
      refine ⟨o0 a b, o1 ?_ ?_⟩
      · show 0 < cr (G (nx.symm k)) (H (nx (nx.symm k))) p; rwa [Equiv.apply_symm_apply]
      · show 0 < cr (G (nx (nx.symm k))) (G (nx.symm k)) p; rwa [Equiv.apply_symm_apply]
    · obtain ⟨t, t0, t1, rfl⟩ := tri_edge (c1 (g2 k)) hk q2 q0 (nH _) (nH _)
      obtain ⟨a, b⟩ := tri_pos (c1 (g2 k)) t0 t1
      refine ⟨o1 b a, o1 ?_ ?_⟩
      · show 0 < cr (H k) (H k + h k) _
        rw [cr_seg, cr_l, mul_zero, zero_add]; exact mul_pos t0 (L.g4 k)
      · show 0 < cr (H (nx k) + h (nx k)) (H (nx k)) _
        rw [cr_seg, cr_r, mul_zero, add_zero]; exact mul_pos (by linarith) (L.g5 k)
    · obtain ⟨⟨a, b⟩, c, d⟩ := share (c2 (g2 k)) (g3 k) hk q0 q1 (nH _) (nG _)
      exact ⟨o2 a b, o0 c d⟩
    · obtain ⟨⟨a, b⟩, c, d⟩ := share (g3 k) (c2 (g2 k)) hk q1 q2 (nG _) (nH _)
      exact ⟨o0 a b, o2 c d⟩
    · obtain ⟨⟨a, b⟩, c, d⟩ := share (c1 (g3 k)) (g2 (nx k)) hk q2 q0 (nH _) (nG _)
      exact ⟨o1 b a, o0 c d⟩
    · obtain ⟨⟨a, b⟩, c, d⟩ := share (c2 (g3 k)) (c1 (g1 k)) hk q0 q1 (nG _) (nG _)
      exact ⟨o2 a b, o1 d c⟩
    · obtain ⟨r, r0, rfl⟩ := L.ray0 hk q1 (nH _)
      have a := (L.ray_pos k r0).1; have b := (L.ray_pos (nx.symm k) r0).2
      rw [Equiv.apply_symm_apply] at b
      refine ⟨o0 a.1 a.2, o2 b.1 ?_⟩
      show 0 < cr (H (nx (nx.symm k))) (H (nx.symm k)) _; rw [Equiv.apply_symm_apply]; exact b.2
    · obtain ⟨t, t0, t1, rfl⟩ := L.seg3 hk q0 q2 (nH _) (nH _)
      refine ⟨o1 ?_ ?_, ?_⟩
      · show 0 < cr (H k) (H k + h k) _
        rw [cr_seg, cr_l, mul_zero, add_zero]; exact mul_pos (by linarith) (L.g4 k)
      · show 0 < cr (H (nx k) + h (nx k)) (H (nx k)) _
        rw [cr_seg, cr_r, mul_zero, zero_add]; exact mul_pos t0 (L.g5 k)
      · obtain ⟨a, b⟩ := tri_pos (c1 (g2 k)) (t := 1 - t) (by linarith) (by linarith)
        rw [show H k + (1-t) • (H (nx k) - H k) = H (nx k) + t • (H k - H (nx k)) by module] at a b
        exact o1 b a
    · obtain ⟨r, r0, rfl⟩ := L.ray2 hk q1 (nH _)
      have a := (L.ray_pos k r0).2; have b := (L.ray_pos (nx k) r0).1
      exact ⟨o2 a.1 a.2, o0 b.1 b.2⟩
omit L in
lemma far_neg {p q w : E2} (h : det2 (q - p) w < 0) : ∀ᶠ R : ℝ in atTop, cr p q (R • w) < 0 := by
  filter_upwards [eventually_gt_atTop (cr p q 0 / -(det2 (q - p) w))] with R hR
  rw [div_lt_iff₀ (by linarith)] at hR
  have : cr p q (R • w) = cr p q 0 + R * det2 (q - p) w := by simp [cr, det2]; ring
  rw [this]; linarith
omit L in
lemma far_pos {p q w : E2} (h : 0 < det2 (q - p) w) : ∀ᶠ R : ℝ in atTop, 0 < cr p q (R • w) := by
  have : det2 (p - q) w < 0 := by
    have : det2 (p - q) w = - det2 (q - p) w := by simp [det2]; ring
    rw [this]; linarith
  filter_upwards [far_neg this] with R hR
  rw [cr_sw] at hR; linarith
omit L in
lemma far_tri {x y z w : E2} (h : 0 < cr x y z) (w0 : w ≠ 0) : ∀ᶠ R : ℝ in atTop, cr x y (R • w) < 0 ∨ cr y z (R • w) < 0 ∨ cr z x (R • w) < 0 := by
  by_cases a : det2 (y - x) w < 0
  · exact (far_neg a).mono fun R h => .inl h
  by_cases b : det2 (z - y) w < 0
  · exact (far_neg b).mono fun R h => .inr (.inl h)
  by_cases c : det2 (x - z) w < 0
  · exact (far_neg c).mono fun R h => .inr (.inr h)
  exfalso
  have s : det2 (y - x) w + det2 (z - y) w + det2 (x - z) w = 0 := by simp [det2]; ring
  have a0 : det2 (y - x) w = 0 := by linarith [not_lt.1 a, not_lt.1 b, not_lt.1 c]
  have b0 : det2 (z - y) w = 0 := by linarith [not_lt.1 a, not_lt.1 b, not_lt.1 c]
  apply w0
  have e : ∀ i, cr x y z * w i = 0 := fun i => by
    simp only [det2, PiLp.sub_apply] at a0 b0
    simp only [cr, det2, PiLp.sub_apply]
    fin_cases i
    · simp only [Fin.zero_eta]; linear_combination (z 0 - y 0) * a0 - (y 0 - x 0) * b0
    · simp only [Fin.mk_one]; linear_combination (z 1 - y 1) * a0 - (y 1 - x 1) * b0
  ext i; exact (mul_eq_zero.1 (e i)).resolve_left h.ne'
theorem tile [Finite κ] {w : E2} {k0 : κ} (w1 : 0 < det2 (h k0) w) (w2 : 0 < det2 w (h (nx k0))) (w3 : 0 < det2 (h k0) (h (nx k0)))
    (w4 : ∀ k ≠ k0, det2 (h k) w < 0 ∨ det2 w (h (nx k)) < 0) : Tile (fun i => cell (ed nx G H h i)) (Vs G H) := by
  refine L.pair.tile ((countable_singleton _).union ((finite_range _).countable.union (finite_range _).countable)) ?_
  have w0 : w ≠ 0 := by rintro rfl; simp [det2] at w1
  have o : ∀ᶠ R : ℝ in atTop, R • w ∈ ocell (ed nx G H h (k0, 3)) := by
    have a : 0 < det2 (H k0 + h k0 - H k0) w := by rwa [add_sub_cancel_left]
    have c : 0 < det2 (H (nx k0) - (H (nx k0) + h (nx k0))) w := by
      have : det2 (H (nx k0) - (H (nx k0) + h (nx k0))) w = det2 w (h (nx k0)) := by simp [det2]; ring
      rwa [this]
    have b : 0 < det2 (H k0 - H (nx k0)) w := by
      have g4 := L.g4 k0; have g5 := L.g5 k0
      have : det2 (h k0) (h (nx k0)) * det2 (H k0 - H (nx k0)) w = det2 w (h (nx k0)) * cr (H k0) (H k0 + h k0) (H (nx k0)) +
          det2 (h k0) w * cr (H (nx k0) + h (nx k0)) (H (nx k0)) (H k0) := by simp [cr, det2]; ring
      exact pos_of_mul_pos_right (by rw [this]; positivity) w3.le
    filter_upwards [far_pos a, far_pos b, far_pos c] with R ha hb hc m
    fin_cases m; exacts [ha, hb, hc]
  have n : ∀ i, i ≠ (k0, 3) → ∀ᶠ R : ℝ in atTop, R • w ∉ cell (ed nx G H h i) := by
    rintro ⟨k, i⟩ hi
    have t : ∀ {x y z : E2}, 0 < cr x y z → ∀ᶠ R : ℝ in atTop, ¬ (0 ≤ cr x y (R • w) ∧ 0 ≤ cr y z (R • w) ∧ 0 ≤ cr z x (R • w)) := fun h =>
      (far_tri h w0).mono fun R h ⟨a, b, c⟩ => by rcases h with h | h | h <;> linarith
    fin_cases i
    · exact (t (L.g1 k)).mono fun R h hc => h ⟨hc 0, hc 1, hc 2⟩
    · exact (t (L.g2 k)).mono fun R h hc => h ⟨hc 0, hc 1, hc 2⟩
    · exact (t (L.g3 k)).mono fun R h hc => h ⟨hc 0, hc 1, hc 2⟩
    · rcases w4 k (fun e => hi (by rw [e]; rfl)) with a | a
      · have : det2 (H k + h k - H k) w < 0 := by rwa [add_sub_cancel_left]
        exact (far_neg this).mono fun R h hc => h.not_ge (hc 0)
      · have : det2 (H (nx k) - (H (nx k) + h (nx k))) w < 0 := by
          have : det2 (H (nx k) - (H (nx k) + h (nx k))) w = det2 w (h (nx k)) := by simp [det2]; ring
          rwa [this]
        exact (far_neg this).mono fun R h hc => h.not_ge (hc 2)
  have n' : ∀ᶠ R : ℝ in atTop, ∀ i, i ≠ (k0, (3 : Fin 4)) → R • w ∉ cell (ed nx G H h i) := by
    rw [Filter.eventually_all]; intro i
    by_cases c : i = (k0, 3)
    · exact Eventually.of_forall fun _ h => absurd c h
    · exact (n i c).mono fun _ h _ => h
  obtain ⟨R, h1, h2⟩ := (o.and n').exists
  exact ⟨R • w, (k0, 3), h1, fun j hj => by_contra fun c => h2 j c hj⟩
end Lad
end Crumple
