import Crumple2.HS
/-! # Four patterns of rays at the left end of a crease -/
open Real Set
noncomputable section
namespace Crumple
open Crumple.Star Casc
/-- comparable with one -/
def Pz (C x : ℝ) : Prop := 1 ≤ C*x ∧ x ≤ C/2
variable {C w g t t' g' s h s' h' : ℝ}
lemma Pz.pos (C8 : 8 ≤ C) (a : Pz C w) : 0 < w := by
  by_contra k; have := mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ C) (not_lt.1 k); linarith [a.1]
lemma Pz.pr (a : Pz C w) (b : Pz C g) : 1 ≤ C^2*(w*g) := by
  have := one_le_mul_of_one_le_of_one_le a.1 b.1; calc 1 ≤ _ := this
    _ = _ := by ring
lemma Pz.dn (C8 : 8 ≤ C) (a : Pz C w) : |2*w| ≤ C ∧ |2*(-w)| ≤ C := by
  have := a.pos C8; have := a.2
  constructor <;> rw [abs_le] <;> constructor <;> linarith
variable {e : ℝ}
theorem hc00 (C8 : 8 ≤ C) (hw : Pz C w) (hg : Pz C g) (ht : Pz C t) (ht' : Pz C t') (he : Pz C e) (hg' : Pz C g') :
    HC C (2 : Fin 5) (fun i => 2*(![w, 0, -t, -t', 0] : Fin 5 → ℝ) i) (fun i => 2*(![0, g, 0, -e, -g'] : Fin 5 → ℝ) i) ![true, true, false, false, false] ∧
    ∀ u v, (![w, 0, -t, -t', 0] : Fin 5 → ℝ) u = (![w, 0, -t, -t', 0] : Fin 5 → ℝ) v → (![0, g, 0, -e, -g'] : Fin 5 → ℝ) u = (![0, g, 0, -e, -g'] : Fin 5 → ℝ) v → u = v := by
  have p0 := hw.pos C8; have q0 := hw.1; have d0 := hw.dn C8; have p1 := hg.pos C8; have q1 := hg.1; have d1 := hg.dn C8; have p2 := ht.pos C8; have q2 := ht.1; have d2 := ht.dn C8; have p3 := ht'.pos C8; have q3 := ht'.1; have d3 := ht'.dn C8; have p4 := he.pos C8; have q4 := he.1; have d4 := he.dn C8; have p5 := hg'.pos C8; have q5 := hg'.1; have d5 := hg'.dn C8
  have r0 := hw.pr hg; have r1 := ht.pr hg; have r2 := ht.pr he; have r3 := ht'.pr hg'; have r4 := hg'.pr hw
  have z0 : |2*(0:ℝ)| ≤ C := by simp; linarith
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · have : (8:ℝ)^3 ≤ C^3 := pow_le_pow_left₀ (by norm_num) C8 3
    push_cast; linarith
  · intro i; fin_cases i
    exacts [d0.1, z0, d2.2, d3.2, z0]
  · intro i; fin_cases i
    exacts [z0, d1.1, z0, d4.2, d5.2]
  · intro i; fin_cases i
    · show 1 ≤ C^2*(2*w*(2*g) - 2*0*(2*0)); nlinarith
    · show 1 ≤ C^2*(2*0*(2*0) - 2*g*(2*(-t))); nlinarith
    · show 1 ≤ C^2*(2*(-t)*(2*(-e)) - 2*0*(2*(-t'))); nlinarith
    · show 1 ≤ C^2*(2*(-t')*(2*(-g')) - 2*(-e)*(2*0)); nlinarith
    · show 1 ≤ C^2*(2*0*(2*0) - 2*(-g')*(2*w)); nlinarith
  · show 1 ≤ C*(2*w); linarith
  · show 1 ≤ C*(-(2*(-t))); linarith
  · exact mul_zero _
  · exact mul_zero _
  · intro i; fin_cases i
    · show true = true → 0 ≤ 2*0 ∧ 0 ≤ 2*g ∧ (true = true ∨ 2*g = 0); intro _; refine ⟨by linarith, by linarith, by first | exact .inl rfl | exact .inr (by ring)⟩
    · show true = true → 0 ≤ 2*g ∧ 0 ≤ 2*0 ∧ (false = true ∨ 2*0 = 0); intro _; refine ⟨by linarith, by linarith, by first | exact .inl rfl | exact .inr (by ring)⟩
    · show false = true → 0 ≤ 2*0 ∧ 0 ≤ 2*(-e) ∧ (false = true ∨ 2*(-e) = 0); exact fun k => by cases k
    · show false = true → 0 ≤ 2*(-e) ∧ 0 ≤ 2*(-g') ∧ (false = true ∨ 2*(-g') = 0); exact fun k => by cases k
    · show false = true → 0 ≤ 2*(-g') ∧ 0 ≤ 2*0 ∧ (true = true ∨ 2*0 = 0); exact fun k => by cases k
  · intro i; fin_cases i
    · show true = false → 2*0 ≤ 0 ∧ 2*g ≤ 0 ∧ (true = false ∨ 2*g = 0); exact fun k => by cases k
    · show true = false → 2*g ≤ 0 ∧ 2*0 ≤ 0 ∧ (false = false ∨ 2*0 = 0); exact fun k => by cases k
    · show false = false → 2*0 ≤ 0 ∧ 2*(-e) ≤ 0 ∧ (false = false ∨ 2*(-e) = 0); intro _; refine ⟨by linarith, by linarith, by first | exact .inl rfl | exact .inr (by ring)⟩
    · show false = false → 2*(-e) ≤ 0 ∧ 2*(-g') ≤ 0 ∧ (false = false ∨ 2*(-g') = 0); intro _; refine ⟨by linarith, by linarith, by first | exact .inl rfl | exact .inr (by ring)⟩
    · show false = false → 2*(-g') ≤ 0 ∧ 2*0 ≤ 0 ∧ (true = false ∨ 2*0 = 0); intro _; refine ⟨by linarith, by linarith, by first | exact .inl rfl | exact .inr (by ring)⟩
  · intro i; fin_cases i
    · exact fun k _ => absurd rfl k
    · exact fun _ _ => rfl
    · exact fun _ k => absurd rfl k
    · exact fun _ _ => rfl
    · exact fun _ _ => rfl
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
  · constructor
    · show 1 ≤ C*(2*g); linarith
    · show 1 ≤ C*(-(2*(-g'))); linarith
  · constructor
    · show 1 ≤ C*(2*g); linarith
    · show 1 ≤ C*(-(2*(-e))); linarith
  · intro u v a b; fin_cases u <;> fin_cases v
    · rfl
    · exfalso; change (w:ℝ) = 0 at a; linarith
    · exfalso; change (w:ℝ) = -t at a; linarith
    · exfalso; change (w:ℝ) = -t' at a; linarith
    · exfalso; change (w:ℝ) = 0 at a; linarith
    · exfalso; change (0:ℝ) = w at a; linarith
    · rfl
    · exfalso; change (0:ℝ) = -t at a; linarith
    · exfalso; change (0:ℝ) = -t' at a; linarith
    · exfalso; change (g:ℝ) = -g' at b; linarith
    · exfalso; change (-t:ℝ) = w at a; linarith
    · exfalso; change (-t:ℝ) = 0 at a; linarith
    · rfl
    · exfalso; change (0:ℝ) = -e at b; linarith
    · exfalso; change (-t:ℝ) = 0 at a; linarith
    · exfalso; change (-t':ℝ) = w at a; linarith
    · exfalso; change (-t':ℝ) = 0 at a; linarith
    · exfalso; change (-e:ℝ) = 0 at b; linarith
    · rfl
    · exfalso; change (-t':ℝ) = 0 at a; linarith
    · exfalso; change (0:ℝ) = w at a; linarith
    · exfalso; change (-g':ℝ) = g at b; linarith
    · exfalso; change (0:ℝ) = -t at a; linarith
    · exfalso; change (0:ℝ) = -t' at a; linarith
    · rfl
theorem hc10 (C8 : 8 ≤ C) (hw : Pz C w) (hg : Pz C g) (ht : Pz C t) (ht' : Pz C t') (he : Pz C e) (hg' : Pz C g') (hs : Pz C s) (hh : Pz C h) :
    HC C (3 : Fin 6) (fun i => 2*(![w, s, 0, -t, -t', 0] : Fin 6 → ℝ) i) (fun i => 2*(![0, h, g, 0, -e, -g'] : Fin 6 → ℝ) i) ![true, true, true, false, false, false] ∧
    ∀ u v, (![w, s, 0, -t, -t', 0] : Fin 6 → ℝ) u = (![w, s, 0, -t, -t', 0] : Fin 6 → ℝ) v → (![0, h, g, 0, -e, -g'] : Fin 6 → ℝ) u = (![0, h, g, 0, -e, -g'] : Fin 6 → ℝ) v → u = v := by
  have p0 := hw.pos C8; have q0 := hw.1; have d0 := hw.dn C8; have p1 := hg.pos C8; have q1 := hg.1; have d1 := hg.dn C8; have p2 := ht.pos C8; have q2 := ht.1; have d2 := ht.dn C8; have p3 := ht'.pos C8; have q3 := ht'.1; have d3 := ht'.dn C8; have p4 := he.pos C8; have q4 := he.1; have d4 := he.dn C8; have p5 := hg'.pos C8; have q5 := hg'.1; have d5 := hg'.dn C8; have p6 := hs.pos C8; have q6 := hs.1; have d6 := hs.dn C8; have p7 := hh.pos C8; have q7 := hh.1; have d7 := hh.dn C8
  have r0 := hw.pr hg; have r1 := ht.pr hg; have r2 := ht.pr he; have r3 := ht'.pr hg'; have r4 := hg'.pr hw; have r5 := hw.pr hh; have r6 := hs.pr hg
  have z0 : |2*(0:ℝ)| ≤ C := by simp; linarith
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · have : (8:ℝ)^3 ≤ C^3 := pow_le_pow_left₀ (by norm_num) C8 3
    push_cast; linarith
  · intro i; fin_cases i
    exacts [d0.1, d6.1, z0, d2.2, d3.2, z0]
  · intro i; fin_cases i
    exacts [z0, d7.1, d1.1, z0, d4.2, d5.2]
  · intro i; fin_cases i
    · show 1 ≤ C^2*(2*w*(2*h) - 2*0*(2*s)); nlinarith
    · show 1 ≤ C^2*(2*s*(2*g) - 2*h*(2*0)); nlinarith
    · show 1 ≤ C^2*(2*0*(2*0) - 2*g*(2*(-t))); nlinarith
    · show 1 ≤ C^2*(2*(-t)*(2*(-e)) - 2*0*(2*(-t'))); nlinarith
    · show 1 ≤ C^2*(2*(-t')*(2*(-g')) - 2*(-e)*(2*0)); nlinarith
    · show 1 ≤ C^2*(2*0*(2*0) - 2*(-g')*(2*w)); nlinarith
  · show 1 ≤ C*(2*w); linarith
  · show 1 ≤ C*(-(2*(-t))); linarith
  · exact mul_zero _
  · exact mul_zero _
  · intro i; fin_cases i
    · show true = true → 0 ≤ 2*0 ∧ 0 ≤ 2*h ∧ (true = true ∨ 2*h = 0); intro _; refine ⟨by linarith, by linarith, by first | exact .inl rfl | exact .inr (by ring)⟩
    · show true = true → 0 ≤ 2*h ∧ 0 ≤ 2*g ∧ (true = true ∨ 2*g = 0); intro _; refine ⟨by linarith, by linarith, by first | exact .inl rfl | exact .inr (by ring)⟩
    · show true = true → 0 ≤ 2*g ∧ 0 ≤ 2*0 ∧ (false = true ∨ 2*0 = 0); intro _; refine ⟨by linarith, by linarith, by first | exact .inl rfl | exact .inr (by ring)⟩
    · show false = true → 0 ≤ 2*0 ∧ 0 ≤ 2*(-e) ∧ (false = true ∨ 2*(-e) = 0); exact fun k => by cases k
    · show false = true → 0 ≤ 2*(-e) ∧ 0 ≤ 2*(-g') ∧ (false = true ∨ 2*(-g') = 0); exact fun k => by cases k
    · show false = true → 0 ≤ 2*(-g') ∧ 0 ≤ 2*0 ∧ (true = true ∨ 2*0 = 0); exact fun k => by cases k
  · intro i; fin_cases i
    · show true = false → 2*0 ≤ 0 ∧ 2*h ≤ 0 ∧ (true = false ∨ 2*h = 0); exact fun k => by cases k
    · show true = false → 2*h ≤ 0 ∧ 2*g ≤ 0 ∧ (true = false ∨ 2*g = 0); exact fun k => by cases k
    · show true = false → 2*g ≤ 0 ∧ 2*0 ≤ 0 ∧ (false = false ∨ 2*0 = 0); exact fun k => by cases k
    · show false = false → 2*0 ≤ 0 ∧ 2*(-e) ≤ 0 ∧ (false = false ∨ 2*(-e) = 0); intro _; refine ⟨by linarith, by linarith, by first | exact .inl rfl | exact .inr (by ring)⟩
    · show false = false → 2*(-e) ≤ 0 ∧ 2*(-g') ≤ 0 ∧ (false = false ∨ 2*(-g') = 0); intro _; refine ⟨by linarith, by linarith, by first | exact .inl rfl | exact .inr (by ring)⟩
    · show false = false → 2*(-g') ≤ 0 ∧ 2*0 ≤ 0 ∧ (true = false ∨ 2*0 = 0); intro _; refine ⟨by linarith, by linarith, by first | exact .inl rfl | exact .inr (by ring)⟩
  · intro i; fin_cases i
    · exact fun k _ => absurd rfl k
    · exact fun _ _ => rfl
    · exact fun _ _ => rfl
    · exact fun _ k => absurd rfl k
    · exact fun _ _ => rfl
    · exact fun _ _ => rfl
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
  · constructor
    · show 1 ≤ C*(2*h); linarith
    · show 1 ≤ C*(-(2*(-g'))); linarith
  · constructor
    · show 1 ≤ C*(2*g); linarith
    · show 1 ≤ C*(-(2*(-e))); linarith
  · intro u v a b; fin_cases u <;> fin_cases v
    · rfl
    · exfalso; change (0:ℝ) = h at b; linarith
    · exfalso; change (w:ℝ) = 0 at a; linarith
    · exfalso; change (w:ℝ) = -t at a; linarith
    · exfalso; change (w:ℝ) = -t' at a; linarith
    · exfalso; change (w:ℝ) = 0 at a; linarith
    · exfalso; change (h:ℝ) = 0 at b; linarith
    · rfl
    · exfalso; change (s:ℝ) = 0 at a; linarith
    · exfalso; change (s:ℝ) = -t at a; linarith
    · exfalso; change (s:ℝ) = -t' at a; linarith
    · exfalso; change (s:ℝ) = 0 at a; linarith
    · exfalso; change (0:ℝ) = w at a; linarith
    · exfalso; change (0:ℝ) = s at a; linarith
    · rfl
    · exfalso; change (0:ℝ) = -t at a; linarith
    · exfalso; change (0:ℝ) = -t' at a; linarith
    · exfalso; change (g:ℝ) = -g' at b; linarith
    · exfalso; change (-t:ℝ) = w at a; linarith
    · exfalso; change (-t:ℝ) = s at a; linarith
    · exfalso; change (-t:ℝ) = 0 at a; linarith
    · rfl
    · exfalso; change (0:ℝ) = -e at b; linarith
    · exfalso; change (-t:ℝ) = 0 at a; linarith
    · exfalso; change (-t':ℝ) = w at a; linarith
    · exfalso; change (-t':ℝ) = s at a; linarith
    · exfalso; change (-t':ℝ) = 0 at a; linarith
    · exfalso; change (-e:ℝ) = 0 at b; linarith
    · rfl
    · exfalso; change (-t':ℝ) = 0 at a; linarith
    · exfalso; change (0:ℝ) = w at a; linarith
    · exfalso; change (0:ℝ) = s at a; linarith
    · exfalso; change (-g':ℝ) = g at b; linarith
    · exfalso; change (0:ℝ) = -t at a; linarith
    · exfalso; change (0:ℝ) = -t' at a; linarith
    · rfl
theorem hc01 (C8 : 8 ≤ C) (hw : Pz C w) (hg : Pz C g) (ht : Pz C t) (ht' : Pz C t') (he : Pz C e) (hg' : Pz C g') (hs' : Pz C s') (hh' : Pz C h') :
    HC C (2 : Fin 6) (fun i => 2*(![w, 0, -t, -t', 0, s'] : Fin 6 → ℝ) i) (fun i => 2*(![0, g, 0, -e, -g', -h'] : Fin 6 → ℝ) i) ![true, true, false, false, false, false] ∧
    ∀ u v, (![w, 0, -t, -t', 0, s'] : Fin 6 → ℝ) u = (![w, 0, -t, -t', 0, s'] : Fin 6 → ℝ) v → (![0, g, 0, -e, -g', -h'] : Fin 6 → ℝ) u = (![0, g, 0, -e, -g', -h'] : Fin 6 → ℝ) v → u = v := by
  have p0 := hw.pos C8; have q0 := hw.1; have d0 := hw.dn C8; have p1 := hg.pos C8; have q1 := hg.1; have d1 := hg.dn C8; have p2 := ht.pos C8; have q2 := ht.1; have d2 := ht.dn C8; have p3 := ht'.pos C8; have q3 := ht'.1; have d3 := ht'.dn C8; have p4 := he.pos C8; have q4 := he.1; have d4 := he.dn C8; have p5 := hg'.pos C8; have q5 := hg'.1; have d5 := hg'.dn C8; have p6 := hs'.pos C8; have q6 := hs'.1; have d6 := hs'.dn C8; have p7 := hh'.pos C8; have q7 := hh'.1; have d7 := hh'.dn C8
  have r0 := hw.pr hg; have r1 := ht.pr hg; have r2 := ht.pr he; have r3 := ht'.pr hg'; have r4 := hg'.pr hw; have r5 := hg'.pr hs'; have r6 := hh'.pr hw
  have z0 : |2*(0:ℝ)| ≤ C := by simp; linarith
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · have : (8:ℝ)^3 ≤ C^3 := pow_le_pow_left₀ (by norm_num) C8 3
    push_cast; linarith
  · intro i; fin_cases i
    exacts [d0.1, z0, d2.2, d3.2, z0, d6.1]
  · intro i; fin_cases i
    exacts [z0, d1.1, z0, d4.2, d5.2, d7.2]
  · intro i; fin_cases i
    · show 1 ≤ C^2*(2*w*(2*g) - 2*0*(2*0)); nlinarith
    · show 1 ≤ C^2*(2*0*(2*0) - 2*g*(2*(-t))); nlinarith
    · show 1 ≤ C^2*(2*(-t)*(2*(-e)) - 2*0*(2*(-t'))); nlinarith
    · show 1 ≤ C^2*(2*(-t')*(2*(-g')) - 2*(-e)*(2*0)); nlinarith
    · show 1 ≤ C^2*(2*0*(2*(-h')) - 2*(-g')*(2*s')); nlinarith
    · show 1 ≤ C^2*(2*s'*(2*0) - 2*(-h')*(2*w)); nlinarith
  · show 1 ≤ C*(2*w); linarith
  · show 1 ≤ C*(-(2*(-t))); linarith
  · exact mul_zero _
  · exact mul_zero _
  · intro i; fin_cases i
    · show true = true → 0 ≤ 2*0 ∧ 0 ≤ 2*g ∧ (true = true ∨ 2*g = 0); intro _; refine ⟨by linarith, by linarith, by first | exact .inl rfl | exact .inr (by ring)⟩
    · show true = true → 0 ≤ 2*g ∧ 0 ≤ 2*0 ∧ (false = true ∨ 2*0 = 0); intro _; refine ⟨by linarith, by linarith, by first | exact .inl rfl | exact .inr (by ring)⟩
    · show false = true → 0 ≤ 2*0 ∧ 0 ≤ 2*(-e) ∧ (false = true ∨ 2*(-e) = 0); exact fun k => by cases k
    · show false = true → 0 ≤ 2*(-e) ∧ 0 ≤ 2*(-g') ∧ (false = true ∨ 2*(-g') = 0); exact fun k => by cases k
    · show false = true → 0 ≤ 2*(-g') ∧ 0 ≤ 2*(-h') ∧ (false = true ∨ 2*(-h') = 0); exact fun k => by cases k
    · show false = true → 0 ≤ 2*(-h') ∧ 0 ≤ 2*0 ∧ (true = true ∨ 2*0 = 0); exact fun k => by cases k
  · intro i; fin_cases i
    · show true = false → 2*0 ≤ 0 ∧ 2*g ≤ 0 ∧ (true = false ∨ 2*g = 0); exact fun k => by cases k
    · show true = false → 2*g ≤ 0 ∧ 2*0 ≤ 0 ∧ (false = false ∨ 2*0 = 0); exact fun k => by cases k
    · show false = false → 2*0 ≤ 0 ∧ 2*(-e) ≤ 0 ∧ (false = false ∨ 2*(-e) = 0); intro _; refine ⟨by linarith, by linarith, by first | exact .inl rfl | exact .inr (by ring)⟩
    · show false = false → 2*(-e) ≤ 0 ∧ 2*(-g') ≤ 0 ∧ (false = false ∨ 2*(-g') = 0); intro _; refine ⟨by linarith, by linarith, by first | exact .inl rfl | exact .inr (by ring)⟩
    · show false = false → 2*(-g') ≤ 0 ∧ 2*(-h') ≤ 0 ∧ (false = false ∨ 2*(-h') = 0); intro _; refine ⟨by linarith, by linarith, by first | exact .inl rfl | exact .inr (by ring)⟩
    · show false = false → 2*(-h') ≤ 0 ∧ 2*0 ≤ 0 ∧ (true = false ∨ 2*0 = 0); intro _; refine ⟨by linarith, by linarith, by first | exact .inl rfl | exact .inr (by ring)⟩
  · intro i; fin_cases i
    · exact fun k _ => absurd rfl k
    · exact fun _ _ => rfl
    · exact fun _ k => absurd rfl k
    · exact fun _ _ => rfl
    · exact fun _ _ => rfl
    · exact fun _ _ => rfl
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
  · constructor
    · show 1 ≤ C*(2*g); linarith
    · show 1 ≤ C*(-(2*(-h'))); linarith
  · constructor
    · show 1 ≤ C*(2*g); linarith
    · show 1 ≤ C*(-(2*(-e))); linarith
  · intro u v a b; fin_cases u <;> fin_cases v
    · rfl
    · exfalso; change (w:ℝ) = 0 at a; linarith
    · exfalso; change (w:ℝ) = -t at a; linarith
    · exfalso; change (w:ℝ) = -t' at a; linarith
    · exfalso; change (w:ℝ) = 0 at a; linarith
    · exfalso; change (0:ℝ) = -h' at b; linarith
    · exfalso; change (0:ℝ) = w at a; linarith
    · rfl
    · exfalso; change (0:ℝ) = -t at a; linarith
    · exfalso; change (0:ℝ) = -t' at a; linarith
    · exfalso; change (g:ℝ) = -g' at b; linarith
    · exfalso; change (0:ℝ) = s' at a; linarith
    · exfalso; change (-t:ℝ) = w at a; linarith
    · exfalso; change (-t:ℝ) = 0 at a; linarith
    · rfl
    · exfalso; change (0:ℝ) = -e at b; linarith
    · exfalso; change (-t:ℝ) = 0 at a; linarith
    · exfalso; change (-t:ℝ) = s' at a; linarith
    · exfalso; change (-t':ℝ) = w at a; linarith
    · exfalso; change (-t':ℝ) = 0 at a; linarith
    · exfalso; change (-e:ℝ) = 0 at b; linarith
    · rfl
    · exfalso; change (-t':ℝ) = 0 at a; linarith
    · exfalso; change (-t':ℝ) = s' at a; linarith
    · exfalso; change (0:ℝ) = w at a; linarith
    · exfalso; change (-g':ℝ) = g at b; linarith
    · exfalso; change (0:ℝ) = -t at a; linarith
    · exfalso; change (0:ℝ) = -t' at a; linarith
    · rfl
    · exfalso; change (0:ℝ) = s' at a; linarith
    · exfalso; change (-h':ℝ) = 0 at b; linarith
    · exfalso; change (s':ℝ) = 0 at a; linarith
    · exfalso; change (s':ℝ) = -t at a; linarith
    · exfalso; change (s':ℝ) = -t' at a; linarith
    · exfalso; change (s':ℝ) = 0 at a; linarith
    · rfl
set_option maxHeartbeats 1000000 in
theorem hc11 (C8 : 8 ≤ C) (hw : Pz C w) (hg : Pz C g) (ht : Pz C t) (ht' : Pz C t') (he : Pz C e) (hg' : Pz C g') (hs : Pz C s) (hh : Pz C h) (hs' : Pz C s') (hh' : Pz C h') :
    HC C (3 : Fin 7) (fun i => 2*(![w, s, 0, -t, -t', 0, s'] : Fin 7 → ℝ) i) (fun i => 2*(![0, h, g, 0, -e, -g', -h'] : Fin 7 → ℝ) i) ![true, true, true, false, false, false, false] ∧
    ∀ u v, (![w, s, 0, -t, -t', 0, s'] : Fin 7 → ℝ) u = (![w, s, 0, -t, -t', 0, s'] : Fin 7 → ℝ) v → (![0, h, g, 0, -e, -g', -h'] : Fin 7 → ℝ) u = (![0, h, g, 0, -e, -g', -h'] : Fin 7 → ℝ) v → u = v := by
  have p0 := hw.pos C8; have q0 := hw.1; have d0 := hw.dn C8; have p1 := hg.pos C8; have q1 := hg.1; have d1 := hg.dn C8; have p2 := ht.pos C8; have q2 := ht.1; have d2 := ht.dn C8; have p3 := ht'.pos C8; have q3 := ht'.1; have d3 := ht'.dn C8; have p4 := he.pos C8; have q4 := he.1; have d4 := he.dn C8; have p5 := hg'.pos C8; have q5 := hg'.1; have d5 := hg'.dn C8; have p6 := hs.pos C8; have q6 := hs.1; have d6 := hs.dn C8; have p7 := hh.pos C8; have q7 := hh.1; have d7 := hh.dn C8; have p8 := hs'.pos C8; have q8 := hs'.1; have d8 := hs'.dn C8; have p9 := hh'.pos C8; have q9 := hh'.1; have d9 := hh'.dn C8
  have r0 := hw.pr hg; have r1 := ht.pr hg; have r2 := ht.pr he; have r3 := ht'.pr hg'; have r4 := hg'.pr hw; have r5 := hw.pr hh; have r6 := hs.pr hg; have r7 := hg'.pr hs'; have r8 := hh'.pr hw
  have z0 : |2*(0:ℝ)| ≤ C := by simp; linarith
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · have : (8:ℝ)^3 ≤ C^3 := pow_le_pow_left₀ (by norm_num) C8 3
    push_cast; linarith
  · intro i; fin_cases i
    exacts [d0.1, d6.1, z0, d2.2, d3.2, z0, d8.1]
  · intro i; fin_cases i
    exacts [z0, d7.1, d1.1, z0, d4.2, d5.2, d9.2]
  · intro i; fin_cases i
    · show 1 ≤ C^2*(2*w*(2*h) - 2*0*(2*s)); nlinarith
    · show 1 ≤ C^2*(2*s*(2*g) - 2*h*(2*0)); nlinarith
    · show 1 ≤ C^2*(2*0*(2*0) - 2*g*(2*(-t))); nlinarith
    · show 1 ≤ C^2*(2*(-t)*(2*(-e)) - 2*0*(2*(-t'))); nlinarith
    · show 1 ≤ C^2*(2*(-t')*(2*(-g')) - 2*(-e)*(2*0)); nlinarith
    · show 1 ≤ C^2*(2*0*(2*(-h')) - 2*(-g')*(2*s')); nlinarith
    · show 1 ≤ C^2*(2*s'*(2*0) - 2*(-h')*(2*w)); nlinarith
  · show 1 ≤ C*(2*w); linarith
  · show 1 ≤ C*(-(2*(-t))); linarith
  · exact mul_zero _
  · exact mul_zero _
  · intro i; fin_cases i
    · show true = true → 0 ≤ 2*0 ∧ 0 ≤ 2*h ∧ (true = true ∨ 2*h = 0); intro _; refine ⟨by linarith, by linarith, by first | exact .inl rfl | exact .inr (by ring)⟩
    · show true = true → 0 ≤ 2*h ∧ 0 ≤ 2*g ∧ (true = true ∨ 2*g = 0); intro _; refine ⟨by linarith, by linarith, by first | exact .inl rfl | exact .inr (by ring)⟩
    · show true = true → 0 ≤ 2*g ∧ 0 ≤ 2*0 ∧ (false = true ∨ 2*0 = 0); intro _; refine ⟨by linarith, by linarith, by first | exact .inl rfl | exact .inr (by ring)⟩
    · show false = true → 0 ≤ 2*0 ∧ 0 ≤ 2*(-e) ∧ (false = true ∨ 2*(-e) = 0); exact fun k => by cases k
    · show false = true → 0 ≤ 2*(-e) ∧ 0 ≤ 2*(-g') ∧ (false = true ∨ 2*(-g') = 0); exact fun k => by cases k
    · show false = true → 0 ≤ 2*(-g') ∧ 0 ≤ 2*(-h') ∧ (false = true ∨ 2*(-h') = 0); exact fun k => by cases k
    · show false = true → 0 ≤ 2*(-h') ∧ 0 ≤ 2*0 ∧ (true = true ∨ 2*0 = 0); exact fun k => by cases k
  · intro i; fin_cases i
    · show true = false → 2*0 ≤ 0 ∧ 2*h ≤ 0 ∧ (true = false ∨ 2*h = 0); exact fun k => by cases k
    · show true = false → 2*h ≤ 0 ∧ 2*g ≤ 0 ∧ (true = false ∨ 2*g = 0); exact fun k => by cases k
    · show true = false → 2*g ≤ 0 ∧ 2*0 ≤ 0 ∧ (false = false ∨ 2*0 = 0); exact fun k => by cases k
    · show false = false → 2*0 ≤ 0 ∧ 2*(-e) ≤ 0 ∧ (false = false ∨ 2*(-e) = 0); intro _; refine ⟨by linarith, by linarith, by first | exact .inl rfl | exact .inr (by ring)⟩
    · show false = false → 2*(-e) ≤ 0 ∧ 2*(-g') ≤ 0 ∧ (false = false ∨ 2*(-g') = 0); intro _; refine ⟨by linarith, by linarith, by first | exact .inl rfl | exact .inr (by ring)⟩
    · show false = false → 2*(-g') ≤ 0 ∧ 2*(-h') ≤ 0 ∧ (false = false ∨ 2*(-h') = 0); intro _; refine ⟨by linarith, by linarith, by first | exact .inl rfl | exact .inr (by ring)⟩
    · show false = false → 2*(-h') ≤ 0 ∧ 2*0 ≤ 0 ∧ (true = false ∨ 2*0 = 0); intro _; refine ⟨by linarith, by linarith, by first | exact .inl rfl | exact .inr (by ring)⟩
  · intro i; fin_cases i
    · exact fun k _ => absurd rfl k
    · exact fun _ _ => rfl
    · exact fun _ _ => rfl
    · exact fun _ k => absurd rfl k
    · exact fun _ _ => rfl
    · exact fun _ _ => rfl
    · exact fun _ _ => rfl
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
  · constructor
    · show 1 ≤ C*(2*h); linarith
    · show 1 ≤ C*(-(2*(-h'))); linarith
  · constructor
    · show 1 ≤ C*(2*g); linarith
    · show 1 ≤ C*(-(2*(-e))); linarith
  · intro u v a b; fin_cases u <;> fin_cases v
    · rfl
    · exfalso; change (0:ℝ) = h at b; linarith
    · exfalso; change (w:ℝ) = 0 at a; linarith
    · exfalso; change (w:ℝ) = -t at a; linarith
    · exfalso; change (w:ℝ) = -t' at a; linarith
    · exfalso; change (w:ℝ) = 0 at a; linarith
    · exfalso; change (0:ℝ) = -h' at b; linarith
    · exfalso; change (h:ℝ) = 0 at b; linarith
    · rfl
    · exfalso; change (s:ℝ) = 0 at a; linarith
    · exfalso; change (s:ℝ) = -t at a; linarith
    · exfalso; change (s:ℝ) = -t' at a; linarith
    · exfalso; change (s:ℝ) = 0 at a; linarith
    · exfalso; change (h:ℝ) = -h' at b; linarith
    · exfalso; change (0:ℝ) = w at a; linarith
    · exfalso; change (0:ℝ) = s at a; linarith
    · rfl
    · exfalso; change (0:ℝ) = -t at a; linarith
    · exfalso; change (0:ℝ) = -t' at a; linarith
    · exfalso; change (g:ℝ) = -g' at b; linarith
    · exfalso; change (0:ℝ) = s' at a; linarith
    · exfalso; change (-t:ℝ) = w at a; linarith
    · exfalso; change (-t:ℝ) = s at a; linarith
    · exfalso; change (-t:ℝ) = 0 at a; linarith
    · rfl
    · exfalso; change (0:ℝ) = -e at b; linarith
    · exfalso; change (-t:ℝ) = 0 at a; linarith
    · exfalso; change (-t:ℝ) = s' at a; linarith
    · exfalso; change (-t':ℝ) = w at a; linarith
    · exfalso; change (-t':ℝ) = s at a; linarith
    · exfalso; change (-t':ℝ) = 0 at a; linarith
    · exfalso; change (-e:ℝ) = 0 at b; linarith
    · rfl
    · exfalso; change (-t':ℝ) = 0 at a; linarith
    · exfalso; change (-t':ℝ) = s' at a; linarith
    · exfalso; change (0:ℝ) = w at a; linarith
    · exfalso; change (0:ℝ) = s at a; linarith
    · exfalso; change (-g':ℝ) = g at b; linarith
    · exfalso; change (0:ℝ) = -t at a; linarith
    · exfalso; change (0:ℝ) = -t' at a; linarith
    · rfl
    · exfalso; change (0:ℝ) = s' at a; linarith
    · exfalso; change (-h':ℝ) = 0 at b; linarith
    · exfalso; change (-h':ℝ) = h at b; linarith
    · exfalso; change (s':ℝ) = 0 at a; linarith
    · exfalso; change (s':ℝ) = -t at a; linarith
    · exfalso; change (s':ℝ) = -t' at a; linarith
    · exfalso; change (s':ℝ) = 0 at a; linarith
    · rfl
end Crumple
