/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.RootProgress

/-! A successful doubling or a uniform objective decrease on a dense
subset. The net and the preceding speed witness restrict to any subset. -/

@[expose] public noncomputable section
namespace BGT.Root
open Matrix Walks Spectral Equiv Finset Gap

variable {ι G : Type} [Fintype ι] [DecidableEq ι] {u a n : ℕ} {σ : G → Perm ι}
    {X : Finset G} {T : Finset (Perm ι)} {f v m : ι → ℝ} {c d : ℝ}

theorem progress (h : Size u) (ab : u ^ 1700 ≤ a) (lim : a ≤ speed u u)
    (unit : len v = 1) (ne : X.Nonempty) (ta : Alphabet T)
    (N : Net v (letters σ X T) T (ρ u ^ 20) ((u : ℝ) ^ 100))
    (prev : Feasible v ((a : ℝ) / 2) ((u : ℝ) ^ 1700) (letters σ X T) T m d)
    (now : Feasible v a ((u : ℝ) ^ 1700) (letters σ X T) T f c) (bd : c ≤ 8 * ρ u ^ 10) :
    (∃ g, Feasible v a ((u : ℝ) ^ 1700) (letters σ X T) T g (d + ρ u ^ 11)) ∨
    (∃ Y ⊆ X, X.card ≤ 2 ^ (u ^ 1320) * Y.card ∧
      ∃ g, Feasible v a ((u : ℝ) ^ 1700) (letters σ Y T) T g (c - ρ u ^ 312)) := by
  have rp := h.rp
  have ap : 0 < (a : ℝ) := (pow_pos h.up _).trans_le (Size.speed_bound ab)
  obtain ⟨M, rx, st, bal⟩ := simultaneous (b := (u : ℝ) ^ 1700) (letters_alpha σ ne ta) ta
    unit ap (pow_pos rp 500) (pow_pos rp 315)
  have j : M.J ≤ c := M.feasible_energy (m := f) (by rwa [rx, st])
  have sm : M.J + 2 * ρ u ^ 315 ≤ 1 / 2 := (add_le_add (j.trans bd) le_rfl).trans h.cheap
  have cap : M.J ≤ 1 := by linarith only [sm, pow_nonneg rp.le 315]
  by_cases low : M.hit ≤ (ρ u ^ 155) ^ 2
  · have NN : Net v M.R.dom M.S.dom (ρ u ^ 20) ((u : ℝ) ^ 100) := by rwa [rx, st]
    have p := M.reached h (Size.speed_bound ab) NN bal (j.trans bd)
      (m := m) (c := d) (by rwa [rx, st]) low
    rw [rx, st] at p
    exact .inl ⟨_, p⟩
  right
  obtain ⟨act, base⟩ := M.tight bal (by positivity) (by positivity) sm
  rw [rx] at act
  rw [st] at base
  obtain ⟨Y, sub, sz, quiet⟩ := refine_set h ab lim M.sym
    (M.mass_le_one (by positivity) (M.energy_small cap)) (M.norm_le unit cap) ne ta act base
  have y := letters_alpha σ (dense_ne ne sz) ta
  have gain := M.improve bal (by positivity)
    (by rw [rx]; exact letters_mono σ sub T) quiet y.inv
  rw [st] at gain
  exact ⟨Y, sub, sz, M.f, gain.mono (by linarith only [h.drop, j, not_le.mp low])⟩

theorem descend (h : Size u) (ab : u ^ 1700 ≤ a) (lim : a ≤ speed u u)
    (unit : len v = 1) (ne : X.Nonempty) (ta : Alphabet T)
    (N : Net v (letters σ X T) T (ρ u ^ 20) ((u : ℝ) ^ 100))
    (prev : Feasible v ((a : ℝ) / 2) ((u : ℝ) ^ 1700) (letters σ X T) T m d) (dp : 0 ≤ d)
    (now : Feasible v a ((u : ℝ) ^ 1700) (letters σ X T) T f c)
    (bd : c ≤ 8 * ρ u ^ 10) (fuel : c ≤ (n : ℝ) * ρ u ^ 312) :
    ∃ Y ⊆ X, X.card ≤ 2 ^ (u ^ 1320 * n) * Y.card ∧
      ∃ g, Feasible v a ((u : ℝ) ^ 1700) (letters σ Y T) T g (d + ρ u ^ 11) := by
  induction n generalizing X f c with
  | zero =>
    simp only [Nat.cast_zero, zero_mul] at fuel
    exact ⟨X, Subset.rfl, by simp, f, now.mono (fuel.trans (add_nonneg dp (pow_nonneg h.rp.le _)))⟩
  | succ n ih =>
    rcases progress h ab lim unit ne ta N prev now bd with ⟨g, hg⟩|⟨Y, sub, sz, g, hg⟩
    · exact ⟨X, Subset.rfl, Nat.le_mul_of_pos_left _ (by positivity), g, hg⟩
    have le := letters_mono σ sub T
    rw [Nat.cast_succ] at fuel
    obtain ⟨Z, zy, sz', f', hf⟩ := ih (dense_ne ne sz) (N.restrict le Subset.rfl)
      (prev.sub le) hg (by linarith only [bd, pow_nonneg h.rp.le 312]) (by linarith only [fuel])
    refine ⟨Z, zy.trans sub,?_, f', hf⟩
    rw [Nat.mul_succ, add_comm, pow_add, mul_assoc]
    exact sz.trans (Nat.mul_le_mul_left _ sz')

end BGT.Root
