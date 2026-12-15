/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.PositiveWord.ConsLegality
public import LeanPool.Hilbert16.Proof.PositiveWord.RestrictLegality
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Tactic.NormNum

/-! # Positive-power words: OpenNeighborhood

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §1.1, lines 53–58.
-/

@[expose] public section

namespace Hilbert16.PositiveWord

/-- Every legal positive-power word admits an open positive legal neighborhood on which
it is C¹ with strictly positive derivative. Source: §1.1 line 58 and C04 proof step 1.
Proof: induct on the word. The empty word uses `(0,∞)`. For `s::W`, apply induction
to `s(K)`, then intersect `(0,∞)` with the preimage of the resulting open domain.
The segment is continuous globally (its exponent is positive), is smooth at positive
inputs, and has derivative `c*nu*x^(nu-1)>0`. Composition proves the derivative claim. -/
theorem exists_open_legal_neighborhood (W : PositiveWord) (K : Set ℝ) (h : W.LegalOn K) :
    ∃ U : Set ℝ, IsOpen U ∧ K ⊆ U ∧ U ⊆ Set.Ioi 0 ∧ W.LegalOn U ∧
      ContDiffOn ℝ 1 W.eval U ∧ (∀ x ∈ U, 0 < W.eval x ∧ 0 < deriv W.eval x) := by
  induction W generalizing K with
  | nil =>
    refine ⟨Set.Ioi 0, isOpen_Ioi, ?_, fun _ hx ↦ hx, ?_, ?_, ?_⟩
    · intro x hx; exact h x hx 0 (by simp)
    · intro x hx k hk; simpa [prefixEval, eval] using hx
    · change ContDiffOn ℝ 1 (fun x : ℝ ↦ x) (Set.Ioi 0)
      exact contDiffOn_id
    · intro x hx
      change 0 < x ∧ 0 < deriv (fun y : ℝ ↦ y) x
      simpa using (And.intro hx (show (0 : ℝ) < 1 by norm_num))
  | cons s W ih =>
    obtain ⟨hK, ht⟩ := (legalOn_cons s W K).mp h
    obtain ⟨U, hU, hKU, hUp, hleg, hcd, hp⟩ := ih (s.eval '' K) ht
    have hscont : Continuous s.eval :=
      continuous_const.add ((Real.continuous_rpow_const s.nu_pos.le).const_mul s.c)
    have hs : ∀ x : ℝ, 0 < x → ContDiffAt ℝ 1 s.eval x := by
      intro x hx
      exact contDiffAt_const.add
        (contDiffAt_const.mul (Real.contDiffAt_rpow_const_of_ne (n := 1) (p := s.nu) (ne_of_gt hx)))
    have hsd : ∀ x : ℝ, 0 < x →
        HasDerivAt s.eval (s.c * (s.nu * Real.rpow x (s.nu - 1))) x := by
      intro x hx
      exact ((Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hx))).const_mul s.c).const_add s.a
    refine ⟨Set.Ioi 0 ∩ s.eval ⁻¹' U, isOpen_Ioi.inter (hU.preimage hscont),
      ?_, fun x hx ↦ hx.1, ?_, ?_, ?_⟩
    · intro x hx; exact ⟨hK hx, hKU ⟨x, hx, rfl⟩⟩
    · apply (legalOn_cons s W _).mpr
      exact ⟨fun x hx ↦ hx.1, hleg.mono (by rintro y ⟨x, hx, rfl⟩; exact hx.2)⟩
    · intro x hx
      exact ((hcd (s.eval x) hx.2).contDiffAt (hU.mem_nhds hx.2)).comp x
        (hs x hx.1) |>.contDiffWithinAt
    · intro x hx
      change 0 < eval W (s.eval x) ∧ 0 < deriv (fun y ↦ eval W (s.eval y)) x
      have hd := ((hcd (s.eval x) hx.2).contDiffAt (hU.mem_nhds hx.2)).differentiableAt
        (by norm_num)
      refine ⟨(hp _ hx.2).1, ?_⟩
      change 0 < deriv (eval W ∘ s.eval) x
      rw [(hd.hasDerivAt.comp x (hsd x hx.1)).deriv]
      exact mul_pos (hp _ hx.2).2
        (mul_pos s.c_pos (mul_pos s.nu_pos (Real.rpow_pos_of_pos hx.1 _)))

end Hilbert16.PositiveWord
