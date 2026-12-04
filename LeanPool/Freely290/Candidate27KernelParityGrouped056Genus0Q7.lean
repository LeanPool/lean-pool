/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate27KernelParityGrouped056Genus0Q7Data

/-! # Candidate 27 kernel parity grouped 056 genus 0 q7

Finite checks and representation data for escalation candidate 27.
-/


@[expose] public section
namespace Freely290

local instance candidate27KernelParityGrouped056Genus0Q7Prime : Fact (Nat.Prime 7) :=
  ⟨by decide⟩

private def candidate27KernelParityGrouped056Genus0Q7Test (v : SplitPrimeChart 7) :
    Bool :=
  let x := splitPrimeChartVector v
  let k : ZMod 7 := matrixValue (detSeventyFourFamilySources 0) x
  (candidate27KernelParityGrouped056Genus0Factor7Classes k.val).contains
      (candidate27KernelParityGrouped056Genus0Q7M.mask
        (candidate27KernelParityGrouped056Genus0Q7Id v)) &&
    candidate27KernelParityGrouped056Genus0Q7M.check
      (candidate27KernelParityGrouped056Genus0Q7Id v) x

private theorem candidate27KernelParityGrouped056Genus0Q7Row0 :
    ∀ b : Fin 7, candidate27KernelParityGrouped056Genus0Q7Test (.inl (0, b)) = true := by
  decide +kernel
private theorem candidate27KernelParityGrouped056Genus0Q7Row1 :
    ∀ b : Fin 7, candidate27KernelParityGrouped056Genus0Q7Test (.inl (1, b)) = true := by
  decide +kernel
private theorem candidate27KernelParityGrouped056Genus0Q7Row2 :
    ∀ b : Fin 7, candidate27KernelParityGrouped056Genus0Q7Test (.inl (2, b)) = true := by
  decide +kernel
private theorem candidate27KernelParityGrouped056Genus0Q7Row3 :
    ∀ b : Fin 7, candidate27KernelParityGrouped056Genus0Q7Test (.inl (3, b)) = true := by
  decide +kernel
private theorem candidate27KernelParityGrouped056Genus0Q7Row4 :
    ∀ b : Fin 7, candidate27KernelParityGrouped056Genus0Q7Test (.inl (4, b)) = true := by
  decide +kernel
private theorem candidate27KernelParityGrouped056Genus0Q7Row5 :
    ∀ b : Fin 7, candidate27KernelParityGrouped056Genus0Q7Test (.inl (5, b)) = true := by
  decide +kernel
private theorem candidate27KernelParityGrouped056Genus0Q7Row6 :
    ∀ b : Fin 7, candidate27KernelParityGrouped056Genus0Q7Test (.inl (6, b)) = true := by
  decide +kernel
private theorem candidate27KernelParityGrouped056Genus0Q7Checked (v : SplitPrimeChart 7) :
    candidate27KernelParityGrouped056Genus0Q7Test v = true := by
  cases v with
  | inl p =>
    obtain ⟨a, b⟩ := p
    fin_cases a
    · exact candidate27KernelParityGrouped056Genus0Q7Row0 b
    · exact candidate27KernelParityGrouped056Genus0Q7Row1 b
    · exact candidate27KernelParityGrouped056Genus0Q7Row2 b
    · exact candidate27KernelParityGrouped056Genus0Q7Row3 b
    · exact candidate27KernelParityGrouped056Genus0Q7Row4 b
    · exact candidate27KernelParityGrouped056Genus0Q7Row5 b
    · exact candidate27KernelParityGrouped056Genus0Q7Row6 b
  | inr t =>
    exact
      (by decide +kernel :
          ∀ z, candidate27KernelParityGrouped056Genus0Q7Test (.inr z) = true)
        t

theorem candidate27KernelParityGrouped056Genus0Q7Supports :
    GroupedCosetSupports (detSeventyFourFamilySources 0)
      candidate27KernelParityGrouped056Genus0Frames 7
      candidate27KernelParityGrouped056Genus0Factor7Classes :=
  by
  apply
    groupedCosetSupports_of_projective _ _ _
      (fun r ↦
        candidate27KernelParityGrouped056Genus0Q7M.mask
          (candidate27KernelParityGrouped056Genus0Q7Id r))
  · have h :
      ∀ a k : Fin 7,
        a.val ≠ 0 →
          candidate27KernelParityGrouped056Genus0Factor7ClassesIndex
              ((a.val ^ 2 * k.val) % 7) =
            candidate27KernelParityGrouped056Genus0Factor7ClassesIndex k.val :=
      by decide +kernel
    intro a k ha
    exact congrArg candidate27KernelParityGrouped056Genus0Factor7ClassesGroup (h a k ha)
  · intro r
    obtain ⟨h₁, h₂⟩ :=
      Bool.and_eq_true_iff.mp (candidate27KernelParityGrouped056Genus0Q7Checked r)
    exact
      Bool.and_eq_true_iff.mpr
        ⟨h₁,
          decide_eq_true (candidate27KernelParityGrouped056Genus0Q7M.check_sound _ _ h₂)⟩

end Freely290
