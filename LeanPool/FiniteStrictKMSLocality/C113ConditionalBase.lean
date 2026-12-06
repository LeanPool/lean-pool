/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.FiniteStrictKMSLocality.C113ConditionalGap

/-! DRE20 BR12 §3: lift the retained I16 modular/canonical-completion contracts
from each physical conditional bulk block to the actual two-sector base. This
is a block-matrix bridge, not a proof of the DRE16 Ising sampler. -/

@[expose] public section

open Matrix
open scoped MatrixOrder ComplexOrder

namespace C113.ConditionalSectors
variable {b : Type*} [Fintype b] [DecidableEq b]
local notation "BulkOp" => Matrix b b ℂ
local notation "SpinOp" => Matrix (b ⊕ b) (b ⊕ b) ℂ

omit [DecidableEq b] in
/-- The two actual embedded conditional jumps retain their sectorwise
modular relations for the block half-Gibbs operator. -/
theorem conditionalJumps_modular_of_bulk
    {A B lPlus lMinus : BulkOp}
    (hPlus : A * lPlusᴴ = lPlus * A)
    (hMinus : B * lMinusᴴ = lMinus * B) :
    ∀ a : Bool,
      sectorDiagonal A B * (conditionalJumps lPlus lMinus a)ᴴ =
        conditionalJumps lPlus lMinus a * sectorDiagonal A B := by
  intro a
  cases a <;> simp [conditionalJumps, hPlus, hMinus]

omit [DecidableEq b] in
/-- The base two-jump intensity is the direct sum of the two bulk intensities. -/
theorem jumpIntensity_conditionalJumps (lPlus lMinus : BulkOp) :
    C113.jumpIntensity (conditionalJumps lPlus lMinus) =
      sectorDiagonal (lPlusᴴ * lPlus) (lMinusᴴ * lMinus) := by
  simp [C113.jumpIntensity, conditionalJumps]

omit [DecidableEq b] in
/-- The exact base Sylvester equation is inherited blockwise from the two
retained I16 canonical completions. -/
theorem conditional_base_sylvester_of_bulk
    {A B BPlus BMinus lPlus lMinus : BulkOp}
    (hSylPlus : BPlus * A + A * BPlus =
      (Complex.I / 2) • ((lPlusᴴ * lPlus) * A - A * (lPlusᴴ * lPlus)))
    (hSylMinus : BMinus * B + B * BMinus =
      (Complex.I / 2) • ((lMinusᴴ * lMinus) * B - B * (lMinusᴴ * lMinus))) :
    sectorDiagonal BPlus BMinus * sectorDiagonal A B +
      sectorDiagonal A B * sectorDiagonal BPlus BMinus =
        (Complex.I / 2) •
          (C113.jumpIntensity (conditionalJumps lPlus lMinus) * sectorDiagonal A B -
           sectorDiagonal A B * C113.jumpIntensity (conditionalJumps lPlus lMinus)) := by
  rw [jumpIntensity_conditionalJumps]
  simp [hSylPlus, hSylMinus]

omit [DecidableEq b] in
/-- Positive conditional modular matrices and modularly fixed I16 jumps admit
an exact Hermitian block-diagonal base completion. The sector primitive sampler
conclusions are separate retained I16 inputs, not inferred here. -/
theorem exists_conditional_base_completion_of_bulk
    {A B lPlus lMinus : BulkOp}
    (hA : A.PosDef) (hB : B.PosDef)
    (hPlus : A * lPlusᴴ = lPlus * A)
    (hMinus : B * lMinusᴴ = lMinus * B) :
    ∃ BPlus BMinus : BulkOp,
      BPlus.IsHermitian ∧ BMinus.IsHermitian ∧
      (∀ a : Bool,
        sectorDiagonal A B * (conditionalJumps lPlus lMinus a)ᴴ =
          conditionalJumps lPlus lMinus a * sectorDiagonal A B) ∧
      sectorDiagonal BPlus BMinus * sectorDiagonal A B +
        sectorDiagonal A B * sectorDiagonal BPlus BMinus =
          (Complex.I / 2) •
            (C113.jumpIntensity (conditionalJumps lPlus lMinus) * sectorDiagonal A B -
             sectorDiagonal A B * C113.jumpIntensity (conditionalJumps lPlus lMinus)) := by
  have hQPlus : (lPlusᴴ * lPlus).IsHermitian := by
    simpa [C113.jumpIntensity] using
      (C113.jumpIntensity_hermitian (fun _ : Unit ↦ lPlus))
  have hQMinus : (lMinusᴴ * lMinus).IsHermitian := by
    simpa [C113.jumpIntensity] using
      (C113.jumpIntensity_hermitian (fun _ : Unit ↦ lMinus))
  obtain ⟨BPlus, hBPlus, hSylPlus⟩ :=
    C113.exists_hermitian_sylvester_of_posDef hA (lPlusᴴ * lPlus) hQPlus
  obtain ⟨BMinus, hBMinus, hSylMinus⟩ :=
    C113.exists_hermitian_sylvester_of_posDef hB (lMinusᴴ * lMinus) hQMinus
  exact ⟨BPlus, BMinus, hBPlus, hBMinus,
    conditionalJumps_modular_of_bulk hPlus hMinus,
    conditional_base_sylvester_of_bulk hSylPlus hSylMinus⟩

omit [DecidableEq b] in
/-- The resulting block base is an actual finite strict-KMS generator with
faithful M² stationarity, before invoking the retained I16 primitive-sector
property. This does not bind M to the physical Ising exponential. -/
theorem exists_conditional_base_kms_stationary_of_bulk
    {A B lPlus lMinus : BulkOp}
    (hA : A.PosDef) (hB : B.PosDef)
    (hPlus : A * lPlusᴴ = lPlus * A)
    (hMinus : B * lMinusᴴ = lMinus * B) :
    ∃ BPlus BMinus : BulkOp,
      BPlus.IsHermitian ∧ BMinus.IsHermitian ∧
      (∀ X : SpinOp,
        C113.generator (sectorDiagonal BPlus BMinus)
            (conditionalJumps lPlus lMinus)
            (C113.gamma (sectorDiagonal A B) X) =
          C113.gamma (sectorDiagonal A B)
            (C113.generatorAdjoint (sectorDiagonal BPlus BMinus)
              (conditionalJumps lPlus lMinus) X)) ∧
      C113.generator (sectorDiagonal BPlus BMinus)
          (conditionalJumps lPlus lMinus)
          (sectorDiagonal A B * sectorDiagonal A B) = 0 := by
  obtain ⟨BPlus, BMinus, hBPlus, hBMinus, hMod, hSyl⟩ :=
    exists_conditional_base_completion_of_bulk hA hB hPlus hMinus
  refine ⟨BPlus, BMinus, hBPlus, hBMinus, ?_, ?_⟩
  · exact C113.generator_kms (C113.WeakBridge.sectorDiagonal_posDef hA hB).isHermitian
      (sectorDiagonal_hermitian hBPlus hBMinus)
      (conditionalJumps lPlus lMinus) hMod hSyl
  · exact C113.generator_stationary (C113.WeakBridge.sectorDiagonal_posDef hA hB).isHermitian
      (sectorDiagonal_hermitian hBPlus hBMinus)
      (conditionalJumps lPlus lMinus) hMod hSyl




end C113.ConditionalSectors
