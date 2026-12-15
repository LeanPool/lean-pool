/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

meta import LeanPool.Freely290.PackedNumeral

public import LeanPool.Freely290.Candidate27OrdinaryCriterion5278
public import LeanPool.Freely290.PackedNormResidue

/-! # Packed candidate 27 ordinary criterion 5278 -/

@[expose] public section
namespace Freely290

/-- The packed integer data used for packed candidate 27 ordinary criterion 5278 mask. -/
def packedCandidate27OrdinaryCriterion5278Mask : ℕ :=
  freelyPackedNat%[
      0x20912400840a20681380,
      0x0e043224011081440d023000c086449002102881a046001810c8900442051034,
      0x88c003020912408840a2069118006043224811081440d027001c086448002102,
      0x881a4460038104890044205103409c003021912008840a206913800e04322400,
      0x1081440d227000c086449022102881a0460038104890044205103409c0070219,
      0x12408840a2068138006041224801081440d023000c082449022102881a44e001,
      0x8104890004205103409c003020912400840a206913800e043224801081440d22,
      0x3000c086448002102881a44e0038104892044205103408c007021912408840a2,
      0x06911800e041224801081440d223000c086448022102881a046003810c892004,
      0x205103489c007020912008840a2069138006041224011081440d223001c08244,
      0x8002102881a04e0038104890004205103488c007021912400840a20681380060
    ]
private theorem packedCandidate27OrdinaryCriterion5278Checked :
    packedCandidate27OrdinaryCriterion5278Mask =
      normResidueBits
        candidate27KernelGrouped5278Genus1AcceptedResidues :=
  by decide +kernel

/-- The packed candidate 27 ordinary criterion 5278 data used in the quadratic-form certificates.
-/
def packedCandidate27OrdinaryCriterion5278 :
    DetSeventyFourLocalCriterion oneTwoFiveNeighborThirtySevenMatrix 2639
    where
  good := packedNormResidueGood packedCandidate27OrdinaryCriterion5278Mask 2639
  congr x y h := by simp only [packedNormResidueGood, h]
  family {n} hg
    h := by
    apply candidate27OrdinaryCriterion5278.family ?_ h
    change PrimeCosetLocalGood _ 2639 (n : ℤ) = true
    rw [←
      packedNormResidueGood_eq _ packedCandidate27OrdinaryCriterion5278Checked 2639
        (n : ℤ)]
    exact hg

end Freely290
