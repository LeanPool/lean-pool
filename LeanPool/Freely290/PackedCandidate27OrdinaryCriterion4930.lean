/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

meta import LeanPool.Freely290.PackedNumeral

public import LeanPool.Freely290.Candidate27OrdinaryCriterion4930
public import LeanPool.Freely290.PackedNormResidue

/-! # Packed candidate 27 ordinary criterion 4930 -/

@[expose] public section
namespace Freely290

/-- The packed integer data used for packed candidate 27 ordinary criterion 4930 mask. -/
def packedCandidate27OrdinaryCriterion4930Mask : ℕ :=
  freelyPackedNat%[
      0x40a10040120200802140108509210000900c6102,
      0x40010803000004800240408080024880202000100091210802c4012120084200,
      0xa102101430080000c09005480280b10000000220842a48042104004200310008,
      0x50100000601002010c0000922401010080800c49084014284308040000410812,
      0x80a94050002404001a4011054a0084000100005200290a100210090800c28080,
      0x40120480800840040481200804050c004240210021425001280002000084014a,
      0x8220096000809000280a5405204208000080430850a0084248c0040402020091,
      0x240000c201002018000020284002300108008210804950841100000002340500,
      0x4a80240c00004030a02102140108401212008d00421224002000101004490004,
      0x0408090004800003004200090218c0240002124284200a100401012008021408
    ]
private theorem packedCandidate27OrdinaryCriterion4930Checked :
    packedCandidate27OrdinaryCriterion4930Mask =
      normResidueBits
        candidate27KernelGrouped4930Genus1AcceptedResidues :=
  by decide +kernel

/-- The packed candidate 27 ordinary criterion 4930 data used in the quadratic-form certificates.
-/
def packedCandidate27OrdinaryCriterion4930 :
    DetSeventyFourLocalCriterion oneTwoFiveNeighborThirtySevenMatrix 2465
    where
  good := packedNormResidueGood packedCandidate27OrdinaryCriterion4930Mask 2465
  congr x y h := by simp only [packedNormResidueGood, h]
  family {n} hg
    h := by
    apply candidate27OrdinaryCriterion4930.family ?_ h
    change PrimeCosetLocalGood _ 2465 (n : ℤ) = true
    rw [←
      packedNormResidueGood_eq _ packedCandidate27OrdinaryCriterion4930Checked 2465
        (n : ℤ)]
    exact hg

end Freely290
