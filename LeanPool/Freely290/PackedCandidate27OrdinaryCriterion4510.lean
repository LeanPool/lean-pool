/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

meta import LeanPool.Freely290.PackedNumeral

public import LeanPool.Freely290.Candidate27OrdinaryCriterion4510
public import LeanPool.Freely290.PackedNormResidue

/-! # Packed candidate 27 ordinary criterion 4510 -/

@[expose] public section
namespace Freely290

/-- The packed integer data used for packed candidate 27 ordinary criterion 4510 mask. -/
def packedCandidate27OrdinaryCriterion4510Mask : ℕ :=
  freelyPackedNat%[
      0x24802940c434004200c6b1082b1052258c010810308c0a500411,
      0x2401480625800210063189411882918c6008400184601280a4a8200a40310d08,
      0x108031844a0ad4108c630042042d23009401244940420188604084018c625046,
      0xa0a46b180210016118142009220a02940c430204200c6b108235042218c01080,
      0x0b08c0250141105010a0625a00210063489415882118c600840818460108024a,
      0x9200850312c08108031ac4208d4148c630042002d23008401054140520189600,
      0x084018c22104620844b18021000691814a0082a0802140c430004200c6912823,
      0x1042358c010800348c0a1014910401080625a10210063088415a82112c600840,
      0x8584605080a0a9280840310d001080318c420ac41488630042040d2300840504
    ]
private theorem packedCandidate27OrdinaryCriterion4510Checked :
    packedCandidate27OrdinaryCriterion4510Mask =
      normResidueBits
        candidate27KernelGrouped4510Genus1AcceptedResidues :=
  by decide +kernel

/-- The packed candidate 27 ordinary criterion 4510 data used in the quadratic-form certificates.
-/
def packedCandidate27OrdinaryCriterion4510 :
    DetSeventyFourLocalCriterion oneTwoFiveNeighborThirtySevenMatrix 2255
    where
  good := packedNormResidueGood packedCandidate27OrdinaryCriterion4510Mask 2255
  congr x y h := by simp only [packedNormResidueGood, h]
  family {n} hg
    h := by
    apply candidate27OrdinaryCriterion4510.family ?_ h
    change PrimeCosetLocalGood _ 2255 (n : ℤ) = true
    rw [←
      packedNormResidueGood_eq _ packedCandidate27OrdinaryCriterion4510Checked 2255
        (n : ℤ)]
    exact hg

end Freely290
