/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Access
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.WindowQuantitiesLocalAux
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.BoxChargeLocalityAux

/-! # Locality of the two occurrence suprema and of conditional wall bounds -/

@[expose] public section

open MeasureTheory Set
open AhlbergHoffman.Strict.R415.P1
open AhlbergHoffman.Strict.Improvement.CopyWindowLocal
open AhlbergHoffman.Strict.Improvement.WindowQuantitiesLocal

namespace AhlbergHoffman.Strict.Improvement.CutExcessLocalAux

variable {P : Measure Config} [IsProbabilityMeasure P] {μ : PlaneNorm} {f : FlatFace μ}
  {g : RoadGeometry f} {n : ℕ+} {Λ : Type}

/-- Equality of the two window suprema under a local reindexing of the road. -/
theorem suprema_eq (π : RoadPair P g n) (c : RoadCopy Λ) {lo hi : ℝ} {R : Set Plane}
    (hR : ∀ i : ℤ, ⌊lo⌋ ≤ i → i ≤ ⌊hi⌋ + 1 → gaugeWindow g n c i ⊆ R)
    (x y : World π.U Λ) {κ : ℤ}
    (hκ : WindowAgree (copyWalk π c x) (copyWalk π c (mergeWorld R x y)) x.1
      (mergeWorld R x y).1 (lo - 1) (hi + 1 + 1) κ) :
    (⨆ u ∈ {u | (copyWalk π c (mergeWorld R x y)).val.2 u ∈ Icc lo hi},
      ENNReal.ofReal |gaugeAt π c (mergeWorld R x y) u|) =
      (⨆ u ∈ {u | (copyWalk π c x).val.2 u ∈ Icc lo hi}, ENNReal.ofReal |gaugeAt π c x u|) ∧
    (⨆ u ∈ {u | (copyWalk π c (mergeWorld R x y)).val.2 u ∈ Icc lo hi},
      ⨆ v ∈ {v | (copyWalk π c (mergeWorld R x y)).val.2 v ∈ Icc lo hi},
      ENNReal.ofReal |signedExcess f.h n (mergeWorld R x y).1 (copyWalk π c (mergeWorld R x y)) u
        v|) =
      (⨆ u ∈ {u | (copyWalk π c x).val.2 u ∈ Icc lo hi},
        ⨆ v ∈ {v | (copyWalk π c x).val.2 v ∈ Icc lo hi},
        ENNReal.ofReal |signedExcess f.h n x.1 (copyWalk π c x) u v|) := by
  have hclock : ∀ u, (copyWalk π c x).val.2 u ∈ Icc lo hi →
      (copyWalk π c (mergeWorld R x y)).val.2 (u + κ) = (copyWalk π c x).val.2 u := by
    intro u hu
    obtain ⟨h1, h2⟩ := occurrence_mem_window (copyWalk π c x) hu.1 hu.2
    exact hκ.clock u ⟨h1, h2.le⟩
  have hback : ∀ v, (copyWalk π c (mergeWorld R x y)).val.2 v ∈ Icc lo hi →
      (copyWalk π c x).val.2 (v - κ) = (copyWalk π c (mergeWorld R x y)).val.2 v := by
    intro v hv
    obtain ⟨h1, h2⟩ := occurrence_mem_window (copyWalk π c (mergeWorld R x y)) hv.1 hv.2
    simpa only [Int.cast_neg, ← sub_eq_add_neg] using hκ.symm.clock v ⟨h1, h2.le⟩
  have hg : ∀ u, (copyWalk π c x).val.2 u ∈ Icc lo hi →
      gaugeAt π c (mergeWorld R x y) (u + κ) = gaugeAt π c x u :=
    fun u hu => gaugeAt_eq π c hR x y hκ hu.1 hu.2
  have he : ∀ u v, (copyWalk π c x).val.2 u ∈ Icc lo hi →
      (copyWalk π c x).val.2 v ∈ Icc lo hi →
      signedExcess f.h n (mergeWorld R x y).1 (copyWalk π c (mergeWorld R x y)) (u + κ) (v + κ) =
        signedExcess f.h n x.1 (copyWalk π c x) u v := by
    intro u v hu hv
    obtain ⟨h1, h2⟩ := occurrence_mem_window (copyWalk π c x) hu.1 hu.2
    obtain ⟨h3, h4⟩ := occurrence_mem_window (copyWalk π c x) hv.1 hv.2
    exact windowAgree_signedExcess_eq hκ f.h n h1 h2 h3 h4
  constructor
  · apply le_antisymm
    · refine iSup_le fun v => iSup_le fun hv => ?_
      have hu : (copyWalk π c x).val.2 (v - κ) ∈ Icc lo hi := by rw [hback v hv]; exact hv
      have hval := hg (v - κ) hu
      rw [sub_add_cancel] at hval
      rw [hval]
      exact le_iSup_of_le (v - κ) (le_iSup_of_le hu le_rfl)
    · refine iSup_le fun u => iSup_le fun hu => ?_
      have hv : (copyWalk π c (mergeWorld R x y)).val.2 (u + κ) ∈ Icc lo hi := by
        rw [hclock u hu]
        exact hu
      rw [← hg u hu]
      exact le_iSup_of_le (u + κ) (le_iSup_of_le hv le_rfl)
  · apply le_antisymm
    · refine iSup_le fun u => iSup_le fun hu => iSup_le fun v => iSup_le fun hv => ?_
      have hu' : (copyWalk π c x).val.2 (u - κ) ∈ Icc lo hi := by rw [hback u hu]; exact hu
      have hv' : (copyWalk π c x).val.2 (v - κ) ∈ Icc lo hi := by rw [hback v hv]; exact hv
      have hval := he (u - κ) (v - κ) hu' hv'
      rw [sub_add_cancel, sub_add_cancel] at hval
      rw [hval]
      exact le_iSup_of_le (u - κ) (le_iSup_of_le hu'
        (le_iSup_of_le (v - κ) (le_iSup_of_le hv' le_rfl)))
    · refine iSup_le fun u => iSup_le fun hu => iSup_le fun v => iSup_le fun hv => ?_
      have hu' : (copyWalk π c (mergeWorld R x y)).val.2 (u + κ) ∈ Icc lo hi := by
        rw [hclock u hu]
        exact hu
      have hv' : (copyWalk π c (mergeWorld R x y)).val.2 (v + κ) ∈ Icc lo hi := by
        rw [hclock v hv]
        exact hv
      rw [← he u v hu hv]
      exact le_iSup_of_le (u + κ) (le_iSup_of_le hu'
        (le_iSup_of_le (v + κ) (le_iSup_of_le hv' le_rfl)))

/-- A conditional wall bound reads only its observation region. -/
theorem wallBound_eq (π : RoadPair P g n) (S rObs : ℕ) (z : ℤ × ℤ) (ℓ : Bool × ℤ)
    {R : Set Plane} (hR : observationRegion g n rObs z ⊆ R) (x y : World π.U (Bool × ℤ)) :
    wallBound π S rObs z ℓ (mergeWorld R x y) = wallBound π S rObs z ℓ x := by
  unfold wallBound condMean
  simp only [mergeWorld_mergeWorld_left hR]

end AhlbergHoffman.Strict.Improvement.CutExcessLocalAux
