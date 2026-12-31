/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.AccountingAuxEntryLocalBasic

/-!
# Helpers for `entryExit_local`: two crossings along one road and the gauges of the transverse roads

Source: Part V, Section 7.2. Let `y` be a world in which the roads involved track their nominal
lines, `x` any world
and `I` a region missing the windows of these roads that are used. The world `mergeWorld I x y`
agrees with `y` outside
`I`, so on each window the walk of a road in `mergeWorld I x y` is a reindexing (by an integer `κ`)
of that in `y`
(`copyWalk_windowAgree_of_subset`, with the roles of `x` and `y` swapped by `mergeWorld_compl`).

* `gridCrossing_eq_of_agree`: the canonical crossing of the `A`-road `j` and the `B`-road `i` is
carried by the
  reindexings.
* `pack_A`: an `A`-road on `ξ₂ = jF` with two `B`-roads `i₁`, `i₂`: both canonical crossings are
carried by the
  reindexings, and the signed excesses along the `A`-road between the crossing occurrences (in both
  orders) and the
  gauges of the two `B`-roads at the crossing occurrences are unchanged.
* `pack_B`: the same for a `B`-road on `ξ₁ = iF` with two `A`-roads.
-/

@[expose] public section

open MeasureTheory Set
open AhlbergHoffman.Strict.Improvement.CopyWindowLocal
open AhlbergHoffman.Strict.Improvement.GridJourneyLocalAux
open AhlbergHoffman.Strict.Improvement.CrossingTripLocal

namespace AhlbergHoffman.Strict.Improvement.AccountingAux.EntryLocal

variable {P : Measure Config} [IsProbabilityMeasure P] {μ : PlaneNorm} {f : FlatFace μ} {g :
  RoadGeometry f}
  {n : ℕ+}

/-- The canonical crossing of the `A`-road `j` and the `B`-road `i` is carried by reindexings of the
two walks on
windows containing the levels within one unit of the crossing parameters. -/
theorem gridCrossing_eq_of_agree (π : RoadPair P g n) (i j : ℤ) {x x' : World π.U (Bool × ℤ)}
    {AA BA AB BB : ℝ} {κA κB : ℤ}
    (hκA : WindowAgree (copyWalk π (gridRoad g n 0 (false, j)) x) (copyWalk π (gridRoad g n 0
    (false, j)) x')
      x.1 x'.1 AA BA κA)
    (hκB : WindowAgree (copyWalk π (gridRoad g n 0 (true, i)) x) (copyWalk π (gridRoad g n 0 (true,
    i)) x')
      x.1 x'.1 AB BB κB)
    (hA1 : AA ≤ tA g n j i - 1) (hA2 : tA g n j i + 1 < BA) (hB1 : AB ≤ tB g n i j - 1)
    (hB2 : tB g n i j + 1 < BB) :
    gridCrossing π i j x' = (gridCrossing π i j x).map (fun k => (k.1 + κA, k.2 + κB)) :=
  crossingVertex_eq_of_agree π _ _ _ hκA hκB hA1 hA2 hB1 hB2

/-- An `A`-road with two `B`-roads: the crossings, the signed excesses along the `A`-road between
the crossing
occurrences and the gauges of the `B`-roads at them are unchanged in `mergeWorld I x y`. -/
theorem pack_A (hn : latticeConstant g ≤ n) (π : RoadPair P g n) (I : Set Plane) (jF i₁ i₂ : ℤ)
    (hTA : ∀ A B : ℝ, copyTube g n (gridRoad g n 0 (false, jF)) A B ⊆ Iᶜ)
    (hT₁ : copyTube g n (gridRoad g n 0 (true, i₁)) (tB g n i₁ jF - 1 - 1) (tB g n i₁ jF + 1 + 1 +
    1) ⊆ Iᶜ)
    (hG₁ : ∀ i' : ℤ, ⌊tB g n i₁ jF - 1⌋ ≤ i' → i' ≤ ⌊tB g n i₁ jF + 1⌋ + 1 →
      gaugeWindow g n (gridRoad g n 0 (true, i₁)) i' ⊆ Iᶜ)
    (hT₂ : copyTube g n (gridRoad g n 0 (true, i₂)) (tB g n i₂ jF - 1 - 1) (tB g n i₂ jF + 1 + 1 +
    1) ⊆ Iᶜ)
    (hG₂ : ∀ i' : ℤ, ⌊tB g n i₂ jF - 1⌋ ≤ i' → i' ≤ ⌊tB g n i₂ jF + 1⌋ + 1 →
      gaugeWindow g n (gridRoad g n 0 (true, i₂)) i' ⊆ Iᶜ)
    (x y : World π.U (Bool × ℤ))
    (hyA : Tracks g n π (gridRoad g n 0 (false, jF)) y)
    (hy₁ : Tracks g n π (gridRoad g n 0 (true, i₁)) y)
    (hy₂ : Tracks g n π (gridRoad g n 0 (true, i₂)) y) :
    ∃ κA κ₁ κ₂ : ℤ,
      gridCrossing π i₁ jF (mergeWorld I x y) =
        (gridCrossing π i₁ jF y).map (fun k => (k.1 + κA, k.2 + κ₁)) ∧
      gridCrossing π i₂ jF (mergeWorld I x y) =
        (gridCrossing π i₂ jF y).map (fun k => (k.1 + κA, k.2 + κ₂)) ∧
      ∀ k₁ k₂ : ℤ × ℤ, gridCrossing π i₁ jF y = some k₁ → gridCrossing π i₂ jF y = some k₂ →
        signedExcess f.h n (mergeWorld I x y).1 (copyWalk π (gridRoad g n 0 (false, jF)) (mergeWorld
        I x y))
            ((k₁.1 : ℝ) + κA) ((k₂.1 : ℝ) + κA) =
          signedExcess f.h n y.1 (copyWalk π (gridRoad g n 0 (false, jF)) y) k₁.1 k₂.1 ∧
        signedExcess f.h n (mergeWorld I x y).1 (copyWalk π (gridRoad g n 0 (false, jF)) (mergeWorld
        I x y))
            ((k₂.1 : ℝ) + κA) ((k₁.1 : ℝ) + κA) =
          signedExcess f.h n y.1 (copyWalk π (gridRoad g n 0 (false, jF)) y) k₂.1 k₁.1 ∧
        gaugeAt π (gridRoad g n 0 (true, i₁)) (mergeWorld I x y) ((k₁.2 : ℝ) + κ₁) =
          gaugeAt π (gridRoad g n 0 (true, i₁)) y k₁.2 ∧
        gaugeAt π (gridRoad g n 0 (true, i₂)) (mergeWorld I x y) ((k₂.2 : ℝ) + κ₂) =
          gaugeAt π (gridRoad g n 0 (true, i₂)) y k₂.2 := by
  rw [mergeWorld_compl]
  have h6 := six_mul_le_one g
  have hmin := min_le_left (tA g n jF i₁) (tA g n jF i₂)
  have hmin' := min_le_right (tA g n jF i₁) (tA g n jF i₂)
  have hmax := le_max_left (tA g n jF i₁) (tA g n jF i₂)
  have hmax' := le_max_right (tA g n jF i₁) (tA g n jF i₂)
  obtain ⟨κA, hκA⟩ := copyWalk_windowAgree_of_subset hn π (gridRoad g n 0 (false, jF))
    (A := min (tA g n jF i₁) (tA g n jF i₂) - 1) (B := max (tA g n jF i₁) (tA g n jF i₂) + 2)
    (by linarith) Iᶜ (hTA _ _) y x hyA
  obtain ⟨κ₁, hκ₁⟩ := copyWalk_windowAgree_of_subset hn π (gridRoad g n 0 (true, i₁))
    (A := tB g n i₁ jF - 1 - 1) (B := tB g n i₁ jF + 1 + 1 + 1) (by linarith) Iᶜ hT₁ y x hy₁
  obtain ⟨κ₂, hκ₂⟩ := copyWalk_windowAgree_of_subset hn π (gridRoad g n 0 (true, i₂))
    (A := tB g n i₂ jF - 1 - 1) (B := tB g n i₂ jF + 1 + 1 + 1) (by linarith) Iᶜ hT₂ y x hy₂
  refine ⟨κA, κ₁, κ₂, ?_, ?_, fun k₁ k₂ hk₁ hk₂ => ?_⟩
  · exact gridCrossing_eq_of_agree π i₁ jF hκA hκ₁ (by linarith) (by linarith) (by linarith) (by
  linarith)
  · exact gridCrossing_eq_of_agree π i₂ jF hκA hκ₂ (by linarith) (by linarith) (by linarith) (by
  linarith)
  · obtain ⟨s1a, s1b⟩ := gridCrossing_spec π hk₁
    obtain ⟨s2a, s2b⟩ := gridCrossing_spec π hk₂
    obtain ⟨l1a, l1b⟩ := abs_le.mp s1a
    obtain ⟨l2a, l2b⟩ := abs_le.mp s2a
    obtain ⟨l3a, l3b⟩ := abs_le.mp s1b
    obtain ⟨l4a, l4b⟩ := abs_le.mp s2b
    have ha₁ : min (tA g n jF i₁) (tA g n jF i₂) - 1 ≤ (copyWalk π (gridRoad g n 0 (false, jF))
    y).val.2 k₁.1 ∧
        (copyWalk π (gridRoad g n 0 (false, jF)) y).val.2 k₁.1 <
          max (tA g n jF i₁) (tA g n jF i₂) + 2 := ⟨by linarith, by linarith⟩
    have ha₂ : min (tA g n jF i₁) (tA g n jF i₂) - 1 ≤ (copyWalk π (gridRoad g n 0 (false, jF))
    y).val.2 k₂.1 ∧
        (copyWalk π (gridRoad g n 0 (false, jF)) y).val.2 k₂.1 <
          max (tA g n jF i₁) (tA g n jF i₂) + 2 := ⟨by linarith, by linarith⟩
    refine ⟨agree_signedExcess_level hκA f.h n ha₁ ha₂, agree_signedExcess_level hκA f.h n ha₂ ha₁,
    ?_, ?_⟩
    · exact WindowQuantitiesLocal.gaugeAt_eq π (gridRoad g n 0 (true, i₁)) (lo := tB g n i₁ jF - 1)
        (hi := tB g n i₁ jF + 1) hG₁ y x hκ₁ (by linarith) (by linarith)
    · exact WindowQuantitiesLocal.gaugeAt_eq π (gridRoad g n 0 (true, i₂)) (lo := tB g n i₂ jF - 1)
        (hi := tB g n i₂ jF + 1) hG₂ y x hκ₂ (by linarith) (by linarith)

/-- A `B`-road with two `A`-roads: the crossings, the signed excesses along the `B`-road between the
crossing
occurrences and the gauges of the `A`-roads at them are unchanged in `mergeWorld I x y`. -/
theorem pack_B (hn : latticeConstant g ≤ n) (π : RoadPair P g n) (I : Set Plane) (iF j₁ j₂ : ℤ)
    (hTB : ∀ A B : ℝ, copyTube g n (gridRoad g n 0 (true, iF)) A B ⊆ Iᶜ)
    (hT₁ : copyTube g n (gridRoad g n 0 (false, j₁)) (tA g n j₁ iF - 1 - 1) (tA g n j₁ iF + 1 + 1 +
    1) ⊆ Iᶜ)
    (hG₁ : ∀ i' : ℤ, ⌊tA g n j₁ iF - 1⌋ ≤ i' → i' ≤ ⌊tA g n j₁ iF + 1⌋ + 1 →
      gaugeWindow g n (gridRoad g n 0 (false, j₁)) i' ⊆ Iᶜ)
    (hT₂ : copyTube g n (gridRoad g n 0 (false, j₂)) (tA g n j₂ iF - 1 - 1) (tA g n j₂ iF + 1 + 1 +
    1) ⊆ Iᶜ)
    (hG₂ : ∀ i' : ℤ, ⌊tA g n j₂ iF - 1⌋ ≤ i' → i' ≤ ⌊tA g n j₂ iF + 1⌋ + 1 →
      gaugeWindow g n (gridRoad g n 0 (false, j₂)) i' ⊆ Iᶜ)
    (x y : World π.U (Bool × ℤ))
    (hyB : Tracks g n π (gridRoad g n 0 (true, iF)) y)
    (hy₁ : Tracks g n π (gridRoad g n 0 (false, j₁)) y)
    (hy₂ : Tracks g n π (gridRoad g n 0 (false, j₂)) y) :
    ∃ κB κ₁ κ₂ : ℤ,
      gridCrossing π iF j₁ (mergeWorld I x y) =
        (gridCrossing π iF j₁ y).map (fun k => (k.1 + κ₁, k.2 + κB)) ∧
      gridCrossing π iF j₂ (mergeWorld I x y) =
        (gridCrossing π iF j₂ y).map (fun k => (k.1 + κ₂, k.2 + κB)) ∧
      ∀ k₁ k₂ : ℤ × ℤ, gridCrossing π iF j₁ y = some k₁ → gridCrossing π iF j₂ y = some k₂ →
        signedExcess f.h n (mergeWorld I x y).1 (copyWalk π (gridRoad g n 0 (true, iF)) (mergeWorld
        I x y))
            ((k₁.2 : ℝ) + κB) ((k₂.2 : ℝ) + κB) =
          signedExcess f.h n y.1 (copyWalk π (gridRoad g n 0 (true, iF)) y) k₁.2 k₂.2 ∧
        signedExcess f.h n (mergeWorld I x y).1 (copyWalk π (gridRoad g n 0 (true, iF)) (mergeWorld
        I x y))
            ((k₂.2 : ℝ) + κB) ((k₁.2 : ℝ) + κB) =
          signedExcess f.h n y.1 (copyWalk π (gridRoad g n 0 (true, iF)) y) k₂.2 k₁.2 ∧
        gaugeAt π (gridRoad g n 0 (false, j₁)) (mergeWorld I x y) ((k₁.1 : ℝ) + κ₁) =
          gaugeAt π (gridRoad g n 0 (false, j₁)) y k₁.1 ∧
        gaugeAt π (gridRoad g n 0 (false, j₂)) (mergeWorld I x y) ((k₂.1 : ℝ) + κ₂) =
          gaugeAt π (gridRoad g n 0 (false, j₂)) y k₂.1 := by
  rw [mergeWorld_compl]
  have h6 := six_mul_le_one g
  have hmin := min_le_left (tB g n iF j₁) (tB g n iF j₂)
  have hmin' := min_le_right (tB g n iF j₁) (tB g n iF j₂)
  have hmax := le_max_left (tB g n iF j₁) (tB g n iF j₂)
  have hmax' := le_max_right (tB g n iF j₁) (tB g n iF j₂)
  obtain ⟨κB, hκB⟩ := copyWalk_windowAgree_of_subset hn π (gridRoad g n 0 (true, iF))
    (A := min (tB g n iF j₁) (tB g n iF j₂) - 1) (B := max (tB g n iF j₁) (tB g n iF j₂) + 2)
    (by linarith) Iᶜ (hTB _ _) y x hyB
  obtain ⟨κ₁, hκ₁⟩ := copyWalk_windowAgree_of_subset hn π (gridRoad g n 0 (false, j₁))
    (A := tA g n j₁ iF - 1 - 1) (B := tA g n j₁ iF + 1 + 1 + 1) (by linarith) Iᶜ hT₁ y x hy₁
  obtain ⟨κ₂, hκ₂⟩ := copyWalk_windowAgree_of_subset hn π (gridRoad g n 0 (false, j₂))
    (A := tA g n j₂ iF - 1 - 1) (B := tA g n j₂ iF + 1 + 1 + 1) (by linarith) Iᶜ hT₂ y x hy₂
  refine ⟨κB, κ₁, κ₂, ?_, ?_, fun k₁ k₂ hk₁ hk₂ => ?_⟩
  · exact gridCrossing_eq_of_agree π iF j₁ hκ₁ hκB (by linarith) (by linarith) (by linarith) (by
  linarith)
  · exact gridCrossing_eq_of_agree π iF j₂ hκ₂ hκB (by linarith) (by linarith) (by linarith) (by
  linarith)
  · obtain ⟨s1a, s1b⟩ := gridCrossing_spec π hk₁
    obtain ⟨s2a, s2b⟩ := gridCrossing_spec π hk₂
    obtain ⟨l1a, l1b⟩ := abs_le.mp s1a
    obtain ⟨l2a, l2b⟩ := abs_le.mp s2a
    obtain ⟨l3a, l3b⟩ := abs_le.mp s1b
    obtain ⟨l4a, l4b⟩ := abs_le.mp s2b
    have hb₁ : min (tB g n iF j₁) (tB g n iF j₂) - 1 ≤ (copyWalk π (gridRoad g n 0 (true, iF))
    y).val.2 k₁.2 ∧
        (copyWalk π (gridRoad g n 0 (true, iF)) y).val.2 k₁.2 <
          max (tB g n iF j₁) (tB g n iF j₂) + 2 := ⟨by linarith, by linarith⟩
    have hb₂ : min (tB g n iF j₁) (tB g n iF j₂) - 1 ≤ (copyWalk π (gridRoad g n 0 (true, iF))
    y).val.2 k₂.2 ∧
        (copyWalk π (gridRoad g n 0 (true, iF)) y).val.2 k₂.2 <
          max (tB g n iF j₁) (tB g n iF j₂) + 2 := ⟨by linarith, by linarith⟩
    refine ⟨agree_signedExcess_level hκB f.h n hb₁ hb₂, agree_signedExcess_level hκB f.h n hb₂ hb₁,
    ?_, ?_⟩
    · exact WindowQuantitiesLocal.gaugeAt_eq π (gridRoad g n 0 (false, j₁)) (lo := tA g n j₁ iF - 1)
        (hi := tA g n j₁ iF + 1) hG₁ y x hκ₁ (by linarith) (by linarith)
    · exact WindowQuantitiesLocal.gaugeAt_eq π (gridRoad g n 0 (false, j₂)) (lo := tA g n j₂ iF - 1)
        (hi := tA g n j₂ iF + 1) hG₂ y x hκ₂ (by linarith) (by linarith)

end AhlbergHoffman.Strict.Improvement.AccountingAux.EntryLocal
