/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.AccountingAuxRoutePieces
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CrossingVertexSpec
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CopyWalkTracking

/-!
# The entry and exit sides of the competing walk, with the entry and exit terms

Source: Part V, Section 7.2. For a world in which every grid crossing exists and every grid road
tracks its line, the
entry side of a wall `ℓ` is the walk from `p_z` along the perimeter to the crossing with `ℓ`, then
forward on `ℓ` to a cut
`a`; its excess is the entry term plus the gauge of the wall at the crossing plus the signed excess
on the wall from the
crossing to `a` (`entry_side`). The exit side is symmetric (`exit_side`). In both, the corrected
cost on the wall between
the crossing and a reference center `x₀` is at most the wall sum (`wall_bound`).

* `southWestCorner_eq`, `northEastCorner_eq`: the corners in terms of the canonical crossings.
* `entryTerm_true`, `entryTerm_false`, `exitTerm_true`, `exitTerm_false`: the terms for the four
orientations.
* `entry_side`, `exit_side`: the two sides, all four orientation cases.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
open AhlbergHoffman.Strict.Improvement.BoxExcessGePotentialAux (boxVertices CrossingData
  copyParameterAt_A_eq
  copyParameterAt_B_eq)

namespace AhlbergHoffman.Strict.Improvement.AccountingAux

namespace RouteProof

variable {P : Measure Config} [IsProbabilityMeasure P] {μ : PlaneNorm} {f : FlatFace μ}
  {g : RoadGeometry f} {n : ℕ+}

theorem cast_half_sub (m : ℤ) (S : ℕ) : ((m - ((S / 2 : ℕ) : ℤ) : ℤ) : ℝ) = (m : ℝ) - ((S / 2 : ℕ)
  : ℝ) := by
  simp only [Int.cast_sub, Int.cast_natCast]

theorem cast_half_add (m : ℤ) (S : ℕ) : ((m + ((S / 2 : ℕ) : ℤ) : ℤ) : ℝ) = (m : ℝ) + ((S / 2 : ℕ)
  : ℝ) := by
  simp only [Int.cast_add, Int.cast_natCast]

/-- The clock errors of a canonical crossing at the nominal parameters. -/
theorem crossingData_clocks (hex : ExactShifts g n) {π : RoadPair P g n} {i j : ℤ}
    {w : World π.U (Bool × ℤ)} {a b : ℤ} (h : CrossingData π i j w a b) :
    |(copyWalk π (gridRoad g n 0 (false, j)) w).val.2 a - (i : ℝ)| ≤ 6 * ((g.s : ℝ) / 1000) ∧
      |(copyWalk π (gridRoad g n 0 (true, i)) w).val.2 b - (j : ℝ)| ≤ 6 * ((g.s : ℝ) / 1000) := by
  obtain ⟨-, -, hA, hB⟩ := h
  rw [copyParameterAt_A_eq g n i j (hex.1 j)] at hA
  rw [copyParameterAt_B_eq g n i j (hex.2 i)] at hB
  exact ⟨hA, hB⟩

theorem southWestCorner_eq {π : RoadPair P g n} {S : ℕ} {z : ℤ × ℤ} {w : World π.U (Bool × ℤ)} {a b
  : ℤ}
    (h : CrossingData π (z.1 - ((S / 2 : ℕ) : ℤ)) (z.2 - ((S / 2 : ℕ) : ℤ)) w a b) :
    southWestCorner π S z w =
      some ((copyWalk π (gridRoad g n 0 (false, z.2 - ((S / 2 : ℕ) : ℤ))) w).val.1 a) := by
  simp only [southWestCorner, gridCrossingVertex, h.1, Option.map_some]

theorem northEastCorner_eq {π : RoadPair P g n} {S : ℕ} {z : ℤ × ℤ} {w : World π.U (Bool × ℤ)} {a b
  : ℤ}
    (h : CrossingData π (z.1 + ((S / 2 : ℕ) : ℤ)) (z.2 + ((S / 2 : ℕ) : ℤ)) w a b) :
    northEastCorner π S z w =
      some ((copyWalk π (gridRoad g n 0 (false, z.2 + ((S / 2 : ℕ) : ℤ))) w).val.1 a) := by
  simp only [northEastCorner, gridCrossingVertex, h.1, Option.map_some]

theorem gridCrossing_of {π : RoadPair P g n} {i j : ℤ} {w : World π.U (Bool × ℤ)} {a b : ℤ}
    (h : CrossingData π i j w a b) : gridCrossing π i j w = some (a, b) := h.1

section Terms

variable (π : RoadPair P g n) (S : ℕ) (z : ℤ × ℤ) (w : World π.U (Bool × ℤ))

theorem entryTerm_true (ℓ : Bool × ℤ) (hℓ : ℓ.1 = true) {p e : ℤ × ℤ}
    (hp : gridCrossing π (z.1 - ((S / 2 : ℕ) : ℤ)) (z.2 - ((S / 2 : ℕ) : ℤ)) w = some p)
    (he : gridCrossing π ℓ.2 (z.2 - ((S / 2 : ℕ) : ℤ)) w = some e) :
    entryTerm π S z ℓ w =
      signedExcess f.h n w.1 (copyWalk π (gridRoad g n 0 (false, z.2 - ((S / 2 : ℕ) : ℤ))) w) (p.1
        : ℝ) (e.1 : ℝ) -
        gaugeAt π (gridRoad g n 0 ℓ) w (e.2 : ℝ) := by
  unfold entryTerm
  simp only [hℓ, ite_true, hp, he]

theorem entryTerm_false (ℓ : Bool × ℤ) (hℓ : ℓ.1 = false) {p e : ℤ × ℤ}
    (hp : gridCrossing π (z.1 - ((S / 2 : ℕ) : ℤ)) (z.2 - ((S / 2 : ℕ) : ℤ)) w = some p)
    (he : gridCrossing π (z.1 - ((S / 2 : ℕ) : ℤ)) ℓ.2 w = some e) :
    entryTerm π S z ℓ w =
      signedExcess f.h n w.1 (copyWalk π (gridRoad g n 0 (true, z.1 - ((S / 2 : ℕ) : ℤ))) w) (p.2 :
        ℝ) (e.2 : ℝ) -
        gaugeAt π (gridRoad g n 0 ℓ) w (e.1 : ℝ) := by
  unfold entryTerm
  simp only [hℓ, Bool.false_eq_true, ite_false, hp, he]

theorem exitTerm_true (ℓ : Bool × ℤ) (hℓ : ℓ.1 = true) {e q : ℤ × ℤ}
    (he : gridCrossing π ℓ.2 (z.2 + ((S / 2 : ℕ) : ℤ)) w = some e)
    (hq : gridCrossing π (z.1 + ((S / 2 : ℕ) : ℤ)) (z.2 + ((S / 2 : ℕ) : ℤ)) w = some q) :
    exitTerm π S z ℓ w =
      signedExcess f.h n w.1 (copyWalk π (gridRoad g n 0 (false, z.2 + ((S / 2 : ℕ) : ℤ))) w) (e.1
        : ℝ) (q.1 : ℝ) +
        gaugeAt π (gridRoad g n 0 ℓ) w (e.2 : ℝ) := by
  unfold exitTerm
  simp only [hℓ, ite_true, he, hq]

theorem exitTerm_false (ℓ : Bool × ℤ) (hℓ : ℓ.1 = false) {e q : ℤ × ℤ}
    (he : gridCrossing π (z.1 + ((S / 2 : ℕ) : ℤ)) ℓ.2 w = some e)
    (hq : gridCrossing π (z.1 + ((S / 2 : ℕ) : ℤ)) (z.2 + ((S / 2 : ℕ) : ℤ)) w = some q) :
    exitTerm π S z ℓ w =
      signedExcess f.h n w.1 (copyWalk π (gridRoad g n 0 (true, z.1 + ((S / 2 : ℕ) : ℤ))) w) (e.2 :
        ℝ) (q.2 : ℝ) +
        gaugeAt π (gridRoad g n 0 ℓ) w (e.1 : ℝ) := by
  unfold exitTerm
  simp only [hℓ, Bool.false_eq_true, ite_false, he, hq]

end Terms

/-- The entry side of the wall `ℓ`: a walk in the box from the southwest corner `pv` to the cut `a`
of the wall, whose
excess is the entry term plus the gauge at the crossing `e` plus the signed excess on the wall from
  `e` to `a`; and the
corrected cost on the wall between `e` and the reference center `x₀` is at most the wall sum. -/
theorem entry_side (π : RoadPair P g n) (w : World π.U (Bool × ℤ)) (hex : ExactShifts g n)
    (hT : ∀ ℓ : Bool × ℤ, Tracks π w ℓ) (hX : ∀ i j : ℤ, ∃ a b : ℤ, CrossingData π i j w a b)
    (S K : ℕ) (hKS : 3 * K + 10 ≤ S / 2) (z : ℤ × ℤ) (ℓ : Bool × ℤ) (a : ℤ) (x₀ : ℝ)
    (hτ : |(ℓ.2 : ℝ) - (transverse ℓ.1 z : ℝ)| ≤ 3 * (K : ℝ) + 1)
    (hca : |(copyWalk π (gridRoad g n 0 ℓ) w).val.2 a - (longitudinal ℓ.1 z : ℝ)| ≤ 3 * (K : ℝ) + 1)
    (hx₀ : |(copyWalk π (gridRoad g n 0 ℓ) w).val.2 x₀ - (copyWalk π (gridRoad g n 0 ℓ) w).val.2 a|
        ≤ 3)
    {pv : ℤ × ℤ} (hpv : southWestCorner π S z w = some pv) :
    ∃ (e : ℤ) (γ : grid.Walk pv ((copyWalk π (gridRoad g n 0 ℓ) w).val.1 a)),
      (∀ d ∈ γ.darts, d.fst ∈ boxVertices g n S z ∧ d.snd ∈ boxVertices g n S z) ∧
      walkExcess f.h n w.1 γ = entryTerm π S z ℓ w + gaugeAt π (gridRoad g n 0 ℓ) w (e : ℝ) +
          signedExcess f.h n w.1 (copyWalk π (gridRoad g n 0 ℓ) w) (e : ℝ) (a : ℝ) ∧
      |correctedCost π (gridRoad g n 0 ℓ) w (e : ℝ) x₀| ≤ wallSum π S z ℓ w := by
  have h6 := six_delta_le g
  have hK : (3 * K + 10 : ℝ) ≤ ((S / 2 : ℕ) : ℝ) := by exact_mod_cast hKS
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  obtain ⟨a₀, b₀, h0⟩ := hX (z.1 - ((S / 2 : ℕ) : ℤ)) (z.2 - ((S / 2 : ℕ) : ℤ))
  have hpv' := Option.some.inj (hpv.symm.trans (southWestCorner_eq h0))
  have c0 := crossingData_clocks hex h0
  simp only [cast_half_sub] at c0
  rw [abs_le] at hx₀ hca
  obtain ⟨b, j⟩ := ℓ
  cases b
  · -- an `A`-wall on `ξ₂ = j`, entered from the left side, a `B`-road on `ξ₁ = z₁ - S/2`
    obtain ⟨a₁, b₁, h1⟩ := hX (z.1 - ((S / 2 : ℕ) : ℤ)) j
    have c1 := crossingData_clocks hex h1
    simp only [cast_half_sub] at c1
    have hpvb : (copyWalk π (gridRoad g n 0 (true, z.1 - ((S / 2 : ℕ) : ℤ))) w).val.1 b₀ = pv := by
      rw [hpv', h0.2.1]
    obtain ⟨hk, hm, γ, hγ, hexc⟩ := entry_piece π w hex S K hKS z (false, j) (hT _) (hT _) hτ (kp :=
    b₀)
      (ke := b₁) (me := a₁) (a := a) hpvb h1.2.1 c0.2 c1.2 c1.1 (by rw [abs_le]; exact hca)
    have c1a := abs_le.1 c1.1
    have hL : ((longitudinal (false, j).1 z : ℤ) : ℝ) = (z.1 : ℝ) := rfl
    have hexc' : walkExcess f.h n w.1 γ =
        forwardExcess f.h n w.1 (copyWalk π (gridRoad g n 0 (true, z.1 - ((S / 2 : ℕ) : ℤ))) w) (b₀
        : ℝ) (b₁ : ℝ) +
          forwardExcess f.h n w.1 (copyWalk π (gridRoad g n 0 (false, j)) w) (a₁ : ℝ) (a : ℝ) :=
          hexc
    refine ⟨a₁, γ, hγ, ?_, ?_⟩
    · have s1 := signedExcess_of_le f.h n w.1
        (copyWalk π (gridRoad g n 0 (true, z.1 - ((S / 2 : ℕ) : ℤ))) w) (show (b₀ : ℝ) ≤ (b₁ : ℝ) by
        exact_mod_cast hk)
      have s2 := signedExcess_of_le f.h n w.1 (copyWalk π (gridRoad g n 0 (false, j)) w)
        (show (a₁ : ℝ) ≤ (a : ℝ) by exact_mod_cast hm)
      rw [hexc', entryTerm_false π S z w (false, j) rfl (gridCrossing_of h0) (gridCrossing_of h1)]
      dsimp only
      linarith [s1, s2]
    · refine wall_bound π w (false, j) S z ?_ ?_ ?_ ?_
      · linarith [c1a.1]
      · linarith [c1a.2]
      · linarith [hx₀.1, hca.1]
      · linarith [hx₀.2, hca.2]
  · -- a `B`-wall on `ξ₁ = j`, entered from the bottom side, an `A`-road on `ξ₂ = z₂ - S/2`
    obtain ⟨a₁, b₁, h1⟩ := hX j (z.2 - ((S / 2 : ℕ) : ℤ))
    have c1 := crossingData_clocks hex h1
    simp only [cast_half_sub] at c1
    have hpva : (copyWalk π (gridRoad g n 0 (false, z.2 - ((S / 2 : ℕ) : ℤ))) w).val.1 a₀ = pv :=
    hpv'.symm
    obtain ⟨hk, hm, γ, hγ, hexc⟩ := entry_piece π w hex S K hKS z (true, j) (hT _) (hT _) hτ (kp :=
    a₀)
      (ke := a₁) (me := b₁) (a := a) hpva h1.2.1.symm c0.1 c1.1 c1.2 (by rw [abs_le]; exact hca)
    have c1b := abs_le.1 c1.2
    have hL : ((longitudinal (true, j).1 z : ℤ) : ℝ) = (z.2 : ℝ) := rfl
    have hexc' : walkExcess f.h n w.1 γ =
        forwardExcess f.h n w.1 (copyWalk π (gridRoad g n 0 (false, z.2 - ((S / 2 : ℕ) : ℤ))) w) (a₀
        : ℝ) (a₁ : ℝ) +
          forwardExcess f.h n w.1 (copyWalk π (gridRoad g n 0 (true, j)) w) (b₁ : ℝ) (a : ℝ) := hexc
    refine ⟨b₁, γ, hγ, ?_, ?_⟩
    · have s1 := signedExcess_of_le f.h n w.1
        (copyWalk π (gridRoad g n 0 (false, z.2 - ((S / 2 : ℕ) : ℤ))) w) (show (a₀ : ℝ) ≤ (a₁ : ℝ)
        by exact_mod_cast hk)
      have s2 := signedExcess_of_le f.h n w.1 (copyWalk π (gridRoad g n 0 (true, j)) w)
        (show (b₁ : ℝ) ≤ (a : ℝ) by exact_mod_cast hm)
      rw [hexc', entryTerm_true π S z w (true, j) rfl (gridCrossing_of h0) (gridCrossing_of h1)]
      dsimp only
      linarith [s1, s2]
    · refine wall_bound π w (true, j) S z ?_ ?_ ?_ ?_
      · linarith [c1b.1]
      · linarith [c1b.2]
      · linarith [hx₀.1, hca.1]
      · linarith [hx₀.2, hca.2]

/-- The exit side of the wall `ℓ`: a walk in the box from the cut `a` of the wall to the northeast
corner `qv`, whose
excess is the exit term minus the gauge at the crossing `e` plus the signed excess on the wall from
  `a` to `e`; and the
corrected cost on the wall between the reference center `y₀` and `e` is at most the wall sum. -/
theorem exit_side (π : RoadPair P g n) (w : World π.U (Bool × ℤ)) (hex : ExactShifts g n)
    (hT : ∀ ℓ : Bool × ℤ, Tracks π w ℓ) (hX : ∀ i j : ℤ, ∃ a b : ℤ, CrossingData π i j w a b)
    (S K : ℕ) (hKS : 3 * K + 10 ≤ S / 2) (z : ℤ × ℤ) (ℓ : Bool × ℤ) (a : ℤ) (y₀ : ℝ)
    (hτ : |(ℓ.2 : ℝ) - (transverse ℓ.1 z : ℝ)| ≤ 3 * (K : ℝ) + 1)
    (hca : |(copyWalk π (gridRoad g n 0 ℓ) w).val.2 a - (longitudinal ℓ.1 z : ℝ)| ≤ 3 * (K : ℝ) + 1)
    (hy₀ : |(copyWalk π (gridRoad g n 0 ℓ) w).val.2 y₀ - (copyWalk π (gridRoad g n 0 ℓ) w).val.2 a|
        ≤ 3)
    {qv : ℤ × ℤ} (hqv : northEastCorner π S z w = some qv) :
    ∃ (e : ℤ) (γ : grid.Walk ((copyWalk π (gridRoad g n 0 ℓ) w).val.1 a) qv),
      (∀ d ∈ γ.darts, d.fst ∈ boxVertices g n S z ∧ d.snd ∈ boxVertices g n S z) ∧
      walkExcess f.h n w.1 γ = exitTerm π S z ℓ w - gaugeAt π (gridRoad g n 0 ℓ) w (e : ℝ) +
          signedExcess f.h n w.1 (copyWalk π (gridRoad g n 0 ℓ) w) (a : ℝ) (e : ℝ) ∧
      |correctedCost π (gridRoad g n 0 ℓ) w y₀ (e : ℝ)| ≤ wallSum π S z ℓ w := by
  have h6 := six_delta_le g
  have hK : (3 * K + 10 : ℝ) ≤ ((S / 2 : ℕ) : ℝ) := by exact_mod_cast hKS
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  obtain ⟨a₀, b₀, h0⟩ := hX (z.1 + ((S / 2 : ℕ) : ℤ)) (z.2 + ((S / 2 : ℕ) : ℤ))
  have hqv' := Option.some.inj (hqv.symm.trans (northEastCorner_eq h0))
  have c0 := crossingData_clocks hex h0
  simp only [cast_half_add] at c0
  rw [abs_le] at hy₀ hca
  obtain ⟨b, j⟩ := ℓ
  cases b
  · -- an `A`-wall on `ξ₂ = j`, left through the right side, a `B`-road on `ξ₁ = z₁ + S/2`
    obtain ⟨a₁, b₁, h1⟩ := hX (z.1 + ((S / 2 : ℕ) : ℤ)) j
    have c1 := crossingData_clocks hex h1
    simp only [cast_half_add] at c1
    have hqvb : (copyWalk π (gridRoad g n 0 (true, z.1 + ((S / 2 : ℕ) : ℤ))) w).val.1 b₀ = qv := by
      rw [hqv', h0.2.1]
    obtain ⟨hm, hk, γ, hγ, hexc⟩ := exit_piece π w hex S K hKS z (false, j) (hT _) (hT _) hτ (a :=
    a)
      (me := a₁) (ke := b₁) (kq := b₀) hqvb h1.2.1.symm c1.1 c1.2 c0.2 (by rw [abs_le]; exact hca)
    have c1a := abs_le.1 c1.1
    have hL : ((longitudinal (false, j).1 z : ℤ) : ℝ) = (z.1 : ℝ) := rfl
    have hexc' : walkExcess f.h n w.1 γ =
        forwardExcess f.h n w.1 (copyWalk π (gridRoad g n 0 (false, j)) w) (a : ℝ) (a₁ : ℝ) +
          forwardExcess f.h n w.1 (copyWalk π (gridRoad g n 0 (true, z.1 + ((S / 2 : ℕ) : ℤ))) w)
          (b₁ : ℝ) (b₀ : ℝ) :=
      hexc
    refine ⟨a₁, γ, hγ, ?_, ?_⟩
    · have s1 := signedExcess_of_le f.h n w.1
        (copyWalk π (gridRoad g n 0 (true, z.1 + ((S / 2 : ℕ) : ℤ))) w) (show (b₁ : ℝ) ≤ (b₀ : ℝ) by
        exact_mod_cast hk)
      have s2 := signedExcess_of_le f.h n w.1 (copyWalk π (gridRoad g n 0 (false, j)) w)
        (show (a : ℝ) ≤ (a₁ : ℝ) by exact_mod_cast hm)
      rw [hexc', exitTerm_false π S z w (false, j) rfl (gridCrossing_of h1) (gridCrossing_of h0)]
      dsimp only
      linarith [s1, s2]
    · refine wall_bound π w (false, j) S z ?_ ?_ ?_ ?_
      · linarith [hy₀.1, hca.1]
      · linarith [hy₀.2, hca.2]
      · linarith [c1a.1]
      · linarith [c1a.2]
  · -- a `B`-wall on `ξ₁ = j`, left through the top side, an `A`-road on `ξ₂ = z₂ + S/2`
    obtain ⟨a₁, b₁, h1⟩ := hX j (z.2 + ((S / 2 : ℕ) : ℤ))
    have c1 := crossingData_clocks hex h1
    simp only [cast_half_add] at c1
    obtain ⟨hm, hk, γ, hγ, hexc⟩ := exit_piece π w hex S K hKS z (true, j) (hT _) (hT _) hτ (a := a)
      (me := b₁) (ke := a₁) (kq := a₀) hqv'.symm h1.2.1 c1.2 c1.1 c0.1 (by rw [abs_le]; exact hca)
    have c1b := abs_le.1 c1.2
    have hL : ((longitudinal (true, j).1 z : ℤ) : ℝ) = (z.2 : ℝ) := rfl
    have hexc' : walkExcess f.h n w.1 γ =
        forwardExcess f.h n w.1 (copyWalk π (gridRoad g n 0 (true, j)) w) (a : ℝ) (b₁ : ℝ) +
          forwardExcess f.h n w.1 (copyWalk π (gridRoad g n 0 (false, z.2 + ((S / 2 : ℕ) : ℤ))) w)
          (a₁ : ℝ) (a₀ : ℝ) :=
      hexc
    refine ⟨b₁, γ, hγ, ?_, ?_⟩
    · have s1 := signedExcess_of_le f.h n w.1
        (copyWalk π (gridRoad g n 0 (false, z.2 + ((S / 2 : ℕ) : ℤ))) w) (show (a₁ : ℝ) ≤ (a₀ : ℝ)
        by exact_mod_cast hk)
      have s2 := signedExcess_of_le f.h n w.1 (copyWalk π (gridRoad g n 0 (true, j)) w)
        (show (a : ℝ) ≤ (b₁ : ℝ) by exact_mod_cast hm)
      rw [hexc', exitTerm_true π S z w (true, j) rfl (gridCrossing_of h1) (gridCrossing_of h0)]
      dsimp only
      linarith [s1, s2]
    · refine wall_bound π w (true, j) S z ?_ ?_ ?_ ?_
      · linarith [hy₀.1, hca.1]
      · linarith [hy₀.2, hca.2]
      · linarith [c1b.1]
      · linarith [c1b.2]

end RouteProof

end AhlbergHoffman.Strict.Improvement.AccountingAux
