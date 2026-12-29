/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.AccountingAuxDefs
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.GridJourneyLocalAux
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.WindowQuantitiesLocalAux
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.ExteriorProjectionAuxBasic

/-!
# Helpers for `entryExit_local`: the roads of the entry and exit terms miss the observation region

Source: Part V, Section 7.2. The entry and exit terms read the grid roads on the sides `ξ₂ = z₂ ±
S/2` and
`ξ₁ = z₁ ± S/2` of the box, and one transverse road each (the road of the label). Every window of
these roads that is
used (the tubes of radius `11` and the gauge windows of radius `40`) is at `(A, B)` distance more
than `S/2 - 20`
from the cell `z`, hence misses the observation region `observationRegion g n rObs z` as soon as
`S/2 ≥ rObs + 70`.

* `coord_nominal_A_long`, `coord_nominal_B_long`, `coord_nominal_A_trans`, `coord_nominal_B_trans`:
the `(A, B)`
  coordinates of the nominal point of a copy.
* `shift_coord_A`, `shift_coord_B`: the rounded origins of the grid roads are within `8/3` of the
exact ones.
* `copyTube_subset_compl`, `gaugeWindow_subset_compl`: a tube or a gauge window whose nominal line
stays far from `z` in
  one coordinate misses the observation region.
* `geomA_fixed`, `geomB_fixed`, `geomB_long`, `geomA_long`: the four kinds of windows used by the
terms.
* `gridCrossing_spec`: the clocks of the canonical crossing occurrences.
-/

@[expose] public section

open MeasureTheory Set
open AhlbergHoffman.Strict.Improvement.CommonPointExistsAux (coord_sub coord_smul coord_A coord_B
  abCoord_le)
open AhlbergHoffman.Strict.Improvement.CopyWindowLocal
open AhlbergHoffman.Strict.Improvement.GridJourneyLocalAux
open AhlbergHoffman.Strict.Improvement.CrossingTripLocal

namespace AhlbergHoffman.Strict.Improvement.AccountingAux.EntryLocal

variable {P : Measure Config} [IsProbabilityMeasure P] {μ : PlaneNorm} {f : FlatFace μ} {g :
  RoadGeometry f}
  {n : ℕ+} {Λ : Type}

theorem cellCoord_zero (z : ℤ × ℤ) : cellCoord z 0 = (z.1 : ℝ) := by simp [cellCoord]

theorem cellCoord_one (z : ℤ × ℤ) : cellCoord z 1 = (z.2 : ℝ) := by simp [cellCoord]

/-- The `(A, B)` coordinates of a nominal point of a copy. -/
theorem coord_copyNominal (g : RoadGeometry f) (n : ℕ+) (c : RoadCopy Λ) (t : ℝ) (k : Fin 2) :
    abCoord g (copyNominal g n c t) k =
      abCoord g ((1 / (n : ℝ)) • toPlane c.shift) k + t * (cond c.isB ![0, 1] ![1, 0]) k := by
  unfold copyNominal
  rw [ExteriorProjectionAux.coord_add, coord_smul g t (copyDirection g c),
    ExteriorProjectionAux.coord_copyDirection]

/-- Along an `A`-copy, the `ξ₁` coordinate of the nominal point at level `t` is that of `o` plus `t`
minus the nominal
parameter of `o`. -/
theorem coord_nominal_A_long (c : RoadCopy Λ) (hc : c.isB = false) (o : Plane) (t : ℝ) :
    abCoord g (copyNominal g n c t) 0 = abCoord g o 0 + (t - copyParameterAt g n c o) := by
  have h1 := coord_copyNominal g n c t 0
  have h2 : copyParameterAt g n c o = abCoord g o 0 - abCoord g ((1 / (n : ℝ)) • toPlane c.shift) 0
  := by
    unfold copyParameterAt
    simp only [hc, Bool.cond_false]
    rw [coord_sub]
  rw [h2]
  simp only [hc, Bool.cond_false, Matrix.cons_val_zero] at h1
  linarith

/-- Along a `B`-copy, the `ξ₂` coordinate of the nominal point at level `t` is that of `o` plus `t`
minus the nominal
parameter of `o`. -/
theorem coord_nominal_B_long (c : RoadCopy Λ) (hc : c.isB = true) (o : Plane) (t : ℝ) :
    abCoord g (copyNominal g n c t) 1 = abCoord g o 1 + (t - copyParameterAt g n c o) := by
  have h1 := coord_copyNominal g n c t 1
  have h2 : copyParameterAt g n c o = abCoord g o 1 - abCoord g ((1 / (n : ℝ)) • toPlane c.shift) 1
  := by
    unfold copyParameterAt
    simp only [hc, Bool.cond_true]
    rw [coord_sub]
  rw [h2]
  simp only [hc, Bool.cond_true, Matrix.cons_val_one, Matrix.cons_val_zero] at h1
  linarith

/-- The `ξ₂` coordinate is constant along an `A`-copy. -/
theorem coord_nominal_A_trans (c : RoadCopy Λ) (hc : c.isB = false) (t : ℝ) :
    abCoord g (copyNominal g n c t) 1 = abCoord g ((1 / (n : ℝ)) • toPlane c.shift) 1 := by
  rw [coord_copyNominal]
  simp [hc]

/-- The `ξ₁` coordinate is constant along a `B`-copy. -/
theorem coord_nominal_B_trans (c : RoadCopy Λ) (hc : c.isB = true) (t : ℝ) :
    abCoord g (copyNominal g n c t) 0 = abCoord g ((1 / (n : ℝ)) • toPlane c.shift) 0 := by
  rw [coord_copyNominal]
  simp [hc]

/-- The rounded origin of the `A`-grid-road on `ξ₂ = j` has `ξ₂` coordinate within `8/3` of `j`. -/
theorem shift_coord_A (hn : latticeConstant g ≤ n) (j : ℤ) :
    |abCoord g ((1 / (n : ℝ)) • toPlane (gridRoad g n 0 (false, j)).shift) 1 - j| ≤ 8 / 3 := by
  have hc : gridRoad g n 0 (false, j) =
      ⟨false, latticeFloor ((n : ℝ) • ((j : ℝ) • directionB g)), (false, j)⟩ := by
    simp [gridRoad]
  rw [hc]
  have hr := frame_rounding_le g n hn ((j : ℝ) • directionB g)
  have h1 := abCoord_le g ((1 / (n : ℝ)) • toPlane (latticeFloor ((n : ℝ) • ((j : ℝ) • directionB
  g))) -
    (j : ℝ) • directionB g) 1
  have h2 : 4 / 3 * ‖g.frame ((1 / (n : ℝ)) • toPlane (latticeFloor ((n : ℝ) • ((j : ℝ) • directionB
  g))) -
      (j : ℝ) • directionB g)‖ ≤ 8 / 3 := by linarith
  have h3 := h1.trans h2
  rw [coord_sub, coord_smul g (j : ℝ) (directionB g), coord_B] at h3
  simpa using h3

/-- The rounded origin of the `B`-grid-road on `ξ₁ = i` has `ξ₁` coordinate within `8/3` of `i`. -/
theorem shift_coord_B (hn : latticeConstant g ≤ n) (i : ℤ) :
    |abCoord g ((1 / (n : ℝ)) • toPlane (gridRoad g n 0 (true, i)).shift) 0 - i| ≤ 8 / 3 := by
  have hc : gridRoad g n 0 (true, i) =
      ⟨true, latticeFloor ((n : ℝ) • ((i : ℝ) • directionA g + (0 : ℝ) • directionB g)), (true, i)⟩
      := by
    simp [gridRoad]
  rw [hc]
  have hr := frame_rounding_le g n hn ((i : ℝ) • directionA g + (0 : ℝ) • directionB g)
  have h1 := abCoord_le g ((1 / (n : ℝ)) •
    toPlane (latticeFloor ((n : ℝ) • ((i : ℝ) • directionA g + (0 : ℝ) • directionB g))) -
    ((i : ℝ) • directionA g + (0 : ℝ) • directionB g)) 0
  have h2 : 4 / 3 * ‖g.frame ((1 / (n : ℝ)) •
      toPlane (latticeFloor ((n : ℝ) • ((i : ℝ) • directionA g + (0 : ℝ) • directionB g))) -
      ((i : ℝ) • directionA g + (0 : ℝ) • directionB g))‖ ≤ 8 / 3 := by linarith
  have h3 := h1.trans h2
  rw [coord_sub, ExteriorProjectionAux.coord_add, coord_smul g (i : ℝ) (directionA g),
    coord_smul g (0 : ℝ) (directionB g), coord_A, coord_B] at h3
  simpa using h3

/-- A tube whose nominal line stays far from `z` in one coordinate misses the observation region. -/
theorem copyTube_subset_compl (c : RoadCopy Λ) (z : ℤ × ℤ) (rObs : ℕ) (k : Fin 2) (lo hi : ℝ)
    (hk : ∀ t ∈ Icc lo hi, (rObs : ℝ) + 60 < |abCoord g (copyNominal g n c t) k - cellCoord z k|) :
    copyTube g n c lo hi ⊆ (observationRegion g n rObs z)ᶜ := by
  rintro y ⟨t, ht, hy⟩ hyI
  have h1 := abCoord_le g ((1 / (n : ℝ)) • y - copyNominal g n c t) k
  have h2 := hyI k
  have h3 : abCoord g ((1 / (n : ℝ)) • y - copyNominal g n c t) k =
      abCoord g ((1 / (n : ℝ)) • y) k - abCoord g (copyNominal g n c t) k := coord_sub _ _ _ _
  have h4 := hk t ht
  have h5 : |abCoord g ((1 / (n : ℝ)) • y) k - abCoord g (copyNominal g n c t) k| ≤ 44 / 3 := by
    rw [← h3]
    linarith
  have h6 := abs_le.mp h5
  obtain ⟨h7, h8⟩ := h2
  rcases lt_abs.mp h4 with h9 | h9
  · linarith
  · linarith

/-- A gauge window whose nominal point is far from `z` in one coordinate misses the observation
region.
-/
theorem gaugeWindow_subset_compl (c : RoadCopy Λ) (z : ℤ × ℤ) (rObs : ℕ) (k : Fin 2) (i : ℤ)
    (hk : (rObs : ℝ) + 60 < |abCoord g (copyNominal g n c (i : ℝ)) k - cellCoord z k|) :
    gaugeWindow g n c i ⊆ (observationRegion g n rObs z)ᶜ := by
  intro y hy hyI
  have h1 : |abCoord g ((1 / (n : ℝ)) • y - copyNominal g n c (i : ℝ)) k| ≤ 40 := by
    have := norm_le_pi_norm (abCoord g ((1 / (n : ℝ)) • y - copyNominal g n c (i : ℝ))) k
    rw [Real.norm_eq_abs] at this
    exact this.trans hy
  rw [coord_sub] at h1
  have h2 := hyI k
  have h6 := abs_le.mp h1
  obtain ⟨h7, h8⟩ := h2
  rcases lt_abs.mp hk with h9 | h9
  · linarith
  · linarith

/-- The `ξ₂` coordinate of the crossing point `i A + j B`. -/
theorem coord_crossing_one (g : RoadGeometry f) (i j : ℤ) :
    abCoord g ((i : ℝ) • directionA g + (j : ℝ) • directionB g) 1 = j := by
  rw [ExteriorProjectionAux.coord_add, coord_smul g (i : ℝ) (directionA g), coord_smul g (j : ℝ)
  (directionB g),
    coord_A, coord_B]
  simp

/-- The `ξ₁` coordinate of the crossing point `i A + j B`. -/
theorem coord_crossing_zero (g : RoadGeometry f) (i j : ℤ) :
    abCoord g ((i : ℝ) • directionA g + (j : ℝ) • directionB g) 0 = i := by
  rw [ExteriorProjectionAux.coord_add, coord_smul g (i : ℝ) (directionA g), coord_smul g (j : ℝ)
  (directionB g),
    coord_A, coord_B]
  simp

/-- The tube of the `A`-road on `ξ₂ = jF` over any window misses the observation region when `jF` is
at distance at
least `h ≥ rObs + 70` from `z₂`. -/
theorem geomA_fixed (hn : latticeConstant g ≤ n) (z : ℤ × ℤ) (rObs : ℕ) (h : ℝ) (hh : (rObs : ℝ) +
70 ≤ h)
    (jF : ℤ) (hjF : h ≤ |(jF : ℝ) - z.2|) (A B : ℝ) :
    copyTube g n (gridRoad g n 0 (false, jF)) A B ⊆ (observationRegion g n rObs z)ᶜ := by
  refine copyTube_subset_compl _ z rObs 1 A B fun t _ => ?_
  rw [coord_nominal_A_trans _ (by simp [gridRoad]) t, cellCoord_one]
  have h1 := abs_le.mp (shift_coord_A (g := g) hn jF)
  rcases le_abs'.mp hjF with h2 | h2
  · refine lt_abs.mpr (Or.inr ?_)
    linarith
  · refine lt_abs.mpr (Or.inl ?_)
    linarith

/-- The tube of the `B`-road on `ξ₁ = iF` over any window misses the observation region when `iF` is
at distance at
least `h ≥ rObs + 70` from `z₁`. -/
theorem geomB_fixed (hn : latticeConstant g ≤ n) (z : ℤ × ℤ) (rObs : ℕ) (h : ℝ) (hh : (rObs : ℝ) +
70 ≤ h)
    (iF : ℤ) (hiF : h ≤ |(iF : ℝ) - z.1|) (A B : ℝ) :
    copyTube g n (gridRoad g n 0 (true, iF)) A B ⊆ (observationRegion g n rObs z)ᶜ := by
  refine copyTube_subset_compl _ z rObs 0 A B fun t _ => ?_
  rw [coord_nominal_B_trans _ (by simp [gridRoad]) t, cellCoord_zero]
  have h1 := abs_le.mp (shift_coord_B (g := g) hn iF)
  rcases le_abs'.mp hiF with h2 | h2
  · refine lt_abs.mpr (Or.inr ?_)
    linarith
  · refine lt_abs.mpr (Or.inl ?_)
    linarith

/-- The `B`-road `i` near its crossing with the `A`-road on `ξ₂ = jF`: tube and gauge windows miss
the observation
region when `jF` is far from `z₂`. -/
theorem geomB_long (z : ℤ × ℤ) (rObs : ℕ) (h : ℝ) (hh : (rObs : ℝ) + 70 ≤ h)
    (i jF : ℤ) (hjF : h ≤ |(jF : ℝ) - z.2|) :
    copyTube g n (gridRoad g n 0 (true, i)) (tB g n i jF - 1 - 1) (tB g n i jF + 1 + 1 + 1) ⊆
      (observationRegion g n rObs z)ᶜ ∧
    ∀ i' : ℤ, ⌊tB g n i jF - 1⌋ ≤ i' → i' ≤ ⌊tB g n i jF + 1⌋ + 1 →
      gaugeWindow g n (gridRoad g n 0 (true, i)) i' ⊆ (observationRegion g n rObs z)ᶜ := by
  have key : ∀ t : ℝ, |t - tB g n i jF| ≤ 3 →
      (rObs : ℝ) + 60 < |abCoord g (copyNominal g n (gridRoad g n 0 (true, i)) t) 1 - cellCoord z 1|
      := by
    intro t ht
    rw [coord_nominal_B_long _ (by simp [gridRoad]) ((i : ℝ) • directionA g + (jF : ℝ) • directionB
    g) t,
      coord_crossing_one, cellCoord_one]
    have h1 := abs_le.mp ht
    have h3 : copyParameterAt g n (gridRoad g n 0 (true, i))
        ((i : ℝ) • directionA g + (jF : ℝ) • directionB g) = tB g n i jF := rfl
    rw [h3]
    rcases le_abs'.mp hjF with h2 | h2
    · refine lt_abs.mpr (Or.inr ?_)
      linarith
    · refine lt_abs.mpr (Or.inl ?_)
      linarith
  refine ⟨copyTube_subset_compl _ z rObs 1 _ _ fun t ht => key t ?_, fun i' hi1 hi2 => ?_⟩
  · rw [abs_le]
    constructor <;> linarith [ht.1, ht.2]
  · refine gaugeWindow_subset_compl _ z rObs 1 i' (key _ ?_)
    have h1 := Int.sub_one_lt_floor (tB g n i jF - 1)
    have h2 := Int.floor_le (tB g n i jF + 1)
    have h3 : (⌊tB g n i jF - 1⌋ : ℝ) ≤ i' := by exact_mod_cast hi1
    have h4 : (i' : ℝ) ≤ ⌊tB g n i jF + 1⌋ + 1 := by exact_mod_cast hi2
    rw [abs_le]
    constructor <;> linarith

/-- The `A`-road `j` near its crossing with the `B`-road on `ξ₁ = iF`: tube and gauge windows miss
the observation
region when `iF` is far from `z₁`. -/
theorem geomA_long (z : ℤ × ℤ) (rObs : ℕ) (h : ℝ) (hh : (rObs : ℝ) + 70 ≤ h)
    (j iF : ℤ) (hiF : h ≤ |(iF : ℝ) - z.1|) :
    copyTube g n (gridRoad g n 0 (false, j)) (tA g n j iF - 1 - 1) (tA g n j iF + 1 + 1 + 1) ⊆
      (observationRegion g n rObs z)ᶜ ∧
    ∀ i' : ℤ, ⌊tA g n j iF - 1⌋ ≤ i' → i' ≤ ⌊tA g n j iF + 1⌋ + 1 →
      gaugeWindow g n (gridRoad g n 0 (false, j)) i' ⊆ (observationRegion g n rObs z)ᶜ := by
  have key : ∀ t : ℝ, |t - tA g n j iF| ≤ 3 →
      (rObs : ℝ) + 60 < |abCoord g (copyNominal g n (gridRoad g n 0 (false, j)) t) 0 - cellCoord z
      0| := by
    intro t ht
    rw [coord_nominal_A_long _ (by simp [gridRoad]) ((iF : ℝ) • directionA g + (j : ℝ) • directionB
    g) t,
      coord_crossing_zero, cellCoord_zero]
    have h1 := abs_le.mp ht
    have h3 : copyParameterAt g n (gridRoad g n 0 (false, j))
        ((iF : ℝ) • directionA g + (j : ℝ) • directionB g) = tA g n j iF := rfl
    rw [h3]
    rcases le_abs'.mp hiF with h2 | h2
    · refine lt_abs.mpr (Or.inr ?_)
      linarith
    · refine lt_abs.mpr (Or.inl ?_)
      linarith
  refine ⟨copyTube_subset_compl _ z rObs 0 _ _ fun t ht => key t ?_, fun i' hi1 hi2 => ?_⟩
  · rw [abs_le]
    constructor <;> linarith [ht.1, ht.2]
  · refine gaugeWindow_subset_compl _ z rObs 0 i' (key _ ?_)
    have h1 := Int.sub_one_lt_floor (tA g n j iF - 1)
    have h2 := Int.floor_le (tA g n j iF + 1)
    have h3 : (⌊tA g n j iF - 1⌋ : ℝ) ≤ i' := by exact_mod_cast hi1
    have h4 : (i' : ℝ) ≤ ⌊tA g n j iF + 1⌋ + 1 := by exact_mod_cast hi2
    rw [abs_le]
    constructor <;> linarith

/-- The clocks of the occurrences of the canonical crossing are within `6r` of the crossing
parameters.
-/
theorem gridCrossing_spec (π : RoadPair P g n) {i j : ℤ} {k : ℤ × ℤ} {y : World π.U (Bool × ℤ)}
    (hk : gridCrossing π i j y = some k) :
    |(copyWalk π (gridRoad g n 0 (false, j)) y).val.2 k.1 - tA g n j i| ≤ 6 * ((g.s : ℝ) / 1000) ∧
      |(copyWalk π (gridRoad g n 0 (true, i)) y).val.2 k.2 - tB g n i j| ≤ 6 * ((g.s : ℝ) / 1000) :=
      by
  obtain ⟨a, b⟩ := k
  exact crossingIdx_spec (r := (g.s : ℝ) / 1000) hk

end AhlbergHoffman.Strict.Improvement.AccountingAux.EntryLocal
