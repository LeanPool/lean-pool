/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Block
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.RowPriceSubLinkAuxBasic
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.PrimaryNodeSpecAuxBasic
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CrossingVertexSpecAux
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CutExcessStationaryAuxMeas

/-!
# Assembly of `rowPrice_sub_link`

Source: Part V, Section 9.1 (Part V, (9.1)).

`rowPrice_sub_link_core` is the whole estimate, with the stated inputs as hypotheses:

* `hmp`, the primary completion carries the master law to the grid-world law
(`completionWorld_law`);
* `hnodes`, almost surely both nodes `c_j`, `c_{j+1}` exist (`primaryNode_spec`);
* `hslope`, the expected absolute corrected period cost of a wall is at most `C β`
(`periodSlope_mean`).

The nominal level of the wall at a node is within `6r` of the crossing parameter `-φ`: this is the
defining condition
of the canonical crossing vertex (`level_of_crossingVertex`, from the helper of
`crossingVertex_spec`), the wall origin being exact
on divisible scales (`hex`).

Proof. Almost surely both nodes `c_j`, `c_{j+1}` exist and their nominal levels on the walls are
within `6r` of the
nominal level `-φ` of the crossing, so within `s` of the nominal levels `τ₁`, `τ₂` of the two row
centers
(`rowHeight = (j + 7/16) s`, `(j + 9/16) s`). By the definition of `rowPrice`, whether the link is
finite or not,
`|rowPrice.toReal - link.toReal| ≤ |a| + |c|` for the two corrected intervals `a`, `c` between a
node and the
row center of its wall. By Part V, (4.8) (`correctedCost_abs_le_center`), `|a| ≤ s · (three period
slopes)`. The
period slopes of the walls have mean at most `C β`, the integral is transferred to the grid world by
the
measure-preserving map and the sum of six slopes gives `6 C s`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

attribute [local instance] AhlbergHoffman.Strict.Improvement.worldMeasurableSpace

namespace AhlbergHoffman.Strict.Improvement.RowPriceSubLinkAux

variable {P : Measure Config} [IsProbabilityMeasure P] {μ : PlaneNorm} {f : FlatFace μ}
  {g : RoadGeometry f} {n : ℕ+}

/-- The nominal level of the row center on the wall `W_i` is `y_k - i s - φ`. -/
theorem clock_wallCenter (π : RoadPair P g n) (φ : ℝ) (i k : ℤ) (y : World π.U (Bool × ℤ)) :
    (copyWalk π (wall g n φ i) y).val.2 (wallCenter π φ i k y) =
      rowHeight g k - (i : ℝ) * (g.s : ℝ) - φ :=
  clock_copyCut π (wall g n φ i) y _

/-- The pointwise estimate: on the event that both nodes exist with wall levels within `6r` of `-φ`,
the difference of the
two prices is at most `s` times the six period slopes about the nominal levels of the row centers.
-/
theorem abs_sub_le_slope
    (π : RoadPair P g n) (L : ℕ) (φ : ℝ) (j : ℤ) (upper : Bool) (x : World π.U BlockLabel)
    (hs0 : 0 < (g.s : ℝ)) (hs : (g.s : ℝ) < 1 / 10) {gj wj gj' wj' : ℤ}
    (h1 : primaryNode π L φ j x = some (gj, wj)) (h2 : primaryNode π L φ (j + 1) x = some (gj',
    wj'))
    (hw1 : |(copyWalk π (wall g n φ j) (completionWorld π L .primary x)).val.2 wj - (-φ)| ≤
      6 * ((g.s : ℝ) / 1000))
    (hw2 : |(copyWalk π (wall g n φ (j + 1)) (completionWorld π L .primary x)).val.2 wj' - (-φ)| ≤
      6 * ((g.s : ℝ) / 1000)) :
    |(rowPrice π L φ j upper x).toReal -
        (link π φ j (primaryRow j upper) (completionWorld π L .primary x)).toReal| ≤
      (g.s : ℝ) *
        (slope3 π (wall g n φ j) (completionWorld π L .primary x)
            (rowHeight g (primaryRow j upper) - (j : ℝ) * (g.s : ℝ) - φ) +
          slope3 π (wall g n φ (j + 1)) (completionWorld π L .primary x)
            (rowHeight g (primaryRow j upper) - ((j + 1 : ℤ) : ℝ) * (g.s : ℝ) - φ)) := by
  set y := completionWorld π L .primary x with hy
  have hrow : rowPrice π L φ j upper x =
      ((correctedCost π (wall g n φ j) y (wj : ℝ) (wallCenter π φ j (primaryRow j upper) y) : ℝ) :
          EReal) + link π φ j (primaryRow j upper) y +
        ((correctedCost π (wall g n φ (j + 1)) y
          (wallCenter π φ (j + 1) (primaryRow j upper) y) (wj' : ℝ) : ℝ) : EReal) := by
    simp only [rowPrice, h1, h2, hy]
  rw [hrow]
  refine (abs_toReal_sub_le _ _ _).trans ((abs_add_le _ _).trans ?_)
  obtain ⟨ρ, hρ1, hρ2, hrh⟩ : ∃ ρ : ℝ, 7 / 16 ≤ ρ ∧ ρ ≤ 9 / 16 ∧
      rowHeight g (primaryRow j upper) = ((j : ℝ) + ρ) * (g.s : ℝ) :=
    ⟨if upper then 9 / 16 else 7 / 16, by split_ifs <;> norm_num, by split_ifs <;> norm_num,
      rowHeight_primaryRow g j upper⟩
  have hρs1 := mul_le_mul_of_nonneg_right hρ1 hs0.le
  have hρs2 := mul_le_mul_of_nonneg_right hρ2 hs0.le
  have hlev1 : |(copyWalk π (wall g n φ j) y).val.2 wj -
      (rowHeight g (primaryRow j upper) - (j : ℝ) * (g.s : ℝ) - φ)| ≤ (g.s : ℝ) := by
    rw [abs_le] at hw1 ⊢
    rw [hrh]
    constructor <;> nlinarith [hw1.1, hw1.2]
  have hlev2 : |(copyWalk π (wall g n φ (j + 1)) y).val.2 wj' -
      (rowHeight g (primaryRow j upper) - ((j + 1 : ℤ) : ℝ) * (g.s : ℝ) - φ)| ≤ (g.s : ℝ) := by
    rw [abs_le] at hw2 ⊢
    rw [hrh]
    push_cast
    constructor <;> nlinarith [hw2.1, hw2.2]
  have hc1 := clock_wallCenter π φ j (primaryRow j upper) y
  have hc2 := clock_wallCenter π φ (j + 1) (primaryRow j upper) y
  have e1 := correctedCost_abs_le_center π (wall g n φ j) y (u := (wj : ℝ))
    (u' := wallCenter π φ j (primaryRow j upper) y) (δ := (g.s : ℝ)) (by linarith only [hs])
    (Or.inr hc1) hlev1 (by rw [hc1]; simpa using hs0.le)
  have e2 := correctedCost_abs_le_center π (wall g n φ (j + 1)) y
    (u := wallCenter π φ (j + 1) (primaryRow j upper) y) (u' := (wj' : ℝ)) (δ := (g.s : ℝ))
    (by linarith only [hs]) (Or.inl hc2) (by rw [hc2]; simpa using hs0.le) hlev2
  rw [mul_add]
  linarith only [e1, e2]

/-- A canonical crossing vertex has its second occurrence within `6r` of the crossing parameter on
the second road.
-/
theorem level_of_crossingVertex (π : RoadPair P g n) {Λ : Type} (cA cB : RoadCopy Λ) (o : Plane)
    (x : World π.U Λ) {kA kB : ℤ} (h : crossingVertex π cA cB o x = some (kA, kB)) :
    |(copyWalk π cB x).val.2 kB - copyParameterAt g n cB o| ≤ 6 * ((g.s : ℝ) / 1000) := by
  classical
  have hex : ∃ kA kB : ℤ,
      (copyWalk π cB x).val.1 kB = (copyWalk π cA x).val.1 kA ∧
      |(copyWalk π cA x).val.2 kA - copyParameterAt g n cA o| ≤ 6 * ((g.s : ℝ) / 1000) ∧
      |(copyWalk π cB x).val.2 kB - copyParameterAt g n cB o| ≤ 6 * ((g.s : ℝ) / 1000) := by
    unfold crossingVertex at h
    dsimp only at h
    split_ifs at h with hc
    · obtain ⟨a, ha, b, hb1, hb2⟩ := hc
      exact ⟨a, b, hb1, ha, hb2⟩
  obtain ⟨a, b, h1, -, -, h4⟩ := CrossingVertexSpecAux.canonical_spec π cA cB o x hex
  rw [h1] at h
  have := Option.some.inj h
  have hb : b = kB := (Prod.mk.inj this).2
  rw [← hb]
  exact h4

/-- At the node of the column `j` the nominal level of the wall `W_j` is within `6r` of `-φ`, when
the wall origin
`n (j A + φ B)` is a lattice point. -/
theorem level_of_primaryNode (π : RoadPair P g n) (L : ℕ) (φ : ℝ) (j : ℤ) (x : World π.U BlockLabel)
    (hex : ∀ i : Fin 2, ∃ z : ℤ,
      ((n : ℝ) • ((j : ℝ) • directionA g + φ • directionB g)) i = z)
    {gj wj : ℤ} (h : primaryNode π L φ j x = some (gj, wj)) :
    |(copyWalk π (wall g n φ j) (completionWorld π L .primary x)).val.2 wj - (-φ)| ≤
      6 * ((g.s : ℝ) / 1000) := by
  have hparam : copyParameterAt g n (wall g n φ j) ((j : ℝ) • directionA g) = -φ := by
    have := PrimaryNodeSpecAux.wall_nominal (g := g) (n := n) φ j hex
    rw [← this]
    exact CrossingVertexSpecAux.parameter_nominal _ _
  have := level_of_crossingVertex π (longRoad g n) (wall g n φ j) ((j : ℝ) • directionA g)
    (completionWorld π L .primary x) h
  rwa [hparam] at this

/-- The sum of the absolute values of three period slopes is measurable. -/
theorem measurable_slope3 (π : RoadPair P g n) {Λ : Type} (c : RoadCopy Λ) (τ : ℝ) :
    Measurable (fun y : World π.U Λ => slope3 π c y τ) := by
  unfold slope3
  have hm := fun i : ℤ =>
    continuous_abs.measurable.comp (CutExcessStationaryAux.measurable_periodSlope π c i)
  exact ((hm _).add (hm _)).add (hm _)

/-- If every period slope of a copy has mean at most `B`, then the sum of three of them has mean at
most `3 B`.
-/
theorem lintegral_slope3_le (π : RoadPair P g n) {Λ : Type} (c : RoadCopy Λ) (τ : ℝ) {B : ℝ≥0∞}
    (hB : ∀ i : ℤ, ∫⁻ y, ENNReal.ofReal |periodSlope π c y i| ∂(worldLaw P π.U Λ) ≤ B) :
    ∫⁻ y, ENNReal.ofReal (slope3 π c y τ) ∂(worldLaw P π.U Λ) ≤ 3 * B := by
  have hm : ∀ i : ℤ, Measurable (fun y : World π.U Λ => ENNReal.ofReal |periodSlope π c y i|) :=
    fun i => (continuous_abs.measurable.comp
      (CutExcessStationaryAux.measurable_periodSlope π c i)).ennreal_ofReal
  have heq : ∀ y : World π.U Λ, ENNReal.ofReal (slope3 π c y τ) =
      ENNReal.ofReal |periodSlope π c y (⌊τ⌋ - 1)| + ENNReal.ofReal |periodSlope π c y ⌊τ⌋| +
        ENNReal.ofReal |periodSlope π c y (⌊τ⌋ + 1)| := by
    intro y
    unfold slope3
    rw [ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_add (by positivity) (by positivity)]
  simp_rw [heq]
  have hm12 : Measurable (fun y : World π.U Λ => ENNReal.ofReal |periodSlope π c y (⌊τ⌋ - 1)| +
      ENNReal.ofReal |periodSlope π c y ⌊τ⌋|) := (hm _).add (hm _)
  rw [lintegral_add_left hm12, lintegral_add_left (hm _)]
  calc _ ≤ B + B + B := add_le_add (add_le_add (hB _) (hB _)) (hB _)
    _ = 3 * B := by ring

/-- The whole estimate of `rowPrice_sub_link`, with the stated inputs as hypotheses. -/
theorem rowPrice_sub_link_core
    (π : RoadPair P g n) (L : ℕ) (φ : ℝ) (j : ℤ) (upper : Bool) {C : ℝ}
    (hs0 : 0 < (g.s : ℝ)) (hs : (g.s : ℝ) < 1 / 10) (hβ : 0 < π.value)
    (hmp : MeasurePreserving (completionWorld π L .primary) (worldLaw P π.U BlockLabel)
      (worldLaw P π.U (Bool × ℤ)))
    (hnodes : ∀ᵐ x ∂(worldLaw P π.U BlockLabel), ∃ gj wj gj' wj' : ℤ,
      primaryNode π L φ j x = some (gj, wj) ∧ primaryNode π L φ (j + 1) x = some (gj', wj'))
    (hex : ∀ (j : ℤ) (i : Fin 2), ∃ z : ℤ,
      ((n : ℝ) • ((j : ℝ) • directionA g + φ • directionB g)) i = z)
    (hslope : ∀ (c : RoadCopy (Bool × ℤ)) (i : ℤ),
      ∫⁻ y, ENNReal.ofReal |periodSlope π c y i| ∂(worldLaw P π.U (Bool × ℤ)) ≤
        ENNReal.ofReal (C * π.value)) :
    ∫⁻ x, ENNReal.ofReal
        |(rowPrice π L φ j upper x).toReal / π.value -
          (link π φ j (primaryRow j upper) (completionWorld π L .primary x)).toReal / π.value|
      ∂(worldLaw P π.U BlockLabel) ≤ ENNReal.ofReal (6 * C * (g.s : ℝ)) := by
  set τ₁ : ℝ := rowHeight g (primaryRow j upper) - (j : ℝ) * (g.s : ℝ) - φ with hτ₁
  set τ₂ : ℝ := rowHeight g (primaryRow j upper) - ((j + 1 : ℤ) : ℝ) * (g.s : ℝ) - φ with hτ₂
  set k : ℝ := (g.s : ℝ) / π.value with hk
  have hk0 : 0 ≤ k := by positivity
  set H : World π.U (Bool × ℤ) → ℝ≥0∞ := fun y =>
    ENNReal.ofReal (k * (slope3 π (wall g n φ j) y τ₁ + slope3 π (wall g n φ (j + 1)) y τ₂)) with hH
  have hm₁ := (measurable_slope3 π (wall g n φ j) τ₁).ennreal_ofReal
  have hm₂ := (measurable_slope3 π (wall g n φ (j + 1)) τ₂).ennreal_ofReal
  have hS₁ : ∀ y : World π.U (Bool × ℤ), 0 ≤ slope3 π (wall g n φ j) y τ₁ := fun y => by
    unfold slope3; positivity
  have hS₂ : ∀ y : World π.U (Bool × ℤ), 0 ≤ slope3 π (wall g n φ (j + 1)) y τ₂ := fun y => by
    unfold slope3; positivity
  have hHeq : ∀ y, H y = ENNReal.ofReal k *
      (ENNReal.ofReal (slope3 π (wall g n φ j) y τ₁) + ENNReal.ofReal (slope3 π (wall g n φ (j + 1))
      y τ₂)) := by
    intro y
    simp only [hH]
    rw [ENNReal.ofReal_mul hk0, ENNReal.ofReal_add (hS₁ y) (hS₂ y)]
  have hHm : Measurable H := by
    have : H = fun y => ENNReal.ofReal k *
        (ENNReal.ofReal (slope3 π (wall g n φ j) y τ₁) +
          ENNReal.ofReal (slope3 π (wall g n φ (j + 1)) y τ₂)) := funext hHeq
    rw [this]
    exact (hm₁.add hm₂).const_mul _
  have hae : ∀ᵐ x ∂(worldLaw P π.U BlockLabel),
      ENNReal.ofReal |(rowPrice π L φ j upper x).toReal / π.value -
          (link π φ j (primaryRow j upper) (completionWorld π L .primary x)).toReal / π.value| ≤
        H (completionWorld π L .primary x) := by
    filter_upwards [hnodes] with x hx
    obtain ⟨gj, wj, gj', wj', h1, h2⟩ := hx
    have hl := level_of_primaryNode π L φ j x (hex j) h1
    have hl' := level_of_primaryNode π L φ (j + 1) x (hex (j + 1)) h2
    have key : |(rowPrice π L φ j upper x).toReal -
        (link π φ j (primaryRow j upper) (completionWorld π L .primary x)).toReal| ≤
        (g.s : ℝ) * (slope3 π (wall g n φ j) (completionWorld π L .primary x) τ₁ +
          slope3 π (wall g n φ (j + 1)) (completionWorld π L .primary x) τ₂) :=
      abs_sub_le_slope π L φ j upper x hs0 hs h1 h2 hl hl'
    apply ENNReal.ofReal_le_ofReal
    rw [← sub_div, abs_div, abs_of_pos hβ, div_le_iff₀ hβ]
    refine key.trans (le_of_eq ?_)
    simp only [hk]
    field_simp
  have hB₁ := lintegral_slope3_le π (wall g n φ j) τ₁ (fun i => hslope _ i)
  have hB₂ := lintegral_slope3_le π (wall g n φ (j + 1)) τ₂ (fun i => hslope _ i)
  calc
    (∫⁻ x, ENNReal.ofReal
         |(rowPrice π L φ j upper x).toReal / π.value -
           (link π φ j (primaryRow j upper) (completionWorld π L .primary x)).toReal / π.value|
         ∂(worldLaw P π.U BlockLabel)) ≤
        ∫⁻ x, H (completionWorld π L .primary x) ∂(worldLaw P π.U BlockLabel) :=
      lintegral_mono_ae hae
    _ = ∫⁻ y, H y ∂(worldLaw P π.U (Bool × ℤ)) := hmp.lintegral_comp hHm
    _ = ENNReal.ofReal k *
        (∫⁻ y, ENNReal.ofReal (slope3 π (wall g n φ j) y τ₁) ∂(worldLaw P π.U (Bool × ℤ)) +
          ∫⁻ y, ENNReal.ofReal (slope3 π (wall g n φ (j + 1)) y τ₂) ∂(worldLaw P π.U (Bool × ℤ))) :=
          by
      simp_rw [hHeq]
      have hsum : Measurable (fun y : World π.U (Bool × ℤ) =>
          ENNReal.ofReal (slope3 π (wall g n φ j) y τ₁) +
            ENNReal.ofReal (slope3 π (wall g n φ (j + 1)) y τ₂)) := hm₁.add hm₂
      rw [lintegral_const_mul _ hsum, lintegral_add_left hm₁]
    _ ≤ ENNReal.ofReal k * (3 * ENNReal.ofReal (C * π.value) + 3 * ENNReal.ofReal (C * π.value)) :=
    by
      gcongr
    _ = ENNReal.ofReal (6 * C * (g.s : ℝ)) := by
      have : (3 : ℝ≥0∞) * ENNReal.ofReal (C * π.value) + 3 * ENNReal.ofReal (C * π.value) =
          ENNReal.ofReal (6 * (C * π.value)) := by
        rw [ENNReal.ofReal_mul (p := 6) (by norm_num)]
        simp only [ENNReal.ofReal_ofNat]
        ring
      rw [this, ← ENNReal.ofReal_mul hk0]
      congr 1
      simp only [hk]
      field_simp

end AhlbergHoffman.Strict.Improvement.RowPriceSubLinkAux
