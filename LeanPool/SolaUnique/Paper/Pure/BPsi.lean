/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Paper.Prelim.Charts
public import LeanPool.SolaUnique.Library.Geometry.Reflection.Even
public import Mathlib.MeasureTheory.VectorMeasure.Operations
public import Mathlib.MeasureTheory.VectorMeasure.SetIntegral
public import Mathlib.MeasureTheory.VectorMeasure.Variation.SignedMeasure
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Folds across a boundary chart (`eq:BPsi`)

Subsection "Boundary charts and folding": let `(𝒰, Ψ)` be a boundary
chart as in `(eq:charts)` and `J := DΨ`; let `O ⊂ 𝒰 ∩ Ω̄` be relatively open in `Ω̄`. The folded
patch is `O_Ψ := Ψ⁻¹(O) ∪ R(Ψ⁻¹(O)) ⊂ 𝒬`, and the folds are

* for a function `w` on `O`: `w_Ψ(y) := w(Ψ(y))` if `y ∈ O_Ψ`, `y_n ≥ 0`, and
  `w_Ψ(y) := w(Ψ(Ry))` if `y ∈ O_Ψ`, `y_n < 0`;
* for a finite signed measure `α` on `Ω̄`: `α_Ψ := (Ψ⁻¹)_#(α⌞O) + R_#(Ψ⁻¹)_#(α⌞O)`;
* for a vector field `B : Ω × ℝⁿ → ℝⁿ`: `B_Ψ(y, z) := |det J(y)| J(y)⁻¹ B(Ψ(y), J(y)^{-T} z)` if
  `y ∈ 𝒬⁺`, and `B_Ψ(y, z) := R B_Ψ(Ry, Rz)` if `y ∈ 𝒬⁻` (`eq:BPsi`).

The dimension is `n = k + 1`, `𝒬 = (-1,1)ⁿ` is `openBox`, and `R` is `reflectLast`, as in
`eq_charts`. A boundary chart is `IsBoundaryChart`, the clause of `eq_charts` for one chart: an
`OpenPartialHomeomorph` with source `𝒬` and target `𝒰`, bi-Lipschitz (`LipPair`), with the three
images of `(eq:charts)`. `IsFoldPatch` adds the conditions on `O`. `J(y)` is the matrix of
`fderiv ℝ Ψ y`, as in `jacobian_inverse_ae`; `J(y)⁻¹` is the matrix inverse, and `J` is invertible
for a.e. `y ∈ 𝒬` (`jacobian_inverse_ae`). `Ψ⁻¹(O)` is `Ψ.symm '' O`, equal to the preimage of `O` in
`𝒬` since `O ⊆ 𝒰`.

The folds are ambient functions: `w_Ψ` is `0` off `O_Ψ`, and `B_Ψ(y, ·)` is `0` on the face
`y_n = 0` (a null set, where the source does not define it); values of `B_Ψ` for `y ∉ 𝒬` play no
part. The measure `α` is a `SignedMeasure` on `↥(closure Ω)` and `α_Ψ` a `SignedMeasure` on `ℝⁿ`
carried by `O_Ψ`. The push-forward `(Ψ⁻¹)_#(α⌞O)` is taken along the map equal to `Ψ⁻¹` on `O`
and to `0` elsewhere in `Ω̄`; it agrees with `Ψ⁻¹` where `α⌞O` lives, and it is measurable, being
continuous on the relatively open set `O ⊆ 𝒰` and constant off it, so the push-forward is not
Lean's default value `0` for non-measurable maps. The identities `(eq:fold-meas)` and the openness
of `O_Ψ` are separate facts; the reflection symmetry `R(O_Ψ) = O_Ψ` is
`foldedPatch_reflect`.
-/

@[expose] public section

open MeasureTheory

namespace PLaplace.Paper

/-- `eq:charts`, one chart: `(𝒰, Ψ)` is a boundary chart of `Ω`, a
bi-Lipschitz homeomorphism `Ψ : 𝒬 → 𝒰` with `Ψ(𝒬⁺) = 𝒰 ∩ Ω`, `Ψ(𝒬⁰) = 𝒰 ∩ ∂Ω`,
`Ψ(𝒬⁻) = 𝒰 \ Ω̄`. -/
def IsBoundaryChart {k : ℕ} (Ω : TopologicalSpace.Opens (Fin (k + 1) → ℝ))
    (Ψ : OpenPartialHomeomorph (Fin (k + 1) → ℝ) (Fin (k + 1) → ℝ)) : Prop :=
  let Q : Set (Fin (k + 1) → ℝ) := openBox (n := k + 1) (fun _ => -1) (fun _ => 1)
  let Qplus := Q ∩ {y | 0 < y (Fin.last k)}
  let Qzero := Q ∩ {y | y (Fin.last k) = 0}
  let Qminus := Q ∩ {y | y (Fin.last k) < 0}
  Ψ.source = Q ∧
    (∃ L₁ L₂ : NNReal, LipPair Ψ L₁ L₂) ∧
    ⇑Ψ '' Qplus = Ψ.target ∩ Ω ∧
    ⇑Ψ '' Qzero = Ψ.target ∩ frontier (Ω : Set (Fin (k + 1) → ℝ)) ∧
    ⇑Ψ '' Qminus = Ψ.target \ closure (Ω : Set (Fin (k + 1) → ℝ))

/-- `eq:BPsi`: `(𝒰, Ψ)` is a boundary chart and `O ⊂ 𝒰 ∩ Ω̄` is relatively
open in `Ω̄`. -/
def IsFoldPatch {k : ℕ} (Ω : TopologicalSpace.Opens (Fin (k + 1) → ℝ))
    (Ψ : OpenPartialHomeomorph (Fin (k + 1) → ℝ) (Fin (k + 1) → ℝ))
    (O : Set (Fin (k + 1) → ℝ)) : Prop :=
  IsBoundaryChart Ω Ψ ∧ O ⊆ Ψ.target ∩ closure (Ω : Set (Fin (k + 1) → ℝ)) ∧
    ∃ W : Set (Fin (k + 1) → ℝ), IsOpen W ∧ O = W ∩ closure (Ω : Set (Fin (k + 1) → ℝ))

/-- `eq:BPsi`: the Jacobian matrix `J(y) = DΨ(y)`, with entries
`J(y)ᵢⱼ = ∂ⱼΨᵢ(y)`. -/
noncomputable def chartJacobian {k : ℕ}
    (Ψ : OpenPartialHomeomorph (Fin (k + 1) → ℝ) (Fin (k + 1) → ℝ)) (y : Fin (k + 1) → ℝ) :
    Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
  Matrix.of fun i j => fderiv ℝ Ψ y (Pi.single j 1) i

/-- `eq:BPsi`: the folded patch `O_Ψ = Ψ⁻¹(O) ∪ R(Ψ⁻¹(O))`. -/
def foldedPatch {k : ℕ} (Ω : TopologicalSpace.Opens (Fin (k + 1) → ℝ))
    (Ψ : OpenPartialHomeomorph (Fin (k + 1) → ℝ) (Fin (k + 1) → ℝ))
    (O : Set (Fin (k + 1) → ℝ)) (_hO : IsFoldPatch Ω Ψ O) : Set (Fin (k + 1) → ℝ) :=
  Ψ.symm '' O ∪ reflectLast '' (Ψ.symm '' O)

open Classical in
/-- `eq:BPsi`: the fold of a function `w` on `O`:
`w_Ψ(y) = w(Ψ(y))` for `y ∈ O_Ψ`, `y_n ≥ 0`, and `w_Ψ(y) = w(Ψ(Ry))` for `y ∈ O_Ψ`, `y_n < 0`. -/
noncomputable def foldFunction {k : ℕ} (Ω : TopologicalSpace.Opens (Fin (k + 1) → ℝ))
    (Ψ : OpenPartialHomeomorph (Fin (k + 1) → ℝ) (Fin (k + 1) → ℝ))
    (O : Set (Fin (k + 1) → ℝ)) (hO : IsFoldPatch Ω Ψ O) (w : (Fin (k + 1) → ℝ) → ℝ) :
    (Fin (k + 1) → ℝ) → ℝ :=
  fun y =>
    if y ∈ foldedPatch Ω Ψ O hO then
      (if 0 ≤ y (Fin.last k) then w (Ψ y) else w (Ψ (reflectLast y)))
    else 0

open Classical in
/-- `eq:BPsi`: the fold of a finite signed measure `α` on `Ω̄`,
`α_Ψ = (Ψ⁻¹)_#(α⌞O) + R_#(Ψ⁻¹)_#(α⌞O)`. -/
noncomputable def foldMeasure {k : ℕ} (Ω : TopologicalSpace.Opens (Fin (k + 1) → ℝ))
    (Ψ : OpenPartialHomeomorph (Fin (k + 1) → ℝ) (Fin (k + 1) → ℝ))
    (O : Set (Fin (k + 1) → ℝ)) (_hO : IsFoldPatch Ω Ψ O)
    (α : SignedMeasure ↥(closure (Ω : Set (Fin (k + 1) → ℝ)))) :
    SignedMeasure (Fin (k + 1) → ℝ) :=
  let β : SignedMeasure (Fin (k + 1) → ℝ) :=
    (α.restrict (Subtype.val ⁻¹' O)).map
      (fun x : ↥(closure (Ω : Set (Fin (k + 1) → ℝ))) =>
        if (x : Fin (k + 1) → ℝ) ∈ O then Ψ.symm x else 0)
  β + β.map reflectLast

/-- `eq:BPsi`: the fold of a vector field `B`,
`B_Ψ(y, z) = |det J(y)| J(y)⁻¹ B(Ψ(y), J(y)^{-T} z)` for `y ∈ 𝒬⁺` and
`B_Ψ(y, z) = R B_Ψ(Ry, Rz)` for `y ∈ 𝒬⁻`. -/
noncomputable def foldField {k : ℕ} (Ω : TopologicalSpace.Opens (Fin (k + 1) → ℝ))
    (Ψ : OpenPartialHomeomorph (Fin (k + 1) → ℝ) (Fin (k + 1) → ℝ)) (_hΨ : IsBoundaryChart Ω Ψ)
    (B : (Fin (k + 1) → ℝ) → (Fin (k + 1) → ℝ) → (Fin (k + 1) → ℝ)) :
    (Fin (k + 1) → ℝ) → (Fin (k + 1) → ℝ) → (Fin (k + 1) → ℝ) :=
  let upper : (Fin (k + 1) → ℝ) → (Fin (k + 1) → ℝ) → (Fin (k + 1) → ℝ) := fun y z =>
    |(chartJacobian Ψ y).det| •
      (chartJacobian Ψ y)⁻¹.mulVec (B (Ψ y) ((Matrix.transpose (chartJacobian Ψ y)⁻¹).mulVec z))
  fun y z =>
    if 0 < y (Fin.last k) then upper y z
    else if y (Fin.last k) < 0 then reflectLast (upper (reflectLast y) (reflectLast z))
    else 0

/-- `eq:BPsi`: the folded patch is symmetric with respect to `R`. -/
theorem foldedPatch_reflect {k : ℕ} (Ω : TopologicalSpace.Opens (Fin (k + 1) → ℝ))
    (Ψ : OpenPartialHomeomorph (Fin (k + 1) → ℝ) (Fin (k + 1) → ℝ))
    (O : Set (Fin (k + 1) → ℝ)) (hO : IsFoldPatch Ω Ψ O) :
    reflectLast '' foldedPatch Ω Ψ O hO = foldedPatch Ω Ψ O hO := by
  unfold foldedPatch
  rw [Set.image_union, Set.image_image reflectLast reflectLast]
  simp only [X4_reflectLast_reflectLast, Set.image_id']
  exact Set.union_comm _ _

section FoldFacts

variable {k : ℕ} {Ω : TopologicalSpace.Opens (Fin (k + 1) → ℝ)}
  {Ψ : OpenPartialHomeomorph (Fin (k + 1) → ℝ) (Fin (k + 1) → ℝ)}
  {O : Set (Fin (k + 1) → ℝ)}

private theorem chart_mem_closure_iff (hΨ : IsBoundaryChart Ω Ψ)
    {y : Fin (k + 1) → ℝ} (hy : y ∈ Ψ.source) :
    Ψ y ∈ closure (Ω : Set (Fin (k + 1) → ℝ)) ↔ 0 ≤ y (Fin.last k) := by
  obtain ⟨hQ, _, hplus, hzero, hminus⟩ := hΨ
  rw [hQ] at hy
  constructor
  · intro h
    by_contra! hneg
    have himage : Ψ y ∈ Ψ.target \ closure (Ω : Set (Fin (k + 1) → ℝ)) := by
      rw [← hminus]
      exact ⟨y, ⟨hy, hneg⟩, rfl⟩
    exact himage.2 h
  · intro h
    rcases h.eq_or_lt with hzero' | hpos
    · have himage : Ψ y ∈ Ψ.target ∩ frontier (Ω : Set (Fin (k + 1) → ℝ)) := by
        rw [← hzero]
        exact ⟨y, ⟨hy, hzero'.symm⟩, rfl⟩
      exact frontier_subset_closure himage.2
    · have himage : Ψ y ∈ Ψ.target ∩ (Ω : Set (Fin (k + 1) → ℝ)) := by
        rw [← hplus]
        exact ⟨y, ⟨hy, hpos⟩, rfl⟩
      exact subset_closure himage.2

private theorem chart_inv_nonneg (hO : IsFoldPatch Ω Ψ O)
    {y : Fin (k + 1) → ℝ} (hy : y ∈ Ψ.symm '' O) : 0 ≤ y (Fin.last k) := by
  obtain ⟨x, hx, rfl⟩ := hy
  have ht := (hO.2.1 hx).1
  apply (chart_mem_closure_iff hO.1 (Ψ.map_target ht)).1
  rw [Ψ.right_inv ht]
  exact (hO.2.1 hx).2

private noncomputable def foldUpper (y : Fin (k + 1) → ℝ) : Fin (k + 1) → ℝ :=
  if 0 ≤ y (Fin.last k) then y else reflectLast y

private theorem continuous_foldUpper :
    Continuous (foldUpper : (Fin (k + 1) → ℝ) → (Fin (k + 1) → ℝ)) :=
  continuous_id.if_le X4_continuous_reflectLast continuous_const (continuous_apply _)
    fun _ h => (X4_reflectLast_of_last_eq_zero h.symm).symm

private theorem foldUpper_nonneg (y : Fin (k + 1) → ℝ) :
    0 ≤ foldUpper y (Fin.last k) := by
  unfold foldUpper
  split_ifs with h
  · exact h
  · rw [X4_reflectLast_last]
    linarith

private theorem foldUpper_reflect (y : Fin (k + 1) → ℝ) :
    foldUpper (reflectLast y) = foldUpper y := by
  rcases lt_trichotomy (y (Fin.last k)) 0 with h | h | h
  · simp [foldUpper, h.not_ge, X4_reflectLast_last, neg_nonneg.mpr h.le]
  · rw [X4_reflectLast_of_last_eq_zero h]
  · simp [foldUpper, h.le, X4_reflectLast_last, (neg_neg_of_pos h).not_ge,
      X4_reflectLast_reflectLast]

private theorem mem_foldedPatch_iff (hO : IsFoldPatch Ω Ψ O)
    (y : Fin (k + 1) → ℝ) :
    y ∈ foldedPatch Ω Ψ O hO ↔ foldUpper y ∈ Ψ.symm '' O := by
  unfold foldedPatch
  constructor
  · rintro (hy | ⟨z, hz, rfl⟩)
    · simpa only [foldUpper, ite_eq_left (chart_inv_nonneg hO hy)] using hy
    · rw [foldUpper_reflect, foldUpper, ite_eq_left (chart_inv_nonneg hO hz)]
      exact hz
  · unfold foldUpper
    split_ifs with h
    · exact Or.inl
    · intro hy
      exact Or.inr ⟨reflectLast y, hy, X4_reflectLast_reflectLast y⟩

/-- The patch obtained by reflecting the relatively open patch across the chart face is open. -/
theorem foldedPatch_isOpen (Ω : TopologicalSpace.Opens (Fin (k + 1) → ℝ))
    (Ψ : OpenPartialHomeomorph (Fin (k + 1) → ℝ) (Fin (k + 1) → ℝ))
    (O : Set (Fin (k + 1) → ℝ)) (hO : IsFoldPatch Ω Ψ O) :
    IsOpen (foldedPatch Ω Ψ O hO) := by
  obtain ⟨W, hW, hOW⟩ := hO.2.2
  have hpre : foldedPatch Ω Ψ O hO = foldUpper ⁻¹' (Ψ.source ∩ ⇑Ψ ⁻¹' W) := by
    ext y
    rw [mem_foldedPatch_iff hO, Ψ.symm_image_eq_source_inter_preimage
      (fun _ hx => (hO.2.1 hx).1), hOW]
    constructor
    · exact fun h => ⟨h.1, h.2.1⟩
    · intro h
      exact ⟨h.1, h.2, (chart_mem_closure_iff hO.1 h.1).2 (foldUpper_nonneg y)⟩
  rw [hpre]
  exact (Ψ.isOpen_inter_preimage hW).preimage continuous_foldUpper

private theorem foldPatch_measurableSet (hO : IsFoldPatch Ω Ψ O) : MeasurableSet O := by
  obtain ⟨W, hW, rfl⟩ := hO.2.2
  exact hW.measurableSet.inter isClosed_closure.measurableSet

-- This is the map in the definition of the folded signed measure.
open Classical in
private noncomputable def foldInverse (Ω : TopologicalSpace.Opens (Fin (k + 1) → ℝ))
    (Ψ : OpenPartialHomeomorph (Fin (k + 1) → ℝ) (Fin (k + 1) → ℝ))
    (O : Set (Fin (k + 1) → ℝ)) (x : ↥(closure (Ω : Set (Fin (k + 1) → ℝ)))) :
    Fin (k + 1) → ℝ :=
  if (x : Fin (k + 1) → ℝ) ∈ O then Ψ.symm x else 0

private theorem measurable_foldInverse (hO : IsFoldPatch Ω Ψ O) :
    Measurable (foldInverse Ω Ψ O) := by
  classical
  let A : Set ↥(closure (Ω : Set (Fin (k + 1) → ℝ))) := Subtype.val ⁻¹' O
  have hA : MeasurableSet A := measurable_subtypeVal (foldPatch_measurableSet hO)
  have hcont : Continuous fun x : A => Ψ.symm (x.val : Fin (k + 1) → ℝ) :=
    Ψ.continuousOn_symm.comp_continuous
      (continuous_subtypeVal.comp continuous_subtypeVal) fun x => (hO.2.1 x.property).1
  apply measurable_of_restrict_of_restrict_compl hA
  · convert hcont.measurable using 1
    funext x
    exact ite_eq_left x.property
  · have heq : (Aᶜ : Set ↥(closure (Ω : Set (Fin (k + 1) → ℝ)))).domRestrict
        (foldInverse Ω Ψ O) = fun _ => 0 := by
      funext x
      exact ite_eq_right x.property
    rw [heq]
    exact measurable_const

private theorem measurable_indicator_of_domRestrict {X : Type*} [MeasurableSpace X]
    {S : Set X} {f : X → ℝ} (hS : MeasurableSet S) (hf : Measurable (S.domRestrict f)) :
    Measurable (S.indicator f) := by
  apply measurable_of_restrict_of_restrict_compl hS
  · convert hf using 1
    funext x
    exact Set.indicator_of_mem x.property _
  · convert (measurable_const : Measurable fun _ : (Sᶜ : Set X) => (0 : ℝ)) using 1
    funext x
    exact Set.indicator_of_notMem x.property _

private theorem norm_indicator_le_of_bound {X : Type*} {S : Set X} {f : X → ℝ} {C : ℝ}
    (hC : ∀ x ∈ S, ‖f x‖ ≤ C) (x : X) : ‖S.indicator f x‖ ≤ max C 0 := by
  by_cases hx : x ∈ S
  · rw [Set.indicator_of_mem hx]
    exact (hC x hx).trans (le_max_left _ _)
  · rw [Set.indicator_of_notMem hx, norm_zero]
    exact le_max_right _ _

private theorem signed_integrable_of_bound {X : Type*} [MeasurableSpace X]
    (μ : SignedMeasure X) {f : X → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ x, ‖f x‖ ≤ C) :
    μ.Integrable f := by
  have : IsFiniteMeasure μ.variation := SignedMeasure.totalVariation_eq_variation μ ▸
      inferInstanceAs
    (IsFiniteMeasure μ.totalVariation)
  exact (integrable_const C).mono' hf.aestronglyMeasurable (Filter.Eventually.of_forall hC)

/-- The second identity in `eq:fold-meas` for a bounded Borel function on the folded patch. -/
theorem foldMeasure_integral (Ω : TopologicalSpace.Opens (Fin (k + 1) → ℝ))
    (Ψ : OpenPartialHomeomorph (Fin (k + 1) → ℝ) (Fin (k + 1) → ℝ))
    (O : Set (Fin (k + 1) → ℝ)) (hO : IsFoldPatch Ω Ψ O)
    (α : SignedMeasure ↥(closure (Ω : Set (Fin (k + 1) → ℝ)))) (Φ : (Fin (k + 1) → ℝ) → ℝ)
    (hΦ : Measurable ((foldedPatch Ω Ψ O hO).domRestrict Φ))
    (hΦb : ∃ C : ℝ, ∀ y ∈ foldedPatch Ω Ψ O hO, ‖Φ y‖ ≤ C) :
    (foldMeasure Ω Ψ O hO α).IntegrableOn Φ (foldedPatch Ω Ψ O hO) ∧
    α.IntegrableOn (fun x => Φ (Ψ.symm x) + Φ (reflectLast (Ψ.symm x))) (Subtype.val ⁻¹' O) ∧
    (∫ᵛ y in foldedPatch Ω Ψ O hO, Φ y ∂<•(foldMeasure Ω Ψ O hO α)) =
      ∫ᵛ x in Subtype.val ⁻¹' O, Φ (Ψ.symm x) + Φ (reflectLast (Ψ.symm x)) ∂<•α := by
  let S := foldedPatch Ω Ψ O hO
  let A : Set ↥(closure (Ω : Set (Fin (k + 1) → ℝ))) := Subtype.val ⁻¹' O
  let γ := α.restrict A
  let g := foldInverse Ω Ψ O
  let β := γ.map g
  let f := S.indicator Φ
  have hS : MeasurableSet S := (foldedPatch_isOpen Ω Ψ O hO).measurableSet
  have hA : MeasurableSet A := measurable_subtypeVal (foldPatch_measurableSet hO)
  have hg : Measurable g := measurable_foldInverse hO
  have hR : Measurable (reflectLast : (Fin (k + 1) → ℝ) → (Fin (k + 1) → ℝ)) :=
    X4_continuous_reflectLast.measurable
  have hf : Measurable f := measurable_indicator_of_domRestrict hS hΦ
  obtain ⟨C, hC⟩ := hΦb
  have hfb (y) : ‖f y‖ ≤ max C 0 := norm_indicator_le_of_bound hC y
  have h₁ : γ.Integrable (f ∘ g) :=
    signed_integrable_of_bound γ (hf.comp hg) fun x => hfb (g x)
  have h₂ : γ.Integrable ((f ∘ reflectLast) ∘ g) :=
    signed_integrable_of_bound γ ((hf.comp hR).comp hg) fun x => hfb (reflectLast (g x))
  have heq : Set.EqOn (fun x => f (g x) + f (reflectLast (g x)))
      (fun x => Φ (Ψ.symm x) + Φ (reflectLast (Ψ.symm x))) A := by
    intro x hx
    have hgx : g x = Ψ.symm x := ite_eq_left hx
    have hy : Ψ.symm x ∈ S := Or.inl (Set.mem_image_of_mem _ hx)
    have hRy : reflectLast (Ψ.symm x) ∈ S := by
      change reflectLast (Ψ.symm x) ∈ foldedPatch Ω Ψ O hO
      rw [← foldedPatch_reflect Ω Ψ O hO]
      exact Set.mem_image_of_mem reflectLast hy
    simp only [hgx, f, Set.indicator_of_mem hy, Set.indicator_of_mem hRy]
  refine ⟨(VectorMeasure.integrable_indicator_iff hS).1 ?_, ?_, ?_⟩
  · change (β + β.map reflectLast).Integrable f
    exact (signed_integrable_of_bound β hf hfb).add_vectorMeasure
      (signed_integrable_of_bound (β.map reflectLast) hf hfb)
  · change γ.Integrable _
    apply (h₁.add h₂).congr
    have hmem : ∀ᵐ x ∂γ.variation, x ∈ A := by
      change ∀ᵐ x ∂(α.restrict A).variation, x ∈ A
      rw [VectorMeasure.variation_restrict hA]
      exact ae_restrict_mem hA
    exact hmem.mono fun _ hx => heq hx
  · rw [← VectorMeasure.integral_indicator hS]
    change (∫ᵛ y, f y ∂<•(β + β.map reflectLast)) = _
    rw [VectorMeasure.integral_add_vectorMeasure
        (signed_integrable_of_bound β hf hfb) (signed_integrable_of_bound (β.map reflectLast) hf
            hfb),
      VectorMeasure.integral_map hR hf.aestronglyMeasurable
        (signed_integrable_of_bound β (hf.comp hR) fun y => hfb (reflectLast y))]
    change (∫ᵛ y, f y ∂<•(γ.map g)) + (∫ᵛ y, (f ∘ reflectLast) y ∂<•(γ.map g)) = _
    rw [VectorMeasure.integral_map hg hf.aestronglyMeasurable h₁,
      VectorMeasure.integral_map hg (hf.comp hR).aestronglyMeasurable h₂]
    exact (VectorMeasure.integral_fun_add (B := (ContinuousLinearMap.lsmul ℝ ℝ).flip) h₁
        h₂).symm.trans
      (VectorMeasure.setIntegral_congr_fun heq)

/-- The first identity in `eq:fold-meas` for the even fold of a bounded Borel function on `O`. -/
theorem foldMeasure_integral_fold (Ω : TopologicalSpace.Opens (Fin (k + 1) → ℝ))
    (Ψ : OpenPartialHomeomorph (Fin (k + 1) → ℝ) (Fin (k + 1) → ℝ))
    (O : Set (Fin (k + 1) → ℝ)) (hO : IsFoldPatch Ω Ψ O)
    (α : SignedMeasure ↥(closure (Ω : Set (Fin (k + 1) → ℝ)))) (φ : (Fin (k + 1) → ℝ) → ℝ)
    (hφ : Measurable (O.domRestrict φ)) (hφb : ∃ C : ℝ, ∀ x ∈ O, ‖φ x‖ ≤ C) :
    (foldMeasure Ω Ψ O hO α).IntegrableOn (foldFunction Ω Ψ O hO φ) (foldedPatch Ω Ψ O hO) ∧
    α.IntegrableOn (fun x => φ x) (Subtype.val ⁻¹' O) ∧
    (∫ᵛ y in foldedPatch Ω Ψ O hO, foldFunction Ω Ψ O hO φ y ∂<•(foldMeasure Ω Ψ O hO α)) =
      2 * ∫ᵛ x in Subtype.val ⁻¹' O, φ x ∂<•α := by
  let S := foldedPatch Ω Ψ O hO
  let F := foldFunction Ω Ψ O hO φ
  have hFO {y : Fin (k + 1) → ℝ} (hy : y ∈ S) : Ψ (foldUpper y) ∈ O := by
    obtain ⟨x, hx, heq⟩ := (mem_foldedPatch_iff hO y).1 hy
    rw [← heq, Ψ.right_inv (hO.2.1 hx).1]
    exact hx
  have hF {y : Fin (k + 1) → ℝ} (hy : y ∈ S) : F y = φ (Ψ (foldUpper y)) := by
    rw [show F y = foldFunction Ω Ψ O hO φ y from rfl, foldFunction, ite_eq_left hy]
    unfold foldUpper
    split_ifs <;> rfl
  have hmap : Continuous (fun y : S => (⟨Ψ (foldUpper y), hFO y.property⟩ : O)) := by
    apply Continuous.subtype_mk
    refine Ψ.continuousOn.comp_continuous (continuous_foldUpper.comp continuous_subtypeVal) ?_
    intro y
    obtain ⟨x, hx, heq⟩ := (mem_foldedPatch_iff hO y).1 y.property
    rw [← heq]
    exact Ψ.map_target (hO.2.1 hx).1
  have hm : Measurable (S.domRestrict F) := by
    convert hφ.comp hmap.measurable using 1
    funext y
    exact hF y.property
  obtain ⟨C, hC⟩ := hφb
  obtain ⟨hL, _, hEq⟩ :=
    foldMeasure_integral Ω Ψ O hO α F hm ⟨C, fun y hy => hF hy ▸ hC _ (hFO hy)⟩
  have hA : MeasurableSet (Subtype.val ⁻¹' O : Set ↥(closure (Ω : Set (Fin (k + 1) → ℝ)))) :=
    measurable_subtypeVal (foldPatch_measurableSet hO)
  have hi : α.IntegrableOn (fun x => φ x) (Subtype.val ⁻¹' O) := by
    have hm' : Measurable ((Subtype.val ⁻¹' O).domRestrict
        (fun x : ↥(closure (Ω : Set (Fin (k + 1) → ℝ))) => φ x)) :=
      hφ.comp ((measurable_subtypeVal.comp measurable_subtypeVal).subtype_mk (h :=
          fun x => x.property))
    exact (VectorMeasure.integrable_indicator_iff hA).1
      (signed_integrable_of_bound α (measurable_indicator_of_domRestrict hA hm')
        (norm_indicator_le_of_bound fun x hx => hC x hx))
  refine ⟨hL, hi, hEq.trans ?_⟩
  calc
    _ = ∫ᵛ x in Subtype.val ⁻¹' O, φ x + φ x ∂<•α := by
      apply VectorMeasure.setIntegral_congr_fun
      intro x hx
      have hy : Ψ.symm x ∈ S := Or.inl (Set.mem_image_of_mem _ hx)
      have hRy : reflectLast (Ψ.symm x) ∈ S := by
        change reflectLast (Ψ.symm x) ∈ foldedPatch Ω Ψ O hO
        rw [← foldedPatch_reflect Ω Ψ O hO]
        exact Set.mem_image_of_mem reflectLast hy
      have hupper : foldUpper (Ψ.symm x) = Ψ.symm x :=
        ite_eq_left (chart_inv_nonneg hO (Set.mem_image_of_mem _ hx))
      simp only [hF hy, hF hRy, foldUpper_reflect, hupper, Ψ.right_inv (hO.2.1 hx).1]
    _ = 2 * ∫ᵛ x in Subtype.val ⁻¹' O, φ x ∂<•α := by
      rw [VectorMeasure.integral_fun_add hi hi, two_mul]

/-- On a Borel subset of the face of the patch, each push-forward contributes the same mass. -/
theorem foldMeasure_face (Ω : TopologicalSpace.Opens (Fin (k + 1) → ℝ))
    (Ψ : OpenPartialHomeomorph (Fin (k + 1) → ℝ) (Fin (k + 1) → ℝ))
    (O : Set (Fin (k + 1) → ℝ)) (hO : IsFoldPatch Ω Ψ O)
    (α : SignedMeasure ↥(closure (Ω : Set (Fin (k + 1) → ℝ))))
    (E : Set (Fin (k + 1) → ℝ)) (hE : MeasurableSet E)
    (hface : E ⊆ (Ψ.symm '' O) ∩ {y | y (Fin.last k) = 0}) :
    foldMeasure Ω Ψ O hO α E = 2 * α (Subtype.val ⁻¹' (⇑Ψ '' E)) := by
  let A : Set ↥(closure (Ω : Set (Fin (k + 1) → ℝ))) := Subtype.val ⁻¹' O
  let g := foldInverse Ω Ψ O
  let β := (α.restrict A).map g
  have hA : MeasurableSet A := measurable_subtypeVal (foldPatch_measurableSet hO)
  have hg : Measurable g := measurable_foldInverse hO
  have hR : Measurable (reflectLast : (Fin (k + 1) → ℝ) → (Fin (k + 1) → ℝ)) :=
    X4_continuous_reflectLast.measurable
  have hRE : reflectLast ⁻¹' E = E := by
    ext y
    constructor
    · intro hy
      change reflectLast y ∈ E at hy
      have heq := X4_reflectLast_of_last_eq_zero (hface hy).2
      rw [X4_reflectLast_reflectLast] at heq
      rwa [heq]
    · intro hy
      change reflectLast y ∈ E
      rwa [X4_reflectLast_of_last_eq_zero (hface hy).2]
  have hpre : g ⁻¹' E ∩ A = Subtype.val ⁻¹' (⇑Ψ '' E) := by
    ext x
    constructor
    · rintro ⟨hx, hxO⟩
      have hgx : g x = Ψ.symm x := ite_eq_left hxO
      exact ⟨g x, hx, by rw [hgx, Ψ.right_inv (hO.2.1 hxO).1]⟩
    · rintro ⟨y, hy, heq⟩
      obtain ⟨z, hz, rfl⟩ := (hface hy).1
      rw [Ψ.right_inv (hO.2.1 hz).1] at heq
      have hxO : x ∈ A := by
        change (x : Fin (k + 1) → ℝ) ∈ O
        rwa [← heq]
      have hgx : g x = Ψ.symm x := ite_eq_left hxO
      exact ⟨by simpa only [Set.mem_preimage, hgx, ← heq] using hy, hxO⟩
  change (β + β.map reflectLast) E = _
  rw [add_apply, VectorMeasure.map_apply β hR hE, hRE,
    VectorMeasure.map_apply _ hg hE, VectorMeasure.restrict_apply _ hA (hg hE), hpre, two_mul]

end FoldFacts

end PLaplace.Paper

end
