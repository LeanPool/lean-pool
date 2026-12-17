/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Adapted from openai/math, revision 0a7d702ba75db81ba09de7600adeefcd637588c1.
-- Modified for Lean Pool and the Lean 4.36 module system.

module

public import LeanPool.OrdinaryChowla.Progressions.Linear.ChosenBasisGeometryBounds
public import LeanPool.OrdinaryChowla.Progressions.Estimates.NativeOptionOriginalOrbit
public import LeanPool.OrdinaryChowla.Progressions.Nilpotent.NiltestVerticalBounds

/-! # Adapted Models and Observables on the Original Factor -/

@[expose] public section
namespace OAI

section

namespace Erdos3.RationalFilteredNilmanifold

open Module
open scoped TensorProduct NNReal

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}

/-- Adapted rational basis and grid controlling the lattice in both directions. -/
structure AdaptedModelData (D : RationalFilteredNilmanifold L s d) where
  /-- Basis indexed by the dimension of the rational algebra. -/
  basis : Basis (Fin (finrank ℚ L)) ℚ L
  /-- Filtration degree assigned to each adapted basis vector. -/
  weight : Fin (finrank ℚ L) → ℕ
  layers : ∀ j, D.filtration.layer j = Submodule.span ℚ (basis '' {i | j ≤ weight i})
  /-- Positive grid parameter bounding the lattice coordinates. -/
  grid : ℕ
  grid_pos : 0 < grid
  inner : scaledIntegerGrid grid ⊆ bchSubgroupCoordinates basis D.lattice
  outer : bchSubgroupCoordinates basis D.lattice ⊆ denominatorGrid grid

namespace AdaptedModelData

variable {D : RationalFilteredNilmanifold L s d}

/-- Rational filtered model assembled from the adapted basis and lattice bounds. -/
noncomputable def model (F : D.AdaptedModelData) : RationalFilteredNilmanifold L s (finrank ℚ L) :=
  D.filtration.ofAdaptedBasis F.basis F.weight F.layers D.lattice F.grid F.grid_pos F.inner F.outer

theorem model_layers (F : D.AdaptedModelData) (j : ℕ) :
    F.model.filtration.layer j = Submodule.span ℚ (F.model.basis '' {i | j ≤ F.weight i}) :=
      F.layers j

variable [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]

theorem original_dist_le (F : D.AdaptedModelData) (H : ℕ)
    (hH : ∀ i j, RationalHeightLE (D.basis.repr (F.basis i) j) H) (x y : D.Space) :
    @dist D.Space D.metricSpace.toDist x y ≤
      coordinateLipschitzBound d (finrank ℚ L) H * @dist F.model.Space F.model.metricSpace.toDist
        x y := by
  have hreal (j i) : |(D.basis.baseChange ℝ).repr ((F.basis.baseChange ℝ) i) j| ≤ (H : ℝ≥0) := by
    rw [Basis.baseChange_apply, Basis.baseChange_repr_tmul]
    simpa only [Rat.smul_def, mul_one, NNReal.coe_natCast] using (hH i j).abs_real_le
  have h := NilpotentLieBCHGroup.basisQuotientDist_change_le
    (F.basis.baseChange ℝ) (D.basis.baseChange ℝ) D.realLattice
    D.realLattice_closed_discrete.1 H hreal x y
  simp only [Fintype.card_fin] at h
  convert h using 1 <;> rfl

end AdaptedModelData

theorem exists_adapted_model_data (D : RationalFilteredNilmanifold L s d)
    {p : ℝ} (hp : 0 ≤ p) (hD : D.GeometryComplexityLE p) :
    ∃ F : D.AdaptedModelData, F.model.GeometryComplexityLE ((p + 3) ^ 11) ∧
      ∀ i j, rationalLogHeight (D.basis.repr (F.basis i) j) ≤ p + 1 := by
  obtain ⟨b, w, N, _, _, hlayers, hb, _, hc, hN, hNp, hin, hout⟩ :=
    D.exists_controlled_adapted_basis hp hD
  let F : D.AdaptedModelData := ⟨b, w, hlayers, N, hN, hin, hout⟩
  have hp1 : 1 ≤ p + 3 := by linarith
  have hpow : p ≤ (p + 3) ^ 11 := by
    calc
      p ≤ p + 3 := by linarith
      _ = (p + 3) ^ 1 := (pow_one _).symm
      _ ≤ (p + 3) ^ 11 := pow_le_pow_right₀ hp1 (by decide)
  have hdim : (finrank ℚ L : ℝ) ≤ (p + 3) ^ 11 := by
    simpa only [finrank_eq_card_basis D.basis, Fintype.card_fin] using hD.1.trans hpow
  refine ⟨F, ?_, hb⟩
  exact D.filtration.ofAdaptedBasis_geometry b w hlayers D.lattice N hN hin hout
    (by positivity) hdim
    (hNp.trans (Real.exp_le_exp.mpr (pow_le_pow_right₀ hp1 (by decide : 9 ≤ 11)))) hc

end Erdos3.RationalFilteredNilmanifold

end

section

namespace Erdos3.RationalFilteredNilmanifold

open Module

theorem exists_prescribed_adapted_model {L : Type*} [LieRing L] [LieAlgebra ℚ L]
    {s d n : ℕ} (D : RationalFilteredNilmanifold L s d)
    (b : Basis (Fin n) ℚ L) (ω : Fin n → ℕ)
    (hF : ∀ k, D.filtration.layer k = Submodule.span ℚ (b '' {i | k ≤ ω i}))
    {p : ℝ} (hp : 0 ≤ p) (hD : D.GeometryComplexityLE p)
    (hb : ∀ i j, rationalLogHeight (D.basis.repr (b i) j) ≤ p + 1) :
    ∃ (M : ℕ) (hM : 0 < M)
      (hin : scaledIntegerGrid M ⊆ bchSubgroupCoordinates b D.lattice)
      (hout : bchSubgroupCoordinates b D.lattice ⊆ denominatorGrid M),
      (D.filtration.ofAdaptedBasis b ω hF D.lattice M hM hin hout).GeometryComplexityLE
        ((p + 4) ^ 11) := by
  obtain ⟨hdim, _hinverse, hstructure⟩ := D.basis_geometry_of_forward_height b hp hD hb
  let H := ⌈Real.exp (p + 1)⌉₊
  have hH : 1 ≤ H := one_le_ceil_exp (p + 1)
  have hHp : (H : ℝ) ≤ Real.exp (p + 2) := by
    simpa only [show p + 1 + 1 = p + 2 by ring] using
      ceil_exp_le_exp_add_one (by linarith : 0 ≤ p + 1)
  have hentries : ∀ i j, RationalHeightLE (D.basis.repr (b i) j) H :=
    fun i j => rationalHeightLE_ceil_exp (hb i j)
  have hd : (Fintype.card (Fin d) : ℝ) ≤ p + 2 := by
    simpa only [Fintype.card_fin] using hD.1.trans (show p ≤ p + 2 by linarith)
  obtain ⟨M, hM, hMp, hin, hout⟩ := exists_basis_change_grid_exp_bound D.basis b D.lattice
    hH D.grid_pos hentries D.inner_grid D.outer_grid (by linarith : 0 ≤ p + 2) hd
    (hdim.trans (by linarith)) hHp (hD.2.1.trans (Real.exp_le_exp.mpr (by linarith)))
  have hbase : 1 ≤ p + 4 := by linarith
  have hpbig : p ≤ (p + 4) ^ 11 := by
    apply (show p ≤ p + 4 by linarith).trans
    simpa only [pow_one] using pow_le_pow_right₀ hbase (by decide : 1 ≤ 11)
  have hgrid : (M : ℝ) ≤ Real.exp ((p + 4) ^ 11) := by
    have hsmall : (M : ℝ) ≤ Real.exp ((p + 4) ^ 9) := by
      simpa only [show p + 2 + 2 = p + 4 by ring] using hMp
    exact hsmall.trans (Real.exp_le_exp.mpr (pow_le_pow_right₀ hbase (by decide : 9 ≤ 11)))
  refine ⟨M, hM, hin, hout, ?_⟩
  exact D.filtration.ofAdaptedBasis_geometry b ω hF D.lattice M hM hin hout
    (by positivity) (by simpa only [Fintype.card_fin] using hdim.trans hpbig) hgrid hstructure

end Erdos3.RationalFilteredNilmanifold

end

section

namespace Erdos3.RationalFilteredNilmanifold

open Module

variable {L M : Type*} [LieRing L] [LieAlgebra ℚ L]
  [LieRing M] [LieAlgebra ℚ M] {s t d e f : ℕ}

/-- Adapted models and height estimates for a map between filtered geometries. -/
structure AdaptedMapGeometryData (D : RationalFilteredNilmanifold L s d)
    (E : RationalFilteredNilmanifold M t e) (φ : L →ₗ⁅ℚ⁆ M) (p q : ℝ) where
  /-- Choice of adapted coordinates on the domain. -/
  source : D.AdaptedModelData
  /-- Choice of adapted coordinates on the codomain. -/
  target : E.AdaptedModelData
  budget_nonneg : 0 ≤ q
  forward_budget : p + 1 ≤ q
  source_dimension : (finrank ℚ L : ℝ) ≤ p
  target_dimension : (finrank ℚ M : ℝ) ≤ p
  source_geometry : source.model.GeometryComplexityLE q
  target_geometry : target.model.GeometryComplexityLE q
  source_forward : ∀ i j, rationalLogHeight (D.basis.repr (source.basis i) j) ≤ p + 1
  target_forward : ∀ i j, rationalLogHeight (E.basis.repr (target.basis i) j) ≤ p + 1
  source_inverse : ∀ i j, rationalLogHeight (source.basis.repr (D.basis i) j) ≤ q
  target_inverse : ∀ i j, rationalLogHeight (target.basis.repr (E.basis i) j) ≤ q
  source_structure : ∀ i j k,
    rationalLogHeight (source.basis.repr ⁅source.basis i, source.basis j⁆ k) ≤ q
  target_structure : ∀ i j k,
    rationalLogHeight (target.basis.repr ⁅target.basis i, target.basis j⁆ k) ≤ q
  /-- Common rational height bound for the matrix entries of the map. -/
  entriesHeight : ℕ
  entriesHeight_pos : 0 < entriesHeight
  entries_bound : (entriesHeight : ℝ) ≤ Real.exp q
  entries : ∀ i j,
    RationalHeightLE (target.basis.repr (φ (source.basis j)) i) entriesHeight
  entries_logHeight : ∀ i j,
    rationalLogHeight (target.basis.repr (φ (source.basis j)) i) ≤ q

/-- Adapted target and marking map estimates with the source basis held fixed. -/
structure FixedSourceAdaptedMarkGeometryData
    (D : RationalFilteredNilmanifold L s d)
    (Fmark : RationalFilteredNilmanifold M t f)
    (source : D.AdaptedModelData) (φ : L →ₗ⁅ℚ⁆ M) (p q : ℝ) where
  /-- Adapted data for the marked target. -/
  target : Fmark.AdaptedModelData
  target_geometry : target.model.GeometryComplexityLE q
  target_dimension : (finrank ℚ M : ℝ) ≤ p
  target_forward : ∀ i j,
    rationalLogHeight (Fmark.basis.repr (target.basis i) j) ≤ p + 1
  target_inverse : ∀ i j,
    rationalLogHeight (target.basis.repr (Fmark.basis i) j) ≤ q
  target_structure : ∀ i j k,
    rationalLogHeight (target.basis.repr ⁅target.basis i, target.basis j⁆ k) ≤ q
  /-- Rational height bound for the marking matrix in the fixed source basis. -/
  entriesHeight : ℕ
  entriesHeight_pos : 0 < entriesHeight
  entries_bound : (entriesHeight : ℝ) ≤ Real.exp q
  entries : ∀ i j,
    RationalHeightLE (target.basis.repr (φ (source.basis j)) i) entriesHeight
  entries_logHeight : ∀ i j,
    rationalLogHeight (target.basis.repr (φ (source.basis j)) i) ≤ q

end Erdos3.RationalFilteredNilmanifold

end

section

universe u v

namespace Erdos3.RationalFilteredNilmanifold

open Module
open scoped TensorProduct NNReal

variable {ι : Type v} [Fintype ι] {L₀ : Type u} {L : ι → Type u}
    [LieRing L₀] [∀ i, LieRing (L i)] [LieAlgebra ℚ L₀] [∀ i, LieAlgebra ℚ (L i)]
    {s d₀ : ℕ} {d : ι → ℕ}
    (D₀ : RationalFilteredNilmanifold L₀ s d₀)
    (D : ∀ i, RationalFilteredNilmanifold (L i) s (d i))
    {P : Type*} (observable : P → D₀.Space → ℂ)

theorem optionOriginalObservable_unit_interval
    (hunit : ∀ a y, (observable a y).im = 0 ∧
      0 ≤ (observable a y).re ∧ (observable a y).re ≤ 1) :
    ∀ a y, (optionOriginalObservable D₀ D observable a y).im = 0 ∧
      0 ≤ (optionOriginalObservable D₀ D observable a y).re ∧
      (optionOriginalObservable D₀ D observable a y).re ≤ 1 := by
  intro a y
  exact hunit a (optionOriginalSpaceProjection D₀ D y)

theorem optionOriginalObservable_member_net (sites : Set P) {n : ℕ}
    (centers : Fin n → {a : P // a ∈ sites}) (η : ℝ)
    (hnet : ∀ a ∈ sites, ∃ i, ∀ y,
      ‖observable a y - observable (centers i).val y‖ ≤ η) :
    ∀ a ∈ sites, ∃ i, ∀ y,
      ‖optionOriginalObservable D₀ D observable a y -
        optionOriginalObservable D₀ D observable (centers i).val y‖ ≤ η := by
  intro a ha
  obtain ⟨i, hi⟩ := hnet a ha
  exact ⟨i, fun y => hi (optionOriginalSpaceProjection D₀ D y)⟩

theorem optionOriginalObservable_member_nets (sites : Set P) (entropy : ℝ → ℝ)
    (hnets : ∀ η : ℝ, 0 < η → η ≤ 1 → ∃ n : ℕ,
      (n : ℝ) ≤ entropy η ∧ ∃ centers : Fin n → {a : P // a ∈ sites},
        ∀ a ∈ sites, ∃ i, ∀ y,
          ‖observable a y - observable (centers i).val y‖ ≤ η) :
    ∀ η : ℝ, 0 < η → η ≤ 1 → ∃ n : ℕ,
      (n : ℝ) ≤ entropy η ∧ ∃ centers : Fin n → {a : P // a ∈ sites},
        ∀ a ∈ sites, ∃ i, ∀ y,
          ‖optionOriginalObservable D₀ D observable a y -
            optionOriginalObservable D₀ D observable (centers i).val y‖ ≤ η := by
  intro η hη hη1
  obtain ⟨n, hn, centers, hnet⟩ := hnets η hη hη1
  exact ⟨n, hn, centers,
    optionOriginalObservable_member_net D₀ D observable sites centers η hnet⟩

theorem optionOriginalObservable_adapted_unit_interval
    (adapted : (optionProduct D₀ D).AdaptedModelData)
    (hunit : ∀ a y, (observable a y).im = 0 ∧
      0 ≤ (observable a y).re ∧ (observable a y).re ≤ 1) :
    ∀ a (y : adapted.model.Space),
      (optionOriginalObservable D₀ D observable a y).im = 0 ∧
      0 ≤ (optionOriginalObservable D₀ D observable a y).re ∧
      (optionOriginalObservable D₀ D observable a y).re ≤ 1 :=
  optionOriginalObservable_unit_interval D₀ D observable hunit

theorem optionOriginalObservable_adapted_member_nets
    (adapted : (optionProduct D₀ D).AdaptedModelData)
    (sites : Set P) (entropy : ℝ → ℝ)
    (hnets : ∀ η : ℝ, 0 < η → η ≤ 1 → ∃ n : ℕ,
      (n : ℝ) ≤ entropy η ∧ ∃ centers : Fin n → {a : P // a ∈ sites},
        ∀ a ∈ sites, ∃ i, ∀ y,
          ‖observable a y - observable (centers i).val y‖ ≤ η) :
    ∀ η : ℝ, 0 < η → η ≤ 1 → ∃ n : ℕ,
      (n : ℝ) ≤ entropy η ∧ ∃ centers : Fin n → {a : P // a ∈ sites},
        ∀ a ∈ sites, ∃ i, ∀ y : adapted.model.Space,
          ‖optionOriginalObservable D₀ D observable a y -
            optionOriginalObservable D₀ D observable (centers i).val y‖ ≤ η :=
  optionOriginalObservable_member_nets D₀ D observable sites entropy hnets

/-- Lipschitz allowance after projecting from the adapted product to the original factor. -/
noncomputable def optionOriginalAdaptedLipschitzBound (ℓ : ℝ≥0) (H : ℕ) : ℝ≥0 :=
  ℓ * coordinateLipschitzBound d₀
      (Fintype.card (Σ i : Option ι, Fin (optionDimension d₀ d i))) 1 *
    coordinateLipschitzBound
      (Fintype.card (Σ i : Option ι, Fin (optionDimension d₀ d i)))
      (finrank ℚ (∀ i : Option ι, optionLieSpace L₀ L i)) H

include D₀ D in
theorem optionOriginalAdaptedLipschitzBound_le_exp (ℓ : ℝ≥0) (H : ℕ)
    {p : ℝ} (hp : 0 ≤ p) (hℓ : (ℓ : ℝ) ≤ Real.exp p)
    (hd₀ : (d₀ : ℝ) ≤ p)
    (htotal : (Fintype.card (Σ i : Option ι, Fin (optionDimension d₀ d i)) : ℝ) ≤ p)
    (hH : (H : ℝ) ≤ Real.exp p) :
    (optionOriginalAdaptedLipschitzBound (L₀ := L₀) (L := L)
      (d₀ := d₀) (d := d) ℓ H : ℝ) ≤ Real.exp (p + 2 * (p + 2) ^ 2) := by
  have hfin : (finrank ℚ (∀ i : Option ι, optionLieSpace L₀ L i) : ℝ) ≤ p := by
    simpa only [finrank_eq_card_basis (optionProduct D₀ D).basis, Fintype.card_fin] using htotal
  have hproj := coordinateLipschitzBound_le_exp d₀
    (Fintype.card (Σ i : Option ι, Fin (optionDimension d₀ d i))) 1 hp hd₀ htotal
    (by simpa only [NNReal.coe_one] using Real.one_le_exp_iff.mpr hp)
  have hbase := coordinateLipschitzBound_le_exp
    (Fintype.card (Σ i : Option ι, Fin (optionDimension d₀ d i)))
    (finrank ℚ (∀ i : Option ι, optionLieSpace L₀ L i)) H hp htotal hfin hH
  calc
    _ ≤ Real.exp p * Real.exp ((p + 2) ^ 2) * Real.exp ((p + 2) ^ 2) := by
      exact mul_le_mul (mul_le_mul hℓ hproj (NNReal.coe_nonneg _) (Real.exp_pos _).le)
        hbase (NNReal.coe_nonneg _) (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
    _ = _ := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring

section Metric

variable [TopologicalSpace (ℝ ⊗[ℚ] L₀)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L₀)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L₀)] [T2Space (ℝ ⊗[ℚ] L₀)]
    [∀ i, TopologicalSpace (ℝ ⊗[ℚ] L i)] [∀ i, IsTopologicalAddGroup (ℝ ⊗[ℚ] L i)]
    [∀ i, ContinuousSMul ℝ (ℝ ⊗[ℚ] L i)] [∀ i, T2Space (ℝ ⊗[ℚ] L i)]
    [TopologicalSpace (ℝ ⊗[ℚ] (∀ i : Option ι, optionLieSpace L₀ L i))]
    [IsTopologicalAddGroup (ℝ ⊗[ℚ] (∀ i : Option ι, optionLieSpace L₀ L i))]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] (∀ i : Option ι, optionLieSpace L₀ L i))]
    [T2Space (ℝ ⊗[ℚ] (∀ i : Option ι, optionLieSpace L₀ L i))]

theorem optionOriginalObservable_lipschitz (ℓ : ℝ≥0)
    (hLip : ∀ a, letI := D₀.metricSpace; LipschitzWith ℓ (observable a)) :
    ∀ a, letI := (optionProduct D₀ D).metricSpace
      LipschitzWith (ℓ * coordinateLipschitzBound d₀
        (Fintype.card (Σ i : Option ι, Fin (optionDimension d₀ d i))) 1)
        (optionOriginalObservable D₀ D observable a) := by
  intro a
  let := D₀.metricSpace
  let := (optionProduct D₀ D).metricSpace
  exact (hLip a).comp (optionOriginalSpaceProjection_lipschitz D₀ D)

theorem optionOriginalObservable_adapted_lipschitz
    (adapted : (optionProduct D₀ D).AdaptedModelData) (ℓ : ℝ≥0) (H : ℕ)
    (hH : ∀ i j, RationalHeightLE ((optionProduct D₀ D).basis.repr (adapted.basis i) j) H)
    (hLip : ∀ a, letI := D₀.metricSpace; LipschitzWith ℓ (observable a)) :
    ∀ a, letI := adapted.model.metricSpace
      LipschitzWith (optionOriginalAdaptedLipschitzBound (L₀ := L₀) (L := L)
        (d₀ := d₀) (d := d) ℓ H)
        (fun y : adapted.model.Space => optionOriginalObservable D₀ D observable a y) := by
  intro a
  let := adapted.model.metricSpace
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have horiginal := optionOriginalObservable_lipschitz D₀ D observable ℓ hLip a
  have hd : dist (optionOriginalObservable D₀ D observable a x)
      (optionOriginalObservable D₀ D observable a y) ≤
      ↑(ℓ * coordinateLipschitzBound d₀
        (Fintype.card (Σ i : Option ι, Fin (optionDimension d₀ d i))) 1) *
        @dist (optionProduct D₀ D).Space (optionProduct D₀ D).metricSpace.toDist x y := by
    let := (optionProduct D₀ D).metricSpace
    exact horiginal.dist_le_mul x y
  have hchange := adapted.original_dist_le H hH x y
  calc
    dist (optionOriginalObservable D₀ D observable a x)
        (optionOriginalObservable D₀ D observable a y) ≤
        ↑(ℓ * coordinateLipschitzBound d₀
          (Fintype.card (Σ i : Option ι, Fin (optionDimension d₀ d i))) 1) *
          @dist (optionProduct D₀ D).Space (optionProduct D₀ D).metricSpace.toDist x y := hd
    _ ≤ ↑(ℓ * coordinateLipschitzBound d₀
          (Fintype.card (Σ i : Option ι, Fin (optionDimension d₀ d i))) 1) *
        (coordinateLipschitzBound
          (Fintype.card (Σ i : Option ι, Fin (optionDimension d₀ d i)))
          (finrank ℚ (∀ i : Option ι, optionLieSpace L₀ L i)) H * dist x y) :=
      mul_le_mul_of_nonneg_left hchange (NNReal.coe_nonneg _)
    _ = _ := by simp only [optionOriginalAdaptedLipschitzBound, NNReal.coe_mul]; ring

theorem optionOriginalObservable_adapted_lipschitz_of_logHeight
    (adapted : (optionProduct D₀ D).AdaptedModelData) (ℓ : ℝ≥0) (height : ℝ)
    (hheight : ∀ i j,
      rationalLogHeight ((optionProduct D₀ D).basis.repr (adapted.basis i) j) ≤ height)
    (hLip : ∀ a, letI := D₀.metricSpace; LipschitzWith ℓ (observable a)) :
    ∀ a, letI := adapted.model.metricSpace
      LipschitzWith (optionOriginalAdaptedLipschitzBound (L₀ := L₀) (L := L)
        (d₀ := d₀) (d := d) ℓ ⌈Real.exp height⌉₊)
        (fun y : adapted.model.Space => optionOriginalObservable D₀ D observable a y) :=
  optionOriginalObservable_adapted_lipschitz D₀ D observable adapted ℓ
    ⌈Real.exp height⌉₊ (fun i j => rationalHeightLE_ceil_exp (hheight i j)) hLip

end Metric

end Erdos3.RationalFilteredNilmanifold

end

end OAI
