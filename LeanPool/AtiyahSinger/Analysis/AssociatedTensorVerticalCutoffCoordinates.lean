/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Analysis.AssociatedTensorChartCutoff
public import LeanPool.AtiyahSinger.Analysis.ProductCompactSchwartz
public import LeanPool.AtiyahSinger.Analysis.RightProductSchwartzSlice

/-!
# Vertical piece coordinates on the associated bundle

Public module ID: M0198.

The unregularized right-factor Fourier action has a joint Schwartz output on
each compact associated input. Each base-first row equals the complete sphere
piece action multiplied by the supplied compact base multiplier. The sphere
output cutoff occurs exactly once, and the output support lies in the product
of the base input-cutoff and sphere output-cutoff supports.

Source: SG III.13.5--13.6 and the project chart Fourier convention.
-/

@[expose] public noncomputable section

namespace AtiyahSinger

open Bundle ComplexBundle MeasureTheory
open scoped Manifold ContDiff Matrix.Norms.L2Operator TensorProduct SchwartzMap Topology

private theorem quantized_rightProduct_row_of_value
    {n m a k l : ℕ} (α : SymbolFunction m k l) (hα : IsSymbol Set.univ 1 α)
    (hαK : HasCompactSupport α) (ρ : EuclideanSpace ℝ (Fin n) → ℝ)
    (w : 𝓢(EuclideanSpace ℝ (Fin (n + m)), EuclideanSpace ℂ (Fin (a * k))))
    (v : 𝓢(EuclideanSpace ℝ (Fin (n + m)), EuclideanSpace ℂ (Fin (a * l))))
    (h : ∀ z, quantize (isometricSymbolTransport (productCoordinateSwap n m)
      (tensorCoordinateSwap a k) (tensorCoordinateSwap a l).symm
      (liftedProductSymbol (fun y η ↦ tensorIdentitySymbolMap k l a (α y η)) ρ)) w z = v z)
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin a)
    (f : 𝓢(EuclideanSpace ℝ (Fin m), EuclideanSpace ℂ (Fin k)))
    (hf : ∀ y j, f y j = w (EuclideanSpace.finAddEquivProd.symm (x, y))
      (finProdFinEquiv (i, j)))
    (y : EuclideanSpace ℝ (Fin m)) (j : Fin l) :
    v (EuclideanSpace.finAddEquivProd.symm (x, y)) (finProdFinEquiv (i, j)) =
      (ρ x : ℂ) * quantize α f y j := by
  let coordinate (u : EuclideanSpace ℂ (Fin (a * l))) := u (finProdFinEquiv (i, j))
  exact (congrArg coordinate (h (EuclideanSpace.finAddEquivProd.symm (x, y)))).symm.trans
    (quantize_rightProductLift_eq_slice α hα hαK ρ w x i f hf y j)

private theorem exists_quantized_rightProduct_schwartz
    {n m a k l : ℕ} (α : SymbolFunction m k l) (hα : IsSymbol Set.univ 1 α)
    (hαK : HasCompactSupport α) (ρ : EuclideanSpace ℝ (Fin n) → ℝ)
    (hρ : ContDiff ℝ ∞ ρ) (hρK : HasCompactSupport ρ)
    (w : 𝓢(EuclideanSpace ℝ (Fin (n + m)), EuclideanSpace ℂ (Fin (a * k))))
    (hw : HasCompactSupport w) :
    ∃ v : 𝓢(EuclideanSpace ℝ (Fin (n + m)), EuclideanSpace ℂ (Fin (a * l))),
      ∀ z, quantize (isometricSymbolTransport (productCoordinateSwap n m)
        (tensorCoordinateSwap a k) (tensorCoordinateSwap a l).symm
        (liftedProductSymbol (fun y η ↦ tensorIdentitySymbolMap k l a (α y η)) ρ)) w z = v z := by
  let β := fun y η ↦ tensorIdentitySymbolMap k l a (α y η)
  have hβ : IsSymbol Set.univ 1 β :=
    isSymbol_continuousLinearMap 1 α hα ((tensorIdentitySymbolMap k l a).restrictScalars ℝ)
  have hβK : HasCompactSupport β := hasCompactSupport_tensorIdentitySymbolMap a α hαK
  let e := productCoordinateSwap n m
  let i := tensorCoordinateSwap a k
  let o := (tensorCoordinateSwap a l).symm
  let w' := schwartzCoordinateEquiv e.symm i w
  have hw' : HasCompactSupport w' := hasCompactSupport_schwartzCoordinateEquiv e.symm i w hw
  obtain ⟨v', hv', _⟩ :=
    exists_schwartz_quantize_liftedProductSymbol_of_hasCompactSupport β hβ hβK ρ hρ hρK w' hw'
  refine ⟨schwartzCoordinateEquiv e o v', fun z ↦ ?_⟩
  have h := quantize_isometricSymbolTransport e i o (liftedProductSymbol β ρ) w' z
  have hinput : schwartzCoordinateEquiv e i.symm w' = w :=
    schwartzCoordinateEquiv_symm_apply_apply e.symm i w
  rw [hinput, hv'] at h
  exact h

private theorem tsupport_tensorRows_subset_of_zero
    {n m a b : ℕ} (v : 𝓢(EuclideanSpace ℝ (Fin (n + m)), EuclideanSpace ℂ (Fin (a * b))))
    (K : Set (EuclideanSpace ℝ (Fin n))) (L : Set (EuclideanSpace ℝ (Fin m)))
    (hK : IsCompact K) (hL : IsCompact L)
    (hzero : ∀ x y, x ∉ K ∨ y ∉ L → ∀ (i : Fin a) (j : Fin b),
      v (EuclideanSpace.finAddEquivProd.symm (x, y)) (finProdFinEquiv (i, j)) = 0) :
    tsupport v ⊆ EuclideanSpace.finAddEquivProd.symm '' (K ×ˢ L) := by
  let e := EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := m)
  apply closure_minimal _ ((hK.prod hL).image e.symm.continuous).isClosed
  intro z hz
  have hm : (e z).1 ∈ K ∧ (e z).2 ∈ L := by
    by_contra hnot
    apply hz
    apply PiLp.ext
    intro k
    obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective k
    have hrow := hzero (e z).1 (e z).2 (not_and_or.mp hnot) i j
    rwa [e.symm_apply_apply] at hrow
  exact ⟨e z, hm, e.symm_apply_apply z⟩

private theorem exists_supported_rightProduct_rows
    {n m a k l : ℕ} (α : SymbolFunction m k l) (hα : IsSymbol Set.univ 1 α)
    (hαK : HasCompactSupport α) (ρ : EuclideanSpace ℝ (Fin n) → ℝ)
    (hρ : ContDiff ℝ ∞ ρ) (hρK : HasCompactSupport ρ)
    (w : 𝓢(EuclideanSpace ℝ (Fin (n + m)), EuclideanSpace ℂ (Fin (a * k))))
    (hw : HasCompactSupport w)
    (f : EuclideanSpace ℝ (Fin n) → Fin a →
      𝓢(EuclideanSpace ℝ (Fin m), EuclideanSpace ℂ (Fin k)))
    (hf : ∀ x y i j, f x i y j = w (EuclideanSpace.finAddEquivProd.symm (x, y))
      (finProdFinEquiv (i, j)))
    (χ : EuclideanSpace ℝ (Fin m) → ℝ) (hχ : HasCompactSupport χ)
    (op : 𝓢(EuclideanSpace ℝ (Fin m), EuclideanSpace ℂ (Fin k))
      →L[ℂ] 𝓢(EuclideanSpace ℝ (Fin m), EuclideanSpace ℂ (Fin l)))
    (hcut : ∀ u y, quantize α u y = (χ y : ℂ) • op u y)
    (K : Set (EuclideanSpace ℝ (Fin n))) (hK : IsCompact K)
    (hzero : ∀ x ∉ K, ∀ i, f x i = 0) :
    ∃ v : 𝓢(EuclideanSpace ℝ (Fin (n + m)), EuclideanSpace ℂ (Fin (a * l))),
      (∀ z, quantize (isometricSymbolTransport (productCoordinateSwap n m)
        (tensorCoordinateSwap a k) (tensorCoordinateSwap a l).symm
        (liftedProductSymbol (fun y η ↦ tensorIdentitySymbolMap k l a (α y η)) ρ)) w z = v z) ∧
      tsupport v ⊆ EuclideanSpace.finAddEquivProd.symm '' (K ×ˢ tsupport χ) ∧
      ∀ x y i j, v (EuclideanSpace.finAddEquivProd.symm (x, y)) (finProdFinEquiv (i, j)) =
        (ρ x : ℂ) * ((χ y : ℂ) * op (f x i) y j) := by
  obtain ⟨v, hv⟩ := exists_quantized_rightProduct_schwartz α hα hαK ρ hρ hρK w hw
  have hrow (x y i j) :
      v (EuclideanSpace.finAddEquivProd.symm (x, y)) (finProdFinEquiv (i, j)) =
        (ρ x : ℂ) * ((χ y : ℂ) * op (f x i) y j) := by
    exact (quantized_rightProduct_row_of_value α hα hαK ρ w v hv x i (f x i)
      (fun z k ↦ hf x z i k) y j).trans
      (congrArg (fun u : EuclideanSpace ℂ (Fin l) ↦ (ρ x : ℂ) * u j) (hcut (f x i) y))
  refine ⟨v, hv, tsupport_tensorRows_subset_of_zero v K (tsupport χ) hK hχ ?_, hrow⟩
  intro x y hout i j
  rw [hrow]
  rcases hout with hx | hy
  · simp [hzero x hx i]
  · simp [image_eq_zero_of_notMem_tsupport hy]

attribute [local instance] associatedEquivariantFiberAddCommGroup
  associatedEquivariantFiberModule associatedEquivariantTotalTopology
  continuousSMul_orthogonalSphere

variable {n r a : ℕ} {P B : Type*} [TopologicalSpace P] [TopologicalSpace B]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) B] [IsManifold (𝓡 n) ∞ B]
  [MulAction (Matrix.orthogonalGroup (Fin r) ℝ)ᵐᵒᵖ P]
  [ContinuousSMul (Matrix.orthogonalGroup (Fin r) ℝ)ᵐᵒᵖ P]
  {projection : P → B} (S : SmoothOrthogonalPrincipalAtlas r (𝓡 n) projection)
  (E : B → Type*) [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace ℂ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℂ (Fin a)) E)]
  [FiberBundle (EuclideanSpace ℂ (Fin a)) E]
  [VectorBundle ℂ (EuclideanSpace ℂ (Fin a)) E]
  [IsSmoothComplexBundle (n := n) (r := a) E]
  {F : OrthogonalSphere r → Type*} [∀ y, AddCommGroup (F y)] [∀ y, Module ℂ (F y)]
  [TopologicalSpace (TotalSpace Unit F)] [IsFiniteRank F]
  (A : SmoothComplexBundleAtlas (n := r) F)
  (σ : EquivariantStructure (Matrix.orthogonalGroup (Fin r) ℝ) F)

local notation "G" => Matrix.orthogonalGroup (Fin r) ℝ
local notation "Z" => AssociatedBundle G P (OrthogonalSphere r)
local notation "D" => AssociatedEquivariantFiber S.toIsPrincipalBundle σ
local notation "πS" => associatedBundleProjection (F := OrthogonalSphere r) S.toIsPrincipalBundle
local notation "T" => fun z : Z ↦ E (πS z) ⊗[ℂ] D z


local notation "X" => EuclideanSpace ℝ (Fin n)
local notation "Xp" => Fin n → ℝ


variable
  {F' : OrthogonalSphere r → Type*} [∀ y, AddCommGroup (F' y)] [∀ y, Module ℂ (F' y)]
  [TopologicalSpace (TotalSpace Unit F')]
  (A' : SmoothComplexBundleAtlas (n := r) F')
  (σ' : EquivariantStructure (Matrix.orthogonalGroup (Fin r) ℝ) F')

local notation "D'" => AssociatedEquivariantFiber S.toIsPrincipalBundle σ'
local notation "T'" => fun z : Z ↦ E (πS z) ⊗[ℂ] D' z
local notation "Y" => EuclideanSpace ℝ (Fin r)
local notation "XY" => EuclideanSpace ℝ (Fin (n + r))
local notation "V₀" => EuclideanSpace ℂ (Fin a)


/-- The vertical Fourier output has the scaled whole sphere-piece rows and product support. -/
theorem exists_associatedSphereTensorVerticalCutoff_coordinates
    (hσ : σ.IsSmoothAtlas 𝓘(ℝ, OrthogonalGroupModel r) A) (b : B)
    (c : OpenPartialHomeomorph B X) (C : BundleChartCutoff (r := a) E c)
    (hC : c.symm '' tsupport C.cutoff ⊆ (S.trivialization b).baseSet)
    (L : AtlasPseudodifferentialPiece A A' 1)
    (ρ : X → ℝ) (hρ : ContDiff ℝ ∞ ρ) (hcρ : HasCompactSupport ρ) :
    let := modelTopology V₀ E
    let : TopologicalSpace (TotalSpace Unit T) :=
      tensorTopology (E := (πS : Z → B) *ᵖ E) (F := D)
    let := associatedSphereChartedSpace S
    let := linearModelChartedSpace
      (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)).symm Z
    let AT := associatedSphereTensorBundleAtlas (a := a) S E A σ hσ
    let Din := associatedSphereTensorChartCutoff S E A σ hσ b c C hC L.chart L.input
    let α := zeroExtendedSymbol Set.univ L.output.cutoff L.symbol
    let β : SymbolFunction r (A.rank L.input.frameIndex * a)
        (A'.rank L.output.frameIndex * a) :=
      fun y η ↦ tensorIdentitySymbolMap (A.rank L.input.frameIndex)
        (A'.rank L.output.frameIndex) a (α y η)
    let p := isometricSymbolTransport (productCoordinateSwap n r)
      (tensorCoordinateSwap a (A.rank L.input.frameIndex))
      (tensorCoordinateSwap a (A'.rank L.output.frameIndex)).symm (liftedProductSymbol β ρ)
    ∀ I : AT.smoothSections →ₗ[ℂ]
        𝓢(XY, EuclideanSpace ℂ (Fin (a * A.rank L.input.frameIndex))),
      (∀ w z, I w z = Din.localizedFunction w z) →
      ∀ w : AT.smoothSections,
        ∃ v : 𝓢(XY, EuclideanSpace ℂ (Fin (a * A'.rank L.output.frameIndex))),
          (∀ z, quantize p (I w) z = v z) ∧
          tsupport v ⊆ EuclideanSpace.finAddEquivProd.symm ''
            (tsupport C.cutoff ×ˢ tsupport L.output.cutoff) ∧
          ∀ (x : X) (y : Y) (i : Fin a) (j : Fin (A'.rank L.output.frameIndex)),
            v (EuclideanSpace.finAddEquivProd.symm (x, y)) (finProdFinEquiv (i, j)) =
              (ρ x : ℂ) * ((L.output.cutoff y : ℂ) *
                L.operator (L.input.localize L.chart_mem_atlas
                  ((C.cutoff x : ℂ) • associatedSphereTensorLocalFiberCoordinates S E A b
                    C.frame C.frame_mem_atlas i
                    (fun p ↦ associatedSphereTensorFiberRestriction (a := a) S E A σ hσ p w)
                    (c.symm x))) y j) := by
  classical
  intro _ _ _ _ AT Din α β p I hI w
  let ef := EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)
  have hα : IsSymbol Set.univ 1 α :=
    isSymbol_zeroExtendedSymbol Set.univ isOpen_univ 1 L.output.cutoff
      L.output.smooth_cutoff L.output.compact_support (Set.subset_univ _) L.symbol L.isSymbol
  have hαK : HasCompactSupport α := hasCompactSupport_zeroExtendedSymbol Set.univ
    L.output.cutoff L.symbol L.output.compact_support
  have hcompact : HasCompactSupport (I w) := by
    apply Din.compact_support.of_isClosed_subset (isClosed_tsupport _)
    apply closure_minimal _ (isClosed_tsupport Din.cutoff)
    intro z hz
    by_contra hout
    apply hz
    rw [hI]
    exact Din.localizedFunction_eq_zero_of_cutoff_eq_zero w z
      (image_eq_zero_of_notMem_tsupport hout)
  let sectionCoordinate (x : X) (l : Fin a) : A.smoothSections :=
    associatedSphereTensorLocalFiberCoordinates S E A b
      C.frame C.frame_mem_atlas l
      (fun p ↦ associatedSphereTensorFiberRestriction (a := a) S E A σ hσ p w) (c.symm x)
  let term (x : X) (l : Fin a) : A.smoothSections := (C.cutoff x : ℂ) • sectionCoordinate x l
  have hlocalized (x : X) (z : Y) (l : Fin a) (k : Fin (A.rank L.input.frameIndex)) :
      Din.localizedFunction w (ef.symm (x, z)) (finProdFinEquiv (l, k)) =
        L.input.localize L.chart_mem_atlas (term x l) z k :=
    associatedSphereTensorChartCutoff_localizedFunction (a := a)
      S E A σ hσ b c C hC L.chart L.chart_mem_atlas L.input w x z l k
  have hcut (f : SchwartzMap Y (EuclideanSpace ℂ (Fin (A.rank L.input.frameIndex)))) (y : Y) :
      quantize α f y = (L.output.cutoff y : ℂ) • L.operator f y :=
    (quantize_zeroExtendedSymbol_univ_apply L.symbol L.output.cutoff f y).trans
      (congrArg ((L.output.cutoff y : ℂ) • ·) (L.operator_apply f y).symm)
  let f (x : X) (l : Fin a) := L.input.localize L.chart_mem_atlas (term x l)
  have hf (x : X) (z : Y) (l : Fin a) (k : Fin (A.rank L.input.frameIndex)) :
      f x l z k = I w (ef.symm (x, z)) (finProdFinEquiv (l, k)) := by
    let coord (u : EuclideanSpace ℂ (Fin (a * A.rank L.input.frameIndex))) :=
      u (finProdFinEquiv (l, k))
    exact (hlocalized x z l k).symm.trans (congrArg coord (hI w (ef.symm (x, z))).symm)
  have hzero (x : X) (hx : x ∉ tsupport C.cutoff) (l : Fin a) : f x l = 0 := by
    let loc := L.input.localizeLinearMap L.chart_mem_atlas
    change loc (term x l) = 0
    have hc₀ : (C.cutoff x : ℂ) = 0 :=
      (congrArg (fun y : ℝ ↦ (y : ℂ)) (image_eq_zero_of_notMem_tsupport hx)).trans
        Complex.ofReal_zero
    have heq : term x l = 0 :=
      (congrArg (fun c : ℂ ↦ c • sectionCoordinate x l) hc₀).trans (zero_smul _ _)
    exact (congrArg loc heq).trans loc.map_zero
  have result := exists_supported_rightProduct_rows (n := n) (m := r) (a := a)
    α hα hαK ρ hρ hcρ (I w) hcompact f hf L.output.cutoff L.output.compact_support
    L.operator hcut (tsupport C.cutoff) C.compact_support hzero
  exact result

end AtiyahSinger
