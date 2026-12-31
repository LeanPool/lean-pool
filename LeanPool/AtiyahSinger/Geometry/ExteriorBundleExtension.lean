/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Geometry.SmoothBundleMaps
public import LeanPool.AtiyahSinger.Geometry.SmoothBundlePullback
public import LeanPool.AtiyahSinger.Geometry.SmoothFiniteComplexBundle

/-!
# Extending a bundle with a prescribed exterior trivialization

Public module ID: M1226.

E01/UL03: the relative bundle construction in SG III.13.4, pp.248--249.
On a Hausdorff smooth manifold, an actual smooth bundle over an open
submanifold, trivialized outside an ambient compact set, extends to the
ambient manifold. The conclusion supplies
smooth fiber isomorphisms and explicitly retains the given exterior frame.
The ambient manifold need not be compact. This does not produce the initial
relative K representative required by III.13 Lemma 13.3.
-/

@[expose] public noncomputable section

namespace AtiyahSinger

open Bundle TopologicalSpace
open scoped Manifold ContDiff


variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [hM : IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ M] [hT : T2Space M]

include hM hT

omit hM hT in
private theorem contMDiffOn_exterior_frame_matrix
    {U : Opens M} (E : SmoothFiniteComplexBundle (n := n) U) {V : Opens U}
    (τ : ∀ x : V, E.Fiber x.val ≃ₗ[ℂ] EuclideanSpace ℂ (Fin E.rank))
    (hτ : IsSmoothBundleMap (n := n) (r := E.rank) (q := E.rank) (M := V)
      (E := ((ContinuousMap.subtypeVal (V : Set U) : V → U) *ᵖ E.Fiber))
      (F := Bundle.Trivial V (EuclideanSpace ℂ (Fin E.rank)))
      (fun x ↦ (τ x).toLinearMap))
    (d₀ : Trivialization (EuclideanSpace ℂ (Fin E.rank))
      (π (EuclideanSpace ℂ (Fin E.rank)) E.Fiber))
    [MemTrivializationAtlas d₀] :
    ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
      𝓘(ℝ, EuclideanSpace ℂ (Fin E.rank) →L[ℂ] EuclideanSpace ℂ (Fin E.rank)) ∞
      (fun y : V ↦ ((τ y).toLinearMap.comp
        (d₀.symmL ℂ y.val).toLinearMap).toContinuousLinearMap)
      ((Subtype.val : V → U) ⁻¹' d₀.baseSet) := by
  classical
  let I := 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
  let F := EuclideanSpace ℂ (Fin E.rank)
  let incl : C(V, U) := ContinuousMap.subtypeVal (V : Set U)
  let t := Bundle.Trivial.trivialization V F
  let : MemTrivializationAtlas t := ⟨rfl⟩
  let : MemTrivializationAtlas (d₀.pullback incl) := ⟨⟨d₀, inferInstance, rfl⟩⟩
  let L (y : V) : F →L[ℂ] F :=
    ((τ y).toLinearMap.comp (d₀.symmL ℂ y.val).toLinearMap).toContinuousLinearMap
  -- The native smoothness predicate supplies each column in the original exterior frame.
  have hcolumn (j : Fin E.rank) : ContMDiffOn I 𝓘(ℝ, F) ∞
      (fun y : V ↦ τ y (d₀.symmL ℂ y.val (EuclideanSpace.single j 1)))
      ((Subtype.val : V → U) ⁻¹' d₀.baseSet) := by
    have hj := hτ (d₀.pullback incl) t j
    simp only [t, Bundle.Trivial.trivialization_baseSet, Set.inter_univ,
      Bundle.Trivialization.pullback_baseSet] at hj
    apply hj.congr
    intro y hy
    change τ y (d₀.symmL ℂ y.val (EuclideanSpace.single j 1)) =
      τ y ((d₀.pullback incl).symmL ℂ y (EuclideanSpace.single j 1))
    erw [d₀.symmL_apply (show y.val ∈ d₀.baseSet from hy),
      (d₀.pullback incl).symmL_apply hy]
    simp [Trivialization.symm_apply, hy, incl, Trivialization.pullback]
    rfl
  -- The finite standard basis reconstructs the very same continuous linear operator.
  have hsum : ContMDiffOn I 𝓘(ℝ, F →L[ℂ] F) ∞
      (fun y : V ↦ ∑ j : Fin E.rank,
        ContinuousLinearMap.smulRightL ℂ ℂ ℂ F F (PiLp.proj 2 (fun _ : Fin E.rank ↦ ℂ) j)
          (τ y (d₀.symmL ℂ y.val (EuclideanSpace.single j 1))))
      ((Subtype.val : V → U) ⁻¹' d₀.baseSet) := by
    apply contMDiffOn_finsetSum
    intro j _
    let C := (ContinuousLinearMap.smulRightL ℂ ℂ ℂ F F
      (PiLp.proj 2 (fun _ : Fin E.rank ↦ ℂ) j)).restrictScalars ℝ
    exact C.contMDiff.comp_contMDiffOn (hcolumn j)
  apply hsum.congr
  intro y hy
  apply ContinuousLinearMap.ext
  intro v
  have hexpand := congrArg (L y) ((EuclideanSpace.basisFun (Fin E.rank) ℂ).sum_repr v)
  simpa [L, map_sum, map_smul, EuclideanSpace.basisFun_apply,
    EuclideanSpace.basisFun_repr] using hexpand.symm

omit hM hT in
private theorem contMDiffOn_of_open_subtype {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] {U : Opens M} (f : M → Y) (S : Set M)
    (hS : IsOpen S) (hSU : S ⊆ U)
    (hf : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, Y) ∞
      (fun x : U ↦ f x.val) ((Subtype.val : U → M) ⁻¹' S)) :
    ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, Y) ∞ f S := by
  intro x hx
  let x' : U := ⟨x, hSU hx⟩
  have hx' : x' ∈ (Subtype.val : U → M) ⁻¹' S := hx
  have hsmooth := hf.contMDiffAt ((hS.preimage continuous_subtypeVal).mem_nhds hx')
  exact ((contMDiffAt_subtype_iff (U := U) (x := x')).mp hsmooth).contMDiffWithinAt

omit hM hT in
private theorem contMDiffOn_reverse_transition {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℂ F] [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F] [CompleteSpace F]
    {S : Set M} (hS : IsOpen S) (a b : M → F →L[ℂ] F)
    (hab : ∀ x ∈ S, ∃ C : F ≃L[ℂ] F, C.toContinuousLinearMap = a x)
    (hb : Set.EqOn b (fun x ↦ (a x).inverse) S)
    (ha : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, F →L[ℂ] F) ∞ a S) :
    ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, F →L[ℂ] F) ∞ b S := by
  intro x hx
  obtain ⟨C, hC⟩ := hab x hx
  have hinv := (contDiffAt_map_inverse (n := ∞) C).restrict_scalars ℝ
  rw [hC] at hinv
  have hc := hinv.comp_contMDiffAt (ha.contMDiffAt (hS.mem_nhds hx))
  apply (hc.congr_of_eventuallyEq ?_).contMDiffWithinAt
  filter_upwards [hS.mem_nhds hx] with y hy
  exact hb hy

omit hM hT in
private theorem isSmoothBundleMap_of_core_frame {r : ℕ} {ι : Type*}
    (Z : VectorBundleCore ℂ M (EuclideanSpace ℂ (Fin r)) ι) (j₀ : ι) (W : Opens M)
    (hW : (W : Set M) ⊆ Z.baseSet j₀) :
    let F := EuclideanSpace ℂ (Fin r)
    let iW : C(W, M) := ContinuousMap.subtypeVal (W : Set M)
    letI : ∀ x, NormedAddCommGroup (Z.Fiber x) := fun _ ↦ inferInstanceAs (NormedAddCommGroup F)
    letI : ∀ x, NormedSpace ℂ (Z.Fiber x) := fun _ ↦ inferInstanceAs (NormedSpace ℂ F)
    ∀ (σ : ∀ x : W, Z.Fiber x.val ≃ₗ[ℂ] F),
      (∀ i j : ι, ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, F →L[ℂ] F) ∞
        (Z.coordChange i j) (Z.baseSet i ∩ Z.baseSet j)) →
      (∀ (j : ι) (x : W), x.val ∈ Z.baseSet j → ∀ v : F,
        σ x ((Z.localTriv j).symmL ℂ x.val v) = Z.coordChange j j₀ x.val v) →
      IsSmoothBundleMap (n := n) (r := r) (q := r) (M := W)
        (E := (iW : W → M) *ᵖ Z.Fiber) (F := Bundle.Trivial W F)
        (fun x ↦ (σ x).toLinearMap) := by
  dsimp only
  intro σ hsmooth hcoordinate
  let Model := EuclideanSpace ℂ (Fin r)
  let iW : C(W, M) := ContinuousMap.subtypeVal (W : Set M)
  let : ∀ x, NormedAddCommGroup (Z.Fiber x) := fun _ ↦
    inferInstanceAs (NormedAddCommGroup Model)
  let : ∀ x, NormedSpace ℂ (Z.Fiber x) := fun _ ↦ inferInstanceAs (NormedSpace ℂ Model)
  intro d₀ hd₀ f hf col
  rcases hd₀ with ⟨d₀, hd₀, rfl⟩
  rcases hd₀ with ⟨j, rfl⟩
  rcases hf with ⟨rfl⟩
  have hm : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
      𝓘(ℝ, Model →L[ℂ] Model) ∞ (fun x : W ↦ Z.coordChange j j₀ x.val)
      ((Subtype.val : W → M) ⁻¹' Z.baseSet j) :=
    (hsmooth j j₀).comp contMDiff_subtypeVal.contMDiffOn
      (fun x hx ↦ ⟨hx, hW x.property⟩)
  have hcol := ((ContinuousLinearMap.apply ℂ Model
    (EuclideanSpace.single col (1 : ℂ))).restrictScalars ℝ).contMDiff.comp_contMDiffOn hm
  simp only [Bundle.Trivial.trivialization_baseSet, Set.inter_univ]
  apply hcol.congr
  intro x hx
  change σ x (((Z.localTriv j).pullback iW).symmL ℂ x (EuclideanSpace.single col 1)) = _
  have hpull : ((Z.localTriv j).pullback iW).symmL ℂ x
      (EuclideanSpace.single col 1) =
        (Z.localTriv j).symmL ℂ x.val (EuclideanSpace.single col 1) := by
    rw [((Z.localTriv j).pullback iW).symmL_apply hx]
    change ((Z.localTriv j).pullback iW).symm x (EuclideanSpace.single col 1) =
      (Z.localTriv j).symmL ℂ (iW x) (EuclideanSpace.single col 1)
    erw [(Z.localTriv j).symmL_apply hx,
      ((Z.localTriv j).pullback iW).symm_apply hx]
    rfl
  rw [hpull]
  exact hcoordinate j x hx (EuclideanSpace.single col 1)

section

variable {ι F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    (O : ι → Set M) (φ : ∀ i x, x ∈ O i → F ≃ₗ[ℂ] F)

open scoped Classical in
private def exteriorTransition (i j : ι) (x : M) : F →L[ℂ] F :=
  if hx : x ∈ O i ∩ O j then
    ((φ i x hx.1).symm.trans (φ j x hx.2)).toLinearMap.toContinuousLinearMap
  else 0

omit hM hT [TopologicalSpace M] in
private theorem exteriorTransition_apply (i j : ι) (x : M) (hx : x ∈ O i ∩ O j) (v : F) :
    exteriorTransition O φ i j x v = φ j x hx.2 ((φ i x hx.1).symm v) := by
  unfold exteriorTransition
  rw [dite_eq_left hx]
  rfl

omit hM hT [TopologicalSpace M] in
private theorem exteriorTransition_self (i : ι) (x : M) (hx : x ∈ O i) (v : F) :
    exteriorTransition O φ i i x v = v := by
  rw [exteriorTransition_apply O φ i i x ⟨hx, hx⟩, LinearEquiv.apply_symm_apply]

omit hM hT [TopologicalSpace M] in
private theorem exteriorTransition_comp (i j k : ι) (x : M) (hx : x ∈ O i ∩ O j ∩ O k)
    (v : F) : exteriorTransition O φ j k x (exteriorTransition O φ i j x v) =
      exteriorTransition O φ i k x v := by
  rw [exteriorTransition_apply O φ j k x ⟨hx.1.2, hx.2⟩,
    exteriorTransition_apply O φ i j x hx.1,
    exteriorTransition_apply O φ i k x ⟨hx.1.1, hx.2⟩, LinearEquiv.symm_apply_apply]

end

omit hM hT [TopologicalSpace M] in
private theorem exterior_transition_reverse {ι F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    (O : ι → Set M) (φ : ∀ i x, x ∈ O i → F ≃ₗ[ℂ] F)
    (a : ι → ι → M → (F →L[ℂ] F))
    (ha : ∀ i j x (hx : x ∈ O i ∩ O j) v, a i j x v = φ j x hx.2 ((φ i x hx.1).symm v))
    (i j : ι) (x : M) (hx : x ∈ O i ∩ O j) : (a i j x).inverse = a j i x := by
  let C : F ≃L[ℂ] F :=
    ((φ i x hx.1).symm.trans (φ j x hx.2)).toContinuousLinearEquiv
  have hC : C.toContinuousLinearMap = a i j x := by
    apply ContinuousLinearMap.ext
    intro v
    exact (ha i j x hx v).symm
  rw [← hC, ContinuousLinearMap.inverse_equiv]
  apply ContinuousLinearMap.ext
  intro v
  rw [ha j i x hx.symm]
  rfl

omit hM hT in
private theorem contMDiffOn_option_transition {ι : Type*} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    [CompleteSpace F] (O : Option ι → Set M) (hOopen : ∀ i, IsOpen (O i))
    (φ : ∀ i x, x ∈ O i → F ≃ₗ[ℂ] F)
    (a : Option ι → Option ι → M → (F →L[ℂ] F))
    (ha : ∀ i j x (hx : x ∈ O i ∩ O j) v, a i j x v = φ j x hx.2 ((φ i x hx.1).symm v))
    (haSelf : ∀ x, x ∈ O none → ∀ v, a none none x v = v)
    (haInv : ∀ i j x, x ∈ O i ∩ O j → (a i j x).inverse = a j i x)
    (hAsome : ∀ i j, ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, F →L[ℂ] F) ∞
      (a (some i) j) (O (some i) ∩ O j))
    (i j : Option ι) : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, F →L[ℂ] F) ∞
      (a i j) (O i ∩ O j) := by
  cases i with
  | some u => exact hAsome u j
  | none =>
    cases j with
    | none =>
      intro x hx
      have hc : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
          𝓘(ℝ, F →L[ℂ] F) ∞ (fun _ : M ↦ ContinuousLinearMap.id ℂ F) x := contMDiffAt_const
      apply (hc.congr_of_eventuallyEq ?_).contMDiffWithinAt
      filter_upwards [(hOopen none).mem_nhds hx.1] with y hy
      exact ContinuousLinearMap.ext fun v ↦ haSelf y hy v
    | some u =>
      refine contMDiffOn_reverse_transition ((hOopen none).inter (hOopen (some u)))
        (a (some u) none) (a none (some u)) ?_
        (fun y hy ↦ (haInv (some u) none y hy.symm).symm) ?_
      · intro x hx
        refine ⟨((φ (some u) x hx.2).symm.trans (φ none x hx.1)).toContinuousLinearEquiv, ?_⟩
        exact ContinuousLinearMap.ext fun v ↦ (ha (some u) none x hx.symm v).symm
      · exact (hAsome u none).mono (fun _ hx ↦ ⟨hx.2, hx.1⟩)

omit hM hT in
private theorem contMDiffOn_exterior_frame_extension
    {U : Opens M} (E : SmoothFiniteComplexBundle (n := n) U) {V : Opens U}
    (τ : ∀ x : V, E.Fiber x.val ≃ₗ[ℂ] EuclideanSpace ℂ (Fin E.rank))
    (hτ : IsSmoothBundleMap (n := n) (r := E.rank) (q := E.rank) (M := V)
      (E := ((ContinuousMap.subtypeVal (V : Set U) : V → U) *ᵖ E.Fiber))
      (F := Bundle.Trivial V (EuclideanSpace ℂ (Fin E.rank)))
      (fun x ↦ (τ x).toLinearMap))
    (d₀ : Trivialization (EuclideanSpace ℂ (Fin E.rank))
      (π (EuclideanSpace ℂ (Fin E.rank)) E.Fiber)) [MemTrivializationAtlas d₀]
    (T : U → (EuclideanSpace ℂ (Fin E.rank) →L[ℂ] EuclideanSpace ℂ (Fin E.rank)))
    (hT : ∀ y : V, T y.val =
      ((τ y).toLinearMap.comp (d₀.symmL ℂ y.val).toLinearMap).toContinuousLinearMap) :
    ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
      𝓘(ℝ, EuclideanSpace ℂ (Fin E.rank) →L[ℂ] EuclideanSpace ℂ (Fin E.rank)) ∞
      T (d₀.baseSet ∩ (V : Set U)) := by
  intro x hx
  let x' : V := ⟨x, hx.2⟩
  have hxd : x' ∈ (Subtype.val : V → U) ⁻¹' d₀.baseSet := hx.1
  have hm := (contMDiffOn_exterior_frame_matrix E τ hτ d₀).contMDiffAt
    ((d₀.open_baseSet.preimage continuous_subtypeVal).mem_nhds hxd)
  have hlocal := hm.congr_of_eventuallyEq (Filter.Eventually.of_forall hT)
  exact ((contMDiffAt_subtype_iff (U := V) (x := x')).mp hlocal).contMDiffWithinAt

/-- A smooth bundle trivialized outside K extends while retaining that specified trivialization. -/
theorem exists_smoothBundle_extension_of_exterior_trivialization
    (U : Opens M) (K : Set M) (hK : IsCompact K) (hKU : K ⊆ (U : Set M))
    (E : SmoothFiniteComplexBundle (n := n) U) :
    let V : Opens U := ⟨(Subtype.val : U → M) ⁻¹' Kᶜ,
      hK.isClosed.isOpen_compl.preimage continuous_subtypeVal⟩
    let W : Opens M := ⟨Kᶜ, hK.isClosed.isOpen_compl⟩
    ∀ τ : ∀ x : V, E.Fiber x.val ≃ₗ[ℂ] EuclideanSpace ℂ (Fin E.rank),
      IsSmoothBundleMap (n := n) (r := E.rank) (q := E.rank) (M := V)
        (E := ((ContinuousMap.subtypeVal (V : Set U) : V → U) *ᵖ E.Fiber))
        (F := Bundle.Trivial V (EuclideanSpace ℂ (Fin E.rank)))
        (fun x ↦ (τ x).toLinearMap) →
      ∃ G : SmoothFiniteComplexBundle (n := n) M, G.rank = E.rank ∧
        ∃ e : ∀ x : U, E.Fiber x ≃ₗ[ℂ] G.Fiber x.val,
          IsSmoothBundleMap (n := n) (r := E.rank) (q := G.rank) (M := U)
            (E := E.Fiber)
            (F := ((ContinuousMap.subtypeVal (U : Set M) : U → M) *ᵖ G.Fiber))
            (fun x ↦ (e x).toLinearMap) ∧
          ∃ σ : ∀ x : W, G.Fiber x.val ≃ₗ[ℂ] EuclideanSpace ℂ (Fin E.rank),
            IsSmoothBundleMap (n := n) (r := G.rank) (q := E.rank) (M := W)
              (E := ((ContinuousMap.subtypeVal (W : Set M) : W → M) *ᵖ G.Fiber))
              (F := Bundle.Trivial W (EuclideanSpace ℂ (Fin E.rank)))
              (fun x ↦ (σ x).toLinearMap) ∧
            ∀ (x : V) (v : E.Fiber x.val),
              σ ⟨x.val.val, x.property⟩ (e x.val v) = τ x v := by
  /- Stage 1: use the open cover U and W=M\K. On U use all the original
  frames of E; on W use the prescribed exterior frame τ in the same finite
  model. Arbitrary pointwise coordinates R express their transitions.
  Stage 2: realize a bundle core with the finite model as every concrete fiber.
  The two appearances of R cancel in each transition, leaving the original
  frame transitions or the matrices of τ. Smooth inversion supplies the
  reverse mixed transitions. The cocycle defines the total-space topology
  and smooth complex atlas; all concrete fibers carry the model norms.
  Stage 3: the core charts give e and σ. Although R itself is an arbitrary
  pointwise choice, its cancellation in these charts proves bundle smoothness
  of e. The overlap equation retains the supplied exterior frame. K⊆U makes
  the opens cover M. No finite-topological-type hypothesis is required once
  this fixed-rank bundle and exterior frame are given. -/
  classical
  let V : Opens U := ⟨(Subtype.val : U → M) ⁻¹' Kᶜ,
    hK.isClosed.isOpen_compl.preimage continuous_subtypeVal⟩
  let W : Opens M := ⟨Kᶜ, hK.isClosed.isOpen_compl⟩
  dsimp only
  intro τ hτ
  let Model := EuclideanSpace ℂ (Fin E.rank)
  -- Use every original local frame on U and the one prescribed exterior frame on W.
  let d (u : U) := trivializationAt Model E.Fiber u
  let O : Option U → Set M := fun i ↦ match i with
    | none => Kᶜ
    | some u => (Subtype.val : U → M) '' (d u).baseSet
  have hOopen (i : Option U) : IsOpen (O i) := by
    cases i with
    | none => exact hK.isClosed.isOpen_compl
    | some u => exact U.isOpen.isOpenMap_subtypeVal _ (d u).open_baseSet
  have hOinside (u : U) (x : M) : x ∈ O (some u) ↔
      ∃ hx : x ∈ U, (⟨x, hx⟩ : U) ∈ (d u).baseSet := by
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y.property, hy⟩
    · rintro ⟨hx, hxd⟩
      exact ⟨⟨x, hx⟩, hxd, rfl⟩
  /- The core realization has the finite model as every concrete fiber. R only selects
  pointwise coordinates; no smoothness of this arbitrary pointwise choice is claimed.
  In each transition, the two occurrences of R cancel. The resulting transitions are
  exactly the old bundle transitions, the supplied τ, or their actual inverses. -/
  let R (x : U) : E.Fiber x ≃ₗ[ℂ] Model :=
    (d x).linearEquivAt ℂ x (mem_baseSet_trivializationAt Model E.Fiber x)
  let φ (i : Option U) (x : M) (hx : x ∈ O i) : Model ≃ₗ[ℂ] Model := by
    by_cases hxU : x ∈ U
    · cases i with
      | none => exact (R ⟨x, hxU⟩).symm.trans (τ ⟨⟨x, hxU⟩, hx⟩)
      | some u =>
        exact (R ⟨x, hxU⟩).symm.trans
          ((d u).linearEquivAt ℂ ⟨x, hxU⟩ ((hOinside u x).mp hx).choose_spec)
    · cases i with
      | none => exact LinearEquiv.refl ℂ Model
      | some u => exact False.elim (hxU ((hOinside u x).mp hx).choose)
  let a := exteriorTransition O φ
  have ha := exteriorTransition_apply O φ
  have haSelf := exteriorTransition_self O φ
  have haComp := exteriorTransition_comp O φ
  have hφSome (u x : U) (hx : x.val ∈ O (some u)) :
      φ (some u) x.val hx = (R x).symm.trans
        ((d u).linearEquivAt ℂ x ((hOinside u x.val).mp hx).choose_spec) := by
    simp only [φ, dite_eq_left x.property]
  have hφNone (x : V) : φ none x.val.val x.property = (R x.val).symm.trans (τ x) := by
    simp only [φ, dite_eq_left x.val.property]
    rfl
  let T (d₀ : Trivialization Model (π Model E.Fiber)) [MemTrivializationAtlas d₀]
      (j : Option U) (x : U) : Model →L[ℂ] Model := match j with
    | some u => (d₀.coordChangeL ℂ (d u) x : Model →L[ℂ] Model)
    | none => if hx : x.val ∉ K then
        ((τ ⟨x, hx⟩).toLinearMap.comp (d₀.symmL ℂ x).toLinearMap).toContinuousLinearMap
      else 0
  have hTframe (d₀ : Trivialization Model (π Model E.Fiber)) [MemTrivializationAtlas d₀]
      (j : Option U) (x : U) (hxd : x ∈ d₀.baseSet) (hxj : x.val ∈ O j) (v : Model) :
      T d₀ j x v = φ j x.val hxj (R x (d₀.symmL ℂ x v)) := by
    cases j with
    | some u =>
      rw [hφSome u x hxj, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
      change d₀.coordChangeL ℂ (d u) x v = _
      rw [d₀.coordChangeL_apply (R := ℂ) (d u) ⟨hxd, ((hOinside u x.val).mp hxj).choose_spec⟩,
        Trivialization.linearEquivAt_apply, d₀.symmL_apply hxd]
    | none =>
      rw [hφNone ⟨x, hxj⟩, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
      dsimp only [T]
      rw [dite_eq_left (show x.val ∉ K from hxj)]
      rfl
  have haT (u : U) (j : Option U) (x : U) (hx : x.val ∈ O (some u) ∩ O j) :
      a (some u) j x.val = T (d u) j x := by
    apply ContinuousLinearMap.ext
    intro v
    rw [ha (some u) j x.val hx, hφSome u x hx.1,
      LinearEquiv.symm_trans_apply, LinearEquiv.symm_symm, hTframe (d u) j x
        ((hOinside u x.val).mp hx.1).choose_spec hx.2]
    rw [Trivialization.linearEquivAt_symm_apply, (d u).symmL_apply
      ((hOinside u x.val).mp hx.1).choose_spec]
  have haInv := exterior_transition_reverse O φ a ha
  have hT (d₀ : Trivialization Model (π Model E.Fiber)) [MemTrivializationAtlas d₀]
      (j : Option U) :
      ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, Model →L[ℂ] Model) ∞
        (T d₀ j) (d₀.baseSet ∩ (Subtype.val : U → M) ⁻¹' O j) := by
    cases j with
    | some u =>
      apply (IsSmoothComplexBundle.contMDiffOn_coordChange (n := n) (E := E.Fiber)
        d₀ (d u)).mono
      intro x hx
      exact ⟨hx.1, ((hOinside u x.val).mp hx.2).choose_spec⟩
    | none =>
      refine contMDiffOn_exterior_frame_extension (V := V) E τ hτ d₀ (T d₀ none) ?_
      intro y
      dsimp only [T]
      rw [dite_eq_left (show y.val.val ∉ K from y.property)]
  have hAsome (u : U) (j : Option U) :
      ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, Model →L[ℂ] Model) ∞
        (a (some u) j) (O (some u) ∩ O j) := by
    apply contMDiffOn_of_open_subtype (U := U) _ _
      ((hOopen (some u)).inter (hOopen j))
      (fun x hx ↦ ((hOinside u x).mp hx.1).choose)
    apply (hT (d u) j).congr_mono
    · intro x hx
      exact haT u j x hx
    · intro x hx
      exact ⟨((hOinside u x.val).mp hx.1).choose_spec, hx.2⟩
  have hAsmooth := contMDiffOn_option_transition O hOopen φ a ha (haSelf none) haInv hAsome
  let idx (x : M) : Option U := if hx : x ∈ U then some ⟨x, hx⟩ else none
  have hidx (x : M) : x ∈ O (idx x) := by
    dsimp only [idx]
    split_ifs with hx
    · exact (hOinside _ x).mpr
        ⟨hx, mem_baseSet_trivializationAt Model E.Fiber ⟨x, hx⟩⟩
    · exact fun hxK ↦ hx (hKU hxK)
  have hφidx (x : M) : φ (idx x) x (hidx x) = LinearEquiv.refl ℂ Model := by
    by_cases hx : x ∈ U
    · simp only [idx, dite_eq_left hx, φ]
      apply LinearEquiv.ext
      intro v
      exact (R ⟨x, hx⟩).apply_symm_apply v
    · simp only [idx, dite_eq_right hx, φ]
  -- The verified cocycle defines the actual total topology and native vector-bundle atlas.
  let Z : VectorBundleCore ℂ M Model (Option U) :=
    { baseSet := O
      isOpen_baseSet := hOopen
      indexAt := idx
      mem_baseSet_at := hidx
      coordChange := a
      coordChange_self := haSelf
      continuousOn_coordChange := fun i j ↦ (contMDiffOn_iff.mp (hAsmooth i j)).1
      coordChange_comp := haComp }
  let : ∀ x, NormedAddCommGroup (Z.Fiber x) := fun _ ↦ inferInstanceAs (NormedAddCommGroup Model)
  let : ∀ x, NormedSpace ℂ (Z.Fiber x) := fun _ ↦ inferInstanceAs (NormedSpace ℂ Model)
  let : IsSmoothComplexBundle (n := n) (r := E.rank) Z.Fiber := by
    constructor
    rintro _ _ ⟨i, rfl⟩ ⟨j, rfl⟩
    exact (hAsmooth i j).congr
      (fun x hx ↦ ContinuousLinearMap.ext (Z.localTriv_coordChange_eq i j hx))
  let G : SmoothFiniteComplexBundle (n := n) M := { rank := E.rank, Fiber := Z.Fiber }
  -- Each native core chart and inverse are the specified frame, after cancellation of R.
  have htriv (j : Option U) (x : M) (hx : x ∈ O j) (v : Model) :
      ((Z.localTriv j) ⟨x, v⟩).2 = φ j x hx v := by
    change a (idx x) j x v = _
    rw [ha (idx x) j x ⟨hidx x, hx⟩, hφidx]
    rfl
  have hsym (j : Option U) (x : M) (hx : x ∈ O j) (v : Model) :
      (Z.localTriv j).symmL ℂ x v = (φ j x hx).symm v := by
    rw [Z.localTriv_symmL hx]
    change a j (idx x) x v = _
    rw [ha j (idx x) x ⟨hx, hidx x⟩, hφidx]
    rfl
  let e (x : U) : E.Fiber x ≃ₗ[ℂ] G.Fiber x.val := R x
  let iU : C(U, M) := ContinuousMap.subtypeVal (U : Set M)
  have he : IsSmoothBundleMap (n := n) (r := E.rank) (q := G.rank) (M := U)
      (E := E.Fiber) (F := (iU : U → M) *ᵖ G.Fiber)
      (fun x ↦ (e x).toLinearMap) := by
    intro d₀ hd₀ f hf col
    let := hd₀
    rcases hf with ⟨f, hf, rfl⟩
    rcases hf with ⟨j, rfl⟩
    have hcol := ((ContinuousLinearMap.apply ℂ Model
      (EuclideanSpace.single col (1 : ℂ))).restrictScalars ℝ).contMDiff.comp_contMDiffOn
        (hT d₀ j)
    apply hcol.congr
    intro x hx
    change ((Z.localTriv j) ⟨x.val,
      R x (d₀.symmL ℂ x (EuclideanSpace.single col 1))⟩).2 = _
    rw [htriv j x.val hx.2, ← hTframe d₀ j x hx.1 hx.2]
    rfl
  -- The exterior map is the supplied exterior chart of this very same glued bundle.
  let σ (x : W) : G.Fiber x.val ≃ₗ[ℂ] Model := φ none x.val x.property
  let iW : C(W, M) := ContinuousMap.subtypeVal (W : Set M)
  have hσ : IsSmoothBundleMap (n := n) (r := G.rank) (q := E.rank) (M := W)
      (E := (iW : W → M) *ᵖ G.Fiber) (F := Bundle.Trivial W Model)
      (fun x ↦ (σ x).toLinearMap) := by
    refine isSmoothBundleMap_of_core_frame Z none W (fun _ hx ↦ hx) σ hAsmooth ?_
    intro j x hx v
    change φ none x.val x.property ((Z.localTriv j).symmL ℂ x.val v) = _
    rw [hsym j x.val hx]
    exact (ha j none x.val ⟨hx, x.property⟩ v).symm
  refine ⟨G, rfl, e, he, σ, hσ, ?_⟩
  intro x v
  change φ none x.val.val x.property (R x.val v) = τ x v
  rw [hφNone x, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]

end AtiyahSinger
