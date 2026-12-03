/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Topology.CompactSupportFunctoriality
public import LeanPool.AtiyahSinger.Topology.HermitianMetricPullback
public import LeanPool.AtiyahSinger.Topology.HermitianSupportedThom
public import LeanPool.AtiyahSinger.Topology.ThomPullbackBundles

/-!
# Naturality of the specified compact-support Thom operator

Public module ID: M2250.

The comparisons retain the original supported tensor operator, the existing
homeomorphism transport and the actual proper pullback on compact-support K
theory. Bundle isomorphisms use the already defined `Iso.totalHomeomorph`.
The base-change square uses the original total-space lift `(x,v) ↦ (f(x),v)`
and the metric evaluated at exactly f(x).

Sources: Karoubi IV.1.3 and IV.1.6--1.10 for the naturality of the exterior
construction, and Spin Geometry C.1/C.13 for the supported product. The explicit
proper-map square and arbitrary-metric isomorphism comparison are standard
construction arguments recorded here as project supplements; they are not
attributed to a separately numbered lemma on those pages. Metric independence
removes an auxiliary isometry condition. Properness remains necessary for the
compact-support pullbacks, including the total-space lift.
The isomorphism and proper-map comparisons use the original supported representatives.
-/

@[expose] public noncomputable section

namespace AtiyahSinger.ComplexBundle

section ExteriorFunctor

open Bundle

attribute [local instance] exteriorTopology exteriorParityTopology isFiniteRank_exteriorParity

/-- Exterior functoriality preserves the actual even and odd subspaces. -/
private theorem exterior_map_mem_evenOdd {V W : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] (f : V →ₗ[ℂ] W) (j : ZMod 2)
    (a : ExteriorAlgebra ℂ V) (ha : a ∈ CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ V) j) :
    ExteriorAlgebra.map f a ∈ CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ W) j := by
  induction a, ha using CliffordAlgebra.evenOdd_induction with
  | range_ι_pow a ha =>
    fin_cases j
    · change a ∈ (CliffordAlgebra.ι (0 : QuadraticForm ℂ V)).range ^ (0 : ℕ) at ha
      rw [pow_zero] at ha
      obtain ⟨z, rfl⟩ := Submodule.mem_one.mp ha
      change ExteriorAlgebra.map f (algebraMap ℂ (ExteriorAlgebra ℂ V) z) ∈
        CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ W) 0
      simpa only [AlgHom.commutes] using
        (SetLike.algebraMap_mem_graded
          (CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ W)) z)
    · change a ∈ (CliffordAlgebra.ι (0 : QuadraticForm ℂ V)).range ^ (1 : ℕ) at ha
      rw [pow_one] at ha
      obtain ⟨v, rfl⟩ := ha
      change ExteriorAlgebra.map f (ExteriorAlgebra.ι ℂ v) ∈
        CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ W) 1
      rw [ExteriorAlgebra.map_apply_ι]
      exact CliffordAlgebra.ι_mem_evenOdd_one (0 : QuadraticForm ℂ W) (f v)
  | add a b ha hb hia hib =>
    simpa only [map_add] using (CliffordAlgebra.evenOdd _ _).add_mem hia hib
  | ι_mul_ι_mul v w a ha hia =>
    simpa only [map_mul, ExteriorAlgebra.map_apply_ι, zero_add] using
      SetLike.mul_mem_graded
        (CliffordAlgebra.ι_mul_ι_mem_evenOdd_zero (0 : QuadraticForm ℂ W) (f v) (f w)) hia

variable {X : Type*} [TopologicalSpace X]
  {E : X → Type*} [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
  [TopologicalSpace (TotalSpace Unit E)] [IsFiniteRank E]
  {F : X → Type*} [∀ x, AddCommGroup (F x)] [∀ x, Module ℂ (F x)]
  [TopologicalSpace (TotalSpace Unit F)] [IsFiniteRank F]

/-- The exterior functor induces the continuous isomorphism on each parity bundle. -/
private theorem exists_exteriorParity_iso (e : Iso E F) (i : ZMod 2) :
    ∃ u : Iso (fun x ↦ CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ (E x)) i)
        (fun x ↦ CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ (F x)) i),
      ∀ x w, (u.linearEquiv x w).val =
        ExteriorAlgebra.map (e.linearEquiv x).toLinearMap w.val := by
  classical
  -- The map of exterior algebras retains every original finite wedge generator.
  have hcontinuous : Continuous (fun z : TotalSpace Unit (fun x ↦ ExteriorAlgebra ℂ (E x)) ↦
      (⟨z.proj, ExteriorAlgebra.map (e.linearEquiv z.proj).toLinearMap z.snd⟩ :
        TotalSpace Unit (fun x ↦ ExteriorAlgebra ℂ (F x)))) := by
    apply continuous_iSup_dom.mpr
    intro m
    apply continuous_iSup_dom.mpr
    intro k
    apply continuous_coinduced_dom.mpr
    let D := TotalSpace Unit (fun x : X ↦
      (Fin m → ℂ) × (∀ j : Fin m, Fin (k j) → E x))
    let D' := TotalSpace Unit (fun x : X ↦
      (Fin m → ℂ) × (∀ j : Fin m, Fin (k j) → F x))
    let : TopologicalSpace D := TopologicalSpace.induced
      (fun z : D ↦ (z.proj, z.snd.1,
        fun j l ↦ (⟨z.proj, z.snd.2 j l⟩ : TotalSpace Unit E))) inferInstance
    let : TopologicalSpace D' := TopologicalSpace.induced
      (fun z : D' ↦ (z.proj, z.snd.1,
        fun j l ↦ (⟨z.proj, z.snd.2 j l⟩ : TotalSpace Unit F))) inferInstance
    have hd : Continuous (fun z : D ↦ (z.proj, z.snd.1,
        fun j l ↦ (⟨z.proj, z.snd.2 j l⟩ : TotalSpace Unit E))) :=
      continuous_induced_dom
    let lift : D → D' := fun z ↦
      ⟨z.proj, z.snd.1, fun j l ↦ e.linearEquiv z.proj (z.snd.2 j l)⟩
    have hlift : Continuous lift := by
      apply continuous_induced_rng.mpr
      exact hd.fst.prodMk (hd.snd.fst.prodMk
        (continuous_pi fun j ↦ continuous_pi fun l ↦
          e.continuous_total.comp
            ((continuous_apply l).comp ((continuous_apply j).comp hd.snd.snd))))
    have hwedge : Continuous (fun z : D' ↦ (⟨z.proj,
        ∑ j : Fin m, z.snd.1 j • ExteriorAlgebra.ιMulti ℂ (k j) (z.snd.2 j)⟩ :
          TotalSpace Unit (fun x ↦ ExteriorAlgebra ℂ (F x)))) :=
      continuous_iSup_rng (i := m) (continuous_iSup_rng (i := k) continuous_coinduced_rng)
    convert hwedge.comp hlift using 1
    funext z
    simp [Function.comp_def, lift, map_sum, map_smul, ExteriorAlgebra.map_apply_ιMulti]
  -- Exterior functoriality preserves parity, including the scalar and zero-rank cases.
  let P : X → Type _ := fun x ↦ CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ (E x)) i
  let Q : X → Type _ := fun x ↦ CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ (F x)) i
  let L (x : X) : P x ≃ₗ[ℂ] Q x :=
    { toFun a := ⟨ExteriorAlgebra.map (e.linearEquiv x).toLinearMap a.val,
        exterior_map_mem_evenOdd _ _ _ a.property⟩
      invFun b := ⟨ExteriorAlgebra.map (e.linearEquiv x).symm.toLinearMap b.val,
        exterior_map_mem_evenOdd _ _ _ b.property⟩
      left_inv := by
        intro a
        apply Subtype.ext
        change ExteriorAlgebra.map (e.linearEquiv x).symm.toLinearMap
          (ExteriorAlgebra.map (e.linearEquiv x).toLinearMap a.val) = a.val
        rw [← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map, LinearEquiv.symm_comp,
          ExteriorAlgebra.map_id]
        rfl
      right_inv := by
        intro b
        apply Subtype.ext
        change ExteriorAlgebra.map (e.linearEquiv x).toLinearMap
          (ExteriorAlgebra.map (e.linearEquiv x).symm.toLinearMap b.val) = b.val
        rw [← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map, LinearEquiv.comp_symm,
          ExteriorAlgebra.map_id]
        rfl
      map_add' := by intros; apply Subtype.ext; exact map_add _ _ _
      map_smul' := by intros; apply Subtype.ext; exact map_smul _ _ _ }
  -- The parity topologies are induced from these same exterior total spaces.
  let H : Hom P Q :=
    { linearMap x := (L x).toLinearMap
      continuous_total := by
        apply continuous_induced_rng.mpr
        have hinc : Continuous (fun z : TotalSpace Unit P ↦
            (⟨z.proj, z.snd.val⟩ : TotalSpace Unit (fun x ↦ ExteriorAlgebra ℂ (E x)))) :=
          continuous_induced_dom
        exact hcontinuous.comp hinc }
  exact ⟨H.toIso (fun x ↦ (L x).bijective), fun _ _ ↦ rfl⟩

end ExteriorFunctor


section SupportedThomPullback

open Bundle
open scoped TensorProduct unitInterval

attribute [local instance] sumTopology isFiniteRank_sum tensorTopology isFiniteRank_tensor
  exteriorTopology exteriorParityTopology isFiniteRank_exteriorParity isFiniteRank_pullback
  t2Space_totalSpace locallyCompactSpace_totalSpace

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [LocallyCompactSpace X] [T2Space X] [LocallyCompactSpace Y] [T2Space Y]

universe fiber

omit [LocallyCompactSpace X] [T2Space X] [LocallyCompactSpace Y] [T2Space Y] in
private theorem cutoffLinearMap_pullback_on_fiber
    {E F : Y → Type*}
    [∀ y, AddCommGroup (E y)] [∀ y, Module ℂ (E y)] [TopologicalSpace (TotalSpace Unit E)]
    [∀ y, AddCommGroup (F y)] [∀ y, Module ℂ (F y)] [TopologicalSpace (TotalSpace Unit F)]
    (a : CompactSupportTriple E F) (f : C(X, Y)) (hf : IsProperMap f)
    (ρ : C(Y, I)) (x : X) :
    (a.pullback f hf).cutoffLinearMap (ρ.comp f) x = a.cutoffLinearMap ρ (f x) := by
  apply LinearMap.ext
  intro v
  by_cases hx : f x ∈ a.control
  · exact ((a.pullback f hf).cutoffLinearMap_apply_of_mem (ρ.comp f) x hx v).trans
      (a.cutoffLinearMap_apply_of_mem ρ (f x) hx v).symm
  · have hboundary := RelativeTriple.pullback_apply a.boundary f ⟨x, hx⟩ v
    exact ((a.pullback f hf).cutoffLinearMap_apply_of_not_mem (ρ.comp f) x hx v).trans
      ((congrArg (((ρ (f x) : ℝ) : ℂ) • ·) hboundary).trans
        (a.cutoffLinearMap_apply_of_not_mem ρ (f x) hx v).symm)

omit [LocallyCompactSpace X] [T2Space X] [LocallyCompactSpace Y] [T2Space Y] in
private theorem cutoffLinearMap_inverse_pullback_on_fiber
    {E F : Y → Type*}
    [∀ y, AddCommGroup (E y)] [∀ y, Module ℂ (E y)] [TopologicalSpace (TotalSpace Unit E)]
    [∀ y, AddCommGroup (F y)] [∀ y, Module ℂ (F y)] [TopologicalSpace (TotalSpace Unit F)]
    (a : CompactSupportTriple E F) (f : C(X, Y)) (hf : IsProperMap f)
    (ρ : C(Y, I)) (x : X) :
    (a.pullback f hf).inverse.cutoffLinearMap (ρ.comp f) x =
      a.inverse.cutoffLinearMap ρ (f x) := by
  apply LinearMap.ext
  intro v
  by_cases hx : f x ∈ a.control
  · exact ((a.pullback f hf).inverse.cutoffLinearMap_apply_of_mem (ρ.comp f) x hx v).trans
      (a.inverse.cutoffLinearMap_apply_of_mem ρ (f x) hx v).symm
  · have heq : (a.boundary.pullback f).linearEquiv ⟨x, hx⟩ = a.boundary.linearEquiv ⟨f x, hx⟩ :=
      LinearEquiv.ext (RelativeTriple.pullback_apply a.boundary f ⟨x, hx⟩)
    refine ((a.pullback f hf).inverse.cutoffLinearMap_apply_of_not_mem (ρ.comp f) x hx v).trans ?_
    refine (congrArg (fun e ↦ ((ρ (f x) : ℝ) : ℂ) • e.symm v) heq).trans ?_
    exact (a.inverse.cutoffLinearMap_apply_of_not_mem ρ (f x) hx v).symm

private theorem supportedThomProductClass_pullback
    (J : Y → Type fiber) [hN : ∀ y, NormedAddCommGroup (J y)] [hI : ∀ y, InnerProductSpace ℂ (J y)]
    [TopologicalSpace (TotalSpace Unit J)] [IsFiniteRank J]
    (hY : Continuous (fun z : TotalSpace Unit (J ×ᵇ J) ↦ inner ℂ z.snd.1 z.snd.2))
    (f : C(X, Y)) (hf : IsProperMap f)
    (hX : Continuous (fun z : TotalSpace Unit ((f *ᵖ J) ×ᵇ (f *ᵖ J)) ↦
      inner ℂ (show J (f z.proj) from z.snd.1) z.snd.2))
    (a : SupportBundleTriple Y) (ρ : C(Y, I)) (U : Set Y) (hU : IsOpen U)
    (hcontrol : a.datum.control ⊆ U) (hzero : ∀ y ∈ U, ρ y = 0)
    (L : Set Y) (hL : IsCompact L) (hone : ∀ y ∉ L, ρ y = 1) :
    let : ∀ x, NormedAddCommGroup ((f *ᵖ J) x) := fun x ↦
      hN (f x)
    let : ∀ x, InnerProductSpace ℂ ((f *ᵖ J) x) := fun x ↦
      hI (f x)
    let : ∀ x, AddCommGroup ((f *ᵖ J) x) := fun x ↦
      (hN (f x)).toAddCommGroup
    let : ∀ x, AddCommMonoid ((f *ᵖ J) x) := fun x ↦
      (hN (f x)).toAddCommGroup.toAddCommMonoid
    let : ∀ x, Module ℂ ((f *ᵖ J) x) := fun x ↦
      (hI (f x)).toModule
    let : IsFiniteRank (f *ᵖ J) := isFiniteRank_pullback (E := J) f
    supportedThomProductClass (f *ᵖ J) hX (a.pullback f hf) (ρ.comp f)
        (f ⁻¹' U) (hU.preimage f.continuous) (fun _ hx ↦ hcontrol hx)
        (fun x hx ↦ hzero (f x) hx) (f ⁻¹' L) (hf.isCompact_preimage hL)
        (fun x hx ↦ hone (f x) hx) =
      compactSupportKZeroPullback (pullbackTotalMap J f) ((pullbackTotalMap_properties J f).1 hf)
        (supportedThomProductClass J hY a ρ U hU hcontrol hzero L hL hone) := by
  let : ∀ x, NormedAddCommGroup ((f *ᵖ J) x) := fun x ↦
    hN (f x)
  let : ∀ x, InnerProductSpace ℂ ((f *ᵖ J) x) := fun x ↦
    hI (f x)
  let sourceGroups (x : X) : AddCommGroup ((f *ᵖ J) x) :=
    (hN (f x)).toAddCommGroup
  let sourceScalars (x : X) : @Module ℂ ((f *ᵖ J) x) _ (sourceGroups x).toAddCommMonoid :=
    (hI (f x)).toModule
  let : ∀ x, AddCommGroup ((f *ᵖ J) x) := fun x ↦
    (hN (f x)).toAddCommGroup
  let : ∀ x, AddCommMonoid ((f *ᵖ J) x) := fun x ↦
    (hN (f x)).toAddCommGroup.toAddCommMonoid
  let : ∀ x, Module ℂ ((f *ᵖ J) x) := fun x ↦
    (hI (f x)).toModule
  let : ∀ x, AddCommGroup ((f *ᵖ J) x) := pullbackAddCommGroup (E := J) f
  let : ∀ x, AddCommMonoid ((f *ᵖ J) x) := instAddCommMonoidPullback J f
  let : ∀ x, Module ℂ ((f *ᵖ J) x) := instModulePullback ℂ J f
  let rankPullback : @IsFiniteRank X _ (f *ᵖ J) sourceGroups sourceScalars _ :=
    isFiniteRank_pullback (E := J) f
  let q := pullbackTotalMap J f
  have hq : IsProperMap q := (pullbackTotalMap_properties J f).1 hf
  let ρ' := ρ.comp f
  have hU' : IsOpen (f ⁻¹' U) := hU.preimage f.continuous
  have hcontrol' : (a.pullback f hf).datum.control ⊆ f ⁻¹' U := fun _ hx ↦ hcontrol hx
  have hzero' : ∀ x ∈ f ⁻¹' U, ρ' x = 0 := fun x hx ↦ hzero (f x) hx
  have hL' : IsCompact (f ⁻¹' L) := hf.isCompact_preimage hL
  have hone' : ∀ x ∉ f ⁻¹' L, ρ' x = 1 := fun x hx ↦ hone (f x) hx
  let pY : C(TotalSpace Unit J, Y) := ⟨π Unit J, continuous_proj⟩
  let pX : C(TotalSpace Unit (f *ᵖ J), X) := ⟨π Unit (f *ᵖ J), continuous_proj⟩
  let S := thomTensorFamily J a.source a.target
  let T := thomTensorFamily J a.target a.source
  let left := a.source.pullback f
  let right := a.target.pullback f
  let S' := @thomTensorFamily X _ (f *ᵖ J) sourceGroups sourceScalars left right
  let T' := @thomTensorFamily X _ (f *ᵖ J) sourceGroups sourceScalars right left
  let : TopologicalSpace (TotalSpace Unit S') :=
    @thomTensorTopology X _ (f *ᵖ J) sourceGroups sourceScalars _ left right
  let : TopologicalSpace (TotalSpace Unit T') :=
    @thomTensorTopology X _ (f *ᵖ J) sourceGroups sourceScalars _ right left
  let : TopologicalSpace (TotalSpace Unit S) := thomTensorTopology J a.source a.target
  let : TopologicalSpace (TotalSpace Unit T) := thomTensorTopology J a.target a.source
  let : IsFiniteRank S' :=
    @thomTensorRank X _ (f *ᵖ J) sourceGroups sourceScalars _ rankPullback left right
  let : IsFiniteRank T' :=
    @thomTensorRank X _ (f *ᵖ J) sourceGroups sourceScalars _ rankPullback right left
  let : IsFiniteRank S := thomTensorRank J a.source a.target
  let : IsFiniteRank T := thomTensorRank J a.target a.source
  let : IsFiniteRank ((π Unit J) *ᵖ S) := isFiniteRank_pullback (E := S) pY
  let : IsFiniteRank ((π Unit J) *ᵖ T) := isFiniteRank_pullback (E := T) pY
  let : IsFiniteRank ((π Unit (f *ᵖ J)) *ᵖ S') := isFiniteRank_pullback (E := S') pX
  let : IsFiniteRank ((π Unit (f *ᵖ J)) *ᵖ T') := isFiniteRank_pullback (E := T') pX
  let : IsFiniteRank ((pullbackTotalMap J f) *ᵖ ((π Unit J) *ᵖ S)) :=
    isFiniteRank_pullback (E := pY *ᵖ S) q
  let : IsFiniteRank ((pullbackTotalMap J f) *ᵖ ((π Unit J) *ᵖ T)) :=
    isFiniteRank_pullback (E := pY *ᵖ T) q
  -- Retain each specified tensor symbol as a function on its own original total space.
  let phiX (z : TotalSpace Unit (f *ᵖ J)) (w : S' z.proj) : T' z.proj :=
    thomTensorSymbol (F := a.source.Fiber (f z.proj))
      (G := a.target.Fiber (f z.proj)) (V := J (f z.proj))
      (show a.source.Fiber (f z.proj) →ₗ[ℂ] a.target.Fiber (f z.proj) from
        (a.pullback f hf).datum.cutoffLinearMap ρ' z.proj)
      (show a.target.Fiber (f z.proj) →ₗ[ℂ] a.source.Fiber (f z.proj) from
        (a.pullback f hf).datum.inverse.cutoffLinearMap ρ' z.proj)
      (show J (f z.proj) from z.snd) w
  let phiY (z : TotalSpace Unit J) (w : S z.proj) : T z.proj :=
    thomTensorSymbol (F := a.source.Fiber z.proj) (G := a.target.Fiber z.proj)
      (V := J z.proj) (a.datum.cutoffLinearMap ρ z.proj)
      (a.datum.inverse.cutoffLinearMap ρ z.proj) z.snd w
  -- The original cutoff and its inverse pull back through the same boundary equivalence.
  let datum := (a.pullback f hf).datum
  have hd (x : X) : datum.cutoffLinearMap ρ' x = a.datum.cutoffLinearMap ρ (f x) :=
    cutoffLinearMap_pullback_on_fiber a.datum f hf ρ x
  have hd' (x : X) : datum.inverse.cutoffLinearMap ρ' x =
      a.datum.inverse.cutoffLinearMap ρ (f x) :=
    cutoffLinearMap_inverse_pullback_on_fiber a.datum f hf ρ x
  -- The two pulled-back cutoff maps identify the same four-block Thom symbol.
  have hsymbol (z : TotalSpace Unit (f *ᵖ J)) (w : S' z.proj) :
      phiX z w = phiY (q z) w := by
    exact congrArg₂ (fun (d : a.source.Fiber (f z.proj) →ₗ[ℂ] a.target.Fiber (f z.proj))
        (d' : a.target.Fiber (f z.proj) →ₗ[ℂ] a.source.Fiber (f z.proj)) ↦
      thomTensorSymbol (F := a.source.Fiber (f z.proj))
        (G := a.target.Fiber (f z.proj)) (V := J (f z.proj)) d d'
        (show J (f z.proj) from z.snd) w) (hd z.proj) (hd' z.proj)
  -- Save the actual boundary formulas on their specified fibers.
  let A : CompactSupportTriple ((π Unit (f *ᵖ J)) *ᵖ S') ((π Unit (f *ᵖ J)) *ᵖ T') :=
    @supportedThomTriple X _ _ (f *ᵖ J) _ _ _ rankPullback hX (a.pullback f hf) ρ' (f ⁻¹' U) hU'
      hcontrol' hzero' (f ⁻¹' L) hL' hone'
  let B : CompactSupportTriple ((π Unit J) *ᵖ S) ((π Unit J) *ᵖ T) :=
    supportedThomTriple J hY a ρ U hU hcontrol hzero L hL hone
  have hAvalue (z : TotalSpace Unit (f *ᵖ J)) (hz : z ∉ A.control) (w : S' z.proj) :
      A.boundary.linearEquiv ⟨z, hz⟩ w = phiX z w := rfl
  have hBvalue (y : TotalSpace Unit J) (hy : y ∉ B.control) (w : S y.proj) :
      B.boundary.linearEquiv ⟨y, hy⟩ w = phiY y w := rfl
  change A.compactSupportClass = compactSupportKZeroPullback q hq B.compactSupportClass
  rw [← B.compactSupportClass_pullback q hq]
  -- The original tensor comparison has definitionally identical inherited structures.
  obtain ⟨u, hu⟩ := thomTensor_totalPullback_comparison_on_original_fibers J a.source a.target f
  obtain ⟨v, hv⟩ := thomTensor_totalPullback_comparison_on_original_fibers J a.target a.source f
  let K := A.control
  have hK : IsCompact K := A.isCompact_control
  have hB : (B.pullback q hq).control ⊆ K := fun _ hz ↦ hz
  clear_value A B
  refine CompactSupportTriple.compactSupportClass_eq_of_boundary_restrictions
    (E := pX *ᵖ S') (F := pX *ᵖ T') (G := q *ᵖ ((π Unit J) *ᵖ S)) (H := q *ᵖ ((π Unit J) *ᵖ T))
    A (B.pullback q hq) ?_ ?_ K hK (Set.Subset.refl _) hB ?_
  · exact u
  · exact v
  · intro z w
    let zb : (B.controlᶜ : Set (TotalSpace Unit J)) :=
      ⟨q z.val, fun hz ↦ z.property (hB hz)⟩
    have hraw := (hAvalue z.val z.property w).trans
      ((hsymbol z.val w).trans (hBvalue (q z.val) zb.property w).symm)
    refine (eq_of_heq (hv z.val _)).trans ?_
    refine hraw.trans ?_
    have hc := congrArg (B.boundary.linearEquiv zb) (eq_of_heq (hu z.val w)).symm
    have hp := RelativeTriple.pullback_apply B.boundary q
      ⟨z.val, fun hz ↦ z.property (hB hz)⟩ (u.linearEquiv z.val w)
    exact hc.trans hp.symm

-- Normalize the original pullback metrics and four-block exterior tensor symbols.
/-- Proper base-change naturality of the supported Thom operator with specified pairings.
The normed fiber structures are pulled back from the given bundle. -/
private theorem supportedThomHom_pullback_of_continuous_pairing
    (J : Y → Type fiber) [hN : ∀ y, NormedAddCommGroup (J y)] [hI : ∀ y, InnerProductSpace ℂ (J y)]
    [TopologicalSpace (TotalSpace Unit J)] [IsFiniteRank J]
    (hY : Continuous (fun z : TotalSpace Unit (J ×ᵇ J) ↦ inner ℂ z.snd.1 z.snd.2))
    (f : C(X, Y)) (hf : IsProperMap f)
    (hX : Continuous (fun z : TotalSpace Unit ((f *ᵖ J) ×ᵇ (f *ᵖ J)) ↦
      inner ℂ (show J (f z.proj) from z.snd.1) z.snd.2)) :
    let : ∀ x, NormedAddCommGroup ((f *ᵖ J) x) := fun x ↦
      hN (f x)
    let : ∀ x, InnerProductSpace ℂ ((f *ᵖ J) x) := fun x ↦
      hI (f x)
    let : ∀ x, AddCommGroup ((f *ᵖ J) x) := fun x ↦
      (hN (f x)).toAddCommGroup
    let : ∀ x, AddCommMonoid ((f *ᵖ J) x) := fun x ↦
      (hN (f x)).toAddCommGroup.toAddCommMonoid
    let : ∀ x, Module ℂ ((f *ᵖ J) x) := fun x ↦
      (hI (f x)).toModule
    let : IsFiniteRank (f *ᵖ J) := isFiniteRank_pullback (E := J) f
    (supportedThomHom (f *ᵖ J) hX).comp (compactSupportKZeroPullback f hf) =
      (compactSupportKZeroPullback (pullbackTotalMap J f)
        ((pullbackTotalMap_properties J f).1 hf)).comp (supportedThomHom J hY) := by
  /- Stage 1: the specified total lift is proper by base change; it is not the
  bundle projection. Fix an original support triple on Y and one admissible
  cutoff rho, neighborhood U and compact enlarged control L. Properness of f
  makes both inverse-image compact controls compact. On X use exactly rho o f,
  the inverse image of U and the inverse image of L, so the two reciprocal
  cutoff maps are precisely the original maps evaluated at f(x).
  Stage 2: the pulled-back metric has the original form h_{f(x)} on the same
  vector v. The canonical vector-preserving exterior, parity, tensor and sum
  pullback identifications carry every block and its denominator to the same
  original formula. Pulling the zero section over L back by the actual total
  lift gives exactly the zero section over the inverse image of L.
  Stage 3: apply the original support-class proper-pullback comparison to this
  same tensor triple. Its canonical bundle identifications yield equality of
  the two displayed values on each original support representative. Their
  surjectivity gives the homomorphism square. The pullback on compact-support K
  theory still requires proper f; arbitrary continuous f is used only for the
  metric construction and cannot be substituted in this theorem. -/
  let : ∀ x, NormedAddCommGroup ((f *ᵖ J) x) := fun x ↦
    hN (f x)
  let : ∀ x, InnerProductSpace ℂ ((f *ᵖ J) x) := fun x ↦
    hI (f x)
  let : ∀ x, AddCommGroup ((f *ᵖ J) x) := fun x ↦
    (hN (f x)).toAddCommGroup
  let : ∀ x, AddCommMonoid ((f *ᵖ J) x) := fun x ↦
    (hN (f x)).toAddCommGroup.toAddCommMonoid
  let : ∀ x, Module ℂ ((f *ᵖ J) x) := fun x ↦
    (hI (f x)).toModule
  let : IsFiniteRank (f *ᵖ J) := isFiniteRank_pullback (E := J) f
  change (supportedThomHom (f *ᵖ J) hX).comp (compactSupportKZeroPullback f hf) =
    (compactSupportKZeroPullback (pullbackTotalMap J f)
      ((pullbackTotalMap_properties J f).1 hf)).comp (supportedThomHom J hY)
  apply AddMonoidHom.ext
  intro x
  obtain ⟨a, rfl⟩ := supportBundleTriple_compactSupportClass_surjective x
  obtain ⟨U, hU, hcontrol, L, hL, _hUL, ρ, hzero, hone⟩ :=
    exists_time_cutoff a.datum.control a.datum.isCompact_control
  let q := pullbackTotalMap J f
  have hq : IsProperMap q := (pullbackTotalMap_properties J f).1 hf
  let ρ' := ρ.comp f
  have hU' : IsOpen (f ⁻¹' U) := hU.preimage f.continuous
  have hcontrol' : (a.pullback f hf).datum.control ⊆ f ⁻¹' U := fun _ hx ↦ hcontrol hx
  have hzero' : ∀ x ∈ f ⁻¹' U, ρ' x = 0 := fun x hx ↦ hzero (f x) hx
  have hL' : IsCompact (f ⁻¹' L) := hf.isCompact_preimage hL
  have hone' : ∀ x ∉ f ⁻¹' L, ρ' x = 1 := fun x hx ↦ hone (f x) hx
  change (supportedThomHom (f *ᵖ J) hX) (compactSupportKZeroPullback f hf a.compactSupportClass) =
    compactSupportKZeroPullback q hq ((supportedThomHom J hY) a.compactSupportClass)
  rw [← a.compactSupportClass_pullback f hf]
  rw [supportedThomHom_class (f *ᵖ J) hX
    (a.pullback f hf) ρ' (f ⁻¹' U) hU' hcontrol' hzero' (f ⁻¹' L) hL' hone',
    supportedThomHom_class J hY a ρ U hU hcontrol hzero L hL hone]
  exact supportedThomProductClass_pullback J hY f hf hX a ρ U hU hcontrol hzero L hL hone


end SupportedThomPullback

end AtiyahSinger.ComplexBundle

namespace AtiyahSinger.ComplexBundle.ContinuousHermitianMetric

open Bundle
open scoped TensorProduct unitInterval

attribute [local instance] sumTopology isFiniteRank_sum tensorTopology isFiniteRank_tensor
  exteriorTopology exteriorParityTopology isFiniteRank_exteriorParity isFiniteRank_pullback
  t2Space_totalSpace locallyCompactSpace_totalSpace

section BundleIso

variable {X : Type*} [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X]
  {E : X → Type*} [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
  [TopologicalSpace (TotalSpace Unit E)] [IsFiniteRank E]
  {F : X → Type*} [∀ x, AddCommGroup (F x)] [∀ x, Module ℂ (F x)]
  [TopologicalSpace (TotalSpace Unit F)] [IsFiniteRank F]

omit [LocallyCompactSpace X] [T2Space X] [IsFiniteRank F] in
private theorem exists_transportedMetric (hF : ContinuousHermitianMetric F) (e : Iso E F) :
    ∃ ht : ContinuousHermitianMetric E, ∀ x (u v : E x),
      (ht.toCore x).inner u v =
        (hF.toCore x).inner (e.linearEquiv x u) (e.linearEquiv x v) := by
  -- Pull back each original Hermitian form by the same specified fiber isomorphism.
  let ht : ContinuousHermitianMetric E :=
    { toCore := fun x ↦
        { inner := fun u v ↦
            (hF.toCore x).inner (e.linearEquiv x u) (e.linearEquiv x v)
          conj_inner_symm u v := (hF.toCore x).conj_inner_symm _ _
          re_inner_nonneg v := (hF.toCore x).re_inner_nonneg _
          add_left u v w := by
            rw [(e.linearEquiv x).map_add, (hF.toCore x).add_left]
          smul_left u v c := by
            rw [(e.linearEquiv x).map_smul, (hF.toCore x).smul_left]
          definite v hv := by
            apply (e.linearEquiv x).injective
            simpa only [map_zero] using (hF.toCore x).definite _ hv }
      continuous_pairing := by
        -- The original sum topology tests continuity on its two total-space projections.
        let pairMap : TotalSpace Unit (E ×ᵇ E) → TotalSpace Unit (F ×ᵇ F) :=
          fun z ↦ ⟨z.proj, e.linearEquiv z.proj z.snd.1,
            e.linearEquiv z.proj z.snd.2⟩
        have hpair : Continuous pairMap := by
          apply continuous_induced_rng.mpr
          exact (e.continuous_total.comp (continuous_sum_fst (E := E) (F := E))).prodMk
            (e.continuous_total.comp (continuous_sum_snd (E := E) (F := E)))
        exact hF.continuous_pairing.comp hpair
      isFiniteRank := inferInstance }
  exact ⟨ht, fun _ _ _ ↦ rfl⟩

omit [LocallyCompactSpace X] [T2Space X] in
private theorem exists_thomTensor_totalIso (e : Iso E F) (J K : FiniteBundle X)
    (u : ∀ i : ZMod 2,
      Iso (fun x ↦ CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ (E x)) i)
        (fun x ↦ CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ (F x)) i)) :
    let q : C(TotalSpace Unit F, TotalSpace Unit E) :=
      ⟨e.totalHomeomorph.symm, e.totalHomeomorph.symm.continuous⟩
    ∃ b : Iso (q *ᵖ ((π Unit E) *ᵖ fun x : X ↦
        (J.Fiber x ⊗[ℂ] CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ (E x)) 0) ×
          (K.Fiber x ⊗[ℂ] CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ (E x)) 1)))
      ((π Unit F) *ᵖ fun x : X ↦
        (J.Fiber x ⊗[ℂ] CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ (F x)) 0) ×
          (K.Fiber x ⊗[ℂ] CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ (F x)) 1)),
      ∀ z w, b.linearEquiv z w =
        ((TensorProduct.congr (LinearEquiv.refl ℂ (J.Fiber z.proj))
          ((u 0).linearEquiv z.proj)).prodCongr
            (TensorProduct.congr (LinearEquiv.refl ℂ (K.Fiber z.proj))
              ((u 1).linearEquiv z.proj))) w := by
  let q : C(TotalSpace Unit F, TotalSpace Unit E) :=
    ⟨e.totalHomeomorph.symm, e.totalHomeomorph.symm.continuous⟩
  let pE : C(TotalSpace Unit E, X) := ⟨π Unit E, continuous_proj⟩
  let pF : C(TotalSpace Unit F, X) := ⟨π Unit F, continuous_proj⟩
  let S : X → Type _ := fun x ↦
    (J.Fiber x ⊗[ℂ] CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ (E x)) 0) ×
      (K.Fiber x ⊗[ℂ] CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ (E x)) 1)
  let c := ((Iso.refl J.Fiber).tensor (u 0)).sum ((Iso.refl K.Fiber).tensor (u 1))
  let a := pullbackCompIso (E := S) pE q
  let b := a.trans (c.pullback pF)
  refine ⟨b, ?_⟩
  intro z w
  change c.linearEquiv z.proj (a.linearEquiv z w) = _
  have ha : a.linearEquiv z w = w := pullbackCompIso_apply (E := S) pE q z w
  rw [ha]
  rfl

private theorem thomTensorSymbol_intertwine
    {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    {J K : Type*} [AddCommGroup J] [Module ℂ J] [AddCommGroup K] [Module ℂ K]
    (l : V ≃ₗ[ℂ] W)
    (u : ∀ i : ZMod 2, CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ V) i ≃ₗ[ℂ]
      CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ W) i)
    (hl : ∀ v w, inner ℂ (l v) (l w) = inner ℂ v w)
    (hu : ∀ i a, (u i a).val = ExteriorAlgebra.map l.toLinearMap a.val)
    (d : J →ₗ[ℂ] K) (d' : K →ₗ[ℂ] J) (v : V) :
    ((TensorProduct.congr (LinearEquiv.refl ℂ K) (u 0)).prodCongr
      (TensorProduct.congr (LinearEquiv.refl ℂ J) (u 1))).toLinearMap.comp
      (thomTensorSymbol d d' v) =
      (thomTensorSymbol d d' (l v)).comp
        ((TensorProduct.congr (LinearEquiv.refl ℂ J) (u 0)).prodCongr
          (TensorProduct.congr (LinearEquiv.refl ℂ K) (u 1))).toLinearMap := by
  -- Contraction is natural for the pulled-back covector before using the isometry.
  have hcontract (f : V →ₗ[ℂ] W) (c : Module.Dual ℂ W) (a : ExteriorAlgebra ℂ V) :
      CliffordAlgebra.contractLeft c (ExteriorAlgebra.map f a) =
        ExteriorAlgebra.map f (CliffordAlgebra.contractLeft (c.comp f) a) := by
    induction a using CliffordAlgebra.left_induction with
    | algebraMap r =>
      simp only [AlgHom.commutes, CliffordAlgebra.contractLeft_algebraMap, map_zero]
    | add a b ha hb => simp only [map_add, ha, hb]
    | ι_mul w a ha =>
      rw [map_mul, ExteriorAlgebra.map_apply_ι, CliffordAlgebra.contractLeft_ι_mul,
        CliffordAlgebra.contractLeft_ι_mul, map_sub, map_smul, map_mul,
        ExteriorAlgebra.map_apply_ι, ha]
      rfl
  have hc : (innerₛₗ ℂ (l v)).comp l.toLinearMap = innerₛₗ ℂ v := by
    ext w
    exact hl v w
  have hsymbol (a : ExteriorAlgebra ℂ V) :
      ExteriorAlgebra.map l.toLinearMap (cliffordSymbol v a) =
        cliffordSymbol (l v) (ExteriorAlgebra.map l.toLinearMap a) := by
    change ExteriorAlgebra.map l.toLinearMap
      (ExteriorAlgebra.ι ℂ v * a - CliffordAlgebra.contractLeft (innerₛₗ ℂ v) a) =
      ExteriorAlgebra.ι ℂ (l v) * ExteriorAlgebra.map l.toLinearMap a -
        CliffordAlgebra.contractLeft (innerₛₗ ℂ (l v)) (ExteriorAlgebra.map l.toLinearMap a)
    rw [map_sub, map_mul, ExteriorAlgebra.map_apply_ι, hcontract, hc]
    rfl
  have h₀ (a : CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ V) 0) :
      u 1 (cliffordSymbolParity v 0 a) = cliffordSymbolParity (l v) 0 (u 0 a) := by
    apply Subtype.ext
    rw [hu]
    change ExteriorAlgebra.map l.toLinearMap (cliffordSymbol v a.val) =
      cliffordSymbol (l v) (u 0 a).val
    rw [hu, hsymbol]
  have h₁ (a : CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ V) 1) :
      u 0 (cliffordSymbolParity v 1 a) = cliffordSymbolParity (l v) 1 (u 1 a) := by
    apply Subtype.ext
    rw [hu]
    change ExteriorAlgebra.map l.toLinearMap (cliffordSymbol v a.val) =
      cliffordSymbol (l v) (u 1 a).val
    rw [hu, hsymbol]
  -- Pure tensors expose the four original matrix blocks and the two parity intertwiners.
  apply LinearMap.prod_ext <;> apply TensorProduct.ext' <;> intro a b <;> apply Prod.ext <;>
    simp only [LinearMap.comp_apply, thomTensorSymbol, LinearMap.prod_apply,
      Function.prod_apply, LinearMap.coprod_apply, LinearMap.neg_apply,
      LinearMap.inl_apply, LinearMap.inr_apply, TensorProduct.map_tmul,
      LinearMap.id_apply, LinearEquiv.coe_coe, LinearEquiv.prodCongr_apply,
      TensorProduct.congr_tmul, LinearEquiv.refl_apply, map_zero, map_neg,
      add_zero, zero_add, h₀, h₁]

private theorem supportedThomTriple_class_iso (ht : ContinuousHermitianMetric E)
    (hF : ContinuousHermitianMetric F) (e : Iso E F)
    (hmetric : ∀ x (u v : E x), (ht.toCore x).inner u v =
      (hF.toCore x).inner (e.linearEquiv x u) (e.linearEquiv x v))
    (a : SupportBundleTriple X) (ρ : C(X, I)) (U : Set X) (hU : IsOpen U)
    (hcontrol : a.datum.control ⊆ U) (hzero : ∀ x ∈ U, ρ x = 0)
    (L : Set X) (hL : IsCompact L) (hone : ∀ x ∉ L, ρ x = 1) :
    let : ∀ x, NormedAddCommGroup (E x) := fun x ↦ (ht.toCore x).toNormedAddCommGroup
    let : ∀ x, InnerProductSpace ℂ (E x) := fun x ↦
      InnerProductSpace.ofCore (ht.toCore x).toCore
    let : ∀ x, NormedAddCommGroup (F x) := fun x ↦ (hF.toCore x).toNormedAddCommGroup
    let : ∀ x, InnerProductSpace ℂ (F x) := fun x ↦
      InnerProductSpace.ofCore (hF.toCore x).toCore
    compactSupportKZeroHomeomorph e.totalHomeomorph
      (supportedThomProductClass E ht.continuous_pairing a ρ U hU hcontrol hzero L hL hone) =
      supportedThomProductClass F hF.continuous_pairing a ρ U hU hcontrol hzero L hL hone := by
  let : ∀ x, NormedAddCommGroup (E x) := fun x ↦ (ht.toCore x).toNormedAddCommGroup
  let : ∀ x, InnerProductSpace ℂ (E x) := fun x ↦
    InnerProductSpace.ofCore (ht.toCore x).toCore
  let : ∀ x, NormedAddCommGroup (F x) := fun x ↦ (hF.toCore x).toNormedAddCommGroup
  let : ∀ x, InnerProductSpace ℂ (F x) := fun x ↦
    InnerProductSpace.ofCore (hF.toCore x).toCore
  classical
  let ui (i : ZMod 2) := (exists_exteriorParity_iso e i).choose
  have hui (i : ZMod 2) (x : X) (w) :
      ((ui i).linearEquiv x w).val =
        ExteriorAlgebra.map (e.linearEquiv x).toLinearMap w.val :=
    (exists_exteriorParity_iso e i).choose_spec x w
  let q : C(TotalSpace Unit F, TotalSpace Unit E) :=
    ⟨e.totalHomeomorph.symm, e.totalHomeomorph.symm.continuous⟩
  have hq : IsProperMap q := e.totalHomeomorph.symm.isProperMap
  let pE : C(TotalSpace Unit E, X) := ⟨π Unit E, continuous_proj⟩
  let pF : C(TotalSpace Unit F, X) := ⟨π Unit F, continuous_proj⟩
  let SE : X → Type _ := fun x ↦
    (a.source.Fiber x ⊗[ℂ] CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ (E x)) 0) ×
      (a.target.Fiber x ⊗[ℂ] CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ (E x)) 1)
  let TE : X → Type _ := fun x ↦
    (a.target.Fiber x ⊗[ℂ] CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ (E x)) 0) ×
      (a.source.Fiber x ⊗[ℂ] CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ (E x)) 1)
  let SF : X → Type _ := fun x ↦
    (a.source.Fiber x ⊗[ℂ] CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ (F x)) 0) ×
      (a.target.Fiber x ⊗[ℂ] CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ (F x)) 1)
  let TF : X → Type _ := fun x ↦
    (a.target.Fiber x ⊗[ℂ] CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ (F x)) 0) ×
      (a.source.Fiber x ⊗[ℂ] CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ (F x)) 1)
  let : IsFiniteRank (pE *ᵖ SE) := isFiniteRank_pullback (E := SE) pE
  let : IsFiniteRank (pE *ᵖ TE) := isFiniteRank_pullback (E := TE) pE
  let : IsFiniteRank (pF *ᵖ SF) := isFiniteRank_pullback (E := SF) pF
  let : IsFiniteRank (pF *ᵖ TF) := isFiniteRank_pullback (E := TF) pF
  let : IsFiniteRank (q *ᵖ (pE *ᵖ SE)) := isFiniteRank_pullback (E := pE *ᵖ SE) q
  let : IsFiniteRank (q *ᵖ (pE *ᵖ TE)) := isFiniteRank_pullback (E := pE *ᵖ TE) q
  let A := supportedThomTriple E ht.continuous_pairing a ρ U hU hcontrol hzero L hL hone
  let B := supportedThomTriple F hF.continuous_pairing a ρ U hU hcontrol hzero L hL hone
  have hAvalue (z : (A.controlᶜ : Set (TotalSpace Unit E))) (w : SE z.val.proj) :
      A.boundary.linearEquiv z w =
        thomTensorSymbol (a.datum.cutoffLinearMap ρ z.val.proj)
          (a.datum.inverse.cutoffLinearMap ρ z.val.proj) z.val.snd w := rfl
  have hBvalue (z : (B.controlᶜ : Set (TotalSpace Unit F))) (w : SF z.val.proj) :
      B.boundary.linearEquiv z w =
        thomTensorSymbol (a.datum.cutoffLinearMap ρ z.val.proj)
          (a.datum.inverse.cutoffLinearMap ρ z.val.proj) z.val.snd w := rfl
  change compactSupportKZeroPullback q hq A.compactSupportClass = B.compactSupportClass
  refine (A.compactSupportClass_pullback q hq).symm.trans ?_
  obtain ⟨u, hu⟩ := exists_thomTensor_totalIso e a.source a.target ui
  obtain ⟨v, hv⟩ := exists_thomTensor_totalIso e a.target a.source ui
  let K := B.control
  have hK : IsCompact K := B.isCompact_control
  have ha : (A.pullback q hq).control ⊆ K := by
    intro z hz
    change z.proj ∈ L ∧ (e.linearEquiv z.proj).symm z.snd = 0 at hz
    change z.proj ∈ L ∧ z.snd = 0
    exact ⟨hz.1, (e.linearEquiv z.proj).symm.map_eq_zero_iff.mp hz.2⟩
  clear_value A B
  -- The original boundary maps form a commuting square off this same compact zero section.
  apply CompactSupportTriple.compactSupportClass_eq_of_boundary_square
    (A.pullback q hq) B u v K hK ha (Set.Subset.refl _)
  intro z w
  let za : (A.controlᶜ : Set (TotalSpace Unit E)) :=
    ⟨q z.val, fun hz ↦ z.property (ha hz)⟩
  let zb : (B.controlᶜ : Set (TotalSpace Unit F)) := ⟨z.val, z.property⟩
  have hsymbol := LinearMap.congr_fun (thomTensorSymbol_intertwine (e.linearEquiv z.val.proj)
    (fun i ↦ (ui i).linearEquiv z.val.proj) (fun v w ↦ (hmetric z.val.proj v w).symm)
    (fun i a ↦ hui i z.val.proj a)
    (a.datum.cutoffLinearMap ρ z.val.proj)
    (a.datum.inverse.cutoffLinearMap ρ z.val.proj)
    ((e.linearEquiv z.val.proj).symm z.val.snd)) w
  simp only [LinearEquiv.apply_symm_apply] at hsymbol
  have hl := (A.pullback q hq).enlarge_apply K hK ha z w
  have hp := RelativeTriple.pullback_apply A.boundary q
    ⟨z.val, fun hz ↦ z.property (ha hz)⟩ w
  have hleft := hl.trans (hp.trans (hAvalue za w))
  have hright (w' : SF z.val.proj) :=
    (B.enlarge_apply K hK (Set.Subset.refl _) z w').trans (hBvalue zb w')
  refine (congrArg (v.linearEquiv z.val) hleft).trans ?_
  refine (hv z.val _).trans ?_
  refine hsymbol.trans ?_
  let symbol : SF z.val.proj → TF z.val.proj :=
    thomTensorSymbol (a.datum.cutoffLinearMap ρ z.val.proj)
      (a.datum.inverse.cutoffLinearMap ρ z.val.proj) z.val.snd
  refine (congrArg symbol (hu z.val w).symm).trans ?_
  exact (hright (u.linearEquiv z.val w)).symm

private theorem supportedThomHom_iso_on_class (ht : ContinuousHermitianMetric E)
    (hF : ContinuousHermitianMetric F) (e : Iso E F)
    (hmetric : ∀ x (u v : E x), (ht.toCore x).inner u v =
      (hF.toCore x).inner (e.linearEquiv x u) (e.linearEquiv x v))
    (a : SupportBundleTriple X) :
    compactSupportKZeroHomeomorph e.totalHomeomorph (ht.supportedThomHom a.compactSupportClass) =
      hF.supportedThomHom a.compactSupportClass := by
  let : ∀ x, NormedAddCommGroup (E x) := fun x ↦ (ht.toCore x).toNormedAddCommGroup
  let : ∀ x, InnerProductSpace ℂ (E x) := fun x ↦
    InnerProductSpace.ofCore (ht.toCore x).toCore
  let : ∀ x, NormedAddCommGroup (F x) := fun x ↦ (hF.toCore x).toNormedAddCommGroup
  let : ∀ x, InnerProductSpace ℂ (F x) := fun x ↦
    InnerProductSpace.ofCore (hF.toCore x).toCore
  obtain ⟨U, hU, hcontrol, L, hL, _hUL, ρ, hzero, hone⟩ :=
    exists_time_cutoff a.datum.control a.datum.isCompact_control
  let q : C(TotalSpace Unit F, TotalSpace Unit E) :=
    ⟨e.totalHomeomorph.symm, e.totalHomeomorph.symm.continuous⟩
  have hq : IsProperMap q := e.totalHomeomorph.symm.isProperMap
  change compactSupportKZeroPullback q hq
      (AtiyahSinger.ComplexBundle.supportedThomHom E ht.continuous_pairing a.compactSupportClass) =
    AtiyahSinger.ComplexBundle.supportedThomHom F hF.continuous_pairing a.compactSupportClass
  rw [supportedThomHom_class E ht.continuous_pairing a ρ U hU hcontrol hzero L hL hone,
    supportedThomHom_class F hF.continuous_pairing a ρ U hU hcontrol hzero L hL hone]
  exact supportedThomTriple_class_iso ht hF e hmetric a ρ U hU hcontrol hzero L hL hone

-- Normalize metric transport and exterior conjugation on the same original support.
/-- Every complex bundle isomorphism carries the specified Thom operator to the target one. -/
theorem supportedThomHom_iso (hE : ContinuousHermitianMetric E)
    (hF : ContinuousHermitianMetric F) (e : Iso E F) :
    (compactSupportKZeroHomeomorph e.totalHomeomorph).comp hE.supportedThomHom =
      hF.supportedThomHom := by
  /- Stage 1: on E use the transported form h'(u,v)=hF(e(u),e(v)). Its algebraic
  Core is positive definite because every e_x is a complex linear equivalence;
  continuity follows from the original continuous total map applied to both
  vectors. Thus e is an isometry for h' and hF without imposing any relation
  between the originally supplied hE and hF. Metric independence replaces hE
  by this h' in the same original compact-support groups.
  Stage 2: fix one original support triple on X and one admissible cutoff with
  compact control L. The exterior algebra maps induced by e preserve parity and
  intertwine wedge and contraction for these transported metrics. Tensoring
  them with the identity maps on the input bundles conjugates all four blocks
  of the prescribed tensor symbol, including its reverse block and denominator.
  The actual homeomorphism e.totalHomeomorph sends the zero section over L to
  the same zero section in F. No extra sign or new support choice is introduced.
  Stage 3: the existing homeomorphism map is pullback along the inverse actual
  homeomorphism. Proper pullback of support triples and the indicated exterior
  bundle isomorphisms identify these two tensor classes. The specified generator
  formula and surjectivity of original support representatives give equality of
  the displayed homomorphisms. The isomorphism need not preserve the two original
  metrics, and neither global constant rank nor compactness of X is required. -/
  -- Transport the target form through the original isomorphism, then remove the old metric.
  obtain ⟨ht, hmetric⟩ := exists_transportedMetric hF e
  rw [ContinuousHermitianMetric.supportedThomHom_eq hE ht]
  apply AddMonoidHom.ext
  intro x
  obtain ⟨a, rfl⟩ := supportBundleTriple_compactSupportClass_surjective x
  exact supportedThomHom_iso_on_class ht hF e hmetric a

end BundleIso

section ProperBaseChange

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [LocallyCompactSpace X] [T2Space X] [LocallyCompactSpace Y] [T2Space Y]
  {E : Y → Type*} [∀ y, AddCommGroup (E y)] [∀ y, Module ℂ (E y)]
  [TopologicalSpace (TotalSpace Unit E)] [IsFiniteRank E]

-- Specialize the dependent pullback comparison to the original metric and total map.
/-- Proper base pullback commutes with the actual supported Thom map and its total-space lift. -/
theorem supportedThomHom_pullback (h : ContinuousHermitianMetric E)
    (f : C(X, Y)) (hf : IsProperMap f) :
    (h.pullback f).supportedThomHom.comp (compactSupportKZeroPullback f hf) =
      (compactSupportKZeroPullback (pullbackTotalMap E f)
        ((pullbackTotalMap_properties E f).1 hf)).comp h.supportedThomHom := by
  -- Specialize the independent comparison to the original metric and its actual pullback.
  let : ∀ y, NormedAddCommGroup (E y) := fun y ↦ (h.toCore y).toNormedAddCommGroup
  let : ∀ y, InnerProductSpace ℂ (E y) := fun y ↦
    InnerProductSpace.ofCore (h.toCore y).toCore
  exact supportedThomHom_pullback_of_continuous_pairing E h.continuous_pairing f hf
    (h.pullback f).continuous_pairing

end ProperBaseChange

end AtiyahSinger.ComplexBundle.ContinuousHermitianMetric
