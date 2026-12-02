/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Topology.SupportedThomDescent

/-!
# The actual Thom operator over a noncompact base

Public module ID: M2202.

SG C.13 and Karoubi IV.1.10--1.11 multiply a compact-support base class by the
fiberwise exterior symbol. The exterior symbol alone is not a compact-support
class when the base is noncompact. Here the input support triple is extended
using one cutoff for its boundary map and its inverse. Their graded tensor sum
with the original exterior symbol has a compact control: the zero section over
the enlarged compact base control, not the whole zero section.

The resulting map on the existing compact-support K groups is characterized on
every original support triple and every admissible cutoff. The three support
relations establish its descent to a homomorphism. Its
compact-base comparison retains the old exterior class and graph action.

The base is locally compact Hausdorff. The Thom bundle has a given jointly
continuous Hermitian pairing; metric existence is not inferred from local
compactness. The input support-triple bundles need no global Hermitian metric.
-/

@[expose] public noncomputable section

namespace AtiyahSinger.ComplexBundle

open Bundle
open scoped TensorProduct unitInterval

attribute [local instance] sumTopology isFiniteRank_sum tensorTopology isFiniteRank_tensor
  exteriorTopology exteriorParityTopology isFiniteRank_exteriorParity isFiniteRank_pullback
  t2Space_totalSpace locallyCompactSpace_totalSpace

variable {X : Type*} [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X]
  (E : X → Type*) [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℂ (E x)]
  [TopologicalSpace (TotalSpace Unit E)] [IsFiniteRank E]
  (hinner : Continuous (fun z : TotalSpace Unit (E ×ᵇ E) ↦ inner ℂ z.snd.1 z.snd.2))
  (a : SupportBundleTriple X)

local notation "Even" => fun x : X ↦ CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ (E x)) 0
local notation "Odd" => fun x : X ↦ CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ (E x)) 1
local notation "Source" => fun x : X ↦
  (a.source.Fiber x ⊗[ℂ] Even x) × (a.target.Fiber x ⊗[ℂ] Odd x)
local notation "Target" => fun x : X ↦
  (a.target.Fiber x ⊗[ℂ] Even x) × (a.source.Fiber x ⊗[ℂ] Odd x)
local notation "PullSource" => (π Unit E) *ᵖ Source
local notation "PullTarget" => (π Unit E) *ᵖ Target

private def tensorFlipHom (W H : X → Type*)
    [∀ x, AddCommGroup (W x)] [∀ x, Module ℂ (W x)]
    [∀ x, AddCommGroup (H x)] [∀ x, Module ℂ (H x)]
    [TopologicalSpace (TotalSpace Unit W)] [TopologicalSpace (TotalSpace Unit H)] :
    Hom (fun x ↦ W x ⊗[ℂ] H x) (fun x ↦ H x ⊗[ℂ] W x) :=
  { linearMap x := (TensorProduct.comm ℂ (W x) (H x)).toLinearMap
    continuous_total := by
      apply continuous_iSup_dom.mpr
      intro k
      apply continuous_coinduced_dom.mpr
      let D := TotalSpace Unit (fun x : X ↦ (Fin k → W x) × (Fin k → H x))
      let D' := TotalSpace Unit (fun x : X ↦ (Fin k → H x) × (Fin k → W x))
      let : TopologicalSpace D := TopologicalSpace.induced
        (fun z : D ↦ (z.proj,
          (fun i ↦ (⟨z.proj, z.snd.1 i⟩ : TotalSpace Unit W)),
          (fun i ↦ (⟨z.proj, z.snd.2 i⟩ : TotalSpace Unit H)))) inferInstance
      let : TopologicalSpace D' := TopologicalSpace.induced
        (fun z : D' ↦ (z.proj,
          (fun i ↦ (⟨z.proj, z.snd.1 i⟩ : TotalSpace Unit H)),
          (fun i ↦ (⟨z.proj, z.snd.2 i⟩ : TotalSpace Unit W)))) inferInstance
      have hd : Continuous (fun z : D ↦ (z.proj,
          (fun i ↦ (⟨z.proj, z.snd.1 i⟩ : TotalSpace Unit W)),
          (fun i ↦ (⟨z.proj, z.snd.2 i⟩ : TotalSpace Unit H)))) := continuous_induced_dom
      let swap (z : D) : D' := ⟨z.proj, z.snd.2, z.snd.1⟩
      have hs : Continuous swap :=
        continuous_induced_rng.mpr (hd.fst.prodMk (hd.snd.snd.prodMk hd.snd.fst))
      have hg : Continuous (fun z : D' ↦
          (⟨z.proj, ∑ i : Fin k, z.snd.1 i ⊗ₜ[ℂ] z.snd.2 i⟩ :
            TotalSpace Unit (fun x : X ↦ H x ⊗[ℂ] W x))) :=
        continuous_iSup_rng (i := k) continuous_coinduced_rng
      apply (hg.comp hs).congr
      intro z
      simp only [Function.comp_apply, swap, map_sum]
      rfl }

-- Compare original positive bundle generators with the compact-base exterior Thom action.
omit a in
attribute [local instance] trivialTopology isFiniteRank_trivial
  IdempotentMatrix.fiberTotalSpaceTopology IdempotentMatrix.isFiniteRank_fiber in
/-- On a compact base, the specified operator is the old action on the actual Thom class. -/
theorem supportedThomHom_compact [CompactSpace X] :
    supportedThomHom E hinner = (exteriorThomHom E hinner).comp
      (compactSupportKZeroCompactEquiv X).toAddMonoidHom := by
  /- On a compact base, first compute the original positive bundle generators using the
  zero cutoff and a zero-rank target. The canonical ungraded tensor flip identifies the
  remaining exterior block with the original graph action, without a sign change.
  Every absolute class is a difference of such generators; additivity and the specified
  compact-to-absolute equivalence then determine the full supported homomorphism. -/
  classical
  let τ := supportedThomHom E hinner
  have hτ := supportedThomHom_class E hinner
  let e := compactSupportKZeroCompactEquiv X
  let Z := TotalSpace Unit E
  let p : C(Z, X) := ⟨π Unit E, continuous_proj⟩
  let evenPart : X → Type _ := fun x : X ↦ CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ (E x)) 0
  let oddPart : X → Type _ := fun x : X ↦ CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ (E x)) 1
  let : IsFiniteRank ((π Unit E) *ᵖ evenPart) := isFiniteRank_pullback (E := evenPart) p
  let : IsFiniteRank ((π Unit E) *ᵖ oddPart) := isFiniteRank_pullback (E := oddPart) p
  -- This elementary tensor calculation is independent of support choices and bundle charts.
  have fiber_comm (x : X) (F G : Type) [AddCommGroup F] [Module ℂ F]
      [AddCommGroup G] [Module ℂ G] [Subsingleton G]
      (d : F →ₗ[ℂ] G) (d' : G →ₗ[ℂ] F) (v : E x)
      (w : (F ⊗[ℂ] CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ (E x)) 0) ×
        (G ⊗[ℂ] CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ (E x)) 1)) :
      TensorProduct.comm ℂ F (CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ (E x)) 1)
          ((thomTensorSymbol d d' v w).2) =
        TensorProduct.map (cliffordSymbolParity v 0) (LinearMap.id : F →ₗ[ℂ] F)
          (TensorProduct.comm ℂ F (CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ (E x)) 0) w.1) := by
    have hw : w.2 = 0 := Subsingleton.elim _ _
    simp only [thomTensorSymbol, LinearMap.prod_apply, Function.prod, LinearMap.coprod_apply,
      hw, map_zero, add_zero]
    induction w.1 using TensorProduct.inductionOn with
    | tmul x y => simp only [TensorProduct.map_tmul, LinearMap.id_apply,
        TensorProduct.comm_tmul]
    | add x y hx hy => simp only [map_add, hx, hy]
  -- It suffices to compute positive bundle generators: additivity then handles differences.
  have positive (W : FiniteBundle X) :
      τ (e.symm W.kZeroClass) = exteriorThomHom E hinner W.kZeroClass := by
    let O := FiniteBundle.trivial X 0
    let a : SupportBundleTriple X :=
      { source := W
        target := O
        datum :=
          { control := Set.univ
            isCompact_control := isCompact_univ
            boundary :=
              { linearEquiv x := False.elim (x.property (Set.mem_univ x.val))
                continuous_total := by
                  apply continuous_iff_continuousAt.mpr
                  intro z
                  exact False.elim (z.proj.property (Set.mem_univ _))
                continuous_symm := by
                  apply continuous_iff_continuousAt.mpr
                  intro z
                  exact False.elim (z.proj.property (Set.mem_univ _)) } } }
    have ha : e a.compactSupportClass = W.kZeroClass := by
      change compactSupportKZeroToAbsolute a.compactSupportClass = _
      rw [SupportBundleTriple.compactSupportClass_toAbsolute]
      change W.kZeroClass - kZeroClass (Bundle.Trivial X (Fin 0 → ℂ)) = _
      rw [kZeroClass_trivial_zero, sub_zero]
    have hae : e.symm W.kZeroClass = a.compactSupportClass := by
      rw [← ha, e.symm_apply_apply]
    let ρ : C(X, I) := ContinuousMap.const X 0
    have hcontrol : a.datum.control ⊆ Set.univ := Set.subset_univ _
    have hzero : ∀ x ∈ Set.univ, ρ x = 0 := fun _ _ ↦ rfl
    have hone : ∀ x ∉ Set.univ, ρ x = 1 := fun x hx ↦ (hx (Set.mem_univ x)).elim
    rw [hae, hτ a ρ Set.univ isOpen_univ hcontrol hzero Set.univ isCompact_univ hone]
    let S := fun x : X ↦ (a.source.Fiber x ⊗[ℂ] evenPart x) × (a.target.Fiber x ⊗[ℂ] oddPart x)
    let T := fun x : X ↦ (a.target.Fiber x ⊗[ℂ] evenPart x) × (a.source.Fiber x ⊗[ℂ] oddPart x)
    let : IsFiniteRank ((π Unit E) *ᵖ S) := isFiniteRank_pullback (E := S) p
    let : IsFiniteRank ((π Unit E) *ᵖ T) := isFiniteRank_pullback (E := T) p
    let : IsFiniteRank ((π Unit E) *ᵖ W.Fiber) := isFiniteRank_pullback (E := W.Fiber) p
    let b : CompactSupportTriple ((π Unit E) *ᵖ S) ((π Unit E) *ᵖ T) :=
      supportedThomTriple E hinner a ρ Set.univ isOpen_univ hcontrol hzero
        Set.univ isCompact_univ hone
    let c : CompactSupportTriple
        (fun z : Z ↦ ((π Unit E) *ᵖ evenPart) z ⊗[ℂ] ((π Unit E) *ᵖ W.Fiber) z)
        (fun z : Z ↦ ((π Unit E) *ᵖ oddPart) z ⊗[ℂ] ((π Unit E) *ᵖ W.Fiber) z) :=
      (exteriorThomTriple E hinner).tensorRight ((π Unit E) *ᵖ W.Fiber)
    -- The coefficient bundle is ungraded, so interchanging it introduces no sign.
    let u₀ := ((pullbackTensorIso (E := evenPart) (F := W.Fiber) p).toHom).comp
      (((tensorFlipHom W.Fiber evenPart).pullback p).comp
        ((sumFst (E := fun x ↦ W.Fiber x ⊗[ℂ] evenPart x)
          (F := fun x ↦ O.Fiber x ⊗[ℂ] oddPart x)).pullback p))
    let v₀ := ((pullbackTensorIso (E := oddPart) (F := W.Fiber) p).toHom).comp
      (((tensorFlipHom W.Fiber oddPart).pullback p).comp
        ((sumSnd (E := fun x ↦ O.Fiber x ⊗[ℂ] evenPart x)
          (F := fun x ↦ W.Fiber x ⊗[ℂ] oddPart x)).pullback p))
    have hu (z : Z) : Function.Bijective (u₀.linearMap z) := by
      change Function.Bijective (fun w : S z.proj ↦
        TensorProduct.comm ℂ (W.Fiber z.proj) (evenPart z.proj) w.1)
      constructor
      · intro w w' h
        exact Prod.ext ((TensorProduct.comm ℂ _ _).injective h) (Subsingleton.elim _ _)
      · intro w
        exact ⟨((TensorProduct.comm ℂ _ _).symm w, 0),
          (TensorProduct.comm ℂ _ _).apply_symm_apply w⟩
    have hv (z : Z) : Function.Bijective (v₀.linearMap z) := by
      change Function.Bijective (fun w : T z.proj ↦
        TensorProduct.comm ℂ (W.Fiber z.proj) (oddPart z.proj) w.2)
      constructor
      · intro w w' h
        exact Prod.ext (Subsingleton.elim _ _) ((TensorProduct.comm ℂ _ _).injective h)
      · intro w
        exact ⟨(0, (TensorProduct.comm ℂ _ _).symm w),
          (TensorProduct.comm ℂ _ _).apply_symm_apply w⟩
    let u := u₀.toIso hu
    let v := v₀.toIso hv
    have hb : b.control ⊆ c.control := fun _ h ↦ h.2
    have hc : c.control ⊆ c.control := Set.Subset.rfl
    have hright : c.compactSupportClass = exteriorThomHom E hinner W.kZeroClass :=
      CompactSupportTriple.compactSupportClass_tensorRight_pullback
        W.Fiber (exteriorThomTriple E hinner) p
    have hleft : supportedThomProductClass E hinner a ρ Set.univ isOpen_univ hcontrol hzero
        Set.univ isCompact_univ hone = b.compactSupportClass := rfl
    have hbmap (z : (b.controlᶜ : Set Z)) (w : S z.val.proj) :
        b.boundary.linearEquiv z w = thomTensorSymbol
          (a.datum.cutoffLinearMap ρ z.val.proj)
          (a.datum.inverse.cutoffLinearMap ρ z.val.proj) z.val.snd w := rfl
    have hcmap (z : (c.controlᶜ : Set Z))
        (w : evenPart z.val.proj ⊗[ℂ] W.Fiber z.val.proj) :
        c.boundary.linearEquiv z w =
          TensorProduct.map (cliffordSymbolParity z.val.snd 0)
            (LinearMap.id : W.Fiber z.val.proj →ₗ[ℂ] W.Fiber z.val.proj) w := rfl
    have humap (z : Z) (w : S z.proj) : u.linearEquiv z w =
        TensorProduct.comm ℂ (W.Fiber z.proj) (evenPart z.proj) w.1 := rfl
    have hvmap (z : Z) (w : T z.proj) : v.linearEquiv z w =
        TensorProduct.comm ℂ (W.Fiber z.proj) (oddPart z.proj) w.2 := rfl
    clear_value b c u v u₀ v₀
    have hclass : b.compactSupportClass = c.compactSupportClass := by
      refine b.compactSupportClass_eq_of_boundary_restrictions c u v
        c.control c.isCompact_control hb hc ?_
      intro z w
      let zb : (b.controlᶜ : Set Z) := ⟨z.val, fun hz ↦ z.property (hb hz)⟩
      let d := a.datum.cutoffLinearMap ρ z.val.proj
      let d' := a.datum.inverse.cutoffLinearMap ρ z.val.proj
      let out := thomTensorSymbol d d' z.val.snd w
      let m := TensorProduct.map (cliffordSymbolParity z.val.snd 0)
        (LinearMap.id : W.Fiber z.val.proj →ₗ[ℂ] W.Fiber z.val.proj)
      have h₁ := hbmap zb w
      have h₂ := hvmap z.val out
      have h₃ := fiber_comm z.val.proj (W.Fiber z.val.proj) (O.Fiber z.val.proj)
        d d' z.val.snd w
      have h₄ := humap z.val w
      have h₅ := hcmap z (u.linearEquiv z.val w)
      refine Eq.trans (congrArg (v.linearEquiv z.val) h₁) ?_
      refine Eq.trans h₂ ?_
      refine Eq.trans h₃ ?_
      refine Eq.trans (congrArg m h₄.symm) ?_
      exact h₅.symm
    exact hleft.trans (hclass.trans hright)
  -- Every original absolute class is a difference of these actual bundle classes.
  apply AddMonoidHom.ext
  intro x
  obtain ⟨q, n, hq⟩ := exists_class_sub_trivial (e x)
  let W := smallBundle (fun x ↦ q.fiber x)
  have hW : W.kZeroClass = kZeroClass (fun x ↦ q.fiber x) :=
    (kZeroClass_eq_of_iso (smallBundleIso (fun x ↦ q.fiber x))).symm
  rw [← hW] at hq
  have hx : x = e.symm W.kZeroClass - e.symm (FiniteBundle.trivial X n).kZeroClass := by
    apply e.injective
    rw [map_sub, e.apply_symm_apply, e.apply_symm_apply]
    exact hq
  change τ x = exteriorThomHom E hinner (e x)
  rw [hx, map_sub, positive W, positive (FiniteBundle.trivial X n),
    map_sub, e.apply_symm_apply, e.apply_symm_apply, map_sub]

end AtiyahSinger.ComplexBundle
