/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Algebra.ThomTensorSymbol
public import LeanPool.AtiyahSinger.Topology.BundleTensor
public import LeanPool.AtiyahSinger.Topology.BundleThom
public import LeanPool.AtiyahSinger.Topology.CompactSupportContinuity
public import LeanPool.AtiyahSinger.Topology.ExteriorKoszulContinuity
public import LeanPool.AtiyahSinger.Topology.SupportKZeroComparison
public import LeanPool.AtiyahSinger.Topology.SupportTensorAction
public import LeanPool.AtiyahSinger.Topology.SupportTripleCutoff

/-!
# Continuous Thom tensor blocks

Pullback carries the parity and tensor maps to the original total space.
Subtraction combines the blocks in each row of the exterior tensor symbol.
-/

@[expose] public noncomputable section

namespace AtiyahSinger.ComplexBundle

open Bundle
open scoped TensorProduct unitInterval

attribute [local instance] sumTopology isFiniteRank_sum tensorTopology isFiniteRank_tensor
  exteriorTopology exteriorParityTopology isFiniteRank_exteriorParity isFiniteRank_pullback
  t2Space_totalSpace locallyCompactSpace_totalSpace

variable {X : Type*} [TopologicalSpace X]
  (E : X → Type*) [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℂ (E x)]
  [TopologicalSpace (TotalSpace Unit E)] [IsFiniteRank E]
  (hinner : Continuous (fun z : TotalSpace Unit (E ×ᵇ E) ↦ inner ℂ z.snd.1 z.snd.2))

include hinner in
/-- The continuous Clifford parity map over the actual total space of the bundle. -/
def cliffordSymbolParityPullback (i : ZMod 2) :
    let parity (j : ZMod 2) : X → Type _ :=
      fun x ↦ CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ (E x)) j
    letI : TopologicalSpace (TotalSpace Unit (parity i)) := exteriorParityTopology (E := E) i
    letI : TopologicalSpace (TotalSpace Unit (parity (i + 1))) :=
      exteriorParityTopology (E := E) (i + 1)
    Hom ((π Unit E) *ᵖ (parity i)) ((π Unit E) *ᵖ (parity (i + 1))) := by
  let Z := TotalSpace Unit E
  let p : C(Z, X) := ⟨π Unit E, continuous_proj⟩
  let parity (i : ZMod 2) : X → Type _ :=
    fun x ↦ CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ (E x)) i
  exact
    { linearMap := fun z ↦ cliffordSymbolParity z.snd i
      continuous_total := by
        have hv : Continuous (fun z : TotalSpace Unit ((p : Z → X) *ᵖ (parity i)) ↦
            z.proj) := Pullback.continuous_proj Unit (parity i) p
        have ha : Continuous (fun z : TotalSpace Unit ((p : Z → X) *ᵖ (parity i)) ↦
            (⟨z.proj.proj, z.snd.val⟩ :
              TotalSpace Unit (fun x ↦ ExteriorAlgebra ℂ (E x)))) := by
          have hi : Continuous (fun z : TotalSpace Unit (parity i) ↦
              (⟨z.proj, z.snd.val⟩ :
                TotalSpace Unit (fun x ↦ ExteriorAlgebra ℂ (E x)))) := continuous_induced_dom
          exact hi.comp (Pullback.continuous_lift Unit (parity i) p)
        have hpairs : Continuous (fun z : TotalSpace Unit ((p : Z → X) *ᵖ (parity i)) ↦
            (⟨z.proj.proj, (z.proj.snd, z.snd.val)⟩ :
              TotalSpace Unit (E ×ᵇ (fun x ↦ ExteriorAlgebra ℂ (E x))))) := by
          apply continuous_induced_rng.mpr
          exact hv.prodMk ha
        rw [(inducing_pullbackTotalSpaceEmbedding Unit (parity (i + 1)) p).continuous_iff]
        apply hv.prodMk
        apply continuous_induced_rng.mpr
        dsimp only [Function.comp_def, p]
        change Continuous (fun z : TotalSpace Unit ((p : Z → X) *ᵖ (parity i)) ↦
          (⟨z.proj.proj, cliffordSymbol z.proj.snd z.snd.val⟩ :
            TotalSpace Unit (fun x ↦ ExteriorAlgebra ℂ (E x))))
        exact (continuous_cliffordSymbol E hinner).comp hpairs }

/-- Tensor two bundle homomorphisms over the specified pullback. -/
def thomTensorPullbackHom {Z : Type*} [TopologicalSpace Z] (p : C(Z, X))
    (F G : FiniteBundle X) (H J : X → Type _)
    [∀ x, AddCommGroup (H x)] [∀ x, Module ℂ (H x)]
    [∀ x, AddCommGroup (J x)] [∀ x, Module ℂ (J x)]
    [TopologicalSpace (TotalSpace Unit H)] [IsFiniteRank H]
    [TopologicalSpace (TotalSpace Unit J)] [IsFiniteRank J]
    (f : Hom ((p : Z → X) *ᵖ F.Fiber) ((p : Z → X) *ᵖ G.Fiber))
    (g : Hom ((p : Z → X) *ᵖ H) ((p : Z → X) *ᵖ J)) :
    Hom ((p : Z → X) *ᵖ (fun x ↦ F.Fiber x ⊗[ℂ] H x))
      ((p : Z → X) *ᵖ (fun x ↦ G.Fiber x ⊗[ℂ] J x)) :=
  ((pullbackTensorIso (E := G.Fiber) (F := J) p).symm.toHom).comp
    ((f.tensor g).comp (pullbackTensorIso (E := F.Fiber) (F := H) p).toHom)

/-- Subtract two continuous homomorphisms on the same complex bundles. -/
def Hom.sub {Z : Type*} [TopologicalSpace Z] (S T : Z → Type _)
    [∀ z, AddCommGroup (S z)] [∀ z, Module ℂ (S z)]
    [∀ z, AddCommGroup (T z)] [∀ z, Module ℂ (T z)]
    [TopologicalSpace (TotalSpace Unit S)] [IsFiniteRank S]
    [TopologicalSpace (TotalSpace Unit T)] [IsFiniteRank T]
    (f g : Hom S T) : Hom S T :=
  { linearMap := fun z ↦ f.linearMap z - g.linearMap z
    continuous_total := by
      let q : C(TotalSpace Unit S, Z) := ⟨π Unit S, continuous_proj⟩
      let := isFiniteRank_pullback (E := T) q
      have hf : Continuous (fun z : TotalSpace Unit S ↦
          (⟨z, f.linearMap z.proj z.snd⟩ :
            TotalSpace Unit ((q : TotalSpace Unit S → Z) *ᵖ T))) := by
        rw [(inducing_pullbackTotalSpaceEmbedding Unit T q).continuous_iff]
        exact continuous_id.prodMk f.continuous_total
      have hg : Continuous (fun z : TotalSpace Unit S ↦
          (⟨z, g.linearMap z.proj z.snd⟩ :
            TotalSpace Unit ((q : TotalSpace Unit S → Z) *ᵖ T))) := by
        rw [(inducing_pullbackTotalSpaceEmbedding Unit T q).continuous_iff]
        exact continuous_id.prodMk g.continuous_total
      have hc := (Pullback.continuous_lift Unit T q).comp
        (continuous_add_section _ _ _ hf
          (continuous_smul_section _ (ContinuousMap.const _ (-1 : ℂ)) _ hg))
      change Continuous (fun z : TotalSpace Unit S ↦
        (⟨z.proj, f.linearMap z.proj z.snd + (-1 : ℂ) • g.linearMap z.proj z.snd⟩ :
          TotalSpace Unit T)) at hc
      simpa only [neg_one_smul, sub_eq_add_neg, LinearMap.add_apply,
        LinearMap.neg_apply] using hc }

end AtiyahSinger.ComplexBundle
