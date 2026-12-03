/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Topology.SupportedThomSymbolComponents

/-!
# Continuity of the supported Thom tensor symbol

The continuous cutoff maps and Clifford parity maps give the two rows of
the tensor symbol over the original total space.
-/

@[expose] public noncomputable section

namespace AtiyahSinger.ComplexBundle

open Bundle
open scoped TensorProduct unitInterval

attribute [local instance] sumTopology isFiniteRank_sum tensorTopology isFiniteRank_tensor
  exteriorTopology exteriorParityTopology isFiniteRank_exteriorParity isFiniteRank_pullback
  t2Space_totalSpace locallyCompactSpace_totalSpace

variable {X : Type*} [TopologicalSpace X] [T2Space X]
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

variable (ρ : C(X, I)) (U : Set X) (hU : IsOpen U)
  (hcontrol : a.datum.control ⊆ U) (hzero : ∀ x ∈ U, ρ x = 0)

local notation "d" => a.datum.cutoffLinearMap ρ
local notation "d'" => a.datum.inverse.cutoffLinearMap ρ

include hinner hU hcontrol hzero in
/-- The forward tensor symbol is continuous on the entire total space. -/
theorem continuous_thomTensorSymbol :
    Continuous (fun z : TotalSpace Unit PullSource ↦
        (⟨z.proj, thomTensorSymbol (d z.proj.proj) (d' z.proj.proj) z.proj.snd z.snd⟩ :
          TotalSpace Unit PullTarget)) := by
  let Z := TotalSpace Unit E
  let p : C(Z, X) := ⟨π Unit E, continuous_proj⟩
  let : IsFiniteRank PullSource := isFiniteRank_pullback (E := Source) p
  let : IsFiniteRank PullTarget := isFiniteRank_pullback (E := Target) p
  let d₀ := (a.datum.cutoffHom ρ U hU hcontrol hzero).pullback p
  let d₁ := (a.datum.inverse.cutoffHom ρ U hU hcontrol hzero).pullback p
  let upper := Hom.sub PullSource ((p : Z → X) *ᵖ (fun x ↦ a.target.Fiber x ⊗[ℂ] Even x))
    ((thomTensorPullbackHom p a.source a.target Even Even d₀ (Hom.id _)).comp (sumFst.pullback p))
    ((thomTensorPullbackHom p a.target a.target Odd Even (Hom.id _)
      (cliffordSymbolParityPullback E hinner 1)).comp (sumSnd.pullback p))
  let lower := Hom.sub PullSource ((p : Z → X) *ᵖ (fun x ↦ a.source.Fiber x ⊗[ℂ] Odd x))
    ((thomTensorPullbackHom p a.source a.source Even Odd (Hom.id _)
      (cliffordSymbolParityPullback E hinner 0)).comp (sumFst.pullback p))
    ((thomTensorPullbackHom p a.target a.source Odd Odd d₁ (Hom.id _)).comp (sumSnd.pullback p))
  rw [(inducing_pullbackTotalSpaceEmbedding Unit Target p).continuous_iff]
  apply (Pullback.continuous_proj Unit Source p).prodMk
  apply continuous_induced_rng.mpr
  have hc := ((Pullback.continuous_lift Unit
    (fun x ↦ a.target.Fiber x ⊗[ℂ] Even x) p).comp upper.continuous_total).prodMk
      ((Pullback.continuous_lift Unit
        (fun x ↦ a.source.Fiber x ⊗[ℂ] Odd x) p).comp lower.continuous_total)
  apply hc.congr
  intro z
  let c₀ : Even z.proj.proj →ₗ[ℂ] Odd z.proj.proj := cliffordSymbolParity z.proj.snd 0
  let c₁ : Odd z.proj.proj →ₗ[ℂ] Even z.proj.proj := cliffordSymbolParity z.proj.snd 1
  apply Prod.ext
  · apply congrArg (TotalSpace.mk z.proj.proj)
    change
      TensorProduct.map (d z.proj.proj) LinearMap.id z.snd.1 -
          TensorProduct.map LinearMap.id c₁ z.snd.2 =
        TensorProduct.map (d z.proj.proj) LinearMap.id z.snd.1 +
          -(TensorProduct.map LinearMap.id c₁ z.snd.2)
    exact sub_eq_add_neg _ _
  · apply congrArg (TotalSpace.mk z.proj.proj)
    change
      TensorProduct.map LinearMap.id c₀ z.snd.1 -
          TensorProduct.map (d' z.proj.proj) LinearMap.id z.snd.2 =
        TensorProduct.map LinearMap.id c₀ z.snd.1 +
          -(TensorProduct.map (d' z.proj.proj) LinearMap.id z.snd.2)
    exact sub_eq_add_neg _ _

end AtiyahSinger.ComplexBundle
