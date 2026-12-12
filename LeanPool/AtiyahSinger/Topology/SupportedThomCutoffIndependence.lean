/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Topology.SupportedThomCutoffHomotopy

/-!
# Cutoff independence of the supported Thom class

Interpolates two admissible cutoffs on a common compact control and compares their support classes.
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

-- Build the cutoff interpolation with one common original compact control.
/-- A common compact zero control makes the representative independent of the cutoff. -/
theorem supportedThomProductClass_eq_of_cutoff
    (c₀ c₁ : { c : C(X, I) × Set X × Set X //
      IsOpen c.2.1 ∧ a.datum.control ⊆ c.2.1 ∧
      (∀ x ∈ c.2.1, c.1 x = 0) ∧ IsCompact c.2.2 ∧ ∀ x ∉ c.2.2, c.1 x = 1 }) :
    supportedThomProductClass E hinner a c₀.val.1 c₀.val.2.1
      c₀.property.1 c₀.property.2.1 c₀.property.2.2.1
      c₀.val.2.2 c₀.property.2.2.2.1 c₀.property.2.2.2.2 =
    supportedThomProductClass E hinner a c₁.val.1 c₁.val.2.1
      c₁.property.1 c₁.property.2.1 c₁.property.2.2.1
      c₁.val.2.2 c₁.property.2.2.2.1 c₁.property.2.2.2.2 := by
  classical
  let Z := TotalSpace Unit E
  let p : C(Z, X) := ⟨π Unit E, continuous_proj⟩
  let : IsFiniteRank PullSource := isFiniteRank_pullback (E := Source) p
  let : IsFiniteRank PullTarget := isFiniteRank_pullback (E := Target) p
  let Cutoff := type_of% c₀
  let triple (c : Cutoff) := supportedThomTriple E hinner a c.val.1 c.val.2.1
    c.property.1 c.property.2.1 c.property.2.2.1
    c.val.2.2 c.property.2.2.2.1 c.property.2.2.2.2
  change (triple c₀).compactSupportClass = (triple c₁).compactSupportClass
  apply CompactSupportTriple.compactSupportClass_eq_of_homotopic
  let L := c₀.val.2.2 ∪ c₁.val.2.2
  have hL : IsCompact L := c₀.property.2.2.2.1.union c₁.property.2.2.2.1
  let K : Set Z := {z | z.proj ∈ L ∧ z.snd = 0}
  have hK : IsCompact K := by
    convert hL.image (continuous_zero_section E) using 1
    ext z
    constructor
    · rintro ⟨hx, hv⟩
      refine ⟨z.proj, hx, ?_⟩
      rcases z with ⟨x, v⟩
      change v = 0 at hv
      cases hv
      rfl
    · rintro ⟨x, hx, rfl⟩
      exact ⟨hx, rfl⟩
  have hleft : (triple c₀).control ⊆ K := fun _ hz ↦ ⟨Or.inl hz.1, hz.2⟩
  have hright : (triple c₁).control ⊆ K := fun _ hz ↦ ⟨Or.inr hz.1, hz.2⟩
  let boundary (c : Cutoff) (h : (triple c).control ⊆ K) :
      RelativeTriple PullSource PullTarget Kᶜ :=
    ((triple c).enlarge K hK h).boundary
  have boundary_apply (c : Cutoff) (h : (triple c).control ⊆ K)
      (z : (Kᶜ : Set Z)) (w : Source z.val.proj) :
      (boundary c h).linearEquiv z w = thomTensorSymbol
        (a.datum.cutoffLinearMap c.val.1 z.val.proj)
        (a.datum.inverse.cutoffLinearMap c.val.1 z.val.proj) z.val.snd w :=
    (triple c).enlarge_apply K hK h z w
  clear_value triple
  exact ⟨K, hK, hleft, hright,
    supportedThomCutoffHomotopy E a c₀ c₁ K (fun _ hx hv ↦ ⟨hx, hv⟩)
      (boundary c₀ hleft) (boundary c₁ hright) (boundary_apply c₀ hleft) (boundary_apply c₁ hright)⟩

end AtiyahSinger.ComplexBundle
