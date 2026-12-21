/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Topology.SupportedThomSymbol

/-!
# The boundary and class of the supported Thom representative

Packages the tensor symbol on the complement of the compact control as a
support triple and takes its image in compactly supported K-theory.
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

variable (ρ : C(X, I)) (U : Set X) (hU : IsOpen U)
  (hcontrol : a.datum.control ⊆ U) (hzero : ∀ x ∈ U, ρ x = 0)
  (L : Set X) (hL : IsCompact L) (hone : ∀ x ∉ L, ρ x = 1)

local notation "Control" =>
  Set.ofPred (fun z : TotalSpace Unit E ↦
    Bundle.TotalSpace.proj z ∈ L ∧ Bundle.TotalSpace.snd z = 0)
local notation "d" => a.datum.cutoffLinearMap ρ
local notation "d'" => a.datum.inverse.cutoffLinearMap ρ

/-- The zero section over a compact base set is compact. -/
theorem isCompact_zeroSection_over_compact
    {B : Type*} [TopologicalSpace B] {F : B → Type*} [∀ x, Zero (F x)]
    [TopologicalSpace (TotalSpace Unit F)] {K : Set B} (hK : IsCompact K)
    (hzero : Continuous (fun x ↦ (⟨x, 0⟩ : TotalSpace Unit F))) :
    IsCompact {z : TotalSpace Unit F | z.proj ∈ K ∧ z.snd = 0} := by
  have h : {z : TotalSpace Unit F | z.proj ∈ K ∧ z.snd = 0} =
      (fun x ↦ (⟨x, 0⟩ : TotalSpace Unit F)) '' K := by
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
  rw [h]
  exact hK.image hzero

/-- The prescribed graded tensor symbol on the complement of the zero control. -/
def supportedThomBoundary : RelativeTriple PullSource PullTarget Controlᶜ :=
  have h := supportedThom_symbol_properties E hinner a ρ U hU hcontrol hzero L hone
  { linearEquiv z := thomTensorSymbolEquiv (d z.val.proj) (d' z.val.proj)
      (ρ z.val.proj : ℝ) z.val.snd
      (a.datum.cutoffHom_inverse_comp ρ U hU hcontrol hzero z.val.proj).1
      (a.datum.cutoffHom_inverse_comp ρ U hU hcontrol hzero z.val.proj).2 (h.1 z)
    continuous_total := h.2.1
    continuous_symm := h.2.2 }

/-- The supported Thom product has exactly the zero section over the enlarged base control. -/
def supportedThomTriple : CompactSupportTriple PullSource PullTarget where
  control := Control
  isCompact_control := isCompact_zeroSection_over_compact hL (continuous_zero_section E)
  boundary := supportedThomBoundary E hinner a ρ U hU hcontrol hzero L hone

omit [LocallyCompactSpace X] in
/-- The bundle symbol is the linear map underlying the supported boundary equivalence. -/
theorem supportedThomTriple_boundary_toLinearMap
    (z : ((supportedThomTriple E hinner a ρ U hU hcontrol hzero L hL hone).controlᶜ :
      Set (TotalSpace Unit E))) :
    ((supportedThomTriple E hinner a ρ U hU hcontrol hzero L hL hone).boundary.linearEquiv
      z).toLinearMap = thomTensorSymbol (d z.val.proj) (d' z.val.proj) z.val.snd :=
  rfl

/-- The actual compact-support class of the tensor triple, with the original total-space target. -/
def supportedThomProductClass : CompactSupportKZero (TotalSpace Unit E) :=
  let proj : C(TotalSpace Unit E, X) := ⟨π Unit E, continuous_proj (E := E)⟩
  letI := isFiniteRank_pullback (E := Source) proj
  letI := isFiniteRank_pullback (E := Target) proj
  (supportedThomTriple E hinner a ρ U hU hcontrol hzero L hL hone).compactSupportClass

/-- The supported Thom triple together with its control and its boundary evaluation. -/
def supportedThomTripleData :
    { T : CompactSupportTriple PullSource PullTarget //
      T.control = Control ∧
      ∀ (z : (T.controlᶜ : Set (TotalSpace Unit E))) (w : PullSource z.val),
        T.boundary.linearEquiv z w =
          thomTensorSymbol (d z.val.proj) (d' z.val.proj) z.val.snd w } :=
  ⟨supportedThomTriple E hinner a ρ U hU hcontrol hzero L hL hone, rfl,
    fun z w ↦ LinearMap.congr_fun
      (supportedThomTriple_boundary_toLinearMap E hinner a ρ U hU hcontrol hzero L hL hone z) w⟩

end AtiyahSinger.ComplexBundle
