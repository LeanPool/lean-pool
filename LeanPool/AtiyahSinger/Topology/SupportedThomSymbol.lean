/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Topology.SupportedThomForwardSymbol

/-!
# The supported Thom symbol and its compact control

Proves continuity of the exterior tensor symbol and its inverse off the compact
zero control of the specified support triple.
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

section Cutoff

variable (ρ : C(X, I)) (U : Set X) (hU : IsOpen U)
  (hcontrol : a.datum.control ⊆ U) (hzero : ∀ x ∈ U, ρ x = 0)
  (L : Set X) (hL : IsCompact L) (hone : ∀ x ∉ L, ρ x = 1)

local notation "Control" =>
  Set.ofPred (fun z : TotalSpace Unit E ↦
    Bundle.TotalSpace.proj z ∈ L ∧ Bundle.TotalSpace.snd z = 0)
local notation "d" => a.datum.cutoffLinearMap ρ
local notation "d'" => a.datum.inverse.cutoffLinearMap ρ

omit [LocallyCompactSpace X] in
include hinner hU hcontrol hzero hone in
/-- The tensor symbol and its explicit inverse are continuous off the compact zero control. -/
theorem supportedThom_symbol_properties :
    (∀ z : (Controlᶜ : Set (TotalSpace Unit E)),
      (ρ z.val.proj : ℝ) ^ 2 + ‖z.val.snd‖ ^ 2 ≠ 0) ∧
    Continuous (fun z : TotalSpace Unit (Restrict PullSource Controlᶜ) ↦
      (⟨z.proj, thomTensorSymbol (d z.proj.val.proj) (d' z.proj.val.proj)
        z.proj.val.snd z.snd⟩ : TotalSpace Unit (Restrict PullTarget Controlᶜ))) ∧
    Continuous (fun z : TotalSpace Unit (Restrict PullTarget Controlᶜ) ↦
      (⟨z.proj, thomTensorSymbolInverse (d z.proj.val.proj) (d' z.proj.val.proj)
        (ρ z.proj.val.proj : ℝ) z.proj.val.snd z.snd⟩ :
          TotalSpace Unit (Restrict PullSource Controlᶜ))) := by
  /- Stage 1: outside the zero control, either the fiber vector is nonzero or its
  base is outside L, where rho=1. Thus the same sum of squares never vanishes.
  Stage 2: the two original cutoff maps and the full Clifford symbol are continuous.
  Their tensor products, transported through the vector-preserving pullback/tensor
  comparisons, give precisely the four signed blocks of the forward symbol.
  Stage 3: restrict that map to the same complement. The already proved tensor
  inverse laws give its fiberwise bijectivity and identify its inverse with the
  specified reciprocal block. Apply finite-rank inverse continuity on the original
  bundle topology; no new inverse, metric or support control is selected. -/
  let Z := TotalSpace Unit E
  let p : C(Z, X) := ⟨π Unit E, continuous_proj⟩
  let : IsFiniteRank PullSource := isFiniteRank_pullback (E := Source) p
  let : IsFiniteRank PullTarget := isFiniteRank_pullback (E := Target) p
  -- The same compact control excludes the joint zero of the cutoff and fiber vector.
  have hnonzero (z : (Controlᶜ : Set Z)) :
      (ρ z.val.proj : ℝ) ^ 2 + ‖z.val.snd‖ ^ 2 ≠ 0 := by
    by_cases hv : z.val.snd = 0
    · have hx : z.val.proj ∉ L := fun hx ↦ z.property ⟨hx, hv⟩
      rw [hone z.val.proj hx, hv]
      norm_num
    · exact ne_of_gt (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos (norm_pos_iff.mpr hv)))
  let : IsFiniteRank (Restrict PullSource Controlᶜ) := isFiniteRank_restrict _
  let : IsFiniteRank (Restrict PullTarget Controlᶜ) := isFiniteRank_restrict _
  -- The original invertible boundary map has a continuous inverse on this same complement.
  have inverse_continuous
      (g : Hom (Restrict PullSource Controlᶜ) (Restrict PullTarget Controlᶜ))
      (j : ∀ z : (Controlᶜ : Set Z),
        (Restrict PullSource Controlᶜ) z ≃ₗ[ℂ] (Restrict PullTarget Controlᶜ) z)
      (hj : ∀ z, (j z).toLinearMap = g.linearMap z) :
      Continuous (fun z : TotalSpace Unit (Restrict PullTarget Controlᶜ) ↦
        (⟨z.proj, (j z.proj).symm z.snd⟩ :
          TotalSpace Unit (Restrict PullSource Controlᶜ))) := by
    as_aux_lemma =>
      have hg (z : (Controlᶜ : Set Z)) : Function.Bijective (g.linearMap z) := by
        rw [← hj z]
        exact (j z).bijective
      apply (g.continuous_inverse hg).congr
      intro z
      have he : LinearEquiv.ofBijective (g.linearMap z.proj) (hg z.proj) = j z.proj := by
        apply LinearEquiv.ext
        intro v
        rw [LinearEquiv.ofBijective_apply]
        exact LinearMap.congr_fun (hj z.proj).symm v
      exact congrArg (fun t : (Restrict PullSource Controlᶜ) z.proj ≃ₗ[ℂ]
          (Restrict PullTarget Controlᶜ) z.proj ↦ (⟨z.proj, t.symm z.snd⟩ :
            TotalSpace Unit (Restrict PullSource Controlᶜ))) he
  let forwardMap (z : Z) : PullSource z →ₗ[ℂ] PullTarget z :=
    thomTensorSymbol (d z.proj) (d' z.proj) z.snd
  let forward : Hom PullSource PullTarget :=
    { linearMap := forwardMap
      continuous_total := continuous_thomTensorSymbol E hinner a ρ U hU hcontrol hzero }
  -- Restrict the continuous block to the same exterior, then use its exact inverse laws.
  let f := forward.restrict Controlᶜ
  let e (z : (Controlᶜ : Set Z)) : PullSource z.val ≃ₗ[ℂ] PullTarget z.val := by
    have hlaws := thomTensorSymbol_inverse_laws (d z.val.proj) (d' z.val.proj)
      (ρ z.val.proj : ℝ) z.val.snd
      (a.datum.cutoffHom_inverse_comp ρ U hU hcontrol hzero z.val.proj).1
      (a.datum.cutoffHom_inverse_comp ρ U hU hcontrol hzero z.val.proj).2 (hnonzero z)
    exact
      { toLinearMap := forwardMap z.val
        invFun := thomTensorSymbolInverse (d z.val.proj) (d' z.val.proj)
          (ρ z.val.proj : ℝ) z.val.snd
        left_inv := hlaws.1
        right_inv := hlaws.2 }
  refine ⟨hnonzero, f.continuous_total, ?_⟩
  change Continuous (fun z : TotalSpace Unit (Restrict PullTarget Controlᶜ) ↦
    (⟨z.proj, (e z.proj).symm z.snd⟩ : TotalSpace Unit (Restrict PullSource Controlᶜ)))
  apply inverse_continuous f e
  intro z
  change forwardMap z.val = forwardMap z.val
  rfl

end Cutoff

end AtiyahSinger.ComplexBundle
