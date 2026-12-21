/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Geometry.EquivariantRelativeCotangentRadial

/-!
# Equivariant radial normalization of a cotangent support boundary

Public module ID: M1184.

A specified equivariant boundary on projection pullbacks is normalized along
positive real rays using an invariant metric on the original cotangent bundle.
The comparison is an actual fixed-action boundary homotopy outside one compact
invariant disk. This is the compact-base equivariant supplement to SG III.13,
Lemma 13.3; no proper pullback along the fiber contraction is used.
-/

@[expose] public noncomputable section

namespace AtiyahSinger

open Bundle ComplexBundle
open scoped Manifold ContDiff

variable {V HG : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [hDim : FiniteDimensional ℝ V]
  [TopologicalSpace HG] (IG : ModelWithCorners ℝ V HG)
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [ChartedSpace HG G] [hG : IsManifold IG ∞ G]
  [hGC : CompactSpace G] [hGT : T2Space G]
  {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [hM : IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ M]
  [hT : T2Space M] [hSC : SecondCountableTopology M] [hC : CompactSpace M]
  [MulAction G M] [ContinuousSMul G M]
  [hAction : ContMDiffSMul IG 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ G M]

attribute [local instance] t2Space_cotangent locallyCompactSpace_cotangent isFiniteRank_pullback

include hDim hG hGC hGT hM hT hSC hC hAction

-- Allow native pullback comparisons in the complete radial homotopy certificate.

omit hDim hGT in
/-- Radial normalization preserves the original equivariant support boundary class. -/
theorem exists_equivariant_radial_cotangent_representative
    (E F : FiniteBundle M)
    (ρE : EquivariantStructure G E.Fiber) (ρF : EquivariantStructure G F.Fiber) :
    letI := smoothCotangentMulAction (n := n) (G := G) (M := M) IG
    letI := contMDiffSMul_smoothCotangent (n := n) (G := G) (M := M) IG
    letI : ContinuousSMul G (CotangentTotalSpace (n := n) (M := M)) :=
      ContMDiffSMul.continuousSMul (I := IG)
        (I' := 𝓘(ℝ, EuclideanSpace ℝ (Fin n)).prod 𝓘(ℝ, CotangentModel n)) ∞
    ∀ a : CompactSupportTriple
        ((cotangentProjection (n := n) (M := M) : _ → M) *ᵖ E.Fiber)
        ((cotangentProjection (n := n) (M := M) : _ → M) *ᵖ F.Fiber),
      a.IsEquivariant (ρE.pullback cotangentProjection (fun _ _ ↦ rfl))
        (ρF.pullback cotangentProjection (fun _ _ ↦ rfl)) →
      ∃ b : CompactSupportTriple
          ((cotangentProjection (n := n) (M := M) : _ → M) *ᵖ E.Fiber)
          ((cotangentProjection (n := n) (M := M) : _ → M) *ᵖ F.Fiber),
        b.IsEquivariant (ρE.pullback cotangentProjection (fun _ _ ↦ rfl))
          (ρF.pullback cotangentProjection (fun _ _ ↦ rfl)) ∧
        b.control = cotangentZeroSet ∧
        (∀ (x : M) (ξ : CotangentFiber (n := n) x) (t : ℝ), 0 < t →
          ∀ (hξ : (⟨x, ξ⟩ : CotangentTotalSpace) ∈ b.controlᶜ)
            (htξ : (⟨x, t • ξ⟩ : CotangentTotalSpace) ∈ b.controlᶜ),
            b.boundary.linearEquiv ⟨⟨x, t • ξ⟩, htξ⟩ =
              b.boundary.linearEquiv ⟨⟨x, ξ⟩, hξ⟩) ∧
        a.EquivariantlyHomotopic b
          (ρE.pullback cotangentProjection (fun _ _ ↦ rfl))
          (ρF.pullback cotangentProjection (fun _ _ ↦ rfl)) := by
  classical
  let := smoothCotangentMulAction (n := n) (G := G) (M := M) IG
  let := contMDiffSMul_smoothCotangent (n := n) (G := G) (M := M) IG
  let : ContinuousSMul G (CotangentTotalSpace (n := n) (M := M)) :=
    ContMDiffSMul.continuousSMul (I := IG)
      (I' := 𝓘(ℝ, EuclideanSpace ℝ (Fin n)).prod 𝓘(ℝ, CotangentModel n)) ∞
  intro a ha
  let τ : RelativeTriple E.Fiber F.Fiber (Set.univ : Set M)ᶜ := {
    linearEquiv x := (x.property (Set.mem_univ _)).elim
    continuous_total := continuous_iff_continuousAt.mpr fun z ↦
      (z.proj.property (Set.mem_univ _)).elim
    continuous_symm := continuous_iff_continuousAt.mpr fun z ↦
      (z.proj.property (Set.mem_univ _)).elim }
  obtain ⟨b, hb, hcontrol, hscale, _, H, _⟩ :=
    exists_equivariant_relative_radial_cotangent_representative IG E F ρE ρF a ha
      Set.univ isCompact_univ (fun _ _ ↦ Iff.rfl) (fun _ _ ↦ Set.mem_univ _) τ
      (fun _ hz _ ↦ (hz (Set.mem_univ _)).elim)
  have hzero : b.control = cotangentZeroSet :=
    hcontrol.trans (Set.image_univ.trans range_cotangentZeroSection)
  exact ⟨b, hb, hzero, hscale, ⟨H⟩⟩

end AtiyahSinger
