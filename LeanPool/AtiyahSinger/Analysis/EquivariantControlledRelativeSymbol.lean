/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Analysis.EquivariantCotangentExteriorSmoothing
public import LeanPool.AtiyahSinger.Analysis.EquivariantRelativeHomogeneousTripleSmoothing
public import LeanPool.AtiyahSinger.Analysis.EquivariantSymbolCovariance
public import LeanPool.AtiyahSinger.Geometry.EquivariantControlledExteriorExtension
public import LeanPool.AtiyahSinger.Geometry.EquivariantRelativeCotangentRadial
public import LeanPool.AtiyahSinger.Topology.EquivariantCotangentBaseFlattening
public import LeanPool.AtiyahSinger.Topology.EquivariantHomotopyControl

/-!
# Relative smooth symbols with a prescribed common compact window

Public module ID: M0492.

One original equivariant cotangent boundary is smoothed, flattened at base
infinity, normalized radially, and smoothed homogeneously on the same bundles.
The specified nested compact windows and invariant cutoffs control every
homotopy. The final multiplier is invertible off the middle window, while the
symbol equals it off the last window. The combined actual homotopy can thus
be restricted through any common open image containing that last window.

This assembles the relative representative construction of SG III.13.3--13.4
with the original equivariant support model. No equality of analytic indices,
properness of an open inclusion, or finite CW model is used.
-/

@[expose] public noncomputable section

namespace AtiyahSinger.ComplexBundle

open Bundle IsManifold TopologicalSpace
open scoped Manifold ContDiff Topology


variable {n r q : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [hM : IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ M]
  [hT : T2Space M] [hSC : SecondCountableTopology M] [hC : CompactSpace M]
  {E F : M → Type}
  [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace ℂ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℂ (Fin r)) E)]
  [FiberBundle (EuclideanSpace ℂ (Fin r)) E]
  [VectorBundle ℂ (EuclideanSpace ℂ (Fin r)) E]
  [∀ x, NormedAddCommGroup (F x)] [∀ x, NormedSpace ℂ (F x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℂ (Fin q)) F)]
  [FiberBundle (EuclideanSpace ℂ (Fin q)) F]
  [VectorBundle ℂ (EuclideanSpace ℂ (Fin q)) F]
  [hE : IsSmoothComplexBundle (n := n) (r := r) E]
  [hF : IsSmoothComplexBundle (n := n) (r := q) F]

attribute [local instance] t2Space_cotangent locallyCompactSpace_cotangent
  isFiniteRank_pullback

variable {V HG G : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [hDim : FiniteDimensional ℝ V]
  [TopologicalSpace HG] (IG : ModelWithCorners ℝ V HG)
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [ChartedSpace HG G]
  [hG : IsManifold IG ∞ G] [hGC : CompactSpace G] [hGT : T2Space G]
  [MulAction G M] [ContinuousSMul G M]
  [hAction : ContMDiffSMul IG 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ G M]
  (σE : letI := modelTopology (EuclideanSpace ℂ (Fin r)) E
    EquivariantStructure G E)
  (σF : letI := modelTopology (EuclideanSpace ℂ (Fin q)) F
    EquivariantStructure G F)
  (hσE : σE.IsSmooth (n := n) (r := r) IG)
  (hσF : σF.IsSmooth (n := n) (r := q) IG)

omit hGC hGT in
private theorem exists_compound_equivariantHomotopy
    {X Y : Type*} [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
    {A B : X → Type*} [∀ x, AddCommGroup (A x)] [∀ x, Module ℂ (A x)]
    [TopologicalSpace (TotalSpace Unit A)] [∀ x, AddCommGroup (B x)] [∀ x, Module ℂ (B x)]
    [TopologicalSpace (TotalSpace Unit B)]
    {ρA : EquivariantStructure G A} {ρB : EquivariantStructure G B}
    {a₀ a₁ a₂ a₃ : CompactSupportTriple A B}
    (h₁ : a₁.IsEquivariant ρA ρB) (h₂ : a₂.IsEquivariant ρA ρB)
    (H₀ : CompactSupportTriple.EquivariantHomotopy ρA ρB a₀ a₁)
    (H₁ : CompactSupportTriple.EquivariantHomotopy ρA ρB a₁ a₂)
    (H₂ : CompactSupportTriple.EquivariantHomotopy ρA ρB a₂ a₃)
    (project : X → Y) (K : Set Y)
    (hH₀ : ∀ z ∈ H₀.control, project z ∈ K) (hH₁ : ∀ z ∈ H₁.control, project z ∈ K)
    (hH₂ : ∀ z ∈ H₂.control, project z ∈ K) :
    ∃ H : CompactSupportTriple.EquivariantHomotopy ρA ρB a₀ a₃,
      ∀ z ∈ H.control, project z ∈ K := by
  obtain ⟨H01, hH01⟩ := H₀.exists_trans_control h₁ H₁
  obtain ⟨H, hH⟩ := H01.exists_trans_control h₂ H₂
  refine ⟨H, fun z hz ↦ ?_⟩
  rw [hH, hH01] at hz
  rcases hz with (hz | hz) | hz
  · exact hH₀ z hz
  · exact hH₁ z hz
  · exact hH₂ z hz

include hDim hM hT hSC hC hE hF hG hGC hGT hAction hσE hσF

omit hC hDim hGT in
private theorem exists_equivariant_smooth_relative_symbol_of_radial
    (g₀ : SmoothCotangentMetric (n := n) (M := M))
    (hg₀ : ∀ (g : G) (x : M) (ξ : CotangentFiber (n := n) x),
      g₀.length (g • x)
        (cotangentDiffeomorphMap
          (Diffeomorph.smul (M := M) IG 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ g)
          ⟨x, ξ⟩).snd = g₀.length x ξ)
    (K₁ K₂ : Set M) (hK₁ : IsCompact K₁) (hK₂ : IsCompact K₂) (h12 : K₁ ⊆ interior K₂)
    (hK₂i : ∀ (g : G) (x : M), g • x ∈ K₂ ↔ x ∈ K₂)
    (χ₁ : M → ℝ) (hχ₁ : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, ℝ) ∞ χ₁)
    (hχ₁support : tsupport χ₁ ⊆ K₁ᶜ) (hχ₁one : ∀ x ∉ K₂, χ₁ x = 1)
    (hχ₁bounds : ∀ x, 0 ≤ χ₁ x ∧ χ₁ x ≤ 1)
    (hχ₁inv : ∀ (g : G) (x : M), χ₁ (g • x) = χ₁ x) :
    letI := modelTopology (EuclideanSpace ℂ (Fin r)) E
    letI := modelTopology (EuclideanSpace ℂ (Fin q)) F
    letI := smoothCotangentMulAction (n := n) (G := G) (M := M) IG
    letI := contMDiffSMul_smoothCotangent (n := n) (G := G) (M := M) IG
    letI : ContinuousSMul G (CotangentTotalSpace (n := n) (M := M)) :=
      ContMDiffSMul.continuousSMul (I := IG)
        (I' := 𝓘(ℝ, EuclideanSpace ℝ (Fin n)).prod 𝓘(ℝ, CotangentModel n)) ∞
    let CT := CotangentTotalSpace (n := n) (M := M)
    ∀ (a a₂ : CompactSupportTriple
        ((cotangentProjection (n := n) (M := M) : _ → M) *ᵖ E)
        ((cotangentProjection (n := n) (M := M) : _ → M) *ᵖ F))
      (c : Hom E F),
      IsSmoothBundleMap (n := n) (r := r) (q := q) c.linearMap →
      c.IsEquivariant σE σF →
      (∀ x ∉ K₁, Function.Bijective (c.linearMap x)) →
      (a₂.control = cotangentZeroSection '' K₁) →
      (∀ (x : M) (ξ : CotangentFiber (n := n) x) (t : ℝ), 0 < t →
        ∀ (hξ : (⟨x, ξ⟩ : CT) ∈ a₂.controlᶜ) (htξ : (⟨x, t • ξ⟩ : CT) ∈ a₂.controlᶜ),
          a₂.boundary.linearEquiv ⟨⟨x, t • ξ⟩, htξ⟩ = a₂.boundary.linearEquiv ⟨⟨x, ξ⟩, hξ⟩) →
      (∀ (x : M) (_hx : x ∉ K₁) (ξ : CotangentFiber (n := n) x)
        (hξ : (⟨x, ξ⟩ : CT) ∈ a₂.controlᶜ) (v : E x),
        a₂.boundary.linearEquiv ⟨⟨x, ξ⟩, hξ⟩ v = c.linearMap x v) →
      a₂.IsEquivariant (σE.pullback cotangentProjection (fun _ _ ↦ rfl))
        (σF.pullback cotangentProjection (fun _ _ ↦ rfl)) →
      ∀ (initialHomotopy : CompactSupportTriple.EquivariantHomotopy
        (σE.pullback cotangentProjection (fun _ _ ↦ rfl))
        (σF.pullback cotangentProjection (fun _ _ ↦ rfl)) a a₂),
        (∀ z ∈ initialHomotopy.control, z.proj ∈ K₁) →
      ∃ c : Hom E F,
        IsSmoothBundleMap (n := n) (r := r) (q := q) c.linearMap ∧
        c.IsEquivariant σE σF ∧
        (∀ x ∉ K₁, Function.Bijective (c.linearMap x)) ∧
        ∃ s : homogeneousGlobalSymbolSpace (n := n) (r := r) (q := q) E F 0,
          IsEllipticGlobalSymbol E F s.val ∧
          (∀ (g : G) (x : M) (ξ : CotangentFiber (n := n) x), ξ ≠ 0 →
            equivariantGlobalSymbolLinearMap IG σE σF g s.val x ξ = s.val x ξ) ∧
          (∀ x ∉ K₂, ∀ ξ v, s.val x ξ v = c.linearMap x v) ∧
          ∃ b : CompactSupportTriple
              ((cotangentProjection (n := n) (M := M) : _ → M) *ᵖ E)
              ((cotangentProjection (n := n) (M := M) : _ → M) *ᵖ F),
            b.control = cotangentZeroSection '' K₂ ∧
            (∀ (z : (b.controlᶜ : Set (CotangentTotalSpace (n := n) (M := M))))
              (v : E z.val.proj), b.boundary.linearEquiv z v = s.val z.val.proj z.val.snd v) ∧
            b.IsEquivariant (σE.pullback cotangentProjection (fun _ _ ↦ rfl))
              (σF.pullback cotangentProjection (fun _ _ ↦ rfl)) ∧
            ∃ H : CompactSupportTriple.EquivariantHomotopy
                (σE.pullback cotangentProjection (fun _ _ ↦ rfl))
                (σF.pullback cotangentProjection (fun _ _ ↦ rfl)) a b,
              ∀ z ∈ H.control, z.proj ∈ K₂ := by
  classical
  let := modelTopology (EuclideanSpace ℂ (Fin r)) E
  let := modelTopology (EuclideanSpace ℂ (Fin q)) F
  let : IsFiniteRank E := isFiniteRank_model (EuclideanSpace ℂ (Fin r)) E
  let : IsFiniteRank F := isFiniteRank_model (EuclideanSpace ℂ (Fin q)) F
  let : ∀ x, FiniteDimensional ℂ (E x) := fun x ↦
    VectorBundle.finiteDimensional ℂ (EuclideanSpace ℂ (Fin r)) E x
  let : ∀ x, FiniteDimensional ℂ (F x) := fun x ↦
    VectorBundle.finiteDimensional ℂ (EuclideanSpace ℂ (Fin q)) F x
  let := smoothCotangentMulAction (n := n) (G := G) (M := M) IG
  let := contMDiffSMul_smoothCotangent (n := n) (G := G) (M := M) IG
  let : ContinuousSMul G (CotangentTotalSpace (n := n) (M := M)) :=
    ContMDiffSMul.continuousSMul (I := IG)
      (I' := 𝓘(ℝ, EuclideanSpace ℝ (Fin n)).prod 𝓘(ℝ, CotangentModel n)) ∞
  intro CT a a₂ c hc hcg hcBijective ha₂control ha₂hom ha₂c ha₂ initialHomotopy hprefix
  let cL (x : M) : E x →L[ℂ] F x := (c.linearMap x).toContinuousLinearMap
  obtain ⟨s, hs, hsext, b, hbcontrol, hbs, hb, H₃, hH₃⟩ :=
    exists_equivariant_smooth_homogeneous_triple_relative IG σE σF hσE hσF
      g₀ hg₀ K₁ K₂ hK₁ hK₂ h12 hK₂i cL hc a₂ ha₂control ha₂hom ha₂c ha₂
      χ₁ hχ₁ hχ₁support hχ₁one hχ₁bounds hχ₁inv
  -- The actual boundary square gives fixedness of the same symbol at every nonzero covector.
  have hsg : ∀ (g : G) (x : M) (ξ : CotangentFiber (n := n) x), ξ ≠ 0 →
      equivariantGlobalSymbolLinearMap IG σE σF g s.val x ξ = s.val x ξ := by
    apply (equivariantGlobalSymbolLinearMap_eq_iff IG σE σF s.val).mpr
    intro g x ξ hξ v
    have hz : (⟨x, ξ⟩ : CT) ∈ b.controlᶜ := by
      intro h
      rw [hbcontrol] at h
      obtain ⟨y, _, he⟩ := h
      have hy : y = x := congrArg (fun z : CT ↦ z.proj) he
      subst y
      exact hξ (TotalSpace.mk_injective x he).symm
    let z : (b.controlᶜ : Set CT) := ⟨⟨x, ξ⟩, hz⟩
    let gz : (b.controlᶜ : Set CT) :=
      ⟨g • z.val, fun h ↦ hz ((hb.invariant_control g z.val).mp h)⟩
    exact (hbs gz (σE.linearMap g x v)).symm.trans
      ((hb.boundary_intertwines g z v).trans (congrArg (σF.linearMap g x) (hbs z v)))
  obtain ⟨H, hH⟩ := initialHomotopy.exists_trans_control ha₂ H₃
  refine ⟨c, hc, hcg, hcBijective, s, hs, hsg, ?_, b, hbcontrol, hbs, hb, H, ?_⟩
  · intro x hx ξ v
    exact congrArg (fun A ↦ A v) (hsext x hx ξ)
  · intro z hz
    rw [hH] at hz
    rcases hz with hz | hz
    · exact (h12.trans interior_subset) (hprefix z hz)
    · rw [hH₃] at hz
      obtain ⟨x, hx, rfl⟩ := hz
      exact hx

-- Keep four original dependent cylinders and their two native pullback bundle models together.
omit hDim hGT in
/-- Smooth a relative cotangent class without letting any homotopy leave its prescribed window. -/
theorem CompactSupportTriple.exists_equivariant_smooth_relative_symbol
    (g₀ : SmoothCotangentMetric (n := n) (M := M))
    (hg₀ : ∀ (g : G) (x : M) (ξ : CotangentFiber (n := n) x),
      g₀.length (g • x)
        (cotangentDiffeomorphMap
          (Diffeomorph.smul (M := M) IG 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ g)
          ⟨x, ξ⟩).snd = g₀.length x ξ)
    (K₀ K₁ K₂ : Set M) (hK₀ : IsCompact K₀) (hK₁ : IsCompact K₁)
    (hK₂ : IsCompact K₂) (h01 : K₀ ⊆ K₁) (h12 : K₁ ⊆ interior K₂)
    (hK₁i : ∀ (g : G) (x : M), g • x ∈ K₁ ↔ x ∈ K₁)
    (hK₂i : ∀ (g : G) (x : M), g • x ∈ K₂ ↔ x ∈ K₂)
    (χ₀ χ₁ : M → ℝ)
    (hχ₀ : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, ℝ) ∞ χ₀)
    (hχ₁ : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, ℝ) ∞ χ₁)
    (hχ₀support : tsupport χ₀ ⊆ K₀ᶜ) (hχ₁support : tsupport χ₁ ⊆ K₁ᶜ)
    (hχ₀one : ∀ x ∉ K₁, χ₀ x = 1) (hχ₁one : ∀ x ∉ K₂, χ₁ x = 1)
    (hχ₁bounds : ∀ x, 0 ≤ χ₁ x ∧ χ₁ x ≤ 1)
    (hχ₀inv : ∀ (g : G) (x : M), χ₀ (g • x) = χ₀ x)
    (hχ₁inv : ∀ (g : G) (x : M), χ₁ (g • x) = χ₁ x)
    (a : letI := modelTopology (EuclideanSpace ℂ (Fin r)) E
      letI := modelTopology (EuclideanSpace ℂ (Fin q)) F
      CompactSupportTriple
        ((cotangentProjection (n := n) (M := M) : _ → M) *ᵖ E)
        ((cotangentProjection (n := n) (M := M) : _ → M) *ᵖ F))
    (hControl : letI := modelTopology (EuclideanSpace ℂ (Fin r)) E
      letI := modelTopology (EuclideanSpace ℂ (Fin q)) F
      a.control = cotangentZeroSection '' K₀)
    (ha : letI := modelTopology (EuclideanSpace ℂ (Fin r)) E
      letI := modelTopology (EuclideanSpace ℂ (Fin q)) F
      letI := smoothCotangentMulAction (n := n) (G := G) (M := M) IG
      letI := contMDiffSMul_smoothCotangent (n := n) (G := G) (M := M) IG
      letI : ContinuousSMul G (CotangentTotalSpace (n := n) (M := M)) :=
        ContMDiffSMul.continuousSMul (I := IG)
          (I' := 𝓘(ℝ, EuclideanSpace ℝ (Fin n)).prod 𝓘(ℝ, CotangentModel n)) ∞
      a.IsEquivariant (σE.pullback cotangentProjection (fun _ _ ↦ rfl))
        (σF.pullback cotangentProjection (fun _ _ ↦ rfl))) :
    letI := modelTopology (EuclideanSpace ℂ (Fin r)) E
    letI := modelTopology (EuclideanSpace ℂ (Fin q)) F
    letI := smoothCotangentMulAction (n := n) (G := G) (M := M) IG
    letI := contMDiffSMul_smoothCotangent (n := n) (G := G) (M := M) IG
    letI : ContinuousSMul G (CotangentTotalSpace (n := n) (M := M)) :=
      ContMDiffSMul.continuousSMul (I := IG)
        (I' := 𝓘(ℝ, EuclideanSpace ℝ (Fin n)).prod 𝓘(ℝ, CotangentModel n)) ∞
    ∃ c : Hom E F,
      IsSmoothBundleMap (n := n) (r := r) (q := q) c.linearMap ∧
      c.IsEquivariant σE σF ∧
      (∀ x ∉ K₁, Function.Bijective (c.linearMap x)) ∧
      ∃ s : homogeneousGlobalSymbolSpace (n := n) (r := r) (q := q) E F 0,
        IsEllipticGlobalSymbol E F s.val ∧
        (∀ (g : G) (x : M) (ξ : CotangentFiber (n := n) x), ξ ≠ 0 →
          equivariantGlobalSymbolLinearMap IG σE σF g s.val x ξ = s.val x ξ) ∧
        (∀ x ∉ K₂, ∀ ξ v, s.val x ξ v = c.linearMap x v) ∧
        ∃ b : CompactSupportTriple
            ((cotangentProjection (n := n) (M := M) : _ → M) *ᵖ E)
            ((cotangentProjection (n := n) (M := M) : _ → M) *ᵖ F),
          b.control = cotangentZeroSection '' K₂ ∧
          (∀ (z : (b.controlᶜ : Set (CotangentTotalSpace (n := n) (M := M))))
            (v : E z.val.proj), b.boundary.linearEquiv z v = s.val z.val.proj z.val.snd v) ∧
          b.IsEquivariant (σE.pullback cotangentProjection (fun _ _ ↦ rfl))
            (σF.pullback cotangentProjection (fun _ _ ↦ rfl)) ∧
          ∃ H : CompactSupportTriple.EquivariantHomotopy
              (σE.pullback cotangentProjection (fun _ _ ↦ rfl))
              (σF.pullback cotangentProjection (fun _ _ ↦ rfl)) a b,
            ∀ z ∈ H.control, z.proj ∈ K₂ := by
  classical
  let := modelTopology (EuclideanSpace ℂ (Fin r)) E
  let := modelTopology (EuclideanSpace ℂ (Fin q)) F
  let : IsFiniteRank E := isFiniteRank_model (EuclideanSpace ℂ (Fin r)) E
  let : IsFiniteRank F := isFiniteRank_model (EuclideanSpace ℂ (Fin q)) F
  let : ∀ x, FiniteDimensional ℂ (E x) := fun x ↦
    VectorBundle.finiteDimensional ℂ (EuclideanSpace ℂ (Fin r)) E x
  let : ∀ x, FiniteDimensional ℂ (F x) := fun x ↦
    VectorBundle.finiteDimensional ℂ (EuclideanSpace ℂ (Fin q)) F x
  let := smoothCotangentMulAction (n := n) (G := G) (M := M) IG
  let := contMDiffSMul_smoothCotangent (n := n) (G := G) (M := M) IG
  let : ContinuousSMul G (CotangentTotalSpace (n := n) (M := M)) :=
    ContMDiffSMul.continuousSMul (I := IG)
      (I' := 𝓘(ℝ, EuclideanSpace ℝ (Fin n)).prod 𝓘(ℝ, CotangentModel n)) ∞
  let CT := CotangentTotalSpace (n := n) (M := M)
  have hproj (z : CT) (hz : z ∈ a.control) : z.proj ∈ K₀ := by
    rw [hControl] at hz
    obtain ⟨x, hx, rfl⟩ := hz
    exact hx
  -- Smooth the boundary with its original control before taking exterior zero-fiber values.
  let exterior := Classical.choice
    (a.exists_equivariant_smooth_exterior_cotangent_boundary IG σE σF hσE hσF K₀ hK₀ hControl ha)
  let a₀ := exterior.val.1
  let H₀ := exterior.val.2.1
  let τ := exterior.val.2.2
  have exteriorData := exterior.property
  have ha₀control := exteriorData.1
  have hH₀ := exteriorData.2.1
  have ha₀ := exteriorData.2.2.1
  have hτsmooth := exteriorData.2.2.2.1
  have hτzero := exteriorData.2.2.2.2
  have ha₀proj (z : CT) (hz : z ∈ a₀.control) : z.proj ∈ K₀ :=
    hproj z (ha₀control ▸ hz)
  have hK₀i (g : G) (x : M) : g • x ∈ K₀ ↔ x ∈ K₀ := by
    have hz (y : M) : (cotangentZeroSection y : CT) ∈ a.control ↔ y ∈ K₀ := by
      rw [hControl]
      constructor
      · rintro ⟨z, hz, he⟩
        have hzy : z = y := congrArg (fun z : CT ↦ z.proj) he
        exact hzy ▸ hz
      · intro hy
        exact ⟨y, hy, rfl⟩
    rw [← hz (g • x), ← hz x]
    exact ha.invariant_control g (cotangentZeroSection x)
  let W : Opens M := ⟨K₀ᶜ, hK₀.isClosed.isOpen_compl⟩
  have hWi (g : G) (x : M) : g • x ∈ W ↔ x ∈ W :=
    not_congr (hK₀i g x)
  let τL (x : W) : E x.val →L[ℂ] F x.val :=
    (show E x.val →ₗ[ℂ] F x.val from (τ.linearEquiv x).toLinearMap).toContinuousLinearMap
  have hτeq (g : G) (x : W) (v : E x.val) :
      τL ⟨g • x.val, (hWi g x.val).mpr x.property⟩ (σE.linearMap g x.val v) =
        σF.linearMap g x.val (τL x v) := by
    have hx : cotangentZeroSection x.val ∈ a₀.controlᶜ :=
      fun hz ↦ x.property (ha₀proj _ hz)
    have hgx : cotangentZeroSection (g • x.val) ∈ a₀.controlᶜ :=
      fun hz ↦ x.property ((hK₀i g x.val).mp (ha₀proj _ hz))
    change τ.linearEquiv ⟨g • x.val, (hWi g x.val).mpr x.property⟩
      (σE.linearMap g x.val v) = σF.linearMap g x.val (τ.linearEquiv x v)
    let gx : W := ⟨g • x.val, (hWi g x.val).mpr x.property⟩
    have hsource := LinearEquiv.congr_fun (hτzero x hx) v
    have htarget := LinearEquiv.congr_fun (hτzero gx hgx) (σE.linearMap g x.val v)
    have hcommutes := ha₀.boundary_intertwines g ⟨cotangentZeroSection x.val, hx⟩ v
    exact htarget.trans (hcommutes.trans (congrArg (σF.linearMap g x.val) hsource.symm))
  -- The supplied cutoff extends this same smooth exterior map without enlarging K₁.
  have extension :=
    exists_smooth_equivariant_extension_of_exterior_with_cutoff σE σF W hWi τL
      hτsmooth hτeq χ₀ hχ₀ hχ₀support hχ₀inv
  let c := extension.choose
  have hc := extension.choose_spec.1
  have hcg := extension.choose_spec.2.1
  have hcτ := extension.choose_spec.2.2.1
  have hcExterior (x : M) (hx : x ∉ K₁) (v : E x) :
      c.linearMap x v = τ.linearEquiv ⟨x, fun h ↦ hx (h01 h)⟩ v := by
    have h := hcτ ⟨x, fun h ↦ hx (h01 h)⟩ v
    change c.linearMap x v = (χ₀ x : ℂ) •
      τ.linearEquiv ⟨x, fun h ↦ hx (h01 h)⟩ v at h
    simpa only [hχ₀one x hx, Complex.ofReal_one, one_smul] using h
  have hcBijective (x : M) (hx : x ∉ K₁) : Function.Bijective (c.linearMap x) := by
    have heq : (c.linearMap x : E x → F x) =
        τ.linearEquiv ⟨x, fun h ↦ hx (h01 h)⟩ := funext (hcExterior x hx)
    rw [heq]
    exact (τ.linearEquiv ⟨x, fun h ↦ hx (h01 h)⟩).bijective
  -- Flatten outside K₁; every intermediate control is still the original zero-section control.
  have hχ₀zero (z : CT) (hz : z ∈ a₀.control) : χ₀ z.proj = 0 := by
    by_contra hne
    exact hχ₀support (subset_tsupport χ₀ hne) (ha₀proj z hz)
  have flattening :=
    exists_equivariant_cotangent_base_flattening IG (FiniteBundle.ofFamily E)
      (FiniteBundle.ofFamily F) σE σF a₀ ha₀ K₁
      (fun z hz ↦ h01 (ha₀proj z hz)) ⟨χ₀, hχ₀.continuous⟩ hχ₀zero hχ₀one hχ₀inv
  let a₁ := flattening.choose
  have ha₁ := flattening.choose_spec.1
  have ha₁control := flattening.choose_spec.2.1
  have ha₁ext := flattening.choose_spec.2.2.1
  let H₁ := flattening.choose_spec.2.2.2.choose
  have hH₁ := flattening.choose_spec.2.2.2.choose_spec
  let τ₁ : RelativeTriple E F K₁ᶜ := τ.restrictTo (Set.compl_subset_compl.mpr h01)
  have ha₁τ (z : CT) (hz : z.proj ∉ K₁) (hz' : z ∈ a₁.controlᶜ) :
      a₁.boundary.linearEquiv ⟨z, hz'⟩ = τ₁.linearEquiv ⟨z.proj, hz⟩ := by
    apply LinearEquiv.ext
    intro v
    have hzero : cotangentZeroSection z.proj ∈ a₀.controlᶜ :=
      fun h ↦ hz (h01 (ha₀proj (cotangentZeroSection z.proj) h))
    exact (congrArg (fun L ↦ L v) (ha₁ext z.proj hz z.snd hz')).trans
      ((congrArg (fun L ↦ L v) (hτzero ⟨z.proj, fun h ↦ hz (h01 h)⟩ hzero)).symm.trans
        (Iso.restrictTo_apply τ (Set.compl_subset_compl.mpr h01) ⟨z.proj, hz⟩ v).symm)
  -- Normalize only the same real fibers, keeping their exterior isomorphism fixed.
  have radial :=
    exists_equivariant_relative_radial_cotangent_representative IG
      (FiniteBundle.ofFamily E) (FiniteBundle.ofFamily F) σE σF a₁ ha₁ K₁ hK₁ hK₁i
      (fun z hz ↦ h01 (ha₀proj z (ha₁control ▸ hz))) τ₁ ha₁τ
  let a₂ := radial.choose
  have ha₂ := radial.choose_spec.1
  have ha₂control := radial.choose_spec.2.1
  have ha₂hom := radial.choose_spec.2.2.1
  have ha₂ext := radial.choose_spec.2.2.2.1
  let H₂ := radial.choose_spec.2.2.2.2.choose
  have hH₂ := radial.choose_spec.2.2.2.2.choose_spec
  let cL (x : M) : E x →L[ℂ] F x := (c.linearMap x).toContinuousLinearMap
  have ha₂c (x : M) (hx : x ∉ K₁) (ξ : CotangentFiber (n := n) x)
      (hξ : (⟨x, ξ⟩ : CT) ∈ a₂.controlᶜ) (v : E x) :
      a₂.boundary.linearEquiv ⟨⟨x, ξ⟩, hξ⟩ v = cL x v := by
    exact (congrArg (fun L ↦ L v) (ha₂ext ⟨x, ξ⟩ hx hξ)).trans
      ((Iso.restrictTo_apply τ (Set.compl_subset_compl.mpr h01) ⟨x, hx⟩ v).trans
        (hcExterior x hx v).symm)
  -- The first three homotopies stay in the middle compact window.
  obtain ⟨initialHomotopy, hprefix⟩ := exists_compound_equivariantHomotopy ha₀ ha₁ H₀ H₁ H₂
    (fun z : CT ↦ z.proj) K₁
    (fun z hz ↦ h01 (hproj z (hH₀ ▸ hz))) (fun z hz ↦ h01 (ha₀proj z (hH₁ ▸ hz))) hH₂
  exact exists_equivariant_smooth_relative_symbol_of_radial IG σE σF hσE hσF
    g₀ hg₀ K₁ K₂ hK₁ hK₂ h12 hK₂i χ₁ hχ₁ hχ₁support hχ₁one hχ₁bounds hχ₁inv
    a a₂ c hc hcg hcBijective ha₂control ha₂hom ha₂c ha₂ initialHomotopy hprefix

end AtiyahSinger.ComplexBundle
