/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Topology.SupportedThomAdditivity
public import LeanPool.AtiyahSinger.Topology.SupportedThomBoundaryInvariance
public import LeanPool.AtiyahSinger.Topology.SupportedThomCutoffIndependence

/-!
# Descent of the supported Thom operator

The tensor representatives descend to the unique homomorphism on compactly supported K-theory.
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

private theorem compactSupportClass_eq_zero_of_empty_control {Z : Type*}
    [TopologicalSpace Z] [LocallyCompactSpace Z] [T2Space Z]
    {A : Z → Type*} [∀ x, AddCommGroup (A x)] [∀ x, Module ℂ (A x)]
    [TopologicalSpace (TotalSpace Unit A)] [IsFiniteRank A]
    (c : CompactSupportTriple A A) (hempty : c.control = ∅) : c.compactSupportClass = 0 := by
  let ρ : C(Z, I) := ContinuousMap.const Z 1
  have ha : c.control ⊆ ∅ := by rw [hempty]
  let q := c.cutoffHom ρ ∅ isOpen_empty ha (by simp)
  have hout (x : Z) : x ∉ c.control := by simp [hempty]
  have hq (x : Z) (v : A x) :
      q.linearMap x v = c.boundary.linearEquiv ⟨x, hout x⟩ v := by
    refine (c.cutoffLinearMap_apply_of_not_mem ρ x (hout x) v).trans ?_
    change (1 : ℂ) • c.boundary.linearEquiv ⟨x, hout x⟩ v = _
    exact one_smul ℂ _
  have hbij (x : Z) : Function.Bijective (q.linearMap x) := by
    rw [show q.linearMap x = (c.boundary.linearEquiv ⟨x, hout x⟩).toLinearMap from
      LinearMap.ext (hq x)]
    exact (c.boundary.linearEquiv ⟨x, hout x⟩).bijective
  let e := q.toIso hbij
  let b := CompactSupportTriple.ofIso e
  have heq : c.compactSupportClass = b.compactSupportClass := by
    refine c.compactSupportClass_eq_of_boundary_restrictions b (Iso.refl A) (Iso.refl A)
      ∅ isCompact_empty ha (Set.empty_subset _) ?_
    intro x v
    exact (hq x.val v).symm
  exact heq.trans (CompactSupportTriple.compactSupportClass_ofIso e)

omit a in
-- Descend the prescribed tensor representatives through all support-triple relations.
/-- KA IV.1.10: tensoring every support representative defines one specified Thom operator. -/
theorem existsUnique_supportedThomHom :
    ∃! τ : CompactSupportKZero X →+ CompactSupportKZero (TotalSpace Unit E),
      ∀ (a : SupportBundleTriple X) (ρ : C(X, I)) (U : Set X) (hU : IsOpen U)
        (hcontrol : a.datum.control ⊆ U) (hzero : ∀ x ∈ U, ρ x = 0)
        (L : Set X) (hL : IsCompact L) (hone : ∀ x ∉ L, ρ x = 1),
        τ a.compactSupportClass =
          supportedThomProductClass E hinner a ρ U hU hcontrol hzero L hL hone := by
  /- Stage 1: exists_time_cutoff supplies admissible data for every original
  support triple. For two choices, pass to the union of compact controls and
  interpolate their cutoffs. Each interpolation still vanishes on a common
  neighborhood of the original control and equals one outside the common
  compact set. The tensor inverse formula yields a uniform boundary homotopy.
  Stage 2: the same tensor construction preserves isomorphism at infinity,
  direct sums and identity-triple relations. For an identity input one can
  use the constant cutoff one and empty control; its tensor symbol is globally
  invertible. For a general commuting boundary square, first enlarge the
  control so the square holds there, then choose a common vanishing cutoff.
  The inverse block transforms by the inverse square as well.
  Stage 3: descend through the existing supportTripleKZero universal property
  and its specified compact-support equivalence. Surjectivity of actual support
  representatives gives uniqueness. No class of the bare noncompact zero
  section and no arbitrary equivalence of K groups enters the construction.
  The cutoff pair gives a base odd operator of square -rho^2, while
  the exterior operator has square -norm(v)^2. The graded blocks therefore
  compose to -(rho^2 + norm(v)^2) times the identity; their inverse uses
  the negative reciprocal of this sum of squares. -/
  classical
  -- Choose admissible data only after showing that every such choice gives the same class.
  let CutoffData (a : SupportBundleTriple X) : Type _ :=
    { c : C(X, I) × Set X × Set X //
      IsOpen c.2.1 ∧ a.datum.control ⊆ c.2.1 ∧
      (∀ x ∈ c.2.1, c.1 x = 0) ∧ IsCompact c.2.2 ∧ ∀ x ∉ c.2.2, c.1 x = 1 }
  have hc (a : SupportBundleTriple X) : Nonempty (CutoffData a) := by
    obtain ⟨U, hU, hcontrol, L, hL, _hUL, ρ, hzero, hone⟩ :=
      exists_time_cutoff a.datum.control a.datum.isCompact_control
    exact ⟨⟨(ρ, U, L), hU, hcontrol, hzero, hL, hone⟩⟩
  let c (a : SupportBundleTriple X) : CutoffData a := Classical.choice (hc a)
  let value (a : SupportBundleTriple X) :=
    supportedThomProductClass E hinner a (c a).val.1 (c a).val.2.1
      (c a).property.1 (c a).property.2.1 (c a).property.2.2.1
      (c a).val.2.2 (c a).property.2.2.2.1 (c a).property.2.2.2.2
  have chosen (a : SupportBundleTriple X) (ρ : C(X, I)) (U : Set X) (hU : IsOpen U)
      (hcontrol : a.datum.control ⊆ U) (hzero : ∀ x ∈ U, ρ x = 0)
      (L : Set X) (hL : IsCompact L) (hone : ∀ x ∉ L, ρ x = 1) :
      value a = supportedThomProductClass E hinner a ρ U hU hcontrol hzero L hL hone :=
    supportedThomProductClass_eq_of_cutoff E hinner a (c a)
      ⟨(ρ, U, L), hU, hcontrol, hzero, hL, hone⟩
  -- First relation: enlarge the original isomorphism square, then use one cutoff on its exterior.
  have hi (a b : SupportBundleTriple X) (hab : a.IsIsomorphic b) : value a = value b := by
    obtain ⟨K, hK, ha, hb, u, v, hs⟩ := hab
    obtain ⟨U, hU, hKU, L, hL, _hUL, ρ, hzero, hone⟩ := exists_time_cutoff K hK
    exact (chosen a ρ U hU (ha.trans hKU) hzero L hL hone).trans
      ((supportedThomProductClass_eq_of_isomorphic E hinner a b K hK ha hb u v hs
        ρ U hU hKU hzero L hL hone).trans
        (chosen b ρ U hU (hb.trans hKU) hzero L hL hone).symm)
  -- Second relation: use one cutoff for the union of the two original controls.
  have hs (a b : SupportBundleTriple X) : value (a.sum b) = value a + value b := by
    obtain ⟨U, hU, hcontrol, L, hL, _hUL, ρ, hzero, hone⟩ :=
      exists_time_cutoff (a.datum.control ∪ b.datum.control)
        (a.datum.isCompact_control.union b.datum.isCompact_control)
    have ha : a.datum.control ⊆ U := Set.subset_union_left.trans hcontrol
    have hb : b.datum.control ⊆ U := Set.subset_union_right.trans hcontrol
    exact (chosen (a.sum b) ρ U hU hcontrol hzero L hL hone).trans
      ((supportedThomProductClass_sum E hinner a b ρ U hU ha hb hzero L hL hone).trans
        (congrArg₂ (· + ·) (chosen a ρ U hU ha hzero L hL hone).symm
          (chosen b ρ U hU hb hzero L hL hone).symm))
  -- Third relation: the constant-one cutoff for an identity triple has empty zero control.
  have hz (F : FiniteBundle X) : value (SupportBundleTriple.identity F) = 0 := by
    rw [chosen (SupportBundleTriple.identity F) (ContinuousMap.const X 1) ∅
      isOpen_empty (Set.empty_subset _) (by simp) ∅ isCompact_empty (by simp)]
    let proj : C(TotalSpace Unit E, X) := ⟨π Unit E, continuous_proj⟩
    let G := fun x : X ↦ (F.Fiber x ⊗[ℂ] Even x) × (F.Fiber x ⊗[ℂ] Odd x)
    let : IsFiniteRank ((π Unit E) *ᵖ G) := isFiniteRank_pullback (E := G) proj
    change (supportedThomTriple E hinner (SupportBundleTriple.identity F)
      (ContinuousMap.const X 1) ∅ isOpen_empty (Set.empty_subset _) (by simp)
      ∅ isCompact_empty (by simp)).compactSupportClass = 0
    apply compactSupportClass_eq_zero_of_empty_control
    ext z
    change (z.proj ∈ (∅ : Set X) ∧ z.snd = 0) ↔ z ∈ (∅ : Set (TotalSpace Unit E))
    simp
  -- Descend through the actual three-relation presentation and its specified geometric comparison.
  obtain ⟨τ, hτ, _hunique⟩ := supportTripleKZero_universal_property X value hi hs hz
  let τc := τ.comp (supportTripleKZeroCompactSupportEquiv (X := X)).symm.toAddMonoidHom
  have hτc (a : SupportBundleTriple X) (ρ : C(X, I)) (U : Set X) (hU : IsOpen U)
      (hcontrol : a.datum.control ⊆ U) (hzero : ∀ x ∈ U, ρ x = 0)
      (L : Set X) (hL : IsCompact L) (hone : ∀ x ∉ L, ρ x = 1) :
      τc a.compactSupportClass =
        supportedThomProductClass E hinner a ρ U hU hcontrol hzero L hL hone := by
    change τ (supportTripleKZeroCompactSupportEquiv.symm a.compactSupportClass) = _
    rw [supportTripleKZeroCompactSupportEquiv_symm_apply, hτ]
    exact chosen a ρ U hU hcontrol hzero L hL hone
  refine ⟨τc, hτc, ?_⟩
  intro other hother
  apply AddMonoidHom.ext
  intro z
  obtain ⟨a, rfl⟩ := supportBundleTriple_compactSupportClass_surjective z
  exact (hother a (c a).val.1 (c a).val.2.1 (c a).property.1 (c a).property.2.1
    (c a).property.2.2.1 (c a).val.2.2 (c a).property.2.2.2.1 (c a).property.2.2.2.2).trans
    (hτc a (c a).val.1 (c a).val.2.1 (c a).property.1 (c a).property.2.1
      (c a).property.2.2.1 (c a).val.2.2 (c a).property.2.2.2.1
      (c a).property.2.2.2.2).symm

omit a in
/-- The actual noncompact-base Thom homomorphism, fixed by all tensor representatives. -/
def supportedThomHom : CompactSupportKZero X →+ CompactSupportKZero (TotalSpace Unit E) :=
  (existsUnique_supportedThomHom E hinner).choose

/-- The Thom operator evaluates to the specified tensor triple for any admissible cutoff. -/
theorem supportedThomHom_class (ρ : C(X, I)) (U : Set X) (hU : IsOpen U)
    (hcontrol : a.datum.control ⊆ U) (hzero : ∀ x ∈ U, ρ x = 0)
    (L : Set X) (hL : IsCompact L) (hone : ∀ x ∉ L, ρ x = 1) :
    supportedThomHom E hinner a.compactSupportClass =
      supportedThomProductClass E hinner a ρ U hU hcontrol hzero L hL hone := by
  /- The defining unique homomorphism carries this equation for every original
  triple and every admissible cutoff. Extract that same characterization;
  no representative, boundary map or control is chosen independently. -/
  exact (existsUnique_supportedThomHom E hinner).choose_spec.1
    a ρ U hU hcontrol hzero L hL hone

end AtiyahSinger.ComplexBundle
