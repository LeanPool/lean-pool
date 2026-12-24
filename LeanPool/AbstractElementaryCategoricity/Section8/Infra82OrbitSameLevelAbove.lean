/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section8.Infra82OrbitSameLevelMark
public import LeanPool.AbstractElementaryCategoricity.Section8.Infra82OrbitSameLevelJoint
public import LeanPool.AbstractElementaryCategoricity.Section8.Infra82OrbitSameLevelLists
public import LeanPool.AbstractElementaryCategoricity.Section8.Infra82OrbitSameLevelImage

/-!
Same-level arrows preserve bounded pair orbits.

Suppose first that a pair maps to another pair at the same level. The prescribed type of the mark
in the second base is the free extension of its type in the first base. For each bounded t in the
first upper object, Lemma 7.2 therefore says that its joint type with the mark in the second base
is the free extension of its old joint type. Choose bounded approximation lists in the old base
computing this joint type and its mark marginal at the needed testing arities, and include the base
entries of t. An isomorphism of the two bases matching these lists exists by bounded diagram
homogeneity in C. The approximation calculation and the testing bound show that it transports the
whole joint type. The first part of the Lemma gives an isomorphism of the pairs taking the old
tuple to its image.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- Same-level arrows preserve bounded pair orbits (Lemma 8.2, aec.tex 3327).
REPAIR OF STUB DECOMPOSITION (Dec 8): takes `hcompIso`, `hElig` (aec.tex 3301, standing assumptions
of
Section 8) for the image step's pair isomorphism test, and passes the mark marginal `hFree` to it.
-/
theorem infra_82_orbit_same_level_above {K : AbstractElementaryClass.{u}}
    {S : SystemShape.{u}} [CategoricalUnbounded K]
    (W : WorkingScheme K S) (P : StationaryPrescription K S W)
    (_hpack : IsWorkingPackage W) {DD : DistinguishedData W} (_harr : Section8Arrows W DD)
      (_hiso : P.CommutesWithIso) (hTA : P.TiedAlongGeneral)
    (hcompIso : ComponentwiseIso W) (hElig : EligibleSubclass W.eligible W.eligible)
    (R : Set Cardinal.{u}) (hR : EligibleSubclass W.eligible R) :
    ∃ T, ∃ _hT : EligibleSubclass R T,
      ∀ (M N : MarkedPair K S W P) (f : MarkedArrow K S W P M N),
        M.μ ∈ T → M.μ = N.μ →
        ∀ {ι : Type u} (t₁ t₂ : ι → Occurrence K S (W.asSystem M.hμ M.Y)), #ι < M.μ →
          (PairOrbitEq M M (Equiv.refl _) t₁ t₂ →
            PairOrbitEq N N (Equiv.refl _) (fun i => f.onY.mapOcc (t₁ i))
              (fun i => f.onY.mapOcc (t₂ i))) := by
  obtain ⟨θMark, hMark⟩ := infra_82_orbit_same_level_mark W P _hpack _harr _hiso hTA R hR
  obtain ⟨TJoint, hEJ, hJoint⟩ := infra_82_orbit_same_level_joint W P _hpack _harr _hiso R hR
  obtain ⟨θLists, hLists⟩ := infra_82_orbit_same_level_lists W P _hpack _harr _hiso R hR
  have hRJ : EligibleSubclass W.eligible TJoint := EligibleSubclass.trans hEJ hR
  obtain ⟨TImg, hEI, hImage⟩ :=
    infra_82_orbit_same_level_image W P _hpack _harr _hiso hcompIso hElig TJoint hRJ
  let θ := max θMark θLists
  refine ⟨eligibleTail TImg θ, (EligibleSubclass.trans hEI hEJ).tail θ, ?_⟩
  intro M N f hMT hlev ι t₁ t₂ hι horb
  have hMJ : M.μ ∈ TJoint := hEI.1 hMT.1
  have hMR : M.μ ∈ R := hEJ.1 hMJ
  have hθ : θ ≤ M.μ := hMT.2
  have hθMark : θMark ≤ M.μ := (le_max_left _ _).trans hθ
  have hθLists : θLists ≤ M.μ := (le_max_right _ _).trans hθ
  have hFree := hMark M N f hMR hθMark hlev
  have hJointFree := hJoint M N f hMJ hlev hFree t₁ t₂ hι horb
  obtain ⟨γ, Z, hZ⟩ :=
    IsIsolatingFragment.of_relativelyIsolated (M.dominated ι t₁ hι)
  obtain ⟨e, he, hbij, hmatch⟩ := hLists M N f hMR hθLists hlev t₁ hι Z hZ
  exact hImage M N f hMT.1 hlev t₁ t₂ hι horb hFree hJointFree Z e hZ he hbij hmatch

end
end AEC
