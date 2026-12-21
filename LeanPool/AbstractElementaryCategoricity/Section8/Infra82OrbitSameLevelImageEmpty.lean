/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section8.Lemma82StepsSupport

/-!
An empty list of points is fixed by the identity of the target pair. There is no entry for the
marked arrow to move, so the two image lists lie in one orbit.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

theorem infra_82_orbit_same_level_image_empty {K : AbstractElementaryClass.{u}}
    {S : SystemShape.{u}} (W : WorkingScheme K S) (P : StationaryPrescription K S W)
    (_hpack : IsWorkingPackage W) {DD : DistinguishedData W} (_harr : Section8Arrows W DD)
      (_hiso : P.CommutesWithIso)
    (R : Set Cardinal.{u}) (_hR : EligibleSubclass W.eligible R) :
    ∀ (M N : MarkedPair K S W P) (f : MarkedArrow K S W P M N),
      M.μ ∈ R → M.μ = N.μ →
      ∀ {ι : Type u} (t₁ t₂ : ι → Occurrence K S (W.asSystem M.hμ M.Y)),
        IsEmpty ι →
        PairOrbitEq N N (Equiv.refl _) (fun i => f.onY.mapOcc (t₁ i))
          (fun i => f.onY.mapOcc (t₂ i)) := by
  intro M N f _hMR _hlev ι _t₁ _t₂ hE
  let idX : SystemArrow K S (W.asSystem N.hμ N.X) (W.asSystem N.hμ N.X) :=
    SystemArrow.refl (W.asSystem N.hμ N.X)
  let idY : SystemArrow K S (W.asSystem N.hμ N.Y) (W.asSystem N.hμ N.Y) :=
    SystemArrow.refl (W.asSystem N.hμ N.Y)
  have hX : W.permitted (X := N.X) (Y := N.X) idX :=
    W.structural_iso N.X N.X idX (W.isStructIso_refl N.X)
  have hY : W.permitted (X := N.Y) (Y := N.Y) idY :=
    W.structural_iso N.Y N.Y idY (W.isStructIso_refl N.Y)
  have hcomm : SystemArrow.comp N.incl idY = SystemArrow.comp idX N.incl := by
    apply SystemArrow.ext
    intro v
    ext x
    dsimp [idX, idY, SystemArrow.comp, SystemArrow.refl]
  have hmark : ∀ i, idY.mapOcc (N.b i) = N.b (Equiv.refl _ i) := by
    intro i
    apply Sigma.ext
    · rfl
    · dsimp [idY, SystemArrow.mapOcc, SystemArrow.refl]
      simp []
  let arr : MarkedArrow K S W P N N :=
    ⟨idX, idY, hX, hY, hcomm, Equiv.refl N.bIdx, hmark⟩
  refine ⟨arr, rfl, ?_, ?_, ?_⟩
  · exact W.isStructIso_bijective N.X N.X idX (W.isStructIso_refl N.X)
  · exact W.isStructIso_bijective N.Y N.Y idY (W.isStructIso_refl N.Y)
  · intro i
    exact IsEmpty.elim hE i

end
end AEC
