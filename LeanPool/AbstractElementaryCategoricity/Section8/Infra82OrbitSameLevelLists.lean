/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section8.Lemma82StepsSupport

/-!
Choose bounded approximation lists in the old base computing this joint type and its mark marginal
at the needed testing arities, and include the base entries of t. An isomorphism of the two bases
matching these lists exists by bounded diagram homogeneity in C.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

theorem infra_82_orbit_same_level_lists {K : AbstractElementaryClass.{u}}
    {S : SystemShape.{u}} (W : WorkingScheme K S) (P : StationaryPrescription K S W)
    (_hpack : IsWorkingPackage W) {DD : DistinguishedData W} (_harr : Section8Arrows W DD)
      (_hiso : P.CommutesWithIso)
    (R : Set Cardinal.{u}) (_hR : EligibleSubclass W.eligible R) :
    ∃ θ : Cardinal.{u},
      ∀ (M N : MarkedPair K S W P) (f : MarkedArrow K S W P M N),
        M.μ ∈ R → θ ≤ M.μ → M.μ = N.μ →
        ∀ {ι : Type u} (t₁ : ι → Occurrence K S (W.asSystem M.hμ M.Y)), #ι < M.μ →
          ∀ {γ : Type u} (Z : γ → Occurrence K S (W.asSystem M.hμ M.X)),
            IsIsolatingFragment
              (asTuple M.incl M.incl_arrow (seqJoint M.b t₁))
              (Equiv.refl (M.bIdx ⊕ ι)) Z →
            ∃ e : SystemArrow K S (W.asSystem M.hμ M.X) (W.asSystem N.hμ N.X),
              W.permitted (X := M.X) (Y := N.X) e ∧
              (∀ v, Function.Bijective (e.onVertex v)) ∧
              ∀ j, e.mapOcc (Z j) = f.onX.mapOcc (Z j) := by
  classical
  refine ⟨0, ?_⟩
  intro M N f _hMR _hθ hlev ι t₁ hι γ Z hZ
  have hγ : #γ < M.μ := hZ.1
  have hγN : #γ < N.μ := hlev ▸ hγ
  have d := W.diagram_preserved M.X N.X f.onX f.onX_arrow Z hγ hγN
  obtain ⟨μ1, hμ1, X1, Y1, incl1, hincl1, bIdx1, bb1, rEq1, hreal1, hdom1⟩ := M
  obtain ⟨μ2, hμ2, X2, Y2, incl2, hincl2, bIdx2, bb2, rEq2, hreal2, hdom2⟩ := N
  have hμμ : μ1 = μ2 := hlev
  subst hμμ
  have hp : hμ1 = hμ2 := proof_irrel _ _
  subst hp
  obtain ⟨e, heIso, hmap⟩ :=
    (W.diagram_iso X1 X2 Z (fun j => f.onX.mapOcc (Z j)) hγ).mp d
  refine ⟨e, W.structural_iso X1 X2 e heIso, W.isStructIso_bijective X1 X2 e heIso, ?_⟩
  intro j
  simpa [SystemArrow.mapOcc] using (hmap j).symm

end
end AEC
