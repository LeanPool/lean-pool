/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section8.Infra82MarkPushTied
public import LeanPool.AbstractElementaryCategoricity.Section8.Lemma82StepsSupport

/-!
Tied freeness of a nonempty mark along a same-level marked arrow. The arrow carries the
mark and the inclusions commute, so this is `infra_82_mark_push_tied`. The mark is finite
and every eligible level is infinite, so there is no positive threshold.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

theorem infra_82_orbit_same_level_mark_pos {K : AbstractElementaryClass.{u}}
    {S : SystemShape.{u}} (W : WorkingScheme K S) (P : StationaryPrescription K S W)
    (_hpack : IsWorkingPackage W) {DD : DistinguishedData W} (_harr : Section8Arrows W DD)
      (_hiso : P.CommutesWithIso) (hTA : P.TiedAlongGeneral)
    (R : Set Cardinal.{u}) (_hR : EligibleSubclass W.eligible R) :
    ∃ θ : Cardinal.{u},
      ∀ (M N : MarkedPair K S W P) (f : MarkedArrow K S W P M N),
        M.μ ∈ R → θ ≤ M.μ → M.μ = N.μ → Nonempty M.bIdx →
        AEC.General.IsTiedFreeMixed f.onX
          (asTuple M.incl M.incl_arrow M.b)
          (asTuple N.incl N.incl_arrow (fun k => N.b (f.markMap k)))
          (Equiv.refl M.bIdx) := by
  refine ⟨0, ?_⟩
  intro M N f _hMR _hθ hlev _hne
  rcases M with ⟨μ, hμ, _X, _Y, incl, hincl, _bIdx, b, realEq, realizes, _dominated⟩
  rcases N with ⟨ν, hν, _XN, _YN, inclN, hinclN, _bIdxN, bN, realEqN, realizesN, _dominatedN⟩
  dsimp at hlev
  subst hlev
  have hsame : hν = hμ := proof_irrel hν hμ
  subst hsame
  rcases f with ⟨onX, onY, onX_arrow, onY_arrow, comm, markMap, preserves_mark⟩
  exact infra_82_mark_push_tied P hTA incl hincl inclN hinclN onX onX_arrow onY onY_arrow
    comm b bN markMap realEq realizes realEqN realizesN preserves_mark

end
end AEC
