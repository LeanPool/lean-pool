/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
public import LeanPool.ErdosNesetril.Certificate.ReplayOrbitCoefficients
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block346
public import LeanPool.ErdosNesetril.Certificate.ReplayOrbitCoefficients.Upper

/-! Check coefficients aggregated over the orbits of flag representatives for block 346. -/

@[expose] public section

/- EN.Certificate.ReplayOrbitCoefficients.Generated.UpperRouteBlock346 -/
section
noncomputable section

namespace EN.Certificate.ReplayOrbitCoefficients.Generated.UpperRouteBlock346



open ReplayFlagActions.Block346 VerifiedFlagAction

/-- The serialized patterns appearing in the selected orbit. -/
def orbitKeys (i : ℕ) : List PatternKey :=
  (pagedRepresentative 32 representativePages fallbackRepresentative (⟨i, []⟩ : Route 2)).keys

/-- Read the route for a cell in the upper-triangular flag calculation. -/
def upperRoute (i j : Fin 339) : Route 2 := routeAt i j

/-- The orbit index of the indicated pair of flags under the block action. -/
def orbit (i j : Fin 339) : ℕ :=
  (if i ≤ j then upperRoute i j else upperRoute j i).representative

theorem keys_eq (i j : Fin 339) :
    reflectUpperKeys ReplayFlagActions.Block346.keys i j = orbitKeys (orbit i j) := by
  change (if i ≤ j then ReplayFlagActions.Block346.keys i j else
    ReplayFlagActions.Block346.keys j i) = _
  by_cases h : i ≤ j <;>
    simp only [orbitKeys, orbit, h, ↓reduceIte,
      ReplayFlagActions.Block346.keys, upperRoute, pagedRepresentative]

/-- Extract an in-bounds range of coefficient rows using the flag routes. -/
def routedSlice (start count : ℕ) (h : start + count ≤ 339) : List (ℕ × ℚ) :=
  orbitTermsSlice ReplaySquareRows.Block346.matrixQ orbit start count h

theorem expand_routedSlice (start count : ℕ) (h : start + count ≤ 339) :
    expandOrbitTerms orbitKeys (routedSlice start count h) =
      ReplayVerifiedBlock.Block346.termSlice start count h := by
  have lookup : (fun i j => orbitKeys (orbit i j)) =
      reflectUpperKeys ReplayFlagActions.Block346.keys := by
    funext i j
    exact (keys_eq i j).symm
  exact (expandOrbitTerms_slice ReplaySquareRows.Block346.matrixQ orbit orbitKeys
    start count h).trans
    (congrArg (fun keys =>
      replayBlockTermsSlice ReplaySquareRows.Block346.matrixQ keys start count h) lookup)

end EN.Certificate.ReplayOrbitCoefficients.Generated.UpperRouteBlock346
end
end

/- EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock346 -/
section
noncomputable section

namespace EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock346



/-- The serialized patterns appearing in the selected orbit. -/
abbrev orbitKeys := EN.Certificate.ReplayOrbitCoefficients.Generated.UpperRouteBlock346.orbitKeys
/-- The orbit index of the indicated pair of flags under the block action. -/
abbrev orbit := EN.Certificate.ReplayOrbitCoefficients.Generated.UpperRouteBlock346.orbit

/-- Extract an in-bounds range of coefficient rows using the flag routes. -/
def routedSlice (start count : ℕ) (h : start + count ≤ 339) : List (ℕ × ℚ) :=
  UpperOrbit.upperOrbitTermsSlice ReplaySquareRows.Block346.matrixQ orbit start count h

/-- Read an in-bounds slice of the coefficient terms before accumulation. -/
def termSlice (start count : ℕ) (h : start + count ≤ 339) : ReplayTerms :=
  expandOrbitTerms orbitKeys (routedSlice start count h)

theorem expand_routedSlice (start count : ℕ) (h : start + count ≤ 339) :
    expandOrbitTerms orbitKeys (routedSlice start count h) = termSlice start count h := rfl

/-- The weighted canonical terms contributed by this block or block slice. -/
def terms : ReplayTerms := termSlice 0 339 (by decide)

theorem termSlice_full : termSlice 0 339 (by decide) = terms := rfl

theorem termSlice_append (start count rest : ℕ) (h : start + (count + rest) ≤ 339) :
    termSlice start (count + rest) h =
      termSlice start count (by omega) ++ termSlice (start + count) rest (by omega) :=
  UpperOrbit.expandUpperSlice_append ReplaySquareRows.Block346.matrixQ orbit orbitKeys start
    count rest h

theorem terms_eq : terms = UpperOrbit.upperTerms ReplaySquareRows.Block346.matrixQ
    ReplayFlagActions.Block346.keys := by
  apply UpperOrbit.expandUpperSlice_full
  intro i j h
  have hroute := EN.Certificate.ReplayOrbitCoefficients.Generated.UpperRouteBlock346.keys_eq i j
  change (if i ≤ j then ReplayFlagActions.Block346.keys i j else
    ReplayFlagActions.Block346.keys j i) =
    orbitKeys (orbit i j) at hroute
  rw [ite_eq_left h] at hroute
  exact hroute

theorem originalCoefficients : ReplayCoefficientsEq ReplayVerifiedBlock.Block346.terms terms := by
  rw [ReplayVerifiedBlock.Block346.terms_numeric, terms_eq]
  exact UpperOrbit.coefficientsEq _ _ (fun i j => by
    rw [ReplaySquareRows.Block346.matrixQ_eq, ReplaySquareRows.Block346.matrixQ_eq,
      replaySquareCoefficient_comm])

theorem originalKeys : ReplaySameKeys ReplayVerifiedBlock.Block346.terms terms := by
  rw [ReplayVerifiedBlock.Block346.terms_numeric, terms_eq]
  exact UpperOrbit.sameKeys _ _

end EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock346
end
end
