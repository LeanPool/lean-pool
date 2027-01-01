/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
meta import LeanPool.ErdosNesetril.Certificate.Numeral
meta import LeanPool.ErdosNesetril.Replay.ReplayLiteral
meta import LeanPool.ErdosNesetril.Replay.KernelRfl
public import LeanPool.ErdosNesetril.Replay.PackedOrbits
public import LeanPool.ErdosNesetril.Certificate.ReplayOrbitCoefficients
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block345
public import LeanPool.ErdosNesetril.Certificate.ReplayOrbitCoefficients.Upper
public import LeanPool.ErdosNesetril.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.OrbitPages
public import LeanPool.ErdosNesetril.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.Rows000To047
public import LeanPool.ErdosNesetril.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.Rows048To095
public import LeanPool.ErdosNesetril.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.Rows096To143
public import LeanPool.ErdosNesetril.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.Rows144To191
public import LeanPool.ErdosNesetril.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.Rows192To239
public import LeanPool.ErdosNesetril.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.Rows240To287
public import LeanPool.ErdosNesetril.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.Rows288To335
public import LeanPool.ErdosNesetril.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.Rows336To338

/-! Check coefficients aggregated over the orbits of flag representatives for block 345. -/

@[expose] public section

/- EN.Certificate.ReplayOrbitCoefficients.Generated.Block345 -/
section
noncomputable section

namespace EN.Certificate.ReplayOrbitCoefficients.Generated.Block345



open ReplayFlagActions.Block345 VerifiedFlagAction

/-- Read the route for a cell in the upper-triangular flag calculation. -/
def upperRoute (i j : Fin 339) : Route 1 := routeAt i j

theorem orbitRowsOK : ∀ i : Fin 339, orbitRowOK i := by
  apply forallFin_of_slices
  intro part
  fin_cases part
  · exact orbitPart0
  · exact orbitPart1
  · exact orbitPart2
  · exact orbitPart3
  · exact orbitPart4
  · exact orbitPart5
  · exact orbitPart6
  · exact orbitPart7
  · exact orbitPart8
  · exact orbitPart9
  · exact orbitPart10
  · exact orbitPart11
  · exact orbitPart12
  · exact orbitPart13
  · exact orbitPart14
  · exact orbitPart15
  · exact orbitPart16
  · exact orbitPart17
  · exact orbitPart18
  · exact orbitPart19
  · exact orbitPart20
  · exact orbitPart21

/-- The natural number encoding the navigation data for a flag-pair cell. -/
def packedRoute (i j : Fin 339) : ℕ :=
  PackedOrbits.field (orbitCodes i.val) (j.val - i.val)

theorem packedRoute_eq (i j : Fin 339) :
    packedRoute i j = (upperRoute i j).representative := by
  unfold packedRoute upperRoute routeAt
  exact PackedOrbits.read_eq (row := lookupRouteRow i) (orbitRowsOK i) (j.val - i.val) (by omega)

/-- The orbit index of the indicated pair of flags under the block action. -/
def orbit (i j : Fin 339) : ℕ :=
  if i ≤ j then packedRoute i j else packedRoute j i

private theorem keysOfPackedRoute (i j : Fin 339) :
    ReplayFlagActions.Block345.keys i j = orbitKeys (packedRoute i j) :=
  congrArg orbitKeys (packedRoute_eq i j).symm

private theorem reflectPackedKeys {size : ℕ}
    (keys : Fin size → Fin size → List PatternKey) (packed : Fin size → Fin size → ℕ)
    (lookup : ℕ → List PatternKey) (checked : ∀ i j, keys i j = lookup (packed i j))
    (i j : Fin size) :
    reflectUpperKeys keys i j = lookup (if i ≤ j then packed i j else packed j i) := by
  unfold reflectUpperKeys
  by_cases h : i ≤ j
  · rw [ite_eq_left h, ite_eq_left h]
    exact checked i j
  · rw [ite_eq_right h, ite_eq_right h]
    exact checked j i

theorem keys_eq (i j : Fin 339) :
    reflectUpperKeys ReplayFlagActions.Block345.keys i j = orbitKeys (orbit i j) :=
  reflectPackedKeys ReplayFlagActions.Block345.keys packedRoute orbitKeys keysOfPackedRoute i j

/-- Extract an in-bounds range of coefficient rows using the flag routes. -/
def routedSlice (start count : ℕ) (h : start + count ≤ 339) : List (ℕ × ℚ) :=
  orbitTermsSlice ReplaySquareRows.Block345.matrixQ orbit start count h

theorem expand_routedSlice (start count : ℕ) (h : start + count ≤ 339) :
    expandOrbitTerms orbitKeys (routedSlice start count h) =
      ReplayVerifiedBlock.Block345.termSlice start count h := by
  have lookup : (fun i j => orbitKeys (orbit i j)) =
      reflectUpperKeys ReplayFlagActions.Block345.keys := by
    funext i j
    exact (keys_eq i j).symm
  exact (expandOrbitTerms_slice ReplaySquareRows.Block345.matrixQ orbit orbitKeys
    start count h).trans
    (congrArg (fun keys =>
      replayBlockTermsSlice ReplaySquareRows.Block345.matrixQ keys start count h) lookup)

end EN.Certificate.ReplayOrbitCoefficients.Generated.Block345
end
end

/- EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345 -/
section
noncomputable section

namespace EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345



/-- The serialized patterns appearing in the selected orbit. -/
abbrev orbitKeys := EN.Certificate.ReplayOrbitCoefficients.Generated.Block345.orbitKeys
/-- The orbit index of the indicated pair of flags under the block action. -/
abbrev orbit := EN.Certificate.ReplayOrbitCoefficients.Generated.Block345.orbit

/-- Extract an in-bounds range of coefficient rows using the flag routes. -/
def routedSlice (start count : ℕ) (h : start + count ≤ 339) : List (ℕ × ℚ) :=
  UpperOrbit.upperOrbitTermsSlice ReplaySquareRows.Block345.matrixQ orbit start count h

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
  UpperOrbit.expandUpperSlice_append ReplaySquareRows.Block345.matrixQ orbit orbitKeys start
    count rest h

theorem terms_eq : terms = UpperOrbit.upperTerms ReplaySquareRows.Block345.matrixQ
    ReplayFlagActions.Block345.keys := by
  apply UpperOrbit.expandUpperSlice_full
  intro i j h
  have hroute := EN.Certificate.ReplayOrbitCoefficients.Generated.Block345.keys_eq i j
  change (if i ≤ j then ReplayFlagActions.Block345.keys i j else
    ReplayFlagActions.Block345.keys j i) =
    orbitKeys (orbit i j) at hroute
  rw [ite_eq_left h] at hroute
  exact hroute

theorem originalCoefficients : ReplayCoefficientsEq ReplayVerifiedBlock.Block345.terms terms := by
  rw [ReplayVerifiedBlock.Block345.terms_numeric, terms_eq]
  exact UpperOrbit.coefficientsEq _ _ (fun i j => by
    rw [ReplaySquareRows.Block345.matrixQ_eq, ReplaySquareRows.Block345.matrixQ_eq,
      replaySquareCoefficient_comm])

theorem originalKeys : ReplaySameKeys ReplayVerifiedBlock.Block345.terms terms := by
  rw [ReplayVerifiedBlock.Block345.terms_numeric, terms_eq]
  exact UpperOrbit.sameKeys _ _

end EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345
end
end
