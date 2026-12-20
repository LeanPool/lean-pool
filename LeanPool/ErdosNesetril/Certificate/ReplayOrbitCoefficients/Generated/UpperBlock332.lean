/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
public import LeanPool.ErdosNesetril.Replay.PackedOrbits
public import LeanPool.ErdosNesetril.Certificate.ReplayOrbitCoefficients
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block332
public import LeanPool.ErdosNesetril.Certificate.ReplayOrbitCoefficients.Upper
public import LeanPool.ErdosNesetril.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock332.OrbitKeys
public import LeanPool.ErdosNesetril.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock332.OrbitRows

/-! Check coefficients aggregated over the orbits of flag representatives for block 332. -/

@[expose] public section

/- EN.Certificate.ReplayOrbitCoefficients.Generated.Block332 -/
section
noncomputable section

namespace EN.Certificate.ReplayOrbitCoefficients.Generated.Block332



open ReplayFlagActions.Block332 VerifiedFlagAction

/-- Read the route for a cell in the upper-triangular flag calculation. -/
def upperRoute (i j : Fin 302) : Route 1 := routeAt i j

/-- Extract a stored orbit index from the given row and column. -/
def readOrbit (a : Fin 182) (j : Fin 302) : ℕ :=
  PackedOrbits.field (orbitCodes a.val) (j.val - (bases a).val)

theorem readOrbit_eq (a : Fin 182) (j : Fin 302) :
    readOrbit a j = (rowRoute a j).representative := by
  have lo : (bases a).val < 302 := (bases a).isLt
  have hi : j.val - (bases a).val < 302 - (bases a).val := by omega
  exact PackedOrbits.read_eq (row := (routeRows a)) (word := orbitCodes a.val) (rowVerified_all
    a) _ hi

/-- Read the stored orbit index from the upper triangle of the flag table. -/
def readUpper (i j : Fin 302) : ℕ :=
  if firstBase i ≤ firstBase j then readOrbit (firstRoute i).1 (fastColumn i j)
  else readOrbit (firstRoute j).1 (fastColumn j i)

theorem readUpper_eq (i j : Fin 302) :
    readUpper i j = (upperRoute i j).representative := by
  unfold readUpper upperRoute routeAt
  split <;> apply readOrbit_eq

/-- The orbit index of the indicated pair of flags under the block action. -/
def orbit (i j : Fin 302) : ℕ :=
  if i ≤ j then readUpper i j else readUpper j i

theorem keys_eq (i j : Fin 302) :
    reflectUpperKeys ReplayFlagActions.Block332.keys i j = orbitKeys (orbit i j) := by
  rw [orbitKeys_eq]
  change (if i ≤ j then ReplayFlagActions.Block332.keys i j else
    ReplayFlagActions.Block332.keys j i) = _
  by_cases h : i ≤ j <;>
    simp only [orbit, h, ↓reduceIte, readUpper_eq,
      ReplayFlagActions.Block332.keys,
      upperRoute, pagedRepresentative]

/-- Extract an in-bounds range of coefficient rows using the flag routes. -/
def routedSlice (start count : ℕ) (h : start + count ≤ 302) : List (ℕ × ℚ) :=
  orbitTermsSlice ReplaySquareRows.Block332.matrixQ orbit start count h

theorem expand_routedSlice (start count : ℕ) (h : start + count ≤ 302) :
    expandOrbitTerms orbitKeys (routedSlice start count h) =
      ReplayVerifiedBlock.Block332.termSlice start count h := by
  rw [ReplayVerifiedBlock.Block332.termSlice, routedSlice, expandOrbitTerms_slice]
  congr 1
  funext i j
  exact (keys_eq i j).symm

end EN.Certificate.ReplayOrbitCoefficients.Generated.Block332
end
end

/- EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock332 -/
section
noncomputable section

namespace EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock332



/-- The serialized patterns appearing in the selected orbit. -/
abbrev orbitKeys := EN.Certificate.ReplayOrbitCoefficients.Generated.Block332.orbitKeys
/-- The orbit index of the indicated pair of flags under the block action. -/
abbrev orbit := EN.Certificate.ReplayOrbitCoefficients.Generated.Block332.orbit

/-- Extract an in-bounds range of coefficient rows using the flag routes. -/
def routedSlice (start count : ℕ) (h : start + count ≤ 302) : List (ℕ × ℚ) :=
  UpperOrbit.upperOrbitTermsSlice ReplaySquareRows.Block332.matrixQ orbit start count h

/-- Read an in-bounds slice of the coefficient terms before accumulation. -/
def termSlice (start count : ℕ) (h : start + count ≤ 302) : ReplayTerms :=
  expandOrbitTerms orbitKeys (routedSlice start count h)

theorem expand_routedSlice (start count : ℕ) (h : start + count ≤ 302) :
    expandOrbitTerms orbitKeys (routedSlice start count h) = termSlice start count h := rfl

/-- The weighted canonical terms contributed by this block or block slice. -/
def terms : ReplayTerms := termSlice 0 302 (by decide)

theorem termSlice_full : termSlice 0 302 (by decide) = terms := rfl

theorem termSlice_append (start count rest : ℕ) (h : start + (count + rest) ≤ 302) :
    termSlice start (count + rest) h =
      termSlice start count (by omega) ++ termSlice (start + count) rest (by omega) :=
  UpperOrbit.expandUpperSlice_append ReplaySquareRows.Block332.matrixQ orbit orbitKeys start
    count rest h

theorem terms_eq : terms = UpperOrbit.upperTerms ReplaySquareRows.Block332.matrixQ
    ReplayFlagActions.Block332.keys := by
  apply UpperOrbit.expandUpperSlice_full
  intro i j h
  have hroute := EN.Certificate.ReplayOrbitCoefficients.Generated.Block332.keys_eq i j
  change (if i ≤ j then ReplayFlagActions.Block332.keys i j else
    ReplayFlagActions.Block332.keys j i) =
    orbitKeys (orbit i j) at hroute
  rw [ite_eq_left h] at hroute
  exact hroute

theorem originalCoefficients : ReplayCoefficientsEq ReplayVerifiedBlock.Block332.terms terms := by
  rw [ReplayVerifiedBlock.Block332.terms_numeric, terms_eq]
  exact UpperOrbit.coefficientsEq _ _ (fun i j => by
    rw [ReplaySquareRows.Block332.matrixQ_eq, ReplaySquareRows.Block332.matrixQ_eq,
      replaySquareCoefficient_comm])

theorem originalKeys : ReplaySameKeys ReplayVerifiedBlock.Block332.terms terms := by
  rw [ReplayVerifiedBlock.Block332.terms_numeric, terms_eq]
  exact UpperOrbit.sameKeys _ _

end EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock332
end
end
