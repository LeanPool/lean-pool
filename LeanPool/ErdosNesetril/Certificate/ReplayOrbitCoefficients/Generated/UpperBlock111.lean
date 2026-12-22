/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
public import LeanPool.ErdosNesetril.Certificate.ReplayOrbitCoefficients
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block111
public import LeanPool.ErdosNesetril.Certificate.ReplayOrbitCoefficients.Upper

/-! Check coefficients aggregated over the orbits of flag representatives for block 111. -/

@[expose] public section

/- EN.Certificate.ReplayOrbitCoefficients.Generated.UpperRouteBlock111 -/
section
noncomputable section

namespace EN.Certificate.ReplayOrbitCoefficients.Generated.UpperRouteBlock111



open ReplayFlagActions.Block111 VerifiedFlagAction

/-- The serialized patterns appearing in the selected orbit. -/
def orbitKeys (i : ℕ) : List PatternKey :=
  (pagedRepresentative 32 representativePages fallbackRepresentative (⟨i, []⟩ : Route 2)).keys

/-- Read the route for a cell in the upper-triangular flag calculation. -/
def upperRoute (i j : Fin 152) : Route 2 :=
  ((routeRows (firstRoute i).1)[(sizedRun flagsSize actions (firstRoute i).2 j j).2.val]?).getD
    default

/-- The orbit index of the indicated pair of flags under the block action. -/
def orbit (i j : Fin 152) : ℕ :=
  (if i ≤ j then upperRoute i j else upperRoute j i).representative

private theorem representativeKeys_ignoreMoves {certificate : CertificateBlock} {r : TypeKey}
    {present : ∀ i : Fin certificate.flags.size, (decodeFlag r certificate.flags[i.val]).isSome}
    (pages : Array (RepresentativePage certificate r present))
    (fallback : Representative certificate r present) (route : Route 2) :
    (pagedRepresentative 32 pages fallback (⟨route.representative, []⟩ : Route 2)).keys =
      (pagedRepresentative 32 pages fallback route).keys := rfl

theorem keys_eq (i j : Fin 152) :
    reflectUpperKeys ReplayVerifiedBlock.Block111.keys i j = orbitKeys (orbit i j) := by
  change (if i ≤ j then ReplayVerifiedBlock.Block111.keys i j else
    ReplayVerifiedBlock.Block111.keys j i) = _
  have castIndex (k : Fin 152) : (k.cast flagsSize : Fin 152) = k := Fin.ext rfl
  have upperKeys (a b : Fin 152) :
      ReplayVerifiedBlock.Block111.keys a b = orbitKeys (upperRoute a b).representative := by
    change ReplayFlagActions.Block111.keys (a.cast flagsSize) (b.cast flagsSize) = _
    rw [castIndex a, castIndex b]
    exact (representativeKeys_ignoreMoves representativePages fallbackRepresentative
      (upperRoute a b)).symm
  by_cases h : i ≤ j <;> simp only [orbit, h, ↓reduceIte, upperKeys]

/-- Extract an in-bounds range of coefficient rows using the flag routes. -/
def routedSlice (start count : ℕ) (h : start + count ≤ 152) : List (ℕ × ℚ) :=
  orbitTermsSlice ReplaySquareRows.Block111.matrixQ orbit start count h

theorem expand_routedSlice (start count : ℕ) (h : start + count ≤ 152) :
    expandOrbitTerms orbitKeys (routedSlice start count h) =
      ReplayVerifiedBlock.Block111.termSlice start count h := by
  change expandOrbitTerms orbitKeys (routedSlice start count h) =
    replayBlockTermsSlice ReplaySquareRows.Block111.matrixQ (reflectUpperKeys
      ReplayVerifiedBlock.Block111.keys) start count h
  rw [routedSlice, expandOrbitTerms_slice]
  congr 1
  funext i j
  exact (keys_eq i j).symm

end EN.Certificate.ReplayOrbitCoefficients.Generated.UpperRouteBlock111
end
end

/- EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock111 -/
section
noncomputable section

namespace EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock111



/-- The serialized patterns appearing in the selected orbit. -/
abbrev orbitKeys := EN.Certificate.ReplayOrbitCoefficients.Generated.UpperRouteBlock111.orbitKeys
/-- The orbit index of the indicated pair of flags under the block action. -/
abbrev orbit := EN.Certificate.ReplayOrbitCoefficients.Generated.UpperRouteBlock111.orbit

/-- Extract an in-bounds range of coefficient rows using the flag routes. -/
def routedSlice (start count : ℕ) (h : start + count ≤ 152) : List (ℕ × ℚ) :=
  UpperOrbit.upperOrbitTermsSlice ReplaySquareRows.Block111.matrixQ orbit start count h

/-- Read an in-bounds slice of the coefficient terms before accumulation. -/
def termSlice (start count : ℕ) (h : start + count ≤ 152) : ReplayTerms :=
  expandOrbitTerms orbitKeys (routedSlice start count h)

theorem expand_routedSlice (start count : ℕ) (h : start + count ≤ 152) :
    expandOrbitTerms orbitKeys (routedSlice start count h) = termSlice start count h := rfl

/-- The weighted canonical terms contributed by this block or block slice. -/
def terms : ReplayTerms := termSlice 0 152 (by decide)

theorem termSlice_full : termSlice 0 152 (by decide) = terms := rfl

theorem termSlice_append (start count rest : ℕ) (h : start + (count + rest) ≤ 152) :
    termSlice start (count + rest) h =
      termSlice start count (by omega) ++ termSlice (start + count) rest (by omega) :=
  UpperOrbit.expandUpperSlice_append ReplaySquareRows.Block111.matrixQ orbit orbitKeys start
    count rest h

theorem terms_eq : terms = UpperOrbit.upperTerms ReplaySquareRows.Block111.matrixQ
    ReplayVerifiedBlock.Block111.keys := by
  apply UpperOrbit.expandUpperSlice_full
  intro i j h
  have hroute := EN.Certificate.ReplayOrbitCoefficients.Generated.UpperRouteBlock111.keys_eq i j
  change (if i ≤ j then ReplayVerifiedBlock.Block111.keys i j else
    ReplayVerifiedBlock.Block111.keys j i) =
    orbitKeys (orbit i j) at hroute
  rw [ite_eq_left h] at hroute
  exact hroute

theorem originalCoefficients : ReplayCoefficientsEq ReplayVerifiedBlock.Block111.terms terms := by
  rw [terms_eq]
  exact UpperOrbit.coefficientsEq _ _ (fun i j => by
    rw [ReplaySquareRows.Block111.matrixQ_eq, ReplaySquareRows.Block111.matrixQ_eq,
      replaySquareCoefficient_comm])

theorem originalKeys : ReplaySameKeys ReplayVerifiedBlock.Block111.terms terms := by
  rw [terms_eq]
  exact UpperOrbit.sameKeys _ _

end EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock111
end
end
