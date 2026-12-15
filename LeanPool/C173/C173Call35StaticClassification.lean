/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module

public import LeanPool.C173.C173Call35LiteralGraphRows

/-! Join literal colored rows to the exact Call 32 graph-count evaluator. -/

@[expose] public section

namespace C173.Call35

open Lean.Grind
open C173.Call32 (Pattern patternCount weightedRows selectedWeights picksK4)

variable {L V R : Type} [CommRing R] [DecidableEq V]

/-- Number of feasible site maps in a given enumeration, with no implicit
injection test and with its literal multiplicity. -/
def feasibleCount (adj : V → V → Bool) (sites : List (L → V)) (r : Row L) : Nat :=
  (sites.filter fun f ↦ r.all (feasibleAtom adj f)).length

/-- The actual finite site sum for one tagged Wick row is its scalar value
times the count of feasible maps. -/
theorem literal_site_sum (adj : V → V → Bool) (sites : List (L → V)) (r : Row L)
    (μ : L → R) (u b c : R) :
    sumRows (fun f ↦ rowValue μ (selectedCov adj f u b c) r) sites =
      OfNat.ofNat (α := R) (feasibleCount adj sites r) * rowValue μ (scalarCov u b c) r := by
  induction sites with
  | nil => simp only [sumRows, List.map_nil, List.sum_nil, feasibleCount, List.filter_nil,
      List.length_nil]; grind
  | cons f fs ih =>
    change rowValue μ (selectedCov adj f u b c) r +
      sumRows (fun f ↦ rowValue μ (selectedCov adj f u b c) r) fs = _
    rw [selected_row_factor, ih]
    cases h : r.all (feasibleAtom adj f)
    · have he : feasibleCount adj (f :: fs) r = feasibleCount adj fs r := by
        simp only [feasibleCount, List.filter_cons, h, Bool.false_eq_true, ↓reduceIte]
      rw [he]
      simp only [Bool.false_eq_true, ↓reduceIte]
      grind
    · have he : feasibleCount adj (f :: fs) r = feasibleCount adj fs r + 1 := by
        simp only [feasibleCount, List.filter_cons, h, ↓reduceIte, List.length_cons]
      rw [he, Lean.Grind.Semiring.ofNat_add]
      simp only [↓reduceIte]
      grind

/-- A graph classification of a row is valid exactly when it realizes its
actual feasible-map count, including any isolated-label padding scale. -/
def classReadback (adj : V → V → Bool) (sites : List (L → V))
    (nativeAdj : Nat → Nat → Bool) (r : Row L) (p : Pattern) (scale : R) : Prop :=
  OfNat.ofNat (α := R) (feasibleCount adj sites r) =
    OfNat.ofNat (α := R) (patternCount nativeAdj p) * scale

/-- Evaluate tagged rows as the existing Call 32 list of weighted masks.
The only bridge premise is per-row readback of the exact feasible-map count. -/
theorem literal_uses_graph_rows (adj : V → V → Bool) (sites : List (L → V))
    (nativeAdj : Nat → Nat → Bool) (rs : List (Row L)) (classify : Row L → Pattern)
    (scale : Row L → R) (μ : L → R) (u b c : R)
    (h : ∀ r ∈ rs, classReadback adj sites nativeAdj r (classify r) (scale r)) :
    sumRows (fun r ↦ sumRows (fun f ↦ rowValue μ (selectedCov adj f u b c) r) sites) rs =
      weightedRows nativeAdj (rs.map fun r ↦ (classify r, scale r * rowValue μ (scalarCov u b c) r)) := by
  unfold sumRows weightedRows
  rw [List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro r hr
  have he := literal_site_sum adj sites r μ u b c
  change sumRows (fun f ↦ rowValue μ (selectedCov adj f u b c) r) sites =
    OfNat.ofNat (α := R) (patternCount nativeAdj (classify r)) *
      (scale r * rowValue μ (scalarCov u b c) r)
  rw [he, show OfNat.ofNat (α := R) (feasibleCount adj sites r) =
    OfNat.ofNat (α := R) (patternCount nativeAdj (classify r)) * scale r from h r hr]
  grind

/-- Exact native contrast after the same tagged rows have been read back
as native masks. Neither a Rook nor a Shrikhande Wick expansion is replaced
by a free list of unrelated coefficients. -/
theorem literal_native_contrast (sites : List (L → Nat)) (rs : List (Row L))
    (classify : Row L → Pattern) (scale : Row L → R) (μ : L → R) (u b c : R)
    (hR : ∀ r ∈ rs, classReadback C173.Call05.rookAdj sites C173.Call05.rookAdj r
      (classify r) (scale r))
    (hS : ∀ r ∈ rs, classReadback C173.Call05.shrikhandeAdj sites C173.Call05.shrikhandeAdj r
      (classify r) (scale r)) :
    sumRows (fun r ↦ sumRows (fun f ↦ rowValue μ (selectedCov C173.Call05.rookAdj f u b c) r) sites) rs -
    sumRows (fun r ↦ sumRows (fun f ↦ rowValue μ (selectedCov C173.Call05.shrikhandeAdj f u b c) r) sites) rs =
      192 * selectedWeights (rs.map fun r ↦ (classify r, scale r * rowValue μ (scalarCov u b c) r)) := by
  rw [literal_uses_graph_rows _ _ _ _ _ _ _ _ _ _ hR,
      literal_uses_graph_rows _ _ _ _ _ _ _ _ _ _ hS]
  exact Call32.weighted_native_selection _

/-- The finite native assignments for n original centers, in the
same ordered list as the frozen Call 32 site-sum model. -/
def nativeSites (n : Nat) : List (Fin n → Nat) :=
  (Call32.siteAssignments n).map (fun xs i ↦ xs[i.val]!)

/-- Physical covariance with the literal I/A/J split on every site assignment. -/
def staticWickNative (adj : Nat → Nat → Bool) (n : Nat) (m u b c : R) : R :=
  let xs := quarticCenters n
  sumRows (fun f ↦ Call17.wickFuel (fun _ ↦ m) (fun i j ↦
    selectedCov adj f u b c .identity i j + selectedCov adj f u b c .adjacency i j +
      selectedCov adj f u b c .free i j) xs.length xs) (nativeSites n)

/-- Exact evaluation of the physical Wick polynomial as a sum over graph
tagged rows and original site assignments, in either order. -/
theorem staticWickNative_eq_literal (adj : Nat → Nat → Bool) (n : Nat) (m u b c : R) :
    staticWickNative adj n m u b c =
      sumRows (fun r ↦ sumRows (fun site ↦ rowValue (fun _ ↦ m)
        (selectedCov adj site u b c) r) (nativeSites n))
        (coloredRows (quarticCenters n).length (quarticCenters n)) := by
  unfold staticWickNative
  dsimp only
  calc
    _ = sumRows (fun site ↦ sumRows (rowValue (fun _ ↦ m) (selectedCov adj site u b c))
        (coloredRows (quarticCenters n).length (quarticCenters n))) (nativeSites n) := by
      unfold sumRows
      apply congrArg List.sum
      apply List.map_congr_left
      intro site _
      exact (coloredRows_value (fun _ ↦ m) (selectedCov adj site u b c) _ _).symm
    _ = _ := sumRows_swap _ _ _

/-- Exact Call 32 selection of the literal Wick polynomial, conditional
only on per-tagged-row count readback into the shared mask classification. -/
theorem staticWickNative_contrast (n : Nat) (m u b c : R)
    (classify : Row (Fin n) → Pattern) (scale : Row (Fin n) → R)
    (hR : ∀ r ∈ coloredRows (quarticCenters n).length (quarticCenters n),
      classReadback C173.Call05.rookAdj (nativeSites n) C173.Call05.rookAdj r (classify r) (scale r))
    (hS : ∀ r ∈ coloredRows (quarticCenters n).length (quarticCenters n),
      classReadback C173.Call05.shrikhandeAdj (nativeSites n) C173.Call05.shrikhandeAdj r
        (classify r) (scale r)) :
    staticWickNative C173.Call05.rookAdj n m u b c -
      staticWickNative C173.Call05.shrikhandeAdj n m u b c =
      192 * selectedWeights ((coloredRows (quarticCenters n).length (quarticCenters n)).map
        fun r ↦ (classify r, scale r * rowValue (fun _ ↦ m) (scalarCov u b c) r)) := by
  rw [staticWickNative_eq_literal, staticWickNative_eq_literal]
  exact literal_native_contrast _ _ _ _ _ _ _ _ hR hS

end C173.Call35
