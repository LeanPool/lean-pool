/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module

public import LeanPool.C173.C173Call32FourCertificate
public import LeanPool.C173.C173Call25StaticCore
public import LeanPool.C173.C173Call17WickSlots

/-! Finite Wick rows, native graph selection and the exact static residual. -/

@[expose] public section

namespace C173.Call32

open C173.Call05 (verts rookAdj shrikhandeAdj exact_matching_list quarticExtensions)
open C173.Call25 (homThree hom_three_equal numeratorCoefficient normalized_first_distinct)
open C173.Call17 (chooseOne wickFuel wick_matches_moment)

/-- Independent site choices, allowing repetitions. -/
def siteAssignments : Nat → List (List Nat)
  | 0 => [[]]
  | n+1 => verts.flatMap fun x ↦ (siteAssignments n).map (x :: ·)

/-- Each center contributes exactly four distinct Wick occurrences. -/
def quarticOccurrences (xs : List Nat) : List Nat :=
  xs.flatMap (fun x ↦ List.replicate 4 x)

private theorem assignment_length {n : Nat} {xs : List Nat}
    (h : xs ∈ siteAssignments n) : xs.length = n := by
  induction n generalizing xs with
  | zero => simp [siteAssignments] at h; simp [h]
  | succ n ih =>
    simp only [siteAssignments, List.mem_flatMap, List.mem_map] at h
    obtain ⟨_,_,ys,hy,rfl⟩ := h
    simp only [List.length_cons, ih hy]

private theorem occurrences_length (xs : List Nat) : (quarticOccurrences xs).length = 4 * xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [quarticOccurrences, List.flatMap_cons, List.length_append, List.length_replicate,
      List.length_cons] at ih ⊢
    omega

/-- Static conditional moment of the unscaled quartic site sum, computed
by the exact earlier occurrence-list Wick engine. -/
def wickSiteSum {R : Type} [Lean.Grind.CommRing R]
    (μ : Nat → R) (C : Nat → Nat → R) (j : Nat) : R :=
  ((siteAssignments j).map (fun xs ↦ wickFuel μ C (4*j) (quarticOccurrences xs))).sum

/-- The earlier first-occurrence recursion suffices to substitute the actual
conditional Gaussian moments into the static Wick site sum. -/
theorem wickSiteSum_uses_recurrence {R : Type} [Lean.Grind.CommRing R]
    (μ : Nat → R) (C : Nat → Nat → R) (M : List Nat → R)
    (h0 : M [] = 1)
    (hrec : ∀ a as, M (a :: as) = μ a * M as +
      ((chooseOne as).map (fun p ↦ C a p.1 * M p.2)).sum) (j : Nat) :
    wickSiteSum μ C j = ((siteAssignments j).map (fun xs ↦ M (quarticOccurrences xs))).sum := by
  unfold wickSiteSum
  apply congrArg List.sum
  apply List.map_congr_left
  intro xs hx
  apply wick_matches_moment μ C M h0 hrec
  rw [occurrences_length, assignment_length hx]
  exact Nat.le_refl _

/-- A complete set of four adjacency slots cannot be supplied by fewer
than four original center labels. This is the finite lower-order gate. -/
theorem four_slots_require_four {j : Nat} (f : Fin 4 → Fin j)
    (hinj : ∀ a b, a ≠ b → f a ≠ f b) : 4 ≤ j := by
  by_cases h : 4 ≤ j
  · exact h
  · have h0 := (f 0).isLt
    have h1 := (f 1).isLt
    have h2 := (f 2).isLt
    have h3 := (f 3).isLt
    have h01 : (f 0).val ≠ (f 1).val := fun z ↦ hinj 0 1 (by decide) (Fin.ext z)
    have h02 : (f 0).val ≠ (f 2).val := fun z ↦ hinj 0 2 (by decide) (Fin.ext z)
    have h03 : (f 0).val ≠ (f 3).val := fun z ↦ hinj 0 3 (by decide) (Fin.ext z)
    have h12 : (f 1).val ≠ (f 2).val := fun z ↦ hinj 1 2 (by decide) (Fin.ext z)
    have h13 : (f 1).val ≠ (f 3).val := fun z ↦ hinj 1 3 (by decide) (Fin.ext z)
    have h23 : (f 2).val ≠ (f 3).val := fun z ↦ hinj 2 3 (by decide) (Fin.ext z)
    omega

/-- A distinct-center identity factor cannot survive in a term requiring
all complete-graph adjacency factors. -/
theorem complete_forbids_identification {V : Type} (adj : V → V → Bool)
    (hdiag : ∀ x, adj x x = false) (assignment : Fin 4 → V)
    (hedge : ∀ i j, i ≠ j → adj (assignment i) (assignment j) = true)
    {i j : Fin 4} (hij : i ≠ j) : assignment i ≠ assignment j := by
  intro he
  have hd := hedge i j hij
  rw [he, hdiag] at hd
  contradiction

/-- The complete mask is literally the independently audited labeled clique
count, not a new interpretation of the number 192. -/
theorem full_mask_is_labeledClique (adj : Nat → Nat → Bool) :
    homFour adj fullMask = C173.Call05.labeledK4 adj := by
  simp only [homFour, fullMask, acceptedTriples, fourthFiber, C173.Call05.labeledK4,
    Bool.not_true, Bool.false_or, List.map_flatMap, List.map_map, Function.comp_def]

/-- Read back the exact ordered K4 counts using the frozen clique theorem. -/
theorem native_full_mask_counts :
    homFour rookAdj fullMask = 192 ∧ homFour shrikhandeAdj fullMask = 0 := by
  rw [full_mask_is_labeledClique, full_mask_is_labeledClique]
  exact C173.Call05.labeled_clique_difference

/-- A graph term after scalar coefficients and identity contractions have
been separated. Small patterns may carry padded isolated labels; the
scalar padding correction, if needed, is part of the coefficient. -/
inductive Pattern
  | zero
  | small (a b c : Bool)
  | four (mask : Mask)
deriving DecidableEq

/-- Labeled counts for the compressed classes; loops are the zero class. -/
def patternCount (adj : Nat → Nat → Bool) : Pattern → Nat
  | .zero => 0
  | .small a b c => homThree adj a b c
  | .four mask => homFour adj mask

/-- Test for the unique graph-bearing static class which survives contrast. -/
def picksK4 : Pattern → Bool
  | .four mask => decide (mask = fullMask)
  | _ => false

/-- Exact native selection for every compressed graph class. -/
theorem native_pattern_contrast (p : Pattern) :
    patternCount rookAdj p = patternCount shrikhandeAdj p + (if picksK4 p then 192 else 0) := by
  cases p with
  | zero => rfl
  | small a b c => simpa [patternCount, picksK4] using hom_three_equal a b c
  | four mask => simpa [patternCount, picksK4] using hom_four_native_contrast mask

/-- Evaluate a list of Wick rows against the actual graph counts. -/
def weightedRows {R : Type} [Lean.Grind.CommRing R]
    (adj : Nat → Nat → Bool) (rows : List (Pattern × R)) : R :=
  (rows.map (fun row ↦ (OfNat.ofNat (α := R) (patternCount adj row.1)) * row.2)).sum

/-- Sum only the coefficients attached to the complete graph. -/
def selectedWeights {R : Type} [Lean.Grind.CommRing R] (rows : List (Pattern × R)) : R :=
  (rows.map (fun row ↦ if picksK4 row.1 then row.2 else 0)).sum

/-- All non-K4 contributions cancel coefficientwise at every choice of
scalar weights. Only the ordered-clique factor 192 remains. -/
theorem weighted_native_selection {R : Type} [Lean.Grind.CommRing R]
    (rows : List (Pattern × R)) :
    weightedRows rookAdj rows - weightedRows shrikhandeAdj rows = 192 * selectedWeights rows := by
  induction rows with
  | nil => simp only [weightedRows, selectedWeights, List.map_nil, List.sum_nil]; grind
  | cons row rows ih =>
    have h := native_pattern_contrast row.1
    simp only [weightedRows, selectedWeights, List.map_cons, List.sum_cons] at ih ⊢
    by_cases hk : picksK4 row.1 = true
    · simp [hk] at h ⊢
      rw [h, Lean.Grind.Semiring.ofNat_add]
      grind
    · have hk' : picksK4 row.1 = false := by cases hh : picksK4 row.1 <;> simp_all
      simp only [hk', Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at h ⊢
      rw [h]
      grind

/-- At an order whose expansion contains no complete four-center row,
the static unnormalized numerator jets of the two native graphs match. -/
theorem nonK4_weighted_cancel {R : Type} [Lean.Grind.CommRing R]
    (rows : List (Pattern × R)) (h : ∀ r ∈ rows, picksK4 r.1 = false) :
    weightedRows rookAdj rows = weightedRows shrikhandeAdj rows := by
  have hz : selectedWeights rows = 0 := by
    induction rows with
    | nil => rfl
    | cons r rs ih =>
      have hr := h r List.mem_cons_self
      have ht := ih (fun q hq ↦ h q (List.mem_cons_of_mem r hq))
      simp only [selectedWeights, List.map_cons, List.sum_cons, hr, Bool.false_eq_true, ↓reduceIte] at ht ⊢
      grind
  have hh := weighted_native_selection rows
  rw [hz] at hh
  grind

/-- Number of doubled edge copies in the quartic matching row. -/
def extraCopies (q : Nat × Nat × Nat × Nat × Nat × Nat) : Nat :=
  let (a,b,c,d,e,f) := q
  a+b+c+d+e+f

/-- Fold the certified ten capacity-compatible extensions of K4. A doubled
edge contributes d, an undoubled edge b, and an unused vertex leg m. -/
theorem quartic_extension_polynomial {R : Type} [Lean.Grind.CommRing R] (m b d : R) :
    (quarticExtensions.map fun q ↦ b^(6-extraCopies q) * d^(extraCopies q) * m^(4-2*extraCopies q)).sum =
      b^6*m^4 + 6*b^5*d*m^2 + 3*b^4*d^2 := by
  rw [exact_matching_list]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, extraCopies]
  grind

/-- The selected matching sum, centered by the actual scalar even
moments v and 3 v^2, agrees with the previous physical Hermite reduction.
All denominators are already cleared by the factor 1+8 κ/α. -/
theorem centered_matching_matches_Call25 {R : Type} [Lean.Grind.CommRing R]
    (q b d v m z : R) (hm : m^2 = v*z^2) (hd : (1+8*q)*d = -b*v) :
    (1+8*q) *
        ((quarticExtensions.map fun p ↦ b^(6-extraCopies p) * d^(extraCopies p) * m^(4-2*extraCopies p)).sum -
          (b^6*(3*v^2) + 6*b^5*d*v + 3*b^4*d^2)) =
      b^6*v^2*((1+8*q)*(z^4-6*z^2+3)+48*q*(z^2-1)) := by
  rw [quartic_extension_polynomial]
  have he :
      b^6*m^4 + 6*b^5*d*m^2 + 3*b^4*d^2 -
        (b^6*(3*v^2) + 6*b^5*d*v + 3*b^4*d^2) =
      b^6*(m^4-3*v^2)+6*b^5*d*(m^2-v) := by grind
  rw [he]
  exact C173.Call25.centered_static_bracket q b d v m z hm hd

/-- Join the graph selection to the existing Gibbs denominator recursion.
The row input is shared by the two graphs; the physical Wick-to-row
interpretation and the fourth denominator are explicit premises. -/
theorem normalized_static_selection {R : Type} [Lean.Grind.CommRing R]
    (DR DS rR rS : Nat → R) (rows : Nat → List (Pattern × R))
    (hR0 : rR 0 = 1) (hS0 : rS 0 = 1)
    (hDen : ∀ j < 4, DR j = DS j)
    (hRows : ∀ j < 4, ∀ r ∈ rows j, picksK4 r.1 = false)
    (hR : ∀ j ≤ 4, numeratorCoefficient DR rR j = weightedRows rookAdj (rows j))
    (hS : ∀ j ≤ 4, numeratorCoefficient DS rS j = weightedRows shrikhandeAdj (rows j)) :
    (∀ j < 4, rR j = rS j) ∧
      rR 4 - rS 4 = 192 * selectedWeights (rows 4) - (DR 4 - DS 4) := by
  obtain ⟨hlow, htop⟩ := normalized_first_distinct DR DS rR rS 3 hR0 hS0 hDen
    (fun j hj ↦ by
      rw [hR j (by omega), hS j (by omega)]
      exact nonK4_weighted_cancel _ (hRows j hj))
  refine ⟨hlow, ?_⟩
  rw [htop, hR 4 (by decide), hS 4 (by decide), weighted_native_selection]

end C173.Call32
