/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.BrillNoetherGraphs.LowGenus.GenusFiveClosedCover
public import LeanPool.BrillNoetherGraphs.LowGenus.IndexedCellReplay

/-!
# Shared endpoint rows for coordinate cells

In a coordinate cell the endpoint forms of an edge depend on the core and the chosen
witness. Check a table of those forms once, then compare row identifiers in each cell.
-/

@[expose] public section

namespace AtanasovRanganathan.GenusFiveClosedCover

open Utilities.Certificate
open ExplicitPotential (Core AnchorWitness CertificateData)
open AffineCover (AffineForm allFinFold allFinFold_eq allFin_eq_true_iff)
open AffineCover.AffineForm

/-- Decode a row identifier, reserving zero for the zero affine form. -/
def decodeRow {dimension : ℕ} (dictionary : List (AffineForm dimension)) : ℕ → AffineForm dimension
  | 0 => 0
  | index + 1 => dictionary.getD index 0

/-- The two endpoint row identifiers for a witness and edge. -/
def endpointCodes (table : List (List (ℕ × ℕ))) (witness edge : ℕ) : ℕ × ℕ :=
  (table.getD witness []).getD edge (0, 0)

/-- The cell used to inspect a single witness, independently of any cone. -/
def constantWitnessCell {vertices edges : ℕ} (core : Core vertices edges)
    (witness : AnchorWitness edges vertices edges) : CoordinateCell core :=
  { divisor := fun _ => 0, witness := fun _ => witness, cone := [] }

/-- Check the lower and upper endpoint forms for one witness in the shared table. -/
noncomputable def checkWitnessEndpointCodes {vertices edges : ℕ} (core : Core vertices edges)
    (anchor : Fin vertices) (witness : ℕ → AnchorWitness edges vertices edges)
    (dictionary : List (AffineForm edges)) (table : List (List (ℕ × ℕ)))
    (index : ℕ) : Bool :=
  let certificate := (constantWitnessCell core (witness index)).certificate
  allFinFold fun edge : Fin edges =>
    let codes := endpointCodes table index edge.val
    kernelEqual (decodeRow dictionary codes.1) (certificate.lowerForm anchor edge) &&
    kernelEqual (decodeRow dictionary codes.2) (certificate.upperForm anchor edge)

/-- Check the endpoint forms for every entry of the shared witness table. -/
noncomputable def checkEndpointCodes {vertices edges : ℕ} (core : Core vertices edges)
    (anchor : Fin vertices) (witness : ℕ → AnchorWitness edges vertices edges)
    (dictionary : List (AffineForm edges)) (table : List (List (ℕ × ℕ))) : Bool :=
  allFinFold fun index : Fin table.length =>
    checkWitnessEndpointCodes core anchor witness dictionary table index.val

private theorem endpointCodes_eq {vertices edges : ℕ} {core : Core vertices edges}
    {anchor : Fin vertices} {witness : ℕ → AnchorWitness edges vertices edges}
    {dictionary : List (AffineForm edges)} {table : List (List (ℕ × ℕ))}
    (checked : checkEndpointCodes core anchor witness dictionary table = true)
    (index : ℕ) (bound : index < table.length) (edge : Fin edges) :
    let codes := endpointCodes table index edge.val
    let certificate := (constantWitnessCell core (witness index)).certificate
    decodeRow dictionary codes.1 = certificate.lowerForm anchor edge ∧
      decodeRow dictionary codes.2 = certificate.upperForm anchor edge := by
  simp only [checkEndpointCodes, checkWitnessEndpointCodes, allFinFold_eq, allFin_eq_true_iff,
    Bool.and_eq_true, kernelEqual_eq_equal, equal_eq_true_iff] at checked
  exact checked ⟨index, bound⟩ edge

/-- A zero code needs no cone row. Otherwise the recorded hint must identify the same code. -/
def matchesRowCode (code : ℕ) (cone : List ℕ) (hint : ℕ) : Bool :=
  code == 0 || match hint with
  | 0 => false
  | index + 1 => cone[index]? == some code

private theorem matchesRowCode_sound {dimension : ℕ} (dictionary : List (AffineForm dimension))
    {code : ℕ} {cone : List ℕ} {hint : ℕ} (checked : matchesRowCode code cone hint = true) :
    checkMembershipAtHint (decodeRow dictionary code) (cone.map (decodeRow dictionary)) hint =
      true := by
  obtain zero | indexed := Bool.or_eq_true_iff.mp checked
  · have codeZero : code = 0 := beq_iff_eq.mp zero
    subst code
    cases hint <;> simp [decodeRow, checkMembershipAtHint, equal_eq_true_iff]
  · cases hint with
    | zero => cases indexed
    | succ index =>
      have found : cone[index]? = some code := beq_iff_eq.mp indexed
      simp [checkMembershipAtHint, List.getElem?_map, found, equal_eq_true_iff]

/-- Check all row hints by comparing the indices in the verified dictionary. -/
def checkCodedCell (vertices edges : ℕ) (table : List (List (ℕ × ℕ)))
    (selection cone : List ℕ) (hints : List (List ℕ)) : Bool :=
  (allFinFold fun edge : Fin edges => matchesRowCode (edge.val + 1) cone (edge.val + 1)) &&
  (allFinFold fun anchor : Fin vertices =>
    let witness := selection.getD anchor.val 0
    let rowHints := hints.getD anchor.val []
    (witness < table.length) && allFinFold fun edge : Fin edges =>
      let codes := endpointCodes table witness edge.val
      matchesRowCode codes.1 cone (rowHints.getD (2 * edge.val) 0) &&
      matchesRowCode codes.2 cone (rowHints.getD (2 * edge.val + 1) 0))

/-- Build the cell denoted by the chosen witnesses and cone row identifiers. -/
def codedCell {vertices edges : ℕ} (core : Core vertices edges) (divisor : Fin vertices → ℤ)
    (witness : ℕ → AnchorWitness edges vertices edges) (dictionary : List (AffineForm edges))
    (selection cone : List ℕ) : CoordinateCell core :=
  { divisor := divisor
    witness := fun anchor => witness (selection.getD anchor.val 0)
    cone := cone.map (decodeRow dictionary) }

/-- A checked table and a successful row-index check suffice for the original affine checks. -/
theorem checkClosedRowsAtHints_of_codes {vertices edges : ℕ} {core : Core vertices edges}
    {divisor : Fin vertices → ℤ} {degree : ℤ} {anchor : Fin vertices}
    {witness : ℕ → AnchorWitness edges vertices edges} {dictionary : List (AffineForm edges)}
    {table : List (List (ℕ × ℕ))} {selection cone : List ℕ} {hints : List (List ℕ)}
    (loopless : ∀ edge, core.tail edge ≠ core.head edge)
    (degreeSum : (∑ vertex : Fin vertices, divisor vertex) = degree)
    (segments : ∀ edge : Fin edges, decodeRow dictionary (edge.val + 1) = coordinateForm edge)
    (tableChecked : checkEndpointCodes core anchor witness dictionary table = true)
    (checked : checkCodedCell vertices edges table selection cone hints = true) :
    (codedCell core divisor witness dictionary selection cone).certificate.checkClosedRowsAtHints
      degree hints = true := by
  simp only [checkCodedCell, Bool.and_eq_true, allFinFold_eq, allFin_eq_true_iff,
    decide_eq_true_eq] at checked
  simp only [CertificateData.checkClosedRowsAtHints, Bool.and_eq_true, Bool.or_eq_true,
    ExplicitPotential.allFin_eq_true_iff]
  refine ⟨⟨⟨fun edge => decide_eq_true (loopless edge), decide_eq_true degreeSum⟩,
    fun edge => ?_⟩, fun vertex => Or.inr fun edge => ?_⟩
  · simpa only [codedCell, CoordinateCell.certificate, ← segments edge] using
      matchesRowCode_sound dictionary (checked.1 edge)
  · obtain ⟨bound, forms⟩ := checked.2 vertex
    obtain ⟨lower, upper⟩ := endpointCodes_eq tableChecked _ bound edge
    exact ⟨lower ▸ matchesRowCode_sound dictionary (forms edge).1,
      upper ▸ matchesRowCode_sound dictionary (forms edge).2⟩

/-- Expand each witness row. Positions `2 * edge` and `2 * edge + 1` store the lower and upper
endpoint codes, and absent entries denote zero. -/
def expandEndpointCodes (edges : ℕ) (table : List (List (ℕ × ℕ))) : List (List (ℕ × ℕ)) :=
  table.map fun row => (List.range edges).map fun edge =>
    ((row.lookup (2 * edge)).getD 0, (row.lookup (2 * edge + 1)).getD 0)

/-- Compare the recorded endpoint codes in cones that begin with the coordinate rows. -/
def checkSparseCodedCell (vertices edges : ℕ) (table : List (List (ℕ × ℕ)))
    (selection extraRows : List ℕ) (hints : List (List ℕ)) : Bool :=
  let cone := List.range' 1 edges ++ extraRows
  allFinFold fun anchor : Fin vertices =>
    let witness := selection.getD anchor.val 0
    let rowHints := hints.getD anchor.val []
    (witness < table.length) && ((table.getD witness []).all fun entry =>
      matchesRowCode entry.2 cone (rowHints.getD entry.1 0))

private theorem matchesRowCode_of_sparse (row : List (ℕ × ℕ)) (cone hints : List ℕ)
    (checked : ∀ entry ∈ row, matchesRowCode entry.2 cone (hints.getD entry.1 0) = true)
    (position : ℕ) : matchesRowCode ((row.lookup position).getD 0) cone
      (hints.getD position 0) = true := by
  cases found : row.lookup position with
  | none => rfl
  | some code =>
    obtain ⟨before, after, rfl, _⟩ := List.lookup_eq_some_iff.mp found
    exact checked (position, code) (List.mem_append_right _ List.mem_cons_self)

private theorem endpointCodes_expand {edges witness : ℕ} (table : List (List (ℕ × ℕ)))
    (bound : witness < table.length) (edge : Fin edges) :
    endpointCodes (expandEndpointCodes edges table) witness edge.val =
      let row := table.getD witness []
      ((row.lookup (2 * edge.val)).getD 0, (row.lookup (2 * edge.val + 1)).getD 0) := by
  simp only [endpointCodes, expandEndpointCodes, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_eq_getElem bound, Option.map_some, Option.getD_some,
    List.getElem?_range edge.isLt]

private theorem coordinateCodeMatches {edges : ℕ} (extraRows : List ℕ) (edge : Fin edges) :
    matchesRowCode (edge.val + 1) (List.range' 1 edges ++ extraRows) (edge.val + 1) = true := by
  have bound : edge.val < (List.range' 1 edges).length := by
    simpa only [List.length_range'] using edge.isLt
  have coordinate : (List.range' 1 edges ++ extraRows)[edge.val]? = some (edge.val + 1) := by
    rw [List.getElem?_append_left bound, List.getElem?_range' edge.isLt, one_mul, Nat.add_comm]
  simp [matchesRowCode, coordinate]

/-- A sparse check and the coordinate prefix imply the original dense check. -/
theorem checkCodedCell_of_sparse {vertices edges : ℕ} {table : List (List (ℕ × ℕ))}
    {selection extraRows : List ℕ} {hints : List (List ℕ)}
    (checked : checkSparseCodedCell vertices edges table selection extraRows hints = true) :
    checkCodedCell vertices edges (expandEndpointCodes edges table) selection
      (List.range' 1 edges ++ extraRows) hints = true := by
  simp only [checkSparseCodedCell, checkCodedCell, allFinFold_eq, allFin_eq_true_iff,
    Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at checked ⊢
  refine ⟨coordinateCodeMatches extraRows, fun anchor => ?_⟩
  obtain ⟨bound, row⟩ := checked anchor
  refine ⟨by simpa only [expandEndpointCodes, List.length_map] using bound, fun edge => ?_⟩
  rw [endpointCodes_expand table bound edge]
  exact ⟨matchesRowCode_of_sparse _ _ _ row _, matchesRowCode_of_sparse _ _ _ row _⟩

/-- Scan the hints for a witness in endpoint order, consuming the prefix already used. -/
def checkOrderedHintRow (cone : List ℕ) : List (ℕ × ℕ) → ℕ → List ℕ → Bool
  | [], _, _ => true
  | (position, code) :: entries, start, hints =>
      let suffix := hints.drop (position - start)
      (start ≤ position) && matchesRowCode code cone (suffix.headD 0) &&
        checkOrderedHintRow cone entries (position + 1) suffix.tail

private theorem checkOrderedHintRow_sound (cone hints : List ℕ)
    (entries : List (ℕ × ℕ)) (start : ℕ)
    (checked : checkOrderedHintRow cone entries start (hints.drop start) = true) :
    ∀ entry ∈ entries, matchesRowCode entry.2 cone (hints.getD entry.1 0) = true := by
  induction entries generalizing start with
  | nil => simp
  | cons entry entries ih =>
    obtain ⟨position, code⟩ := entry
    simp only [checkOrderedHintRow, Bool.and_eq_true, decide_eq_true_eq] at checked
    obtain ⟨⟨ordered, hit⟩, rest⟩ := checked
    have dropToPosition : (hints.drop start).drop (position - start) = hints.drop position := by
      rw [List.drop_drop, Nat.add_sub_of_le ordered]
    simp only [dropToPosition, List.headD_eq_getD, List.getD_eq_getElem?_getD,
      List.getElem?_drop, Nat.add_zero] at hit
    rw [dropToPosition, List.tail_drop] at rest
    intro entry member
    rcases List.mem_cons.mp member with rfl | member
    · exact hit
    · exact ih _ rest entry member

/-- Check a coded cell by consuming the hints in endpoint order. -/
def checkOrderedCodedCell (vertices edges : ℕ) (table : List (List (ℕ × ℕ)))
    (selection extraRows : List ℕ) (hints : List (List ℕ)) : Bool :=
  let cone := List.range' 1 edges ++ extraRows
  allFinFold fun anchor : Fin vertices =>
    match table[selection.getD anchor.val 0]? with
    | none => false
    | some entries => checkOrderedHintRow cone entries 0 (hints.getD anchor.val [])

/-- A successful ordered scan verifies the original sparse endpoint check. -/
theorem checkSparseCodedCell_of_ordered {vertices edges : ℕ} {table : List (List (ℕ × ℕ))}
    {selection extraRows : List ℕ} {hints : List (List ℕ)}
    (checked : checkOrderedCodedCell vertices edges table selection extraRows hints = true) :
    checkSparseCodedCell vertices edges table selection extraRows hints = true := by
  simp only [checkOrderedCodedCell, checkSparseCodedCell, allFinFold_eq, allFin_eq_true_iff,
    Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at checked ⊢
  intro anchor
  specialize checked anchor
  cases found : table[selection.getD anchor.val 0]? with
  | none =>
    rw [found] at checked
    cases checked
  | some entries =>
    obtain ⟨bound, lookup⟩ := List.getElem?_eq_some_iff.mp found
    refine ⟨bound, ?_⟩
    rw [List.getD_eq_getElem _ _ bound, lookup]
    simp only [found] at checked
    exact checkOrderedHintRow_sound _ _ _ 0 (by simpa only [List.drop_zero] using checked)

private theorem affineSub_eq_zero_swap {dimension : ℕ} {left right : AffineForm dimension}
    (difference : ExplicitPotential.AffineForm.sub left right = 0) :
    ExplicitPotential.AffineForm.sub right left = 0 := by
  cases left with
  | mk leftConstant leftCoefficient =>
    cases right with
    | mk rightConstant rightCoefficient =>
      have constants : leftConstant = rightConstant :=
        sub_eq_zero.mp (congrArg AffineForm.fixedValue difference)
      have coefficients : leftCoefficient = rightCoefficient :=
        funext fun index => sub_eq_zero.mp (congrArg (fun row => row.coefficient index) difference)
      subst rightConstant
      subst rightCoefficient
      change AffineForm.mk (leftConstant - leftConstant)
        (fun index => leftCoefficient index - leftCoefficient index) = AffineForm.mk 0 (fun _ => 0)
      simp only [sub_self]

/-- With opposite slopes, the upper and lower endpoint forms are opposite. -/
private theorem zeroUpper_of_zeroLower {vertices edges : ℕ}
    (certificate : CertificateData edges vertices edges) (anchor : Fin vertices) (edge : Fin edges)
    (slopes : (certificate.witness anchor).alpha edge = -(certificate.witness anchor).beta edge)
    (lower : certificate.lowerForm anchor edge = 0) : certificate.upperForm anchor edge = 0 := by
  unfold CertificateData.upperForm
  rw [← slopes]
  exact affineSub_eq_zero_swap lower

/-- Check both endpoint codes. Opposite slopes let one equality establish that both forms vanish. -/
noncomputable def checkEndpointPair {vertices edges : ℕ}
    (certificate : CertificateData edges vertices edges) (anchor : Fin vertices) (edge : Fin edges)
    (dictionary : List (AffineForm edges)) (codes : ℕ × ℕ) : Bool :=
  let lower := certificate.lowerForm anchor edge
  if (codes == (0, 0)) && Int.beq' ((certificate.witness anchor).alpha edge)
      (-(certificate.witness anchor).beta edge) then
    kernelEqual 0 lower
  else
    kernelEqual (decodeRow dictionary codes.1) lower &&
      kernelEqual (decodeRow dictionary codes.2) (certificate.upperForm anchor edge)

private theorem checkEndpointPair_sound {vertices edges : ℕ}
    (certificate : CertificateData edges vertices edges) (anchor : Fin vertices) (edge : Fin edges)
    (dictionary : List (AffineForm edges)) (codes : ℕ × ℕ)
    (checked : checkEndpointPair certificate anchor edge dictionary codes = true) :
    (kernelEqual (decodeRow dictionary codes.1) (certificate.lowerForm anchor edge) &&
      kernelEqual (decodeRow dictionary codes.2) (certificate.upperForm anchor edge)) = true := by
  unfold checkEndpointPair at checked
  split at checked
  next shortcut =>
    simp only [Bool.and_eq_true, Int.beq'_eq_beq, beq_iff_eq] at shortcut
    obtain ⟨rfl, slopes⟩ := shortcut
    have lower : (0 : AffineForm edges) = certificate.lowerForm anchor edge :=
      (equal_eq_true_iff _ _).mp (kernelEqual_eq_equal _ _ ▸ checked)
    rw [zeroUpper_of_zeroLower certificate anchor edge slopes lower.symm]
    simp only [decodeRow, kernelEqual_eq_equal, equal_eq_true_iff, Bool.and_eq_true]
    exact ⟨lower, True.intro⟩
  next => exact checked

/-- Check one witness, using opposition to check a pair of zero endpoint forms together. -/
noncomputable def checkWitnessEndpointCodesShort {vertices edges : ℕ} (core : Core vertices edges)
    (anchor : Fin vertices) (witness : ℕ → AnchorWitness edges vertices edges)
    (dictionary : List (AffineForm edges)) (table : List (List (ℕ × ℕ)))
    (index : ℕ) : Bool :=
  let certificate := (constantWitnessCell core (witness index)).certificate
  allFinFold fun edge : Fin edges =>
    checkEndpointPair certificate anchor edge dictionary (endpointCodes table index edge.val)

/-- The shortcut implies the original check of both endpoint forms. -/
theorem checkWitnessEndpointCodes_of_short {vertices edges : ℕ} {core : Core vertices edges}
    {anchor : Fin vertices} {witness : ℕ → AnchorWitness edges vertices edges}
    {dictionary : List (AffineForm edges)} {table : List (List (ℕ × ℕ))} {index : ℕ}
    (checked : checkWitnessEndpointCodesShort core anchor witness dictionary table index = true) :
    checkWitnessEndpointCodes core anchor witness dictionary table index = true := by
  simp only [checkWitnessEndpointCodesShort, checkWitnessEndpointCodes, allFinFold_eq,
    allFin_eq_true_iff] at checked ⊢
  intro edge
  exact checkEndpointPair_sound _ _ _ _ _ (checked edge)

/-- Transfer a table of checked endpoint pairs to the original dictionary check. -/
theorem checkEndpointCodes_of_short {vertices edges : ℕ} {core : Core vertices edges}
    {anchor : Fin vertices} {witness : ℕ → AnchorWitness edges vertices edges}
    {dictionary : List (AffineForm edges)} {table : List (List (ℕ × ℕ))}
    (checked : (allFinFold fun index : Fin table.length =>
      checkWitnessEndpointCodesShort core anchor witness dictionary table index.val) = true) :
    checkEndpointCodes core anchor witness dictionary table = true := by
  simp only [checkEndpointCodes, allFinFold_eq, allFin_eq_true_iff] at checked ⊢
  intro index
  exact checkWitnessEndpointCodes_of_short (checked index)

end AtanasovRanganathan.GenusFiveClosedCover
