/-
Copyright (c) 2026 Egor Lyfar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Egor Lyfar
-/
module

public import LeanPool.Erdos97ConvexOctagon.CoverageCertificateChecker

/-!
# Kernel replay for coverage chunks

In kernel reduction, an array's optional lookup checks the backing list's length
before walking to the index. List lookup combines the bounds check and access in
one traversal. The replay also reads rejection column bits directly from the
packed prefix and shares node bounds checks across pruning and transitions.
The equality with the original checker holds for arbitrary claims and bounds.
-/

namespace Erdos97Octagon.RawIncidence.StaticDirectCoverage

private def listLookup (entries : Array α) (index : Nat) : Option α :=
  entries.toList[index]?

private theorem listLookup_eq (entries : Array α) (index : Nat) :
    listLookup entries index = entries[index]? :=
  Array.getElem?_toList

private def listLookupDefault (entries : Array α) (index : Nat) (fallback : α) : α :=
  (listLookup entries index).getD fallback

private theorem listLookupDefault_eq (entries : Array α) (index : Nat) (fallback : α) :
    listLookupDefault entries index fallback = entries.getD index fallback := by
  rw [listLookupDefault, listLookup_eq, Array.getD_eq_getD_getElem?]

private def groupedLookup (groups : Array (Array α)) (identifier : Nat) : Option α :=
  match listLookup groups (identifier / 64) with
  | none => none
  | some group => listLookup group (identifier % 64)

private theorem groupedLookup_eq (groups : Array (Array α)) (identifier : Nat) :
    groupedLookup groups identifier =
      (match groups[identifier / 64]? with
      | none => none
      | some group => group[identifier % 64]?) := by
  simp only [groupedLookup, listLookup_eq]

private def replayNodeAt (claims : BranchClaims) (identifier : Nat) : NodeClaim :=
  (groupedLookup claims.nodeGroups identifier).getD defaultNodeClaim

private theorem replayNodeAt_eq (claims : BranchClaims) (identifier : Nat) :
    replayNodeAt claims identifier = claims.nodeAt identifier := by
  simp only [replayNodeAt, groupedLookup_eq, BranchClaims.nodeAt, Array.getD_eq_getD_getElem?]
  cases claims.nodeGroups[identifier / 64]? <;> rfl

private def replayRowChoice (centre : Vertex) (index : Nat) : SearchRowChoice :=
  listLookupDefault (listLookupDefault searchRowChoices centre.val #[]) index ⟨0, 0⟩

private theorem replayRowChoice_eq (centre : Vertex) (index : Nat) :
    replayRowChoice centre index = (searchRowChoices.getD centre.val #[]).getD index ⟨0, 0⟩ := by
  simp only [replayRowChoice, listLookupDefault_eq]

private def replayRowIndices (rows : UInt64) (offset : Nat) : List Nat :=
  let word := ((rows >>> UInt64.ofNat offset) &&& 31).toNat
  (listLookupDefault fiveBitIndices word []).map fun index => offset + index

private theorem replayRowIndices_eq (rows : UInt64) (offset : Nat) :
    replayRowIndices rows offset = rowIndexWord rows offset := by
  simp only [replayRowIndices, rowIndexWord, listLookupDefault_eq]

private def replayPatternMatch (identifier : Nat) (code : UInt64) : Bool :=
  match groupedLookup densePatternSummaryGroups identifier with
  | none => false
  | some summary => (summary.mask &&& code) == summary.mask

private theorem replayPatternMatch_eq (identifier : Nat) (code : UInt64) :
    replayPatternMatch identifier code = patternIdentifierPackedMatchesB identifier code := by
  have lookup_eq : groupedLookup densePatternSummaryGroups identifier =
      densePatternSummaryLookup identifier := by
    rw [groupedLookup_eq, densePatternSummaryLookup]
    cases densePatternSummaryGroups[identifier / 64]? <;> rfl
  simp only [replayPatternMatch, patternIdentifierPackedMatchesB,
    lookup_eq]
  rfl

private def replayHardMatch (identifier : Nat) (code : UInt64) : Bool :=
  match groupedLookup denseHardSummaryGroups identifier with
  | none => false
  | some summary => summary.code == code

private theorem replayHardMatch_eq (identifier : Nat) (code : UInt64) :
    replayHardMatch identifier code = hardIdentifierPackedMatchesB identifier code := by
  have lookup_eq : groupedLookup denseHardSummaryGroups identifier =
      denseHardSummaryLookup identifier := by
    rw [groupedLookup_eq, denseHardSummaryLookup]
    cases denseHardSummaryGroups[identifier / 64]? <;> rfl
  simp only [replayHardMatch, hardIdentifierPackedMatchesB,
    lookup_eq]
  rfl

private def replayActiveRow
    (claims : BranchClaims) (identifier : Nat) (claim : NodeClaim)
    (centre : Vertex) (remaining : List Vertex) (pairState : PairState)
    (cursor : LocalCursor) (index : Nat) : LocalCursor :=
  if !cursor.ok then cursor
  else
    let choice := replayRowChoice centre index
    let nextCode := addRowCode claim.code choice.rowMask centre
    let nextPairState := pairState.add choice.pairMask
    if bitSetB claim.patternRows index then
      match cursor.patternOrigins with
      | [] => ⟨false, [], cursor.childIds, cursor.hardOrigins⟩
      | patternIdentifier :: patternIdentifiers =>
          ⟨replayPatternMatch patternIdentifier nextCode,
            patternIdentifiers, cursor.childIds, cursor.hardOrigins⟩
    else if remaining.isEmpty then
      match cursor.hardOrigins with
      | [] => ⟨false, cursor.patternOrigins, cursor.childIds, []⟩
      | hardIdentifier :: hardIdentifiers =>
          ⟨replayHardMatch hardIdentifier nextCode,
            cursor.patternOrigins, cursor.childIds, hardIdentifiers⟩
    else
      match cursor.childIds with
      | [] => ⟨false, cursor.patternOrigins, [], cursor.hardOrigins⟩
      | childId :: childIds =>
          let child := replayNodeAt claims childId
          let childValid := decide (childId < identifier) &&
            decide (childId < claims.nodeCount) &&
            (child.depth == claim.depth + 1) && (child.code == nextCode) &&
            (child.pairOnce == nextPairState.seenOnce) &&
            (child.pairTwice == nextPairState.seenTwice)
          ⟨childValid, cursor.patternOrigins, childIds, cursor.hardOrigins⟩

private theorem replayActiveRow_eq
    (claims : BranchClaims) (identifier : Nat) (claim : NodeClaim)
    (centre : Vertex) (remaining : List Vertex) (pairState : PairState) :
    replayActiveRow claims identifier claim centre remaining pairState =
      processRow claims identifier claim centre remaining pairState := by
  funext cursor index
  simp only [replayActiveRow, processRow, replayPatternMatch_eq, replayHardMatch_eq,
    replayNodeAt_eq, replayRowChoice_eq]
  rfl

private def findWord (wordIndex : Nat) : List NodeWordClaim → Nat → NodeWordClaim
  | [], _ | _, 0 => emptyNodeWordClaim wordIndex
  | word :: rest, fuel + 1 =>
      if word.wordIndex = wordIndex then word else findWord wordIndex rest fuel

private theorem findWord_eq
    (entries : Array NodeWordClaim) (wordIndex position fuel : Nat) :
    findWord wordIndex (entries.toList.drop position) fuel =
      nodeWordClaimAtAux entries wordIndex position fuel := by
  induction fuel generalizing position with
  | zero =>
      cases entries.toList.drop position <;> rfl
  | succ fuel induction =>
      have head_eq : entries[position]? = (entries.toList.drop position).head? := by
        rw [List.head?_eq_getElem?, List.getElem?_drop, Nat.add_zero, Array.getElem?_toList]
      cases suffix_eq : entries.toList.drop position with
      | nil =>
          simp only [nodeWordClaimAtAux, head_eq, suffix_eq, List.head?_nil, findWord]
      | cons word rest =>
          have tail_eq : entries.toList.drop (position + 1) = rest := by
            rw [List.drop_add_one_eq_tail_drop, suffix_eq, List.tail_cons]
          simp only [nodeWordClaimAtAux, head_eq, suffix_eq, List.head?_cons,
            findWord, ← induction, tail_eq]

private def replayWordAt (claim : NodeClaim) (wordIndex : Nat) : NodeWordClaim :=
  findWord wordIndex claim.wordClaims.toList 7

private theorem replayWordAt_eq (claim : NodeClaim) (wordIndex : Nat) :
    replayWordAt claim wordIndex = claim.wordAt wordIndex :=
  findWord_eq claim.wordClaims wordIndex 0 7

private def replayActiveWord
    (claims : BranchClaims) (identifier : Nat) (claim : NodeClaim)
    (centre : Vertex) (remaining : List Vertex) (pairState : PairState)
    (wordIndex : Nat) : Bool :=
  let wordClaim := replayWordAt claim wordIndex
  let initial : LocalCursor := ⟨true, wordClaim.patternOrigins, wordClaim.childIds,
    wordClaim.hardOrigins⟩
  let result := (replayRowIndices claim.activeRows (5 * wordIndex)).foldl
    (replayActiveRow claims identifier claim centre remaining pairState) initial
  result.ok && result.patternOrigins.isEmpty && result.childIds.isEmpty &&
    result.hardOrigins.isEmpty

private theorem replayActiveWord_eq
    (claims : BranchClaims) (identifier : Nat) (claim : NodeClaim)
    (centre : Vertex) (remaining : List Vertex) (pairState : PairState) :
    replayActiveWord claims identifier claim centre remaining pairState =
      nodeWordValidB claims identifier claim centre remaining pairState := by
  funext wordIndex
  simp only [replayActiveWord, nodeWordValidB, processFiveRows, replayActiveRow_eq,
    replayRowIndices_eq, replayWordAt_eq]

private theorem shiftAmount_eq (index : Nat) (bound : index < 64) :
    (UInt64.ofNat index).toNat % 64 = index := by
  have capacity : 64 ≤ UInt64.size := by decide
  have wordBound : index < UInt64.size := Nat.lt_of_lt_of_le bound capacity
  rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt wordBound, Nat.mod_eq_of_lt bound]

private theorem bitSetB_eq_testBit (code : UInt64) (index : Nat) (bound : index < 64) :
    bitSetB code index = code.toNat.testBit index := by
  have test_eq :
      code.toNat.testBit index = decide ((code.toNat >>> index) % 2 = 1) := by
    rw [← Nat.add_zero index, ← Nat.testBit_shiftRight, Nat.testBit_zero, Nat.add_zero]
  rw [Bool.eq_iff_iff, test_eq]
  change (((code >>> UInt64.ofNat index) &&& 1) != 0) = true ↔ _
  rw [bne_iff_ne, ne_eq, ← UInt64.toNat_inj, UInt64.toNat_and, UInt64.toNat_shiftRight,
    shiftAmount_eq index bound, UInt64.toNat_one, UInt64.toNat_zero, Nat.and_one_is_mod,
    decide_eq_true_eq]
  omega

-- Extracting a row and testing target t gives the bit at 8 * centre + t.
private theorem rowFromCode_bit (code : UInt64) (centre target : Vertex) :
    bitSetB (rowFromCode code centre) target.val = code.toNat.testBit (varIndex centre target) := by
  have targetBound : target.val < 64 := by omega
  have shiftBound : 8 * centre.val < 64 := by omega
  have mask : (255 : Nat).testBit target.val = true := by
    change (2 ^ 8 - 1).testBit target.val = true
    simp only [Nat.testBit_two_pow_sub_one, target.isLt, decide_true]
  rw [bitSetB_eq_testBit _ _ targetBound, rowFromCode, UInt64.toNat_and, UInt64.toNat_shiftRight,
    shiftAmount_eq _ shiftBound]
  change ((code.toNat >>> (8 * centre.val)) &&& 255).testBit target.val = _
  rw [Nat.testBit_and, mask, Bool.and_true, Nat.testBit_shiftRight]
  rfl

private def replayColumnCount (claim : NodeClaim) (target : Vertex) : Nat :=
  (assignedCentres claim.depth).countP fun centre =>
    claim.code.toNat.testBit (varIndex centre target)

private theorem replayColumnCount_eq (claim : NodeClaim) (target : Vertex) :
    replayColumnCount claim target =
      assignmentColumnCount (assignmentsFromCode claim.code claim.depth) target := by
  simp only [replayColumnCount, assignmentColumnCount, ← List.countP_eq_length_filter,
    assignmentsFromCode, List.countP_map, Function.comp_def, rowFromCode_bit]

private def replayRejectedRow
    (claim : NodeClaim) (centre : Vertex) (remaining : List Vertex)
    (index target : Nat) : Bool :=
  if htarget : target < 8 then
    let targetVertex : Vertex := ⟨target, htarget⟩
    let row := (replayRowChoice centre index).rowMask
    let count := replayColumnCount claim targetVertex + if bitSetB row target then 1 else 0
    decide (4 < count) ||
      decide (count + remainingColumnCapacity remaining targetVertex < 4)
  else false

private theorem replayRejectedRow_eq
    (claim : NodeClaim) (centre : Vertex) (remaining : List Vertex) (index target : Nat) :
    replayRejectedRow claim centre remaining index target =
      rejectedRowValidB claim centre remaining index target := by
  simp only [replayRejectedRow, rejectedRowValidB, replayRowChoice_eq, replayColumnCount_eq,
    assignmentColumnCount, ← List.countP_eq_length_filter, List.countP_cons]

private def replayRejection
    (claim : NodeClaim) (centre : Vertex) (remaining : List Vertex)
    (cursor : RejectionCursor) (index : Nat) : RejectionCursor :=
  if !cursor.ok then cursor
  else
    match cursor.targets with
    | [] => ⟨false, []⟩
    | target :: targets => ⟨replayRejectedRow claim centre remaining index target, targets⟩

private theorem replayRejection_eq
    (claim : NodeClaim) (centre : Vertex) (remaining : List Vertex) :
    replayRejection claim centre remaining = processRejectedRow claim centre remaining := by
  funext cursor index
  simp only [replayRejection, processRejectedRow, replayRejectedRow_eq]
  rfl

private def replayRejectedWord (claim : NodeClaim) (centre : Vertex) (remaining : List Vertex)
    (indices targets : List Nat) : Bool :=
  let result := indices.foldl (replayRejection claim centre remaining) ⟨true, targets⟩
  result.ok && result.targets.isEmpty

private theorem replayRejectedWord_eq
    (claim : NodeClaim) (centre : Vertex) (remaining : List Vertex) (indices targets : List Nat) :
    replayRejectedWord claim centre remaining indices targets =
      rejectedWordValidB claim centre remaining indices targets := by
  simp only [replayRejectedWord, rejectedWordValidB, replayRejection_eq]

private def replayPruning (claim : NodeClaim) (centre : Vertex) (remaining : List Vertex) :
    Bool :=
  match groupedLookup conflictCoverGroups claim.conflictCoverId with
  | none => false
  | some cover =>
      let incompatible := cover.incompatibleRows
      let inactive := claim.rejectedRows ||| incompatible
      let legalRows : UInt64 := 34359738367
      if cover.centre != centre.val ||
          (cover.requiredPairs &&& claim.pairTwice) != cover.requiredPairs ||
          (claim.patternRows &&& claim.activeRows) != claim.patternRows ||
          (claim.rejectedRows &&& incompatible) != 0 ||
          (claim.activeRows &&& inactive) != 0 ||
          (claim.activeRows ||| inactive) != legalRows then false
      else
        (List.range 7).all fun wordIndex =>
          replayRejectedWord claim centre remaining
            (replayRowIndices claim.rejectedRows (5 * wordIndex))
            (replayWordAt claim wordIndex).rejectionTargets

private def replayNode (claims : BranchClaims) (identifier : Nat) : Bool :=
  if identifier < claims.nodeCount then
    let claim := replayNodeAt claims identifier
    if claim.depth < searchCentres.length then
      let centre := searchCentres.getD claim.depth 0
      let remaining := searchCentres.drop (claim.depth + 1)
      let pairState : PairState := ⟨claim.pairOnce, claim.pairTwice⟩
      replayPruning claim centre remaining &&
        (List.range 7).all (replayActiveWord claims identifier claim centre remaining pairState)
    else false
  else false

private theorem replayNode_eq (claims : BranchClaims) (identifier : Nat) :
    replayNode claims identifier = nodeLocalValidB claims identifier := by
  have lookup_eq (coverIdentifier : Nat) :
      groupedLookup conflictCoverGroups coverIdentifier = conflictCoverLookup coverIdentifier := by
    rw [groupedLookup_eq, conflictCoverLookup]
    cases conflictCoverGroups[coverIdentifier / 64]? <;> rfl
  by_cases bounds : identifier < claims.nodeCount
  · by_cases depth : (claims.nodeAt identifier).depth < searchCentres.length
    · simp only [replayNode, replayNodeAt_eq, nodeLocalValidB, nodePruningValidB,
        nodeTransitionsValidB, ite_eq_left bounds, ite_eq_left depth, replayPruning, lookup_eq,
        replayActiveWord_eq, replayRejectedWord_eq, replayRowIndices_eq, replayWordAt_eq]
      rfl
    · simp only [replayNode, replayNodeAt_eq, nodeLocalValidB, nodePruningValidB,
        nodeTransitionsValidB, ite_eq_left bounds, ite_eq_right depth, Bool.false_and]
  · simp only [replayNode, nodeLocalValidB, nodePruningValidB, nodeTransitionsValidB,
      ite_eq_right bounds, Bool.false_and]

private def replayChunk (claims : BranchClaims) (start count : Nat) : Bool :=
  (List.range count).all fun offset =>
    replayNode claims (start + offset)

private theorem replayChunk_eq (claims : BranchClaims) (start count : Nat) :
    replayChunk claims start count = nodeClaimChunkValidB claims start count := by
  simp only [replayChunk, nodeClaimChunkValidB, replayNode_eq]

/-- Decidability via list-based kernel replay. Use `import all` to make the private replay
definitions available for kernel reduction. -/
@[instance_reducible] public def nodeChunkReplayDecidable (claims : BranchClaims)
    (start count : Nat) : Decidable (nodeClaimChunkValidB claims start count = true) :=
  decidable_of_iff (replayChunk claims start count = true) (by rw [replayChunk_eq])

-- The kernel can reduce the underlying Nat bit operations directly.
private theorem packedBEq_eq (left right : UInt64) :
    (left.toNat == right.toNat) = (left == right) := by
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, UInt64.toNat_inj]

private theorem packedBNe_eq (left right : UInt64) :
    (left.toNat != right.toNat) = (left != right) := by
  change (!(left.toNat == right.toNat)) = !(left == right)
  rw [packedBEq_eq]

private theorem packedShiftAmount (offset : Nat) :
    (UInt64.ofNat offset).toNat % 64 = offset % 64 := by
  rw [UInt64.toNat_ofNat']
  exact Nat.mod_mod_of_dvd _ (by decide)

private theorem packedBit_eq (code : UInt64) (index : Nat) :
    code.toNat.testBit (index % 64) = bitSetB code index := by
  rw [← bitSetB_eq_testBit code _ (Nat.mod_lt _ (by decide))]
  have shift_eq : code >>> UInt64.ofNat (index % 64) = code >>> UInt64.ofNat index := by
    apply UInt64.toNat_inj.mp
    simp only [UInt64.toNat_shiftRight, packedShiftAmount, Nat.mod_mod]
  simp only [bitSetB, shift_eq]

private def packedRowIndices (rows offset : Nat) : List Nat :=
  let word := (rows >>> (offset % 64)) &&& 31
  (listLookupDefault fiveBitIndices word []).map fun index => offset + index

private theorem packedRowIndices_eq (rows : UInt64) (offset : Nat) :
    packedRowIndices rows.toNat offset = replayRowIndices rows offset := by
  simp only [packedRowIndices, replayRowIndices, UInt64.toNat_and,
    UInt64.toNat_shiftRight, packedShiftAmount, show (31 : UInt64).toNat = 31 from rfl]

private theorem packedRowIndices_zero (offset : Nat) : packedRowIndices 0 offset = [] := by
  simp only [packedRowIndices, Nat.zero_shiftRight, Nat.zero_and]
  rfl

private def packedPatternMatch (identifier code : Nat) : Bool :=
  match groupedLookup densePatternSummaryGroups identifier with
  | none => false
  | some summary => (summary.mask.toNat &&& code) == summary.mask.toNat

private theorem packedPatternMatch_eq (identifier : Nat) (code : UInt64) :
    packedPatternMatch identifier code.toNat = replayPatternMatch identifier code := by
  unfold packedPatternMatch replayPatternMatch
  cases groupedLookup densePatternSummaryGroups identifier with
  | none => rfl
  | some summary =>
      change ((summary.mask.toNat &&& code.toNat) == summary.mask.toNat) = _
      rw [← UInt64.toNat_and, packedBEq_eq]

private def packedHardMatch (identifier code : Nat) : Bool :=
  match groupedLookup denseHardSummaryGroups identifier with
  | none => false
  | some summary => summary.code.toNat == code

private theorem packedHardMatch_eq (identifier : Nat) (code : UInt64) :
    packedHardMatch identifier code.toNat = replayHardMatch identifier code := by
  unfold packedHardMatch replayHardMatch
  cases groupedLookup denseHardSummaryGroups identifier with
  | none => rfl
  | some summary => exact packedBEq_eq summary.code code

private def packedAddRow (code row : Nat) (centre : Vertex) : Nat :=
  code ||| (((row &&& 255) <<< ((8 * centre.val) % 64)) % (2 ^ 64))

private theorem packedAddRow_eq (code row : UInt64) (centre : Vertex) :
    packedAddRow code.toNat row.toNat centre = (addRowCode code row centre).toNat := by
  simp only [packedAddRow, addRowCode, UInt64.toNat_or, UInt64.toNat_shiftLeft, UInt64.toNat_and,
    packedShiftAmount, show (255 : UInt64).toNat = 255 from rfl]

private def packedActiveRow
    (claims : BranchClaims) (identifier : Nat) (claim : NodeClaim)
    (centre : Vertex) (remaining : List Vertex) (pairState : PairState)
    (cursor : LocalCursor) (index : Nat) : LocalCursor :=
  bif !cursor.ok then cursor
  else
    let choice := replayRowChoice centre index
    let nextCode := packedAddRow claim.code.toNat choice.rowMask.toNat centre
    bif claim.patternRows.toNat.testBit (index % 64) then
      match cursor.patternOrigins with
      | [] => ⟨false, [], cursor.childIds, cursor.hardOrigins⟩
      | patternIdentifier :: rest =>
          ⟨packedPatternMatch patternIdentifier nextCode, rest, cursor.childIds,
            cursor.hardOrigins⟩
    else bif remaining.isEmpty then
      match cursor.hardOrigins with
      | [] => ⟨false, cursor.patternOrigins, cursor.childIds, []⟩
      | hardIdentifier :: rest =>
          ⟨packedHardMatch hardIdentifier nextCode, cursor.patternOrigins,
            cursor.childIds, rest⟩
    else
      match cursor.childIds with
      | [] => ⟨false, cursor.patternOrigins, [], cursor.hardOrigins⟩
      | childId :: rest =>
          let child := replayNodeAt claims childId
          let pairs := choice.pairMask.toNat
          let once := pairState.seenOnce.toNat
          let twice := pairState.seenTwice.toNat
          let childValid := decide (childId < identifier) &&
            decide (childId < claims.nodeCount) &&
            (child.depth == claim.depth + 1) && (child.code.toNat == nextCode) &&
            (child.pairOnce.toNat == (once ||| pairs)) &&
            (child.pairTwice.toNat == (twice ||| (once &&& pairs)))
          ⟨childValid, cursor.patternOrigins, rest, cursor.hardOrigins⟩

private theorem packedActiveRow_eq
    (claims : BranchClaims) (identifier : Nat) (claim : NodeClaim)
    (centre : Vertex) (remaining : List Vertex) (pairState : PairState) :
    packedActiveRow claims identifier claim centre remaining pairState =
      replayActiveRow claims identifier claim centre remaining pairState := by
  funext cursor index
  simp only [packedActiveRow, replayActiveRow, packedBit_eq, packedAddRow_eq, packedPatternMatch_eq,
    packedHardMatch_eq, Bool.cond_eq_ite, ← UInt64.toNat_and, ← UInt64.toNat_or, packedBEq_eq]
  rfl

private def packedActiveWord
    (claims : BranchClaims) (identifier : Nat) (claim : NodeClaim)
    (centre : Vertex) (remaining : List Vertex) (pairState : PairState)
    (wordIndex : Nat) : Bool :=
  let wordClaim := replayWordAt claim wordIndex
  let initial : LocalCursor := ⟨true, wordClaim.patternOrigins, wordClaim.childIds,
    wordClaim.hardOrigins⟩
  let result := (packedRowIndices claim.activeRows.toNat (5 * wordIndex)).foldl
    (packedActiveRow claims identifier claim centre remaining pairState) initial
  result.ok && result.patternOrigins.isEmpty && result.childIds.isEmpty &&
    result.hardOrigins.isEmpty

private theorem packedActiveWord_eq
    (claims : BranchClaims) (identifier : Nat) (claim : NodeClaim)
    (centre : Vertex) (remaining : List Vertex) (pairState : PairState) :
    packedActiveWord claims identifier claim centre remaining pairState =
      replayActiveWord claims identifier claim centre remaining pairState := by
  funext wordIndex
  simp only [packedActiveWord, replayActiveWord, packedRowIndices_eq, packedActiveRow_eq]

private def packedRejectedWord (claim : NodeClaim) (centre : Vertex)
    (remaining : List Vertex) (wordIndex : Nat) : Bool :=
  replayRejectedWord claim centre remaining
    (packedRowIndices claim.rejectedRows.toNat (5 * wordIndex))
    (replayWordAt claim wordIndex).rejectionTargets

-- A zero mask and an empty witness stream satisfy all seven word checks at once.
private def packedWords (mask : UInt64) (words : Array NodeWordClaim) (check : Nat → Bool) : Bool :=
  (mask.toNat == 0 && words.isEmpty) || (List.range 7).all check

private theorem packedWords_eq (mask : UInt64) (words : Array NodeWordClaim) (check : Nat → Bool)
    (empty : mask = 0 → words.isEmpty = true → ∀ wordIndex, check wordIndex = true) :
    packedWords mask words check = (List.range 7).all check := by
  unfold packedWords
  by_cases h : (mask.toNat == 0 && words.isEmpty) = true
  · obtain ⟨hmask, hwords⟩ := Bool.and_eq_true_iff.mp h
    have hzero : mask = 0 := UInt64.toNat_inj.mp (beq_iff_eq.mp hmask)
    have hall : (List.range 7).all check = true :=
      List.all_eq_true.mpr fun wordIndex _ => empty hzero hwords wordIndex
    rw [h, Bool.true_or, hall]
  · rw [Bool.eq_false_of_not_eq_true h, Bool.false_or]

private theorem replayWordAt_empty (claim : NodeClaim) (wordIndex : Nat)
    (hwords : claim.wordClaims.isEmpty = true) :
    replayWordAt claim wordIndex = emptyNodeWordClaim wordIndex := by
  rw [replayWordAt, Array.isEmpty_iff.mp hwords]
  rfl

private theorem packedRejectedWord_empty (claim : NodeClaim) (centre : Vertex)
    (remaining : List Vertex) (hmask : claim.rejectedRows = 0)
    (hwords : claim.wordClaims.isEmpty = true) (wordIndex : Nat) :
    packedRejectedWord claim centre remaining wordIndex = true := by
  rw [packedRejectedWord, hmask, UInt64.toNat_zero, packedRowIndices_zero,
    replayWordAt_empty claim wordIndex hwords]
  rfl

private theorem packedActiveWord_empty
    (claims : BranchClaims) (identifier : Nat) (claim : NodeClaim) (centre : Vertex)
    (remaining : List Vertex) (pairState : PairState) (hmask : claim.activeRows = 0)
    (hwords : claim.wordClaims.isEmpty = true) (wordIndex : Nat) :
    packedActiveWord claims identifier claim centre remaining pairState wordIndex = true := by
  rw [packedActiveWord, hmask, UInt64.toNat_zero, packedRowIndices_zero,
    replayWordAt_empty claim wordIndex hwords]
  rfl

private def packedPruning (claim : NodeClaim) (centre : Vertex) (remaining : List Vertex) : Bool :=
  match groupedLookup conflictCoverGroups claim.conflictCoverId with
  | none => false
  | some cover =>
      let incompatible := cover.incompatibleRows.toNat
      let inactive := claim.rejectedRows.toNat ||| incompatible
      let legalRows : UInt64 := 34359738367
      bif cover.centre != centre.val ||
          (cover.requiredPairs.toNat &&& claim.pairTwice.toNat) != cover.requiredPairs.toNat ||
          (claim.patternRows.toNat &&& claim.activeRows.toNat) != claim.patternRows.toNat ||
          (claim.rejectedRows.toNat &&& incompatible) != 0 ||
          (claim.activeRows.toNat &&& inactive) != 0 ||
          (claim.activeRows.toNat ||| inactive) != legalRows.toNat then false
      else
        packedWords claim.rejectedRows claim.wordClaims (packedRejectedWord claim centre remaining)

private theorem packedPruning_eq (claim : NodeClaim) (centre : Vertex) (remaining : List Vertex) :
    packedPruning claim centre remaining = replayPruning claim centre remaining := by
  unfold packedPruning replayPruning
  cases groupedLookup conflictCoverGroups claim.conflictCoverId with
  | none => rfl
  | some cover =>
      simp only [← UInt64.toNat_and, ← UInt64.toNat_or, ← UInt64.toNat_zero,
        packedBNe_eq, Bool.cond_eq_ite]
      rw [packedWords_eq _ _ _ (packedRejectedWord_empty claim centre remaining)]
      congr 2
      funext wordIndex
      simp only [packedRejectedWord, packedRowIndices_eq]

private def packedNode (claims : BranchClaims) (identifier : Nat) : Bool :=
  if identifier < claims.nodeCount then
    let claim := replayNodeAt claims identifier
    if claim.depth < searchCentres.length then
      let centre := searchCentres.getD claim.depth 0
      let remaining := searchCentres.drop (claim.depth + 1)
      let pairState : PairState := ⟨claim.pairOnce, claim.pairTwice⟩
      packedPruning claim centre remaining &&
        packedWords claim.activeRows claim.wordClaims
          (packedActiveWord claims identifier claim centre remaining pairState)
    else false
  else false

private theorem packedNode_eq (claims : BranchClaims) (identifier : Nat) :
    packedNode claims identifier = replayNode claims identifier := by
  simp only [packedNode, replayNode, packedPruning_eq]
  congr 2
  rw [packedWords_eq _ _ _ (packedActiveWord_empty claims identifier _ _ _ _), packedActiveWord_eq]

private def packedChunk (claims : BranchClaims) (start count : Nat) : Bool :=
  (List.range count).all fun offset => packedNode claims (start + offset)

/-- Decidability of the chunk check via natural-number bit operations. The fact modules install
this instance locally and use `import all` for kernel reduction of the private definitions. -/
@[instance_reducible] public def nodeChunkPackedReplayDecidable (claims : BranchClaims)
    (start count : Nat) : Decidable (nodeClaimChunkValidB claims start count = true) :=
  decidable_of_iff (packedChunk claims start count = true) (by
    have h : packedChunk claims start count = replayChunk claims start count := by
      simp only [packedChunk, replayChunk, packedNode_eq]
    rw [h, replayChunk_eq])

end Erdos97Octagon.RawIncidence.StaticDirectCoverage
