/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.BrillNoetherGraphs.Utilities.Subdivision.ClosedRowProof.Tree

/-! Replay the common unit-weight receipts by comparing their coefficients directly. -/

@[expose] public section

namespace Utilities.Subdivision.ClosedRowProof

open Certificate.AffineCover (allFinFold allFinFold_eq)

/-- Compare aligned coefficients, treating an omitted suffix as zero. -/
noncomputable def formEqualDirect : Form → Form → Bool
  | [], right => right.all fun value => Int.beq' value 0
  | left, [] => left.all fun value => Int.beq' value 0
  | left :: leftRest, right :: rightRest =>
      Int.beq' left right && formEqualDirect leftRest rightRest

private theorem formEqualDirect_eq (left right : Form) :
    formEqualDirect left right = formEq left right := by
  induction left generalizing right with
  | nil =>
    have same : ((fun value : ℤ => value == 0) ∘ Neg.neg) = (fun value : ℤ => value == 0) := by
      funext value
      exact Bool.eq_iff_iff.mpr (by simp only [Function.comp_apply, beq_iff_eq, neg_eq_zero])
    simp [formEqualDirect, formEq, subForm, addForm, smulForm, List.all_map, Int.beq'_eq_beq, same]
  | cons left rest ih =>
    cases right with
    | nil => simp [formEqualDirect, formEq, subForm, smulForm, addForm, Int.beq'_eq_beq]
    | cons right rest' =>
      simp only [formEqualDirect, formEq, subForm, smulForm, List.map_cons, addForm, List.all_cons,
        Int.beq'_eq_beq, neg_one_mul]
      rw [← sub_eq_add_neg]
      have same : (left == right) = (left - right == 0) := by
        exact Bool.eq_iff_iff.mpr (by simp only [beq_iff_eq, sub_eq_zero])
      have tail : formEq rest rest' =
          (addForm rest (rest'.map (fun value => -value))).all (fun value => value == 0) := by
        simp only [formEq, subForm, smulForm, neg_one_mul]
      rw [same, ih, tail]

private theorem smulForm_one (form : Form) : smulForm 1 form = form := by
  simp [smulForm]

private theorem addForm_nil (form : Form) : addForm form [] = form := by
  cases form <;> rfl

/-- Compare the selected row directly for a single unit coefficient. -/
noncomputable def Cert.checkDirect (certificate : Cert) (context : Context)
    (goal : Form) : Bool :=
  match certificate with
  | ⟨1, [(index, 1)], [], slack⟩ =>
    decide (0 ≤ slack) && formEqualDirect goal (addForm [slack] (context.ge.getD index []))
  | _ => certificate.check context goal

private theorem Cert.checkDirect_eq (certificate : Cert) (context : Context) (goal : Form) :
    certificate.checkDirect context goal = certificate.check context goal := by
  unfold checkDirect
  split
  next index slack =>
    simp [check, combination, combineRows, smulForm_one, addForm_nil,
      formEqualDirect_eq]
  next => rfl

/-- Check the leaf data after verifying looplessness and connectivity once for the core. -/
noncomputable def Witness.leafChecksDirect {vertices edges : ℕ} (witness : Witness)
    (dimension : ℕ) (core : Certificate.ExplicitPotential.Core vertices edges)
    (context : Context) (degree : ℤ) : Bool :=
  witness.chips.isEmpty &&
  (allFinFold fun anchor : Fin vertices => allFinFold fun edge : Fin edges =>
    decide ((witness.blockList anchor.val edge.val).length = 1)) &&
  (allFinFold fun anchor : Fin vertices => allFinFold fun edge : Fin edges =>
    formEqualDirect (witness.block anchor.val edge.val).endForm (coordForm edge.val)) &&
  (allFinFold fun anchor : Fin vertices => allFinFold fun edge : Fin edges =>
    formEqualDirect (witness.block anchor.val edge.val).rise
      (subForm (witness.pot anchor.val (core.head edge).val)
        (witness.pot anchor.val (core.tail edge).val))) &&
  (allFinFold fun anchor : Fin vertices => allFinFold fun edge : Fin edges =>
    ((witness.plan anchor.val).loCert.getD edge.val Cert.dflt).checkDirect context
      (subForm (witness.block anchor.val edge.val).rise
        (smulForm (witness.block anchor.val edge.val).lo (coordForm edge.val)))) &&
  (allFinFold fun anchor : Fin vertices => allFinFold fun edge : Fin edges =>
    ((witness.plan anchor.val).hiCert.getD edge.val Cert.dflt).checkDirect context
      (subForm (smulForm (witness.block anchor.val edge.val).hi (coordForm edge.val))
        (witness.block anchor.val edge.val).rise)) &&
  (allFinFold fun edge : Fin edges =>
    (witness.slotCert.getD edge.val Cert.dflt).checkDirect context (coordForm edge.val)) &&
  (allFinFold fun anchor : Fin vertices => allFinFold fun edge : Fin edges =>
    decide ((witness.block anchor.val edge.val).lo ≤ (witness.block anchor.val edge.val).hi)) &&
  (allFinFold fun anchor : Fin vertices => allFinFold fun vertex : Fin vertices =>
    decide (0 ≤ (leafCertificate dimension core witness).targetCoefficient anchor vertex +
      (leafCertificate dimension core witness).lowerEndpointContribution anchor vertex)) &&
  decide ((∑ vertex : Fin vertices, witness.divisorCore.getD vertex.val 0) = degree)

private theorem Witness.leafChecksDirect_eq {vertices edges : ℕ} (witness : Witness)
    (dimension : ℕ) (core : Certificate.ExplicitPotential.Core vertices edges)
    (context : Context) (degree : ℤ)
    (loopless : Certificate.ExplicitPotential.allFin
      (fun edge : Fin edges => decide (core.tail edge ≠ core.head edge)) = true)
    (connected : core.connectedCheck = true) :
    witness.leafChecksDirect dimension core context degree =
      witness.leafChecks dimension core context degree := by
  simp only [leafChecksDirect, leafChecks, loopless, connected, Bool.true_and, allFinFold_eq,
    formEqualDirect_eq, Cert.checkDirect_eq]
  rfl

/-- Check entries using direct comparison for unit-weight receipts. -/
noncomputable def entryChecksDirect (context : Context) : List Form → List Cert → Bool
  | [], _ => true
  | form :: forms, receipts =>
    (receipts.headD Cert.dflt).checkDirect context form &&
      entryChecksDirect context forms receipts.tail

private theorem entryChecksDirect_eq (context : Context) (forms : List Form)
    (receipts : List Cert) :
    entryChecksDirect context forms receipts = entryChecks context forms receipts := by
  induction forms generalizing receipts with
  | nil => rfl
  | cons form forms ih => simp only [entryChecksDirect, entryChecks, Cert.checkDirect_eq, ih]

/-- Replay a proof tree whose core has already passed the loop and connectivity checks. -/
noncomputable def PTree.checksInDirect {vertices edges : ℕ} (dimension : ℕ)
    (core : Certificate.ExplicitPotential.Core vertices edges) (degree : ℤ)
    (entries : List (List Form)) (context : Context) : PTree → Bool
  | .leaf witness => witness.leafChecksDirect dimension core context degree
  | .richLeaf witness => witness.richLeafChecks dimension core context degree
  | .split form nonnegative negative =>
    checksInDirect dimension core degree entries (context.pushGe form) nonnegative &&
      checksInDirect dimension core degree entries (context.pushGe (negForm form)) negative
  | .auto data tree =>
    if positive : 0 < edges then
      decide (dimension = edges) && data.checks core &&
        checksInDirect dimension core degree entries (data.pullbackContext positive context) tree
    else false
  | .cutvertex data => data.checks core degree
  | .use index receipts =>
    match lookupEntry entries index with
    | none => false
    | some forms => entryChecksDirect context forms receipts
  | .absurd receipt => receipt.checkDirect context falseForm

/-- For a checked core, direct replay recovers the original proof-tree check. -/
theorem PTree.checksInDirect_eq {vertices edges : ℕ} (dimension : ℕ)
    (core : Certificate.ExplicitPotential.Core vertices edges) (degree : ℤ)
    (loopless : Certificate.ExplicitPotential.allFin
      (fun edge : Fin edges => decide (core.tail edge ≠ core.head edge)) = true)
    (connected : core.connectedCheck = true) (entries : List (List Form)) (context : Context)
    (tree : PTree) :
    checksInDirect dimension core degree entries context tree =
      checksIn dimension core degree entries context tree := by
  induction tree generalizing context with
  | leaf witness =>
    exact witness.leafChecksDirect_eq dimension core context degree loopless connected
  | richLeaf => rfl
  | split form nonnegative negative ihNonnegative ihNegative =>
    simp only [checksInDirect, checksIn, ihNonnegative, ihNegative]
  | auto data tree ih => simp only [checksInDirect, checksIn, ih]
  | cutvertex => rfl
  | use index receipts =>
    cases found : lookupEntry entries index with
    | none => simp only [checksInDirect, checksIn, found]
    | some forms => simpa only [checksInDirect, checksIn, found] using
        entryChecksDirect_eq context forms receipts
  | absurd => exact Cert.checkDirect_eq _ _ _

/-- Decide the existing checker through direct replay after verifying the core. -/
@[instance_reducible]
noncomputable def PTree.decidableChecksInDirect {vertices edges : ℕ}
    (tree : PTree) (dimension : ℕ) (core : Certificate.ExplicitPotential.Core vertices edges)
    (degree : ℤ)
    (loopless : Certificate.ExplicitPotential.allFin
      (fun edge : Fin edges => decide (core.tail edge ≠ core.head edge)) = true)
    (connected : core.connectedCheck = true) (entries : List (List Form)) (context : Context) :
    Decidable (tree.checksIn dimension core degree entries context = true) :=
  @decidable_of_iff _ (tree.checksInDirect dimension core degree entries context = true)
    (by rw [checksInDirect_eq dimension core degree loopless connected]) inferInstance

end Utilities.Subdivision.ClosedRowProof
