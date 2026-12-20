/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module

public import LeanPool.ErdosNesetril.Certificate.GluingRecipes
public import LeanPool.ErdosNesetril.Certificate.SquareMatrix

/-! Interpret a block's contracted gluing coefficients by a positive
semidefinite matrix of weighted flag densities. -/

@[expose] public section

namespace EN.Certificate

open scoped BigOperators

/-- The dependent family assigning a rooted flag to each valid flag index in a block. -/
abbrev Family (block : CertificateBlock) (root : TypeKey) :=
  (i : Fin block.flags.size) →
    RootedFlag root.graph root.status (Fin (block.flags[i.val]).extensionSize)

/-- Decode and cache one flag of the specified extension size, when its graph data is valid. -/
def cachedFlag (root : TypeKey) (extensionSize : ℕ)
    (entry : Σ n : ℕ, Option (RootedFlag root.graph root.status (Fin n))) :
    Option (RootedFlag root.graph root.status (Fin extensionSize)) :=
  if h : entry.1 = extensionSize then h ▸ entry.2 else none

/-- Decode the flag family used by the certificate block. -/
def prepareFlags (block : CertificateBlock) (root : TypeKey) :
    Option (Family block root) :=
  let decoded := block.flags.map fun f =>
    (⟨f.extensionSize, decodeFlag root f⟩ :
      Σ n : ℕ, Option (RootedFlag root.graph root.status (Fin n)))
  let lookup (i : Fin block.flags.size) :=
    cachedFlag root (block.flags[i.val]).extensionSize
      (decoded[i.val]'(by simp [decoded]))
  if h : ∀ i, (lookup i).isSome then
    some (fun i => (lookup i).get (h i))
  else none

/-- The sparse coefficient contribution of one pair of prepared flags. -/
def blockEntry (caches : ∀ n : Fin 6, MaskCache n)
    (block : CertificateBlock) (root : TypeKey) (flags : Family block root)
    (p : (ℕ × ℕ) × ℚ) : Option (ℚ × CoefficientTable) := do
  if p.2 = 0 then return (0, ∅)
  if h : p.1.1 < block.flags.size ∧ p.1.2 < block.flags.size then
    let table ← (flags ⟨p.1.1, h.1⟩).checkedGluingTree caches (flags ⟨p.1.2, h.2⟩)
    return (p.2, table)
  else return (p.2, ∅)

/-- Order two matrix indices with the smaller coordinate first. -/
def upperPair (p : ℕ × ℕ) : ℕ × ℕ :=
  if p.1 ≤ p.2 then p else (p.2, p.1)

/-- Group the terms by their upper-triangular matrix coordinates. -/
def upperTerms (m : SquareTable) : List ((ℕ × ℕ) × ℚ) :=
  m.toList.map fun (p, q) => (upperPair p, q)

/-- Collect the symmetric matrix entries under upper-triangular indexing. -/
def upperSquareTable (m : SquareTable) : SquareTable :=
  (upperTerms m).foldl addSparseTerm ∅

/-- Assemble the rational contraction of the computed gluing rows. -/
def checkedBlock (caches : ∀ n : Fin 6, MaskCache n) (block : CertificateBlock) :
    Option CoefficientTable := do
  if !block.squares.all (fun sq => decide (0 ≤ sq.weight)) then none
  else
    let first ← block.flags[0]?
    let root := flagType block.rootSize first
    if root.size = 0 then none
    else
      let flags ← prepareFlags block root
      if (statusForest root.graph root.status).IsTree then
        let terms ← (upperSquareTable (squareTable block)).toList.mapM (blockEntry caches block
          root flags)
        return terms.foldl (fun out (q, n) => addScaledTable out q n) ∅
      else return ∅

/-- Read a matrix entry at natural indices, using zero outside its bounds. -/
noncomputable def naturalEntry {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (p : ℕ × ℕ) : ℝ :=
  if h : p.1 < n ∧ p.2 < n then M ⟨p.1, h.1⟩ ⟨p.2, h.2⟩ else 0

private theorem sum_selector {n : ℕ} (p : ℕ × ℕ) (c : ℝ) (M : Matrix (Fin n) (Fin n) ℝ) :
    (∑ ij : Fin n × Fin n,
      (if p = (ij.1.val, ij.2.val) then c else 0) * M ij.1 ij.2) =
      c * naturalEntry M p := by
  by_cases hp : p.1 < n ∧ p.2 < n
  · let ij : Fin n × Fin n := (⟨p.1, hp.1⟩, ⟨p.2, hp.2⟩)
    have he (x : Fin n × Fin n) : p = (x.1.val, x.2.val) ↔ ij = x := by
      constructor
      · intro h
        exact Prod.ext (Fin.ext (congrArg Prod.fst h)) (Fin.ext (congrArg Prod.snd h))
      · rintro rfl
        rfl
    rw [naturalEntry, dite_eq_left hp]
    simp only [he, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rfl
  · have he (x : Fin n × Fin n) : ¬p = (x.1.val, x.2.val) := by
      rintro rfl
      exact hp ⟨x.1.isLt, x.2.isLt⟩
    simp [naturalEntry, hp, he]

private theorem contract_terms {n : ℕ} (l : List ((ℕ × ℕ) × ℚ))
    (M : Matrix (Fin n) (Fin n) ℝ) :
    (∑ ij : Fin n × Fin n,
      ((sparseCoefficient (ij.1.val, ij.2.val) l : ℚ) : ℝ) * M ij.1 ij.2) =
      (l.map fun (p, c) => (c : ℝ) * naturalEntry M p).sum := by
  induction l with
  | nil => simp [sparseCoefficient]
  | cons x xs ih =>
    obtain ⟨p, c⟩ := x
    have he (ij : Fin n × Fin n) :
        ((sparseCoefficient (ij.1.val, ij.2.val) ((p, c) :: xs) : ℚ) : ℝ) =
          (if p = (ij.1.val, ij.2.val) then (c : ℝ) else 0) +
            ((sparseCoefficient (ij.1.val, ij.2.val) xs : ℚ) : ℝ) := by
      simp only [sparseCoefficient, List.map_cons, List.sum_cons, Rat.cast_add]
      split_ifs <;> simp
    simp only [he, add_mul, Finset.sum_add_distrib, sum_selector, ih, List.map_cons, List.sum_cons]

private theorem contract_table {n : ℕ} (Q : SquareTable) (M : Matrix (Fin n) (Fin n) ℝ) :
    ((Q.toList.map fun (p, c) => (c : ℝ) * naturalEntry M p).sum) =
    ∑ i : Fin n, ∑ j : Fin n, (Q.getD (i.val, j.val) 0 : ℝ) * M i j := by
  rw [← contract_terms Q.toList, Fintype.sum_prod_type]
  simp only [sparseCoefficient_toList]

private theorem naturalEntry_upper {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (hM : M.IsHermitian) (p : ℕ × ℕ) :
    naturalEntry M (upperPair p) = naturalEntry M p := by
  unfold upperPair
  split
  · rfl
  · by_cases hp : p.1 < n ∧ p.2 < n
    · have hp' : p.2 < n ∧ p.1 < n := hp.symm
      simp only [naturalEntry]
      rw [dite_eq_left hp', dite_eq_left hp]
      simpa only [star_trivial] using hM.apply ⟨p.1, hp.1⟩ ⟨p.2, hp.2⟩
    · have hp' : ¬(p.2 < n ∧ p.1 < n) := fun h => hp h.symm
      simp only [naturalEntry, dite_eq_right hp', dite_eq_right hp]

private theorem contract_upper {n : ℕ} (Q : SquareTable) (M : Matrix (Fin n) (Fin n) ℝ)
    (hM : M.IsHermitian) :
    (((upperSquareTable Q).toList.map fun (p, q) => (q : ℝ) * naturalEntry M p).sum) =
      ∑ i : Fin n, ∑ j : Fin n, (Q.getD (i.val, j.val) 0 : ℝ) * M i j := by
  rw [contract_table (upperSquareTable Q) M, ← contract_table Q M]
  simp only [upperSquareTable, getD_sparseSum]
  rw [← Fintype.sum_prod_type (fun ij : Fin n × Fin n =>
    ((sparseCoefficient (ij.1.val, ij.2.val) (upperTerms Q) : ℚ) : ℝ) * M ij.1 ij.2)]
  rw [contract_terms]
  unfold upperTerms
  rw [List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro p _
  obtain ⟨p, q⟩ := p
  change (q : ℝ) * naturalEntry M (upperPair p) = (q : ℝ) * naturalEntry M p
  rw [naturalEntry_upper M hM]

variable {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
  (w : Edge H → ℝ) (D : ℕ)

/-- The real matrix of rooted flag gluing values for this block. -/
noncomputable def matrix (block : CertificateBlock) (root : TypeKey)
    (flags : Family block root) : Matrix (Fin block.flags.size) (Fin block.flags.size) ℝ :=
  Matrix.of fun i j => RootedFlag.labelledGluingDensity H w D (flags i) (flags j)

omit [DecidableEq V] in
private theorem blockEntry_value (block : CertificateBlock) (root : TypeKey) [Nonempty (Fin
    root.size)]
    (flags : Family block root) (htree : (statusForest root.graph root.status).IsTree)
    (p : (ℕ × ℕ) × ℚ) (q : ℚ × CoefficientTable)
    (he : blockEntry allMaskCaches block root flags p = some q) :
    (q.1 : ℝ) * evaluate q.2 (fun K => tK K H w D) =
      (p.2 : ℝ) * naturalEntry (matrix H w D block root flags) p.1 := by
  unfold blockEntry at he
  split at he
  next hp =>
    have hq : (0, ∅) = q := Option.some.inj he
    rw [← hq, hp]
    simp
  next hp =>
    split at he
    next h =>
      cases hn : (flags ⟨p.1.1, h.1⟩).checkedGluingTree allMaskCaches (flags ⟨p.1.2, h.2⟩) with
      | none => simp [hn] at he
      | some g =>
        rw [hn] at he
        have hq : (p.2, g) = q := Option.some.inj he
        rw [← hq]
        unfold evaluate coefficient
        rw [RootedFlag.checkedGluingTree_eq _ _ _ htree] at hn
        rw [RootedFlag.checkedGluing_density H w D _ _ _ hn]
        simp [naturalEntry, h, matrix]
    next h =>
      have hq : (p.2, ∅) = q := Option.some.inj he
      rw [← hq]
      simp [naturalEntry, h]

omit [DecidableEq V] in
/-- Contracting the computed coefficients of a valid block is nonnegative
on the host graph's density vector. -/
theorem checkedBlock_nonneg (block : CertificateBlock) (table : CoefficientTable)
    (hb : checkedBlock allMaskCaches block = some table)
    (hD : 0 < D) (hmax : H.maxDegree ≤ D) (hw : w ≠ 0) :
    0 ≤ evaluate table (fun K => tK K H w D) := by
  unfold checkedBlock at hb
  split at hb <;> try contradiction
  next hweights =>
    cases hf : block.flags[0]? with
    | none => simp [hf] at hb
    | some first =>
      rw [hf] at hb
      let root := flagType block.rootSize first
      change (if root.size = 0 then none else _) = some table at hb
      split at hb <;> try contradiction
      next hr =>
        have hpos : 0 < root.size := Nat.pos_of_ne_zero hr
        let _ : Nonempty (Fin root.size) := ⟨⟨0, hpos⟩⟩
        change (do
          let flags ← prepareFlags block root
          if (statusForest root.graph root.status).IsTree then
            let terms ← (upperSquareTable (squareTable block)).toList.mapM (blockEntry
              allMaskCaches block root flags)
            return terms.foldl (fun out (q, n) => addScaledTable out q n) ∅
          else return ∅) = some table at hb
        cases hflags : prepareFlags block root with
        | none => simp [hflags] at hb
        | some flags =>
          rw [hflags] at hb
          change (if (statusForest root.graph root.status).IsTree then (do
            let terms ← (upperSquareTable (squareTable block)).toList.mapM (blockEntry
              allMaskCaches block root flags)
            return terms.foldl (fun out (q, n) => addScaledTable out q n) ∅) else some ∅) = some
              table at hb
          split at hb
          next htree =>
            cases ht : (upperSquareTable (squareTable block)).toList.mapM (blockEntry
              allMaskCaches block root flags) with
            | none => simp [ht] at hb
            | some terms =>
              rw [ht] at hb
              have he := Option.some.inj hb
              rw [← he, evaluate_foldScaled, evaluate_empty, zero_add]
              let M := matrix H w D block root flags
              have hm : M.PosSemidef :=
                RootedFlag.densityMatrix_posSemidef _ H w D flags hD hmax hw
              have hs := RootedFlag.mapM_witness _ _ _ ht
              have hvalues := RootedFlag.sum_forall₂ (fun p : (ℕ × ℕ) × ℚ => (p.2 : ℝ) *
                naturalEntry M p.1)
                (fun q : ℚ × CoefficientTable => (q.1 : ℝ) * evaluate q.2 (fun K => tK K H w D))
                _ _ (hs.imp fun p q hp => (blockEntry_value H w D block root flags htree p q
                  hp).symm)
              rw [← hvalues, contract_upper _ _ hm.isHermitian]
              apply squareTable_nonneg block M hm
              intro s hs
              have ha : block.squares.toList.all (fun sq => decide (0 ≤ sq.weight)) = true := by
                simpa using hweights
              exact of_decide_eq_true (List.all_eq_true.mp ha s hs)
          next _ =>
            have he := Option.some.inj hb
            rw [← he, evaluate_empty]

end EN.Certificate
