/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module

public import LeanPool.ErdosNesetril.Certificate.ReplayPreparedFlags

/-! Use list sums for the leaf counts in gluing. The equalities to the
mathematical flag operations permit the numerical checker to reuse them. -/

@[expose] public section

namespace EN.Certificate
namespace RootedFlag

variable {r x y : ℕ} {σ : SimpleGraph (Fin r)} {status : Fin r → Bool}

/-- Compute the active flag and the leaf contributions by finite list sums. -/
def listActiveFlag (F : RootedFlag σ status (Fin x)) :
    ActiveFlag (ActivePositions status) (ActivePositions F.active) where
  adj u v := decide (F.graph.Adj (F.position u) (F.position v))
  mark := F.mark
  leaves v :=
    (List.ofFn fun i : Fin x =>
      if F.active i = false ∧ F.graph.Adj (F.position v) (.inr i) then 1 else 0).sum +
    match v with
    | .inl _ => 0
    | .inr _ =>
      (List.ofFn fun i : Fin r =>
        if status i = false ∧ F.graph.Adj (F.position v) (.inl i) then 1 else 0).sum

theorem listActiveFlag_eq (F : RootedFlag σ status (Fin x)) : listActiveFlag F = F.activeFlag := by
  unfold listActiveFlag activeFlag
  congr 1
  funext v
  cases v <;> simp only [List.sum_ofFn]

variable [DecidableRel σ.Adj]

/-- Count the inactive shared root neighbours of an active root position. -/
def listSharedLeaves (a : ActivePositions status) : ℕ :=
  (List.ofFn fun b : Fin r => if status b = false ∧ σ.Adj a.val b then 1 else 0).sum

theorem listSharedLeaves_eq (a : ActivePositions status) :
    listSharedLeaves (σ := σ) a = sharedLeaves (σ := σ) status a := List.sum_ofFn

end RootedFlag

/-- Serialize a finite labelled pattern when it fits the certificate size and graph tests. -/
def listFiniteLabel {A : Type*} [Fintype A]
    (e : A ≃ Fin (Fintype.card A)) (adj : A → A → Bool) (p q : A × A) (leaves : A → ℕ) :
    Option (Fin 6 × ReplayLabel) := do
  if fits : 2 ≤ Fintype.card A ∧ Fintype.card A ≤ 7 then
    let n : Fin 6 := ⟨Fintype.card A - 2, by omega⟩
    have hn : Fintype.card A = n.val + 2 := by dsimp [n]; omega
    let e := e.trans (finCongr hn)
    let a (i j : Fin (n.val + 2)) := adj (e.symm i) (e.symm j)
    let ps := Prod.map e e p
    let qs := Prod.map e e q
    let l (i : Fin (n.val + 2)) := leaves (e.symm i)
    let m := encodeMaskFast n a
    if n.val + 2 + (List.ofFn l).sum ≤ 7 ∧ (graphFromMask (n.val + 2) m.val).Connected ∧
        maskAdj m ps.1 ps.2 = true ∧ maskAdj m qs.1 qs.2 = true then
      return (n, ⟨m.val, (ps.1.val, ps.2.val), (qs.1.val, qs.2.val), Array.ofFn l⟩)
    else none
  else none

theorem listFiniteLabel_eq {A : Type*} [Fintype A]
    (e : A ≃ Fin (Fintype.card A)) (adj : A → A → Bool) (p q : A × A) (leaves : A → ℕ)
    (symm : ∀ i j, adj i j = adj j i) (loopless : ∀ i, adj i i = false) :
    listFiniteLabel e adj p q leaves =
      (finiteLabel e adj p q leaves symm loopless).map (fun p => (p.1, ReplayLabel.ofLabel
        p.2.data)) := by
  by_cases hfit : 2 ≤ Fintype.card A ∧ Fintype.card A ≤ 7
  · simp only [listFiniteLabel, finiteLabel, dite_eq_left hfit, List.sum_ofFn]
    split
    · simp [ReplayLabel.ofLabel, labelWithLeaves]
    · simp
  · simp [listFiniteLabel, finiteLabel, hfit]

private theorem mapM_option_map {A B C : Type*} (l : List A) (f : A → Option B) (g : B → C) :
    (l.mapM fun a => (f a).map g) = (l.mapM f).map (List.map g) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.mapM_cons, List.mapM_cons]
    cases f a <;> cases hl : l.mapM f <;> simp [hl, ih]

namespace RootedFlag

variable {r x y : ℕ} {σ : SimpleGraph (Fin r)} [DecidableRel σ.Adj] {status : Fin r → Bool}

/-- Compute the gluing labels by list sums and the same enumeration of
active cross edges as the reference gluing recipe. -/
def listGluingInputs (F : RootedFlag σ status (Fin x)) (G : RootedFlag σ status (Fin y)) :
    Option (List (Fin 6 × ReplayLabel)) :=
  if (statusForest σ status).IsTree then
    let er := activeNumbering status
    let ex := activeNumbering F.active
    let ey := activeNumbering G.active
    let ep := (Equiv.prodCongr ex ey).trans finProdFinEquiv
    let crosses := (signatureList (Fintype.card (ActivePositions F.active) *
      Fintype.card (ActivePositions G.active))).map (fun s a b => s (ep (a, b)))
    crosses.mapM fun cross => listFiniteLabel (numberSum er (numberSum ex ey))
      (glueAdj F.listActiveFlag G.listActiveFlag cross)
      (Prod.map leftIn leftIn F.mark) (Prod.map rightIn rightIn G.mark)
      (glueLeaves (listSharedLeaves (σ := σ)) F.listActiveFlag G.listActiveFlag)
  else some []

theorem listGluingInputs_eq (F : RootedFlag σ status (Fin x)) (G : RootedFlag σ status (Fin y)) :
    F.listGluingInputs G = F.replayGluingInputs G := by
  unfold listGluingInputs replayGluingInputs gluingRecipeWithNumbering
  split <;> rename_i h
  · simp only [listActiveFlag_eq]
    have he : listSharedLeaves (σ := σ) = sharedLeaves (σ := σ) status := funext listSharedLeaves_eq
    simp only [he]
    generalize (signatureList _).map _ = crosses
    let e := numberSum (activeNumbering status)
      (numberSum (activeNumbering F.active) (activeNumbering G.active))
    let A := ActivePositions status ⊕ (ActivePositions F.active ⊕ ActivePositions G.active)
    let p : A × A := Prod.map leftIn leftIn F.mark
    let q : A × A := Prod.map rightIn rightIn G.mark
    let l := glueLeaves (sharedLeaves (σ := σ) status) F.activeFlag G.activeFlag
    let f (c : ActivePositions F.active → ActivePositions G.active → Bool) :=
      finiteLabel e (glueAdj F.activeFlag G.activeFlag c) p q l
        (glueAdj_symm F G c) (glueAdj_loopless F G c)
    let out (p : Σ n : Fin 6, CertifiedLabel n) := (p.1, ReplayLabel.ofLabel p.2.data)
    have hpoint (c : ActivePositions F.active → ActivePositions G.active → Bool) :
        listFiniteLabel e (glueAdj F.activeFlag G.activeFlag c) p q l = (f c).map out :=
      listFiniteLabel_eq _ _ _ _ _ (glueAdj_symm F G c) (glueAdj_loopless F G c)
    change (crosses.mapM fun c => listFiniteLabel e (glueAdj F.activeFlag G.activeFlag c) p q l) =
      (do
        let labels ← crosses.mapM f
        return labels.map out)
    simp only [hpoint, mapM_option_map]
    cases crosses.mapM f <;> rfl
  · rfl

end RootedFlag

/-- Check each cell using the separately validated flags and the list
version of the gluing calculation. -/
def listGluingCellOK (block : CertificateBlock) (root : TypeKey)
    (targets : Array PatternKey) (i j : Fin block.flags.size)
    (hi : (decodeFlag root block.flags[i.val]).isSome)
    (hj : (decodeFlag root block.flags[j.val]).isSome)
    (witnesses : List (ℕ × ReplayPermutation)) (keys : List PatternKey) : Bool :=
  ((preparedFlag root block.flags[i.val] hi).listGluingInputs
    (preparedFlag root block.flags[j.val] hj)).any fun inputs =>
      decide (replayGluingWithWitnesses targets inputs witnesses = some keys)

theorem listGluingCellOK_eq (block : CertificateBlock) (root : TypeKey)
    (targets : Array PatternKey) (i j : Fin block.flags.size)
    (hi : (decodeFlag root block.flags[i.val]).isSome)
    (hj : (decodeFlag root block.flags[j.val]).isSome)
    (witnesses : List (ℕ × ReplayPermutation)) (keys : List PatternKey) :
    listGluingCellOK block root targets i j hi hj witnesses keys =
      replayGluingCellOK block root targets i j witnesses keys := by
  rw [← preparedGluingCellOK_eq _ _ _ _ _ hi hj]
  simp only [listGluingCellOK, preparedGluingCellOK, RootedFlag.listGluingInputs_eq]

end EN.Certificate
