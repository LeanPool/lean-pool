/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module

public import LeanPool.ErdosNesetril.Certificate.ReplayListGluing

/-! When two flags are glued, adding active cross edges preserves the marks,
leaf counts and connectivity. Check those conditions on the base graph once. -/

@[expose] public section

namespace EN.Certificate

private theorem encodeMaskFast_adj {n : Fin 6}
    (a : Fin (n.val + 2) → Fin (n.val + 2) → Bool)
    (hs : ∀ i j, a i j = a j i) (hl : ∀ i, a i i = false) (i j : Fin (n.val + 2)) :
    maskAdj (encodeMaskFast n a) i j = a i j := by
  simpa only [maskAdj, LabelledPattern.adjacent, encodeMaskFast_eq] using
    Stability.encodeMask_correct a hs hl i j

private theorem graphFromMask_adj {n : Fin 6} (m : ActiveMask n) (i j : Fin (n.val + 2)) :
    (graphFromMask (n.val + 2) m.val).Adj i j ↔ maskAdj m i j = true := by
  simp [graphFromMask, maskAdj, LabelledPattern.adjacent, bne_iff_ne]

/-- The base adjacency serves every choice of cross edges. Fall back to the
literal recipe when the base label fails a check. -/
def sharedFiniteLabels {A C : Type*} [Fintype A]
    (e : A ≃ Fin (Fintype.card A)) (base : A → A → Bool) (adj : C → A → A → Bool)
    (p q : A × A) (leaves : A → ℕ) (crosses : List C) : Option (List (Fin 6 × ReplayLabel)) :=
  if fits : 2 ≤ Fintype.card A ∧ Fintype.card A ≤ 7 then
    let n : Fin 6 := ⟨Fintype.card A - 2, by omega⟩
    have hn : Fintype.card A = n.val + 2 := by dsimp [n]; omega
    let en := e.trans (finCongr hn)
    let mask (a : A → A → Bool) := encodeMaskFast n (fun i j => a (en.symm i) (en.symm j))
    let ps := Prod.map en en p
    let qs := Prod.map en en q
    let l (i : Fin (n.val + 2)) := leaves (en.symm i)
    let m := mask base
    if n.val + 2 + (List.ofFn l).sum ≤ 7 ∧ (graphFromMask (n.val + 2) m.val).Connected ∧
        maskAdj m ps.1 ps.2 = true ∧ maskAdj m qs.1 qs.2 = true then
      let ls := Array.ofFn l
      some (crosses.map fun c => (n, ⟨(mask (adj c)).val, (ps.1.val, ps.2.val),
        (qs.1.val, qs.2.val), ls⟩))
    else crosses.mapM fun c => listFiniteLabel e (adj c) p q leaves
  else crosses.mapM fun c => listFiniteLabel e (adj c) p q leaves

theorem sharedFiniteLabels_eq {A C : Type*} [Fintype A]
    (e : A ≃ Fin (Fintype.card A)) (base : A → A → Bool) (adj : C → A → A → Bool)
    (p q : A × A) (leaves : A → ℕ) (crosses : List C)
    (hbs : ∀ i j, base i j = base j i) (hbl : ∀ i, base i i = false)
    (hs : ∀ c i j, adj c i j = adj c j i) (hl : ∀ c i, adj c i i = false)
    (hm : ∀ c i j, base i j = true → adj c i j = true) :
    sharedFiniteLabels e base adj p q leaves crosses =
      crosses.mapM fun c => listFiniteLabel e (adj c) p q leaves := by
  unfold sharedFiniteLabels
  split <;> rename_i hf
  · dsimp only
    split <;> rename_i hb
    · let n : Fin 6 := ⟨Fintype.card A - 2, by omega⟩
      have hn : Fintype.card A = n.val + 2 := by dsimp [n]; omega
      let en := e.trans (finCongr hn)
      let m (a : A → A → Bool) := encodeMaskFast n (fun i j => a (en.symm i) (en.symm j))
      have hmono (c) (i j : Fin (n.val + 2)) : maskAdj (m base) i j = true →
          maskAdj (m (adj c)) i j = true := by
        rw [encodeMaskFast_adj _ (fun i j => hbs _ _) (fun i => hbl _),
          encodeMaskFast_adj _ (fun i j => hs c _ _) (fun i => hl c _)]
        exact hm c _ _
      have hconn (c) : (graphFromMask (n.val + 2) (m (adj c)).val).Connected := by
        apply SimpleGraph.Connected.mono _ hb.2.1
        intro i j hij
        exact (graphFromMask_adj (m (adj c)) i j).mpr
          (hmono c i j ((graphFromMask_adj (m base) i j).mp hij))
      have he (c) : listFiniteLabel e (adj c) p q leaves = some
          (n, ⟨(m (adj c)).val, ((en p.1).val, (en p.2).val),
            ((en q.1).val, (en q.2).val), Array.ofFn fun i => leaves (en.symm i)⟩) := by
        unfold listFiniteLabel
        rw [dite_eq_left hf]
        exact ite_eq_left ⟨hb.1, hconn c, hmono c _ _ hb.2.2.1, hmono c _ _ hb.2.2.2⟩
      simp only [he]
      exact (List.mapM_pure (m := Option)).symm
    · rfl
  · rfl

namespace RootedFlag

variable {r x y : ℕ} {σ : SimpleGraph (Fin r)} [DecidableRel σ.Adj] {status : Fin r → Bool}

/-- Generate the labelled inputs once for the shared gluing data. -/
def sharedGluingInputs (F : RootedFlag σ status (Fin x)) (G : RootedFlag σ status (Fin y)) :
    Option (List (Fin 6 × ReplayLabel)) :=
  if (statusForest σ status).IsTree then
    let er := activeNumbering status
    let ex := activeNumbering F.active
    let ey := activeNumbering G.active
    let ep := (Equiv.prodCongr ex ey).trans finProdFinEquiv
    let crosses := (signatureList (Fintype.card (ActivePositions F.active) *
      Fintype.card (ActivePositions G.active))).map (fun s a b => s (ep (a, b)))
    sharedFiniteLabels (numberSum er (numberSum ex ey))
      (glueAdj F.listActiveFlag G.listActiveFlag (fun _ _ => false))
      (glueAdj F.listActiveFlag G.listActiveFlag)
      (Prod.map leftIn leftIn F.mark) (Prod.map rightIn rightIn G.mark)
      (glueLeaves (listSharedLeaves (σ := σ)) F.listActiveFlag G.listActiveFlag) crosses
  else some []

theorem sharedGluingInputs_eq (F : RootedFlag σ status (Fin x)) (G : RootedFlag σ status (Fin y)) :
    F.sharedGluingInputs G = F.listGluingInputs G := by
  unfold sharedGluingInputs listGluingInputs
  split
  · simp only [listActiveFlag_eq]
    apply sharedFiniteLabels_eq
    · exact glueAdj_symm F G _
    · exact glueAdj_loopless F G _
    · exact glueAdj_symm F G
    · exact glueAdj_loopless F G
    · rintro c (a | (b | d)) (a' | (b' | d')) <;> simp only [glueAdj, Bool.false_eq_true,
      false_implies, imp_self]
  · rfl

end RootedFlag

/-- Check a gluing cell using the shared inputs and the stored relabeling witnesses. -/
def sharedGluingCellOK (block : CertificateBlock) (root : TypeKey)
    (targets : Array PatternKey) (i j : Fin block.flags.size)
    (hi : (decodeFlag root block.flags[i.val]).isSome)
    (hj : (decodeFlag root block.flags[j.val]).isSome)
    (witnesses : List (ℕ × ReplayPermutation)) (keys : List PatternKey) : Bool :=
  ((preparedFlag root block.flags[i.val] hi).sharedGluingInputs
    (preparedFlag root block.flags[j.val] hj)).any fun inputs =>
      decide (replayGluingWithWitnesses targets inputs witnesses = some keys)

theorem sharedGluingCellOK_eq (block : CertificateBlock) (root : TypeKey)
    (targets : Array PatternKey) (i j : Fin block.flags.size)
    (hi : (decodeFlag root block.flags[i.val]).isSome)
    (hj : (decodeFlag root block.flags[j.val]).isSome)
    (witnesses : List (ℕ × ReplayPermutation)) (keys : List PatternKey) :
    sharedGluingCellOK block root targets i j hi hj witnesses keys =
      replayGluingCellOK block root targets i j witnesses keys := by
  rw [← listGluingCellOK_eq _ _ _ _ _ hi hj]
  simp only [sharedGluingCellOK, listGluingCellOK, RootedFlag.sharedGluingInputs_eq]

end EN.Certificate
