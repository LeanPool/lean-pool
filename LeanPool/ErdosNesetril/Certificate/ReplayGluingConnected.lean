/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module

public import LeanPool.ErdosNesetril.Certificate.ReplayGluingProgram

/-! The two induced active graphs give a connected base gluing when the
common type has a tree status forest. This proof can be reused in each cell. -/

@[expose] public section

namespace EN.Certificate

/-- Identify the active positions in a sum with the sum of the active subtypes. -/
def activeSumEquiv {R X : Type*} (r : R → Bool) (x : X → Bool) :
    ActivePositions r ⊕ ActivePositions x ≃ ActivePositions (Sum.elim r x) where
  toFun
    | .inl a => ⟨.inl a.val, a.property⟩
    | .inr b => ⟨.inr b.val, b.property⟩
  invFun
    | ⟨.inl a, h⟩ => .inl ⟨a, h⟩
    | ⟨.inr b, h⟩ => .inr ⟨b, h⟩
  left_inv := by rintro (a | b) <;> rfl
  right_inv := by rintro ⟨(a | b), h⟩ <;> rfl

/-- Identify the active positions of the glued graph with its active flag components. -/
def activeGluingEquiv {R X Y : Type*} (r : R → Bool) (x : X → Bool) (y : Y → Bool) :
    ActivePositions r ⊕ (ActivePositions x ⊕ ActivePositions y) ≃
      ActivePositions (Sum.elim r (Sum.elim x y)) :=
  (Equiv.sumCongr (Equiv.refl _) (activeSumEquiv x y)).trans (activeSumEquiv r _)

namespace RootedFlag

variable {R X Y : Type} [Fintype R] [Fintype X] [Fintype Y] [Nonempty R]
  {σ : SimpleGraph R} [DecidableRel σ.Adj] {r : R → Bool}

/-- The finite graph on the active root and extension components before gluing. -/
def activeBaseGraph (F : RootedFlag σ r X) (G : RootedFlag σ r Y) :
    SimpleGraph (ActivePositions (Sum.elim r (Sum.elim F.active G.active))) :=
  (combineGraphs F.graph G.graph (fun _ _ => False)).induce {u | Sum.elim r (Sum.elim F.active
    G.active) u = true}

omit [Fintype R] [Fintype X] [Fintype Y] [DecidableRel σ.Adj] in
theorem activeBaseGraph_connected [Finite R] [Finite X] [Finite Y]
    (F : RootedFlag σ r X) (G : RootedFlag σ r Y)
    (ht : (statusForest σ r).IsTree) : (F.activeBaseGraph G).Connected := by
  have h := ((admissible_iff_active_cross F G (fun _ _ => false)).mpr ⟨ht, by simp⟩).1
  have he : (fun (_ : X) (_ : Y) => false = true) = (fun _ _ => False) := by
    funext a b
    simp
  rw [he] at h
  exact h

omit [Nonempty R] [DecidableRel σ.Adj] in
theorem activeBaseGraph_adj (F : RootedFlag σ r X) (G : RootedFlag σ r Y)
    (u v : ActivePositions r ⊕ (ActivePositions F.active ⊕ ActivePositions G.active)) :
    (F.activeBaseGraph G).Adj (activeGluingEquiv r F.active G.active u)
        (activeGluingEquiv r F.active G.active v) ↔
      glueAdj F.activeFlag G.activeFlag (fun _ _ => false) u v = true := by
  let left := combine_adj_left F.graph G.graph (fun _ _ => False) (F.rootMatches.trans
    G.rootMatches.symm)
  let right := combine_adj_right F.graph G.graph (fun _ _ => False) (F.rootMatches.trans
    G.rootMatches.symm)
  rcases u with a | (b | c) <;> rcases v with a' | (b' | c')
  · change _ ↔ decide (F.graph.Adj (.inl a.val) (.inl a'.val)) = true
    rw [decide_eq_true_eq]
    exact left (.inl a.val) (.inl a'.val)
  · change _ ↔ decide (F.graph.Adj (.inl a.val) (.inr b'.val)) = true
    rw [decide_eq_true_eq]
    exact left (.inl a.val) (.inr b'.val)
  · change _ ↔ decide (G.graph.Adj (.inl a.val) (.inr c'.val)) = true
    rw [decide_eq_true_eq]
    exact right (.inl a.val) (.inr c'.val)
  · change _ ↔ decide (F.graph.Adj (.inr b.val) (.inl a'.val)) = true
    rw [decide_eq_true_eq]
    exact left (.inr b.val) (.inl a'.val)
  · change _ ↔ decide (F.graph.Adj (.inr b.val) (.inr b'.val)) = true
    rw [decide_eq_true_eq]
    exact left (.inr b.val) (.inr b'.val)
  · change (combineGraphs F.graph G.graph (fun _ _ => False)).Adj (.inr (.inl b.val))
      (.inr (.inr c'.val)) ↔ false = true
    simpa only [Bool.false_eq_true] using
      (combine_adj_cross F.graph G.graph (fun _ _ => False) b.val c'.val)
  · change _ ↔ decide (G.graph.Adj (.inr c.val) (.inl a'.val)) = true
    rw [decide_eq_true_eq]
    exact right (.inr c.val) (.inl a'.val)
  · rw [SimpleGraph.adj_comm]
    change (combineGraphs F.graph G.graph (fun _ _ => False)).Adj (.inr (.inl b'.val))
      (.inr (.inr c.val)) ↔ false = true
    simpa only [Bool.false_eq_true] using
      (combine_adj_cross F.graph G.graph (fun _ _ => False) b'.val c.val)
  · change _ ↔ decide (G.graph.Adj (.inr c.val) (.inr c'.val)) = true
    rw [decide_eq_true_eq]
    exact right (.inr c.val) (.inr c'.val)

/-- Encode the adjacency of the active base graph as a mask. -/
def baseMask (F : RootedFlag σ r X) (G : RootedFlag σ r Y) (n : Fin 6)
    (e : ActivePositions r ⊕ (ActivePositions F.active ⊕ ActivePositions G.active) ≃ Fin (n.val
      + 2)) :
    ActiveMask n :=
  encodeMaskFast n (fun i j => glueAdj F.activeFlag G.activeFlag (fun _ _ => false) (e.symm i)
    (e.symm j))

omit [Nonempty R] [DecidableRel σ.Adj] in
theorem baseMask_adj (F : RootedFlag σ r X) (G : RootedFlag σ r Y) (n : Fin 6)
    (e : ActivePositions r ⊕ (ActivePositions F.active ⊕ ActivePositions G.active) ≃ Fin (n.val
      + 2))
    (i j : Fin (n.val + 2)) : maskAdj (F.baseMask G n e) i j =
      glueAdj F.activeFlag G.activeFlag (fun _ _ => false) (e.symm i) (e.symm j) := by
  simpa only [baseMask, maskAdj, LabelledPattern.adjacent, encodeMaskFast_eq] using
    Stability.encodeMask_correct
      (fun i j => glueAdj F.activeFlag G.activeFlag (fun _ _ => false) (e.symm i) (e.symm j))
      (fun _ _ => glueAdj_symm F G _ _ _) (fun _ => glueAdj_loopless F G _ _) i j

omit [DecidableRel σ.Adj] in
theorem baseMask_connected (F : RootedFlag σ r X) (G : RootedFlag σ r Y) (n : Fin 6)
    (e : ActivePositions r ⊕ (ActivePositions F.active ⊕ ActivePositions G.active) ≃ Fin (n.val
      + 2))
    (ht : (statusForest σ r).IsTree) : (graphFromMask (n.val + 2) (F.baseMask G n
      e).val).Connected := by
  let h := (activeGluingEquiv r F.active G.active).symm.trans e
  let f : F.activeBaseGraph G →g graphFromMask (n.val + 2) (F.baseMask G n e).val := ⟨h, by
    intro u v huv
    have he : (graphFromMask (n.val + 2) (F.baseMask G n e).val).Adj (h u) (h v) ↔
        maskAdj (F.baseMask G n e) (h u) (h v) = true := by
      simp [graphFromMask, maskAdj, LabelledPattern.adjacent, bne_iff_ne]
    apply he.mpr
    rw [baseMask_adj]
    simpa only [h, Equiv.trans_apply, Equiv.symm_apply_apply] using
      (activeBaseGraph_adj F G _ _).mp (by simpa only [Equiv.apply_symm_apply] using huv)⟩
  exact (F.activeBaseGraph_connected G ht).map f h.surjective

omit [Nonempty R] [DecidableRel σ.Adj] in
theorem baseMask_mark_left (F : RootedFlag σ r X) (G : RootedFlag σ r Y) (n : Fin 6)
    (e : ActivePositions r ⊕ (ActivePositions F.active ⊕ ActivePositions G.active) ≃ Fin (n.val
      + 2)) :
    maskAdj (F.baseMask G n e) (e (leftIn F.mark.1)) (e (leftIn F.mark.2)) = true := by
  simp only [baseMask_adj, Equiv.symm_apply_apply]
  have h : F.activeFlag.adj F.mark.1 F.mark.2 = true := decide_eq_true F.markAdjacent
  generalize F.mark.1 = p at *
  generalize F.mark.2 = q at *
  rcases p with a | b <;> rcases q with a' | b' <;> simpa only [leftIn, glueAdj] using h

omit [Nonempty R] [DecidableRel σ.Adj] in
theorem baseMask_mark_right (F : RootedFlag σ r X) (G : RootedFlag σ r Y) (n : Fin 6)
    (e : ActivePositions r ⊕ (ActivePositions F.active ⊕ ActivePositions G.active) ≃ Fin (n.val
      + 2)) :
    maskAdj (F.baseMask G n e) (e (rightIn G.mark.1)) (e (rightIn G.mark.2)) = true := by
  simp only [baseMask_adj, Equiv.symm_apply_apply]
  have h : G.activeFlag.adj G.mark.1 G.mark.2 = true := decide_eq_true G.markAdjacent
  generalize G.mark.1 = p at *
  generalize G.mark.2 = q at *
  rcases p with a | c <;> rcases q with a' | c' <;> simp only [rightIn, glueAdj] <;> try exact h
  rw [agree_active F G]
  exact h

end RootedFlag

/-- In an admissible gluing the base mask and the marks already satisfy
the graph conditions. Check the size before producing the numeric labels. -/
def connectedProgramLabels {A : Type*} [Fintype A] {k : ℕ}
    (e : A ≃ Fin (Fintype.card A)) (cells : A → A → AdjacencyBit k)
    (p q : A × A) (leaves : A → ℕ) (crosses : List (Fin k → Bool)) : Option (List (Fin 6 ×
      ReplayLabel)) :=
  if fits : 2 ≤ Fintype.card A ∧ Fintype.card A ≤ 7 then
    let n : Fin 6 := ⟨Fintype.card A - 2, by omega⟩
    have hn : Fintype.card A = n.val + 2 := by dsimp [n]; omega
    let en := e.trans (finCongr hn)
    let l (i : Fin (n.val + 2)) := leaves (en.symm i)
    if n.val + 2 + (List.ofFn l).sum ≤ 7 then
      let program := adjacencyProgram n (fun i j => cells (en.symm i) (en.symm j))
      let ps := Prod.map en en p
      let qs := Prod.map en en q
      let ls := Array.ofFn l
      some (crosses.map fun sig => (n, ⟨runAdjacencyProgram program sig, (ps.1.val, ps.2.val),
        (qs.1.val, qs.2.val), ls⟩))
    else programFiniteLabels e cells p q leaves crosses
  else programFiniteLabels e cells p q leaves crosses

theorem connectedProgramLabels_eq {A : Type*} [Fintype A] {k : ℕ}
    (e : A ≃ Fin (Fintype.card A)) (cells : A → A → AdjacencyBit k)
    (p q : A × A) (leaves : A → ℕ) (crosses : List (Fin k → Bool))
    (hbase : ∀ (n : Fin 6) (en : A ≃ Fin (n.val + 2)),
      let m := encodeMaskFast n (fun i j => (cells (en.symm i) (en.symm j)).read (fun _ => false))
      (graphFromMask (n.val + 2) m.val).Connected ∧ maskAdj m (en p.1) (en p.2) = true ∧
        maskAdj m (en q.1) (en q.2) = true) :
    connectedProgramLabels e cells p q leaves crosses = programFiniteLabels e cells p q leaves
      crosses := by
  unfold connectedProgramLabels
  split <;> rename_i hf
  · dsimp only
    split <;> rename_i hs
    · let n : Fin 6 := ⟨Fintype.card A - 2, by omega⟩
      have hn : Fintype.card A = n.val + 2 := by dsimp [n]; omega
      have h := hbase n (e.trans (finCongr hn))
      unfold programFiniteLabels
      rw [dite_eq_left hf]
      exact (ite_eq_left ⟨hs, h.1, h.2.1, h.2.2⟩).symm
    · rfl
  · rfl

namespace RootedFlag

variable {r x y : ℕ} {σ : SimpleGraph (Fin r)} [DecidableRel σ.Adj] {status : Fin r → Bool}

/-- Generate gluing labels by checking only tree codes for the active cross edges. -/
def treeProgramGluingInputs (F : RootedFlag σ status (Fin x)) (G : RootedFlag σ status (Fin y)) :
    Option (List (Fin 6 × ReplayLabel)) :=
  let er := activeNumbering status
  let ex := activeNumbering F.active
  let ey := activeNumbering G.active
  let ep := (Equiv.prodCongr ex ey).trans finProdFinEquiv
  connectedProgramLabels (numberSum er (numberSum ex ey))
    (gluingAdjacencyBit F.listActiveFlag G.listActiveFlag ep)
    (Prod.map leftIn leftIn F.mark) (Prod.map rightIn rightIn G.mark)
    (glueLeaves (listSharedLeaves (σ := σ)) F.listActiveFlag G.listActiveFlag)
    (signatureList (Fintype.card (ActivePositions F.active) * Fintype.card (ActivePositions
      G.active)))

theorem treeProgramGluingInputs_eq [Nonempty (Fin r)] (F : RootedFlag σ status (Fin x))
    (G : RootedFlag σ status (Fin y)) (ht : (statusForest σ status).IsTree) :
    F.treeProgramGluingInputs G = F.programGluingInputs G := by
  unfold treeProgramGluingInputs programGluingInputs
  rw [ite_eq_left ht]
  apply connectedProgramLabels_eq
  intro n en
  simp only [gluingAdjacencyBit_read, listActiveFlag_eq]
  exact ⟨baseMask_connected F G n en ht, baseMask_mark_left F G n en, baseMask_mark_right F G n en⟩

end RootedFlag

/-- Verify a gluing cell using the tree-based input program. -/
def treeProgramGluingCellOK (block : CertificateBlock) (root : TypeKey)
    (i j : Fin block.flags.size)
    (hi : (decodeFlag root block.flags[i.val]).isSome)
    (hj : (decodeFlag root block.flags[j.val]).isSome)
    (witnesses : List (VerifiedReplayKey × ReplayPermutation)) (keys : List PatternKey) : Bool :=
  ((preparedFlag root block.flags[i.val] hi).treeProgramGluingInputs
    (preparedFlag root block.flags[j.val] hj)).any fun inputs =>
      decide (replayDirectKeys inputs witnesses = some keys)

theorem treeProgramGluingCellOK_sound (block : CertificateBlock) (root : TypeKey)
    [Nonempty (Fin root.size)] (ht : (statusForest root.graph root.status).IsTree)
    (i j : Fin block.flags.size)
    (hi : (decodeFlag root block.flags[i.val]).isSome)
    (hj : (decodeFlag root block.flags[j.val]).isSome)
    (witnesses : List (VerifiedReplayKey × ReplayPermutation)) (keys : List PatternKey)
    (h : treeProgramGluingCellOK block root i j hi hj witnesses keys = true) :
    ∃ F G, decodeFlag root block.flags[i.val] = some F ∧ decodeFlag root block.flags[j.val] =
      some G ∧
      RootedFlag.replayGluing F G = some keys := by
  apply programGluingCellOK_sound block root i j hi hj witnesses keys
  simpa only [treeProgramGluingCellOK, programGluingCellOK,
    RootedFlag.treeProgramGluingInputs_eq _ _ ht] using h

end EN.Certificate
