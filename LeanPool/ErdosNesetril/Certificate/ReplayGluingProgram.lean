/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module

public import LeanPool.ErdosNesetril.Certificate.ReplayAdjacencyProgram
public import LeanPool.ErdosNesetril.Certificate.ReplaySharedGluing
public import LeanPool.ErdosNesetril.Certificate.ReplayDirectWitness

/-! Compile the adjacency bits shared by all cross signatures. The direct
gluing check cites each verified canonical target by name. -/

@[expose] public section

namespace EN.Certificate

/-- Serialize a finite pattern using its adjacency instruction program. -/
def programFiniteLabels {A : Type*} [Fintype A] {k : ℕ}
    (e : A ≃ Fin (Fintype.card A)) (cells : A → A → AdjacencyBit k)
    (p q : A × A) (leaves : A → ℕ) (crosses : List (Fin k → Bool)) : Option (List (Fin 6 ×
      ReplayLabel)) :=
  let adj (sig : Fin k → Bool) (i j : A) := (cells i j).read sig
  if fits : 2 ≤ Fintype.card A ∧ Fintype.card A ≤ 7 then
    let n : Fin 6 := ⟨Fintype.card A - 2, by omega⟩
    have hn : Fintype.card A = n.val + 2 := by dsimp [n]; omega
    let en := e.trans (finCongr hn)
    let a (i j : Fin (n.val + 2)) := cells (en.symm i) (en.symm j)
    let program := adjacencyProgram n a
    let ps := Prod.map en en p
    let qs := Prod.map en en q
    let l (i : Fin (n.val + 2)) := leaves (en.symm i)
    let m := encodeMaskFast n (fun i j => (a i j).read (fun _ => false))
    if n.val + 2 + (List.ofFn l).sum ≤ 7 ∧ (graphFromMask (n.val + 2) m.val).Connected ∧
        maskAdj m ps.1 ps.2 = true ∧ maskAdj m qs.1 qs.2 = true then
      let ls := Array.ofFn l
      some (crosses.map fun sig => (n, ⟨runAdjacencyProgram program sig, (ps.1.val, ps.2.val),
        (qs.1.val, qs.2.val), ls⟩))
    else crosses.mapM fun sig => listFiniteLabel e (adj sig) p q leaves
  else crosses.mapM fun sig => listFiniteLabel e (adj sig) p q leaves

theorem programFiniteLabels_eq {A : Type*} [Fintype A] {k : ℕ}
    (e : A ≃ Fin (Fintype.card A)) (cells : A → A → AdjacencyBit k)
    (p q : A × A) (leaves : A → ℕ) (crosses : List (Fin k → Bool)) :
    programFiniteLabels e cells p q leaves crosses =
      sharedFiniteLabels e (fun i j => (cells i j).read (fun _ => false))
        (fun sig i j => (cells i j).read sig) p q leaves crosses := by
  unfold programFiniteLabels sharedFiniteLabels
  split
  · simp only [runAdjacencyProgram_eq]
  · rfl

/-- The program instruction for one adjacency in a gluing of two flags. -/
def gluingAdjacencyBit {A B C : Type*} {k : ℕ}
    (F : ActiveFlag A B) (G : ActiveFlag A C) (crossIndex : B × C → Fin k) :
    A ⊕ (B ⊕ C) → A ⊕ (B ⊕ C) → AdjacencyBit k
  | .inr (.inl b), .inr (.inr c) => .choice (crossIndex (b, c))
  | .inr (.inr c), .inr (.inl b) => .choice (crossIndex (b, c))
  | u, v => .fixed (glueAdj F G (fun _ _ => false) u v)

theorem gluingAdjacencyBit_read {A B C : Type*} {k : ℕ}
    (F : ActiveFlag A B) (G : ActiveFlag A C) (crossIndex : B × C → Fin k)
    (u v : A ⊕ (B ⊕ C)) (sig : Fin k → Bool) :
    (gluingAdjacencyBit F G crossIndex u v).read sig = glueAdj F G (fun b c => sig (crossIndex
      (b, c))) u v := by
  rcases u with a | (b | c) <;> rcases v with a' | (b' | c') <;> rfl

namespace RootedFlag

variable {r x y : ℕ} {σ : SimpleGraph (Fin r)} [DecidableRel σ.Adj] {status : Fin r → Bool}

/-- Generate the labelled gluing inputs using the shared adjacency program. -/
def programGluingInputs (F : RootedFlag σ status (Fin x)) (G : RootedFlag σ status (Fin y)) :
    Option (List (Fin 6 × ReplayLabel)) :=
  if (statusForest σ status).IsTree then
    let er := activeNumbering status
    let ex := activeNumbering F.active
    let ey := activeNumbering G.active
    let ep := (Equiv.prodCongr ex ey).trans finProdFinEquiv
    programFiniteLabels (numberSum er (numberSum ex ey))
      (gluingAdjacencyBit F.listActiveFlag G.listActiveFlag ep)
      (Prod.map leftIn leftIn F.mark) (Prod.map rightIn rightIn G.mark)
      (glueLeaves (listSharedLeaves (σ := σ)) F.listActiveFlag G.listActiveFlag)
      (signatureList (Fintype.card (ActivePositions F.active) * Fintype.card (ActivePositions
        G.active)))
  else some []

theorem programGluingInputs_eq (F : RootedFlag σ status (Fin x)) (G : RootedFlag σ status (Fin y)) :
    F.programGluingInputs G = F.sharedGluingInputs G := by
  unfold programGluingInputs sharedGluingInputs
  split
  · simp only [programFiniteLabels_eq, gluingAdjacencyBit_read]
    unfold sharedFiniteLabels
    split <;> simp only [List.map_map, List.mapM_map, Function.comp_def]
  · rfl

end RootedFlag

/-- Check a gluing cell from the program-generated labels and their witnesses. -/
def programGluingCellOK (block : CertificateBlock) (root : TypeKey)
    (i j : Fin block.flags.size)
    (hi : (decodeFlag root block.flags[i.val]).isSome)
    (hj : (decodeFlag root block.flags[j.val]).isSome)
    (witnesses : List (VerifiedReplayKey × ReplayPermutation)) (keys : List PatternKey) : Bool :=
  ((preparedFlag root block.flags[i.val] hi).programGluingInputs
    (preparedFlag root block.flags[j.val] hj)).any fun inputs =>
      decide (replayDirectKeys inputs witnesses = some keys)

theorem programGluingCellOK_sound (block : CertificateBlock) (root : TypeKey)
    (i j : Fin block.flags.size)
    (hi : (decodeFlag root block.flags[i.val]).isSome)
    (hj : (decodeFlag root block.flags[j.val]).isSome)
    (witnesses : List (VerifiedReplayKey × ReplayPermutation)) (keys : List PatternKey)
    (h : programGluingCellOK block root i j hi hj witnesses keys = true) :
    ∃ F G, decodeFlag root block.flags[i.val] = some F ∧ decodeFlag root block.flags[j.val] =
      some G ∧
      RootedFlag.replayGluing F G = some keys := by
  let F := preparedFlag root block.flags[i.val] hi
  let G := preparedFlag root block.flags[j.val] hj
  refine ⟨F, G, decodeFlag_eq_prepared _ _ hi, decodeFlag_eq_prepared _ _ hj, ?_⟩
  unfold programGluingCellOK at h
  rw [RootedFlag.programGluingInputs_eq, RootedFlag.sharedGluingInputs_eq,
    RootedFlag.listGluingInputs_eq] at h
  cases he : F.replayGluingInputs G with
  | none => simp [F, G, he] at h
  | some inputs =>
    have hd : replayDirectKeys inputs witnesses = some keys := by
      change (F.replayGluingInputs G).any _ = true at h
      simpa only [he, Option.any_some, decide_eq_true_eq] using h
    rw [RootedFlag.replayGluing_eq, he, Option.map_some, replayDirectKeys_sound _ _ _ hd]

end EN.Certificate
