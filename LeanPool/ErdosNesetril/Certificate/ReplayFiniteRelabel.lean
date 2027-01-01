/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module

public import LeanPool.ErdosNesetril.Certificate.ReplayRelabelInvariant
public import LeanPool.ErdosNesetril.Certificate.ReplayListGluing

/-! The key of a gluing completion does not depend on the names of its
active positions. The size and validity checks are invariant as well. -/

@[expose] public section

namespace EN.Certificate

open scoped BigOperators

/-- The total key used when replaying a single gluing completion. -/
def replayCompletionKey (p : Fin 6 × ReplayLabel) : PatternKey :=
  (replaySerializeData (p.2.toLabel p.1)).getD ⟨0, 0, 0, 0, #[]⟩

theorem replayGluingKeys_eq_map (inputs : List (Fin 6 × ReplayLabel)) :
    RootedFlag.replayGluingKeys inputs = inputs.map replayCompletionKey := rfl

theorem MarkRel.map_equiv {A B C D : Type*} {s : A ≃ B} {t : C ≃ D}
    {p : A × A} {q : B × B} (h : MarkRel s p q) (f : A → C) (g : B → D)
    (hf : ∀ i, t (f i) = g (s i)) : MarkRel t (Prod.map f f p) (Prod.map g g q) := by
  rcases h with h | h
  · refine Or.inl ?_
    rw [← h]
    simp [hf]
  · refine Or.inr ?_
    rw [← h]
    simp [hf]

private theorem ReplayLabel.toLabel_of_parts {n : Fin 6} (m : ActiveMask n)
    (p q : Fin (n.val + 2) × Fin (n.val + 2)) (leaves : Fin (n.val + 2) → ℕ) :
    (ReplayLabel.mk m.val (p.1.val, p.2.val) (q.1.val, q.2.val) (Array.ofFn leaves)).toLabel n =
      ⟨m, p, q, fun i => Fin.ofNat _ (leaves i)⟩ := by
  cases p
  cases q
  simp only [ReplayLabel.toLabel, Fin.ofNat_val_eq_self]
  congr 1
  funext i
  rw [getElem!_pos _ _ (by simp)]
  simp [Fin.eta]

/-- A permutation of the active domain keeps precisely the same key, or
preserves failure to fit the reduced pattern conditions. -/
theorem listFiniteLabel_key_of_relabelling {A : Type*} [Fintype A]
    (e : A ≃ Fin (Fintype.card A)) (s : Equiv.Perm A)
    (a b : A → A → Bool) (p q p' q' : A × A) (l l' : A → ℕ)
    (ha : ∀ i j, a i j = a j i) (hda : ∀ i, a i i = false)
    (hb : ∀ i j, b i j = b j i) (hdb : ∀ i, b i i = false)
    (hab : ∀ i j, a i j = b (s i) (s j))
    (hl : ∀ i, l i = l' (s i)) (hp : MarkRel s p p') (hq : MarkRel s q q') :
    (listFiniteLabel e a p q l).map replayCompletionKey =
      (listFiniteLabel e b p' q' l').map replayCompletionKey := by
  unfold listFiniteLabel
  split <;> rename_i hf
  · dsimp only
    let n : Fin 6 := ⟨Fintype.card A - 2, by omega⟩
    have hn : Fintype.card A = n.val + 2 := by dsimp [n]; omega
    let en := e.trans (finCongr hn)
    let t := en.symm.trans (s.trans en)
    let aa (i j) := a (en.symm i) (en.symm j)
    let bb (i j) := b (en.symm i) (en.symm j)
    let m := encodeMaskFast n aa
    let m' := encodeMaskFast n bb
    let ps := Prod.map en en p
    let qs := Prod.map en en q
    let ps' := Prod.map en en p'
    let qs' := Prod.map en en q'
    let ls i := l (en.symm i)
    let ls' i := l' (en.symm i)
    have adjA (i j) : maskAdj m i j = aa i j := by
      simpa only [m, maskAdj, LabelledPattern.adjacent, encodeMaskFast_eq] using
        Stability.encodeMask_correct aa (fun i j => ha _ _) (fun i => hda _) i j
    have adjB (i j) : maskAdj m' i j = bb i j := by
      simpa only [m', maskAdj, LabelledPattern.adjacent, encodeMaskFast_eq] using
        Stability.encodeMask_correct bb (fun i j => hb _ _) (fun i => hdb _) i j
    have hmask (i j) : maskAdj m i j = maskAdj m' (t i) (t j) := by
      rw [adjA, adjB]
      simpa [aa, bb, t] using hab (en.symm i) (en.symm j)
    have hls (i) : ls i = ls' (t i) := by
      simpa [ls, ls', t] using hl (en.symm i)
    have hsum : (List.ofFn ls).sum = (List.ofFn ls').sum := by
      rw [List.sum_ofFn, List.sum_ofFn, ← t.sum_comp ls']
      exact Finset.sum_congr rfl fun i _ => hls i
    have hconn : (graphFromMask (n.val + 2) m.val).Connected ↔
        (graphFromMask (n.val + 2) m'.val).Connected := by
      have hgraph (k : ActiveMask n) (i j : Fin (n.val + 2)) :
          (graphFromMask (n.val + 2) k.val).Adj i j ↔ maskAdj k i j = true := by
        simp [graphFromMask, maskAdj, LabelledPattern.adjacent, bne_iff_ne]
      let iso : graphFromMask (n.val + 2) m.val ≃g graphFromMask (n.val + 2) m'.val :=
        ⟨t, by
          intro i j
          rw [hgraph, hgraph, hmask]⟩
      exact iso.connected_iff
    have hmarkP : MarkRel t ps ps' := hp.map_equiv en en (fun i => by simp [t])
    have hmarkQ : MarkRel t qs qs' := hq.map_equiv en en (fun i => by simp [t])
    have hmarked (u v : Fin (n.val + 2) × Fin (n.val + 2)) (hu : MarkRel t u v) :
        maskAdj m u.1 u.2 = maskAdj m' v.1 v.2 := by
      rcases hu with he | he
      · rw [← he]
        exact hmask _ _
      · rw [← he]
        simpa only [adjB] using (hmask u.1 u.2).trans (by
          simp only [adjB]
          exact hb _ _)
    have hv : (n.val + 2 + (List.ofFn ls).sum ≤ 7 ∧
        (graphFromMask (n.val + 2) m.val).Connected ∧ maskAdj m ps.1 ps.2 = true ∧
        maskAdj m qs.1 qs.2 = true) ↔
      (n.val + 2 + (List.ofFn ls').sum ≤ 7 ∧
        (graphFromMask (n.val + 2) m'.val).Connected ∧ maskAdj m' ps'.1 ps'.2 = true ∧
        maskAdj m' qs'.1 qs'.2 = true) := by
      rw [hsum, hconn, hmarked _ _ hmarkP, hmarked _ _ hmarkQ]
    change (if n.val + 2 + (List.ofFn ls).sum ≤ 7 ∧
        (graphFromMask (n.val + 2) m.val).Connected ∧ maskAdj m ps.1 ps.2 = true ∧
        maskAdj m qs.1 qs.2 = true then some (n, ReplayLabel.mk m.val
        (ps.1.val, ps.2.val) (qs.1.val, qs.2.val) (Array.ofFn ls)) else none).map
          replayCompletionKey =
      (if n.val + 2 + (List.ofFn ls').sum ≤ 7 ∧
        (graphFromMask (n.val + 2) m'.val).Connected ∧ maskAdj m' ps'.1 ps'.2 = true ∧
        maskAdj m' qs'.1 qs'.2 = true then some (n, ReplayLabel.mk m'.val
        (ps'.1.val, ps'.2.val) (qs'.1.val, qs'.2.val) (Array.ofFn ls')) else none).map
          replayCompletionKey
    split
    next h =>
      rw [ite_eq_left (hv.mp h)]
      simp only [Option.map_some, Option.some.injEq, replayCompletionKey,
        ReplayLabel.toLabel_of_parts]
      congr 1
      exact replaySerializeData_of_relabelling _ _ t hmask (fun i => congrArg (Fin.ofNat 6) (hls i))
        hmarkP hmarkQ
    next h => rw [ite_eq_right (fun h' => h (hv.mpr h'))]
  · rfl

end EN.Certificate
