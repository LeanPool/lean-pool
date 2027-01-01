/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module

public import LeanPool.ErdosNesetril.Certificate.ReplayCompactKeys

/-! The catalogue has one key for each pattern. The marked-edge and leaf
enumerations have no duplicates, and the key retains their coordinates. -/

@[expose] public section

namespace EN.Certificate

theorem leafVectors_nodup (n budget : ℕ) : (leafVectors n budget).Nodup := by
  induction n generalizing budget with
  | zero => simp [leafVectors]
  | succ n ih =>
    apply List.nodup_flatMap.mpr
    refine ⟨fun k _ => (ih (budget - k)).map List.cons_injective, ?_⟩
    apply List.nodup_range.imp
    intro a b hab z ha hb
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp ha
    obtain ⟨y, _, hy⟩ := List.mem_map.mp hb
    exact hab ((List.cons.inj hy).1.symm)

theorem leafCase_values (n : Fin 6)
    (v : {v // v ∈ leafVectors (n.val + 2) (7 - (n.val + 2))}) :
    (List.ofFn fun i => ((leafCase n v.val v.property).val i).val) = v.val := by
  have hl := (mem_leafVectors_iff.mp v.property).1
  apply List.ext_getElem
  · simpa using hl.symm
  · intro i hi hj
    simp only [List.getElem_ofFn, leafCase]

theorem leafList_nodup (n : Fin 6) : (leafList n).Nodup := by
  unfold leafList
  apply (leafVectors_nodup _ _).attach.map
  intro a b hab
  apply Subtype.ext
  change leafCase n a.val a.property = leafCase n b.val b.property at hab
  rw [← leafCase_values n a, ← leafCase_values n b, hab]

theorem markList_nodup {n : Fin 6} (m : ActiveMask n) : (markList m).Nodup := by
  unfold markList
  apply List.nodup_flatMap.mpr
  constructor
  · intro i _
    apply (List.nodup_finRange _).filterMap
    intro a b c ha hb
    simp only [Option.mem_def] at ha hb
    split at ha <;> split at hb <;> simp_all only [Option.some.injEq, reduceCtorEq,
      Subtype.ext_iff]
    exact (congrArg Prod.snd (ha.trans hb.symm))
  · apply (List.nodup_finRange _).imp
    intro i j hij k hi hj
    obtain ⟨u, _, hu⟩ := List.mem_filterMap.mp hi
    obtain ⟨v, _, hv⟩ := List.mem_filterMap.mp hj
    split at hu <;> split at hv <;> simp_all only [Option.some.injEq, reduceCtorEq,
      Subtype.ext_iff]
    exact hij (congrArg Prod.fst (hu.trans hv.symm))

private theorem markNumber_injective {n : Fin 6} (m : ActiveMask n) :
    Function.Injective (fun p : Mark m => LabelledPattern.pairIndex p.val.1 p.val.2) := by
  intro p q he
  apply Subtype.ext
  let p' : Stability.IndexedPair (n.val + 2) := ⟨p.val, p.property.1⟩
  let q' : Stability.IndexedPair (n.val + 2) := ⟨q.val, q.property.1⟩
  have hpq : p' = q' := (Stability.pairIndex_spec_small n).2 he
  exact congrArg (fun x : Stability.IndexedPair (n.val + 2) => x.val) hpq

private def compactCandidate {n : Fin 6} (m : ActiveMask n) (actions : List CompactAction)
    (w : Mark m × Mark m × Leaves n) : Option PatternKey :=
  let (p, q, l) := w
  let T : LabelledPattern (n.val + 2) := ⟨m, p.val, q.val, l.val⟩
  let a := LabelledPattern.pairIndex p.val.1 p.val.2
  let b := LabelledPattern.pairIndex q.val.1 q.val.2
  if a ≤ b ∧ actions.all (fun s => decide (keyWithMask T m (Equiv.refl _) ≤ compactKey T s)) then
    some ⟨n.val + 2, m.val, a, b, Array.ofFn (fun i => (l.val i).val)⟩
  else none

private theorem compactCandidate_injective {n : Fin 6} (m : ActiveMask n)
    (actions : List CompactAction) (w v : Mark m × Mark m × Leaves n) (k : PatternKey)
    (hw : k ∈ compactCandidate m actions w) (hv : k ∈ compactCandidate m actions v) : w = v := by
  rcases w with ⟨p, q, l⟩
  rcases v with ⟨p', q', l'⟩
  unfold compactCandidate at hw hv
  simp only [Option.mem_def] at hw hv
  split at hw <;> split at hv <;> simp_all only [Option.some.injEq, reduceCtorEq]
  have he := hw.trans hv.symm
  have hp : p = p' := by
    apply markNumber_injective m
    exact congrArg PatternKey.firstMark he
  have hq : q = q' := by
    apply markNumber_injective m
    exact congrArg PatternKey.secondMark he
  have hl : l = l' := by
    have hdata := congrArg (fun x : PatternKey => x.leaves.toList) he
    simp only [Array.toList_ofFn] at hdata
    exact Subtype.ext (funext fun i => Fin.ext (congrFun (List.ofFn_injective hdata) i))
  exact Prod.ext hp (Prod.ext hq hl)

private theorem compactCandidate_keys {n : Fin 6} (m : ActiveMask n) (actions : List CompactAction)
    (h : (graphFromMask (n.val + 2) m.val).Connected) :
    compactKeysOfMask m actions =
      ((markList m).product ((markList m).product (leafList n))).filterMap
        (compactCandidate m actions) := by
  unfold compactKeysOfMask
  rw [ite_eq_left h]
  simp only [List.product, List.filterMap_flatMap, List.filterMap_map, Function.comp_def]
  apply List.flatMap_congr
  intro p _
  rfl

theorem compactKeysOfMask_nodup {n : Fin 6} (m : ActiveMask n) (actions : List CompactAction) :
    (compactKeysOfMask m actions).Nodup := by
  by_cases h : (graphFromMask (n.val + 2) m.val).Connected
  · rw [compactCandidate_keys _ _ h]
    exact ((markList_nodup m).product ((markList_nodup m).product (leafList_nodup n))).filterMap
      (compactCandidate_injective m actions)
  · simp [compactKeysOfMask, h]

theorem compactKeysOfMask_mask {n : Fin 6} (m : ActiveMask n) (actions : List CompactAction)
    (k : PatternKey) (hk : k ∈ compactKeysOfMask m actions) : k.mask = m.val := by
  by_cases h : (graphFromMask (n.val + 2) m.val).Connected
  · rw [compactCandidate_keys _ _ h] at hk
    obtain ⟨⟨p, q, l⟩, _, hk⟩ := List.mem_filterMap.mp hk
    unfold compactCandidate at hk
    dsimp only at hk
    split at hk <;> simp_all only [Option.some.injEq, reduceCtorEq]
    exact (congrArg PatternKey.mask hk).symm
  · simp [compactKeysOfMask, h] at hk

theorem compactKeysOfMask_activeSize {n : Fin 6} (m : ActiveMask n) (actions : List CompactAction)
    (k : PatternKey) (hk : k ∈ compactKeysOfMask m actions) : k.activeSize = n.val + 2 := by
  by_cases h : (graphFromMask (n.val + 2) m.val).Connected
  · rw [compactCandidate_keys _ _ h] at hk
    obtain ⟨⟨p, q, l⟩, _, hk⟩ := List.mem_filterMap.mp hk
    unfold compactCandidate at hk
    dsimp only at hk
    split at hk <;> simp_all only [Option.some.injEq, reduceCtorEq]
    exact (congrArg PatternKey.activeSize hk).symm
  · simp [compactKeysOfMask, h] at hk

theorem compactCatalogue_nodup {n : Fin 6} (masks : List (ActiveMask n)) (h : masks.Nodup) :
    (compactCatalogue masks).Nodup := by
  unfold compactCatalogue
  apply List.nodup_flatMap.mpr
  refine ⟨fun m _ => compactKeysOfMask_nodup m _, h.imp ?_⟩
  intro m m' hne k hk hk'
  exact hne (Fin.ext ((compactKeysOfMask_mask m _ k hk).symm.trans
    (compactKeysOfMask_mask m' _ k hk')))

theorem maskCatalogue_nodup {n : Fin 6} (masks : List (ActiveMask n)) (values : List ℕ)
    (hv : masks.map maskFingerprint = values) (hdistinct : fingerprintDistinct values = true) :
    masks.Nodup := by
  unfold fingerprintDistinct at hdistinct
  have hn : (replaySort (fun a b => decide (a ≤ b)) (Nat.log2 values.length + 1) values).Nodup :=
    (List.isChain_iff_pairwise.mp (of_decide_eq_true hdistinct)).imp ne_of_lt
  have hp := (replaySort_perm _ _ values).nodup_iff.mp hn
  rw [← hv] at hp
  exact hp.of_map _

end EN.Certificate
