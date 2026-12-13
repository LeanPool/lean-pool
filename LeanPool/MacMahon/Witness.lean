/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
-- Modified for Lean Pool integration.
module

public import LeanPool.MacMahon.Partitions
public import LeanPool.MacMahon.WitnessData

import Mathlib.Tactic.FinCases

/-!
# Sufficiency of the ten candidate inventories
-/

@[expose] public section
namespace MacMahon
private def partitionWitnessesValid (b : Fin 10) : Bool :=
  (List.finRange 6).all fun i => (List.finRange 6).all fun j =>
    (i == j) || (decide (List.ofFn (witness b i j)).Nodup &&
      (List.finRange 8).all fun k =>
        let variety := witness b i j k
        (winner b variety == 1) && (cornerList variety.1 variety.2).contains (cornerAt i j k))

private theorem partitionWitnessesValid_eq_true (b : Fin 10) :
    partitionWitnessesValid b = true := by
  -- Kernel-check each partition separately to bound the size of a reduction.
  fin_cases b <;> decide +kernel

/-- Check each inventory's eight assigned varieties as a list of distinct entries,
then test each entry for inventory membership and the required corner. -/
private theorem witness_check :
    (List.finRange 10).all (fun b => (List.finRange 6).all fun i =>
      (List.finRange 6).all fun j =>
        (i == j) || (decide (List.ofFn (witness b i j)).Nodup &&
          (List.finRange 8).all fun k =>
            let variety := witness b i j k
            (winner b variety == 1) && (cornerList variety.1 variety.2).contains (cornerAt i j k)))
      = true := by
  as_aux_lemma =>
    exact List.all_eq_true.mpr fun b _ => partitionWitnessesValid_eq_true b

theorem witness_facts : ∀ b : Fin 10, ∀ i j : Label, i ≠ j →
    Function.Injective (witness b i j) ∧ ∀ k : Slot,
      winner b (witness b i j k) = 1 ∧
      HasCorner (witness b i j k) (cornerAt i j k) := by
  as_aux_lemma =>
    intro b i j hij
    have for_inventory := List.all_eq_true.mp witness_check b (List.mem_finRange b)
    have for_row := List.all_eq_true.mp for_inventory i (List.mem_finRange i)
    have for_target := List.all_eq_true.mp for_row j (List.mem_finRange j)
    have off_diagonal : (i == j) ≠ true := fun h => hij (beq_iff_eq.mp h)
    have checked := (Bool.or_eq_true_iff.mp for_target).resolve_left off_diagonal
    obtain ⟨distinct, fits⟩ := Bool.and_eq_true_iff.mp checked
    refine ⟨List.nodup_ofFn.mp (of_decide_eq_true distinct), fun k => ?_⟩
    have entry := List.all_eq_true.mp fits k (List.mem_finRange k)
    obtain ⟨member, corner⟩ := Bool.and_eq_true_iff.mp entry
    exact ⟨beq_iff_eq.mp member, List.contains_iff_mem.mp corner⟩

/-- Every known set has an explicit eight-cube construction for every target. -/
theorem winner_universal (b : Fin 10) : Universal (winner b) := by
  intro i j hij
  obtain ⟨hinj, hfit⟩ := witness_facts b i j hij
  let f : Slot → Stock (winner b) := fun k =>
    ⟨witness b i j k, ⟨0, by rw [(hfit k).1]; decide⟩⟩
  refine ⟨⟨f, ?_⟩, fun k => (hfit k).2⟩
  intro k l heq
  exact hinj (congrArg Sigma.fst heq)

end MacMahon
