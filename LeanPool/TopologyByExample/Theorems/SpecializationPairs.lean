/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.BiconnectedObstructions
public import LeanPool.TopologyByExample.Spaces.DivisorTopology
public import LeanPool.TopologyByExample.Spaces.IntegerBroom
public import LeanPool.TopologyByExample.Spaces.InterlockingInterval
public import LeanPool.TopologyByExample.Spaces.KhalimskyLine
public import LeanPool.TopologyByExample.Spaces.PosetTwoZeros
public import LeanPool.TopologyByExample.Spaces.Pseudocircle

/-!
# Biconnectedness obstructions from disjoint specialization pairs

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section

open Set Topology

namespace TopologyByExample

/-- Two disjoint specialization pairs, each with distinct endpoints, prevent biconnectedness. -/
theorem not_biconnected_of_specialization_pairs {X : Type*} [TopologicalSpace X] {a b c d : X}
    (hab : a ⤳ b) (hcd : c ⤳ d) (hd : [a, b, c, d].Nodup) : ¬ BiconnectedSpace X := by
  intro _
  have conn {x y : X} (h : x ⤳ y) : IsPreconnected ({x, y} : Set X) := by
    apply (isPreconnected_singleton (x := x)).subset_closure (by simp)
    apply insert_subset (subset_closure (mem_singleton x))
    exact singleton_subset_iff.mpr (specializes_iff_mem_closure.mp h)
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
    and_true, not_or] at hd
  have hsep : Disjoint ({a, b} : Set X) {c, d} := by
    rw [Set.disjoint_left]
    simp only [mem_insert_iff, mem_singleton_iff]
    grind
  rcases BiconnectedSpace.subsingleton_or_subsingleton (conn hab) (conn hcd) hsep with h | h
  · exact hd.1.1 (h (by simp) (by simp))
  · exact hd.2.2.1 (h (by simp) (by simp))

/-- The divisor topology contains disjoint connected pairs given by two distinct prime powers. -/
theorem DivisorTopology.not_biconnected : ¬ BiconnectedSpace DivisorTopology := by
  let a : DivisorTopology := ⟨2, by decide⟩
  let b : DivisorTopology := ⟨4, by decide⟩
  let c : DivisorTopology := ⟨3, by decide⟩
  let d : DivisorTopology := ⟨9, by decide⟩
  apply not_biconnected_of_specialization_pairs (a := a) (b := b) (c := c) (d := d)
  · apply Topology.IsLowerSet.specializes_iff_le.mpr
    exact (by decide : 2 ∣ (4 : ℕ))
  · apply Topology.IsLowerSet.specializes_iff_le.mpr
    exact (by decide : 3 ∣ (9 : ℕ))
  · simp [a, b, c, d, DivisorTopology.ext_iff]

/-- The adjacent pairs at 0 and 2 obstruct biconnectedness of the Khalimsky line. -/
theorem KhalimskyLine.not_biconnected : ¬ BiconnectedSpace KhalimskyLine := by
  apply not_biconnected_of_specialization_pairs (a := ⟨1⟩) (b := ⟨0⟩) (c := ⟨3⟩) (d := ⟨2⟩)
  · exact Topology.IsUpperSet.specializes_iff_le.mpr (by simp [le_def])
  · exact Topology.IsUpperSet.specializes_iff_le.mpr (by simp [le_def])
  · simp [KhalimskyLine.ext_iff]

/-- The two zeros belong to disjoint comparable pairs. -/
theorem PosetTwoZeros.not_biconnected : ¬ BiconnectedSpace PosetTwoZeros := by
  apply not_biconnected_of_specialization_pairs (a := zero₀) (b := neg) (c := frac 0) (d := zero₁)
  · exact Topology.IsUpperSet.specializes_iff_le.mpr (neg_le _)
  · exact Topology.IsUpperSet.specializes_iff_le.mpr (le_frac_zero _)
  · decide

/-- Pairing each closed point with a different open point partitions the pseudocircle. -/
theorem Pseudocircle.not_biconnected : ¬ BiconnectedSpace Pseudocircle := by
  apply not_biconnected_of_specialization_pairs (a := b₀) (b := a₀) (c := b₁) (d := a₁)
  · exact Topology.IsUpperSet.specializes_iff_le.mpr (by decide)
  · exact Topology.IsUpperSet.specializes_iff_le.mpr (by decide)
  · decide

/-- Four points on one spoke yield two disjoint comparable pairs. -/
theorem IntegerBroom.not_biconnected : ¬ BiconnectedSpace IntegerBroom := by
  let q (n : ℕ) : IntegerBroom := OpenExtension.some (WithUpper.toUpper n, zero)
  have hs (n m : ℕ) (h : m ≤ n) : q n ⤳ q m :=
    (specializes_of_le (a := WithUpper.toUpper n) (b := WithUpper.toUpper m) h zero).map
      OpenExtension.continuous_some
  have hi : Function.Injective q := fun _ _ h ↦ WithUpper.toUpper.injective
    (congrArg Prod.fst (OpenExtension.some_injective h))
  apply not_biconnected_of_specialization_pairs (hs 1 0 (by decide)) (hs 3 2 (by decide))
  simp [hi.eq_iff]

/-- Two indistinguishable pairs in one block of the interlocking interval give the obstruction. -/
theorem InterlockingInterval.not_biconnected : ¬ BiconnectedSpace InterlockingInterval := by
  let t (n : Fin 4) := (1 : ℝ) + (n.val + 1) / 5
  have hb (n : Fin 4) : 1 < t n ∧ t n < 1 + 1 := by fin_cases n <;> norm_num [t]
  let q (n : Fin 4) := mk (t n) 1 (by simpa using (hb n).1) (by simpa using (hb n).2)
  have hs (n m : Fin 4) : q n ⤳ q m := by
    apply specializes_of_mem_Ioo (n := 1) (by decide) <;> first
      | exact_mod_cast (hb n).1
      | exact_mod_cast (hb n).2
      | exact_mod_cast (hb m).1
      | exact_mod_cast (hb m).2
  have hi : Function.Injective q := by
    intro n m h
    have he := congrArg toReal h
    change 1 + ((n.val : ℝ) + 1) / 5 = 1 + ((m.val : ℝ) + 1) / 5 at he
    apply Fin.ext
    exact_mod_cast (by linarith : (n.val : ℝ) = m.val)
  apply not_biconnected_of_specialization_pairs (hs 0 1) (hs 2 3)
  simp [hi.eq_iff]

end TopologyByExample
