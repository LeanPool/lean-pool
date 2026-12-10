/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.DispersionPoint
public import LeanPool.TopologyByExample.Theorems.Indiscrete
public import LeanPool.TopologyByExample.Spaces.KnasterKuratowskiFan
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.WithTopology
public import Mathlib.Data.Set.Card
public import LeanPool.TopologyByExample.Spaces.LongLine
public import LeanPool.TopologyByExample.Spaces.Sierpinski
public import LeanPool.TopologyByExample.Operators.OpenExtension
public import LeanPool.TopologyByExample.Operators.ClosedExtension

/-!
# Examples of biconnectedness and dispersion points

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section

open Set Topology

namespace TopologyByExample
namespace DispersionExamples

/-- The apex of the Knaster–Kuratowski fan is a dispersion point. -/
theorem knasterKuratowski_hasDispersionPoint : HasDispersionPoint KnasterKuratowskiFan :=
  { KnasterKuratowskiFan.preconnectedSpace with
    exists_point := ⟨KnasterKuratowski.apexPt,
      KnasterKuratowski.isTotallyDisconnected_compl_apexPt⟩ }

/-- The real line partitions into two nondegenerate intervals. -/
theorem real_not_biconnected : ¬ BiconnectedSpace ℝ := by
  apply not_biconnectedSpace_of_partition (s := Iio (0 : ℝ)) (t := Ici (0 : ℝ))
    isPreconnected_Iio isPreconnected_Ici
  · exact disjoint_left.mpr fun x hx hy ↦ (not_lt_of_ge hy) hx
  · exact Iio_union_Ici
  · intro h
    have := h (show (-2 : ℝ) ∈ Iio 0 by norm_num) (show (-1 : ℝ) ∈ Iio 0 by norm_num)
    norm_num at this
  · intro h
    have := h (show (0 : ℝ) ∈ Ici 0 by norm_num) (show (1 : ℝ) ∈ Ici 0 by norm_num)
    norm_num at this

/-- Every subset of an indiscrete space is preconnected. -/
theorem isPreconnected_of_indiscrete {X : Type*} [TopologicalSpace X]
    [IndiscreteTopology X] (s : Set X) : IsPreconnected s :=
  isPreconnected_iff_preconnectedSpace.mpr inferInstance

/-- In an indiscrete space, a totally disconnected subset has at most one point. -/
theorem subsingleton_of_indiscrete_of_isTotallyDisconnected {X : Type*} [TopologicalSpace X]
    [IndiscreteTopology X] {s : Set X} (h : IsTotallyDisconnected s) : s.Subsingleton :=
  h s subset_rfl (isPreconnected_of_indiscrete s)

/-- In an indiscrete space a dispersion point leaves at most one point. -/
theorem subsingleton_compl_of_indiscrete_dispersion {X : Type*} [TopologicalSpace X]
    [IndiscreteTopology X] (h : HasDispersionPoint X) :
    ∃ p : X, ({p}ᶜ : Set X).Subsingleton := by
  obtain ⟨p, hp⟩ := h.exists_point
  exact ⟨p, subsingleton_of_indiscrete_of_isTotallyDisconnected hp⟩

/-- Connected spaces with at most three points are biconnected. -/
theorem biconnected_of_card_le_three {X : Type*} [TopologicalSpace X] [Finite X]
    [PreconnectedSpace X] (hcard : Nat.card X ≤ 3) : BiconnectedSpace X := by
  constructor
  intro s t _ _ hd hu
  have hsum := Set.ncard_union_eq hd
  rw [hu, ncard_univ] at hsum
  rw [← ncard_le_one_iff_subsingleton, ← ncard_le_one_iff_subsingleton]
  omega

/-- A nonempty connected space with at most two points has a dispersion point. -/
theorem dispersion_of_card_le_two {X : Type*} [TopologicalSpace X] [Finite X]
    [Nonempty X] [PreconnectedSpace X] (hcard : Nat.card X ≤ 2) : HasDispersionPoint X := by
  constructor
  obtain ⟨p⟩ := ‹Nonempty X›
  refine ⟨p, fun s hs _ ↦ ?_⟩
  have hn : ({p}ᶜ : Set X).ncard ≤ 1 := by rw [ncard_compl, ncard_singleton]; omega
  exact (ncard_le_one_iff_subsingleton.mp hn).anti hs

/-- An indiscrete space with three points has no dispersion point. -/
theorem indiscrete_three_not_dispersion : ¬ HasDispersionPoint (WithTopology (Fin 3) ⊤) := by
  intro h
  obtain ⟨p, hp⟩ := subsingleton_compl_of_indiscrete_dispersion h
  have hn := ncard_le_one_iff_subsingleton.mpr hp
  rw [ncard_compl, ncard_singleton, Nat.card_congr (WithTopology.equiv (Fin 3) ⊤)] at hn
  norm_num at hn

/-- The three-point indiscrete space is biconnected. -/
theorem indiscrete_three_biconnected : BiconnectedSpace (WithTopology (Fin 3) ⊤) :=
  biconnected_of_card_le_three (by rw [Nat.card_congr (WithTopology.equiv (Fin 3) ⊤)]; norm_num)

/-- The two-point indiscrete space has a dispersion point. -/
theorem indiscrete_pair_dispersion : HasDispersionPoint (WithTopology Bool ⊤) :=
  dispersion_of_card_le_two (by rw [Nat.card_congr (WithTopology.equiv Bool ⊤)]; norm_num)

/-- Four distinct points suffice to refute biconnectedness in an indiscrete space. -/
theorem indiscrete_not_biconnected_of_injective_fin_four {X : Type*} [TopologicalSpace X]
    [IndiscreteTopology X] (f : Fin 4 → X) (hf : Function.Injective f) :
    ¬ BiconnectedSpace X := by
  apply not_biconnectedSpace_of_partition (s := {f 0, f 1}) (t := {f 0, f 1}ᶜ)
    (isPreconnected_of_indiscrete _) (isPreconnected_of_indiscrete _)
    disjoint_compl_right (union_compl_self _)
  · intro h
    have he := hf (h (show f 0 ∈ ({f 0, f 1} : Set X) by simp)
      (show f 1 ∈ ({f 0, f 1} : Set X) by simp))
    norm_num at he
  · intro h
    have h2 : f 2 ∈ ({f 0, f 1}ᶜ : Set X) := by simp [hf.eq_iff]
    have h3 : f 3 ∈ ({f 0, f 1}ᶜ : Set X) := by simp [hf.eq_iff]
    have he := hf (h h2 h3)
    norm_num at he

/-- The countably infinite indiscrete space is not biconnected. -/
theorem indiscrete_naturals_not_biconnected : ¬ BiconnectedSpace (WithTopology ℕ ⊤) :=
  indiscrete_not_biconnected_of_injective_fin_four
    (fun i ↦ (WithTopology.equiv ℕ ⊤).symm i.val)
    ((WithTopology.equiv ℕ ⊤).symm.injective.comp Fin.val_injective)

/-- The indiscrete real line is not biconnected. -/
theorem indiscrete_reals_not_biconnected : ¬ BiconnectedSpace (WithTopology ℝ ⊤) :=
  indiscrete_not_biconnected_of_injective_fin_four
    (fun i ↦ (WithTopology.equiv ℝ ⊤).symm (i.val : ℝ))
    ((WithTopology.equiv ℝ ⊤).symm.injective.comp (Nat.cast_injective.comp Fin.val_injective))

/-- Four ordered points yield a partition refuting biconnectedness. -/
theorem not_biconnected_of_four_ordered {X : Type*} [ConditionallyCompleteLinearOrder X]
    [DenselyOrdered X] [TopologicalSpace X] [OrderTopology X]
    {a b c d : X} (hab : a < b) (hbc : b < c) (hcd : c < d) : ¬ BiconnectedSpace X := by
  apply not_biconnectedSpace_of_partition (s := Iio c) (t := Ici c)
    isPreconnected_Iio isPreconnected_Ici
  · exact disjoint_left.mpr fun x hx hy ↦ (not_lt_of_ge hy) hx
  · exact Iio_union_Ici
  · intro h
    exact hab.ne (h (hab.trans hbc) hbc)
  · intro h
    exact hcd.ne (h (show c ∈ Ici c from le_rfl) hcd.le)

/-- The closed unit interval is not biconnected. -/
theorem unitInterval_not_biconnected : ¬ BiconnectedSpace unitInterval := by
  apply not_biconnected_of_four_ordered
    (a := (0 : unitInterval)) (b := ⟨1 / 3, by constructor <;> norm_num⟩)
    (c := ⟨2 / 3, by constructor <;> norm_num⟩) (d := 1)
  all_goals change (_ : ℝ) < _; norm_num

/-- Nontrivial densely ordered conditionally complete orders are not biconnected. -/
theorem not_biconnected_of_dense_complete_order {X : Type*}
    [ConditionallyCompleteLinearOrder X] [DenselyOrdered X] [Nontrivial X]
    [TopologicalSpace X] [OrderTopology X] : ¬ BiconnectedSpace X := by
  obtain ⟨a, d, had⟩ := exists_pair_lt X
  obtain ⟨b, hab, hbd⟩ := exists_between had
  obtain ⟨c, hbc, hcd⟩ := exists_between hbd
  exact not_biconnected_of_four_ordered hab hbc hcd

/-- The long ray is not biconnected. -/
theorem longRay_not_biconnected : ¬ BiconnectedSpace LongRay :=
  not_biconnected_of_dense_complete_order

/-- The open long ray is not biconnected. -/
theorem openLongRay_not_biconnected : ¬ BiconnectedSpace OpenLongRay :=
  not_biconnected_of_dense_complete_order

/-- The long line is not biconnected. -/
theorem longLine_not_biconnected : ¬ BiconnectedSpace LongLine :=
  not_biconnected_of_dense_complete_order

/-- The closed long ray is not biconnected. -/
theorem closedLongRay_not_biconnected : ¬ BiconnectedSpace (OnePoint LongRay) := by
  intro h
  have ht := (Homeomorph.biconnectedSpace_iff ClosedLongRay.homeomorphWithTop).mp h
  exact not_biconnected_of_dense_complete_order ht

/-- The Sierpiński space has a dispersion point. -/
theorem sierpinski_dispersion : HasDispersionPoint Prop := by
  let := Sierpinski.pathPreconnectedSpace
  exact dispersion_of_card_le_two (by norm_num)

/-- The open extension of an indiscrete pair is biconnected. -/
theorem openExtensionPair_biconnected : BiconnectedSpace (OpenExtension (WithTopology Bool ⊤)) := by
  let : Finite (OpenExtension (WithTopology Bool ⊤)) := by
    unfold OpenExtension; infer_instance
  apply biconnected_of_card_le_three
  change Nat.card (Option (WithTopology Bool ⊤)) ≤ 3
  rw [Finite.card_option, Nat.card_congr (WithTopology.equiv Bool ⊤)]
  norm_num

/-- The closed extension of an indiscrete pair is biconnected. -/
theorem closedExtensionPair_biconnected :
    BiconnectedSpace (ClosedExtension (WithTopology Bool ⊤)) := by
  apply biconnected_of_card_le_three
  change Nat.card (Option (WithTopology Bool ⊤)) ≤ 3
  rw [Finite.card_option, Nat.card_congr (WithTopology.equiv Bool ⊤)]
  norm_num

end DispersionExamples
end TopologyByExample
