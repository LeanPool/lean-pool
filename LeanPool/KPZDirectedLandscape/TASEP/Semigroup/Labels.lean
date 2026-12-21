/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.TASEP.Law.Defs
import LeanPool.KPZDirectedLandscape.TASEP.Law.Defs2
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Splitting the independent TASEP labels

The order-preserving split takes the first block and then the second block of
the original vector. Singleton masses identify the split law as a product.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal Topology

namespace KPZDirectedLandscape.TASEP

open Classical in
/-- The uniform independent label vector conditional on the number of attempts. -/
noncomputable def semigroupLabelMeasure {N : ℕ} (hN : 0 < N) (k : ℕ) :
    Measure (Fin k → Fin N) :=
  letI : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  Measure.pi fun _ => (PMF.uniformOfFintype (Fin N)).toMeasure

open Classical in
/-- Split the vector at the boundary between the two intervals of attempts. -/
def semigroupSplitLabels {N k l : ℕ} (a : Fin (k + l) → Fin N) :
    (Fin k → Fin N) × (Fin l → Fin N) :=
  (fun i => a (finSumFinEquiv (Sum.inl i)), fun i => a (finSumFinEquiv (Sum.inr i)))

open Classical in
private theorem split_labels_append {N k l : ℕ} (a : Fin k → Fin N) (b : Fin l → Fin N) :
    semigroupSplitLabels (Fin.append a b) = (a, b) := by
  apply Prod.ext
  · funext i
    exact Fin.append_left a b i
  · funext i
    exact Fin.append_right a b i

open Classical in
private theorem split_labels_injective {N k l : ℕ} :
    Function.Injective (@semigroupSplitLabels N k l) := by
  intro a b hab
  funext i
  obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective i
  cases j with
  | inl j => exact congrFun (congrArg Prod.fst hab) j
  | inr j => exact congrFun (congrArg Prod.snd hab) j

open Classical in
theorem semigroup_foldl_split {N k l : ℕ} (y : Config N) (a : Fin (k + l) → Fin N) :
    (List.ofFn a).foldl attempt y =
      (List.ofFn (semigroupSplitLabels a).2).foldl attempt
        ((List.ofFn (semigroupSplitLabels a).1).foldl attempt y) := by
  have ha : Fin.append (semigroupSplitLabels a).1 (semigroupSplitLabels a).2 = a :=
    Fin.append_castAdd_natAdd
  conv_lhs => rw [← ha, List.ofFn_fin_append, List.foldl_append]

open Classical in
theorem semigroup_label_map_split {N : ℕ} (hN : 0 < N) (k l : ℕ) :
    (semigroupLabelMeasure hN (k + l)).map semigroupSplitLabels =
      (semigroupLabelMeasure hN k).prod (semigroupLabelMeasure hN l) := by
  apply Measure.ext_of_singleton
  rintro ⟨a, b⟩
  have hpre : semigroupSplitLabels ⁻¹' ({(a, b)} : Set ((Fin k → Fin N) × (Fin l → Fin N))) =
      {Fin.append a b} := by
    rw [← split_labels_injective.preimage_image ({Fin.append a b} : Set (Fin (k + l) → Fin N)),
      Set.image_singleton, split_labels_append]
  rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton _), hpre,
    ← Set.singleton_prod_singleton, Measure.prod_prod]
  simp only [semigroupLabelMeasure, law_label_vector_singleton hN, pow_add]

end KPZDirectedLandscape.TASEP
