/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

-- From openai/math at 231fff3d84657fd4e36282e32c099d048bbe6b68.
-- Modified for Lean Pool.

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
public import Mathlib.Topology.Order.Compact

/-!
# Labelled bin-packing instances and covers

This module defines rational item sizes, labelled packings and feasible fractional configuration
covers. It also relates raw rational input to the positive, capacity-bounded model.
-/

@[expose] public section

namespace OAI

noncomputable section

namespace BinPackingGap

open scoped BigOperators

/-- A finite collection of labelled items with positive rational sizes at most one. -/
structure Instance where
  /-- The number of distinct item labels in the instance. -/
  n : ℕ
  /-- The rational size assigned to each item label. -/
  size : Fin n → ℚ
  size_pos : ∀ i, 0 < size i
  size_le_one : ∀ i, size i ≤ 1

namespace Instance

/-- The finite type of item labels for an instance. -/
abbrev Item (I : Instance) := Fin I.n

end Instance

/-- An assignment of every labelled item to a unit-capacity bin. -/
structure Packing (I : Instance) (b : ℕ) where
  /-- The bin chosen for each labelled item. -/
  assignment : I.Item → Fin b
  capacity : ∀ j, (∑ i, if assignment i = j then I.size i else 0) ≤ 1

/-- Whether the instance fits in the given bin budget. -/
def HasPacking (I : Instance) (b : ℕ) : Prop := Nonempty (Packing I b)

/-- A feasible packing using one bin for each labelled item. -/
def singletonPacking (I : Instance) : Packing I I.n where
  assignment i := i
  capacity j := by
    have hsum : (∑ i, if i = j then I.size i else 0) = I.size j := by
      calc
        (∑ i, if i = j then I.size i else 0) =
            (if j = j then I.size j else 0) :=
          Finset.sum_eq_single j (fun i _ hij => ite_eq_right hij)
            (fun h => False.elim (h (Finset.mem_univ _)))
        _ = I.size j := ite_eq_left rfl
    rw [hsum]
    exact I.size_le_one j

theorem exists_packing (I : Instance) : ∃ b, HasPacking I b :=
  ⟨I.n, ⟨singletonPacking I⟩⟩

/-- The least bin budget admitting a feasible packing. -/
noncomputable def opt (I : Instance) : ℕ := by
  classical
  exact Nat.find (exists_packing I)

/-- A subset of labelled items whose total size does not exceed one bin. -/
def IndividualConfiguration (I : Instance) :=
  {H : Finset I.Item // ∑ i ∈ H, I.size i ≤ 1}

noncomputable instance (I : Instance) : Fintype (IndividualConfiguration I) :=
  inferInstanceAs (Fintype {H : Finset I.Item // ∑ i ∈ H, I.size i ≤ 1})

/-- A numerical size actually occurring in the instance. -/
def NumericalSize (I : Instance) := ↥(Finset.univ.image I.size)

instance (I : Instance) : Fintype (NumericalSize I) :=
  inferInstanceAs (Fintype ↥(Finset.univ.image I.size))

namespace NumericalSize

variable {I : Instance}

theorem positive (s : NumericalSize I) : 0 < s.val := by
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp s.property
  rw [← hi]
  exact I.size_pos i

/-- The number of labelled items with the specified numerical size. -/
def multiplicity (s : NumericalSize I) : ℕ :=
  (Finset.univ.filter fun i : I.Item => I.size i = s.val).card

/-- A strict natural bound on how many copies of this size can fit in one bin. -/
def capacityBound (s : NumericalSize I) : ℕ :=
  Classical.choose (exists_nat_gt (1 / s.val))

theorem capacityBound_spec (s : NumericalSize I) : 1 / s.val < (s.capacityBound : ℚ) :=
  Classical.choose_spec (exists_nat_gt (1 / s.val))

end NumericalSize

/-- An integral count profile by numerical size with total weight at most one. -/
def TypeConfiguration (I : Instance) :=
  {c : NumericalSize I → ℕ // ∑ s, s.val * (c s : ℚ) ≤ 1}

namespace TypeConfiguration

variable {I : Instance}

theorem count_lt_bound (c : TypeConfiguration I) (s : NumericalSize I) :
    c.val s < s.capacityBound := by
  have hterm : s.val * (c.val s : ℚ) ≤ ∑ t, t.val * (c.val t : ℚ) := by
    exact Finset.single_le_sum (fun t _ => mul_nonneg (le_of_lt t.positive) (Nat.cast_nonneg _))
      (Finset.mem_univ s)
  have hquot : (c.val s : ℚ) ≤ 1 / s.val := by
    apply (le_div_iff₀ s.positive).mpr
    simpa [mul_comm] using hterm.trans c.property
  have hlt := hquot.trans_lt s.capacityBound_spec
  exact_mod_cast hlt

/-- The multiplicity vector with each coordinate encoded below its capacity bound. -/
def boundedCounts (c : TypeConfiguration I) : ∀ s : NumericalSize I, Fin s.capacityBound :=
  fun s => ⟨c.val s, c.count_lt_bound s⟩

theorem boundedCounts_injective :
    Function.Injective
      (boundedCounts : TypeConfiguration I → ∀ s : NumericalSize I, Fin s.capacityBound) := by
  intro c d h
  apply Subtype.ext
  funext s
  exact congrArg Fin.val (congrFun h s)

instance : Finite (TypeConfiguration I) := by
  classical
  exact Finite.of_injective boundedCounts boundedCounts_injective

instance : Fintype (TypeConfiguration I) := Fintype.ofFinite _

end TypeConfiguration

namespace FractionalCover

open Set
variable {I C : Type*} [Fintype I] [Fintype C]

/-- Nonnegative configuration weights that cover each item or size demand. -/
def Feasible (a : C → I → ℝ) (d : I → ℝ) (w : C → ℝ) : Prop :=
  (∀ c, 0 ≤ w c) ∧ ∀ i, d i ≤ ∑ c, a c i * w c

/-- The total mass of the fractional configuration weights. -/
def objective (w : C → ℝ) : ℝ := ∑ c, w c

/-- The set of costs attained by feasible fractional covers. -/
def objectiveSet (a : C → I → ℝ) (d : I → ℝ) : Set ℝ :=
  {v | ∃ w, Feasible a d w ∧ objective w = v}

/-- The infimum of the feasible costs of a configuration cover. -/
def value (a : C → I → ℝ) (d : I → ℝ) : ℝ :=
  sInf (objectiveSet a d)

end FractionalCover

/-- The incidence coefficient of an item in a labelled configuration. -/
def individualMatrix (I : Instance) (H : IndividualConfiguration I) (i : I.Item) : ℝ :=
  if i ∈ H.val then 1 else 0

/-- The configuration linear programming value using one demand per labelled item. -/
def individualLP (I : Instance) : ℝ :=
  FractionalCover.value (individualMatrix I) (fun _ => 1)

/-- The multiplicity of a size in a type configuration, as a coverage coefficient. -/
def typeMatrix (I : Instance) (c : TypeConfiguration I) (s : NumericalSize I) : ℝ :=
  c.val s

/-- The configuration linear programming value using demand by numerical size. -/
def typeLP (I : Instance) : ℝ :=
  FractionalCover.value (typeMatrix I) (fun s => (s.multiplicity : ℝ))

/-- A list of item sizes represented by natural numerator-denominator pairs. -/
abbrev RawInstance := List (ℕ × ℕ)

namespace RawInstance

/-- Every raw size has a positive numerator at most its denominator. -/
def Valid (r : RawInstance) : Prop :=
  ∀ q ∈ r, 0 < q.1 ∧ q.1 ≤ q.2

/-- Interprets a raw pair as a rational item size. -/
def ratValue (q : ℕ × ℕ) : ℚ := (q.1 : ℚ) / (q.2 : ℚ)

theorem den_pos {r : RawInstance} (hr : r.Valid) {q : ℕ × ℕ} (hq : q ∈ r) :
    0 < q.2 := lt_of_lt_of_le (hr q hq).1 (hr q hq).2

/-- The labelled instance represented by a valid raw list of sizes. -/
def toInstance (r : RawInstance) (hr : r.Valid) : Instance where
  n := r.length
  size i := ratValue (r.get i)
  size_pos i := div_pos (Nat.cast_pos.mpr (hr _ (List.get_mem r i)).1)
    (Nat.cast_pos.mpr (den_pos hr (List.get_mem r i)))
  size_le_one i := (div_le_one₀ (Nat.cast_pos.mpr (den_pos hr (List.get_mem r i)))).mpr
    (Nat.cast_le.mpr (hr _ (List.get_mem r i)).2)

end RawInstance

/-- A bin count and one integer bin index per item in list order. -/
structure RawPacking where
  /-- The number of bins available to the raw assignment. -/
  bins : ℕ
  /-- The bin index for each item in the raw list. -/
  assignments : List ℕ

namespace RawPacking

/-- The total rational load of one bin in the raw assignment. -/
def load (r : RawInstance) (a : List ℕ) (j : ℕ) : ℚ :=
  ((r.zip a).map fun qa =>
    if qa.2 = j then RawInstance.ratValue qa.1 else 0).sum

/-- The raw assignment has the right length, valid indices, and unit-capacity loads. -/
def Feasible (r : RawInstance) (p : RawPacking) : Prop :=
  p.assignments.length = r.length ∧
  (∀ j ∈ p.assignments, j < p.bins) ∧
  ∀ j < p.bins, load r p.assignments j ≤ 1

end RawPacking

end BinPackingGap

end

end OAI
