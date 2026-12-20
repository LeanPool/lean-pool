/-
Copyright (c) 2026 Haozun Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Haozun Huang
-/
module

public import LeanPool.FonDerFlaass.MultipleOfThree.CoreParity
public import LeanPool.FonDerFlaass.MultipleOfThree.CoreSums

/-! # Outer Expand -/

@[expose] public section

open Finset
open scoped BigOperators
noncomputable section
namespace Fdf

variable {V : Type}

open scoped Classical in
/-- The number of vertices in `A` missing an edge from the exterior vertex `z`. -/
def outerMiss (R : V → V → Prop) (A : Finset V) (z : V) : ℤ :=
  (A.card : ℤ) - deg R A z

open scoped Classical in
/-- Count the vertices where two exterior vertices have different adjacency into `U`. -/
def outerDiff (R : V → V → Prop) (U : Finset V) (z w : V) : ℤ :=
  ∑ v ∈ U, bit (¬ (R z v ↔ R w v))

open scoped Classical in
/-- The exterior pair contribution obtained from the adjacency difference and the pair relation.
-/
def outerPair (R : V → V → Prop) (U : Finset V) (n r : ℤ) (z w : V) : ℤ :=
  if R z w then n + r - outerDiff R U z w else outerDiff R U z w

open scoped Classical in
/-- The exterior point contribution from weighted missing degrees and their squared difference.
-/
def outerPoint (R : V → V → Prop) (A B : Finset V) (n α β : ℤ) (z : V) : ℤ :=
  (n + α - β) * outerMiss R A z + (n - α + β) * outerMiss R B z-
    (outerMiss R A z - outerMiss R B z) ^ 2

open scoped Classical in
/-- The shadow functional written for the exterior bound. -/
def outerU3 (R : V → V → Prop) (S : Finset V) (n : ℤ) : ℤ :=
  3 * squares R S - 3 * n * arcs R S - 2 * tri6 R S - 6 * n ^ 3

open scoped Classical in
/-- The relation on the two designated parts has every cross edge and no internal edges. -/
def outerPerfectAB (R : V → V → Prop) (A B : Finset V) : Prop :=
  (∀ u ∈ A, ∀ v ∈ A, ¬R u v) ∧
    (∀ u ∈ B, ∀ v ∈ B, ¬R u v) ∧
    (∀ u ∈ A, ∀ v ∈ B, R u v)

open scoped Classical in
private theorem outerSym {R : V → V → Prop} (hR : symm0 R) (u v : V) :
    R u v ↔ R v u := ⟨hR.2 u v, hR.2 v u⟩

open scoped Classical in
private theorem outerBitSym {R : V → V → Prop} (hR : symm0 R) (u v : V) :
    bit (R u v) = bit (R v u) := by rw [propext (outerSym hR u v)]

open scoped Classical in
private def outerOddFun (R : V → V → Prop) (u v w : V) : ℤ :=
  coreOddBit (R u v) (R u w) (R v w)

open scoped Classical in
private theorem outer_odd12 {R : V → V → Prop} (hR : symm0 R) :
    ∀ u v w, outerOddFun R u v w = outerOddFun R v u w := by
  intro u v w
  unfold outerOddFun
  rw [propext (outerSym hR v u)]
  rw [coreOddBit_eq, coreOddBit_eq]
  ring

open scoped Classical in
private theorem outer_odd23 {R : V → V → Prop} (hR : symm0 R) :
    ∀ u v w, outerOddFun R u v w = outerOddFun R u w v := by
  intro u v w
  unfold outerOddFun
  rw [propext (outerSym hR w v)]
  rw [coreOddBit_eq, coreOddBit_eq]
  ring

open scoped Classical in
private theorem outer_odd_cell {R : V → V → Prop} (hR : symm0 R)
    (A B : Finset V) (z : V) (p : Prop)
    (hP : ∀ u ∈ A, ∀ v ∈ B, R u v ↔ p) :
    corePairSum (fun u v => outerOddFun R u v z) A B =
      bit p * (A.card : ℤ) * (B.card : ℤ) +
       (1 - 2 * bit p) * ((B.card : ℤ) * deg R A z + (A.card : ℤ) * deg R B z -
         2 * deg R A z * deg R B z) := by
  have he (u : V) (hu : u ∈ A) (v : V) (hv : v ∈ B) :
      outerOddFun R u v z = bit p + (1 - 2 * bit p)*
        (bit (R z u) + bit (R z v) - 2 * (bit (R z u) * bit (R z v))) := by
    unfold outerOddFun
    rw [propext (hP u hu v hv), propext (outerSym hR u z), propext (outerSym hR v z)]
    rw [coreOddBit_eq]
    ring
  unfold corePairSum
  simp_rw [Finset.sum_congr rfl (fun u hu => Finset.sum_congr rfl (fun v hv => he u hu v hv))]
  simp only [sum_add_distrib, sum_sub_distrib, ←mul_sum, ←sum_mul, sum_const, nsmul_eq_mul]
  unfold deg
  ring

open scoped Classical in
private theorem outer_odd_one {R : V → V → Prop} (hR : symm0 R)
    (A B : Finset V) (hd : Disjoint A B) (hp : outerPerfectAB R A B) (z : V) :
    corePairSum (fun u v => outerOddFun R u v z) (A ∪ B) (A ∪ B) =
      2 * ((outerMiss R A z) * ((A.card : ℤ) - outerMiss R A z) +
          (outerMiss R B z) * ((B.card : ℤ) - outerMiss R B z) +
          ((A.card : ℤ) - outerMiss R A z) * ((B.card : ℤ) - outerMiss R B z) +
          outerMiss R A z * outerMiss R B z) := by
  rw [corePairSum_union _ (fun u v => outer_odd12 hR u v z) A B hd]
  rw [outer_odd_cell hR A A z False (fun u hu v hv => iff_false_intro (hp.1 u hu v hv)),
      outer_odd_cell hR A B z True (fun u hu v hv => iff_true_intro (hp.2.2 u hu v hv)),
      outer_odd_cell hR B B z False (fun u hu v hv => iff_false_intro (hp.2.1 u hu v hv))]
  simp [bit, outerMiss]
  ring

open scoped Classical in
private theorem outer_odd_core {R : V → V → Prop} (hR : symm0 R)
    (A B : Finset V) (hd : Disjoint A B) (hp : outerPerfectAB R A B) :
    coreTripleSum (outerOddFun R) (A ∪ B) (A ∪ B) (A ∪ B) = 0 := by
  have htype (u v : V) (hu : u ∈ A ∪ B) (hv : v ∈ A ∪ B) :
      R u v ↔ ¬ (u ∈ A ↔ v ∈ A) := by
    rw [mem_union] at hu hv
    rcases hu with hu | hu <;> rcases hv with hv | hv
    · simp [hu, hv, hp.1 u hu v hv]
    · have hvn : v ∉ A := fun h => (Finset.disjoint_left.mp hd h hv).elim
      simp [hu, hvn, hp.2.2 u hu v hv]
    · have hun : u ∉ A := fun h => (Finset.disjoint_left.mp hd h hu).elim
      simp [hun, hv, hR.2 _ _ (hp.2.2 v hv u hu)]
    · have hun : u ∉ A := fun h => (Finset.disjoint_left.mp hd h hu).elim
      have hvn : v ∉ A := fun h => (Finset.disjoint_left.mp hd h hv).elim
      simp [hun, hvn, hp.2.1 u hu v hv]
  unfold coreTripleSum
  apply sum_eq_zero
  intro u hu
  apply sum_eq_zero
  intro v hv
  apply sum_eq_zero
  intro w hw
  unfold outerOddFun
  rw [propext (htype u v hu hv), propext (htype u w hu hw), propext (htype v w hv hw)]
  by_cases h1 : u ∈ A <;> by_cases h2 : v ∈ A <;> by_cases h3 : w ∈ A <;>
    norm_num [coreOddBit, bit, h1, h2, h3]

open scoped Classical in
private theorem outer_odd_two (R : V → V → Prop) (U : Finset V) (n r : ℤ)
    (hU : (U.card : ℤ) = 2 * n + r) (z w : V) :
    (∑ v ∈ U, outerOddFun R z w v) - n * bit (R z w) =
      outerPair R U n r z w := by
  by_cases hp : R z w
  · have he (v : V) : outerOddFun R z w v =
        1 - bit (¬(R z v ↔ R w v)) := by
      by_cases hq : R z v <;> by_cases hr : R w v <;>
        norm_num [outerOddFun, coreOddBit, bit, hp, hq, hr]
    simp [he, sum_sub_distrib, outerPair, outerDiff, bit, hp, hU]
    ring
  · have he (v : V) : outerOddFun R z w v =
        bit (¬(R z v ↔ R w v)) := by
      by_cases hq : R z v <;> by_cases hr : R w v <;>
        norm_num [outerOddFun, coreOddBit, bit, hp, hq, hr]
    simp [he, outerPair, outerDiff, bit, hp]

open scoped Classical in
theorem outer_expand {R : V → V → Prop} (hR : symm0 R)
    (A B C : Finset V) (hAB : Disjoint A B) (hUC : Disjoint (A ∪ B) C)
    (n α β r : ℤ) (ha : (A.card : ℤ) = n + α) (hb : (B.card : ℤ) = n + β)
    (hc : (C.card : ℤ) = n - r) (hr : r = α + β) (hp : outerPerfectAB R A B) :
    2 * (3 * r * α * β - outerU3 R (A ∪ B ∪ C) n) =
      6 * (∑ z ∈ C, outerPoint R A B n α β z) +
      3 * (∑ z ∈ C, ∑ w ∈ C, outerPair R (A ∪ B) n r z w) + coreOdd6 R C := by
  let U := A ∪ B
  let T := U ∪ C
  have hU : (U.card : ℤ) = 2 * n + r := by
    dsimp [U]
    rw [Finset.card_union_of_disjoint hAB, Nat.cast_add, ha, hb, hr]
    ring
  have hT : (T.card : ℤ) = 3 * n := by
    dsimp [T]
    rw [Finset.card_union_of_disjoint hUC, Nat.cast_add, hU, hc]
    ring
  have h1 : 2 * outerU3 R T n = 3 * n * arcs R T - coreOdd6 R T - 12 * n ^ 3 := by
    rw [coreOdd6_eq hR, hT]
    unfold outerU3
    ring
  have hArc : arcs R T = 2 * (A.card : ℤ) * (B.card : ℤ) +
      2 * (∑ z ∈ C, (deg R A z + deg R B z)) + arcs R C := by
    change corePairSum (fun u v => bit (R u v)) T T = _
    rw [corePairSum_union _ (outerBitSym hR) U C hUC]
    rw [corePairSum_swap _ (outerBitSym hR) U C]
    have hAA : corePairSum (fun u v => bit (R u v)) A A = 0 := by
      unfold corePairSum
      exact sum_eq_zero fun u hu => sum_eq_zero fun v hv => by simp [bit, hp.1 u hu v hv]
    have hBB : corePairSum (fun u v => bit (R u v)) B B = 0 := by
      unfold corePairSum
      exact sum_eq_zero fun u hu => sum_eq_zero fun v hv => by simp [bit, hp.2.1 u hu v hv]
    have hX : corePairSum (fun u v => bit (R u v)) A B = (A.card : ℤ) * (B.card : ℤ) := by
      unfold corePairSum
      calc
        _ = ∑ _u ∈ A, ∑ _v ∈ B, (1 : ℤ) :=
          sum_congr rfl fun u hu => sum_congr rfl fun v hv => by simp [bit, hp.2.2 u hu v hv]
        _ = _ := by simp
    dsimp [U]
    rw [corePairSum_union _ (outerBitSym hR) A B hAB, hAA, hBB, hX]
    unfold corePairSum arcs deg
    simp only [sum_union hAB]
    ring
  have hOdd : coreOdd6 R T =
      3 * coreTripleSum (outerOddFun R) U U C+
      3 * coreTripleSum (outerOddFun R) C C U + coreOdd6 R C := by
    change coreTripleSum (outerOddFun R) (U ∪ C) (U ∪ C) (U ∪ C) = _
    rw [coreTripleSum_union _ (outer_odd12 hR) (outer_odd23 hR) U C hUC]
    rw [outer_odd_core hR A B hAB hp, zero_add]
    rfl
  have hPair : coreTripleSum (outerOddFun R) C C U - n * arcs R C =
      ∑ z ∈ C, ∑ w ∈ C, outerPair R U n r z w := by
    unfold coreTripleSum arcs deg
    simp only [mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun z _ => sum_congr rfl fun w _ => outer_odd_two R U n r hU z w
  have hPoint :
      coreTripleSum (outerOddFun R) U U C -
        2 * n * (∑ z ∈ C, (deg R A z + deg R B z)) =
      2 * (∑ z ∈ C, outerPoint R A B n α β z) +
        2 * (C.card : ℤ) * ((A.card : ℤ) * (B.card : ℤ) - n * ((A.card : ℤ) + (B.card : ℤ))) := by
    have hcomm : coreTripleSum (outerOddFun R) U U C =
        ∑ z ∈ C, corePairSum (fun u v => outerOddFun R u v z) U U := by
      unfold coreTripleSum corePairSum
      calc
        _ = ∑ u ∈ U, ∑ z ∈ C, ∑ v ∈ U, outerOddFun R u v z :=
          sum_congr rfl fun _ _ => sum_comm
        _ = _ := sum_comm
    rw [hcomm]
    simp only [mul_sum, ← sum_sub_distrib]
    rw [show 2 * (C.card : ℤ) * ((A.card : ℤ) * (B.card : ℤ) - n * ((A.card : ℤ) + (B.card : ℤ))) =
      ∑ _z ∈ C, 2 * ((A.card : ℤ) * (B.card : ℤ) - n * ((A.card : ℤ) + (B.card : ℤ))) by
        simp [sum_const]
        ring]
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro z _
    rw [outer_odd_one hR A B hAB hp z]
    unfold outerPoint outerMiss
    rw [ha, hb]
    ring
  change 2 * (3 * r * α * β - outerU3 R T n) = _
  rw [hArc] at h1
  rw [hOdd] at h1
  rw [ha, hb] at h1
  rw [ha, hb, hc] at hPoint
  subst r
  nlinarith only [h1, hPair, hPoint]

end Fdf
