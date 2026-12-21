/-
Copyright (c) 2026 Haozun Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Haozun Huang
-/
module

public import LeanPool.FonDerFlaass.AllOrders.ShiftedCore
public import LeanPool.FonDerFlaass.MultipleOfThree.CoreOuterCompat
public import LeanPool.FonDerFlaass.MultipleOfThree.OuterCompress

/-!
# Core repair on a set of size 3t + 2s

The sides have sizes `t + α` and `t + β`. We count odd triples in the
repaired shadow according to the number of exterior vertices. The original
shadow and the repaired one agree on all links incident with the exterior.
-/

@[expose] public section

open Finset Fdf
open scoped BigOperators
noncomputable section

namespace FonDerFlaassV2

variable {V : Type}

open scoped Classical in
/-- Six times the exterior contribution, with all pairs and triples ordered. -/
def shiftedExterior6 (R : V → V → Prop) (A B C : Finset V) (t α β : ℤ) : ℤ :=
  6 * (∑ z ∈ C, outerPoint R A B t α β z) +
  3 * (∑ z ∈ C, ∑ w ∈ C, outerPair R (A ∪ B) t (α + β) z w) + coreOdd6 R C

open scoped Classical in
private def oddTriple (R : V → V → Prop) (x y z : V) :=
  coreOddBit (R x y) (R x z) (R y z)

open scoped Classical in
private theorem side_iff {A B : Finset V} (hd : Disjoint A B) {u : V} (hu : u ∈ A ∪ B) :
    u ∈ B ↔ u ∉ A := by
  rw [mem_union] at hu
  exact ⟨fun hb ha => disjoint_left.mp hd ha hb, fun ha => hu.resolve_left ha⟩

open scoped Classical in
private theorem repaired_inside (R : V → V → Prop) {A B : Finset V} (hd : Disjoint A B) :
    coreTripleSum (oddTriple (coreFix R A B)) (A ∪ B) (A ∪ B) (A ∪ B) = 0 := by
  refine sum_eq_zero fun u hu => sum_eq_zero fun v hv => sum_eq_zero fun w hw => ?_
  unfold oddTriple
  rw [coreFix_ii R hu hv, coreFix_ii R hu hw, coreFix_ii R hv hw]
  by_cases hau : u ∈ A <;> by_cases hav : v ∈ A <;> by_cases haw : w ∈ A <;>
    simp [coreCut, side_iff hd hu, side_iff hd hv, side_iff hd hw, hau, hav, haw,
      coreOddBit, Fdf.bit]

-- Reverse the adjacency bit on side B. For one exterior vertex the parity
-- becomes the indicator that the two resulting bits are distinct.
open scoped Classical in
private theorem repaired_one {R : V → V → Prop} (hs : symm0 R) {A B : Finset V}
    (hd : Disjoint A B) (t α β : ℤ) (ha : (A.card : ℤ) = t + α) (hb : (B.card : ℤ) = t + β)
    {z : V} (hz : z ∉ A ∪ B) :
    corePairSum (fun u v => oddTriple (coreFix R A B) u v z) (A ∪ B) (A ∪ B) =
      2 * outerPoint R A B t α β z + 2 * t * (deg R A z + deg R B z) +
      2 * ((t + α) * (t + β) - t * (2 * t + α + β)) := by
  let q (u : V) := if u ∈ A then bit (R z u) else 1 - bit (R z u)
  have hsum : ∑ u ∈ A ∪ B, q u = deg R A z + (B.card : ℤ) - deg R B z := by
    have hA : ∑ u ∈ A, q u = deg R A z :=
      sum_congr rfl fun u hu => ite_eq_left hu
    have hB : ∑ u ∈ B, q u = ∑ u ∈ B, (1 - bit (R z u)) :=
      sum_congr rfl fun u hu => ite_eq_right fun h => disjoint_left.mp hd h hu
    rw [sum_union hd, hA, hB, sum_sub_distrib, sum_const, nsmul_eq_mul]
    unfold deg
    ring
  have hlocal (u : V) (hu : u ∈ A ∪ B) (v : V) (hv : v ∈ A ∪ B) :
      oddTriple (coreFix R A B) u v z = q u + q v - 2 * (q u * q v) := by
    unfold oddTriple
    rw [coreFix_ii R hu hv, coreFix_out_right R hz, coreFix_out_right R hz,
      show R u z ↔ R z u from ⟨hs.2 u z, hs.2 z u⟩,
      show R v z ↔ R z v from ⟨hs.2 v z, hs.2 z v⟩, coreOddBit_eq]
    by_cases hau : u ∈ A <;> by_cases hav : v ∈ A <;>
      simp [q, coreCut, side_iff hd hu, side_iff hd hv, hau, hav,
        show bit True = 1 by simp [Fdf.bit], show bit False = 0 by simp [Fdf.bit]] <;> ring
  calc
    _ = ∑ u ∈ A ∪ B, ∑ v ∈ A ∪ B, (q u + q v - 2 * (q u * q v)) :=
      sum_congr rfl fun u hu => sum_congr rfl fun v hv => hlocal u hu v hv
    _ = _ := by
      simp only [sum_sub_distrib, sum_add_distrib, sum_const, nsmul_eq_mul,
        ← mul_sum, ← sum_mul, hsum, card_union_of_disjoint hd, Nat.cast_add]
      unfold outerPoint outerMiss
      rw [ha, hb]
      ring

open scoped Classical in
private theorem repaired_two (R : V → V → Prop) {A B : Finset V}
    (t α β : ℤ) (hU : ((A ∪ B).card : ℤ) = 2 * t + (α + β))
    {z w : V} (hz : z ∉ A ∪ B) (hw : w ∉ A ∪ B) :
    (∑ u ∈ A ∪ B, oddTriple (coreFix R A B) z w u) - t * bit (R z w) =
      outerPair R (A ∪ B) t (α + β) z w := by
  have hlocal (u : V) : oddTriple (coreFix R A B) z w u =
      if R z w then 1 - bit (¬(R z u ↔ R w u)) else bit (¬(R z u ↔ R w u)) := by
    unfold oddTriple
    rw [coreFix_out_left R hz, coreFix_out_left R hz, coreFix_out_left R hw]
    by_cases h : R z w <;> by_cases h1 : R z u <;> by_cases h2 : R w u <;>
      norm_num [coreOddBit, Fdf.bit, h, h1, h2]
  by_cases h : R z w <;>
    simp [hlocal, h, outerPair, outerDiff, Fdf.bit, sum_sub_distrib, hU]
  ring

open scoped Classical in
private theorem repaired_arcs {R : V → V → Prop} (hs : symm0 R) {A B C : Finset V}
    (hd : Disjoint A B) (hc : Disjoint (A ∪ B) C) :
    arcs (coreFix R A B) (A ∪ B ∪ C) = 2 * ((A.card : ℤ) * B.card) +
      2 * (∑ z ∈ C, (deg R A z + deg R B z)) + arcs R C := by
  let F (x y : V) := bit (coreFix R A B x y)
  have hsym (x y : V) : F x y = F y x := by
    have h := (coreFix_symm0 hs A B hd).2
    exact congrArg bit (propext ⟨h x y, h y x⟩)
  have hout (X : Finset V) : corePairSum F C X = ∑ z ∈ C, deg R X z :=
    sum_congr rfl fun z hz => coreFix_deg_on R X (fun h => disjoint_left.mp hc h hz)
  change corePairSum F (A ∪ B ∪ C) (A ∪ B ∪ C) = _
  rw [corePairSum_union F hsym (A ∪ B) C hc, corePairSum_swap F hsym (A ∪ B) C, hout, hout]
  change arcs (coreFix R A B) (A ∪ B) + _ + _ = _
  rw [coreFix_arcs_ii hs hd]
  simp only [arcs, deg, sum_union hd]

open scoped Classical in
private theorem repaired_odd {R : V → V → Prop} (hs : symm0 R) {A B C : Finset V}
    (hd : Disjoint A B) (hc : Disjoint (A ∪ B) C) (t α β : ℤ)
    (ha : (A.card : ℤ) = t + α) (hb : (B.card : ℤ) = t + β) :
    coreOdd6 (coreFix R A B) (A ∪ B ∪ C) =
      shiftedExterior6 R A B C t α β +
      6 * t * (∑ z ∈ C, (deg R A z + deg R B z)) +
      6 * (C.card : ℤ) * ((t + α) * (t + β) - t * (2 * t + α + β)) + 3 * t * arcs R C := by
  let U := A ∪ B
  let T := oddTriple (coreFix R A B)
  have hR := coreFix_symm0 hs A B hd
  have hU : (U.card : ℤ) = 2 * t + (α + β) := by
    dsimp [U]
    rw [card_union_of_disjoint hd, Nat.cast_add, ha, hb]
    ring
  have hout (z : V) (hz : z ∈ C) : z ∉ A ∪ B := fun hu => disjoint_left.mp hc hu hz
  have h1 : coreTripleSum T U U C =
      2 * (∑ z ∈ C, outerPoint R A B t α β z) +
      2 * t * (∑ z ∈ C, (deg R A z + deg R B z)) +
      (C.card : ℤ) * (2 * ((t + α) * (t + β) - t * (2 * t + α + β))) := by
    calc
      _ = ∑ u ∈ U, ∑ z ∈ C, ∑ v ∈ U, T u v z := sum_congr rfl fun _ _ => sum_comm
      _ = ∑ z ∈ C, ∑ u ∈ U, ∑ v ∈ U, T u v z := sum_comm
      _ = ∑ z ∈ C, (2 * outerPoint R A B t α β z + 2 * t * (deg R A z + deg R B z) +
          2 * ((t + α) * (t + β) - t * (2 * t + α + β))) :=
        sum_congr rfl fun z hz => repaired_one hs hd t α β ha hb (hout z hz)
      _ = _ := by
        simp only [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
        ring
  have h2 : coreTripleSum T C C U - t * arcs R C =
      ∑ z ∈ C, ∑ w ∈ C, outerPair R U t (α + β) z w := by
    unfold coreTripleSum arcs deg
    simp only [mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun z hz => sum_congr rfl fun w hw =>
      repaired_two R t α β hU (hout z hz) (hout w hw)
  have h3 : coreTripleSum T C C C = coreOdd6 R C := by
    refine sum_congr rfl fun z hz => sum_congr rfl fun w hw => sum_congr rfl fun x _ => ?_
    unfold T oddTriple
    rw [coreFix_out_left R (hout z hz), coreFix_out_left R (hout z hz),
      coreFix_out_left R (hout w hw)]
  change coreTripleSum T (U ∪ C) (U ∪ C) (U ∪ C) = _
  rw [coreTripleSum_union T (coreOddSymm12 hR) (coreOddSymm23 hR) U C hc,
    show coreTripleSum T U U U = 0 from repaired_inside R hd, h1, h3]
  unfold shiftedExterior6
  dsimp [U] at h2
  dsimp [U]
  linarith only [h2]

open scoped Classical in
/-- Ordered mixed parity sum with two core vertices and one exterior vertex,
shifted by the number of ordered error edges per exterior vertex. -/
def shiftedMixed4 (G : V → V → Prop) (A B C : Finset V) : ℤ :=
  coreTripleSum (coreMixBit (adj G) A B) (A ∪ B) (A ∪ B) C +
    2 * (C.card : ℤ) * err G A B

open scoped Classical in
/-- The exact change under repair, retaining the full mixed contribution. -/
theorem shiftedRepair_eq {G : V → V → Prop} (ho : oriented G)
    {A B C : Finset V} (hd : Disjoint A B) (hc : Disjoint (A ∪ B) C)
    (t s α β : ℤ) (ha : (A.card : ℤ) = t + α) (hb : (B.card : ℤ) = t + β)
    (hC : (C.card : ℤ) = t + 2 * s - (α + β)) :
    2 * shiftedH3 G (A ∪ B ∪ C) t s + shiftedExterior6 (adj G) A B C t α β +
      3 * shiftedMixed4 G A B C =
      6 * ((α + β - 2 * s) * α * β - 2 * (α + β - s) * err G A B - 2 * t * miss G A B) +
        (6 * squares (jj G A B) (A ∪ B) - 4 * tri6 (jj G A B) (A ∪ B)) := by
  have hU : ((A ∪ B).card : ℤ) = 2 * t + (α + β) := by
    rw [card_union_of_disjoint hd, Nat.cast_add, ha, hb]
    ring
  have hS : ((A ∪ B ∪ C).card : ℤ) = 3 * t + 2 * s := by
    rw [card_union_of_disjoint hc, Nat.cast_add, hU, hC]
    ring
  have hs := adj_symm0 ho
  have hpar := shiftedH3_parity ho (A ∪ B ∪ C) t s hS
  rw [hS] at hpar
  have he := coreFix_arcs_sub hs hd hc
  rw [repaired_arcs hs hd hc, core_adj_arcs ho (A ∪ B ∪ C), core_adj_arcs ho A,
    core_adj_arcs ho B, show coreMiss (adj G) A B = miss G A B from rfl, ha, hb] at he
  have hodd := coreFix_odd6_sub hs hd hc
  rw [repaired_odd hs hd hc t α β ha hb, coreOdd6_eq (coreJ_symm0 hs hd),
    coreJ_adj G A B, coreJ_arcs_adj ho hd, hU, hC] at hodd
  unfold shiftedMixed4
  rw [hC]
  have he' : 2 * arcs G A + 2 * arcs G B = 2 * err G A B - 2 * miss G A B := by
    unfold err
    ring
  have he'' := congrArg (fun x : ℤ => 3 * t * x) he
  have herr := congrArg (fun x : ℤ => 3 * t * x) he'
  linarith only [hpar, he'', herr, hodd]

open scoped Classical in
private theorem mixed_nonneg (G : V → V → Prop) (ho : oriented G)
    {A B : Finset V} (hd : Disjoint A B) (z : V) :
    0 ≤ corePairSum (fun u v => coreMixBit (adj G) A B u v z) (A ∪ B) (A ∪ B) +
      2 * err G A B := by
  rw [← coreJ_arcs_adj ho hd, ← coreJ_adj G A B]
  unfold corePairSum arcs deg
  simp only [← sum_add_distrib]
  refine sum_nonneg fun u _ => sum_nonneg fun v _ => ?_
  unfold coreMixBit
  by_cases h : coreCut A B u v <;> by_cases h' : coreJ (adj G) A B u v <;>
    by_cases h'' : adj G u z ↔ ¬adj G v z <;> norm_num [Fdf.bit, h, h', h'']

open scoped Classical in
private theorem mixed_point_cap {G : V → V → Prop} (ho : oriented G)
    {A B : Finset V} (hd : Disjoint A B) (v : ℤ) (z : V)
    (hcap : ∀ u ∈ A ∪ B, deg (jj G A B) (A ∪ B) u ≤ v) :
    4 * min (arcs G A) (arcs G B) - 4 * v * outerSmall (adj G) A B z ≤
      corePairSum (fun x y => coreMixBit (adj G) A B x y z) (A ∪ B) (A ∪ B) +
      2 * err G A B := by
  rw [← coreJ_adj G A B] at hcap
  have h := coreMixed_sharp (adj_symm0 ho) {z} hd v hcap
  rw [coreJ_adj G A B, coreJ_arcs_adj ho hd, core_adj_arcs ho A, core_adj_arcs ho B] at h
  have hmin : min (2 * arcs G A) (2 * arcs G B) = 2 * min (arcs G A) (arcs G B) := by omega
  rw [hmin] at h
  simp only [coreTripleSum, sum_singleton, card_singleton, Nat.cast_one] at h
  unfold outerSmall corePairSum
  rw [coreOuterMiss_eq, coreOuterMiss_eq]
  linarith only [h]

open scoped Classical in
theorem shiftedMixed4_lower {G : V → V → Prop} (ho : oriented G)
    {A B : Finset V} (hd : Disjoint A B) (C : Finset V) (v k : ℤ)
    (hv : 0 ≤ v) (hkm : k ≤ min (arcs G A) (arcs G B))
    (hcap : k ≤ v ∨ ∀ u ∈ A ∪ B, deg (jj G A B) (A ∪ B) u ≤ v) :
    4 * (C.card : ℤ) * k - 4 * v * (∑ z ∈ C, outerSmall (adj G) A B z) ≤
      shiftedMixed4 G A B C := by
  let F := coreMixBit (adj G) A B
  let U := A ∪ B
  have hpoint (z : V) : 4 * k - 4 * v * outerSmall (adj G) A B z ≤
      corePairSum (fun x y => F x y z) U U + 2 * err G A B := by
    rcases hcap with hkv | hc
    · by_cases hz : outerSmall (adj G) A B z = 0
      · have hg : ∀ u ∈ U, deg (jj G A B) U u ≤ (U.card : ℤ) := by
          intro u _
          exact sub_nonneg.mp (outerMiss_nonneg _ _ _)
        have h := mixed_point_cap ho hd U.card z hg
        rw [hz] at h ⊢
        change _ ≤ corePairSum (fun x y => F x y z) U U + 2 * err G A B at h
        linarith only [hkm, h]
      · have hu : 0 ≤ outerSmall (adj G) A B z :=
          le_min (outerMiss_nonneg _ _ _) (outerMiss_nonneg _ _ _)
        have h := mul_nonneg hv (show 0 ≤ outerSmall (adj G) A B z - 1 by omega)
        refine le_trans ?_ (mixed_nonneg G ho hd z)
        linarith only [h, hkv]
    · have h := mixed_point_cap ho hd v z hc
      change _ ≤ corePairSum (fun x y => F x y z) U U + 2 * err G A B at h
      linarith only [hkm, h]
  have hsum : coreTripleSum F U U C = ∑ z ∈ C, corePairSum (fun x y => F x y z) U U := by
    unfold coreTripleSum corePairSum
    calc
      _ = ∑ x ∈ U, ∑ z ∈ C, ∑ y ∈ U, F x y z := sum_congr rfl fun _ _ => sum_comm
      _ = _ := sum_comm
  have h := sum_le_sum (s := C) fun z _ => hpoint z
  simp only [sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul, ← mul_sum] at h
  change _ ≤ coreTripleSum F U U C + 2 * (C.card : ℤ) * err G A B
  rw [hsum]
  linarith only [h]

open scoped Classical in
/-- A common lower bound for the mixed term works either from a local
degree cap or by charging at most the coefficient of one missing link. -/
theorem shiftedRepair_sharp {G : V → V → Prop} (ho : oriented G)
    {A B C : Finset V} (hd : Disjoint A B) (hc : Disjoint (A ∪ B) C)
    (t s α β v k : ℤ) (ha : (A.card : ℤ) = t + α) (hb : (B.card : ℤ) = t + β)
    (hC : (C.card : ℤ) = t + 2 * s - (α + β)) (hv : 0 ≤ v) (_hk : 0 ≤ k)
    (hkm : k ≤ min (arcs G A) (arcs G B))
    (hcap : k ≤ v ∨ ∀ u ∈ A ∪ B, deg (jj G A B) (A ∪ B) u ≤ v) :
    2 * (shiftedH3 G (A ∪ B ∪ C) t s + 6 * (C.card : ℤ) * k) +
      shiftedExterior6 (adj G) A B C t α β ≤
      6 * ((α + β - 2 * s) * α * β - 2 * (α + β - s) * err G A B - 2 * t * miss G A B) +
        (6 * squares (jj G A B) (A ∪ B) - 4 * tri6 (jj G A B) (A ∪ B)) +
        12 * v * (∑ z ∈ C, outerSmall (adj G) A B z) := by
  have he := shiftedRepair_eq ho hd hc t s α β ha hb hC
  have h := shiftedMixed4_lower ho hd C v k hv hkm hcap
  linarith only [he, h]


open scoped Classical in
/-- Complete links from the exterior charge every internal edge on both sides. -/
theorem shiftedMixed4_complete {G : V → V → Prop} (ho : oriented G)
    {A B C : Finset V} (hd : Disjoint A B) (hall : ∀ z ∈ C, ∀ u ∈ A ∪ B, adj G z u) :
    shiftedMixed4 G A B C = 4 * (C.card : ℤ) * (arcs G A + arcs G B) := by
  let U := A ∪ B
  let R := adj G
  let F (u v : V) := if coreCut A B u v then (0 : ℤ) else 2 * bit (coreJ R A B u v)
  have hs := adj_symm0 ho
  have hsym (u v : V) : F u v = F v u := by
    have hj := (coreJ_symm0 hs hd).2
    unfold F
    rw [coreCut_comm A B u v,
      show coreJ R A B u v ↔ coreJ R A B v u from ⟨hj u v, hj v u⟩]
  have hA : corePairSum F A A = 2 * arcs R A := by
    unfold corePairSum arcs deg
    simp only [mul_sum]
    refine sum_congr rfl fun u hu => sum_congr rfl fun v hv => ?_
    have h : ¬coreCut A B u v :=
      fun h => h.elim (fun h => disjoint_left.mp hd hv h.2) (fun h => disjoint_left.mp hd hu h.1)
    simp only [F, ite_eq_right h, coreJ_left R hd hu hv]
  have hB : corePairSum F B B = 2 * arcs R B := by
    unfold corePairSum arcs deg
    simp only [mul_sum]
    refine sum_congr rfl fun u hu => sum_congr rfl fun v hv => ?_
    have h : ¬coreCut A B u v :=
      fun h => h.elim (fun h => disjoint_left.mp hd h.1 hu) (fun h => disjoint_left.mp hd h.2 hv)
    simp only [F, ite_eq_right h, coreJ_right R hd hu hv]
  have hAB : corePairSum F A B = 0 :=
    sum_eq_zero fun u hu => sum_eq_zero fun v hv =>
      ite_eq_left (show coreCut A B u v from Or.inl ⟨hu, hv⟩)
  have hpt (z : V) (hz : z ∈ C) :
      corePairSum (fun u v => coreMixBit R A B u v z) U U + 2 * err G A B =
        4 * (arcs G A + arcs G B) := by
    rw [← coreJ_arcs_adj ho hd, ← coreJ_adj G A B]
    calc
      _ = corePairSum F U U := by
        unfold U corePairSum arcs deg
        simp only [← sum_add_distrib]
        refine sum_congr rfl fun u hu => sum_congr rfl fun v hv => ?_
        have hu' : R u z := hs.2 z u (hall z hz u hu)
        have hv' : R v z := hs.2 z v (hall z hz v hv)
        have hz' : bit (R u z ↔ ¬R v z) = 0 := by simp [Fdf.bit, hu', hv']
        change coreMixBit R A B u v z + bit (coreJ R A B u v) = F u v
        unfold coreMixBit F
        rw [hz']
        split <;> ring
      _ = _ := by
        rw [corePairSum_union F hsym A B hd, hA, hB, hAB]
        unfold R
        rw [core_adj_arcs ho A, core_adj_arcs ho B]
        ring
  have he : coreTripleSum (coreMixBit R A B) U U C =
      ∑ z ∈ C, corePairSum (fun u v => coreMixBit R A B u v z) U U := by
    unfold coreTripleSum corePairSum
    calc
      _ = ∑ u ∈ U, ∑ z ∈ C, ∑ v ∈ U, coreMixBit R A B u v z :=
        sum_congr rfl fun _ _ => sum_comm
      _ = _ := sum_comm
  have hh := sum_congr (show C = C from rfl) hpt
  simp only [sum_add_distrib, sum_const, nsmul_eq_mul] at hh
  change coreTripleSum (coreMixBit R A B) U U C + 2 * (C.card : ℤ) * err G A B = _
  rw [he]
  linarith only [hh]

end FonDerFlaassV2
