/-
Copyright (c) 2026 Haozun Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Haozun Huang
-/
module

public import LeanPool.FonDerFlaass.MultipleOfThree.CoreParity
public import LeanPool.FonDerFlaass.MultipleOfThree.CoreSplit

/-! # Core Repair -/

@[expose] public section

open Finset
open scoped BigOperators
noncomputable section

namespace Fdf

variable {V : Type}

open scoped Classical in
/-- Repair the relation on the core to a complete bipartite one and preserve the exterior edges.
-/
def coreFix (R : V → V → Prop) (A B : Finset V) (u v : V) : Prop :=
  if u ∈ A ∪ B ∧ v ∈ A ∪ B then coreCut A B u v else R u v

open scoped Classical in
/-- The shadow functional for comparing the original and repaired cores. -/
def coreH6 (R : V → V → Prop) (S : Finset V) (n : ℤ) : ℤ :=
  6 * squares R S - 6 * n * arcs R S - 4 * tri6 R S - 12 * n ^ 3

open scoped Classical in
theorem coreH6_eq {R : V → V → Prop} (hs : symm0 R) (S : Finset V) (n : ℤ)
    (hc : (S.card : ℤ) = 3 * n) :
    coreH6 R S n = 3 * n * arcs R S - coreOdd6 R S - 12 * n ^ 3 := by
  rw [coreOdd6_eq hs S, hc]
  unfold coreH6
  ring

open scoped Classical in
theorem coreH6_adj {G : V → V → Prop} (ho : oriented G) (S : Finset V) (n : ℤ) :
    coreH6 (adj G) S n = 2 * h3 G S n := by
  have he : arcs (adj G) S = 2 * arcs G S := by
    unfold arcs deg
    simp only [bit_adj ho, sum_add_distrib]
    rw [show (∑ u ∈ S, ∑ v ∈ S, bit (G v u)) =
        ∑ u ∈ S, ∑ v ∈ S, bit (G u v) from sum_comm]
    ring
  unfold coreH6 h3
  rw [he]
  ring

open scoped Classical in
theorem coreFix_ii (R : V → V → Prop) {A B : Finset V} {u v : V}
    (hu : u ∈ A ∪ B) (hv : v ∈ A ∪ B) : coreFix R A B u v ↔ coreCut A B u v := by
  simp [coreFix, hu, hv]

open scoped Classical in
theorem coreFix_out_left (R : V → V → Prop) {A B : Finset V} {u v : V}
    (hu : u ∉ A ∪ B) : coreFix R A B u v ↔ R u v := by
  simp [coreFix, hu]

open scoped Classical in
theorem coreFix_out_right (R : V → V → Prop) {A B : Finset V} {u v : V}
    (hv : v ∉ A ∪ B) : coreFix R A B u v ↔ R u v := by
  simp [coreFix, hv]

open scoped Classical in
theorem coreFix_symm0 {R : V → V → Prop} (hs : symm0 R) (A B : Finset V)
    (hd : Disjoint A B) : symm0 (coreFix R A B) := by
  constructor
  · intro u hu
    by_cases hi : u ∈ A ∪ B
    · rcases (coreFix_ii R hi hi).mp hu with h | h
      · exact disjoint_left.mp hd h.1 h.2
      · exact disjoint_left.mp hd h.2 h.1
    · exact hs.1 _ ((coreFix_out_left R hi).mp hu)
  · intro u v h
    by_cases hu : u ∈ A ∪ B
    · by_cases hv : v ∈ A ∪ B
      · exact (coreFix_ii R hv hu).mpr ((coreCut_comm A B u v).mp ((coreFix_ii R hu hv).mp h))
      · exact (coreFix_out_left R hv).mpr (hs.2 u v ((coreFix_out_right R hv).mp h))
    · exact (coreFix_out_right R hu).mpr (hs.2 u v ((coreFix_out_left R hu).mp h))

open scoped Classical in
private theorem core_side_b {A B : Finset V} (hd : Disjoint A B) {u : V}
    (hu : u ∈ A ∪ B) : u ∈ B ↔ u ∉ A := by
  constructor
  · intro hb ha
    exact disjoint_left.mp hd ha hb
  · intro ha
    rcases mem_union.mp hu with ha' | hb
    · exact (ha ha').elim
    · exact hb

open scoped Classical in
theorem coreOdd_core_change (R : V → V → Prop) {A B : Finset V}
    (hd : Disjoint A B) {u v w : V}
    (hu : u ∈ A ∪ B) (hv : v ∈ A ∪ B) (hw : w ∈ A ∪ B) :
    coreOddBit (R u v) (R u w) (R v w) -
      coreOddBit (coreFix R A B u v) (coreFix R A B u w) (coreFix R A B v w) =
    coreOddBit (coreJ R A B u v) (coreJ R A B u w) (coreJ R A B v w) := by
  rw [coreFix_ii R hu hv, coreFix_ii R hu hw, coreFix_ii R hv hw]
  by_cases hau : u ∈ A <;> by_cases hav : v ∈ A <;> by_cases haw : w ∈ A <;>
    by_cases h1 : R u v <;> by_cases h2 : R u w <;> by_cases h3 : R v w <;>
      norm_num [coreCut, coreJ, core_side_b hd hu, core_side_b hd hv, core_side_b hd hw,
        hau, hav, haw, coreOddBit, bit, h1, h2, h3]

open scoped Classical in
theorem coreOdd_pair_change (R : V → V → Prop) {A B : Finset V}
    (hd : Disjoint A B) {u v z : V}
    (hu : u ∈ A ∪ B) (hv : v ∈ A ∪ B) (hz : z ∉ A ∪ B) :
    coreOddBit (R u v) (R u z) (R v z) -
      coreOddBit (coreFix R A B u v) (coreFix R A B u z) (coreFix R A B v z) =
    bit (coreJ R A B u v) *
      (if coreCut A B u v then (2 * bit (R u z ↔ ¬R v z) - 1)
        else 1 - 2 * bit (R u z ↔ ¬R v z)) := by
  rw [coreFix_ii R hu hv, coreFix_out_right R hz, coreFix_out_right R hz]
  by_cases hau : u ∈ A <;> by_cases hav : v ∈ A <;>
    by_cases h1 : R u v <;> by_cases h2 : R u z <;> by_cases h3 : R v z <;>
      norm_num [coreCut, coreJ, core_side_b hd hu, core_side_b hd hv,
        hau, hav, coreOddBit, bit, h1, h2, h3]

open scoped Classical in
theorem coreOddSymm12 {R : V → V → Prop} (hs : symm0 R) (u v w : V) :
    coreOddBit (R u v) (R u w) (R v w) = coreOddBit (R v u) (R v w) (R u w) := by
  have h : R u v ↔ R v u := ⟨hs.2 u v, hs.2 v u⟩
  rw [h, coreOddBit_eq, coreOddBit_eq]
  ring

open scoped Classical in
theorem coreOddSymm23 {R : V → V → Prop} (hs : symm0 R) (u v w : V) :
    coreOddBit (R u v) (R u w) (R v w) = coreOddBit (R u w) (R u v) (R w v) := by
  have h : R v w ↔ R w v := ⟨hs.2 v w, hs.2 w v⟩
  rw [h, coreOddBit_eq, coreOddBit_eq]
  ring

open scoped Classical in
private theorem coreSymmBit {R : V → V → Prop} (hs : symm0 R) (u v : V) :
    bit (R u v) = bit (R v u) := by
  congr 1
  exact propext ⟨hs.2 u v, hs.2 v u⟩

open scoped Classical in
theorem coreFix_arcs_ii {R : V → V → Prop} (hs : symm0 R) {A B : Finset V}
    (hd : Disjoint A B) :
    arcs (coreFix R A B) (A ∪ B) = 2 * ((A.card : ℤ) * (B.card : ℤ)) := by
  let F (u v : V) : ℤ := bit (coreFix R A B u v)
  have hF : ∀ u v, F u v = F v u := coreSymmBit (coreFix_symm0 hs A B hd)
  have ha : corePairSum F A A = 0 := by
    unfold corePairSum
    apply sum_eq_zero
    intro u hu
    apply sum_eq_zero
    intro v hv
    have hu' : u ∉ B := fun h => disjoint_left.mp hd hu h
    have hv' : v ∉ B := fun h => disjoint_left.mp hd hv h
    rw [show F u v = bit (coreCut A B u v) by
      unfold F
      rw [coreFix_ii R (mem_union_left B hu) (mem_union_left B hv)]]
    simp [coreCut, hu', hv', bit]
  have hb : corePairSum F B B = 0 := by
    unfold corePairSum
    apply sum_eq_zero
    intro u hu
    apply sum_eq_zero
    intro v hv
    have hu' : u ∉ A := fun h => disjoint_left.mp hd h hu
    have hv' : v ∉ A := fun h => disjoint_left.mp hd h hv
    rw [show F u v = bit (coreCut A B u v) by
      unfold F
      rw [coreFix_ii R (mem_union_right A hu) (mem_union_right A hv)]]
    simp [coreCut, hu', hv', bit]
  have hab : corePairSum F A B = (A.card : ℤ) * (B.card : ℤ) := by
    unfold corePairSum
    calc
      _ = ∑ u ∈ A, ∑ v ∈ B, (1 : ℤ) := by
        apply sum_congr rfl
        intro u hu
        apply sum_congr rfl
        intro v hv
        unfold F
        rw [coreFix_ii R (mem_union_left B hu) (mem_union_right A hv)]
        simp [coreCut, hu, hv, bit]
      _ = _ := by simp
  change corePairSum F (A ∪ B) (A ∪ B) = _
  rw [corePairSum_union F hF A B hd, ha, hb, hab]
  ring

open scoped Classical in
theorem corePairSum_edge_add_miss (R : V → V → Prop) (A B : Finset V) :
    corePairSum (fun u v => bit (R u v)) A B + coreMiss R A B =
      (A.card : ℤ) * (B.card : ℤ) := by
  unfold corePairSum coreMiss
  rw [← sum_add_distrib]
  simp only [← sum_add_distrib]
  have h (u v : V) : bit (R u v) + bit (¬R u v) = 1 := by
    by_cases e : R u v <;> simp [bit, e]
  simp only [h, sum_const, nsmul_eq_mul]
  ring

open scoped Classical in
theorem coreFix_arcs_sub {R : V → V → Prop} (hs : symm0 R)
    {A B C : Finset V} (hd : Disjoint A B) (hc : Disjoint (A ∪ B) C) :
    arcs (coreFix R A B) ((A ∪ B) ∪ C) - arcs R ((A ∪ B) ∪ C) =
      2 * coreMiss R A B - arcs R A - arcs R B := by
  let F (u v : V) : ℤ := bit (coreFix R A B u v)
  let E (u v : V) : ℤ := bit (R u v)
  have hF := corePairSum_union F (coreSymmBit (coreFix_symm0 hs A B hd)) (A ∪ B) C hc
  have hE := corePairSum_union E (coreSymmBit hs) (A ∪ B) C hc
  have hE' := corePairSum_union E (coreSymmBit hs) A B hd
  have hFC (U : Finset V) : corePairSum F U C = corePairSum E U C := by
    unfold corePairSum
    exact sum_congr rfl fun u _ => sum_congr rfl fun v hv => by
      unfold F E
      rw [coreFix_out_right R (fun h => disjoint_left.mp hc h hv)]
  change corePairSum F ((A ∪ B) ∪ C) ((A ∪ B) ∪ C) -
    corePairSum E ((A ∪ B) ∪ C) ((A ∪ B) ∪ C) = _
  rw [hF, hE, hFC, hFC, hE']
  change arcs (coreFix R A B) (A ∪ B) + _ + _ -
    (arcs R A + 2 * corePairSum E A B + arcs R B + _ + _) = _
  rw [coreFix_arcs_ii hs hd]
  have he := corePairSum_edge_add_miss R A B
  change corePairSum E A B + coreMiss R A B = _ at he
  linarith only [he]

open scoped Classical in
/-- The signed change in the odd-edge indicator involving a repaired pair and an exterior
vertex. -/
def coreMixBit (R : V → V → Prop) (A B : Finset V) (u v z : V) : ℤ :=
  bit (coreJ R A B u v) *
    (if coreCut A B u v then (2 * bit (R u z ↔ ¬R v z) - 1)
      else 1 - 2 * bit (R u z ↔ ¬R v z))

open scoped Classical in
theorem coreFix_odd6_sub {R : V → V → Prop} (hs : symm0 R)
    {A B C : Finset V} (hd : Disjoint A B) (hc : Disjoint (A ∪ B) C) :
    coreOdd6 R ((A ∪ B) ∪ C) - coreOdd6 (coreFix R A B) ((A ∪ B) ∪ C) =
      coreOdd6 (coreJ R A B) (A ∪ B) +
        3 * coreTripleSum (coreMixBit R A B) (A ∪ B) (A ∪ B) C := by
  let U := A ∪ B
  let R' := coreFix R A B
  let F (u v z : V) := coreOddBit (R u v) (R u z) (R v z) -
    coreOddBit (R' u v) (R' u z) (R' v z)
  have hs' : symm0 R' := coreFix_symm0 hs A B hd
  have h12 (u v z : V) : F u v z = F v u z := by
    unfold F
    rw [coreOddSymm12 hs u v z, coreOddSymm12 hs' u v z]
  have h23 (u v z : V) : F u v z = F u z v := by
    unfold F
    rw [coreOddSymm23 hs u v z, coreOddSymm23 hs' u v z]
  have h1 : coreTripleSum F U U U = coreOdd6 (coreJ R A B) U := by
    unfold coreTripleSum coreOdd6
    exact sum_congr rfl fun u hu => sum_congr rfl fun v hv => sum_congr rfl fun z hz =>
      coreOdd_core_change R hd hu hv hz
  have h2 : coreTripleSum F U U C = coreTripleSum (coreMixBit R A B) U U C := by
    unfold coreTripleSum
    exact sum_congr rfl fun u hu => sum_congr rfl fun v hv => sum_congr rfl fun z hz =>
      coreOdd_pair_change R hd hu hv (fun h => disjoint_left.mp hc h hz)
  have hout (u : V) (hu : u ∈ C) (v : V) : R' u v ↔ R u v :=
    coreFix_out_left R (fun h => disjoint_left.mp hc h hu)
  have hout' (v : V) (hv : v ∈ C) (u : V) : R' u v ↔ R u v :=
    coreFix_out_right R (fun h => disjoint_left.mp hc h hv)
  have h3' : coreTripleSum F C C U = 0 := by
    unfold coreTripleSum
    exact sum_eq_zero fun u hu => sum_eq_zero fun v hv => sum_eq_zero fun z _ => by
      unfold F
      rw [hout u hu v, hout u hu z, hout v hv z, sub_self]
  have h4 : coreTripleSum F C C C = 0 := by
    unfold coreTripleSum
    exact sum_eq_zero fun u hu => sum_eq_zero fun v hv => sum_eq_zero fun z _ => by
      unfold F
      rw [hout u hu v, hout u hu z, hout v hv z, sub_self]
  have hall : coreTripleSum F (U ∪ C) (U ∪ C) (U ∪ C) =
      coreOdd6 R (U ∪ C) - coreOdd6 R' (U ∪ C) := by
    simp only [coreTripleSum, coreOdd6, F, sum_sub_distrib]
  change _ - coreOdd6 R' (U ∪ C) = _
  rw [← hall, coreTripleSum_union F h12 h23 U C hc, h1, h2, h3', h4]
  ring

open scoped Classical in
private theorem core_diff_sum_bound {R : V → V → Prop} (hs : symm0 R)
    (T : Finset V) (z : V) (r : ℤ) (hd : ∀ u ∈ T, deg R T u ≤ r) :
    corePairSum (fun u v => bit (R u v) * bit (R u z ↔ ¬R v z)) T T ≤
      2 * r * deg (fun u v => ¬R u v) T z := by
  let M (u : V) := bit (¬R z u)
  have hb (u v : V) : bit (R u z ↔ ¬R v z) ≤ M u + M v := by
    have hu : R u z ↔ R z u := ⟨hs.2 u z, hs.2 z u⟩
    have hv : R v z ↔ R z v := ⟨hs.2 v z, hs.2 z v⟩
    unfold M
    rw [hu, hv]
    by_cases h1 : R z u <;> by_cases h2 : R z v <;> norm_num [bit, h1, h2]
  have h1 :
      (∑ u ∈ T, ∑ v ∈ T, bit (R u v) * M u) =
        ∑ u ∈ T, (deg R T u) * M u := by
    exact sum_congr rfl fun u _ => by rw [← sum_mul]; rfl
  have h2 :
      (∑ u ∈ T, ∑ v ∈ T, bit (R u v) * M v) =
        ∑ u ∈ T, (deg R T u) * M u := by
    calc
      _ = ∑ v ∈ T, ∑ u ∈ T, bit (R u v) * M v := sum_comm
      _ = ∑ v ∈ T, ∑ u ∈ T, bit (R v u) * M v :=
        sum_congr rfl fun v _ => sum_congr rfl fun u _ => by
          rw [coreSymmBit hs u v]
      _ = _ := h1
  have hD : (∑ u ∈ T, deg R T u * M u) ≤ r * deg (fun u v => ¬R u v) T z := by
    calc
      _ ≤ ∑ u ∈ T, r * M u :=
        sum_le_sum fun u hu => mul_le_mul_of_nonneg_right (hd u hu) (bit_nonneg _)
      _ = _ := by rw [← mul_sum]; rfl
  have h0 :
      (∑ u ∈ T, ∑ v ∈ T, bit (R u v) * bit (R u z ↔ ¬R v z)) ≤
      ∑ u ∈ T, ∑ v ∈ T, bit (R u v) * (M u + M v) :=
    sum_le_sum fun u _ => sum_le_sum fun v _ =>
      mul_le_mul_of_nonneg_left (hb u v) (bit_nonneg _)
  simp only [mul_add, sum_add_distrib] at h0
  rw [h1, h2] at h0
  unfold corePairSum
  linarith only [h0, hD]

open scoped Classical in
private theorem core_mix_side {R : V → V → Prop} (hs : symm0 R)
    (A B T : Finset V) (z : V) (r : ℤ) (hTU : T ⊆ A ∪ B)
    (hJ : ∀ u ∈ T, ∀ v ∈ T, coreJ R A B u v ↔ R u v)
    (hcut : ∀ u ∈ T, ∀ v ∈ T, ¬coreCut A B u v)
    (hd : ∀ u ∈ T, deg R T u ≤ r) :
    corePairSum (fun u v => coreMixBit R A B u v z) (A ∪ B) (A ∪ B) ≥
      -arcs (coreJ R A B) (A ∪ B) + 2 * arcs R T -
        4 * r * deg (fun u v => ¬R u v) T z := by
  let K (u v : V) := coreMixBit R A B u v z + bit (coreJ R A B u v)
  have hn (u v : V) : 0 ≤ K u v := by
    unfold K coreMixBit
    by_cases hc : coreCut A B u v <;> by_cases hj : coreJ R A B u v <;>
      by_cases hz : R u z ↔ ¬R v z <;> norm_num [hc, hj, hz, bit]
  have hs1 : corePairSum K T T ≤ corePairSum K (A ∪ B) (A ∪ B) := by
    unfold corePairSum
    calc
      _ ≤ ∑ u ∈ T, ∑ v ∈ A ∪ B, K u v :=
        sum_le_sum fun u _ => sum_le_sum_of_subset_of_nonneg hTU (fun v _ _ => hn u v)
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg hTU (fun u _ _ => sum_nonneg fun v _ => hn u v)
  have hval (u : V) (hu : u ∈ T) (v : V) (hv : v ∈ T) :
      K u v = 2 * bit (R u v) - 2 * (bit (R u v) * bit (R u z ↔ ¬R v z)) := by
    unfold K coreMixBit
    rw [ite_eq_right (hcut u hu v hv), hJ u hu v hv]
    ring
  have hT : corePairSum K T T =
      2 * arcs R T - 2 * corePairSum (fun u v => bit (R u v) * bit (R u z ↔ ¬R v z)) T T := by
    unfold corePairSum
    calc
      _ = ∑ u ∈ T, ∑ v ∈ T,
          (2 * bit (R u v) - 2 * (bit (R u v) * bit (R u z ↔ ¬R v z))) :=
        sum_congr rfl fun u hu => sum_congr rfl fun v hv => hval u hu v hv
      _ = _ := by
        simp only [sum_sub_distrib, ← mul_sum]
        rfl
  have hU : corePairSum K (A ∪ B) (A ∪ B) =
      corePairSum (fun u v => coreMixBit R A B u v z) (A ∪ B) (A ∪ B) +
        arcs (coreJ R A B) (A ∪ B) := by
    simp only [K, corePairSum, sum_add_distrib]
    rfl
  rw [hT, hU] at hs1
  have ha := core_diff_sum_bound hs T z r hd
  linarith only [ha, hs1]

open scoped Classical in
theorem coreMixed_sharp {R : V → V → Prop} (hs : symm0 R)
    {A B : Finset V} (C : Finset V) (hd : Disjoint A B) (r : ℤ)
    (hcap : ∀ u ∈ A ∪ B, deg (coreJ R A B) (A ∪ B) u ≤ r) :
    coreTripleSum (coreMixBit R A B) (A ∪ B) (A ∪ B) C ≥
      -(C.card : ℤ) * arcs (coreJ R A B) (A ∪ B) +
        2 * (C.card : ℤ) * min (arcs R A) (arcs R B) -
        4 * r * (∑ z ∈ C, min (deg (fun u v => ¬R u v) A z)
          (deg (fun u v => ¬R u v) B z)) := by
  let U := A ∪ B
  let J := coreJ R A B
  let F := coreMixBit R A B
  have ha (u : V) (hu : u ∈ A) : deg R A u ≤ r := by
    have h := hcap u (mem_union_left B hu)
    rw [coreJ_deg_left R hd hu] at h
    linarith only [h, deg_nonneg (fun u v => ¬R u v) B u]
  have hb (u : V) (hu : u ∈ B) : deg R B u ≤ r := by
    have h := hcap u (mem_union_right A hu)
    rw [coreJ_deg_right R hd hu] at h
    linarith only [h, deg_nonneg (fun u v => ¬R u v) A u]
  have hcA (u : V) (hu : u ∈ A) (v : V) (hv : v ∈ A) : ¬coreCut A B u v := by
    intro h
    rcases h with h | h
    · exact disjoint_left.mp hd hv h.2
    · exact disjoint_left.mp hd hu h.1
  have hcB (u : V) (hu : u ∈ B) (v : V) (hv : v ∈ B) : ¬coreCut A B u v := by
    intro h
    rcases h with h | h
    · exact disjoint_left.mp hd h.1 hu
    · exact disjoint_left.mp hd h.2 hv
  have hpt (z : V) : corePairSum (fun u v => F u v z) U U ≥
      -arcs J U + 2 * min (arcs R A) (arcs R B) -
      4 * r * min (deg (fun u v => ¬R u v) A z) (deg (fun u v => ¬R u v) B z) := by
    by_cases h : deg (fun u v => ¬R u v) A z ≤ deg (fun u v => ¬R u v) B z
    · rw [min_eq_left h]
      have hA := core_mix_side hs A B A z r (fun _ hm => mem_union_left B hm)
        (fun _ hu _ hv => coreJ_left R hd hu hv) hcA ha
      linarith only [hA, min_le_left (arcs R A) (arcs R B)]
    · rw [min_eq_right (le_of_not_ge h)]
      have hB := core_mix_side hs A B B z r (fun _ hm => mem_union_right A hm)
        (fun _ hu _ hv => coreJ_right R hd hu hv) hcB hb
      linarith only [hB, min_le_right (arcs R A) (arcs R B)]
  have he : coreTripleSum F U U C = ∑ z ∈ C, corePairSum (fun u v => F u v z) U U := by
    unfold coreTripleSum corePairSum
    calc
      _ = ∑ u ∈ U, ∑ z ∈ C, ∑ v ∈ U, F u v z :=
        sum_congr rfl fun _ _ => sum_comm
      _ = _ := sum_comm
  change coreTripleSum F U U C ≥ _
  rw [he]
  have hh := sum_le_sum (s := C) fun z _ => hpt z
  simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul] at hh
  nlinarith only [hh]

open scoped Classical in
theorem coreRepair_sharp {R : V → V → Prop} (hs : symm0 R)
    {A B C : Finset V} (hd : Disjoint A B) (hc : Disjoint (A ∪ B) C)
    (n r : ℤ) (hS : (((A ∪ B) ∪ C).card : ℤ) = 3 * n)
    (hr : r = ((A ∪ B).card : ℤ) - 2 * n)
    (hcap : ∀ u ∈ A ∪ B, deg (coreJ R A B) (A ∪ B) u ≤ r) :
    coreH6 (coreFix R A B) ((A ∪ B) ∪ C) n - coreH6 R ((A ∪ B) ∪ C) n ≥
      6 * r * arcs (coreJ R A B) (A ∪ B) + 12 * n * coreMiss R A B -
        6 * squares (coreJ R A B) (A ∪ B) + 4 * tri6 (coreJ R A B) (A ∪ B) +
        6 * (C.card : ℤ) * min (arcs R A) (arcs R B) -
        12 * r * (∑ z ∈ C, min (deg (fun u v => ¬R u v) A z)
          (deg (fun u v => ¬R u v) B z)) := by
  rw [coreH6_eq (coreFix_symm0 hs A B hd) _ n hS, coreH6_eq hs _ n hS]
  have ha := coreFix_arcs_sub hs hd hc
  have ho := coreFix_odd6_sub hs hd hc
  have hJ := coreJ_arcs hs hd
  rw [coreOdd6_eq (coreJ_symm0 hs hd)] at ho
  have hm := coreMixed_sharp hs C hd r hcap
  have hC : (C.card : ℤ) = n - r := by
    rw [card_union_of_disjoint hc, Nat.cast_add] at hS
    linarith only [hS, hr]
  rw [hC] at hm ⊢
  have hsub : ((A ∪ B).card : ℤ) = 2 * n + r := by linarith only [hr]
  rw [hsub] at ho
  have hmul := congrArg (fun x : ℤ => 3 * n * x) ha
  have hmul' := congrArg (fun x : ℤ => 3 * n * x) hJ
  nlinarith only [hm, ho, hmul, hmul']

end Fdf
