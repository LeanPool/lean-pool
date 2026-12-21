/-
Copyright (c) 2026 Haozun Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Haozun Huang
-/
module

public import LeanPool.FonDerFlaass.MultipleOfThree.CoreSums

/-! # Core Split -/

@[expose] public section

open Finset
open scoped BigOperators
noncomputable section

namespace Fdf

variable {V : Type}

open scoped Classical in
/-- Count the missing edges of relation `R` across the two parts. -/
def coreMiss (R : V → V → Prop) (A B : Finset V) : ℤ :=
  ∑ u ∈ A, ∑ v ∈ B, bit (¬ R u v)

open scoped Classical in
/-- The two endpoints lie on opposite sides of the core cut. -/
def coreCut (A B : Finset V) (u v : V) : Prop :=
  (u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A)

open scoped Classical in
/-- The relation of pairs that disagree with the desired complete bipartite core. -/
def coreJ (R : V → V → Prop) (A B : Finset V) (u v : V) : Prop :=
  ((u ∈ A ∧ v ∈ A ∨ u ∈ B ∧ v ∈ B) ∧ R u v) ∨
    (coreCut A B u v ∧ ¬ R u v)

open scoped Classical in
theorem coreJ_adj (G : V → V → Prop) (A B : Finset V) :
    coreJ (adj G) A B = jj G A B := rfl

open scoped Classical in
theorem coreCut_comm (A B : Finset V) (u v : V) :
    coreCut A B u v ↔ coreCut A B v u := by
  unfold coreCut
  constructor <;> intro h
  · rcases h with h | h
    · exact Or.inr ⟨h.2, h.1⟩
    · exact Or.inl ⟨h.2, h.1⟩
  · rcases h with h | h
    · exact Or.inr ⟨h.2, h.1⟩
    · exact Or.inl ⟨h.2, h.1⟩

open scoped Classical in
theorem coreJ_symm0 {R : V → V → Prop} (hs : symm0 R) {A B : Finset V}
    (hd : Disjoint A B) : symm0 (coreJ R A B) := by
  constructor
  · intro u h
    rcases h with h | h
    · exact hs.1 u h.2
    · rcases h.1 with hc | hc
      · exact disjoint_left.mp hd hc.1 hc.2
      · exact disjoint_left.mp hd hc.2 hc.1
  · intro u v h
    rcases h with h | h
    · apply Or.inl
      refine ⟨?_, hs.2 u v h.2⟩
      rcases h.1 with h | h
      · exact Or.inl ⟨h.2, h.1⟩
      · exact Or.inr ⟨h.2, h.1⟩
    · exact Or.inr ⟨(coreCut_comm A B u v).mp h.1, fun h' => h.2 (hs.2 v u h')⟩

open scoped Classical in
theorem coreJ_left (R : V → V → Prop) {A B : Finset V} (hd : Disjoint A B)
    {u v : V} (hu : u ∈ A) (hv : v ∈ A) : coreJ R A B u v ↔ R u v := by
  have hu' : u ∉ B := fun h => disjoint_left.mp hd hu h
  have hv' : v ∉ B := fun h => disjoint_left.mp hd hv h
  simp [coreJ, coreCut, hu, hv, hu', hv']

open scoped Classical in
theorem coreJ_right (R : V → V → Prop) {A B : Finset V} (hd : Disjoint A B)
    {u v : V} (hu : u ∈ B) (hv : v ∈ B) : coreJ R A B u v ↔ R u v := by
  have hu' : u ∉ A := fun h => disjoint_left.mp hd h hu
  have hv' : v ∉ A := fun h => disjoint_left.mp hd h hv
  simp [coreJ, coreCut, hu, hv, hu', hv']

open scoped Classical in
theorem coreJ_cross (R : V → V → Prop) {A B : Finset V} (hd : Disjoint A B)
    {u v : V} (hu : u ∈ A) (hv : v ∈ B) : coreJ R A B u v ↔ ¬ R u v := by
  have hu' : u ∉ B := fun h => disjoint_left.mp hd hu h
  have hv' : v ∉ A := fun h => disjoint_left.mp hd h hv
  simp [coreJ, coreCut, hu, hv, hu', hv']

open scoped Classical in
theorem coreJ_cross_rev (R : V → V → Prop) {A B : Finset V} (hd : Disjoint A B)
    {u v : V} (hu : u ∈ B) (hv : v ∈ A) : coreJ R A B u v ↔ ¬ R u v := by
  have hu' : u ∉ A := fun h => disjoint_left.mp hd h hu
  have hv' : v ∉ B := fun h => disjoint_left.mp hd hv h
  simp [coreJ, coreCut, hu, hv, hu', hv']

open scoped Classical in
theorem coreMiss_comm {R : V → V → Prop} (hs : symm0 R) (A B : Finset V) :
    coreMiss R A B = coreMiss R B A := by
  unfold coreMiss
  calc
    _ = ∑ v ∈ B, ∑ u ∈ A, bit (¬R u v) := sum_comm
    _ = _ := sum_congr rfl fun v _ => sum_congr rfl fun u _ => by
      have h : R u v ↔ R v u := ⟨hs.2 u v, hs.2 v u⟩
      rw [h]

open scoped Classical in
theorem coreJ_deg_left (R : V → V → Prop) {A B : Finset V} (hd : Disjoint A B)
    {u : V} (hu : u ∈ A) :
    deg (coreJ R A B) (A ∪ B) u = deg R A u + deg (fun v w => ¬R v w) B u := by
  unfold deg
  rw [sum_union hd]
  congr 1
  · exact sum_congr rfl fun v hv => by rw [coreJ_left R hd hu hv]
  · exact sum_congr rfl fun v hv => by rw [coreJ_cross R hd hu hv]

open scoped Classical in
theorem coreJ_deg_right (R : V → V → Prop) {A B : Finset V} (hd : Disjoint A B)
    {u : V} (hu : u ∈ B) :
    deg (coreJ R A B) (A ∪ B) u = deg R B u + deg (fun v w => ¬R v w) A u := by
  unfold deg
  rw [sum_union hd, add_comm]
  congr 1
  · exact sum_congr rfl fun v hv => by rw [coreJ_right R hd hu hv]
  · exact sum_congr rfl fun v hv => by rw [coreJ_cross_rev R hd hu hv]

open scoped Classical in
theorem coreJ_arcs {R : V → V → Prop} (hs : symm0 R) {A B : Finset V}
    (hd : Disjoint A B) :
    arcs (coreJ R A B) (A ∪ B) = arcs R A + arcs R B + 2 * coreMiss R A B := by
  have hA : (∑ u ∈ A, deg (coreJ R A B) (A ∪ B) u) =
      arcs R A + coreMiss R A B := by
    calc
      _ = ∑ u ∈ A, (deg R A u + deg (fun v w => ¬R v w) B u) :=
        sum_congr rfl fun u hu => coreJ_deg_left R hd hu
      _ = _ := by rw [sum_add_distrib]; rfl
  have hB : (∑ u ∈ B, deg (coreJ R A B) (A ∪ B) u) =
      arcs R B + coreMiss R B A := by
    calc
      _ = ∑ u ∈ B, (deg R B u + deg (fun v w => ¬R v w) A u) :=
        sum_congr rfl fun u hu => coreJ_deg_right R hd hu
      _ = _ := by rw [sum_add_distrib]; rfl
  change (∑ u ∈ A ∪ B, deg (coreJ R A B) (A ∪ B) u) = _
  rw [sum_union hd, hA, hB, coreMiss_comm hs B A]
  ring

open scoped Classical in
private theorem core_sq_add_le (i x D : ℤ) (_hi : 0 ≤ i) (hx : 0 ≤ x)
    (hD : i + x ≤ D) : (i + x) ^ 2 ≤ i ^ 2 + (2 * D - 1) * x := by
  by_cases hzero : x = 0
  · simp [hzero]
  have h1 : 1 ≤ x := by omega
  have h2 : i + x + i ≤ 2 * D - 1 := by linarith
  have hh := mul_le_mul_of_nonneg_right h2 hx
  nlinarith only [hh]

open scoped Classical in
theorem coreJ_squares_split {R : V → V → Prop} (hs : symm0 R) {A B : Finset V}
    (hd : Disjoint A B) (DA DB : ℤ)
    (hA : ∀ u ∈ A, deg (coreJ R A B) (A ∪ B) u ≤ DA)
    (hB : ∀ u ∈ B, deg (coreJ R A B) (A ∪ B) u ≤ DB) :
    squares (coreJ R A B) (A ∪ B) ≤
      squares R A + squares R B + (2 * (DA + DB) - 2) * coreMiss R A B := by
  have ha : (∑ u ∈ A, (deg (coreJ R A B) (A ∪ B) u) ^ 2) ≤
      squares R A + (2 * DA - 1) * coreMiss R A B := by
    calc
      _ ≤ ∑ u ∈ A, ((deg R A u) ^ 2 + (2 * DA - 1) * deg (fun v w => ¬R v w) B u) := by
        apply sum_le_sum
        intro u hu
        rw [coreJ_deg_left R hd hu]
        exact core_sq_add_le _ _ _ (deg_nonneg _ _ _) (deg_nonneg _ _ _)
          (by rw [← coreJ_deg_left R hd hu]; exact hA u hu)
      _ = _ := by rw [sum_add_distrib, ← mul_sum]; rfl
  have hb : (∑ u ∈ B, (deg (coreJ R A B) (A ∪ B) u) ^ 2) ≤
      squares R B + (2 * DB - 1) * coreMiss R A B := by
    calc
      _ ≤ ∑ u ∈ B, ((deg R B u) ^ 2 + (2 * DB - 1) * deg (fun v w => ¬R v w) A u) := by
        apply sum_le_sum
        intro u hu
        rw [coreJ_deg_right R hd hu]
        exact core_sq_add_le _ _ _ (deg_nonneg _ _ _) (deg_nonneg _ _ _)
          (by rw [← coreJ_deg_right R hd hu]; exact hB u hu)
      _ = squares R B + (2 * DB - 1) * coreMiss R B A := by
        rw [sum_add_distrib, ← mul_sum]
        rfl
      _ = _ := by rw [coreMiss_comm hs B A]
  unfold squares at ⊢
  rw [sum_union hd]
  change _ + _ ≤ squares R A + squares R B + _
  nlinarith only [ha, hb]

open scoped Classical in
theorem coreJ_tri6_split (R : V → V → Prop) {A B : Finset V} (hd : Disjoint A B) :
    tri6 R A + tri6 R B ≤ tri6 (coreJ R A B) (A ∪ B) := by
  let F (u v w : V) : ℤ := bit (coreJ R A B u v) * bit (coreJ R A B u w) *
    bit (coreJ R A B v w)
  have hA : (∑ u ∈ A, ∑ v ∈ A, ∑ w ∈ A, F u v w) = tri6 R A := by
    unfold tri6
    exact sum_congr rfl fun u hu => sum_congr rfl fun v hv => sum_congr rfl fun w hw => by
      simp only [F, coreJ_left R hd hu hv, coreJ_left R hd hu hw, coreJ_left R hd hv hw]
  have hB : (∑ u ∈ B, ∑ v ∈ B, ∑ w ∈ B, F u v w) = tri6 R B := by
    unfold tri6
    exact sum_congr rfl fun u hu => sum_congr rfl fun v hv => sum_congr rfl fun w hw => by
      simp only [F, coreJ_right R hd hu hv, coreJ_right R hd hu hw, coreJ_right R hd hv hw]
  have hnon (X Y Z : Finset V) : 0 ≤ ∑ u ∈ X, ∑ v ∈ Y, ∑ w ∈ Z, F u v w :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
      mul_nonneg (mul_nonneg (bit_nonneg _) (bit_nonneg _)) (bit_nonneg _)
  rw [← hA, ← hB]
  change _ ≤ ∑ u ∈ A ∪ B, ∑ v ∈ A ∪ B, ∑ w ∈ A ∪ B, F u v w
  simp only [sum_union hd, sum_add_distrib]
  linarith only [hnon A A B, hnon A B A, hnon A B B,
    hnon B A A, hnon B A B, hnon B B A]

open scoped Classical in
theorem coreJ_phi2_split {R : V → V → Prop} (hs : symm0 R) {A B : Finset V}
    (hd : Disjoint A B) (DA DB : ℤ)
    (hA : ∀ u ∈ A, deg (coreJ R A B) (A ∪ B) u ≤ DA)
    (hB : ∀ u ∈ B, deg (coreJ R A B) (A ∪ B) u ≤ DB) :
    phi2 (coreJ R A B) (A ∪ B) ≤
      phi2 R A + phi2 R B + (4 * (DA + DB) - 4) * coreMiss R A B := by
  unfold phi2
  nlinarith only [coreJ_squares_split hs hd DA DB hA hB, coreJ_tri6_split R hd]

open scoped Classical in
theorem coreJ_arcs_adj {G : V → V → Prop} (ho : oriented G) {A B : Finset V}
    (hd : Disjoint A B) : arcs (jj G A B) (A ∪ B) = 2 * err G A B := by
  have h (X : Finset V) : arcs (adj G) X = 2 * arcs G X := by
    unfold arcs deg
    simp only [bit_adj ho, sum_add_distrib]
    have he : (∑ u ∈ X, ∑ v ∈ X, bit (G v u)) =
        ∑ u ∈ X, ∑ v ∈ X, bit (G u v) := sum_comm
    rw [he]
    ring
  rw [← coreJ_adj G A B, coreJ_arcs (adj_symm0 ho) hd, h A, h B]
  unfold err miss coreMiss
  ring

end Fdf
