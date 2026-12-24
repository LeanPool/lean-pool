/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Order.Fin.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Order.Preorder.Finite
import Mathlib.Probability.ConditionalProbability

/-!
# Virtual link determinants

In BFPS (3.19)–(3.20) each real parent supplies a prefix of ones and the
last parent is virtual, supplying an entire row of ones. A nonzero
determinant requires all prefix lengths to be positive and distinct.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal Topology

namespace KPZDirectedLandscape.TASEP

open Classical in
/-- The real-parent indicators followed by the virtual row of ones. -/
def arrayLink {n : ℕ} (a : Fin n → ℤ) (b : Fin (n + 1) → ℤ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  fun i j => if hi : i.val < n then if b j < a ⟨i.val, hi⟩ then 1 else 0 else 1

open Classical in
@[simp] theorem arrayLink_apply_castSucc {n : ℕ} (a : Fin n → ℤ)
    (b : Fin (n + 1) → ℤ) (i : Fin n) (j : Fin (n + 1)) :
    arrayLink a b i.castSucc j = if b j < a i then 1 else 0 := by
  simp only [arrayLink, Fin.val_castSucc, dite_eq_left i.isLt, Fin.eta]

open Classical in
@[simp] theorem arrayLink_apply_last {n : ℕ} (a : Fin n → ℤ)
    (b : Fin (n + 1) → ℤ) (j : Fin (n + 1)) :
    arrayLink a b (Fin.last n) j = 1 := by
  simp only [arrayLink, Fin.val_last, lt_irrefl, dite_false]

open Classical in
private theorem arrayLink_entry {n : ℕ} (a : Fin n → ℤ) (b : Fin (n + 1) → ℤ)
    (i j : Fin (n + 1)) : arrayLink a b i j = 0 ∨ arrayLink a b i j = 1 := by
  unfold arrayLink
  split
  · split
    · exact Or.inr rfl
    · exact Or.inl rfl
  · exact Or.inr rfl

open Classical in
private noncomputable def linkPrefix {n : ℕ} (a : Fin n → ℤ) (b : Fin (n + 1) → ℤ)
    (i : Fin (n + 1)) : Finset (Fin (n + 1)) :=
  Finset.univ.filter fun j => arrayLink a b i j = 1

open Classical in
private theorem mem_linkPrefix {n : ℕ} {a : Fin n → ℤ} {b : Fin (n + 1) → ℤ}
    {i j : Fin (n + 1)} : j ∈ linkPrefix a b i ↔ arrayLink a b i j = 1 := by
  simp only [linkPrefix, Finset.mem_filter, Finset.mem_univ, true_and]

open Classical in
private theorem mem_linkPrefix_castSucc {n : ℕ} {a : Fin n → ℤ} {b : Fin (n + 1) → ℤ}
    (i : Fin n) (j : Fin (n + 1)) : j ∈ linkPrefix a b i.castSucc ↔ b j < a i := by
  rw [mem_linkPrefix, arrayLink_apply_castSucc]
  split <;> simp_all

open Classical in
private theorem linkPrefix_mono {n : ℕ} {a : Fin n → ℤ} {b : Fin (n + 1) → ℤ}
    (ha : StrictMono a) : Monotone (linkPrefix a b) := by
  intro i k hik j hj
  by_cases hk : k.val < n
  · have hi : i.val < n := Nat.lt_of_le_of_lt hik hk
    let i' : Fin n := ⟨i.val, hi⟩
    let k' : Fin n := ⟨k.val, hk⟩
    change j ∈ linkPrefix a b i'.castSucc at hj
    change j ∈ linkPrefix a b k'.castSucc
    exact (mem_linkPrefix_castSucc k' j).2
      ((mem_linkPrefix_castSucc i' j).1 hj |>.trans_le (ha.monotone hik))
  · have hk' : k = Fin.last n := Fin.ext (by rw [Fin.val_last]; have := k.isLt; omega)
    rw [hk', mem_linkPrefix, arrayLink_apply_last]

open Classical in
private theorem linkPrefix_downward {n : ℕ} {a : Fin n → ℤ} {b : Fin (n + 1) → ℤ}
    (hb : StrictMono b) (i : Fin n) {j k : Fin (n + 1)} (hjk : j ≤ k)
    (hk : k ∈ linkPrefix a b i.castSucc) : j ∈ linkPrefix a b i.castSucc :=
  (mem_linkPrefix_castSucc i j).2
    ((hb.monotone hjk).trans_lt ((mem_linkPrefix_castSucc i k).1 hk))

open Classical in
private theorem linkPrefix_card_of_det_ne_zero {n : ℕ} {a : Fin n → ℤ}
    {b : Fin (n + 1) → ℤ} (ha : StrictMono a) (hdet : (arrayLink a b).det ≠ 0)
    (i : Fin (n + 1)) : (linkPrefix a b i).card = i.val + 1 := by
  have hpos (k : Fin (n + 1)) : 0 < (linkPrefix a b k).card := by
    by_contra! h
    apply hdet
    apply Matrix.det_eq_zero_of_row_eq_zero k
    intro j
    rcases arrayLink_entry a b k j with hzero | hone
    · exact hzero
    · exact (Nat.not_lt_zero _ (lt_of_lt_of_le
        (Finset.card_pos.mpr ⟨j, mem_linkPrefix.mpr hone⟩) h)).elim
  have hbound (k : Fin (n + 1)) : (linkPrefix a b k).card ≤ n + 1 := by
    simpa only [Fintype.card_fin] using Finset.card_le_univ (linkPrefix a b k)
  have hc : StrictMono (fun k => (linkPrefix a b k).card) := by
    intro j k hjk
    apply Finset.card_lt_card
    refine lt_of_le_of_ne (linkPrefix_mono ha hjk.le) ?_
    intro heq
    apply hdet
    apply Matrix.det_zero_of_row_eq hjk.ne
    funext l
    have hm : l ∈ linkPrefix a b j ↔ l ∈ linkPrefix a b k := by rw [heq]
    rw [mem_linkPrefix, mem_linkPrefix] at hm
    rcases arrayLink_entry a b j l with hj | hj
    · rcases arrayLink_entry a b k l with hk | hk
      · exact hj.trans hk.symm
      · exact (zero_ne_one (hj.symm.trans (hm.mpr hk))).elim
    · exact hj.trans (hm.mp hj).symm
  let f (k : Fin (n + 1)) : Fin (n + 1) := ⟨(linkPrefix a b k).card - 1, by
    have := hbound k
    omega⟩
  have hf : StrictMono f := by
    intro j k hjk
    have hcard : (linkPrefix a b j).card < (linkPrefix a b k).card := hc hjk
    have := hpos j
    change (linkPrefix a b j).card - 1 < (linkPrefix a b k).card - 1
    omega
  have hi := congrArg Fin.val (congrFun hf.eq_id i)
  change (linkPrefix a b i).card - 1 = i.val at hi
  have := hpos i
  omega

open Classical in
private theorem arrayLink_interlaces_of_det_ne_zero {n : ℕ} {a : Fin n → ℤ}
    {b : Fin (n + 1) → ℤ} (ha : StrictMono a) (hb : StrictMono b)
    (hdet : (arrayLink a b).det ≠ 0) (i : Fin n) :
    b i.castSucc < a i ∧ a i ≤ b i.succ := by
  have hcard := linkPrefix_card_of_det_ne_zero ha hdet i.castSucc
  constructor
  · apply (mem_linkPrefix_castSucc i i.castSucc).1
    by_contra h
    have hsub : linkPrefix a b i.castSucc ⊆ Finset.Iio i.castSucc := by
      intro j hj
      apply Finset.mem_Iio.mpr
      exact lt_of_not_ge fun hle => h (linkPrefix_downward hb i hle hj)
    have hle := Finset.card_le_card hsub
    rw [Fin.card_Iio, hcard] at hle
    omega
  · apply le_of_not_gt
    intro h
    have hi := (mem_linkPrefix_castSucc i i.succ).2 h
    have hsub : Finset.Iic i.succ ⊆ linkPrefix a b i.castSucc :=
      fun _ hj => linkPrefix_downward hb i (Finset.mem_Iic.mp hj) hi
    have hle := Finset.card_le_card hsub
    rw [Fin.card_Iic, hcard] at hle
    simp only [Fin.val_succ, Fin.val_castSucc] at hle
    omega

open Classical in
private theorem arrayLink_det_of_interlaces {n : ℕ} {a : Fin n → ℤ}
    {b : Fin (n + 1) → ℤ} (hb : StrictMono b)
    (h : ∀ i : Fin n, b i.castSucc < a i ∧ a i ≤ b i.succ) :
    (arrayLink a b).det = 1 := by
  have htri : (arrayLink a b).IsLowerTriangular := by
    intro i j hij
    have hi : i.val < n := by
      have := j.isLt
      have : i.val < j.val := hij
      omega
    let k : Fin n := ⟨i.val, hi⟩
    change arrayLink a b k.castSucc j = 0
    have hle : k.succ ≤ j := hij
    rw [arrayLink_apply_castSucc, ite_eq_right (not_lt_of_ge ((h k).2.trans (hb.monotone hle)))]
  have hdiag (i : Fin (n + 1)) : arrayLink a b i i = 1 := by
    induction i using Fin.lastCases with
    | last => exact arrayLink_apply_last a b _
    | cast i => rw [arrayLink_apply_castSucc, ite_eq_left (h i).1]
  rw [Matrix.det_of_isLowerTriangular _ htri]
  simp only [hdiag, Finset.prod_const_one]

open Classical in
theorem arrayLink_det {n : ℕ} (a : Fin n → ℤ) (b : Fin (n + 1) → ℤ)
    (ha : StrictMono a) (hb : StrictMono b) :
    (arrayLink a b).det =
      (if ∀ i : Fin n, b i.castSucc < a i ∧ a i ≤ b i.succ then 1 else 0) := by
  split
  · exact arrayLink_det_of_interlaces hb ‹_›
  · by_contra hdet
    exact ‹¬ _› (arrayLink_interlaces_of_det_ne_zero ha hb hdet)

end KPZDirectedLandscape.TASEP
