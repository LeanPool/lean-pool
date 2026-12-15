/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.FirstLevels
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.OrderedPiecesAuxBasic
import Mathlib.Tactic

/-!
# The retention rule for `orderedPieces`

The rule `rule m p bad` removes the bad steps together with the good steps for which the
first-crossing interval of
one of the two coordinates is shorter than half of the step (it does not depend on any constant).
The proofs follow
Part V, Section 8.2:

* `card_rule_le`: a removed good step loses at least `κ K / 2` in a failing coordinate, and the
total loss is at
  most the negative variation (`firstLevels`), which is at most `C' K` per bad step;
* `order_le`, `endpoint_le`: the left endpoints of the first-crossing intervals represent the starts
of the retained
  steps within `C' K`, between the initial and terminal values, and they are ordered;
* `mult_le`: the sums of the two representatives increase by `c K / 2` per retained step and, for
the retained steps
  of one center, lie in an interval of length `2 C' K + 4 H₀`.
-/

@[expose] public section

namespace AhlbergHoffman.Strict.Improvement.OrderedPiecesAux

/-- A step fails to be kept when the first-crossing interval of one of the two coordinates is
shorter than half of
the step. -/
def Fails (m : ℕ) (p : ℕ → ℝ × ℝ) (i : ℕ) : Prop :=
  fcl (fun k => (p k).1) m i < ((p (i + 1)).1 - (p i).1) / 2 ∨
    fcl (fun k => (p k).2) m i < ((p (i + 1)).2 - (p i).2) / 2

open Classical in
/-- The removed set: the bad steps and the good steps that fail to be kept. -/
noncomputable def rule (m : ℕ) (p : ℕ → ℝ × ℝ) (bad : Finset ℕ) : Finset ℕ :=
  bad ∪ (Finset.range m).filter (fun i => i ∉ bad ∧ Fails m p i)

theorem mem_rule {m : ℕ} {p : ℕ → ℝ × ℝ} {bad : Finset ℕ} {i : ℕ} :
    i ∈ rule m p bad ↔ i ∈ bad ∨ (i < m ∧ i ∉ bad ∧ Fails m p i) := by
  simp [rule]

theorem mem_retained {m : ℕ} {p : ℕ → ℝ × ℝ} {bad : Finset ℕ} {i : ℕ} :
    i ∈ Finset.range m \ rule m p bad ↔ i < m ∧ i ∉ bad ∧ ¬ Fails m p i := by
  rw [Finset.mem_sdiff, mem_rule, Finset.mem_range]
  tauto

theorem subset_rule (m : ℕ) (p : ℕ → ℝ × ℝ) (bad : Finset ℕ) : bad ⊆ rule m p bad :=
  fun _ hi => mem_rule.2 (Or.inl hi)

theorem rule_subset_range {m : ℕ} (p : ℕ → ℝ × ℝ) {bad : Finset ℕ} (hbad : bad ⊆ Finset.range m) :
    rule m p bad ⊆ Finset.range m := by
  intro i hi
  rcases mem_rule.1 hi with h | ⟨him, -, -⟩
  · exact hbad h
  · exact Finset.mem_range.2 him

/-- One coordinate: the good steps whose first-crossing interval is shorter than half of the step
are few.
-/
theorem card_fail_le (f : ℕ → ℝ) (m : ℕ) (bad : Finset ℕ) (hbad : bad ⊆ Finset.range m) (B g : ℝ)
    (hg : 0 < g) (hB : ∀ i < m, |f (i + 1) - f i| ≤ B)
    (hgood : ∀ i < m, i ∉ bad → g ≤ f (i + 1) - f i) :
    (((Finset.range m).filter (fun i => i ∉ bad ∧ fcl f m i < (f (i + 1) - f i) / 2)).card : ℝ) *
      (g / 2) ≤ B * bad.card := by
  classical
  obtain ⟨h1, -, -, -, h5, h6⟩ := firstLevels f m (runMax f) (isGreatest_runMax f)
  set F := (Finset.range m).filter (fun i => i ∉ bad ∧ fcl f m i < (f (i + 1) - f i) / 2) with hF
  have hnn : ∀ i ∈ Finset.range m, 0 ≤ max (f (i + 1) - f i) 0 - fcl f m i := fun i hi =>
    sub_nonneg.2 (h1 i (Finset.mem_range.1 hi))
  have hFi : ∀ i ∈ F, g / 2 ≤ max (f (i + 1) - f i) 0 - fcl f m i := by
    intro i hi
    obtain ⟨him, hib, hlt⟩ := Finset.mem_filter.1 hi
    have hgi := hgood i (Finset.mem_range.1 him) hib
    rw [max_eq_left (by linarith)]
    linarith
  calc (F.card : ℝ) * (g / 2) = ∑ _i ∈ F, g / 2 := by simp
    _ ≤ ∑ i ∈ F, (max (f (i + 1) - f i) 0 - fcl f m i) := Finset.sum_le_sum hFi
    _ ≤ ∑ i ∈ Finset.range m, (max (f (i + 1) - f i) 0 - fcl f m i) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun i hi _ => hnn i hi)
    _ ≤ ∑ i ∈ Finset.range m, max (f i - f (i + 1)) 0 := by
        have : ∑ i ∈ Finset.range m, (max (f (i + 1) - f i) 0 - fcl f m i) =
            ∑ i ∈ Finset.range m, max (f (i + 1) - f i) 0 - max (f m - f 0) 0 := h5
        rw [this]
        exact h6
    _ = ∑ i ∈ bad, max (f i - f (i + 1)) 0 := by
        symm
        refine Finset.sum_subset hbad ?_
        intro i hi hib
        have hgi := hgood i (Finset.mem_range.1 hi) hib
        exact max_eq_right (by linarith)
    _ ≤ ∑ _i ∈ bad, B := by
        refine Finset.sum_le_sum ?_
        intro i hi
        have hb := hB i (Finset.mem_range.1 (hbad hi))
        refine max_le ?_ ((abs_nonneg _).trans hb)
        have := (abs_le.1 hb).1
        linarith
    _ = B * bad.card := by simp [mul_comm]

/-- The removed set has at most `(1 + 4 C' / κ) |bad|` elements. -/
theorem card_rule_le {K κ C' : ℝ} (hK : 0 < K) (hκ : 0 < κ) {m : ℕ} {p : ℕ → ℝ × ℝ}
    {bad : Finset ℕ} (hbad : bad ⊆ Finset.range m)
    (h1 : ∀ i < m, |(p (i + 1)).1 - (p i).1| ≤ C' * K ∧ |(p (i + 1)).2 - (p i).2| ≤ C' * K)
    (h2 : ∀ i < m, i ∉ bad → κ * K ≤ (p (i + 1)).1 - (p i).1 ∧ κ * K ≤ (p (i + 1)).2 - (p i).2) :
    ((rule m p bad).card : ℝ) ≤ (1 + 4 * C' / κ) * (bad.card : ℝ) := by
  classical
  set F1 := (Finset.range m).filter
    (fun i => i ∉ bad ∧ fcl (fun k => (p k).1) m i < ((p (i + 1)).1 - (p i).1) / 2) with hF1
  set F2 := (Finset.range m).filter
    (fun i => i ∉ bad ∧ fcl (fun k => (p k).2) m i < ((p (i + 1)).2 - (p i).2) / 2) with hF2
  have hsub : rule m p bad ⊆ bad ∪ (F1 ∪ F2) := by
    intro i hi
    rcases mem_rule.1 hi with h | ⟨him, hib, hf | hf⟩
    · exact Finset.mem_union_left _ h
    · exact Finset.mem_union_right _ (Finset.mem_union_left _
        (Finset.mem_filter.2 ⟨Finset.mem_range.2 him, hib, hf⟩))
    · exact Finset.mem_union_right _ (Finset.mem_union_right _
        (Finset.mem_filter.2 ⟨Finset.mem_range.2 him, hib, hf⟩))
  have hc : (rule m p bad).card ≤ bad.card + (F1.card + F2.card) :=
    (Finset.card_le_card hsub).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_left (Finset.card_union_le _ _) _))
  have hc' : ((rule m p bad).card : ℝ) ≤ bad.card + (F1.card + F2.card) := by exact_mod_cast hc
  have hκK : 0 < κ * K := mul_pos hκ hK
  have e1 := card_fail_le (fun k => (p k).1) m bad hbad (C' * K) (κ * K) hκK
    (fun i hi => (h1 i hi).1) (fun i hi hb => (h2 i hi hb).1)
  have e2 := card_fail_le (fun k => (p k).2) m bad hbad (C' * K) (κ * K) hκK
    (fun i hi => (h1 i hi).2) (fun i hi hb => (h2 i hi hb).2)
  have key : ∀ (F : Finset ℕ), (F.card : ℝ) * (κ * K / 2) ≤ C' * K * bad.card →
      (F.card : ℝ) ≤ 2 * C' / κ * bad.card := by
    intro F hF
    rw [div_mul_eq_mul_div, le_div_iff₀ hκ]
    refine le_of_mul_le_mul_right ?_ hK
    linarith
  have k1 := key F1 e1
  have k2 := key F2 e2
  have : (1 + 4 * C' / κ) * (bad.card : ℝ) =
      bad.card + (2 * C' / κ * bad.card + 2 * C' / κ * bad.card) := by ring
  linarith

/-- The data of a retained step in the two coordinates. -/
theorem keep_of_mem {K κ C' : ℝ} (hK : 0 < K) (hκ : 0 < κ) {m : ℕ} {p : ℕ → ℝ × ℝ}
    {bad : Finset ℕ}
    (h1 : ∀ i < m, |(p (i + 1)).1 - (p i).1| ≤ C' * K ∧ |(p (i + 1)).2 - (p i).2| ≤ C' * K)
    (h2 : ∀ i < m, i ∉ bad → κ * K ≤ (p (i + 1)).1 - (p i).1 ∧ κ * K ≤ (p (i + 1)).2 - (p i).2)
    {i : ℕ} (hi : i ∈ Finset.range m \ rule m p bad) :
    CoordKeep (fun k => (p k).1) m i (C' * K) ∧ CoordKeep (fun k => (p k).2) m i (C' * K) := by
  obtain ⟨him, hib, hnf⟩ := mem_retained.1 hi
  obtain ⟨a1, a2⟩ := h2 i him hib
  have hκK : 0 < κ * K := mul_pos hκ hK
  have hb := h1 i him
  unfold Fails at hnf
  push Not at hnf
  refine ⟨⟨?_, (le_abs_self _).trans hb.1, hnf.1⟩, ⟨?_, (le_abs_self _).trans hb.2, hnf.2⟩⟩
  · change 0 < (p (i + 1)).1 - (p i).1
    linarith
  · change 0 < (p (i + 1)).2 - (p i).2
    linarith

/-- The retained centers are ordered up to `2 C' K + 2 H₀`. -/
theorem order_le {K κ C' H₀ : ℝ} (hK : 0 < K) (hκ : 0 < κ) (hC' : 0 < C') {m : ℕ}
    {p : ℕ → ℝ × ℝ} {bad : Finset ℕ}
    (h1 : ∀ i < m, |(p (i + 1)).1 - (p i).1| ≤ C' * K ∧ |(p (i + 1)).2 - (p i).2| ≤ C' * K)
    (h2 : ∀ i < m, i ∉ bad → κ * K ≤ (p (i + 1)).1 - (p i).1 ∧ κ * K ≤ (p (i + 1)).2 - (p i).2)
    (q : ℕ → ℝ × ℝ) (hq : ∀ i < m, |(q i).1 - (p i).1| ≤ H₀ ∧ |(q i).2 - (p i).2| ≤ H₀) :
    ∀ i ∈ Finset.range m \ rule m p bad, ∀ j ∈ Finset.range m \ rule m p bad, i < j →
      -(2 * C' * K + 2 * H₀) ≤ (q j).1 - (q i).1 ∧ -(2 * C' * K + 2 * H₀) ≤ (q j).2 - (q i).2 := by
  intro i hi j hj hij
  obtain ⟨a1, a2⟩ := keep_of_mem hK hκ h1 h2 hi
  obtain ⟨b1, b2⟩ := keep_of_mem hK hκ h1 h2 hj
  have hqi := hq i (Finset.mem_range.1 (Finset.mem_sdiff.1 hi).1)
  have hqj := hq j (Finset.mem_range.1 (Finset.mem_sdiff.1 hj).1)
  have o1 : (p i).1 - C' * K ≤ (p j).1 := a1.order b1 hij
  have o2 : (p i).2 - C' * K ≤ (p j).2 := a2.order b2 hij
  have hB : 0 < C' * K := mul_pos hC' hK
  obtain ⟨x1, x2⟩ := abs_le.1 hqi.1
  obtain ⟨y1, y2⟩ := abs_le.1 hqj.1
  obtain ⟨u1, u2⟩ := abs_le.1 hqi.2
  obtain ⟨v1, v2⟩ := abs_le.1 hqj.2
  constructor <;> linarith

/-- The retained centers are comparable with the initial and terminal cuts up to `C' K + H₀`. -/
theorem endpoint_le {K κ C' H₀ : ℝ} (hK : 0 < K) (hκ : 0 < κ) (hC' : 0 < C')
    {m : ℕ} {p : ℕ → ℝ × ℝ} {bad : Finset ℕ}
    (h1 : ∀ i < m, |(p (i + 1)).1 - (p i).1| ≤ C' * K ∧ |(p (i + 1)).2 - (p i).2| ≤ C' * K)
    (h2 : ∀ i < m, i ∉ bad → κ * K ≤ (p (i + 1)).1 - (p i).1 ∧ κ * K ≤ (p (i + 1)).2 - (p i).2)
    (q : ℕ → ℝ × ℝ) (hq : ∀ i < m, |(q i).1 - (p i).1| ≤ H₀ ∧ |(q i).2 - (p i).2| ≤ H₀) :
    ∀ i ∈ Finset.range m \ rule m p bad,
      -(C' * K + H₀) ≤ (q i).1 - (p 0).1 ∧ -(C' * K + H₀) ≤ (q i).2 - (p 0).2 ∧
      -(C' * K + H₀) ≤ (p m).1 - (q i).1 ∧ -(C' * K + H₀) ≤ (p m).2 - (q i).2 := by
  intro i hi
  obtain ⟨a1, a2⟩ := keep_of_mem hK hκ h1 h2 hi
  have hqi := hq i (Finset.mem_range.1 (Finset.mem_sdiff.1 hi).1)
  have s1 : (p 0).1 - C' * K ≤ (p i).1 := a1.start
  have s2 : (p 0).2 - C' * K ≤ (p i).2 := a2.start
  have e1 : (p i).1 ≤ (p m).1 := a1.le_end
  have e2 : (p i).2 ≤ (p m).2 := a2.le_end
  have hB : 0 < C' * K := mul_pos hC' hK
  obtain ⟨x1, x2⟩ := abs_le.1 hqi.1
  obtain ⟨u1, u2⟩ := abs_le.1 hqi.2
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

/-- The sum of the two representatives of the start of a step. -/
noncomputable def repSum (p : ℕ → ℝ × ℝ) (i : ℕ) : ℝ :=
  runMax (fun k => (p k).1) i + runMax (fun k => (p k).2) i

/-- The retained steps of one center have bounded multiplicity. -/
theorem mult_le {K κ c C' H₀ : ℝ} (hK : 0 < K) (hκ : 0 < κ) (hc : 0 < c) (hC' : 0 < C')
    (hH₀ : 0 ≤ H₀) {m : ℕ} {p : ℕ → ℝ × ℝ} {bad : Finset ℕ}
    (h1 : ∀ i < m, |(p (i + 1)).1 - (p i).1| ≤ C' * K ∧ |(p (i + 1)).2 - (p i).2| ≤ C' * K)
    (h2 : ∀ i < m, i ∉ bad → κ * K ≤ (p (i + 1)).1 - (p i).1 ∧ κ * K ≤ (p (i + 1)).2 - (p i).2 ∧
      c * K ≤ ((p (i + 1)).1 - (p i).1) + ((p (i + 1)).2 - (p i).2))
    (q : ℕ → ℝ × ℝ) (hq : ∀ i < m, |(q i).1 - (p i).1| ≤ H₀ ∧ |(q i).2 - (p i).2| ≤ H₀)
    (z : ℝ × ℝ) :
    (((Finset.range m \ rule m p bad).filter (fun i => q i = z)).card : ℝ) ≤
      1 + 4 * (C' * K + 2 * H₀) / (c * K) := by
  have hcK : 0 < c * K := mul_pos hc hK
  have hB : 0 < C' * K := mul_pos hC' hK
  have h2' : ∀ i < m, i ∉ bad → κ * K ≤ (p (i + 1)).1 - (p i).1 ∧ κ * K ≤ (p (i + 1)).2 - (p i).2 :=
    fun i hi hb => ⟨(h2 i hi hb).1, (h2 i hi hb).2.1⟩
  set S := (Finset.range m \ rule m p bad).filter (fun i => q i = z) with hS
  have hnn : (0 : ℝ) ≤ 4 * (C' * K + 2 * H₀) / (c * K) := by positivity
  rcases S.eq_empty_or_nonempty with he | hne
  · rw [he]
    simp only [Finset.card_empty, Nat.cast_zero]
    linarith
  · have hmem : ∀ i ∈ S, i ∈ Finset.range m \ rule m p bad ∧ q i = z := fun i hi =>
      Finset.mem_filter.1 hi
    have key := card_sub_one_mul_le (repSum p) (c * K / 2) (z.1 + z.2 - 2 * H₀) S
      (z.1 + z.2 + 2 * H₀ + 2 * (C' * K)) ?_ ?_ hne
    · have : (S.card : ℝ) - 1 ≤ 4 * (C' * K + 2 * H₀) / (c * K) := by
        rw [le_div_iff₀ hcK]
        linarith
      linarith
    · intro i hi
      obtain ⟨hi1, hi2⟩ := hmem i hi
      obtain ⟨a1, a2⟩ := keep_of_mem hK hκ h1 h2' hi1
      have hqi := hq i (Finset.mem_range.1 (Finset.mem_sdiff.1 hi1).1)
      rw [hi2] at hqi
      obtain ⟨x1, x2⟩ := abs_le.1 hqi.1
      obtain ⟨u1, u2⟩ := abs_le.1 hqi.2
      have r1 : (p i).1 ≤ runMax (fun k => (p k).1) i := a1.le_runMax
      have r2 : (p i).2 ≤ runMax (fun k => (p k).2) i := a2.le_runMax
      have t1 : runMax (fun k => (p k).1) i < (p i).1 + C' * K := a1.runMax_lt
      have t2 : runMax (fun k => (p k).2) i < (p i).2 + C' * K := a2.runMax_lt
      unfold repSum
      constructor <;> linarith
    · intro i hi j hj hij
      obtain ⟨hi1, -⟩ := hmem i hi
      obtain ⟨hj1, -⟩ := hmem j hj
      obtain ⟨a1, a2⟩ := keep_of_mem hK hκ h1 h2' hi1
      have g1 := a1.gap hij
      have g2 := a2.gap hij
      have him := Finset.mem_range.1 (Finset.mem_sdiff.1 hi1).1
      have hib := (mem_retained.1 hi1).2.1
      have hcc := (h2 i him hib).2.2
      unfold repSum
      linarith

/-- All conclusions of `orderedPieces` for the rule `rule`. -/
theorem main {K κ c C' H₀ : ℝ} (hK : 0 < K) (hκ : 0 < κ) (hc : 0 < c) (hC' : 0 < C')
    (hH₀ : 0 ≤ H₀) {m : ℕ} {p : ℕ → ℝ × ℝ} {bad : Finset ℕ} (hbad : bad ⊆ Finset.range m)
    (h1 : ∀ i < m, |(p (i + 1)).1 - (p i).1| ≤ C' * K ∧ |(p (i + 1)).2 - (p i).2| ≤ C' * K)
    (h2 : ∀ i < m, i ∉ bad → κ * K ≤ (p (i + 1)).1 - (p i).1 ∧ κ * K ≤ (p (i + 1)).2 - (p i).2 ∧
      c * K ≤ ((p (i + 1)).1 - (p i).1) + ((p (i + 1)).2 - (p i).2)) :
    bad ⊆ rule m p bad ∧ rule m p bad ⊆ Finset.range m ∧
      ((rule m p bad).card : ℝ) ≤ (1 + 4 * C' / κ) * (bad.card : ℝ) ∧
      ∀ q : ℕ → ℝ × ℝ, (∀ i < m, |(q i).1 - (p i).1| ≤ H₀ ∧ |(q i).2 - (p i).2| ≤ H₀) →
        (∀ i ∈ Finset.range m \ rule m p bad, ∀ j ∈ Finset.range m \ rule m p bad, i < j →
          -(2 * C' * K + 2 * H₀) ≤ (q j).1 - (q i).1 ∧ -(2 * C' * K + 2 * H₀) ≤ (q j).2 - (q i).2) ∧
        (∀ i ∈ Finset.range m \ rule m p bad,
          -(C' * K + H₀) ≤ (q i).1 - (p 0).1 ∧ -(C' * K + H₀) ≤ (q i).2 - (p 0).2 ∧
          -(C' * K + H₀) ≤ (p m).1 - (q i).1 ∧ -(C' * K + H₀) ≤ (p m).2 - (q i).2) ∧
        ∀ z : ℝ × ℝ, (((Finset.range m \ rule m p bad).filter (fun i => q i = z)).card : ℝ) ≤
          1 + 4 * (C' * K + 2 * H₀) / (c * K) := by
  have h2' : ∀ i < m, i ∉ bad → κ * K ≤ (p (i + 1)).1 - (p i).1 ∧ κ * K ≤ (p (i + 1)).2 - (p i).2 :=
    fun i hi hb => ⟨(h2 i hi hb).1, (h2 i hi hb).2.1⟩
  refine ⟨subset_rule m p bad, rule_subset_range p hbad, card_rule_le hK hκ hbad h1 h2', ?_⟩
  intro q hq
  exact ⟨order_le hK hκ hC' h1 h2' q hq, endpoint_le hK hκ hC' h1 h2' q hq,
    mult_le hK hκ hc hC' hH₀ h1 h2 q hq⟩

end AhlbergHoffman.Strict.Improvement.OrderedPiecesAux
