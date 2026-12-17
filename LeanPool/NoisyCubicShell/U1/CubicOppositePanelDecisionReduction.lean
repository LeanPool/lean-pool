/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.NoisyCubicShell.U1.CubicOppositePanelRisk

/-! # Cubic Opposite Panel Decision Reduction -/

@[expose] public section

namespace U1.N5
open Finset U1.OpenFace U1.Chi
noncomputable section
attribute [local instance] Classical.propDecidable

private theorem bitRisk_mono_add_bad {Q : Type*} [Fintype Q] (μ : Q → ℝ) (hμ : ∀ q, 0 ≤ μ q)
    (d d' t : Q → Bit) (bad : Q → Prop) (h : ∀ q, ¬bad q → d q = d' q) :
    bitRisk μ d t ≤ bitRisk μ d' t + finiteEventMass μ bad :=
  by
  unfold bitRisk finiteEventMass
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro q _
  by_cases hq : bad q
  · by_cases he : d q ≠ t q <;> by_cases he' : d' q ≠ t q <;> simp [hq, he, he', hμ q]
  · by_cases he : d' q ≠ t q <;> simp [hq, h q hq, he]

private theorem bitRisk_add_bit (a b c : Bit) : a + c ≠ b + c ↔ a ≠ b := by simp

/-- Once the right observation is fixed, any rule using that observation and
the raw left word induces a rule on the oriented left word. Estimating the
shared bit from the right word gives the opposite comparison. -/
theorem finiteBitMinimum_key_reduction {L U O V : Type*} [Fintype L] [Fintype U] [Finite O]
    [Finite V] (μ : L → ℝ) (ν : U → ℝ) (hμ : ∀ l, 0 ≤ μ l) (hμN : ∑ l, μ l = 1)
    (hν : ∀ u, 0 ≤ ν u) (hνN : ∑ u, ν u = 1) (left : L → O) (right : U → V) (target : L → Bit)
    (key : U → Bit) (orient : Bit → O → O) (hOrient : ∀ b, Function.Involutive (orient b))
    (estimate : V → Bit) :
    let joint := spinDataProduct μ ν
    let read (z : L × U) := (orient (key z.2) (left z.1), right z.2)
    let risk :=
      finiteBitMinimum (fun d => bitRisk joint (d ∘ read) (fun z => target z.1 + key z.2))
    let lower := finiteBitMinimum (fun d => bitRisk μ (d ∘ left) target)
    lower ≤ risk ∧ risk - lower ≤ bitRisk ν (estimate ∘ right) key :=
  by
  classical
  dsimp only
  let J := spinDataProduct μ ν
  let read (z : L × U) := (orient (key z.2) (left z.1), right z.2)
  let T (z : L × U) := target z.1 + key z.2
  let Lrisk (d : O → Bit) := bitRisk μ (d ∘ left) target
  let Jrisk (d : O × V → Bit) := bitRisk J (d ∘ read) T
  let hL := finiteBitMinimum_isLeast Lrisk
  let hJ := finiteBitMinimum_isLeast Jrisk
  change
    finiteBitMinimum Lrisk ≤ finiteBitMinimum Jrisk ∧
      finiteBitMinimum Jrisk - finiteBitMinimum Lrisk ≤ _
  have hJr (d : O × V → Bit) :
    Jrisk d = ∑ u, ν u * Lrisk (fun w => d (orient (key u) w, right u) + key u) :=
    by
    unfold Jrisk J Lrisk
    rw [bitRisk]
    refine Eq.trans (spinDataProduct_event μ ν (fun l u => d (read (l, u)) ≠ T (l, u))) ?_
    apply sum_congr rfl
    intro u _
    congr 1
    unfold bitRisk
    congr 1
    funext l
    apply propext
    change
      d (orient (key u) (left l), right u) ≠ target l + key u ↔
        d (orient (key u) (left l), right u) + key u ≠ target l
    have hh : key u + key u = 0 := by rcases bit_cases (key u) with a | a <;> (rw [a]; decide)
    rw [← bitRisk_add_bit _ _ (key u), add_assoc, hh, add_zero]
  constructor
  · obtain ⟨d, hd⟩ := hJ.1
    rw [← hd, hJr]
    calc
      _ = (∑ u, ν u) * finiteBitMinimum Lrisk := by rw [hνN, one_mul]
      _ = ∑ u, ν u * finiteBitMinimum Lrisk := by rw [sum_mul]
      _ ≤ _ := sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (hL.2 ⟨_, rfl⟩) (hν u)
  · obtain ⟨d, hd⟩ := hL.1
    let plug (w : O × V) : Bit := d (orient (estimate w.2) w.1) + estimate w.2
    let ideal (z : L × U) : Bit := d (left z.1) + key z.2
    let bad (z : L × U) := estimate (right z.2) ≠ key z.2
    have hplug :=
      bitRisk_mono_add_bad J (spinDataProduct_nonneg _ _ hμ hν) (plug ∘ read) ideal T bad
        (fun z hz => by
          have hk : estimate (right z.2) = key z.2 := not_not.mp hz
          change
            d (orient (estimate (right z.2)) (orient (key z.2) (left z.1))) +
                estimate (right z.2) =
              d (left z.1) + key z.2
          rw [hk, hOrient])
    have hideal : bitRisk J ideal T = Lrisk d :=
      by
      unfold J bitRisk
      rw [spinDataProduct_event μ ν (fun l u => ideal (l, u) ≠ T (l, u))]
      simp only [ideal, T, bitRisk_add_bit]
      rw [← sum_mul, hνN, one_mul]
      rfl
    have hbad : finiteEventMass J bad = bitRisk ν (estimate ∘ right) key :=
      by
      unfold J
      rw [spinDataProduct_event μ ν (fun l u => bad (l, u))]
      unfold bitRisk finiteEventMass
      apply sum_congr rfl
      intro u _
      by_cases hu : estimate (right u) ≠ key u <;> simp [bad, hu, hμN]
    rw [hideal, hbad, hd] at hplug
    have ho := hJ.2 (show Jrisk plug ∈ Set.range Jrisk from ⟨plug, rfl⟩)
    change Jrisk plug ≤ _ at hplug
    linarith

end
end U1.N5
