/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.Kamae1973.SectionFiveMechanicalLanguage
public import LeanPool.FiniteStateNormality.Agafonov.Kamae1973.SectionFiveLinearComplexity

/-!
# Factor complexity of affine-floor selectors

The indicator of the range of k ↦ ⌊b * k + c⌋ has at most
⌈c⌉₊ + n + 1 factors of length n: the initial ⌈c⌉₊ starts
contribute at most that many factors, and the mechanical-word tail
contributes at most n + 1.

Kamae (1973), Example 2, p. 149.
-/

@[expose] public section



namespace Agafonov
namespace Kamae1973

private noncomputable def mechanicalPhase (t : ℝ) : ℝ :=
  if Int.fract t = 0 then 1 else Int.fract t

private theorem mechanicalWord_eq_fract
    (a t : ℝ) (n : ℕ) :
    mechanicalWord a t n = mechanicalWord a (Int.fract t) n := by
  funext j
  simp only [mechanicalWord]
  have hleft :
      t + ((j.val + 1 : ℕ) : ℝ) * a =
        (⌊t⌋ : ℝ) + (Int.fract t + ((j.val + 1 : ℕ) : ℝ) * a) := by
    calc
      t + ((j.val + 1 : ℕ) : ℝ) * a =
          ((⌊t⌋ : ℝ) + Int.fract t) +
            ((j.val + 1 : ℕ) : ℝ) * a := by
              rw [Int.floor_add_fract]
      _ = (⌊t⌋ : ℝ) +
            (Int.fract t + ((j.val + 1 : ℕ) : ℝ) * a) := by
              rw [add_assoc]
  have hright :
      t + (j.val : ℕ) * a =
        (⌊t⌋ : ℝ) + (Int.fract t + (j.val : ℕ) * a) := by
    calc
      t + (j.val : ℕ) * a =
          ((⌊t⌋ : ℝ) + Int.fract t) + (j.val : ℕ) * a := by
            rw [Int.floor_add_fract]
      _ = (⌊t⌋ : ℝ) + (Int.fract t + (j.val : ℕ) * a) := by
            rw [add_assoc]
  rw [hleft, hright]
  simp only [Int.ceil_intCast_add, add_sub_add_left_eq_sub]

private theorem mechanicalPhase_mem (t : ℝ) :
    mechanicalPhase t ∈ Set.Ioc (0 : ℝ) 1 := by
  by_cases h : Int.fract t = 0
  · simp [mechanicalPhase, h]
  · have hpos : 0 < Int.fract t :=
      lt_of_le_of_ne (Int.fract_nonneg t) (Ne.symm h)
    simpa [mechanicalPhase, h] using
      (show 0 < Int.fract t ∧ Int.fract t ≤ 1 from
        ⟨hpos, (Int.fract_lt_one t).le⟩)

private theorem mechanicalWord_eq_phase
    (a t : ℝ) (n : ℕ) :
    mechanicalWord a t n =
      mechanicalWord a (mechanicalPhase t) n := by
  unfold mechanicalPhase
  by_cases h : Int.fract t = 0
  · simp only [ite_eq_left h]
    have ht : t = (⌊t⌋ : ℝ) := by
      calc
        t = (⌊t⌋ : ℝ) + Int.fract t :=
          (Int.floor_add_fract t).symm
        _ = (⌊t⌋ : ℝ) := by rw [h, add_zero]
    have hzero :
        mechanicalWord a t n = mechanicalWord a 0 n := by
      rw [ht]
      funext j
      simp only [mechanicalWord, Int.ceil_intCast_add,
        add_sub_add_left_eq_sub, zero_add]
    calc
      mechanicalWord a t n = mechanicalWord a 0 n := hzero
      _ = mechanicalWord a 1 n := by
        simpa using (mechanicalWord_add_one a 0 n).symm
  · simp only [ite_eq_right h]
    exact mechanicalWord_eq_fract a t n

/-- The affine-floor range indicator has at most ⌈c⌉₊ exceptional
initial factors and at most n + 1 factors on its mechanical-word tail.
Kamae (1973), Example 2, p. 149. -/
theorem affineFloor_factorComplexity_le
    (b c : ℝ) (hb : 1 ≤ b) (hc : 0 ≤ c) (n : ℕ) :
    factorComplexity
        (rangeIndicator (affineFloorSelector b c)) n ≤
      Nat.ceil c + n + 1 := by
  classical
  let x : ℕ → Bool := rangeIndicator (affineFloorSelector b c)
  let M : ℕ := Nat.ceil c
  let exceptional : Set (Fin n → Bool) :=
    (fun i : Fin M => fun j : Fin n => x (i.val + j.val)) '' Set.univ
  have hexceptional_card : exceptional.ncard ≤ M := by
    change
      ((fun i : Fin M => fun j : Fin n => x (i.val + j.val)) ''
        Set.univ).ncard ≤ M
    calc
      _ ≤ (Set.univ : Set (Fin M)).ncard := Set.ncard_image_le
      _ = M := by simp
  have hbpos : 0 < b := lt_of_lt_of_le zero_lt_one hb
  have ha0 : 0 < b⁻¹ := inv_pos.mpr hbpos
  have ha1 : b⁻¹ ≤ 1 := (inv_le_one₀ hbpos).2 hb
  have htail_card :
      (mechanicalLanguage (b⁻¹) n).ncard ≤ n + 1 :=
    mechanicalLanguage_ncard_le (b⁻¹) ha0 ha1 n
  have hsubset :
      factorLanguage x n ⊆ exceptional ∪ mechanicalLanguage (b⁻¹) n := by
    intro w hw
    rcases hw with ⟨i, rfl⟩
    by_cases hi : i < M
    · left
      exact ⟨⟨i, hi⟩, Set.mem_univ _, rfl⟩
    · right
      have hm : Nat.ceil c ≤ i := by
        have hm' : M ≤ i := by omega
        simpa [M] using hm'
      let t : ℝ := ((i : ℝ) - c) / b
      have hblock :
          (fun j : Fin n => x (i + j.val)) =
            mechanicalWord (b⁻¹) t n := by
        simpa [x, t] using
          (affineFloor_indicator_block_eq_mechanicalWord
            b c hb hc hm n)
      exact ⟨mechanicalPhase t, mechanicalPhase_mem t,
        hblock.trans (mechanicalWord_eq_phase (b⁻¹) t n)⟩
  have hwhole_finite :
      (exceptional ∪ mechanicalLanguage (b⁻¹) n).Finite :=
    Set.toFinite _
  have hfactor_card :
      (factorLanguage x n).ncard ≤
        (exceptional ∪ mechanicalLanguage (b⁻¹) n).ncard :=
    Set.ncard_le_ncard hsubset hwhole_finite
  change (factorLanguage x n).ncard ≤ Nat.ceil c + n + 1
  calc
    (factorLanguage x n).ncard ≤
        (exceptional ∪ mechanicalLanguage (b⁻¹) n).ncard :=
      hfactor_card
    _ ≤ exceptional.ncard + (mechanicalLanguage (b⁻¹) n).ncard :=
      Set.ncard_union_le _ _
    _ ≤ M + (n + 1) :=
      Nat.add_le_add hexceptional_card htail_card
    _ = Nat.ceil c + n + 1 := by
      simp [M, Nat.add_assoc]

/-- The affine-floor range indicator is completely deterministic.
The factor-complexity estimate above and the compiled linear-complexity
criterion give the conclusion in Kamae (1973), Example 2, p. 149. -/
theorem affineFloor_conditionFour
    (b c : ℝ) (hb : 1 ≤ b) (hc : 0 ≤ c) :
    ConditionFour (affineFloorSelector b c) := by
  change IsCompletelyDeterministic
    (rangeIndicator (affineFloorSelector b c))
  exact completelyDeterministic_of_factorComplexity_le_linear
    (rangeIndicator (affineFloorSelector b c)) (Nat.ceil c)
    (affineFloor_factorComplexity_le b c hb hc)

end Kamae1973
end Agafonov
