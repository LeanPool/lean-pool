/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.MeasureTheory.MeasurableSpace.Defs
import Mathlib.MeasureTheory.Measure.NullMeasurable
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.Linarith

/-! Selecting the first successful level of the profile cost tests (pl:2488). -/

public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace FPPCurvature

/-- A sequence of measurable success events with stretched exponential failures gives a
measurable level, with the success guarantee on the union of the events. -/
theorem profileCost_exists_good_level {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (G : ℕ → Set Ω) (hG : ∀ n, MeasurableSet (G n))
    {c C θ : ℝ} (hc : 0 < c) (hθ : 0 < θ)
    (htail : ∀ n : ℕ, 1 ≤ n → P (G n)ᶜ ≤ ENNReal.ofReal (C * Real.exp (-(c * (n : ℝ) ^ θ)))) :
    ∃ Z : Ω → ℕ, Measurable Z ∧ (∀ ω, 1 ≤ Z ω) ∧
      (∀ v : ℝ, 1 ≤ v →
        P {ω | v < (Z ω : ℝ)} ≤ ENNReal.ofReal (C * Real.exp (-(c * (1 / 2 : ℝ) ^ θ * v ^ θ)))) ∧
      ∀ᵐ ω ∂P, ω ∈ G (Z ω) := by
  classical
  let U := ⋃ n : ℕ, G (n + 1)
  have hU : MeasurableSet U := MeasurableSet.iUnion fun n => hG (n + 1)
  have hex (ω : Ω) (hω : ω ∈ U) : ∃ n : ℕ, ω ∈ G (n + 1) := mem_iUnion.mp hω
  let Z (ω : Ω) := if hω : ω ∈ U then Nat.find (hex ω hω) + 1 else 1
  have hZpos (ω : Ω) : 1 ≤ Z ω := by
    unfold Z
    split <;> omega
  have hZgood (ω : Ω) (hω : ω ∈ U) : ω ∈ G (Z ω) := by
    rw [show Z ω = Nat.find (hex ω hω) + 1 from dite_eq_left hω]
    exact Nat.find_spec (hex ω hω)
  have hZle (ω : Ω) (n : ℕ) (hn : 1 ≤ n) (hω : ω ∈ G n) : Z ω ≤ n := by
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k + 1 := ⟨n - 1, by omega⟩
    have hu : ω ∈ U := mem_iUnion.mpr ⟨k, hω⟩
    rw [show Z ω = Nat.find (hex ω hu) + 1 from dite_eq_left hu]
    exact Nat.succ_le_succ (Nat.find_min' (hex ω hu) hω)
  have hZ : Measurable Z := by
    apply measurable_to_countable'
    intro n
    have hinside : MeasurableSet
        (U ∩ G n ∩ (⋂ k : ℕ, ⋂ _ : 1 ≤ k ∧ k < n, (G k)ᶜ)) :=
      (hU.inter (hG n)).inter <| MeasurableSet.iInter fun k =>
        MeasurableSet.iInter fun _ => (hG k).compl
    by_cases hn : 1 ≤ n
    · have hset : Z ⁻¹' {n} =
          (U ∩ G n ∩ (⋂ k : ℕ, ⋂ _ : 1 ≤ k ∧ k < n, (G k)ᶜ)) ∪
          (if n = 1 then Uᶜ else ∅) := by
        ext ω
        change Z ω = n ↔ _
        constructor
        · intro hz
          by_cases hω : ω ∈ U
          · left
            refine ⟨⟨hω, hz ▸ hZgood ω hω⟩, mem_iInter.mpr fun k => mem_iInter.mpr fun hk hbad =>
            ?_⟩
            exact (not_le_of_gt hk.2) (hz ▸ hZle ω k hk.1 hbad)
          · right
            have heq : n = 1 := hz.symm.trans (dite_eq_right hω)
            rw [ite_eq_left heq]
            exact hω
        · rintro (hω | hω)
          · apply le_antisymm (hZle ω n hn hω.1.2)
            by_contra! hlt
            exact (mem_iInter.mp (mem_iInter.mp hω.2 (Z ω)) ⟨hZpos ω, hlt⟩) (hZgood ω hω.1.1)
          · split at hω
            next heq => exact (dite_eq_right hω).trans heq.symm
            next => exact False.elim hω
      rw [hset]
      apply hinside.union
      split
      · exact hU.compl
      · exact MeasurableSet.empty
    · have he : Z ⁻¹' {n} = ∅ := by
        ext ω
        simp only [mem_preimage, mem_singleton_iff, mem_empty_iff_false, iff_false]
        intro hz
        exact hn (hz ▸ hZpos ω)
      rw [he]
      exact MeasurableSet.empty
  have hlim : Tendsto (fun n : ℕ => ENNReal.ofReal (C * Real.exp (-(c * (n : ℝ) ^ θ))))
      atTop (𝓝 0) := by
    have ht : Tendsto (fun n : ℕ => c * (n : ℝ) ^ θ) atTop atTop :=
      (((tendsto_rpow_atTop hθ).comp tendsto_natCast_atTop_atTop).const_mul_atTop hc)
    have hreal := (Real.tendsto_exp_neg_atTop_nhds_zero.comp ht).const_mul C
    have hcont : Tendsto ENNReal.ofReal (𝓝 0) (𝓝 0) := by
      simpa only [ENNReal.ofReal_zero] using (ENNReal.continuous_ofReal.continuousAt (x :=
      0)).tendsto
    have he : Tendsto (fun n : ℕ => C * Real.exp (-(c * (n : ℝ) ^ θ))) atTop (𝓝 0) := by
      simpa only [Function.comp_apply, mul_zero] using hreal
    exact hcont.comp he
  have hae : ∀ᵐ ω ∂P, ω ∈ U := by
    rw [ae_iff]
    apply nonpos_iff_eq_zero.mp
    apply ge_of_tendsto hlim
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    refine (measure_mono (s := Uᶜ) (t := (G n)ᶜ) ?_).trans (htail n hn)
    apply compl_subset_compl.mpr
    intro ω hω
    exact mem_iUnion.mpr ⟨n - 1, by rwa [Nat.sub_add_cancel hn]⟩
  refine ⟨Z, hZ, hZpos, ?_, hae.mono hZgood⟩
  intro v hv
  let n := ⌊v⌋₊
  have hn : 1 ≤ n := Nat.le_floor (by simpa only [Nat.cast_one] using hv)
  have hnv : (n : ℝ) ≤ v := Nat.floor_le (zero_le_one.trans hv)
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hhalf : (1 / 2 : ℝ) * v ≤ n := by
    linarith only [Nat.lt_floor_add_one v, hnR]
  have hpow := Real.rpow_le_rpow (mul_nonneg (by norm_num) (zero_le_one.trans hv)) hhalf hθ.le
  rw [Real.mul_rpow (by norm_num) (zero_le_one.trans hv)] at hpow
  calc
    P {ω | v < (Z ω : ℝ)} ≤ P (G n)ᶜ := by
      apply measure_mono
      intro ω hω hgn
      exact (not_le_of_gt hω) ((Nat.cast_le.mpr (hZle ω n hn hgn)).trans hnv)
    _ ≤ ENNReal.ofReal (C * Real.exp (-(c * (n : ℝ) ^ θ))) := htail n hn
    _ ≤ ENNReal.ofReal (C * Real.exp (-(c * (1 / 2 : ℝ) ^ θ * v ^ θ))) := by
      by_cases hC : 0 ≤ C
      · apply ENNReal.ofReal_le_ofReal
        apply mul_le_mul_of_nonneg_left _ hC
        apply Real.exp_le_exp.mpr
        rw [mul_assoc]
        exact neg_le_neg (mul_le_mul_of_nonneg_left hpow hc.le)
      · rw [ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hC) (Real.exp_pos
      _).le)]
        exact bot_le

end FPPCurvature
