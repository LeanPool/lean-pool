/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Found.Defs.Cond
import LeanPool.FPPFluctuations.Curvature.Approach.Many.Chains
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Powerset
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Counting spaced lists of failed tests and bounding the union over these lists. -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal BigOperators

namespace FPPCurvature

open Classical in
/-- If more than three quarters of the requested fraction survives, one residue class
has both a large size and a large fraction of surviving indices. -/
theorem many_exists_dense_residue (R U : Finset ℕ) (hUR : U ⊆ R) (b : ℕ) (hb : 0 < b)
    {δ : ℝ} (hδ : 0 < δ) (hU : 3 * δ / 4 * R.card < (U.card : ℝ)) :
    ∃ a ∈ Finset.range b,
      let Ra := R.filter (fun j => j % b = a)
      let Ua := U.filter (fun j => j % b = a)
      δ * R.card / (4 * b) ≤ (Ra.card : ℝ) ∧ δ / 2 * Ra.card ≤ (Ua.card : ℝ) := by
  let Ra (a : ℕ) := R.filter (fun j => j % b = a)
  let Ua (a : ℕ) := U.filter (fun j => j % b = a)
  have hsum (Q : Finset ℕ) :
      (∑ a ∈ Finset.range b, ((Q.filter (fun j => j % b = a)).card : ℝ)) = Q.card := by
    exact_mod_cast (Finset.card_eq_sum_card_fiberwise
      (s := Q) (t := Finset.range b) (f := fun j => j % b)
      fun j _ => Finset.mem_range.mpr (Nat.mod_lt j hb)).symm
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  by_contra! h
  have hterm (a) (ha : a ∈ Finset.range b) :
      (Ua a).card ≤ δ / 2 * (Ra a).card + δ * R.card / (4 * b) := by
    have hsub : ((Ua a).card : ℝ) ≤ (Ra a).card := by
      exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ hUR)
    by_cases hlarge : δ * R.card / (4 * b) ≤ ((Ra a).card : ℝ)
    · have hsmall : ¬ δ / 2 * (Ra a).card ≤ ((Ua a).card : ℝ) := fun hu => h a ha ⟨hlarge, hu⟩
      linarith only [lt_of_not_ge hsmall, show 0 ≤ δ * R.card / (4 * b) by positivity]
    · linarith only [hsub, hlarge, show 0 ≤ δ / 2 * (Ra a).card by positivity]
  have hsumle := Finset.sum_le_sum hterm
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul,
    Finset.card_range] at hsumle
  change (∑ a ∈ Finset.range b, ((Ua a).card : ℝ)) ≤
    δ / 2 * (∑ a ∈ Finset.range b, ((Ra a).card : ℝ)) + b * (δ * R.card / (4 * b)) at hsumle
  rw [hsum U, hsum R, show (b : ℝ) * (δ * R.card / (4 * b)) = δ * R.card / 4 by
    field_simp [hb'.ne']] at hsumle
  linarith only [hsumle, hU]

/-- A strictly decreasing enumeration of the selected exponents. -/
noncomputable def manyDescending (U : Finset ℕ) (i : Fin U.card) : ℕ :=
  U.orderEmbOfFin rfl i.rev

theorem manyDescending_mem (U : Finset ℕ) (i : Fin U.card) : manyDescending U i ∈ U :=
  U.orderEmbOfFin_mem rfl i.rev

theorem manyDescending_strictAnti (U : Finset ℕ) : StrictAnti (manyDescending U) :=
  (U.orderEmbOfFin rfl).strictMono.comp_strictAnti Fin.rev_strictAnti

open Classical in
/-- The probability that a finite list admits a nested passing chain is bounded by the
expected count of such chains. -/
theorem many_measure_chain_exists_le {ι α : Type*} (ν : ι → Measure ℝ≥0)
    [∀ i, IsProbabilityMeasure (ν i)] (S : α → Set ι) (d₀ : α → Set (ι → ℝ≥0))
    (d : α → α → Set (ι → ℝ≥0)) (lev : ℕ → Finset α) (m : ℕ) (c₀ c : ℝ≥0∞)
    (hd₀ : ∀ z, MeasurableSet (d₀ z)) (hd : ∀ z w, MeasurableSet (d z w))
    (hdet₀ : ∀ z, IsDeterminedOutside (S z) (d₀ z))
    (hdet : ∀ z w, IsDeterminedOutside (S w) (d z w))
    (h₀ : ∑ z ∈ lev 0, Measure.infinitePi ν (d₀ z) ≤ c₀)
    (h₁ : ∀ l < m, ∀ z ∈ lev l, ∀ᵐ x ∂Measure.infinitePi ν,
      ∑ w ∈ (lev (l + 1)).filter (fun w => S w ⊆ S z), condOutside ν (S z) (d z w) x ≤ c) :
    Measure.infinitePi ν {x | ∃ ch : Fin (m + 1) → α, (∀ l : Fin (m + 1), ch l ∈ lev l) ∧
        (∀ l : Fin m, S (ch l.succ) ⊆ S (ch l.castSucc)) ∧ x ∈ d₀ (ch 0) ∧
        ∀ l : Fin m, x ∈ d (ch l.castSucc) (ch l.succ)} ≤ c₀ * c ^ m := by
  let Q := Fintype.piFinset fun l : Fin (m + 1) => lev l
  let E (ch : Fin (m + 1) → α) := {x | (∀ l : Fin m, S (ch l.succ) ⊆ S (ch l.castSucc)) ∧
    x ∈ d₀ (ch 0) ∧ ∀ l : Fin m, x ∈ d (ch l.castSucc) (ch l.succ)}
  let B := ⋃ ch ∈ Q, E ch
  have hB : MeasurableSet B := by
    apply Q.measurableSet_biUnion
    intro ch _
    have hi : MeasurableSet {x | ∀ l : Fin m, x ∈ d (ch l.castSucc) (ch l.succ)} := by
      rw [show {x | ∀ l : Fin m, x ∈ d (ch l.castSucc) (ch l.succ)} =
        ⋂ l : Fin m, d (ch l.castSucc) (ch l.succ) from Set.ext fun _ => mem_iInter.symm]
      exact MeasurableSet.iInter fun l => hd (ch l.castSucc) (ch l.succ)
    exact (MeasurableSet.const _).inter ((hd₀ _).inter hi)
  have heq : {x | ∃ ch : Fin (m + 1) → α, (∀ l : Fin (m + 1), ch l ∈ lev l) ∧ x ∈ E ch} = B := by
    ext x
    simp only [B, Q, mem_ofPred_eq, mem_iUnion, Fintype.mem_piFinset, exists_prop]
  change Measure.infinitePi ν {x | ∃ ch : Fin (m + 1) → α, (∀ l : Fin (m + 1), ch l ∈ lev l) ∧ x ∈ E
      ch} ≤ _
  rw [heq, ← lintegral_indicator_one hB]
  refine (lintegral_mono ?_).trans (lintegral_card_nestedChains_le ν S d₀ d lev m c₀ c
    hd₀ hd hdet₀ hdet h₀ h₁)
  intro x
  by_cases hx : x ∈ B
  · rw [indicator_of_mem hx, Pi.one_apply]
    obtain ⟨ch, hch, he⟩ := mem_iUnion₂.mp hx
    change (1 : ℝ≥0∞) ≤ ((Q.filter fun ch => x ∈ E ch).card : ℝ≥0∞)
    have hpos : 1 ≤ (Q.filter fun ch => x ∈ E ch).card :=
      Finset.card_pos.mpr ⟨ch, Finset.mem_filter.mpr ⟨hch, he⟩⟩
    exact_mod_cast hpos
  · rw [indicator_of_notMem hx]
    exact zero_le


open Classical in
/-- A union over dense subsets in a single residue class costs at most one factor of
two per element of that class. A sufficiently small step probability absorbs this cost. -/
theorem many_measure_dense_union_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (R : Finset ℕ) (b : ℕ) (hb : 0 < b) (δ : ℝ) (hδ : 0 < δ)
    (hR : 1 ≤ δ / 4 * (δ * R.card / (4 * b)))
    (E : Finset ℕ → Set Ω) (B : Set Ω) (C : ℝ≥0∞)
    (hE : ∀ a ∈ Finset.range b, ∀ U ⊆ R.filter (fun j => j % b = a),
      0 < U.card → P (E U) ≤ C * ENNReal.ofReal (Real.exp (-(4 * Real.log 4 / δ))) ^ (U.card - 1))
    (hB : ∀ x ∈ B, ∃ U ⊆ R, 3 * δ / 4 * R.card < (U.card : ℝ) ∧ ∀ V ⊆ U, x ∈ E V) :
    P B ≤ b * (C * ENNReal.ofReal (Real.exp (-(δ * R.card / (4 * b)) * Real.log 2))) := by
  let Ra (a : ℕ) := R.filter (fun j => j % b = a)
  let A := δ * R.card / (4 * b)
  let D (a : ℕ) := (Ra a).powerset.filter (fun U => A ≤ ((Ra a).card : ℝ) ∧
    δ / 2 * (Ra a).card ≤ (U.card : ℝ))
  have hcover : B ⊆ ⋃ a ∈ Finset.range b, ⋃ U ∈ D a, E U := by
    intro x hx
    obtain ⟨U, hUR, hU, hsub⟩ := hB x hx
    obtain ⟨a, ha, hlarge, hdense⟩ := many_exists_dense_residue R U hUR b hb hδ hU
    let V := U.filter (fun j => j % b = a)
    have hVU : V ⊆ U := Finset.filter_subset _ _
    have hVR : V ⊆ Ra a := Finset.filter_subset_filter _ hUR
    exact mem_iUnion₂.mpr ⟨a, ha, mem_iUnion₂.mpr
      ⟨V, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hVR, hlarge, hdense⟩, hsub V hVU⟩⟩
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
    norm_num
  have hδ₄ : 0 ≤ δ / 4 := by positivity
  have hunion (a : ℕ) (ha : a ∈ Finset.range b) :
      P (⋃ U ∈ D a, E U) ≤ C * ENNReal.ofReal (Real.exp (-A * Real.log 2)) := by
    by_cases hlarge : A ≤ ((Ra a).card : ℝ)
    · let j := (Ra a).card
      have hterm (U : Finset ℕ) (hU : U ∈ D a) :
          P (E U) ≤ C * ENNReal.ofReal (Real.exp (-(j : ℝ) * Real.log 4)) := by
        obtain ⟨hsub, _, hdense⟩ := Finset.mem_filter.mp hU
        have hj : 1 ≤ δ / 4 * j := hR.trans (mul_le_mul_of_nonneg_left hlarge hδ₄)
        have hUpos : 0 < U.card := by
          by_contra! h
          have hzero : (U.card : ℝ) = 0 := by exact_mod_cast Nat.eq_zero_of_le_zero h
          change δ / 2 * j ≤ (U.card : ℝ) at hdense
          linarith only [hzero, hdense, hj]
        have hsteps : δ / 4 * j ≤ ((U.card - 1 : ℕ) : ℝ) := by
          rw [Nat.cast_sub hUpos, Nat.cast_one]
          change δ / 2 * j ≤ (U.card : ℝ) at hdense
          linarith only [hdense, hj]
        refine (hE a ha U (Finset.mem_powerset.mp hsub) hUpos).trans (mul_le_mul_right ?_ _)
        rw [← ENNReal.ofReal_pow (Real.exp_nonneg _), ← Real.exp_natCast_mul]
        apply ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
        have hm : (0 : ℝ) ≤ 4 * Real.log 4 / δ := by rw [hlog4]; positivity
        have hh := mul_le_mul_of_nonneg_right hsteps hm
        have he : δ / 4 * j * (4 * Real.log 4 / δ) = j * Real.log 4 := by field_simp [hδ.ne']
        rw [he] at hh
        linarith only [hh]
      calc
        _ ≤ ∑ U ∈ D a, P (E U) := measure_biUnion_finset_le _ _
        _ ≤ ∑ _U ∈ (Ra a).powerset, C * ENNReal.ofReal (Real.exp (-(j : ℝ) * Real.log 4)) :=
          (Finset.sum_le_sum hterm).trans
            (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _))
        _ = C * ENNReal.ofReal (Real.exp (-(j : ℝ) * Real.log 2)) := by
          rw [Finset.sum_const, nsmul_eq_mul, Finset.card_powerset, Nat.cast_pow, Nat.cast_ofNat,
            mul_left_comm, show (2 : ℝ≥0∞) = ENNReal.ofReal (2 : ℝ) by norm_num,
            ← ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2), ← ENNReal.ofReal_mul (by positivity)]
          have hpow : (2 : ℝ) ^ j = Real.exp ((j : ℝ) * Real.log 2) := by
            rw [Real.exp_natCast_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
          rw [hpow, ← Real.exp_add, hlog4]
          congr 3
          ring
        _ ≤ _ := mul_le_mul_right (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
          (by exact mul_le_mul_of_nonneg_right (neg_le_neg hlarge) hlog.le))) _
    · have hD : D a = ∅ := by
        apply Finset.filter_eq_empty_iff.mpr
        exact fun _ _ h => hlarge h.1
      simp only [hD, Finset.notMem_empty, iUnion_of_empty, iUnion_empty, measure_empty, zero_le]
  calc
    _ ≤ P (⋃ a ∈ Finset.range b, ⋃ U ∈ D a, E U) := measure_mono hcover
    _ ≤ ∑ a ∈ Finset.range b, P (⋃ U ∈ D a, E U) := measure_biUnion_finset_le _ _
    _ ≤ ∑ _a ∈ Finset.range b, C * ENNReal.ofReal (Real.exp (-A * Real.log 2)) :=
      Finset.sum_le_sum hunion
    _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

end FPPCurvature
