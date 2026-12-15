/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.IntegratedTailsAuxBasic
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.SparsePath
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Helpers for `integrated_tails`: the assembly

The first bound follows from the layer cake formula, Tonelli's theorem and `sparse_path` at
every level `t ≥ T`; the second one integrates `√A t^{-3/2}`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement.IntegratedTailsAux

universe v

/-- The level indicator is the indicator of the level event. -/
theorem lev_eq_indicator {Ω : Type v} (U : ℤ × ℤ → Ω → ℝ≥0) (t : ℝ) (z : ℤ × ℤ) (ω : Ω) :
    lev U t z ω = ({ω | t < (U z ω : ℝ)} : Set Ω).indicator (1 : Ω → ℝ≥0∞) ω := by
  unfold lev
  by_cases h : t < (U z ω : ℝ) <;> simp [h]

/-- The pointwise bound by the layer cake formula. -/
theorem pointwise_bound {Ω : Type v} [MeasurableSpace Ω] (U : ℤ × ℤ → Ω → ℝ≥0)
    (hU : ∀ z, Measurable (U z)) {T : ℝ} (hT : 0 ≤ T) (R : ℕ) (ω : Ω) :
    ⨆ (l : List (ℤ × ℤ)) (_ : travel l ≤ (R : ℤ)), ∑ z ∈ l.toFinset, trunc U T z ω ≤
      ENNReal.ofReal T * levelMax U R T ω + ∫⁻ t in Ioi T, levelMax U R t ω := by
  refine iSup₂_le fun l hl => ?_
  simp_rw [trunc_eq U hT, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [← lintegral_finsetSum _ fun z _ => measurable_lev_level U hU z ω]
  refine add_le_add ?_ (lintegral_mono fun t => ?_)
  · gcongr
    exact le_iSup₂ (f := fun (l : List (ℤ × ℤ)) (_ : travel l ≤ (R : ℤ)) =>
      ∑ z ∈ l.toFinset, lev U T z ω) l hl
  · exact le_iSup₂ (f := fun (l : List (ℤ × ℤ)) (_ : travel l ≤ (R : ℤ)) =>
      ∑ z ∈ l.toFinset, lev U t z ω) l hl

/-- The bound for the expected list maximum at one level, from `sparse_path`. -/
theorem level_bound.{u} (q : ℕ+) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (U : ℤ × ℤ → Ω → ℝ≥0), (∀ z, Measurable (U z)) →
        ∀ col : ℤ × ℤ → Fin q,
          (∀ r : Fin q, iIndepFun (fun z : {z : ℤ × ℤ // col z = r} => U z) P) →
        ∀ (t p : ℝ), (∀ z, P {ω | t < (U z ω : ℝ)} ≤ ENNReal.ofReal p) → ∀ R : ℕ,
          ∫⁻ ω, levelMax U R t ω ∂P ≤ ENNReal.ofReal (C * ((R : ℝ) + 1) * Real.sqrt p) := by
  obtain ⟨C, hC, hsp⟩ := AhlbergHoffman.Strict.Improvement.sparse_path.{u} q
  refine ⟨C, hC, ?_⟩
  intro Ω _ P _ U hU col hind t p hp R
  have hA : ∀ z, MeasurableSet {ω : Ω | t < (U z ω : ℝ)} := fun z =>
    (measurable_coe_nnreal_real.comp (hU z)) measurableSet_Ioi
  obtain ⟨-, hlist⟩ := hsp Ω P (fun z => {ω | t < (U z ω : ℝ)}) hA col
    (fun r => iIndepSet_level U hU col r (hind r) t) p hp
  have h := hlist R
  have heq : (fun ω => levelMax U R t ω) = fun ω => ⨆ (l : List (ℤ × ℤ))
      (_ : (List.zipWith (fun a b : ℤ × ℤ => |a.1 - b.1| + |a.2 - b.2|) l ((0, 0) :: l)).sum ≤
        (R : ℤ)),
      ∑ z ∈ l.toFinset, ({ω | t < (U z ω : ℝ)} : Set Ω).indicator (1 : Ω → ℝ≥0∞) ω := by
    funext ω
    simp only [levelMax, travel, lev_eq_indicator]
  rw [heq]
  exact h

/-- The first bound of `integrated_tails`. -/
theorem integrated_tails_one.{u} (q : ℕ+) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (U : ℤ × ℤ → Ω → ℝ≥0), (∀ z, Measurable (U z)) →
        ∀ col : ℤ × ℤ → Fin q,
          (∀ r : Fin q, iIndepFun (fun z : {z : ℤ × ℤ // col z = r} => U z) P) →
        ∀ T : ℝ, 0 ≤ T → ∀ p : ℝ → ℝ,
          (∀ z, ∀ t : ℝ, T ≤ t → P {ω | t < (U z ω : ℝ)} ≤ ENNReal.ofReal (p t)) →
          ∀ R : ℕ,
            ∫⁻ ω, ⨆ (l : List (ℤ × ℤ))
                (_ : (List.zipWith (fun a b : ℤ × ℤ => |a.1 - b.1| + |a.2 - b.2|) l
                  ((0, 0) :: l)).sum ≤ (R : ℤ)),
                ∑ z ∈ l.toFinset, (if T < (U z ω : ℝ) then (U z ω : ℝ≥0∞) else 0) ∂P ≤
              ENNReal.ofReal (C * ((R : ℝ) + 1)) *
                (ENNReal.ofReal (T * Real.sqrt (p T)) +
                  ∫⁻ t in Set.Ioi T, ENNReal.ofReal (Real.sqrt (p t))) := by
  obtain ⟨C, hC, hlev⟩ := level_bound.{u} q
  refine ⟨C, hC, ?_⟩
  intro Ω _ P _ U hU col hind T hT p hp R
  have hCR : 0 ≤ C * ((R : ℝ) + 1) := by positivity
  have hpt : ∀ ω, ⨆ (l : List (ℤ × ℤ))
      (_ : (List.zipWith (fun a b : ℤ × ℤ => |a.1 - b.1| + |a.2 - b.2|) l ((0, 0) :: l)).sum ≤
        (R : ℤ)),
      ∑ z ∈ l.toFinset, (if T < (U z ω : ℝ) then (U z ω : ℝ≥0∞) else 0) ≤
        ENNReal.ofReal T * levelMax U R T ω + ∫⁻ t in Ioi T, levelMax U R t ω :=
    fun ω => pointwise_bound U hU hT R ω
  have hsw : ∫⁻ ω, (∫⁻ t in Ioi T, levelMax U R t ω) ∂P =
      ∫⁻ t in Ioi T, (∫⁻ ω, levelMax U R t ω ∂P) :=
    lintegral_lintegral_swap (measurable_levelMax U hU R).aemeasurable
  calc _ ≤ ∫⁻ ω, (ENNReal.ofReal T * levelMax U R T ω +
          ∫⁻ t in Ioi T, levelMax U R t ω) ∂P := lintegral_mono hpt
    _ = ENNReal.ofReal T * (∫⁻ ω, levelMax U R T ω ∂P) +
          ∫⁻ t in Ioi T, (∫⁻ ω, levelMax U R t ω ∂P) := by
      rw [lintegral_add_left (measurable_levelMax_omega U hU R T |>.const_mul _),
        lintegral_const_mul _ (measurable_levelMax_omega U hU R T), hsw]
    _ ≤ ENNReal.ofReal T * ENNReal.ofReal (C * ((R : ℝ) + 1) * Real.sqrt (p T)) +
          ∫⁻ t in Ioi T, ENNReal.ofReal (C * ((R : ℝ) + 1) * Real.sqrt (p t)) := by
      refine add_le_add ?_ (setLIntegral_mono' measurableSet_Ioi fun t ht => ?_)
      · gcongr
        exact hlev Ω P U hU col hind T (p T) (fun z => hp z T le_rfl) R
      · exact hlev Ω P U hU col hind t (p t) (fun z => hp z t (le_of_lt ht)) R
    _ = _ := by
      rw [← ENNReal.ofReal_mul hT]
      simp_rw [ENNReal.ofReal_mul hCR]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        mul_add (ENNReal.ofReal (C * ((R : ℝ) + 1))), ← ENNReal.ofReal_mul hCR,
        show T * (C * ((R : ℝ) + 1) * Real.sqrt (p T)) =
          C * ((R : ℝ) + 1) * (T * Real.sqrt (p T)) by ring]

/-- `t ^ (-1/2) = 1 / √t`. -/
theorem rpow_neg_half {T : ℝ} (hT : 0 < T) : T ^ (-(1 / 2 : ℝ)) = (Real.sqrt T)⁻¹ := by
  rw [Real.rpow_neg hT.le, ← Real.sqrt_eq_rpow]

/-- `√(A / t³) = √A t^(-3/2)`. -/
theorem sqrt_div_cube {A t : ℝ} (hA : 0 ≤ A) (ht : 0 < t) :
    Real.sqrt (A / t ^ 3) = Real.sqrt A * t ^ (-(3 / 2 : ℝ)) := by
  rw [Real.sqrt_div hA, Real.rpow_neg ht.le, Real.sqrt_eq_rpow (t ^ 3), ← Real.rpow_natCast,
    ← Real.rpow_mul ht.le, div_eq_mul_inv]
  norm_num

/-- The value of the tail integral of `√(A / t³)`. -/
theorem lintegral_sqrt_tail {A T : ℝ} (hA : 0 ≤ A) (hT : 0 < T) :
    ∫⁻ t in Ioi T, ENNReal.ofReal (Real.sqrt (A / t ^ 3)) =
      ENNReal.ofReal (2 * Real.sqrt A / Real.sqrt T) := by
  have hint : IntegrableOn (fun t : ℝ => Real.sqrt A * t ^ (-(3 / 2 : ℝ))) (Ioi T) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num) hT).const_mul _
  have hnn : 0 ≤ᵐ[volume.restrict (Ioi T)] fun t : ℝ => Real.sqrt A * t ^ (-(3 / 2 : ℝ)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg (hT.trans ht).le _)
  have hcongr : ∫⁻ t in Ioi T, ENNReal.ofReal (Real.sqrt (A / t ^ 3)) =
      ∫⁻ t in Ioi T, ENNReal.ofReal (Real.sqrt A * t ^ (-(3 / 2 : ℝ))) :=
    setLIntegral_congr_fun measurableSet_Ioi fun t ht => by
      rw [sqrt_div_cube hA (hT.trans ht)]
  rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal hint hnn]
  congr 1
  rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num) hT,
    show -(3 / 2 : ℝ) + 1 = -(1 / 2) by norm_num, rpow_neg_half hT]
  have hs : 0 < Real.sqrt T := Real.sqrt_pos.mpr hT
  field_simp

/-- The second bound of `integrated_tails`. -/
theorem integrated_tails_two.{u} (q : ℕ+) :
    ∀ A : ℝ, 0 ≤ A → ∃ C : ℝ, 0 < C ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (U : ℤ × ℤ → Ω → ℝ≥0), (∀ z, Measurable (U z)) →
        ∀ col : ℤ × ℤ → Fin q,
          (∀ r : Fin q, iIndepFun (fun z : {z : ℤ × ℤ // col z = r} => U z) P) →
          (∀ z, ∀ t : ℝ, 1 ≤ t → P {ω | t < (U z ω : ℝ)} ≤ ENNReal.ofReal (A / t ^ 3)) →
          ∀ T : ℝ, 1 ≤ T → ∀ R : ℕ,
            ∫⁻ ω, ⨆ (l : List (ℤ × ℤ))
                (_ : (List.zipWith (fun a b : ℤ × ℤ => |a.1 - b.1| + |a.2 - b.2|) l
                  ((0, 0) :: l)).sum ≤ (R : ℤ)),
                ∑ z ∈ l.toFinset, (if T < (U z ω : ℝ) then (U z ω : ℝ≥0∞) else 0) ∂P ≤
              ENNReal.ofReal (C * ((R : ℝ) + 1) / Real.sqrt T) := by
  obtain ⟨C₁, hC₁, h1⟩ := integrated_tails_one.{u} q
  intro A hA
  refine ⟨C₁ * (3 * Real.sqrt A + 1), by positivity, ?_⟩
  intro Ω _ P _ U hU col hind hp T hT R
  have hT0 : 0 < T := by linarith
  have hs : 0 < Real.sqrt T := Real.sqrt_pos.mpr hT0
  have hCR : 0 ≤ C₁ * ((R : ℝ) + 1) := by positivity
  have h := h1 Ω P U hU col hind T hT0.le (fun t => A / t ^ 3)
    (fun z t ht => hp z t (hT.trans ht)) R
  beta_reduce at h
  refine h.trans ?_
  rw [lintegral_sqrt_tail hA hT0]
  have hT1 : T * Real.sqrt (A / T ^ 3) = Real.sqrt A / Real.sqrt T := by
    rw [sqrt_div_cube hA hT0, ← mul_assoc, mul_comm T, mul_assoc]
    have : T * T ^ (-(3 / 2 : ℝ)) = T ^ (-(1 / 2 : ℝ)) := by
      calc T * T ^ (-(3 / 2 : ℝ)) = T ^ (1 : ℝ) * T ^ (-(3 / 2 : ℝ)) := by rw [Real.rpow_one]
        _ = T ^ (1 + -(3 / 2 : ℝ)) := (Real.rpow_add hT0 _ _).symm
        _ = T ^ (-(1 / 2 : ℝ)) := by norm_num
    rw [this, rpow_neg_half hT0, div_eq_mul_inv]
  rw [hT1, ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul hCR]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← sub_nonneg]
  have : C₁ * (3 * Real.sqrt A + 1) * ((R : ℝ) + 1) / Real.sqrt T -
      C₁ * ((R : ℝ) + 1) * (Real.sqrt A / Real.sqrt T + 2 * Real.sqrt A / Real.sqrt T) =
      C₁ * ((R : ℝ) + 1) / Real.sqrt T := by
    field_simp
    ring
  rw [this]
  positivity

/-- The statement of `integrated_tails`, proved from `sparse_path`. -/
theorem integrated_tails_aux.{u} (q : ℕ+) :
    (∃ C : ℝ, 0 < C ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (U : ℤ × ℤ → Ω → ℝ≥0), (∀ z, Measurable (U z)) →
        ∀ col : ℤ × ℤ → Fin q,
          (∀ r : Fin q, iIndepFun (fun z : {z : ℤ × ℤ // col z = r} => U z) P) →
        ∀ T : ℝ, 0 ≤ T → ∀ p : ℝ → ℝ,
          (∀ z, ∀ t : ℝ, T ≤ t → P {ω | t < (U z ω : ℝ)} ≤ ENNReal.ofReal (p t)) →
          ∀ R : ℕ,
            ∫⁻ ω, ⨆ (l : List (ℤ × ℤ))
                (_ : (List.zipWith (fun a b : ℤ × ℤ => |a.1 - b.1| + |a.2 - b.2|) l
                  ((0, 0) :: l)).sum ≤ (R : ℤ)),
                ∑ z ∈ l.toFinset, (if T < (U z ω : ℝ) then (U z ω : ℝ≥0∞) else 0) ∂P ≤
              ENNReal.ofReal (C * ((R : ℝ) + 1)) *
                (ENNReal.ofReal (T * Real.sqrt (p T)) +
                  ∫⁻ t in Set.Ioi T, ENNReal.ofReal (Real.sqrt (p t)))) ∧
    (∀ A : ℝ, 0 ≤ A → ∃ C : ℝ, 0 < C ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (U : ℤ × ℤ → Ω → ℝ≥0), (∀ z, Measurable (U z)) →
        ∀ col : ℤ × ℤ → Fin q,
          (∀ r : Fin q, iIndepFun (fun z : {z : ℤ × ℤ // col z = r} => U z) P) →
          (∀ z, ∀ t : ℝ, 1 ≤ t → P {ω | t < (U z ω : ℝ)} ≤ ENNReal.ofReal (A / t ^ 3)) →
          ∀ T : ℝ, 1 ≤ T → ∀ R : ℕ,
            ∫⁻ ω, ⨆ (l : List (ℤ × ℤ))
                (_ : (List.zipWith (fun a b : ℤ × ℤ => |a.1 - b.1| + |a.2 - b.2|) l
                  ((0, 0) :: l)).sum ≤ (R : ℤ)),
                ∑ z ∈ l.toFinset, (if T < (U z ω : ℝ) then (U z ω : ℝ≥0∞) else 0) ∂P ≤
              ENNReal.ofReal (C * ((R : ℝ) + 1) / Real.sqrt T)) :=
  ⟨integrated_tails_one q, integrated_tails_two q⟩

end AhlbergHoffman.Strict.Improvement.IntegratedTailsAux
