/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Marks
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.World
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CutExcessStationaryAuxMeas
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.MarkedCellsSparseAuxBasic
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.ExtractionCoarseAuxFinalArith
import Mathlib.Tactic

/-!
# Helper lemmas for `extraction`: the union bound over the three failure events

The umbrella `extraction` is the assembly of `extraction_pathwise` with the three probability bounds
of
`comparisonPath_long`, `markedCells_sparse` and `cutExcess_tailSum`. The measure-theoretic and
arithmetical parts are here:

* `exists_diag`: a diagonalization, from `∀ ε > 0, ∀ᶠ n, Q n ε` to one null sequence `τ` with `∀ᶠ n,
Q n (τ n)`.
* `measurable_maxMarkedCells`, `measurable_maxCutExcessTail`: the two maxima over lattice walks are
measurable.
* `worldLaw_fst_le`: the world law of a set of the form `{x | x.1 ∈ S}` is at most `P S` (outer
measure).
* `markov_ofReal`: Markov's inequality for a measurable function with `ofReal`-valued data.
* `exists_omega`: the measurable good set, the complement of a measurable superset of the union of
the failure sets.
* `key_pow`, `ratio_le`: the arithmetic of the tail bound `E3` (the choice of `D_n`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement.ExtractionAux

/-! ### Diagonalization -/

/-- From a family of eventual statements indexed by `ε > 0`, one null sequence of positive
tolerances for which the
statements hold eventually. -/
theorem exists_diag (Q : ℕ+ → ℝ → Prop)
    (h : ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ+, ∀ n : ℕ+, N₀ ≤ n → Q n ε) :
    ∃ τ : ℕ+ → ℝ, (∀ n, 0 < τ n) ∧ Tendsto τ atTop (𝓝 0) ∧ ∃ N₁ : ℕ+, ∀ n : ℕ+, N₁ ≤ n → Q n (τ n)
    := by
  classical
  choose T hT using fun k : ℕ => h (1 / ((k : ℝ) + 1)) (by positivity)
  let T' : ℕ → ℕ := fun k => (∑ i ∈ Finset.range (k + 1), (T i : ℕ)) + k
  have hT'mono : Monotone T' := by
    refine monotone_nat_of_le_succ fun k => ?_
    simp only [T', Finset.sum_range_succ _ (k + 1)]
    omega
  have hT'ge : ∀ k, (T k : ℕ) ≤ T' k := fun k => by
    have : (T k : ℕ) ≤ ∑ i ∈ Finset.range (k + 1), (T i : ℕ) :=
      Finset.single_le_sum (f := fun i => (T i : ℕ)) (fun i _ => Nat.zero_le _)
      (Finset.self_mem_range_succ k)
    simp only [T']
    omega
  have hT'k : ∀ k, k ≤ T' k := fun k => by simp only [T']; omega
  let k : ℕ+ → ℕ := fun n => Nat.findGreatest (fun j => T' j ≤ (n : ℕ)) (n : ℕ)
  have hk0 : ∀ n : ℕ+, T' 0 ≤ (n : ℕ) → T' (k n) ≤ (n : ℕ) := fun n hn =>
    Nat.findGreatest_spec (P := fun j => T' j ≤ (n : ℕ)) (Nat.zero_le _) hn
  have hk : Tendsto k atTop atTop := by
    refine tendsto_atTop_atTop.2 fun j => ⟨⟨T' j + 1, Nat.succ_pos _⟩, fun n hn => ?_⟩
    have hn' : T' j + 1 ≤ (n : ℕ) := hn
    exact Nat.le_findGreatest (by have := hT'k j; omega) (by omega)
  refine ⟨fun n => 1 / ((k n : ℝ) + 1), fun n => by positivity, ?_, ⟨⟨T' 0 + 1, Nat.succ_pos _⟩, fun
  n hn => ?_⟩⟩
  · exact tendsto_one_div_add_atTop_nhds_zero_nat.comp hk
  · have hn' : T' 0 + 1 ≤ (n : ℕ) := hn
    have h1 := hk0 n (by omega)
    exact hT (k n) n (by
      have := hT'ge (k n)
      change (T (k n) : ℕ) ≤ (n : ℕ)
      omega)

/-! ### Measurability of the two maxima over lattice walks -/

variable {P : Measure Config} [IsProbabilityMeasure P] {μ : PlaneNorm} {f : FlatFace μ}

/-- The grid walks from one vertex to another form a countable type. -/
theorem countable_walk (u v : ℤ × ℤ) : Countable (grid.Walk u v) :=
  SimpleGraph.Walk.support_injective.countable

/-- `max_{π ∈ 𝒫_L} ∑_{z₀ ∈ π} 1{z₀ marked}` is a measurable function of the weights. -/
theorem measurable_maxMarkedCells (g : RoadGeometry f) (n : ℕ+) (CK L : ℕ) :
    Measurable (fun ω : Config => maxMarkedCells g n CK ω L) := by
  classical
  unfold maxMarkedCells
  refine Measurable.iSup fun y => ?_
  have := countable_walk 0 y
  refine Measurable.iSup fun β => Measurable.iSup fun _ => ?_
  refine Finset.measurable_sum _ fun z _ => ?_
  exact Measurable.ite (MarkedCellsSparseAux.measurableSet_isMarkedCell g n CK z)
    measurable_const measurable_const

/-- `max_{π ∈ 𝒫_L} ∑_{z ∈ π} E_z 1{E_z > u}` is a measurable function of the world. -/
theorem measurable_maxCutExcessTail {g : RoadGeometry f} {n : ℕ+} (π : RoadPair P g n) (ap :
AccessParams) (u : ℝ)
    (L : ℕ) :
    letI := worldMeasurableSpace π.U (Bool × ℤ)
    Measurable (fun x : World π.U (Bool × ℤ) => maxCutExcessTail π ap x u L) := by
  classical
  let := worldMeasurableSpace π.U (Bool × ℤ)
  unfold maxCutExcessTail
  refine Measurable.iSup fun y => ?_
  have := countable_walk 0 y
  refine Measurable.iSup fun β => Measurable.iSup fun _ => ?_
  refine Finset.measurable_sum _ fun z _ => ?_
  have hm := CutExcessStationaryAux.measurable_cutExcess π ap z
  exact Measurable.ite (measurableSet_lt measurable_const hm) hm measurable_const

/-! ### The world law and Markov's inequality -/

/-- The world law of a set defined through the physical configuration is at most the physical law of
that set.
-/
theorem worldLaw_fst_le (U : PrivateField) (Λ : Type) (S : Set Config) :
    letI := worldMeasurableSpace U Λ
    worldLaw P U Λ (Prod.fst ⁻¹' S) ≤ P S := by
  let := worldMeasurableSpace U Λ
  let := U.sampleMeasurable
  have : ∀ j, IsProbabilityMeasure (U.law j) := U.probability
  have hmp : MeasurePreserving Prod.fst (worldLaw P U Λ) P := by
    unfold worldLaw
    exact measurePreserving_fst
  calc worldLaw P U Λ (Prod.fst ⁻¹' S) ≤ (worldLaw P U Λ).map Prod.fst S :=
        Measure.le_map_apply hmp.measurable.aemeasurable S
    _ = P S := by rw [hmp.map_eq]

/-- Markov's inequality for a measurable `ℝ≥0∞`-valued function. -/
theorem markov_ofReal {α : Type*} [MeasurableSpace α] (ν : Measure α) {M : α → ℝ≥0∞} (hM :
Measurable M)
    {t R : ℝ} (ht : 0 < t) (hR : ∫⁻ x, M x ∂ν ≤ ENNReal.ofReal R) :
    ν {x | ENNReal.ofReal t < M x} ≤ ENNReal.ofReal (R / t) := by
  have h0 : ENNReal.ofReal t ≠ 0 := (ENNReal.ofReal_pos.2 ht).ne'
  calc ν {x | ENNReal.ofReal t < M x} ≤ ν {x | ENNReal.ofReal t ≤ M x} :=
        measure_mono fun x (hx : ENNReal.ofReal t < M x) => hx.le
    _ ≤ (∫⁻ x, M x ∂ν) / ENNReal.ofReal t :=
      meas_ge_le_lintegral_div hM.aemeasurable h0 ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal R / ENNReal.ofReal t := ENNReal.div_le_div_right hR _
    _ = ENNReal.ofReal (R / t) := (ENNReal.ofReal_div_of_pos ht).symm

/-- The measurable good set: the complement of a measurable superset of the union of the failure
sets.
-/
theorem exists_omega {α : Type*} [MeasurableSpace α] (ν : Measure α) (G : α → Prop) (hG : ∀ᵐ x ∂ν, G
x)
    {B₁ B₂ B₃ : Set α} {δ₁ δ₂ δ₃ : ℝ≥0∞} (h₁ : ν B₁ ≤ δ₁) (h₂ : ν B₂ ≤ δ₂) (h₃ : ν B₃ ≤ δ₃) :
    ∃ Ω : Set α, MeasurableSet Ω ∧ ν Ωᶜ ≤ δ₁ + δ₂ + δ₃ ∧ ∀ x ∈ Ω, x ∉ B₁ ∧ x ∉ B₂ ∧ x ∉ B₃ ∧ G x :=
    by
  have hnull : ν {x | ¬ G x} = 0 := ae_iff.1 hG
  refine ⟨(toMeasurable ν (B₁ ∪ B₂ ∪ B₃ ∪ {x | ¬ G x}))ᶜ, (measurableSet_toMeasurable _ _).compl,
  ?_, ?_⟩
  · rw [compl_compl, measure_toMeasurable]
    calc ν (B₁ ∪ B₂ ∪ B₃ ∪ {x | ¬ G x}) ≤ ν (B₁ ∪ B₂ ∪ B₃) + ν {x | ¬ G x} := measure_union_le _ _
      _ = ν (B₁ ∪ B₂ ∪ B₃) := by rw [hnull, add_zero]
      _ ≤ ν (B₁ ∪ B₂) + ν B₃ := measure_union_le _ _
      _ ≤ ν B₁ + ν B₂ + ν B₃ := add_le_add (measure_union_le _ _) le_rfl
      _ ≤ δ₁ + δ₂ + δ₃ := add_le_add (add_le_add h₁ h₂) h₃
  · intro x hx
    have hx' : x ∉ B₁ ∪ B₂ ∪ B₃ ∪ {x | ¬ G x} := fun h => hx (subset_toMeasurable _ _ h)
    simp only [mem_union, mem_ofPred_eq, not_or, not_not] at hx'
    exact ⟨hx'.1.1.1, hx'.1.1.2, hx'.1.2, hx'.2⟩

/-! ### Arithmetic of the tail bound -/

/-- The elementary bound behind the choice of `D_n`: with `s = n^{9/10}`, `(β + s)^{12} ≤ κ_n β
n^{11}`.
-/
theorem key_pow {n β Bn : ℝ} (hn : 1 ≤ n) (hβ : 1 ≤ β) (hβB : β ≤ Bn) :
    (β + n ^ (9 / 10 : ℝ)) ^ 12 ≤ 2 ^ 12 * ((Bn / n) ^ 11 + n ^ (-(1 / 5 : ℝ))) * β * n ^ 11 := by
  have hn0 : 0 < n := by linarith
  have hβ0 : 0 < β := by linarith
  have hBn : 0 < Bn := by linarith
  set s : ℝ := n ^ (9 / 10 : ℝ) with hs
  have hs0 : 0 < s := Real.rpow_pos_of_pos hn0 _
  have hs1 : 1 ≤ s := Real.one_le_rpow hn (by norm_num)
  have hs12 : s ^ 12 = n ^ 11 * n ^ (-(1 / 5 : ℝ)) := by
    have h1 : s ^ 12 = n ^ ((9 / 10 : ℝ) * 12) := by
      rw [hs, ← Real.rpow_natCast, ← Real.rpow_mul hn0.le]
      norm_num
    have h2 : n ^ ((9 / 10 : ℝ) * 12) = n ^ ((11 : ℕ) : ℝ) * n ^ (-(1 / 5 : ℝ)) := by
      rw [← Real.rpow_add hn0]
      norm_num
    rw [h1, h2, Real.rpow_natCast]
  have hmax : (β + s) ^ 12 ≤ 2 ^ 12 * (β ^ 12 + s ^ 12) := by
    have h2 : β + s ≤ 2 * max β s := by
      have := le_max_left β s
      have := le_max_right β s
      linarith
    have h3 : (β + s) ^ 12 ≤ (2 * max β s) ^ 12 := pow_le_pow_left₀ (by positivity) h2 12
    have h4 : (max β s) ^ 12 ≤ β ^ 12 + s ^ 12 := by
      rcases max_cases β s with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h]
      · have : 0 ≤ s ^ 12 := by positivity
        linarith
      · have : 0 ≤ β ^ 12 := by positivity
        linarith
    calc (β + s) ^ 12 ≤ (2 * max β s) ^ 12 := h3
      _ = 2 ^ 12 * (max β s) ^ 12 := by rw [mul_pow]
      _ ≤ 2 ^ 12 * (β ^ 12 + s ^ 12) := by gcongr
  have hβ12 : β ^ 12 ≤ β * Bn ^ 11 := by
    calc β ^ 12 = β * β ^ 11 := by ring
      _ ≤ β * Bn ^ 11 := by gcongr
  have hs12' : s ^ 12 ≤ β * s ^ 12 := le_mul_of_one_le_left (by positivity) hβ
  have hBn11 : Bn ^ 11 = (Bn / n) ^ 11 * n ^ 11 := by
    rw [← mul_pow, div_mul_cancel₀ _ hn0.ne']
  calc (β + s) ^ 12 ≤ 2 ^ 12 * (β ^ 12 + s ^ 12) := hmax
    _ ≤ 2 ^ 12 * (β * Bn ^ 11 + β * s ^ 12) := by gcongr
    _ = 2 ^ 12 * ((Bn / n) ^ 11 + n ^ (-(1 / 5 : ℝ))) * β * n ^ 11 := by
      rw [hs12, hBn11]
      ring

/-- The ratio of the Markov bound for `E3` to its threshold is at most `D` once `D² ≥ C₁ κ_n`. -/
theorem ratio_le {CT lam D n β Bn : ℝ} {A₀ Nn : ℕ} (hCT : 0 ≤ CT) (hlam : 0 < lam) (hn : 1 ≤ n) (hβ
: 1 ≤ β)
    (hβB : β ≤ Bn) (hNn : 1 ≤ Nn) (hD : 0 < D)
    (hDD : CT * ((A₀ : ℝ) + 1) / lam ^ 11 * (2 ^ 12 * ((Bn / n) ^ 11 + n ^ (-(1 / 5 : ℝ)))) ≤ D ^ 2)
    :
    CT * (((A₀ * Nn : ℕ) : ℝ) + 1) * (lam * n / (β + n ^ (9 / 10 : ℝ))) ^ (1 - ((24 : ℕ) : ℝ) / 2) /
      (D * (Nn : ℝ) * β / (β + n ^ (9 / 10 : ℝ))) ≤ D := by
  have hn0 : 0 < n := by linarith
  have hβ0 : 0 < β := by linarith
  have hs0 : 0 < n ^ (9 / 10 : ℝ) := Real.rpow_pos_of_pos hn0 _
  set a : ℝ := β + n ^ (9 / 10 : ℝ) with ha
  have ha0 : 0 < a := by positivity
  have hNn1 : (1 : ℝ) ≤ Nn := by exact_mod_cast hNn
  have hNn0 : 0 < (Nn : ℝ) := by linarith
  have hexp : (1 - ((24 : ℕ) : ℝ) / 2) = -((11 : ℕ) : ℝ) := by norm_num
  have hu : (lam * n / a) ^ (1 - ((24 : ℕ) : ℝ) / 2) = (a / (lam * n)) ^ 11 := by
    rw [hexp, Real.rpow_neg (by positivity), Real.rpow_natCast, ← inv_pow, inv_div]
  rw [hu]
  have hkey := key_pow hn hβ hβB
  rw [← ha] at hkey
  have hA : ((A₀ * Nn : ℕ) : ℝ) + 1 ≤ ((A₀ : ℝ) + 1) * Nn := by
    push_cast
    nlinarith [(Nat.cast_nonneg A₀ : (0 : ℝ) ≤ A₀)]
  have hlam11 : 0 < lam ^ 11 := by positivity
  have hn11 : 0 < n ^ 11 := by positivity
  set κ : ℝ := 2 ^ 12 * ((Bn / n) ^ 11 + n ^ (-(1 / 5 : ℝ))) with hκ
  have hκ0 : 0 ≤ κ := by
    have : 0 < Bn := by linarith
    positivity
  have hC1 : CT * ((A₀ : ℝ) + 1) * κ ≤ D ^ 2 * lam ^ 11 := by
    have := mul_le_mul_of_nonneg_right hDD hlam11.le
    rw [show CT * ((A₀ : ℝ) + 1) / lam ^ 11 * κ * lam ^ 11 = CT * ((A₀ : ℝ) + 1) * κ by field_simp]
    at this
    exact this
  have hLHS : CT * (((A₀ * Nn : ℕ) : ℝ) + 1) * (a / (lam * n)) ^ 11 / (D * (Nn : ℝ) * β / a) =
      CT * (((A₀ * Nn : ℕ) : ℝ) + 1) * a ^ 12 / (lam ^ 11 * n ^ 11 * D * (Nn : ℝ) * β) := by
    field_simp
  rw [hLHS, div_le_iff₀ (by positivity)]
  have hL0 : 0 ≤ ((A₀ * Nn : ℕ) : ℝ) + 1 := by positivity
  calc CT * (((A₀ * Nn : ℕ) : ℝ) + 1) * a ^ 12
      ≤ CT * (((A₀ : ℝ) + 1) * Nn) * (κ * β * n ^ 11) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left hA hCT) hkey (by positivity) (by positivity)
    _ = (CT * ((A₀ : ℝ) + 1) * κ) * ((Nn : ℝ) * β * n ^ 11) := by ring
    _ ≤ (D ^ 2 * lam ^ 11) * ((Nn : ℝ) * β * n ^ 11) := by
        exact mul_le_mul_of_nonneg_right hC1 (by positivity)
    _ = D * (lam ^ 11 * n ^ 11 * D * (Nn : ℝ) * β) := by ring

end AhlbergHoffman.Strict.Improvement.ExtractionAux
