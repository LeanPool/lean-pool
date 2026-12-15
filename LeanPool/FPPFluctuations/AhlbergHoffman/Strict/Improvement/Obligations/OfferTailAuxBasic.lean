/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Measure-theoretic helpers for `offerTail`

Source: Part V, Section 9.3.

The phase average of the tail of a sum of a small error and finitely many link terms, in an abstract
setting:

* `sum_range_emod`: as `a` runs over `range q`, the residue `(c - a) % q` runs over `range q` (the
rows of the
  phase cycle run over all residues);
* `measure_lt_le_integral`: Markov's inequality for the capped positive part;
* `tail_subset_union`: if `U > T` then `|U - ∑ Y_j| > T / 2` or some `Y_j > T / (2 N)`;
* `phase_average_tail_le`: the assembly, with the error bound, the law of the link at phase `a`
(equal to the law of
  the link at phase zero at a shifted row), the transfer of the law by a measure-preserving map,
  Markov for the
  capped links and the union bound.
-/

@[expose] public section

open MeasureTheory Set Finset
open scoped ENNReal

namespace AhlbergHoffman.Strict.Improvement.OfferTailAux

/-- As `a` runs over `range q`, the residue `(c - a) % q` runs over the residues `0, ..., q - 1`. -/
theorem sum_range_emod {M : Type*} [AddCommMonoid M] (q : ℕ) (hq : 0 < q) (c : ℤ) (G : ℤ → M) :
    ∑ a ∈ Finset.range q, G ((c - (a : ℤ)) % (q : ℤ)) = ∑ h ∈ Finset.range q, G (h : ℤ) := by
  have hq' : (0 : ℤ) < q := by exact_mod_cast hq
  have key : ∀ x : ℕ, x < q → (c - ((c - (x : ℤ)) % (q : ℤ))) % (q : ℤ) = (x : ℤ) := by
    intro x hx
    have hx' : (x : ℤ) < q := by exact_mod_cast hx
    have h1 : c - ((c - (x : ℤ)) % (q : ℤ)) = (x : ℤ) + (q : ℤ) * ((c - (x : ℤ)) / (q : ℤ)) := by
      have := Int.emod_add_mul_ediv (c - (x : ℤ)) (q : ℤ)
      linarith
    rw [h1, Int.add_mul_emod_self_left]
    exact Int.emod_eq_of_lt (by positivity) hx'
  refine Finset.sum_nbij' (fun a : ℕ => ((c - (a : ℤ)) % (q : ℤ)).toNat)
    (fun h : ℕ => ((c - (h : ℤ)) % (q : ℤ)).toNat) ?_ ?_ ?_ ?_ ?_
  · intro a _
    rw [Finset.mem_range]
    have := Int.emod_lt_of_pos (c - (a : ℤ)) hq'
    omega
  · intro a _
    rw [Finset.mem_range]
    have := Int.emod_lt_of_pos (c - (a : ℤ)) hq'
    omega
  · intro a ha
    have ha' := Finset.mem_range.mp ha
    have h0 : 0 ≤ (c - (a : ℤ)) % (q : ℤ) := Int.emod_nonneg _ hq'.ne'
    have := key a ha'
    rw [Int.toNat_of_nonneg h0, this]
    simp
  · intro a ha
    have ha' := Finset.mem_range.mp ha
    have h0 : 0 ≤ (c - (a : ℤ)) % (q : ℤ) := Int.emod_nonneg _ hq'.ne'
    have := key a ha'
    rw [Int.toNat_of_nonneg h0, this]
    simp
  · intro a _
    have h0 : 0 ≤ (c - (a : ℤ)) % (q : ℤ) := Int.emod_nonneg _ hq'.ne'
    rw [Int.toNat_of_nonneg h0]

/-- Markov's inequality for the capped positive part of `y`. -/
theorem measure_lt_le_integral {Θ : Type*} [MeasurableSpace Θ] (ν : Measure Θ)
  [IsProbabilityMeasure ν]
    (y : Θ → ℝ) (T τ : ℝ) (hτ : 0 < τ) (hτT : τ ≤ T)
    (hint : Integrable (fun x => min (max (y x) 0) T) ν) :
    ν {x | τ < y x} ≤ ENNReal.ofReal ((∫ x, min (max (y x) 0) T ∂ν) / τ) := by
  have hw0 : ∀ x, 0 ≤ min (max (y x) 0) T := fun x => le_min (le_max_right _ _) (hτ.le.trans hτT)
  have hsub : {x | τ < y x} ⊆ {x | τ ≤ min (max (y x) 0) T} := by
    intro x hx
    exact le_min (le_trans (le_of_lt hx) (le_max_left _ _)) hτT
  have hM := mul_meas_ge_le_integral_of_nonneg (Filter.Eventually.of_forall hw0) hint τ
  have hreal : ν.real {x | τ ≤ min (max (y x) 0) T} ≤ (∫ x, min (max (y x) 0) T ∂ν) / τ := by
    rw [le_div_iff₀ hτ, mul_comm]
    exact hM
  calc ν {x | τ < y x} ≤ ν {x | τ ≤ min (max (y x) 0) T} := measure_mono hsub
    _ = ENNReal.ofReal (ν.real {x | τ ≤ min (max (y x) 0) T}) := by
        rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    _ ≤ _ := ENNReal.ofReal_le_ofReal hreal

/-- If `U > T`, then `|U - ∑ Y_j| > T / 2` or some `Y_j > T / (2 N)`, where `N` bounds the number of
terms.
-/
theorem tail_subset_union {Ω : Type*} (U : Ω → ℝ) (Y : ℤ → Ω → ℝ) (J : Finset ℤ) (T Nc : ℝ)
    (hT : 0 ≤ T) (hNc : 0 < Nc) (hcard : (J.card : ℝ) ≤ Nc) :
    {x | T < U x} ⊆
      {x | T / 2 < |U x - ∑ j ∈ J, Y j x|} ∪ ⋃ j ∈ J, {x | T / (2 * Nc) < Y j x} := by
  intro x hx
  by_contra hcon
  simp only [Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq, not_or, not_exists, not_lt] at hcon
  obtain ⟨h1, h2⟩ := hcon
  have hsum : ∑ j ∈ J, Y j x ≤ T / 2 := by
    have h3 : ∑ j ∈ J, Y j x ≤ J.card • (T / (2 * Nc)) :=
      Finset.sum_le_card_nsmul J _ _ (fun j hj => h2 j hj)
    rw [nsmul_eq_mul] at h3
    have h4 : (J.card : ℝ) * (T / (2 * Nc)) ≤ Nc * (T / (2 * Nc)) :=
      mul_le_mul_of_nonneg_right hcard (by positivity)
    have h5 : Nc * (T / (2 * Nc)) = T / 2 := by field_simp
    linarith
  have h6 : U x - ∑ j ∈ J, Y j x ≤ T / 2 := (le_abs_self _).trans h1
  simp only [Set.mem_ofPred_eq] at hx
  linarith

/-- The reciprocal of a positive natural number times `ofReal x` is `ofReal (x / q)`. -/
theorem inv_natCast_mul_ofReal (q : ℕ) (hq : 0 < q) (x : ℝ) :
    (q : ℝ≥0∞)⁻¹ * ENNReal.ofReal x = ENNReal.ofReal (x / q) := by
  rw [ENNReal.ofReal_div_of_pos (by exact_mod_cast hq), ENNReal.ofReal_natCast,
    ENNReal.div_eq_inv_mul]

/-- The phase average of the tail of `U_a` is at most `(2 C_e + 2 N² (C_X + 1)) / T`.

Data: `μ` is the master law and `ν` the grid law, `Φ : Ω → Θ` carries `μ` to `ν`. For each phase `a
  < q`,
`U a` is the cost, `Y a j` the normalized link of the column `j` at phase `a` (a function of the
  grid world), and
`‖U a - ∑_{j ∈ J} Y a j ∘ Φ‖_{L¹}` is at most `C_e`. The law of `Y a j` is the law of the
  phase-zero link
`Y0 ((r j - a) % q)`, and the phase-zero links have capped positive part with phase average of
  means at most
`C_X + 1`. The number of terms `|J|` is at most `N`. -/
theorem phase_average_tail_le
    {Ω Θ : Type*} [MeasurableSpace Ω] [MeasurableSpace Θ]
    (μ : Measure Ω) (ν : Measure Θ) [IsProbabilityMeasure ν]
    (Φ : Ω → Θ) (hΦ : MeasurePreserving Φ μ ν)
    (q : ℕ) (hq : 0 < q) (J : Finset ℤ) (Nc : ℝ) (hNc1 : 1 ≤ Nc) (hcard : (J.card : ℝ) ≤ Nc)
    (U : ℕ → Ω → ℝ) (Y : ℕ → ℤ → Θ → ℝ) (Y0 : ℤ → Θ → ℝ) (r : ℤ → ℤ)
    (T C_e C_X : ℝ) (hT : 0 < T) (hCe : 0 ≤ C_e)
    (hUm : ∀ a < q, Measurable (U a)) (hYm : ∀ a < q, ∀ j, Measurable (Y a j))
    (hY0m : ∀ h : ℤ, 0 ≤ h → h < q → Measurable (Y0 h))
    (hdec : ∀ a < q, ∫⁻ x, ENNReal.ofReal |U a x - ∑ j ∈ J, Y a j (Φ x)| ∂μ ≤ ENNReal.ofReal C_e)
    (hlaw : ∀ a < q, ∀ j ∈ J, ν.map (Y a j) = ν.map (Y0 ((r j - (a : ℤ)) % (q : ℤ))))
    (hint : ∀ h : ℤ, 0 ≤ h → h < q → Integrable (fun x => min (max (Y0 h x) 0) T) ν)
    (havg : (1 / (q : ℝ)) * ∑ h ∈ Finset.range q, ∫ x, min (max (Y0 (h : ℤ) x) 0) T ∂ν ≤ C_X + 1) :
    (q : ℝ≥0∞)⁻¹ * ∑ a ∈ Finset.range q, μ {x | T < U a x} ≤
      ENNReal.ofReal ((2 * C_e + 2 * Nc ^ 2 * (C_X + 1)) / T) := by
  classical
  have hNc0 : 0 < Nc := by linarith
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  set τ : ℝ := T / (2 * Nc) with hτdef
  have hτ : 0 < τ := by positivity
  have hτT : τ ≤ T := by
    rw [hτdef, div_le_iff₀ (by positivity)]
    nlinarith
  -- the integrals of the capped links are nonnegative
  have hI0 : ∀ h : ℤ, 0 ≤ ∫ x, min (max (Y0 h x) 0) T ∂ν := fun h =>
    integral_nonneg (fun x => le_min (le_max_right _ _) hT.le)
  have hCX1 : 0 ≤ C_X + 1 := by
    refine le_trans ?_ havg
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun h _ => hI0 _)
  -- Markov for the error
  have hE : ∀ a < q, μ {x | T / 2 < |U a x - ∑ j ∈ J, Y a j (Φ x)|} ≤
      ENNReal.ofReal (2 * C_e / T) := by
    intro a ha
    have hmeas : Measurable (fun x => U a x - ∑ j ∈ J, Y a j (Φ x)) :=
      (hUm a ha).sub (Finset.measurable_sum J (fun j _ => (hYm a ha j).comp hΦ.measurable))
    have hmeas' : Measurable (fun x => ENNReal.ofReal |U a x - ∑ j ∈ J, Y a j (Φ x)|) :=
      ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp hmeas)
    have h1 : {x | T / 2 < |U a x - ∑ j ∈ J, Y a j (Φ x)|} ⊆
        {x | ENNReal.ofReal (T / 2) ≤ ENNReal.ofReal |U a x - ∑ j ∈ J, Y a j (Φ x)|} :=
      fun x hx => ENNReal.ofReal_le_ofReal (le_of_lt hx)
    have hε : ENNReal.ofReal (T / 2) ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
    calc μ {x | T / 2 < |U a x - ∑ j ∈ J, Y a j (Φ x)|}
        ≤ μ {x | ENNReal.ofReal (T / 2) ≤ ENNReal.ofReal |U a x - ∑ j ∈ J, Y a j (Φ x)|} :=
          measure_mono h1
      _ ≤ (∫⁻ x, ENNReal.ofReal |U a x - ∑ j ∈ J, Y a j (Φ x)| ∂μ) / ENNReal.ofReal (T / 2) :=
          meas_ge_le_lintegral_div hmeas'.aemeasurable hε ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal C_e / ENNReal.ofReal (T / 2) := ENNReal.div_le_div_right (hdec a ha) _
      _ = ENNReal.ofReal (2 * C_e / T) := by
          rw [← ENNReal.ofReal_div_of_pos (by positivity)]
          congr 1
          field_simp
  -- the transfer of the law of a link to the grid law and its phase-zero shift
  have hB : ∀ a < q, ∀ j ∈ J, μ {x | τ < Y a j (Φ x)} =
      ν {x | τ < Y0 ((r j - (a : ℤ)) % (q : ℤ)) x} := by
    intro a ha j hj
    have hq'' : (0 : ℤ) < q := by exact_mod_cast hq
    have hh0 : 0 ≤ (r j - (a : ℤ)) % (q : ℤ) := Int.emod_nonneg _ hq''.ne'
    have hhq : (r j - (a : ℤ)) % (q : ℤ) < q := Int.emod_lt_of_pos _ hq''
    have hs : MeasurableSet {y | τ < Y a j y} := measurableSet_lt measurable_const (hYm a ha j)
    have e1 : μ {x | τ < Y a j (Φ x)} = ν {y | τ < Y a j y} :=
      hΦ.measure_preimage hs.nullMeasurableSet
    have e2 : ν {y | τ < Y a j y} = ν.map (Y a j) (Set.Ioi τ) :=
      (Measure.map_apply (hYm a ha j) measurableSet_Ioi).symm
    have e3 : ν.map (Y0 ((r j - (a : ℤ)) % (q : ℤ))) (Set.Ioi τ) =
        ν {x | τ < Y0 ((r j - (a : ℤ)) % (q : ℤ)) x} :=
      Measure.map_apply (hY0m _ hh0 hhq) measurableSet_Ioi
    rw [e1, e2, hlaw a ha j hj, e3]
  -- Markov for the links at phase zero, averaged over the residues
  have hMarkov : ∀ h : ℤ, 0 ≤ h → h < q → ν {x | τ < Y0 h x} ≤
      ENNReal.ofReal ((∫ x, min (max (Y0 h x) 0) T ∂ν) / τ) := fun h h0 hq0 =>
    measure_lt_le_integral ν (Y0 h) T τ hτ hτT (hint h h0 hq0)
  have hcol : ∀ j ∈ J, (q : ℝ≥0∞)⁻¹ * ∑ a ∈ Finset.range q, μ {x | τ < Y a j (Φ x)} ≤
      ENNReal.ofReal ((C_X + 1) / τ) := by
    intro j hj
    have hq'' : (0 : ℤ) < q := by exact_mod_cast hq
    have step1 : ∑ a ∈ Finset.range q, μ {x | τ < Y a j (Φ x)} =
        ∑ a ∈ Finset.range q, ν {x | τ < Y0 ((r j - (a : ℤ)) % (q : ℤ)) x} :=
      Finset.sum_congr rfl fun a ha => hB a (Finset.mem_range.mp ha) j hj
    have step2 : ∑ a ∈ Finset.range q, ν {x | τ < Y0 ((r j - (a : ℤ)) % (q : ℤ)) x} =
        ∑ h ∈ Finset.range q, ν {x | τ < Y0 (h : ℤ) x} :=
      sum_range_emod q hq (r j) (fun h : ℤ => ν {x | τ < Y0 h x})
    have step3 : ∑ h ∈ Finset.range q, ν {x | τ < Y0 (h : ℤ) x} ≤
        ∑ h ∈ Finset.range q, ENNReal.ofReal ((∫ x, min (max (Y0 (h : ℤ) x) 0) T ∂ν) / τ) :=
      Finset.sum_le_sum fun h hh =>
        hMarkov (h : ℤ) (by positivity) (by exact_mod_cast Finset.mem_range.mp hh)
    have step4 : ∑ h ∈ Finset.range q, ENNReal.ofReal ((∫ x, min (max (Y0 (h : ℤ) x) 0) T ∂ν) / τ) =
        ENNReal.ofReal (∑ h ∈ Finset.range q, (∫ x, min (max (Y0 (h : ℤ) x) 0) T ∂ν) / τ) :=
      (ENNReal.ofReal_sum_of_nonneg fun h _ => div_nonneg (hI0 _) hτ.le).symm
    rw [step1, step2]
    calc (q : ℝ≥0∞)⁻¹ * ∑ h ∈ Finset.range q, ν {x | τ < Y0 (h : ℤ) x}
        ≤ (q : ℝ≥0∞)⁻¹ * ENNReal.ofReal
            (∑ h ∈ Finset.range q, (∫ x, min (max (Y0 (h : ℤ) x) 0) T ∂ν) / τ) := by
          gcongr
          exact step3.trans step4.le
      _ = ENNReal.ofReal ((∑ h ∈ Finset.range q, (∫ x, min (max (Y0 (h : ℤ) x) 0) T ∂ν) / τ) / q) :=
          inv_natCast_mul_ofReal q hq _
      _ ≤ ENNReal.ofReal ((C_X + 1) / τ) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have e : (∑ h ∈ Finset.range q, (∫ x, min (max (Y0 (h : ℤ) x) 0) T ∂ν) / τ) / q =
              ((1 / (q : ℝ)) * ∑ h ∈ Finset.range q, ∫ x, min (max (Y0 (h : ℤ) x) 0) T ∂ν) / τ := by
            rw [← Finset.sum_div]
            field_simp
          rw [e]
          gcongr
  -- the union bound
  have hunion : ∀ a < q, μ {x | T < U a x} ≤
      ENNReal.ofReal (2 * C_e / T) + ∑ j ∈ J, μ {x | τ < Y a j (Φ x)} := by
    intro a ha
    have hsub := tail_subset_union (U a) (fun j x => Y a j (Φ x)) J T Nc hT.le hNc0 hcard
    calc μ {x | T < U a x}
        ≤ μ ({x | T / 2 < |U a x - ∑ j ∈ J, Y a j (Φ x)|} ∪
            ⋃ j ∈ J, {x | T / (2 * Nc) < Y a j (Φ x)}) := measure_mono hsub
      _ ≤ μ {x | T / 2 < |U a x - ∑ j ∈ J, Y a j (Φ x)|} +
            μ (⋃ j ∈ J, {x | T / (2 * Nc) < Y a j (Φ x)}) := measure_union_le _ _
      _ ≤ _ := add_le_add (hE a ha) (measure_biUnion_finset_le J _)
  have hq0 : (q : ℝ≥0∞) ≠ 0 := by exact_mod_cast hq.ne'
  calc (q : ℝ≥0∞)⁻¹ * ∑ a ∈ Finset.range q, μ {x | T < U a x}
      ≤ (q : ℝ≥0∞)⁻¹ * ∑ a ∈ Finset.range q,
          (ENNReal.ofReal (2 * C_e / T) + ∑ j ∈ J, μ {x | τ < Y a j (Φ x)}) := by
        gcongr with a ha
        exact hunion a (Finset.mem_range.mp ha)
    _ = ENNReal.ofReal (2 * C_e / T) +
          ∑ j ∈ J, (q : ℝ≥0∞)⁻¹ * ∑ a ∈ Finset.range q, μ {x | τ < Y a j (Φ x)} := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, Finset.sum_comm, mul_add,
          Finset.mul_sum, nsmul_eq_mul, ← mul_assoc, ENNReal.inv_mul_cancel hq0
          (ENNReal.natCast_ne_top q),
          one_mul]
    _ ≤ ENNReal.ofReal (2 * C_e / T) + ∑ j ∈ J, ENNReal.ofReal ((C_X + 1) / τ) := by
        gcongr with j hj
        exact hcol j hj
    _ = ENNReal.ofReal (2 * C_e / T) + (J.card : ℝ≥0∞) * ENNReal.ofReal ((C_X + 1) / τ) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ = ENNReal.ofReal (2 * C_e / T) + ENNReal.ofReal ((J.card : ℝ) * ((C_X + 1) / τ)) := by
        rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal (2 * C_e / T) + ENNReal.ofReal (Nc * ((C_X + 1) / τ)) := by
        gcongr
    _ = ENNReal.ofReal ((2 * Nc ^ 2 * (C_X + 1) + 2 * C_e) / T) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        rw [hτdef]
        field_simp
        ring
    _ = ENNReal.ofReal ((2 * C_e + 2 * Nc ^ 2 * (C_X + 1)) / T) := by
        congr 1
        ring

end AhlbergHoffman.Strict.Improvement.OfferTailAux
