/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Frozen.Basic.IsLipschitzDomain
public import LeanPool.SolaUnique.Frozen.Sobolev.SobolevSpaceGrad
public import LeanPool.SolaUnique.Frozen.Sobolev.SobolevSpaceValue

/-!
# The critical Sobolev estimate at zero median, conditional on the zero-median Sobolev inequality
(`eq:sobolev#zero-median`)

The conditional version `eq_sobolev.zero_median_of_inputs` of
`eq:sobolev#zero-median`: for a bounded connected Lipschitz domain
`Ω ⊆ ℝⁿ`, `2 < p < n`, `p* = np/(n-p)` and `w ∈ W^{1,p}(Ω)` with median zero
(`|Ω ∩ {w > 0}| ≤ |Ω|/2` and `|Ω ∩ {w < 0}| ≤ |Ω|/2`), with the mean `a = |Ω|⁻¹ ∫_Ω w`:
1. `|a| (|Ω|/2)^{1/p*} ≤ ‖w - a‖_{L^{p*}(Ω)}`;
2. `‖w‖_{L^{p*}(Ω)} ≤ c ‖Dw‖_{Lᵖ(Ω)}`.

The first clause is proved directly by the sign-set inequality, with no library input: if
`a ≥ 0`, the set `Ω ∩ {w ≤ 0}` has measure at least `|Ω|/2` and `|w - a| ≥ |a|` on it
`A13_enorm_mul_rpow_le_eLpNorm_sub_of_nonneg`; if `a < 0`, the same for `-w` and `-a`
`A13_enorm_mul_rpow_le_eLpNorm_sub`.

Premise (library statement, its module not imported here):
* `h_zero_median`: `PLaplace.sobolev_zero_median` applied at `s = p` (with `2 ≤ n` from `2 < p <
n`),
  it gives the constant `c` and the second clause.

The unconditional theorem `PLaplace.Paper.eq_sobolev.zero_median` instantiates the premise with
the library
theorem.
-/

public section

open MeasureTheory

namespace PLaplace.Paper

section A13Helpers

/-- Sign-set inequality, nonnegative level: if `μ {f > 0} ≤ μ(univ)/2` and `a ≥ 0`, then
`|a| (μ(univ)/2)^{1/q} ≤ ‖f - a‖_{L^q(μ)}`, since `|f - a| ≥ a` on `{f ≤ 0}`, a set of measure at
least `μ(univ)/2`. -/
theorem A13_enorm_mul_rpow_le_eLpNorm_sub_of_nonneg {α : Type*} [MeasurableSpace α]
    {μ : Measure α} (hμ : μ Set.univ ≠ ⊤) {f : α → ℝ} (hf : Measurable f) {q : ℝ} (hq : 0 < q)
    (hpos : μ {x | 0 < f x} ≤ μ Set.univ / 2) {a : ℝ} (ha : 0 ≤ a) :
    ‖a‖ₑ * (μ Set.univ / 2) ^ (1 / q) ≤ eLpNorm (fun x => f x - a) (ENNReal.ofReal q) μ := by
  have hS : MeasurableSet {x | f x ≤ 0} := measurableSet_le hf measurable_const
  have hq0 : ENNReal.ofReal q ≠ 0 := by simpa using hq
  have hmeas : μ Set.univ / 2 ≤ μ {x | f x ≤ 0} := by
    have hc : {x | f x ≤ 0} = {x | 0 < f x}ᶜ := by
      ext x
      simp
    rw [hc, measure_compl (measurableSet_lt measurable_const hf)
      (ne_top_of_le_ne_top hμ (measure_mono (Set.subset_univ _)))]
    calc μ Set.univ / 2 = μ Set.univ - μ Set.univ / 2 := (ENNReal.sub_half hμ).symm
      _ ≤ μ Set.univ - μ {x | 0 < f x} := tsub_le_tsub_left hpos _
  calc ‖a‖ₑ * (μ Set.univ / 2) ^ (1 / q) ≤ ‖a‖ₑ * μ {x | f x ≤ 0} ^ (1 / q) := by
        gcongr
      _ = eLpNorm ({x | f x ≤ 0}.indicator fun _ => a) (ENNReal.ofReal q) μ := by
        rw [eLpNorm_indicator_const hS.nullMeasurableSet hq0 ENNReal.ofReal_ne_top,
          ENNReal.toReal_ofReal hq.le]
      _ ≤ eLpNorm (fun x => f x - a) (ENNReal.ofReal q) μ := by
        refine eLpNorm_mono (stronglyMeasurable_const.indicator hS).aestronglyMeasurable
          fun x => ?_
        by_cases hx : f x ≤ 0
        · rw [Set.indicator_of_mem (show x ∈ {x | f x ≤ 0} from hx), Real.norm_eq_abs,
            Real.norm_eq_abs, abs_of_nonneg ha, abs_of_nonpos (by linarith)]
          linarith
        · rw [Set.indicator_of_notMem (show x ∉ {x | f x ≤ 0} from hx), norm_zero]
          exact norm_nonneg _

/-- Sign-set inequality: if `f` has median zero for a finite measure `μ`
(`μ {f > 0} ≤ μ(univ)/2` and `μ {f < 0} ≤ μ(univ)/2`), then for every real `a`,
`|a| (μ(univ)/2)^{1/q} ≤ ‖f - a‖_{L^q(μ)}`. -/
theorem A13_enorm_mul_rpow_le_eLpNorm_sub {α : Type*} [MeasurableSpace α]
    {μ : Measure α} (hμ : μ Set.univ ≠ ⊤) {f : α → ℝ} (hf : Measurable f) {q : ℝ} (hq : 0 < q)
    (hpos : μ {x | 0 < f x} ≤ μ Set.univ / 2) (hneg : μ {x | f x < 0} ≤ μ Set.univ / 2)
    (a : ℝ) :
    ‖a‖ₑ * (μ Set.univ / 2) ^ (1 / q) ≤ eLpNorm (fun x => f x - a) (ENNReal.ofReal q) μ := by
  rcases le_or_gt 0 a with ha | ha
  · exact A13_enorm_mul_rpow_le_eLpNorm_sub_of_nonneg hμ hf hq hpos ha
  · have hneg' : μ {x | 0 < -f x} ≤ μ Set.univ / 2 := by
      simpa only [neg_pos] using hneg
    have h := A13_enorm_mul_rpow_le_eLpNorm_sub_of_nonneg hμ hf.neg hq hneg' (neg_nonneg.mpr ha.le)
    have hfun : (fun x => (-f) x - -a) = -(fun x => f x - a) := by
      ext x
      simp only [Pi.neg_apply]
      ring
    rwa [eNorm_neg, hfun, eLpNorm_neg] at h

end A13Helpers

/-- Conditional version of `eq:sobolev#zero-median`: the statement, from
`sobolev_zero_median` taken as a premise. -/
theorem eq_sobolev.zero_median_of_inputs
    (h_zero_median : ∀ {n : ℕ} (_hn : 2 ≤ n) (Ω : TopologicalSpace.Opens (Fin n → ℝ))
      (_hb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
      (_hΩ : IsLipschitzDomain (Ω : Set (Fin n → ℝ))) (s : ℝ) [Fact (1 ≤ s)]
      (_hsn : s < (n : ℝ)) (_hc : IsConnected (Ω : Set (Fin n → ℝ))),
      ∃ C : ℝ, 0 < C ∧ ∀ u : SobolevSpace Ω s,
        volume.restrict (Ω : Set (Fin n → ℝ)) {x | 0 < u.value x} ≤
            volume (Ω : Set (Fin n → ℝ)) / 2 →
        volume.restrict (Ω : Set (Fin n → ℝ)) {x | u.value x < 0} ≤
            volume (Ω : Set (Fin n → ℝ)) / 2 →
        eLpNorm (⇑u.value) (ENNReal.ofReal ((n : ℝ) * s / ((n : ℝ) - s)))
            (volume.restrict (Ω : Set (Fin n → ℝ))) ≤
          ENNReal.ofReal C * eLpNorm (⇑u.grad) (ENNReal.ofReal s)
            (volume.restrict (Ω : Set (Fin n → ℝ))))
    {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩc : IsConnected (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
    (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (hpn : p < n) :
    ∃ c : ℝ, 0 < c ∧ ∀ w : SobolevSpace Ω p,
      volume.restrict (Ω : Set (Fin n → ℝ)) {x | 0 < w.value x} ≤
          volume (Ω : Set (Fin n → ℝ)) / 2 →
      volume.restrict (Ω : Set (Fin n → ℝ)) {x | w.value x < 0} ≤
          volume (Ω : Set (Fin n → ℝ)) / 2 →
      ENNReal.ofReal (|(volume.real (Ω : Set (Fin n → ℝ)))⁻¹ *
            ∫ y in (Ω : Set (Fin n → ℝ)), w.value y| *
          (volume.real (Ω : Set (Fin n → ℝ)) / 2) ^ (1 / ((n : ℝ) * p / ((n : ℝ) - p)))) ≤
        eLpNorm (fun x => w.value x - (volume.real (Ω : Set (Fin n → ℝ)))⁻¹ *
            ∫ y in (Ω : Set (Fin n → ℝ)), w.value y)
          (ENNReal.ofReal ((n : ℝ) * p / ((n : ℝ) - p))) (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
      eLpNorm (⇑w.value) (ENNReal.ofReal ((n : ℝ) * p / ((n : ℝ) - p)))
          (volume.restrict (Ω : Set (Fin n → ℝ))) ≤
        ENNReal.ofReal c * eLpNorm (⇑w.grad) (ENNReal.ofReal p)
          (volume.restrict (Ω : Set (Fin n → ℝ))) := by
  have h2n : (2 : ℝ) < n := hp.trans hpn
  have hn2 : 2 ≤ n := by exact_mod_cast h2n.le
  obtain ⟨C, hCpos, hC⟩ := h_zero_median hn2 Ω hΩb hΩL p hpn hΩc
  refine ⟨C, hCpos, fun w h1 h2 => ⟨?_, hC w h1 h2⟩⟩
  have hq : 0 < (n : ℝ) * p / ((n : ℝ) - p) :=
    div_pos (mul_pos (by linarith) (by linarith)) (by linarith)
  have hU : volume.restrict (Ω : Set (Fin n → ℝ)) Set.univ = volume (Ω : Set (Fin n → ℝ)) :=
    Measure.restrict_apply_univ _
  have hfin : volume (Ω : Set (Fin n → ℝ)) ≠ ⊤ := hΩb.measure_lt_top.ne
  rw [← hU] at h1 h2 hfin
  have h := A13_enorm_mul_rpow_le_eLpNorm_sub hfin (Lp.stronglyMeasurable w.value).measurable hq
    h1 h2 ((volume.real (Ω : Set (Fin n → ℝ)))⁻¹ * ∫ y in (Ω : Set (Fin n → ℝ)), w.value y)
  refine le_trans (le_of_eq ?_) h
  rw [ENNReal.ofReal_mul (abs_nonneg _), ← Real.eNorm_eq_ofReal_abs,
    ← ENNReal.ofReal_rpow_of_nonneg (by positivity) (one_div_pos.mpr hq).le,
    ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_ofNat, hU, measureReal_def,
    ENNReal.ofReal_toReal (hU ▸ hfin)]

end PLaplace.Paper

end
