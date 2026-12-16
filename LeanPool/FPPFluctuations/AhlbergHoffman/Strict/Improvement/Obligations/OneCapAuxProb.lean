/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Cap
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.OneCapAuxBasic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.Data.EReal.Operations

/-!
# Probabilistic helper lemmas for `oneCap`

Source: Part V, Section 8.4.

* `integral_combine`: taking expectations of the pathwise inequality on the extraction event, whose
complement has
  small probability (the paper's "off that event both are zero" is replaced by the factor `1 - π_n ≥
  1/2`).
* `negPart_bound`: the negative part of a link is integrable with mean at most `C`
(`link_negPart_mean`).
* `ereal_sum_toReal_le`: a bound on a sum of finite `EReal` values is a bound on the sum of their
real parts.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal NNReal

namespace AhlbergHoffman.Strict.Improvement.OneCapAux

/-- The tail sum of the field `Jz` over a list of cells: the entries above the threshold `T` (Part
V, Section 8.3).
-/
noncomputable def tailSum (Jz : ℤ × ℤ → ℝ≥0∞) (T : ℝ) (L : List (ℤ × ℤ)) : ℝ≥0∞ :=
  (L.map fun w => if ENNReal.ofReal T < Jz w then Jz w else 0).sum

/-- A finite `EReal` sum bounded by a real number bounds the sum of the real parts. -/
theorem ereal_sum_toReal_le {ι : Type*} (s : Finset ι) (lk : ι → EReal)
    (hfin : ∀ i ∈ s, lk i ≠ ⊤ ∧ lk i ≠ ⊥) (b : ℝ) (h : ∑ i ∈ s, lk i ≤ (b : EReal)) :
    ∑ i ∈ s, (lk i).toReal ≤ b := by
  classical
  have key : ∀ s' : Finset ι, (∀ i ∈ s', lk i ≠ ⊤ ∧ lk i ≠ ⊥) →
      ∑ i ∈ s', lk i = ((∑ i ∈ s', (lk i).toReal : ℝ) : EReal) := by
    intro s'
    induction s' using Finset.induction_on with
    | empty => intro _; simp
    | insert a s' ha ih =>
      intro hf
      rw [Finset.sum_insert ha, Finset.sum_insert ha, ih (fun i hi =>
        hf i (Finset.mem_insert_of_mem hi)),
        EReal.coe_add, EReal.coe_toReal (hf a (Finset.mem_insert_self _ _)).1
          (hf a (Finset.mem_insert_self _ _)).2]
  rw [key s hfin] at h
  exact_mod_cast h

/-- Taking expectations of the pathwise inequality on an event of probability at least `1/2`. -/
theorem integral_combine {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (E : Set Ω) (hE : MeasurableSet E) (πn : ℝ) (hπ : μ Eᶜ ≤ ENNReal.ofReal πn) (hπ0 : 0 ≤ πn)
    (hπ2 : πn ≤ 1 / 2)
    (H D : Ω → ℝ≥0∞) (hH : Measurable H) (a b K M : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hK : 0 ≤ K)
    (hHint : ∫⁻ x, H x ∂μ ≤ ENNReal.ofReal a) (hDint : ∫⁻ x, D x ∂μ ≤ ENNReal.ofReal b)
    (hpt : ∀ᵐ x ∂μ, x ∈ E → ENNReal.ofReal M ≤ ENNReal.ofReal K + H x + D x) :
    M ≤ 2 * (K + a + b) := by
  by_cases hM : M ≤ 0
  · have : 0 ≤ K + a + b := by linarith
    linarith
  rw [not_le] at hM
  have hμE : (1 : ℝ≥0∞) - ENNReal.ofReal πn ≤ μ E := by
    have h1 : μ Eᶜ = 1 - μ E := prob_compl_eq_one_sub hE
    have h2 : μ E ≤ 1 := prob_le_one
    have h3 : 1 - μ E ≤ ENNReal.ofReal πn := h1 ▸ hπ
    calc (1 : ℝ≥0∞) - ENNReal.ofReal πn ≤ 1 - (1 - μ E) := tsub_le_tsub_left h3 _
      _ = μ E := ENNReal.sub_sub_cancel ENNReal.one_ne_top h2
  have hμE' : (1 / 2 : ℝ) ≤ (μ E).toReal := by
    have h1 : ENNReal.ofReal (1 / 2) ≤ μ E := by
      refine le_trans ?_ hμE
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 hπ0]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).1 h1
  have hint : ∫⁻ x, E.indicator (fun _ => ENNReal.ofReal M) x ∂μ ≤
      ∫⁻ x, (ENNReal.ofReal K + H x) + D x ∂μ := by
    refine lintegral_mono_ae ?_
    filter_upwards [hpt] with x hx
    by_cases hxE : x ∈ E
    · simpa [Set.indicator_of_mem hxE, add_assoc] using hx hxE
    · simp [Set.indicator_of_notMem hxE]
  have e1 : ∫⁻ x, (ENNReal.ofReal K + H x) + D x ∂μ =
      ∫⁻ x, (ENNReal.ofReal K + H x) ∂μ + ∫⁻ x, D x ∂μ :=
    lintegral_add_left (measurable_const.add hH) _
  have e2 : ∫⁻ x, (ENNReal.ofReal K + H x) ∂μ = ENNReal.ofReal K + ∫⁻ x, H x ∂μ := by
    rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
  rw [lintegral_indicator_const hE, e1, e2] at hint
  have hint2 : ENNReal.ofReal M * μ E ≤ ENNReal.ofReal (K + a + b) := by
    refine hint.trans ?_
    rw [ENNReal.ofReal_add (by linarith) hb, ENNReal.ofReal_add hK ha]
    gcongr
  have hfin : ENNReal.ofReal M * μ E ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (measure_ne_top _ _)
  have := (ENNReal.toReal_le_toReal hfin ENNReal.ofReal_ne_top).2 hint2
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hM.le, ENNReal.toReal_ofReal (by linarith)] at this
  nlinarith


/-- The negative part of a link is integrable with mean at most `C` (`link_negPart_mean`), in the
normalization by `β`. -/
theorem negPart_bound {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : Ω → EReal) (hX : Measurable X) (hfin : ∀ᵐ x ∂μ, X x ≠ ⊤ ∧ X x ≠ ⊥) (β : ℝ) (hβ : 0 < β) (C
    : ℝ)
    (hC : 0 ≤ C) (h : ∫⁻ x, (-(X x)).toENNReal ∂μ ≤ ENNReal.ofReal (C * β)) :
    Integrable (fun x => max (-((X x).toReal / β)) 0) μ ∧ ∫ x, max (-((X x).toReal / β)) 0 ∂μ ≤ C :=
    by
  have hG : Measurable (fun e : EReal => (-e).toENNReal) := by
    have hanti : Antitone (fun e : EReal => (-e).toENNReal) := fun e₁ e₂ h =>
      EReal.toENNReal_le_toENNReal (EReal.neg_le_neg_iff.2 h)
    exact hanti.measurable
  have hGX : Measurable (fun x => (-(X x)).toENNReal) := hG.comp hX
  have hlt : ∫⁻ x, (-(X x)).toENNReal ∂μ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top h
  have hae : ∀ᵐ x ∂μ, max (-((X x).toReal / β)) 0 = ((-(X x)).toENNReal).toReal / β := by
    filter_upwards [hfin] with x hx
    have h1 : (-(X x)) ≠ ⊤ := fun h' => hx.2 (EReal.neg_eq_top_iff.1 h')
    rw [EReal.toENNReal_of_ne_top h1, ENNReal.toReal_ofReal', EReal.toReal_neg_eq]
    rw [← neg_div]
    rcases le_total 0 (-(X x).toReal) with h2 | h2
    · rw [max_eq_left h2, max_eq_left (div_nonneg h2 hβ.le)]
    · rw [max_eq_right h2, max_eq_right (div_nonpos_of_nonpos_of_nonneg h2 hβ.le)]
      simp
  have hint : Integrable (fun x => ((-(X x)).toENNReal).toReal) μ :=
    integrable_toReal_of_lintegral_ne_top hGX.aemeasurable hlt
  refine ⟨(hint.div_const β).congr (hae.mono fun x hx => hx.symm), ?_⟩
  rw [integral_congr_ae hae, integral_div, integral_toReal hGX.aemeasurable
    (ae_lt_top hGX hlt)]
  rw [div_le_iff₀ hβ]
  have := (ENNReal.toReal_le_toReal hlt ENNReal.ofReal_ne_top).2 h
  rw [ENNReal.toReal_ofReal (by positivity)] at this
  exact this


/-- The capped weight of the normalized real part of a measurable `EReal` variable is measurable. -/
theorem measurable_cap {Ω : Type*} [MeasurableSpace Ω] (X : Ω → EReal) (hX : Measurable X) (Q T : ℝ)
(J : ℕ)
    (hQ : 0 ≤ Q) (hT : 0 ≤ T) (β : ℝ) :
    Measurable (fun x => capWeight Q T J ((X x).toReal / β)) :=
  (capWeight_mono J hQ hT).measurable.comp ((measurable_ereal_toReal.comp hX).div_const β)

/-- The clipped positive part `min (x⁺) T` of the normalized real part of an `EReal` variable is
measurable.
-/
theorem measurable_minmax {Ω : Type*} [MeasurableSpace Ω] (X : Ω → EReal) (hX : Measurable X) (T β :
ℝ) :
    Measurable (fun x => min (max ((X x).toReal / β) 0) T) :=
  (((measurable_ereal_toReal.comp hX).div_const β).max measurable_const).min measurable_const

/-- Integrals of a measurable function of two variables with the same law agree. -/
theorem integral_eq_of_map_eq {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (X Y : Ω → EReal)
    (hX : Measurable X) (hY : Measurable Y) (Φ : EReal → ℝ) (hΦ : Measurable Φ)
    (h : μ.map X = μ.map Y) : ∫ x, Φ (X x) ∂μ = ∫ x, Φ (Y x) ∂μ := by
  rw [← integral_map hX.aemeasurable hΦ.aestronglyMeasurable, h,
    integral_map hY.aemeasurable hΦ.aestronglyMeasurable]

/-- The tail sup is measurable when the field `J` is. -/
theorem measurable_tailH {Ω : Type*} [MeasurableSpace Ω] (J : ℤ × ℤ → Ω → ℝ≥0∞) (hJ : ∀ z,
Measurable (J z))
    (T : ℝ) (p : List (ℤ × ℤ) → Prop) :
    Measurable (fun x => ⨆ (l : List (ℤ × ℤ)) (_ : p l),
      (l.map fun z => if ENNReal.ofReal T < J z x then J z x else 0).sum) := by
  have hl : ∀ l : List (ℤ × ℤ), Measurable (fun x => (l.map fun z => if ENNReal.ofReal T < J z x
  then J z x
      else 0).sum) := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.map_cons, List.sum_cons]
      exact (Measurable.ite (measurableSet_lt measurable_const (hJ a)) (hJ a) measurable_const).add
          ih
  refine Measurable.iSup fun l => ?_
  by_cases hp : p l
  · simpa [hp] using hl l
  · simp [hp]

/-- A threshold for a real sequence tending to `0` along `ℕ+`. -/
theorem eventually_le_pnat (u : ℕ+ → ℝ) (hu : Tendsto u atTop (nhds 0)) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ+, ∀ n : ℕ+, N ≤ n → u n ≤ ε := by
  have := hu.eventually (eventually_le_nhds hε)
  exact Filter.eventually_atTop.1 this

/-- Divisibility by a product of five positive integers gives divisibility by each. -/
theorem pnat_dvd5 (a b c d e : ℕ+) (n : ℕ) (h : ((a * b * c * d * e : ℕ+) : ℕ) ∣ n) :
    (a : ℕ) ∣ n ∧ (b : ℕ) ∣ n ∧ (c : ℕ) ∣ n ∧ (d : ℕ) ∣ n ∧ (e : ℕ) ∣ n := by
  simp only [PNat.mul_coe] at h
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> refine dvd_trans ?_ h
  · exact ⟨(b : ℕ) * c * d * e, by ring⟩
  · exact ⟨(a : ℕ) * c * d * e, by ring⟩
  · exact ⟨(a : ℕ) * b * d * e, by ring⟩
  · exact ⟨(a : ℕ) * b * c * e, by ring⟩
  · exact ⟨(a : ℕ) * b * c * d, by ring⟩


/-- Packaging of the tail bound: a measurable majorant of the tail sums with the bounded integral.
-/
theorem tail_package {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (J : ℤ × ℤ → Ω → ℝ≥0∞)
    (hJ : ∀ z, Measurable (J z)) (T : ℝ) (p : List (ℤ × ℤ) → Prop) (a : ℝ)
    (h : ∫⁻ x, ⨆ (l : List (ℤ × ℤ)) (_ : p l),
      (l.map fun z => if ENNReal.ofReal T < J z x then J z x else 0).sum ∂μ ≤ ENNReal.ofReal a) :
    ∃ H : Ω → ℝ≥0∞, Measurable H ∧ ∫⁻ x, H x ∂μ ≤ ENNReal.ofReal a ∧
      ∀ x l, p l → tailSum (fun z => J z x) T l ≤ H x :=
  ⟨_, measurable_tailH J hJ T p, h, fun _ l hl => le_iSup₂_of_le l hl le_rfl⟩

/-- Packaging of the row-discrepancy bound: a majorant with the bounded integral. -/
theorem disc_package {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (F : (ℕ → ℤ) → Finset ℕ → Ω →
ℝ≥0∞)
    (p : (ℕ → ℤ) → Finset ℕ → Prop) (b : ℝ)
    (h : ∫⁻ x, ⨆ (k : ℕ → ℤ) (O : Finset ℕ) (_ : p k O), F k O x ∂μ ≤ ENNReal.ofReal b) :
    ∃ D : Ω → ℝ≥0∞, ∫⁻ x, D x ∂μ ≤ ENNReal.ofReal b ∧ ∀ x k O, p k O → F k O x ≤ D x :=
  ⟨_, h, fun _ k O hp => le_iSup_of_le k (le_iSup_of_le O (le_iSup_of_le hp le_rfl))⟩


/-- `u (a / (d (u + 1))) ≤ a / d`, the elementary bound behind the choice of the row tolerance `η`.
-/
theorem mul_div_succ_le {u a d : ℝ} (hu : 0 ≤ u) (ha : 0 ≤ a) (hd : 0 < d) :
    u * (a / (d * (u + 1))) ≤ a / d := by
  have h1 : u * (a / (d * (u + 1))) = (a / d) * (u / (u + 1)) := by field_simp
  rw [h1]
  have h2 : u / (u + 1) ≤ 1 := by
    rw [div_le_one (by linarith)]; linarith
  have h3 : 0 ≤ a / d := div_nonneg ha hd.le
  nlinarith only [h2, h3]

end AhlbergHoffman.Strict.Improvement.OneCapAux
