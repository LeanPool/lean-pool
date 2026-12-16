/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Cap
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Data.EReal.Operations

/-!
# Elementary helpers for `primarySaving`: real analysis and probability

Source: Part V, Section 9.1.

* `capWeight_min`: for the nondecreasing `w`, `w (min x y) = (w x + w y - |w x - w y|) / 2` (Part V,
(9.3)).
* `sum_range_emod`: the phases `a ↦ (c - a) mod q` permute `{0, …, q - 1}`, which turns the phase
mixture of the rows
  into the phase mixture of the links at column zero.
* `tail_real`: Markov's inequality for `min(x⁺, T) + x⁻` (Part V, Section 9.1).
* `avg_le_of_pairs`: the phase-averaged estimate: if with phase-averaged probability at least `1/2`
both normalized prices
  lie in `[-T, T]` and differ by more than `16/β`, then the average of `w (z_a)` is at most the
  common bound on the
  averages of `w x_a, w y_a` minus `4/β`, where `z_a ≤ min (x_a, y_a)` (Part V, (9.3) and Section
  9.1).
* `integrable_integral_abs_le`: an integral bound on `|f|` from a lower integral bound.
* `toReal_min3_le`: real part of a minimum of three prices.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace AhlbergHoffman.Strict.Improvement.PrimarySavingAux

/-! ### The weight at a minimum -/

/-- Since `w` is nondecreasing, `w (min x y) = (w x + w y - |w x - w y|) / 2` (Part V, (9.3)). -/
theorem capWeight_min {Q T : ℝ} {J : ℕ} (hQ : 0 ≤ Q) (hT : 0 ≤ T) (x y : ℝ) :
    capWeight Q T J (min x y) =
      (capWeight Q T J x + capWeight Q T J y - |capWeight Q T J x - capWeight Q T J y|) / 2 := by
  have hm := capWeight_mono (Q := Q) (T := T) J hQ hT
  rcases le_total x y with h | h
  · have := hm h
    rw [min_eq_left h, abs_of_nonpos (by linarith)]
    ring
  · have := hm h
    rw [min_eq_right h, abs_of_nonneg (by linarith)]
    ring

/-- `w` is continuous (it is 1-Lipschitz). -/
theorem continuous_capWeight {Q T : ℝ} {J : ℕ} (hJ : 1 ≤ J) (hQ : 0 ≤ Q) (hT : 0 ≤ T) :
    Continuous (capWeight Q T J) := by
  have : LipschitzWith 1 (capWeight Q T J) :=
    LipschitzWith.of_dist_le_mul fun x y => by
      simpa [Real.dist_eq] using abs_capWeight_sub_le hJ hQ hT x y
  exact this.continuous

/-- `w` is measurable. -/
theorem measurable_capWeight {Q T : ℝ} {J : ℕ} (hJ : 1 ≤ J) (hQ : 0 ≤ Q) (hT : 0 ≤ T) :
    Measurable (capWeight Q T J) :=
  (continuous_capWeight hJ hQ hT).measurable

/-! ### Permutation of the phases -/

/-- The phases `a ↦ (c - a) mod q` permute `{0, …, q - 1}`. -/
theorem sum_range_emod {q : ℕ} (hq : 0 < q) (c : ℤ) (φ : ℤ → ℝ) :
    ∑ a ∈ Finset.range q, φ ((c - (a : ℤ)) % (q : ℤ)) = ∑ h ∈ Finset.range q, φ (h : ℤ) := by
  have hq' : (0 : ℤ) < q := by exact_mod_cast hq
  have hnn : ∀ k : ℤ, 0 ≤ k % (q : ℤ) := fun k => Int.emod_nonneg k hq'.ne'
  have hlt : ∀ k : ℤ, k % (q : ℤ) < q := fun k => Int.emod_lt_of_pos k hq'
  have key : ∀ a : ℕ, a < q → (c - (c - (a : ℤ)) % (q : ℤ)) % (q : ℤ) = a := by
    intro a ha
    have e : c - (c - (a : ℤ)) % (q : ℤ) = (a : ℤ) + (q : ℤ) * ((c - (a : ℤ)) / (q : ℤ)) := by
      rw [Int.emod_def]
      ring
    rw [e, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by positivity) (by exact_mod_cast ha)]
  refine Finset.sum_nbij' (fun a => ((c - (a : ℤ)) % (q : ℤ)).toNat)
    (fun h => ((c - (h : ℤ)) % (q : ℤ)).toNat) ?_ ?_ ?_ ?_ ?_
  · intro a _
    have h1 := hnn (c - (a : ℤ))
    have h2 := hlt (c - (a : ℤ))
    simp only [Finset.mem_range]
    omega
  · intro a _
    have h1 := hnn (c - (a : ℤ))
    have h2 := hlt (c - (a : ℤ))
    simp only [Finset.mem_range]
    omega
  · intro a ha
    have ha' : a < q := Finset.mem_range.1 ha
    have h1 := hnn (c - (a : ℤ))
    have e : (((c - (a : ℤ)) % (q : ℤ)).toNat : ℤ) = (c - (a : ℤ)) % (q : ℤ) := Int.toNat_of_nonneg
      h1
    simp only [e]
    rw [key a ha']
    simp
  · intro a ha
    have ha' : a < q := Finset.mem_range.1 ha
    have h1 := hnn (c - (a : ℤ))
    have e : (((c - (a : ℤ)) % (q : ℤ)).toNat : ℤ) = (c - (a : ℤ)) % (q : ℤ) := Int.toNat_of_nonneg
      h1
    simp only [e]
    rw [key a ha']
    simp
  · intro a _
    have h1 := hnn (c - (a : ℤ))
    simp only [Int.toNat_of_nonneg h1]

/-! ### Real parts of three prices -/

/-- The real part of a minimum of three prices, the first of which is not `⊥` and the other two
finite, is at most the
minimum of the real parts of the last two. -/
theorem toReal_min3_le {B r₀ r₁ : EReal} (hB : B ≠ ⊥) (h0 : r₀ ≠ ⊤) (h0' : r₀ ≠ ⊥) (h1 : r₁ ≠ ⊤)
    (h1' : r₁ ≠ ⊥) :
    (min B (min r₀ r₁)).toReal ≤ min r₀.toReal r₁.toReal := by
  have hm0 : min B (min r₀ r₁) ≤ r₀ := (min_le_right _ _).trans (min_le_left _ _)
  have hm1 : min B (min r₀ r₁) ≤ r₁ := (min_le_right _ _).trans (min_le_right _ _)
  have hbot : min B (min r₀ r₁) ≠ ⊥ := by
    rcases min_choice B (min r₀ r₁) with h | h
    · rw [h]; exact hB
    · rw [h]
      rcases min_choice r₀ r₁ with h' | h'
      · rw [h']; exact h0'
      · rw [h']; exact h1'
  exact le_min (EReal.toReal_le_toReal hm0 hbot h0) (EReal.toReal_le_toReal hm1 hbot h1)

/-! ### Integrals from lower integrals -/

/-- A measurable `f` with `∫⁻ ofReal |f| ≤ ofReal c` has `|f|` integrable with `∫ |f| ≤ c`. -/
theorem integrable_integral_abs_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {f : Ω → ℝ}
    (hf : Measurable f) {c : ℝ} (hc : 0 ≤ c)
    (h : ∫⁻ ω, ENNReal.ofReal |f ω| ∂μ ≤ ENNReal.ofReal c) :
    Integrable (fun ω => |f ω|) μ ∧ ∫ ω, |f ω| ∂μ ≤ c := by
  have hm : Measurable (fun ω => |f ω|) := continuous_abs.measurable.comp hf
  have hne : ∫⁻ ω, ENNReal.ofReal |f ω| ∂μ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top h
  have hnn : 0 ≤ᵐ[μ] fun ω => |f ω| := ae_of_all _ fun ω => abs_nonneg _
  refine ⟨(lintegral_ofReal_ne_top_iff_integrable hm.aestronglyMeasurable hnn).1 hne, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hnn hm.aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal hc h

/-! ### Markov's inequality for the tail of a price -/

/-- Markov's inequality for `min(x⁺, T) + x⁻`: if `x` differs from `X` by an integrable error, the
probability that `|x| > T` is at
most `(E min(X⁺, T) + E X⁻ + 2 E |x - X|) / T` (Part V, Section 9.1). -/
theorem tail_real {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] {T : ℝ}
    (hT : 0 < T) {x X : Ω → ℝ} (hx : Measurable x) (hX : Measurable X)
    (hI2 : Integrable (fun ω => max (-(X ω)) 0) μ) (hI3 : Integrable (fun ω => |x ω - X ω|) μ) :
    μ.real {ω | T < |x ω|} ≤
      ((∫ ω, min (max (X ω) 0) T ∂μ) + (∫ ω, max (-(X ω)) 0 ∂μ) + 2 * ∫ ω, |x ω - X ω| ∂μ) / T := by
  have hmm : ∀ u : Ω → ℝ, Measurable u → Measurable (fun ω => min (max (u ω) 0) T) := fun u hu =>
    (hu.max measurable_const).min measurable_const
  have hmn : ∀ u : Ω → ℝ, Measurable u → Measurable (fun ω => max (-(u ω)) 0) := fun u hu =>
    hu.neg.max measurable_const
  have hI1 : Integrable (fun ω => min (max (X ω) 0) T) μ :=
    Integrable.of_bound (hmm X hX).aestronglyMeasurable T (ae_of_all _ fun ω => by
      rw [Real.norm_of_nonneg (le_min (le_max_right _ _) hT.le)]
      exact min_le_right _ _)
  set h : Ω → ℝ := fun ω => min (max (x ω) 0) T + max (-(x ω)) 0 with hh
  set g : Ω → ℝ := fun ω => min (max (X ω) 0) T + max (-(X ω)) 0 + 2 * |x ω - X ω| with hg
  have hgint : Integrable g μ := (hI1.add hI2).add (hI3.const_mul 2)
  have hh0 : ∀ ω, 0 ≤ h ω := fun ω =>
    add_nonneg (le_min (le_max_right _ _) hT.le) (le_max_right _ _)
  have hhg : ∀ ω, h ω ≤ g ω := by
    intro ω
    have d1 : x ω - X ω ≤ |x ω - X ω| := le_abs_self _
    have d2 : X ω - x ω ≤ |x ω - X ω| := by rw [abs_sub_comm]; exact le_abs_self _
    simp only [hh, hg, min_def, max_def]
    split_ifs <;> linarith
  have hhm : Measurable h := (hmm x hx).add (hmn x hx)
  have hhint : Integrable h μ :=
    hgint.mono' hhm.aestronglyMeasurable (ae_of_all _ fun ω => by
      rw [Real.norm_of_nonneg (hh0 ω)]
      exact hhg ω)
  have hsub : {ω | T < |x ω|} ⊆ {ω | T ≤ h ω} := by
    intro ω hω
    have a1 : 0 ≤ min (max (x ω) 0) T := le_min (le_max_right _ _) hT.le
    have a2 : 0 ≤ max (-(x ω)) 0 := le_max_right _ _
    simp only [Set.mem_ofPred_eq] at hω ⊢
    rcases lt_abs.1 hω with h1 | h1
    · have : min (max (x ω) 0) T = T := by
        rw [min_eq_right]
        exact le_trans h1.le (le_max_left _ _)
      simp only [hh, this]
      linarith
    · have : max (-(x ω)) 0 = -(x ω) := max_eq_left (by linarith)
      simp only [hh, this]
      linarith
  have hmark := mul_meas_ge_le_integral_of_nonneg (μ := μ) (ae_of_all _ hh0) hhint T
  have hint_le : ∫ ω, h ω ∂μ ≤ ∫ ω, g ω ∂μ := integral_mono hhint hgint hhg
  have hgsum : ∫ ω, g ω ∂μ =
      (∫ ω, min (max (X ω) 0) T ∂μ) + (∫ ω, max (-(X ω)) 0 ∂μ) + 2 * ∫ ω, |x ω - X ω| ∂μ := by
    have e1 : ∫ ω, (min (max (X ω) 0) T + max (-(X ω)) 0) ∂μ =
        (∫ ω, min (max (X ω) 0) T ∂μ) + ∫ ω, max (-(X ω)) 0 ∂μ := integral_add hI1 hI2
    have e2 : ∫ ω, (min (max (X ω) 0) T + max (-(X ω)) 0 + 2 * |x ω - X ω|) ∂μ =
        (∫ ω, (min (max (X ω) 0) T + max (-(X ω)) 0) ∂μ) + ∫ ω, 2 * |x ω - X ω| ∂μ :=
      integral_add (hI1.add hI2) (hI3.const_mul 2)
    simp only [hg]
    rw [e2, e1, integral_const_mul]
  calc μ.real {ω | T < |x ω|} ≤ μ.real {ω | T ≤ h ω} := measureReal_mono hsub
    _ ≤ (∫ ω, g ω ∂μ) / T := by
      rw [le_div_iff₀ hT]
      linarith
    _ = _ := by rw [hgsum]

/-! ### The phase-averaged estimate -/

/-- The core of the proof of `primarySaving`: with phase-averaged probability at least `1/2` the
normalized prices
`x_a, y_a` lie in `[-T, T]` and differ by more than `16/β`; then, as `z_a ≤ min (x_a, y_a)`,
  the average of
`w (z_a)` is at most the bound `D` on the averages of `w (x_a), w (y_a)` minus `4/β` (Part V,
  (9.3) and Section 9.1). -/
theorem avg_le_of_pairs {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {Q T : ℝ} {J : ℕ} (hJ : 1 ≤ J) (hQ : 1 ≤ Q) (hT : 0 ≤ T) {β : ℝ} (hβ : 0 < β) {q : ℕ}
    (hq : 0 < q) (z x y : ℕ → Ω → ℝ) (hz : ∀ a < q, Measurable (z a)) (hx : ∀ a < q, Measurable (x
    a))
    (hy : ∀ a < q, Measurable (y a))
    (hle : ∀ a < q, ∀ᵐ ω ∂μ, z a ω ≤ min (x a ω) (y a ω))
    (hdiff : ∀ a < q, μ.real {ω | |y a ω - x a ω| * β ≤ 16} ≤ 1 / 4)
    (htail : ∑ a ∈ Finset.range q, (μ.real {ω | T < |x a ω|} + μ.real {ω | T < |y a ω|}) ≤ (q : ℝ) /
    4)
    {D : ℝ} (hxD : ∑ a ∈ Finset.range q, ∫ ω, capWeight Q T J (x a ω) ∂μ ≤ (q : ℝ) * D)
    (hyD : ∑ a ∈ Finset.range q, ∫ ω, capWeight Q T J (y a ω) ∂μ ≤ (q : ℝ) * D) :
    (1 / (q : ℝ)) * ∑ a ∈ Finset.range q, ∫ ω, capWeight Q T J (z a ω) ∂μ ≤ D - 4 / β := by
  have hQ0 : 0 ≤ Q := by linarith
  have hwm : Measurable (capWeight Q T J) := measurable_capWeight hJ hQ0 hT
  have hwB := fun u => abs_capWeight_le hJ hQ hT u
  have hwL := fun u v => abs_capWeight_sub_le hJ hQ0 hT u v
  have hwint : ∀ u : Ω → ℝ, Measurable u → Integrable (fun ω => capWeight Q T J (u ω)) μ := fun u hu
  =>
    Integrable.of_bound (hwm.comp hu).aestronglyMeasurable _ (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs]
      exact hwB (u ω))
  set c : ℝ := 8 / β with hc
  have hc0 : 0 < c := by positivity
  -- the bound for one phase
  have hper : ∀ a ∈ Finset.range q,
      ∫ ω, capWeight Q T J (z a ω) ∂μ ≤
        (1 / 2) * ∫ ω, capWeight Q T J (x a ω) ∂μ + (1 / 2) * ∫ ω, capWeight Q T J (y a ω) ∂μ - c +
          c * (μ.real {ω | T < |x a ω|} + μ.real {ω | T < |y a ω|}) +
          c * μ.real {ω | |y a ω - x a ω| * β ≤ 16} := by
    intro a ha
    have ha' : a < q := Finset.mem_range.1 ha
    have hxa := hx a ha'
    have hya := hy a ha'
    have hza := hz a ha'
    have hwx := hwint _ hxa
    have hwy := hwint _ hya
    have hwz := hwint _ hza
    have habs : Integrable (fun ω => |capWeight Q T J (x a ω) - capWeight Q T J (y a ω)|) μ :=
      (hwx.sub hwy).abs
    -- the exceptional set
    set A : Set Ω := {ω | T < |x a ω|} with hA
    set B : Set Ω := {ω | T < |y a ω|} with hB
    set Cc : Set Ω := {ω | |y a ω - x a ω| * β ≤ 16} with hC
    have hAm : MeasurableSet A := measurableSet_lt measurable_const (continuous_abs.measurable.comp
    hxa)
    have hBm : MeasurableSet B := measurableSet_lt measurable_const (continuous_abs.measurable.comp
    hya)
    have hCm : MeasurableSet Cc :=
      measurableSet_le ((continuous_abs.measurable.comp (hya.sub hxa)).mul_const β) measurable_const
    set G : Set Ω := (A ∪ B ∪ Cc)ᶜ with hG
    have hGm : MeasurableSet G := ((hAm.union hBm).union hCm).compl
    have hGreal : 1 - (μ.real A + μ.real B + μ.real Cc) ≤ μ.real G := by
      have h1 : μ.real G = μ.real univ - μ.real (A ∪ B ∪ Cc) := measureReal_compl ((hAm.union
      hBm).union hCm)
      have h2 : μ.real (A ∪ B ∪ Cc) ≤ μ.real A + μ.real B + μ.real Cc :=
        (measureReal_union_le _ _).trans (by
          have := measureReal_union_le (μ := μ) A B
          linarith)
      rw [h1, probReal_univ]
      linarith
    -- the pointwise lower bound on `|w x - w y|`
    have hind : ∀ ω, G.indicator (fun _ => c * 2) ω ≤
        |capWeight Q T J (x a ω) - capWeight Q T J (y a ω)| := by
      intro ω
      by_cases hω : ω ∈ G
      · rw [Set.indicator_of_mem hω]
        simp only [hG, mem_compl_iff, mem_union, Set.mem_ofPred_eq, not_or, not_lt, not_le, hA, hB,
        hC] at hω
        obtain ⟨⟨h1, h2⟩, h3⟩ := hω
        rw [capWeight_eq_self hJ hQ h1, capWeight_eq_self hJ hQ h2, abs_sub_comm]
        have : c * 2 = 16 / β := by rw [hc]; ring
        rw [this, div_le_iff₀ hβ]
        exact h3.le
      · rw [Set.indicator_of_notMem hω]
        exact abs_nonneg _
    have hindint : Integrable (G.indicator (fun _ : Ω => c * 2)) μ :=
      (integrable_const _).indicator hGm
    have h3 : μ.real G * (c * 2) ≤ ∫ ω, |capWeight Q T J (x a ω) - capWeight Q T J (y a ω)| ∂μ := by
      have := integral_mono hindint habs hind
      rwa [integral_indicator_const _ hGm, smul_eq_mul] at this
    have h1 : ∫ ω, capWeight Q T J (z a ω) ∂μ ≤
        ∫ ω, (1 / 2 * capWeight Q T J (x a ω) + 1 / 2 * capWeight Q T J (y a ω) -
          1 / 2 * |capWeight Q T J (x a ω) - capWeight Q T J (y a ω)|) ∂μ := by
      refine integral_mono_ae hwz (((hwx.const_mul _).add (hwy.const_mul _)).sub (habs.const_mul _))
          ?_
      filter_upwards [hle a ha'] with ω hω
      calc capWeight Q T J (z a ω) ≤ capWeight Q T J (min (x a ω) (y a ω)) :=
            capWeight_mono J hQ0 hT hω
        _ = _ := by rw [capWeight_min hQ0 hT]; ring
    have h2 : ∫ ω, (1 / 2 * capWeight Q T J (x a ω) + 1 / 2 * capWeight Q T J (y a ω) -
          1 / 2 * |capWeight Q T J (x a ω) - capWeight Q T J (y a ω)|) ∂μ =
        1 / 2 * ∫ ω, capWeight Q T J (x a ω) ∂μ + 1 / 2 * ∫ ω, capWeight Q T J (y a ω) ∂μ -
          1 / 2 * ∫ ω, |capWeight Q T J (x a ω) - capWeight Q T J (y a ω)| ∂μ := by
      have e1 : ∫ ω, (1 / 2 * capWeight Q T J (x a ω) + 1 / 2 * capWeight Q T J (y a ω)) ∂μ =
          (∫ ω, 1 / 2 * capWeight Q T J (x a ω) ∂μ) + ∫ ω, 1 / 2 * capWeight Q T J (y a ω) ∂μ :=
        integral_add (hwx.const_mul _) (hwy.const_mul _)
      have e2 : ∫ ω, (1 / 2 * capWeight Q T J (x a ω) + 1 / 2 * capWeight Q T J (y a ω) -
            1 / 2 * |capWeight Q T J (x a ω) - capWeight Q T J (y a ω)|) ∂μ =
          (∫ ω, (1 / 2 * capWeight Q T J (x a ω) + 1 / 2 * capWeight Q T J (y a ω)) ∂μ) -
            ∫ ω, 1 / 2 * |capWeight Q T J (x a ω) - capWeight Q T J (y a ω)| ∂μ :=
        integral_sub ((hwx.const_mul _).add (hwy.const_mul _)) (habs.const_mul _)
      rw [e2, e1, integral_const_mul, integral_const_mul, integral_const_mul]
    have h4 : (1 - (μ.real A + μ.real B + μ.real Cc)) * (c * 2) ≤ μ.real G * (c * 2) :=
      mul_le_mul_of_nonneg_right hGreal (by positivity)
    have hsplit : μ.real {ω | T < |x a ω|} = μ.real A := rfl
    have hsplit' : μ.real {ω | T < |y a ω|} = μ.real B := rfl
    have hsplit'' : μ.real {ω | |y a ω - x a ω| * β ≤ 16} = μ.real Cc := rfl
    rw [hsplit, hsplit', hsplit'']
    nlinarith [h1, h2, h3, h4]
  -- the sum over the phases
  have hsum := Finset.sum_le_sum hper
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul] at hsum
  have hd : ∑ a ∈ Finset.range q, μ.real {ω | |y a ω - x a ω| * β ≤ 16} ≤ (q : ℝ) / 4 := by
    calc ∑ a ∈ Finset.range q, μ.real {ω | |y a ω - x a ω| * β ≤ 16}
        ≤ ∑ a ∈ Finset.range q, (1 / 4 : ℝ) :=
          Finset.sum_le_sum fun a ha => hdiff a (Finset.mem_range.1 ha)
      _ = (q : ℝ) / 4 := by simp; ring
  rw [Finset.sum_add_distrib] at htail
  have hqpos : (0 : ℝ) < q := by exact_mod_cast hq
  have hcd := mul_le_mul_of_nonneg_left hd hc0.le
  have hct := mul_le_mul_of_nonneg_left htail hc0.le
  have hfin : ∑ a ∈ Finset.range q, ∫ ω, capWeight Q T J (z a ω) ∂μ ≤ (q : ℝ) * (D - 4 / β) := by
    have e : c / 2 = 4 / β := by rw [hc]; ring
    have e2 : (q : ℝ) * (D - 4 / β) = q * D - q * c / 2 := by rw [← e]; ring
    rw [e2]
    nlinarith [hsum, hcd, hct, hxD, hyD]
  rw [one_div, inv_mul_le_iff₀ hqpos]
  exact hfin

end AhlbergHoffman.Strict.Improvement.PrimarySavingAux
