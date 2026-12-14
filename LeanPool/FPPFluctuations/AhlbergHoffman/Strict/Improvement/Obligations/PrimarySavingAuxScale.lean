/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Block
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.PrimarySavingAuxBasic
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.PrimarySavingAuxWorld

/-!
# Helpers for `primarySaving`: the estimate at one scale

Source: Part V, Section 9.1.

`primarySaving_scale` is the whole estimate at one scale `n`, pair `π`, completion label `L` and
column `j`, with the
stated inputs as hypotheses (the statements of `rowPrice_sub_link`, `link_negPart_mean`,
`priceDifference_small`, `crossingCost_abs_mean` (measurability), `link_lt_top`, `primaryNode_spec`,
`phasesLocality` (laws of the links), `completionWorld_law` and the two bounds of `oneCap`).
Write `x_a^-, x_a^+` for the normalized row prices at the phase `a σ`, `X_a^±` for the normalized
links of the two rows, `Z_a` for
the normalized crossing cost and `w` for the capped weight. Then:

1. `Z_a ≤ min (x_a^-, x_a^+)` almost surely (`crossingCost_le_min`);
2. `E w (x_a^±) ≤ E w (X_a^±) + C₁ s` by the Lipschitz bound on `w` and `rowPrice_sub_link`, and the
phase average of `E w (X_a^±)` is
   the average over the phase-zero rows (`mixture_integral`), at most `ζ` by `oneCap`;
3. `P (|x_a^±| > T) ≤ (E min((X_a^±)⁺, T) + E (X_a^±)⁻ + 2 E |x_a^± - X_a^±|) / T` (Markov), the
phase average of the first
   term is at most `C_X + ζ` by `oneCap` and `mixture_integral`, the second is at most `C` by
   `link_negPart_mean`, so the phase average
   of the probabilities is at most `1/4` for `T ≥ 8 (C_X + C + 2 C₁ + 1)`;
4. `P (|L_+ - L_-| ≤ 16) ≤ 1/4` by `priceDifference_small`;
5. `avg_le_of_pairs` combines these.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

attribute [local instance] AhlbergHoffman.Strict.Improvement.worldMeasurableSpace

namespace AhlbergHoffman.Strict.Improvement.PrimarySavingAux

variable {P : Measure Config} [IsProbabilityMeasure P] {μ : PlaneNorm} {f : FlatFace μ}
  {g : RoadGeometry f} {n : ℕ+}

/-- The weight of a measurable function is integrable in a finite measure. -/
theorem integrable_capWeight {Ω : Type*} [MeasurableSpace Ω] (M : Measure Ω) [IsFiniteMeasure M]
    {Q T : ℝ} {J : ℕ} (hJ : 1 ≤ J) (hQ : 1 ≤ Q) (hT : 0 ≤ T) {u : Ω → ℝ} (hu : Measurable u) :
    Integrable (fun ω => capWeight Q T J (u ω)) M :=
  Integrable.of_bound ((measurable_capWeight hJ (by linarith) hT).comp hu).aestronglyMeasurable _
    (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs]
      exact abs_capWeight_le hJ hQ hT (u ω))

/-- The Lipschitz bound on `w`, integrated: `E w (x) ≤ E w (X) + c` if `E |x - X| ≤ c`. -/
theorem integral_capWeight_le_add {Ω : Type*} [MeasurableSpace Ω] (M : Measure Ω)
  [IsProbabilityMeasure M]
    {Q T : ℝ} {J : ℕ} (hJ : 1 ≤ J) (hQ : 1 ≤ Q) (hT : 0 ≤ T) {x X : Ω → ℝ} (hx : Measurable x)
    (hX : Measurable X) (hI : Integrable (fun ω => |x ω - X ω|) M) {c : ℝ}
    (hc : ∫ ω, |x ω - X ω| ∂M ≤ c) :
    ∫ ω, capWeight Q T J (x ω) ∂M ≤ ∫ ω, capWeight Q T J (X ω) ∂M + c := by
  have hQ0 : 0 ≤ Q := by linarith
  have h1 := integrable_capWeight M hJ hQ hT hx
  have h2 := integrable_capWeight M hJ hQ hT hX
  have e : ∫ ω, (capWeight Q T J (X ω) + |x ω - X ω|) ∂M =
      (∫ ω, capWeight Q T J (X ω) ∂M) + ∫ ω, |x ω - X ω| ∂M := integral_add h2 hI
  calc ∫ ω, capWeight Q T J (x ω) ∂M ≤ ∫ ω, (capWeight Q T J (X ω) + |x ω - X ω|) ∂M :=
        integral_mono h1 (h2.add hI) fun ω => by
          have := abs_capWeight_sub_le hJ hQ0 hT (x ω) (X ω)
          have h3 := le_abs_self (capWeight Q T J (x ω) - capWeight Q T J (X ω))
          change capWeight Q T J (x ω) ≤ capWeight Q T J (X ω) + |x ω - X ω|
          linarith
    _ = _ := e
    _ ≤ _ := by linarith

/-- The estimate at one scale (Part V, Section 9.1). -/
theorem primarySaving_scale (π : RoadPair P g n) (L : ℕ) (j : ℤ) {q_s : ℕ} (hq0 : 0 < q_s)
    {Q T ζ C₁ C_X C : ℝ} {J : ℕ} (hQ : 1 ≤ Q) (hJ : 1 ≤ J) (hζ1 : ζ ≤ 1) (hC₁ : 0 ≤ C₁) (hCX : 0 ≤
      C_X)
    (hC : 0 ≤ C) (hT : 8 * (C_X + C + 2 * C₁ + 1) ≤ T) (hs : (g.s : ℝ) < 1 / 10) (hs0 : 0 < (g.s :
      ℝ))
    (hβ : 0 < π.value)
    (hmp : MeasurePreserving (completionWorld π L .primary) (worldLaw P π.U BlockLabel)
      (worldLaw P π.U (Bool × ℤ)))
    (hmeasZ : ∀ a : ℕ, a < q_s → Measurable (crossingCost π L ((a : ℝ) * rowSpacing g) j))
    (hrow : ∀ a : ℕ, a < q_s → ∀ u : Bool,
      ∫⁻ x, ENNReal.ofReal
          |(rowPrice π L ((a : ℝ) * rowSpacing g) j u x).toReal / π.value -
            (link π ((a : ℝ) * rowSpacing g) j (primaryRow j u)
              (completionWorld π L .primary x)).toReal / π.value|
        ∂(worldLaw P π.U BlockLabel) ≤ ENNReal.ofReal (C₁ * (g.s : ℝ)))
    (hneg : ∀ a : ℕ, a < q_s → ∀ k : ℤ,
      ∫⁻ w, (-(link π ((a : ℝ) * rowSpacing g) j k w)).toENNReal ∂(worldLaw P π.U (Bool × ℤ)) ≤
        ENNReal.ofReal (C * π.value))
    (hdiff : ∀ a : ℕ, a < q_s →
      worldLaw P π.U BlockLabel
        {x | |(rowPrice π L ((a : ℝ) * rowSpacing g) j true x).toReal -
            (rowPrice π L ((a : ℝ) * rowSpacing g) j false x).toReal| ≤ 16} ≤ (1 / 4 : ℝ≥0∞))
    (hlt : ∀ a : ℕ, a < q_s → ∀ k : ℤ,
      ∀ᵐ w ∂(worldLaw P π.U (Bool × ℤ)), link π ((a : ℝ) * rowSpacing g) j k w < ⊤)
    (hnodes : ∀ a : ℕ, a < q_s → ∀ᵐ x ∂(worldLaw P π.U BlockLabel), ∃ gj wj gj' wj' : ℤ,
      primaryNode π L ((a : ℝ) * rowSpacing g) j x = some (gj, wj) ∧
        primaryNode π L ((a : ℝ) * rowSpacing g) (j + 1) x = some (gj', wj'))
    (hlinkmeas : ∀ (φ : ℝ) (j k : ℤ), Measurable (link π φ j k))
    (hlaw : ∀ a j k : ℤ, 0 ≤ a → a < (q_s : ℤ) →
      (worldLaw P π.U (Bool × ℤ)).map (link π ((a : ℝ) * rowSpacing g) j k) =
        (worldLaw P π.U (Bool × ℤ)).map (link π 0 0 ((k - 8000 * j - a) % (q_s : ℤ))))
    (hone1 : (1 / (q_s : ℝ)) * ∑ h ∈ Finset.range q_s,
      ∫ w, capWeight Q T J ((link π 0 0 (h : ℤ) w).toReal / π.value) ∂(worldLaw P π.U (Bool × ℤ)) ≤
        ζ)
    (hone2 : (1 / (q_s : ℝ)) * ∑ h ∈ Finset.range q_s,
      ∫ w, min (max ((link π 0 0 (h : ℤ) w).toReal / π.value) 0) T ∂(worldLaw P π.U (Bool × ℤ)) ≤
        C_X + ζ) :
    (∀ a : ℕ, a < q_s →
      Integrable (fun x => capWeight Q T J (crossingCost π L ((a : ℝ) * rowSpacing g) j x))
        (worldLaw P π.U BlockLabel)) ∧
    (1 / (q_s : ℝ)) * ∑ a ∈ Finset.range q_s,
        ∫ x, capWeight Q T J (crossingCost π L ((a : ℝ) * rowSpacing g) j x)
          ∂(worldLaw P π.U BlockLabel) ≤ C₁ * (g.s : ℝ) + ζ - 4 / π.value := by
  have hMP : IsProbabilityMeasure (worldLaw P π.U BlockLabel) :=
    WorldLawIndep.isProbabilityMeasure_worldLaw P π.U BlockLabel
  have hNP : IsProbabilityMeasure (worldLaw P π.U (Bool × ℤ)) :=
    WorldLawIndep.isProbabilityMeasure_worldLaw P π.U (Bool × ℤ)
  set M := worldLaw P π.U BlockLabel with hM
  set N := worldLaw P π.U (Bool × ℤ) with hN
  set β := π.value with hβdef
  set s := (g.s : ℝ) with hsdef
  have hQ0 : 0 ≤ Q := by linarith
  have hqpos : (0 : ℝ) < q_s := by exact_mod_cast hq0
  have hK : 0 ≤ C_X + C + 2 * C₁ + 1 := by linarith
  have hTpos : 0 < T := by linarith
  have hT0 : 0 ≤ T := hTpos.le
  have hwm : Measurable (capWeight Q T J) := measurable_capWeight hJ hQ0 hT0
  -- the normalized prices and links
  set φ : ℕ → ℝ := fun a => (a : ℝ) * rowSpacing g with hφ
  set xr : ℕ → Bool → World π.U BlockLabel → ℝ :=
    fun a u x => (rowPrice π L (φ a) j u x).toReal / β with hxr
  set Xl : ℕ → Bool → World π.U BlockLabel → ℝ := fun a u x =>
    (link π (φ a) j (primaryRow j u) (completionWorld π L .primary x)).toReal / β with hXl
  have hxm : ∀ a u, Measurable (xr a u) := fun a u => measurable_rowPrice π L (φ a) j u hmp
  have hXm : ∀ a u, Measurable (Xl a u) := fun a u =>
    (((hlinkmeas (φ a) j (primaryRow j u)).comp hmp.measurable).ereal_toReal).div_const _
  -- finite links
  have hfinN : ∀ a < q_s, ∀ k : ℤ, ∀ᵐ w ∂N, link π (φ a) j k w ≠ ⊤ ∧ link π (φ a) j k w ≠ ⊥ :=
    fun a ha k => ereal_ne_top_bot_ae N _ (hlinkmeas _ _ _) (hlt a ha k)
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hneg a ha k))
  have hfinM : ∀ a < q_s, ∀ u : Bool, ∀ᵐ x ∂M,
      link π (φ a) j (primaryRow j u) (completionWorld π L .primary x) ≠ ⊤ ∧
        link π (φ a) j (primaryRow j u) (completionWorld π L .primary x) ≠ ⊥ :=
    fun a ha u => hmp.quasiMeasurePreserving.ae (hfinN a ha _)
  -- `Z_a ≤ min (x_a^-, x_a^+)`
  have hle : ∀ a < q_s, ∀ᵐ x ∂M, crossingCost π L (φ a) j x ≤ min (xr a false x) (xr a true x) := by
    intro a ha
    filter_upwards [hnodes a ha, hfinM a ha false, hfinM a ha true] with x hx hf ht
    obtain ⟨gj, wj, gj', wj', h1, h2⟩ := hx
    exact crossingCost_le_min π L (φ a) j x hβ h1 h2 (fun upper => by cases upper <;> assumption)
  -- the error between the row price and the link
  have hE : ∀ a < q_s, ∀ u : Bool, Integrable (fun x => |xr a u x - Xl a u x|) M ∧
      ∫ x, |xr a u x - Xl a u x| ∂M ≤ C₁ * s := fun a ha u =>
    integrable_integral_abs_le M ((hxm a u).sub (hXm a u)) (mul_nonneg hC₁ hs0.le) (hrow a ha u)
  -- the negative part of the link
  have hNeg : ∀ a < q_s, ∀ u : Bool, Integrable (fun x => max (-(Xl a u x)) 0) M ∧
      ∫ x, max (-(Xl a u x)) 0 ∂M ≤ C := by
    intro a ha u
    refine OneCapAux.negPart_bound M
      (fun x => link π (φ a) j (primaryRow j u) (completionWorld π L .primary x))
      ((hlinkmeas _ _ _).comp hmp.measurable) (hfinM a ha u) β hβ C hC ?_
    have hmeasG : Measurable (fun w => (-(link π (φ a) j (primaryRow j u) w)).toENNReal) :=
      measurable_ereal_toENNReal.comp (measurable_neg.comp (hlinkmeas _ _ _))
    rw [hmp.lintegral_comp hmeasG]
    exact hneg a ha _
  -- the phase mixtures
  have hmixW : ∀ u : Bool, ∑ a ∈ Finset.range q_s, ∫ x, capWeight Q T J (Xl a u x) ∂M =
      ∑ h ∈ Finset.range q_s, ∫ w, capWeight Q T J ((link π 0 0 (h : ℤ) w).toReal / β) ∂N :=
    fun u => mixture_integral π L j hq0 β u (capWeight Q T J) hwm hmp hlinkmeas hlaw
  have hmixT : ∀ u : Bool, ∑ a ∈ Finset.range q_s, ∫ x, min (max (Xl a u x) 0) T ∂M =
      ∑ h ∈ Finset.range q_s, ∫ w, min (max ((link π 0 0 (h : ℤ) w).toReal / β) 0) T ∂N :=
    fun u => mixture_integral π L j hq0 β u (fun v => min (max v 0) T)
      ((measurable_id.max measurable_const).min measurable_const) hmp hlinkmeas hlaw
  have hone1' : ∑ h ∈ Finset.range q_s,
      ∫ w, capWeight Q T J ((link π 0 0 (h : ℤ) w).toReal / β) ∂N ≤ q_s * ζ := by
    rw [one_div, inv_mul_le_iff₀ hqpos] at hone1
    exact hone1
  have hone2' : ∑ h ∈ Finset.range q_s,
      ∫ w, min (max ((link π 0 0 (h : ℤ) w).toReal / β) 0) T ∂N ≤ q_s * (C_X + ζ) := by
    rw [one_div, inv_mul_le_iff₀ hqpos] at hone2
    exact hone2
  -- the means of `w (x_a^±)`
  have hD : ∀ u : Bool, ∑ a ∈ Finset.range q_s, ∫ x, capWeight Q T J (xr a u x) ∂M ≤
      q_s * (ζ + C₁ * s) := by
    intro u
    calc ∑ a ∈ Finset.range q_s, ∫ x, capWeight Q T J (xr a u x) ∂M
        ≤ ∑ a ∈ Finset.range q_s, ((∫ x, capWeight Q T J (Xl a u x) ∂M) + C₁ * s) :=
          Finset.sum_le_sum fun a ha => integral_capWeight_le_add M hJ hQ hT0 (hxm a u) (hXm a u)
            (hE a (Finset.mem_range.1 ha) u).1 (hE a (Finset.mem_range.1 ha) u).2
      _ = (∑ a ∈ Finset.range q_s, ∫ x, capWeight Q T J (Xl a u x) ∂M) + q_s * (C₁ * s) := by
          rw [Finset.sum_add_distrib]
          simp
      _ ≤ q_s * ζ + q_s * (C₁ * s) := by
          rw [hmixW u]
          linarith
      _ = _ := by ring
  -- the tail
  have htailu : ∀ a < q_s, ∀ u : Bool, M.real {x | T < |xr a u x|} ≤
      ((∫ x, min (max (Xl a u x) 0) T ∂M) + C + 2 * (C₁ * s)) / T := by
    intro a ha u
    refine (tail_real M hTpos (hxm a u) (hXm a u) (hNeg a ha u).1 (hE a ha u).1).trans ?_
    exact div_le_div_of_nonneg_right (by linarith [(hNeg a ha u).2, (hE a ha u).2]) hTpos.le
  have hCs : C₁ * s ≤ C₁ := by
    have := mul_le_mul_of_nonneg_left (show s ≤ 1 by linarith) hC₁
    linarith
  have htail : ∑ a ∈ Finset.range q_s, (M.real {x | T < |xr a false x|} + M.real {x | T < |xr a
    true x|}) ≤
      (q_s : ℝ) / 4 := by
    have hsum : ∑ a ∈ Finset.range q_s, (M.real {x | T < |xr a false x|} + M.real {x | T < |xr a
      true x|}) ≤
        ∑ a ∈ Finset.range q_s, (((∫ x, min (max (Xl a false x) 0) T ∂M) +
          (∫ x, min (max (Xl a true x) 0) T ∂M) + (2 * C + 4 * (C₁ * s))) / T) :=
      Finset.sum_le_sum fun a ha => by
        have h1 := htailu a (Finset.mem_range.1 ha) false
        have h2 := htailu a (Finset.mem_range.1 ha) true
        have : ((∫ x, min (max (Xl a false x) 0) T ∂M) + C + 2 * (C₁ * s)) / T +
            ((∫ x, min (max (Xl a true x) 0) T ∂M) + C + 2 * (C₁ * s)) / T =
            (((∫ x, min (max (Xl a false x) 0) T ∂M) +
              (∫ x, min (max (Xl a true x) 0) T ∂M) + (2 * C + 4 * (C₁ * s))) / T) := by
          field_simp
          ring
        linarith
    have hsum2 : ∑ a ∈ Finset.range q_s, (((∫ x, min (max (Xl a false x) 0) T ∂M) +
          (∫ x, min (max (Xl a true x) 0) T ∂M) + (2 * C + 4 * (C₁ * s))) / T) =
        ((∑ a ∈ Finset.range q_s, ∫ x, min (max (Xl a false x) 0) T ∂M) +
          (∑ a ∈ Finset.range q_s, ∫ x, min (max (Xl a true x) 0) T ∂M) +
          q_s * (2 * C + 4 * (C₁ * s))) / T := by
      rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_range, nsmul_eq_mul]
    rw [hsum2] at hsum
    refine hsum.trans ?_
    rw [div_le_iff₀ hTpos, hmixT false, hmixT true]
    have hKK : 2 * (C_X + ζ) + (2 * C + 4 * (C₁ * s)) ≤ T / 4 := by linarith
    have := mul_le_mul_of_nonneg_left hKK hqpos.le
    nlinarith [this, hone2', hone2']
  -- the two row prices differ by more than `16 / β`
  have hdiffR : ∀ a < q_s, M.real {x | |xr a true x - xr a false x| * β ≤ 16} ≤ 1 / 4 := by
    intro a ha
    have hset : {x | |xr a true x - xr a false x| * β ≤ 16} =
        {x | |(rowPrice π L (φ a) j true x).toReal - (rowPrice π L (φ a) j false x).toReal| ≤
          16} := by
      ext x
      simp only [Set.mem_ofPred_eq]
      have : |xr a true x - xr a false x| * β =
          |(rowPrice π L (φ a) j true x).toReal - (rowPrice π L (φ a) j false x).toReal| := by
        simp only [hxr]
        rw [← sub_div, abs_div, abs_of_pos hβ, div_mul_cancel₀ _ hβ.ne']
      rw [this]
    rw [hset, measureReal_def]
    refine (ENNReal.toReal_mono (by norm_num) (hdiff a ha)).trans ?_
    norm_num
  -- the combination
  refine ⟨fun a ha => integrable_capWeight M hJ hQ hT0 (hmeasZ a ha), ?_⟩
  have key := avg_le_of_pairs M hJ hQ hT0 hβ hq0 (fun a => crossingCost π L (φ a) j)
    (fun a => xr a false) (fun a => xr a true) hmeasZ (fun a _ => hxm a false) (fun a _ =>
      hxm a true)
    hle hdiffR htail (D := ζ + C₁ * s) (hD false) (hD true)
  linarith

end AhlbergHoffman.Strict.Improvement.PrimarySavingAux
