/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianMelonPrefixWeakLimit
public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Brownian melon long bound portmanteau -/

@[expose] public section

open Filter MeasureTheory
open scoped Topology ENNReal

namespace PathLaws.DL

open BrownianBridgeGibbs

/-- The centered law in `brownian_melon_centered_prefix_tendsto` assigns the
same tail probability as the physical prefix with its centering displayed. -/
theorem brownian_melon_centered_prefix_tail_eq
    (n j : ℕ) (hj : j ≤ n) (x z : ℝ) (hx : 0 < x)
    (ht : 2 * x * (n + 1 : ℝ) ^ (-(1 / 3 : ℝ)) <
      rescaledMelonTime ⟨n + 1, by omega⟩ z) (a b : ℝ) :
    ((brownianMelonCenteredPrefixLaw n j hj x z hx ht : ProbabilityMeasure ℝ) : Measure ℝ)
        {v | a < |v - b|} =
      ((brownianMelonLaw (n + 1) : ProbabilityMeasure _) : Measure _)
        {f | a < |brownianMelonPhysicalPrefix n j hj x z hx ht f - 2 * x * z - b|} := by
  -- Map the measurable strict tail back through the centered physical prefix.
  have hs : MeasurableSet {v : ℝ | a < |v - b|} :=
    (isOpen_lt continuous_const ((continuous_id.sub continuous_const).abs)).measurableSet
  have hc : Continuous (brownianMelonPhysicalPrefix n j hj x z hx ht) := by
    unfold brownianMelonPhysicalPrefix
    exact (continuous_const.mul ((continuous_lastPassage.comp
      ((continuous_pi fun (i : Fin (n - j + 1)) => (ContinuousMap.continuous_precomp _).comp
        (continuous_apply (⟨i.val, by omega⟩ : Fin (n + 1)).rev)).prodMk
          continuous_const)).sub
      ((continuous_eval_const (rescaledMelonTime ⟨n + 1, by omega⟩ z).toNNReal).comp
        (continuous_apply (⟨j, by omega⟩ : Fin (n + 1)))))).add continuous_const
  simp only [brownianMelonCenteredPrefixLaw, ProbabilityMeasure.toMeasure_map]
  have hm : Measurable (fun f => brownianMelonPhysicalPrefix n j hj x z hx ht f - 2 * x * z) :=
    (hc.sub continuous_const).measurable
  rw [Measure.map_apply hm hs]
  rfl

/-- DOV `P:longbound`: the strict centered prefix tail is bounded by the
closed tail of the same limiting passage law, by
`brownian_melon_centered_prefix_tendsto` and Portmanteau. -/
theorem brownian_melon_prefix_limsup_le_closed
    (P : ProbabilityMeasure (ℕ → C(ℝ, ℝ)))
    (Q : ℕ → ProbabilityMeasure (ℕ → C(ℝ, ℝ)))
    (hQ : ∀ n, (Q n).toMeasure =
      (rescaledBrownianMelonLaw ⟨n + 1, Nat.succ_pos n⟩).toMeasure.map
        (fun f i => if h : i < n + 1 then f ⟨i, h⟩ else 0))
    (hP : Tendsto Q atTop (𝓝 P))
    (hrect : ∀ (d r N : ℕ) (y : Fin d → ℝ) (_hy : StrictMono y)
      (rank : Fin d → Fin r → ℕ) (hN : ∀ i j, rank i j < N + 1),
      Tendsto (orderedRectangleLaw y rank hN) atTop
        (𝓝 (P.map (fun f (i : Fin (d * r)) =>
          f (rank (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2)
            (y (finProdFinEquiv.symm i).1)))))
    (x : ℝ) (hx : 0 < x) (z : ℕ+ → ℝ) (k : ℕ+) (a b : ℝ) :
    limsup (fun n => ((if hk : (k : ℕ) - 1 ≤ n then
      if ht : 2 * x * (n + 1 : ℝ) ^ (-(1 / 3 : ℝ)) <
        rescaledMelonTime ⟨n + 1, by omega⟩ (z k) then
        brownianMelonCenteredPrefixLaw n ((k : ℕ) - 1) hk x (z k) hx ht
      else default else default : ProbabilityMeasure ℝ) : Measure ℝ)
        {v | a < |v - b|}) atTop ≤
      ((P.map (fun f => lastPassage (k := (k : ℕ) - 1)
        (fun i => f i.rev.val) ⟨(0, x), hx.le⟩) : ProbabilityMeasure ℝ) : Measure ℝ)
        {v | a ≤ |v - b|} := by
  -- Enlarge each strict tail to its closed counterpart.
  have hclosed : IsClosed {v : ℝ | a ≤ |v - b|} :=
    isClosed_le continuous_const ((continuous_id.sub continuous_const).abs)
  calc
    _ ≤ limsup (fun n => ((if hk : (k : ℕ) - 1 ≤ n then
        if ht : 2 * x * (n + 1 : ℝ) ^ (-(1 / 3 : ℝ)) <
          rescaledMelonTime ⟨n + 1, by omega⟩ (z k) then
          brownianMelonCenteredPrefixLaw n ((k : ℕ) - 1) hk x (z k) hx ht
        else default else default : ProbabilityMeasure ℝ) : Measure ℝ)
          {v | a ≤ |v - b|}) atTop := by
      apply Filter.limsup_le_limsup
      · exact Filter.Eventually.of_forall
          (fun n => measure_mono (fun v h => show a ≤ |v - b| from le_of_lt h))
      · exact Filter.isCoboundedUnder_le_of_le _ (fun _ => bot_le)
      · exact ⟨⊤, Filter.Eventually.of_forall (fun _ => le_top)⟩
    _ ≤ _ := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto
      (brownian_melon_centered_prefix_tendsto P Q hQ hP hrect x hx z k) hclosed

/-- DOV `P:longbound`: conditional on summable two-sided deviations of the
same actual Airy passage marginals, the limsup probabilities of the physical
centered Brownian prefix deviations are summable. The fixed-rank limits are
those of `brownian_melon_centered_prefix_tendsto`, and `N = n + 1`, rank
`k - 1`, centering `2*x*z k`, and the actual clock guards are retained. -/
theorem brownian_melon_prefix_limsup_summable
    (P : ProbabilityMeasure (ℕ → C(ℝ, ℝ)))
    (Q : ℕ → ProbabilityMeasure (ℕ → C(ℝ, ℝ)))
    (hQ : ∀ n, (Q n).toMeasure =
      (rescaledBrownianMelonLaw ⟨n + 1, Nat.succ_pos n⟩).toMeasure.map
        (fun f i => if h : i < n + 1 then f ⟨i, h⟩ else 0))
    (hP : Tendsto Q atTop (𝓝 P))
    (hrect : ∀ (d r N : ℕ) (y : Fin d → ℝ) (_hy : StrictMono y)
      (rank : Fin d → Fin r → ℕ) (hN : ∀ i j, rank i j < N + 1),
      Tendsto (orderedRectangleLaw y rank hN) atTop
        (𝓝 (P.map (fun f (i : Fin (d * r)) =>
          f (rank (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2)
            (y (finProdFinEquiv.symm i).1)))))
    (x : ℝ) (hx : 0 < x) (z : ℕ+ → ℝ) (d : ℕ)
    (hAiry : ∀ δ : ℝ, 0 < δ →
      Summable (fun k : ℕ+ =>
        (Measure.real (((P.map (fun f => lastPassage (k := (k : ℕ) - 1)
          (fun i => f i.rev.val) ⟨(0, x), hx.le⟩) : ProbabilityMeasure ℝ) : Measure ℝ)
          ) {v | δ * (k : ℝ) ^ ((3 : ℝ) / 7) *
            (Real.log (k : ℝ)) ^ (d : ℝ) <
              |v - 2 * Real.sqrt (2 * (k : ℝ) * x)|}))) :
    ∀ ε : ℝ, 0 < ε →
      Summable (fun k : ℕ+ =>
        limsup (fun n => Measure.real ((if hk : (k : ℕ) - 1 ≤ n then
          if ht : 2 * x * (n + 1 : ℝ) ^ (-(1 / 3 : ℝ)) <
            rescaledMelonTime ⟨n + 1, by omega⟩ (z k) then
            brownianMelonCenteredPrefixLaw n ((k : ℕ) - 1) hk x (z k) hx ht
          else default else default : ProbabilityMeasure ℝ) : Measure ℝ)
            {v | ε * Real.sqrt (k : ℝ) <
              |v - 2 * Real.sqrt (2 * (k : ℝ) * x)|}) atTop) := by
  intro ε hε
  -- The logarithmic power grows more slowly than k^(1/14).
  have hlog := isLittleO_log_rpow_rpow_atTop (d : ℝ)
    (show (0 : ℝ) < 1 / 14 by norm_num)
  have hbound := hlog.bound (show (0 : ℝ) < ε / 2 by linarith)
  have hcast : Tendsto (fun k : ℕ+ => (k : ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).comp tendsto_PNat_val_atTop_atTop
  have hboundNat := hcast.eventually hbound
  have hsmall : ∀ᶠ k : ℕ+ in atTop,
      (k : ℝ) ^ ((3 : ℝ) / 7) * (Real.log (k : ℝ)) ^ (d : ℝ) <
        ε * Real.sqrt (k : ℝ) := by
    filter_upwards [hboundNat] with k hn
    have hk1 : 1 ≤ (k : ℝ) := by exact_mod_cast k.property
    have hlog : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg hk1
    have hk0 : 0 ≤ (k : ℝ) := by positivity
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hlog _),
      Real.norm_of_nonneg (Real.rpow_nonneg hk0 _)] at hn
    have hpow : (k : ℝ) ^ ((3 : ℝ) / 7) * (k : ℝ) ^ (1 / 14 : ℝ) =
        Real.sqrt (k : ℝ) := by
      rw [← Real.rpow_add (by positivity : 0 < (k : ℝ))]
      norm_num
      rw [Real.sqrt_eq_rpow]
    calc
      (k : ℝ) ^ ((3 : ℝ) / 7) * (Real.log (k : ℝ)) ^ (d : ℝ)
          ≤ (k : ℝ) ^ ((3 : ℝ) / 7) * ((ε / 2) * (k : ℝ) ^ (1 / 14 : ℝ)) := by
            exact mul_le_mul_of_nonneg_left hn (Real.rpow_nonneg hk0 _)
      _ = (ε / 2) * Real.sqrt (k : ℝ) := by rw [← hpow]; ring
      _ < ε * Real.sqrt (k : ℝ) := by
            exact mul_lt_mul_of_pos_right (by linarith) (Real.sqrt_pos.2 (by positivity))
  -- The closed limiting tail is eventually inside the fixed-tolerance Airy tail.
  have hcompare : ∀ᶠ k : ℕ+ in atTop,
      (((P.map (fun f => lastPassage (k := (k : ℕ) - 1)
        (fun i => f i.rev.val) ⟨(0, x), hx.le⟩) : ProbabilityMeasure ℝ) : Measure ℝ)
          {v | ε * Real.sqrt (k : ℝ) ≤
            |v - 2 * Real.sqrt (2 * (k : ℝ) * x)|}) ≤
      (((P.map (fun f => lastPassage (k := (k : ℕ) - 1)
        (fun i => f i.rev.val) ⟨(0, x), hx.le⟩) : ProbabilityMeasure ℝ) : Measure ℝ)
          {v | (1 : ℝ) * (k : ℝ) ^ ((3 : ℝ) / 7) *
            (Real.log (k : ℝ)) ^ (d : ℝ) <
              |v - 2 * Real.sqrt (2 * (k : ℝ) * x)|}) := by
    filter_upwards [hsmall] with k hk
    apply measure_mono
    intro v hv
    dsimp at hv ⊢
    nlinarith
  -- Compare the limsup through closed-set Portmanteau, then sum by domination.
  refine (hAiry 1 one_pos).of_norm_bounded_eventually
    (g := fun k : ℕ+ => Measure.real (((P.map (fun f => lastPassage (k := (k : ℕ) - 1)
      (fun i => f i.rev.val) ⟨(0, x), hx.le⟩) : ProbabilityMeasure ℝ) : Measure ℝ)
        ) {v | (1 : ℝ) * (k : ℝ) ^ ((3 : ℝ) / 7) *
          (Real.log (k : ℝ)) ^ (d : ℝ) <
            |v - 2 * Real.sqrt (2 * (k : ℝ) * x)|}) ?_
  have hcof : (Filter.cofinite : Filter ℕ+) ≤ atTop := by
    refine atTop_basis.ge_iff.2 fun a _ => ?_
    rw [Filter.mem_cofinite]
    exact ((Set.finite_lt_nat (a : ℕ)).preimage PNat.coe_injective.injOn).subset
      (by intro b hb; simpa using hb)
  have hcompare' := hcof hcompare
  filter_upwards [hcompare'] with k hk
  unfold Measure.real
  rw [ENNReal.limsup_toReal_eq (b := 1) (by simp)
    (Filter.Eventually.of_forall (fun _ => prob_le_one))]
  rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  exact (brownian_melon_prefix_limsup_le_closed P Q hQ hP hrect x hx z k
    (ε * Real.sqrt (k : ℝ)) (2 * Real.sqrt (2 * (k : ℝ) * x))).trans hk

end PathLaws.DL
