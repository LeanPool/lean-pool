/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AirySheetBrownianJointReadout
public import LeanPool.KPZDirectedLandscape.PathLaws.Measure.WeakMarginalBorelCantelli
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution

/-! # Brownian melon jump limit -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ENNReal

namespace PathLaws.DL

noncomputable section

local macro "realJump(" n:term ", " B:term ", " j:term ", " x:term ", " y:term ", " hx:term ")" :
  term =>
  `(if hj : $j < $n then
      if hg : airySheetPhysicalStart ⟨$n + 1, Nat.succ_pos $n⟩ $x ≤
        rescaledMelonTime ⟨$n + 1, Nat.succ_pos $n⟩ $y then
        sheetMelonJumpAt (sheetBrownianMelon $n $B)
          ⟨(airySheetPhysicalStart ⟨$n + 1, Nat.succ_pos $n⟩ $x,
            rescaledMelonTime ⟨$n + 1, Nat.succ_pos $n⟩ $y), hg⟩
          (by
            have h : 0 < $x := $hx
            unfold airySheetPhysicalStart
            positivity) ⟨$j, hj⟩
      else 0
    else 0)

private theorem measurable_realJump (n j : ℕ) (x : ℝ) (hx : 0 < x) (y : ℝ) :
    Measurable (fun B : SheetBrownianEnvironment => realJump(n, B, j, x, y, hx)) := by
  -- The guards are deterministic, and the actual melon map is continuous.
  split_ifs
  · have hstart : 0 ≤ airySheetPhysicalStart ⟨n + 1, Nat.succ_pos n⟩ x := by
      unfold airySheetPhysicalStart
      positivity
    exact (measurable_sheetMelonJumpAt _ hstart _).comp
      (continuous_sheetBrownianMelon n).measurable
  · exact measurable_const
  · exact measurable_const

private theorem limsup_subsequence_sum (p : ℕ → ℕ → ℝ≥0∞) (d : ℕ → ℕ)
    (hd : Tendsto d atTop atTop)
    (h : (∑' j, limsup (fun n => p n j) atTop) ≠ ∞) :
    (∑' j, limsup (fun n => p (d n) j) atTop) ≠ ∞ := by
  -- A cofinal change of index cannot increase any limsup.
  apply ne_top_of_le_ne_top h
  apply tsum_le_tsum
  intro j
  exact hd.limsup_comp_le_limsup (u := fun n => p n j)
    (Filter.isCoboundedUnder_le_of_le _ (fun _ => bot_le))
    ⟨⊤, Filter.Eventually.of_forall (fun _ => le_top)⟩

variable (β : ProbabilityMeasure SheetBrownianEnvironment)
variable (hB : ∀ j : ℤ, IsTwoSidedBrownianReal (fun B : SheetBrownianEnvironment => B j)
  β.toMeasure)
variable (hind : iIndepFun (fun j (B : SheetBrownianEnvironment) => B j) β.toMeasure)

include hB hind in
/-- DOV `E:kinfty` and `E:asym-Z`, conditional on
`brownian_melon_jump_pointwise_summable` from DL-PROVE-DOV-MELON-JUMP-POINTWISE. -/
theorem ae_melon_jump_limit_asymptotic_of_deps
    (h_brownian_melon_jump_pointwise_summable :
      ∀ (β : ProbabilityMeasure SheetBrownianEnvironment)
        (_ : ∀ j : ℤ, IsTwoSidedBrownianReal (fun B : SheetBrownianEnvironment => B j) β.toMeasure)
        (_ : iIndepFun (fun j (B : SheetBrownianEnvironment) => B j) β.toMeasure)
        (x : ℝ) (hx : 0 < x) (y : ℝ) (ε : ℝ), 0 < ε →
      (∑' j : ℕ, Filter.limsup (fun n : ℕ =>
        β.toMeasure {B | ε * Real.sqrt (j + 1) <
          |realJump(n, B, j, x, y, hx) + Real.sqrt ((j + 1) / (2 * x))|}) atTop) ≠ ∞)
    {Ω : Type*} [MeasurableSpace Ω] (μ : ProbabilityMeasure Ω)
    (x : ℝ) (hx : 0 < x) (y : ℝ) (d : ℕ → ℕ) (hd : Tendsto d atTop atTop)
    (U : ℕ → ℕ → Ω → ℝ) (hUm : ∀ n j, Measurable (U n j))
    (hU : ∀ n j, μ.map (U n j) = β.map (fun B => realJump(d n, B, j, x, y, hx)))
    (Z : ℕ → Ω → ℝ) (hZm : ∀ j, Measurable (Z j))
    (hZ : ∀ j, ∀ᵐ ω ∂μ.toMeasure, Tendsto (fun n => U n j ω) atTop (𝓝 (Z j ω))) :
    ∀ᵐ ω ∂μ.toMeasure,
      Tendsto (fun j : ℕ => Z j ω / Real.sqrt (j + 1)) atTop
        (𝓝 (-1 / Real.sqrt (2 * x))) ∧
      Tendsto (fun j : ℕ => Z j ω) atTop atBot := by
  -- Center each rank at its predicted location and scale by its positive square root.
  let c (j : ℕ) : ℝ := Real.sqrt ((j + 1) / (2 * x))
  let s (j : ℕ) : ℝ := Real.sqrt (j + 1)
  let f (j : ℕ) (z : ℝ) := (z + c j) / s j
  have hs (j : ℕ) : 0 < s j := by dsimp [s]; positivity
  have hfm (j : ℕ) : Continuous (f j) := by fun_prop
  let X (j : ℕ) (ω : Ω) := f j (Z j ω)
  let Q (n j : ℕ) := μ.map (fun ω => f j (U n j ω))
  have hXm (j : ℕ) : Measurable (X j) := (hfm j).measurable.comp (hZm j)
  -- Almost-sure coordinate convergence gives weak convergence after continuous scaling.
  have hweak (j : ℕ) : Tendsto (fun n => Q n j) atTop (𝓝 (μ.map (X j))) := by
    have h := tendstoInDistribution_of_ae_tendsto
      (fun n => ((hfm j).measurable.comp (hUm n j)).aemeasurable)
      (hXm j).aemeasurable
      ((hZ j).mono fun ω hω => (hfm j).continuousAt.tendsto.comp hω)
    exact h.tendsto
  -- Transfer actual marginal tail probabilities and restrict the limsup to the subsequence.
  have hsum (ε : ℝ) (hε : 0 < ε) :
      (∑' j, limsup (fun n => (Q n j : Measure ℝ) {z | ε < |z|}) atTop) ≠ ∞ := by
    have hbase := h_brownian_melon_jump_pointwise_summable β hB hind x hx y ε hε
    have hsub := limsup_subsequence_sum
      (fun n j => β.toMeasure {B | ε * s j < |realJump(n, B, j, x, y, hx) + c j|}) d hd hbase
    convert hsub using 1
    congr 1
    funext j
    congr 1
    funext n
    have hset : MeasurableSet {z : ℝ | ε < |f j z|} :=
      (isOpen_lt continuous_const ((hfm j).abs)).measurableSet
    have hm := congrArg (fun P : ProbabilityMeasure ℝ =>
      (P : Measure ℝ) {z | ε < |f j z|}) (hU n j)
    rw [ProbabilityMeasure.map_apply' _ (hUm n j).aemeasurable hset,
      ProbabilityMeasure.map_apply' _ (measurable_realJump (d n) j x hx y).aemeasurable hset] at hm
    dsimp only [Q]
    have hmap := ProbabilityMeasure.map_apply' μ ((hfm j).measurable.comp (hUm n j)).aemeasurable
      (isOpen_lt (continuous_const : Continuous (fun _ : ℝ => ε)) continuous_abs).measurableSet
    change (μ.map (f j ∘ U n j) : Measure ℝ) {z | ε < |z|} = _
    rw [hmap]
    convert hm using 1
    all_goals congr 1
    ext z
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, f, abs_div, abs_of_pos (hs j),
      lt_div_iff₀ (hs j)]
  -- Borel–Cantelli yields decay of the centered limit coordinates.
  have hz := ae_tendsto_zero_of_weak_marginals_summable_limsup μ X hXm Q hweak hsum
  filter_upwards [hz] with ω hω
  -- Simplify the deterministic centering and recover the normalized limit.
  have hratio (j : ℕ) : c j / s j = 1 / Real.sqrt (2 * x) := by
    dsimp [c, s]
    rw [Real.sqrt_div (by positivity)]
    field_simp [ne_of_gt (hs j), ne_of_gt (Real.sqrt_pos.2 (by positivity : 0 < 2 * x))]
  have hnorm : Tendsto (fun j => Z j ω / s j) atTop (𝓝 (-1 / Real.sqrt (2 * x))) := by
    have h := hω.sub (tendsto_const_nhds (x := 1 / Real.sqrt (2 * x)))
    convert h using 1
    · funext j
      dsimp [X, f] at *
      rw [add_div, hratio]
      ring
    · simp only [zero_sub, neg_div]
  refine ⟨hnorm, ?_⟩
  -- A negative normalized limit times a diverging square root tends to minus infinity.
  have hneg : -1 / Real.sqrt (2 * x) < 0 := div_neg_of_neg_of_pos (by norm_num) (Real.sqrt_pos.2 (by
    positivity))
  have hevent : ∀ᶠ j in atTop, Z j ω / s j ≤ (-1 / Real.sqrt (2 * x)) / 2 :=
    (eventually_le_nhds (by linarith : -1 / Real.sqrt (2 * x) <
      (-1 / Real.sqrt (2 * x)) / 2)).filter_mono hnorm
  have hsinf : Tendsto s atTop atTop := by
    dsimp [s]
    exact Real.tendsto_sqrt_atTop.comp (tendsto_atTop_add_const_right atTop 1
      tendsto_natCast_atTop_atTop)
  have hbound : Tendsto (fun j => ((-1 / Real.sqrt (2 * x)) / 2) * s j) atTop atBot :=
    hsinf.const_mul_atTop_of_neg (by linarith)
  apply tendsto_atBot_mono' atTop _ hbound
  filter_upwards [hevent] with j hj
  exact (div_le_iff₀ (hs j)).mp hj


include hB hind in
/-- DOV `E:asym-Z` simultaneously at rational pairs, conditional on
`brownian_melon_jump_pointwise_summable` from DL-PROVE-DOV-MELON-JUMP-POINTWISE. -/
theorem ae_sheet_melon_jump_limit_asymptotic_of_deps
    (h_brownian_melon_jump_pointwise_summable :
      ∀ (β : ProbabilityMeasure SheetBrownianEnvironment)
        (_ : ∀ j : ℤ, IsTwoSidedBrownianReal (fun B : SheetBrownianEnvironment => B j) β.toMeasure)
        (_ : iIndepFun (fun j (B : SheetBrownianEnvironment) => B j) β.toMeasure)
        (x : ℝ) (hx : 0 < x) (y : ℝ) (ε : ℝ), 0 < ε →
      (∑' j : ℕ, Filter.limsup (fun n : ℕ =>
        β.toMeasure {B | ε * Real.sqrt (j + 1) <
          |realJump(n, B, j, x, y, hx) + Real.sqrt ((j + 1) / (2 * x))|}) atTop) ≠ ∞)
    (d : ℕ → ℕ) (hd : Tendsto d atTop atTop)
    (Γ : ProbabilityMeasure ((ℕ → SheetJointSpace) × (ℕ → SheetBrownianEnvironment)))
    (hβ : ∀ n, Γ.map (fun u => u.2 n) = β)
    (hΓ : ∀ᵐ u ∂Γ.toMeasure,
      (∀ n, sheetBrownianJointReadout (d n) (u.2 n) = u.1 (n + 1)) ∧
      Tendsto (fun n => u.1 (n + 1)) atTop (𝓝 (u.1 0))) :
    ∀ᵐ u ∂Γ.toMeasure, ∀ (x : {x : ℚ // 0 < x}) (y : ℚ),
      Tendsto (fun j : ℕ => (u.1 0).2.2.1 (j, x, y) / Real.sqrt (j + 1)) atTop
        (𝓝 (-1 / Real.sqrt (2 * (x.val : ℝ)))) := by
  -- Countability allows one event for every rational pair.
  apply ae_all_iff.mpr
  intro x
  apply ae_all_iff.mpr
  intro y
  have hx : (0 : ℝ) < x.val := by exact_mod_cast x.property
  let e (j : ℕ) (q : SheetJointSpace) := q.2.2.1 (j, x, y)
  have he (j : ℕ) : Continuous (e j) := by
    exact (continuous_apply (j, x, y)).comp (continuous_fst.comp (continuous_snd.comp
      continuous_snd))
  let U (n j : ℕ) (u : (ℕ → SheetJointSpace) × (ℕ → SheetBrownianEnvironment)) :=
    e j (u.1 (n + 1))
  let Z (j : ℕ) (u : (ℕ → SheetJointSpace) × (ℕ → SheetBrownianEnvironment)) := e j (u.1 0)
  have hUm (n j : ℕ) : Measurable (U n j) :=
    (he j).measurable.comp ((measurable_pi_apply (n + 1)).comp measurable_fst)
  have hZm (j : ℕ) : Measurable (Z j) :=
    (he j).measurable.comp ((measurable_pi_apply 0).comp measurable_fst)
  -- Project joint convergence onto each fixed jump coordinate.
  have hZ (j : ℕ) : ∀ᵐ u ∂Γ.toMeasure, Tendsto (fun n => U n j u) atTop (𝓝 (Z j u)) := by
    filter_upwards [hΓ] with u hu
    exact (he j).continuousAt.tendsto.comp hu.2
  -- The lifted environment law and readout identity give the literal marginal law.
  have hU (n j : ℕ) : Γ.map (U n j) =
      β.map (fun B => realJump(d n, B, j, (x.val : ℝ), (y : ℝ), hx)) := by
    apply ProbabilityMeasure.toMeasure_injective
    rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map]
    have hread : (fun B : SheetBrownianEnvironment =>
        e j (sheetBrownianJointReadout (d n) B)) =
        (fun B => realJump(d n, B, j, (x.val : ℝ), (y : ℝ), hx)) := by
      funext B
      simp only [e, sheetBrownianJointReadout, sheetMelonJumpReadout]
    rw [← hread]
    have hen : Measurable (fun u : (ℕ → SheetJointSpace) × (ℕ → SheetBrownianEnvironment) => u.2 n)
      :=
      (measurable_pi_apply n).comp measurable_snd
    have hβ' := congrArg ProbabilityMeasure.toMeasure (hβ n)
    rw [ProbabilityMeasure.toMeasure_map] at hβ'
    rw [← hβ']
    change Measure.map (U n j) Γ.toMeasure = Measure.map ((e j ∘ sheetBrownianJointReadout (d n)))
      (Measure.map (fun u => u.2 n) Γ.toMeasure)
    rw [Measure.map_map ((he j).measurable.comp (measurable_sheetBrownianJointReadout (d n))) hen]
    apply Measure.map_congr
    filter_upwards [hΓ] with u hu
    exact congrArg (e j) (hu.1 n).symm
  -- Apply the fixed-pair result on the same probability space.
  have hresult := ae_melon_jump_limit_asymptotic_of_deps β hB hind
    h_brownian_melon_jump_pointwise_summable Γ (x.val : ℝ) hx (y : ℝ) d hd U hUm hU Z hZm hZ
  exact hresult.mono (fun _ h => h.1)

end
end PathLaws.DL
