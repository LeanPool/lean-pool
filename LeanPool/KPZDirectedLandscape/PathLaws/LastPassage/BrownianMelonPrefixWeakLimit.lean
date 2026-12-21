/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.CHActualAiryPathLimit
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AiryRowProfileTimeSymmetries
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.MelonJumpSeam

import LeanPool.KPZDirectedLandscape.PathLaws.Brownian.IndependentCoordinates

/-! # Brownian melon prefix weak limit -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped NNReal Topology

namespace PathLaws.DL

/-- The top-row projection of the actual rectangular limit has the reflection
and translation symmetries of `airy_rowProfiles_time_symmetries_of_ordered_grid_limits`. -/
theorem actual_top_rows_time_symmetries
    (P : ProbabilityMeasure (ℕ → C(ℝ, ℝ))) (k : ℕ)
    (hrect : ∀ (d r N : ℕ) (y : Fin d → ℝ) (_hy : StrictMono y)
      (rank : Fin d → Fin r → ℕ) (hN : ∀ i j, rank i j < N + 1),
      Tendsto (orderedRectangleLaw y rank hN) atTop
        (𝓝 (P.map (fun f (i : Fin (d * r)) =>
          f (rank (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2)
            (y (finProdFinEquiv.symm i).1))))) :
    let S : ProbabilityMeasure (RowProfiles k) := P.map (fun f i => f i.val)
    (Measure.map (fun f : RowProfiles k => fun i =>
      (f i).comp ⟨fun t => -t, continuous_neg⟩) S.toMeasure = S.toMeasure) ∧
    ∀ z : ℝ, Measure.map (fun f : RowProfiles k => fun i =>
      (f i).comp ⟨fun t => t - z, continuous_id.sub continuous_const⟩ +
        ⟨fun t => -2 * z * t + z ^ 2, by fun_prop⟩) S.toMeasure = S.toMeasure := by
  intro S
  apply airy_rowProfiles_time_symmetries_of_ordered_grid_limits S
  intro d y hy
  have h := hrect d (k + 1) k y hy (fun _ j => j.val) (fun _ j => j.isLt)
  convert h using 1
  congr 1
  apply ProbabilityMeasure.toMeasure_injective
  dsimp only [S]
  simp only [ProbabilityMeasure.toMeasure_map]
  rw [Measure.map_map]
  · rfl
  · exact Measurable.of_eval fun a => (ContinuousMap.measurable_eval _).comp (measurable_pi_apply _)
  · exact Measurable.of_eval fun i => measurable_pi_apply i.val

/-- The physical prefix clock is eventually strict, by
`rescaledMelonTime_eventually_pos_at` at the shifted spatial point. -/
theorem brownian_melon_prefix_clock_eventually (x z : ℝ) :
    ∀ᶠ n : ℕ in atTop,
      2 * x * (n + 1 : ℝ) ^ (-(1 / 3 : ℝ)) <
        rescaledMelonTime ⟨n + 1, by omega⟩ z := by
  filter_upwards [rescaledMelonTime_eventually_pos_at (z - x)] with n hn
  dsimp [rescaledMelonTime] at hn ⊢
  push_cast at hn ⊢
  nlinarith

/-- One size shift supplies both the rank bound and the strict physical clock,
using `brownian_melon_prefix_clock_eventually` (DOV `P:longbound`). -/
theorem brownian_melon_prefix_shift (k : ℕ) (x z : ℝ) :
    ∃ N₀ : ℕ, ∀ m : ℕ, k ≤ m + N₀ ∧
      2 * x * (m + N₀ + 1 : ℝ) ^ (-(1 / 3 : ℝ)) <
        rescaledMelonTime ⟨m + N₀ + 1, by omega⟩ z := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp (brownian_melon_prefix_clock_eventually x z)
  refine ⟨N + k, fun m => ⟨by omega, ?_⟩⟩
  simpa only [Nat.cast_add] using hN (m + (N + k)) (by omega)

open BrownianBridgeGibbs

/-- The guarded physical prefix from DOV `P:longbound`, with `N = n + 1` and paper rank `j + 1`. -/
noncomputable def brownianMelonPhysicalPrefix (n j : ℕ) (hj : j ≤ n) (x z : ℝ)
    (_hx : 0 < x)
    (ht : 2 * x * (n + 1 : ℝ) ^ (-(1 / 3 : ℝ)) <
      rescaledMelonTime ⟨n + 1, by omega⟩ z)
    (f : Fin (n + 1) → NonnegativePath) : ℝ :=
  rescaledMelonScale ⟨n + 1, by omega⟩ *
    (lastPassage (k := n - j) (fun i =>
      (f (⟨i.val, by omega⟩ : Fin (n + 1)).rev).comp
        ⟨Real.toNNReal, continuous_real_toNNReal⟩)
      ⟨(2 * x * (n + 1 : ℝ) ^ (-(1 / 3 : ℝ)),
        rescaledMelonTime ⟨n + 1, by omega⟩ z), ht.le⟩ -
      f ⟨j, by omega⟩ (rescaledMelonTime ⟨n + 1, by omega⟩ z).toNNReal) +
    2 * x * (n + 1 : ℝ) ^ (1 / 3 : ℝ)

private theorem continuous_brownianMelonPhysicalPrefix (n j : ℕ) (hj : j ≤ n) (x z : ℝ) (hx : 0 < x)
    (ht : 2 * x * (n + 1 : ℝ) ^ (-(1 / 3 : ℝ)) <
      rescaledMelonTime ⟨n + 1, by omega⟩ z) :
    Continuous (brownianMelonPhysicalPrefix n j hj x z hx ht) := by
  -- Select the bottom-to-rank rows and evaluate the terminal row at the fixed seam.
  unfold brownianMelonPhysicalPrefix
  exact (continuous_const.mul ((continuous_lastPassage.comp
    ((continuous_pi fun (i : Fin (n - j + 1)) => (ContinuousMap.continuous_precomp _).comp
      (continuous_apply (⟨i.val, by omega⟩ : Fin (n + 1)).rev)).prodMk
        continuous_const)).sub
    ((continuous_eval_const (rescaledMelonTime ⟨n + 1, by omega⟩ z).toNNReal).comp
      (continuous_apply (⟨j, by omega⟩ : Fin (n + 1)))))).add
      continuous_const

/-- The law of the physical prefix in DOV `P:longbound`, centered as in
`E:Lknlim`, at a valid rank and strict physical clock. -/
noncomputable def brownianMelonCenteredPrefixLaw (n j : ℕ) (hj : j ≤ n) (x z : ℝ) (hx : 0 < x)
    (ht : 2 * x * (n + 1 : ℝ) ^ (-(1 / 3 : ℝ)) <
      rescaledMelonTime ⟨n + 1, by omega⟩ z) : ProbabilityMeasure ℝ :=
  (brownianMelonLaw (n + 1)).map (fun f => brownianMelonPhysicalPrefix n j hj x z hx ht f - 2 * x *
    z)

private theorem hasLaw_restricted_melon {Ω : Type*} [MeasurableSpace Ω]
    (μ : ProbabilityMeasure Ω) (n : ℕ) (B : Fin (n + 1) → Ω → C(ℝ, ℝ))
    (hB : ∀ i, IsTwoSidedBrownianReal (B i) μ.toMeasure)
    (hind : iIndepFun B μ.toMeasure) :
    let M := fun ω => pitmanCanonicalAction (fun i =>
      (B i ω).comp ⟨((↑) : ℝ≥0 → ℝ), continuous_subtype_val⟩)
    HasLaw M (brownianMelonLaw (n + 1)).toMeasure μ.toMeasure ∧
    HasLaw (fun ω i => rescaledBrownianMelonRow ⟨n + 1, by omega⟩ (M ω i))
      (rescaledBrownianMelonLaw ⟨n + 1, by omega⟩).toMeasure μ.toMeasure := by
  intro M
  let X := fun i ω => forwardIncrementHalfPath 0 (B i ω)
  -- The forward increments have the standard Wiener law on the half line.
  have hX (i : Fin (n + 1)) :
      HasLaw (X i) (standardWienerPathLaw : Measure NonnegativePath) μ.toMeasure := by
    have hb := (isBrownianReal_increment_half_families hB 0).1 i
    have hm : AEMeasurable (X i) μ.toMeasure :=
      brownian_continuousPath_aemeasurable μ.toMeasure _ hb
    let W : ProbabilityMeasure NonnegativePath := ⟨μ.toMeasure.map (X i),
      (Measure.isProbabilityMeasure_map_iff hm).2 inferInstance⟩
    have hW : W = standardWienerPathLaw := Provider.brownian_coordinate_law_eq W _
      (brownian_continuousPath_map μ.toMeasure _ hb) standardWienerPathLaw_isBrownian
    exact ⟨hm, congrArg ProbabilityMeasure.toMeasure hW⟩
  have hi : iIndepFun X μ.toMeasure := iIndepFun_forwardIncrementHalfPath hind 0
  -- The zero starting values identify the increments with the literal restriction.
  have hz : ∀ᵐ ω ∂μ.toMeasure, ∀ i, B i ω 0 = 0 :=
    ae_all_iff.mpr fun i => (hB i).aemeasurable_and_zero_provider.2
  have he : (fun ω => pitmanCanonicalAction (fun i => X i ω)) =ᵐ[μ.toMeasure] M := by
    filter_upwards [hz] with ω hω
    apply congrArg pitmanCanonicalAction
    funext i
    ext t
    simp only [X, forwardIncrementHalfPath_apply, zero_add, hω i, sub_zero,
      ContinuousMap.coe_comp, Function.comp_apply]
    rfl
  -- Apply the accepted finite melon laws to the independent Wiener paths.
  refine ⟨(hasLaw_pitmanCanonicalAction μ.toMeasure X hX hi).congr he.symm, ?_⟩
  exact (hasLaw_rescaledBrownianMelon μ.toMeasure ⟨n + 1, by omega⟩ X hX hi).congr
    (he.symm.mono fun _ h => congrArg (fun f i =>
      rescaledBrownianMelonRow ⟨n + 1, by omega⟩ (f i)) h)

private theorem map_restricted_melon_prefix {Ω : Type*} [MeasurableSpace Ω]
    (μ : ProbabilityMeasure Ω) (n j : ℕ) (hj : j ≤ n) (x z : ℝ) (hx : 0 < x)
    (ht : 2 * x * (n + 1 : ℝ) ^ (-(1 / 3 : ℝ)) <
      rescaledMelonTime ⟨n + 1, by omega⟩ z) (M : Ω → Fin (n + 1) → NonnegativePath)
    (hM : HasLaw M (brownianMelonLaw (n + 1)).toMeasure μ.toMeasure) :
    μ.map (fun ω => brownianMelonPhysicalPrefix n j hj x z hx ht (M ω)) =
      (brownianMelonLaw (n + 1)).map (brownianMelonPhysicalPrefix n j hj x z hx ht) := by
  -- The corrected physical prefix is a continuous readout of the unscaled melon.
  apply ProbabilityMeasure.toMeasure_injective
  simp only [ProbabilityMeasure.toMeasure_map]
  exact ((hasLaw_map (continuous_brownianMelonPhysicalPrefix n j hj x z hx
    ht).measurable.aemeasurable).comp
    hM).map_eq

private theorem actual_top_rows_map (Q : ProbabilityMeasure (ℕ → C(ℝ, ℝ)))
    {n j : ℕ} (hj : j ≤ n)
    (hQ : Q.toMeasure = (rescaledBrownianMelonLaw ⟨n + 1, by omega⟩).toMeasure.map
      (fun f i => if h : i < n + 1 then f ⟨i, h⟩ else 0)) :
    Q.map (fun f (i : Fin (j + 1)) => f i.val) =
      (rescaledBrownianMelonLaw ⟨n + 1, by omega⟩).map
        (fun f (i : Fin (j + 1)) => f ⟨i.val, show i.val < n + 1 by omega⟩) := by
  -- Every projected coordinate lies within the actual, unpadded rows.
  let pad : (Fin (n + 1) → C(ℝ, ℝ)) → ℕ → C(ℝ, ℝ) :=
    fun f i => if h : i < n + 1 then f ⟨i, h⟩ else 0
  have hpad : Measurable pad := by
    apply Measurable.of_eval
    intro i
    by_cases hi : i < n + 1
    · simpa only [pad, dite_eq_left hi] using
        (measurable_pi_apply (⟨i, hi⟩ : Fin (n + 1)) :
          Measurable (fun f : Fin (n + 1) → C(ℝ, ℝ) => f ⟨i, hi⟩))
    · simp only [pad, dite_eq_right hi, measurable_const]
  apply ProbabilityMeasure.toMeasure_injective
  simp only [ProbabilityMeasure.toMeasure_map]
  have hπ : Measurable (fun (f : ℕ → C(ℝ, ℝ)) (i : Fin (j + 1)) => f i.val) :=
    Measurable.of_eval fun i => measurable_pi_apply i.val
  rw [hQ]
  change (Measure.map pad _).map _ = _
  refine (Measure.map_map hπ hpad).trans ?_
  apply Measure.map_congr
  apply ae_of_all
  intro f
  funext i
  exact dite_eq_left (show i.val < n + 1 by omega)

private theorem centered_prefix_tendsto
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
    (x z : ℝ) (hx : 0 < x) (j : ℕ) :
    Tendsto (fun n => if hj : j ≤ n then
      if ht : 2 * x * (n + 1 : ℝ) ^ (-(1 / 3 : ℝ)) <
        rescaledMelonTime ⟨n + 1, by omega⟩ z then
        brownianMelonCenteredPrefixLaw n j hj x z hx ht
      else default
      else default) atTop
      (𝓝 (P.map (fun f => lastPassage (k := j) (fun i => f i.rev.val) ⟨(0, x), hx.le⟩))) := by
  -- A single cofinal size shift makes the rank and physical window valid for every index.
  obtain ⟨N₀, hvalid⟩ := brownian_melon_prefix_shift j x z
  let n := fun m : ℕ => m + N₀
  have hj (m : ℕ) : j ≤ n m := (hvalid m).1
  have ht (m : ℕ) : 2 * x * (n m + 1 : ℝ) ^ (-(1 / 3 : ℝ)) <
      rescaledMelonTime ⟨n m + 1, by omega⟩ z := by
    simpa only [n, Nat.cast_add] using (hvalid m).2
  have hn : Tendsto n atTop atTop := tendsto_add_atTop_nat N₀
  -- Realize every finite input on the same countable product of two-sided Wiener paths.
  obtain ⟨ν, hν, hνind, hνB⟩ := exists_independent_two_sided_brownian_coordinates_aux
  let μ : ProbabilityMeasure (ℕ → C(ℝ, ℝ)) := ⟨ν, hν⟩
  let B (m : ℕ) (i : Fin (n m + 1)) (ω : ℕ → C(ℝ, ℝ)) := ω i.val
  have hB (m : ℕ) (i : Fin (n m + 1)) : IsTwoSidedBrownianReal (B m i) μ.toMeasure :=
    hνB i.val
  have hind (m : ℕ) : iIndepFun (B m) μ.toMeasure :=
    hνind.precomp (Fin.val_injective : Function.Injective (Fin.val : Fin (n m + 1) → ℕ))
  let M := fun m (ω : ℕ → C(ℝ, ℝ)) => pitmanCanonicalAction (fun i =>
    (B m i ω).comp ⟨((↑) : ℝ≥0 → ℝ), continuous_subtype_val⟩)
  let F := fun m ω i => rescaledBrownianMelonRow ⟨n m + 1, by omega⟩ (M m ω i)
  have hM (m : ℕ) : HasLaw (M m) (brownianMelonLaw (n m + 1)).toMeasure μ.toMeasure :=
    (hasLaw_restricted_melon μ (n m) (B m) (hB m) (hind m)).1
  have hF (m : ℕ) : HasLaw (F m) (rescaledBrownianMelonLaw ⟨n m + 1, by omega⟩).toMeasure
      μ.toMeasure := (hasLaw_restricted_melon μ (n m) (B m) (hB m) (hind m)).2
  -- Project the shifted actual padded laws continuously onto the top rows.
  let π : (ℕ → C(ℝ, ℝ)) → RowProfiles j := fun f i => f i.val
  have hπ : Continuous π := continuous_pi fun i => continuous_apply i.val
  let S := P.map π
  have hproj : Tendsto (fun m => (Q (n m)).map π) atTop (𝓝 S) :=
    ((ProbabilityMeasure.continuous_map hπ).tendsto P).comp (hP.comp hn)
  let rows : ℕ → (ℕ → C(ℝ, ℝ)) → RowProfiles j :=
    fun m ω i => F m ω ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.succ_le_succ (hj m))⟩
  have hrowsLaw (m : ℕ) : (Q (n m)).map π = μ.map (rows m) := by
    rw [actual_top_rows_map (Q (n m)) (hj m) (hQ (n m))]
    apply ProbabilityMeasure.toMeasure_injective
    simp only [ProbabilityMeasure.toMeasure_map]
    exact ((hasLaw_map (Measurable.of_eval fun i =>
      measurable_pi_apply (⟨i.val, Nat.lt_of_lt_of_le i.isLt
        (Nat.succ_le_succ (hj m))⟩ : Fin (n m + 1))).aemeasurable).comp (hF m)).map_eq.symm
  have hrows : Tendsto (fun m => μ.map (rows m)) atTop (𝓝 S) :=
    hproj.congr hrowsLaw
  -- The same rectangular projections identify reflection and parabolic translation.
  obtain ⟨hreflect, htranslate⟩ := actual_top_rows_time_symmetries P j hrect
  let G : RowProfiles j → ℝ := fun f => lastPassage (fun i => f i.rev) ⟨(0, x), hx.le⟩
  let L : ℕ → ProbabilityMeasure ℝ := fun m =>
    (brownianMelonLaw (n m + 1)).map (brownianMelonPhysicalPrefix (n m) j (hj m) x z hx (ht m))
  -- DOV E:FnzkW and E:Azkx2 give the limit of the actual physical prefix before centering.
  have hraw := rescaledBrownian_centered_forward_readout_tendsto
    (fun _ => μ) j n hj B hB hind x z hx ht S hreflect (htranslate z) hrows
  change Tendsto (fun m => μ.map (fun ω =>
    brownianMelonPhysicalPrefix (n m) j (hj m) x z hx (ht m) (M m ω))) atTop
    (𝓝 (S.map (fun f => G f + 2 * z * x))) at hraw
  have hL : Tendsto L atTop (𝓝 (S.map (fun f => G f + 2 * z * x))) :=
    hraw.congr fun m => map_restricted_melon_prefix μ (n m) j (hj m) x z hx (ht m) (M m) (hM m)
  -- Subtract the parabolic translation term from both probability laws.
  let c : ℝ → ℝ := fun u => u - 2 * x * z
  have hc : Continuous c := continuous_id.sub continuous_const
  have hG : Continuous G := continuous_lastPassage.comp
    ((continuous_pi fun i => continuous_apply i.rev).prodMk continuous_const)
  have hcL := ((ProbabilityMeasure.continuous_map hc).tendsto
    (S.map (fun f => G f + 2 * z * x))).comp hL
  have htarget : (S.map (fun f => G f + 2 * z * x)).map c =
      P.map (fun f => G (π f)) := by
    apply ProbabilityMeasure.toMeasure_injective
    simp only [ProbabilityMeasure.toMeasure_map]
    have hg : Measurable (fun f => G f + 2 * z * x) := (hG.add continuous_const).measurable
    rw [Measure.map_map hc.measurable hg]
    have he : c ∘ (fun f => G f + 2 * z * x) = G := by
      funext f
      change G f + 2 * z * x - 2 * x * z = G f
      ring
    rw [he]
    change (P.toMeasure.map π).map G = _
    rw [Measure.map_map hG.measurable hπ.measurable]
    rfl
  rw [htarget] at hcL
  -- Identify the centered finite law and transfer from the shifted tail.
  apply (tendsto_add_atTop_iff_nat N₀).mp
  refine hcL.congr (fun m => ?_)
  rw [dite_eq_left (hj m), dite_eq_left (ht m)]
  apply ProbabilityMeasure.toMeasure_injective
  simp only [Function.comp_apply, L, brownianMelonCenteredPrefixLaw,
    ProbabilityMeasure.toMeasure_map]
  rw [Measure.map_map hc.measurable (continuous_brownianMelonPhysicalPrefix _ _ _ _ _ _
    _).measurable]
  rfl

/-- DOV `L:reverseW` and `E:Lknlim`: the centered physical prefix converges
to passage across the top rows of the same actual padded-melon limit, in
bottom-to-top order. The default laws only fill the finitely many invalid sizes. -/
theorem brownian_melon_centered_prefix_tendsto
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
    (x : ℝ) (hx : 0 < x) (z : ℕ+ → ℝ) (k : ℕ+) :
    Tendsto (fun n => if hk : (k : ℕ) - 1 ≤ n then
      if ht : 2 * x * (n + 1 : ℝ) ^ (-(1 / 3 : ℝ)) <
        rescaledMelonTime ⟨n + 1, by omega⟩ (z k) then
        brownianMelonCenteredPrefixLaw n ((k : ℕ) - 1) hk x (z k) hx ht
      else default
      else default) atTop
      (𝓝 (P.map (fun f => lastPassage (k := (k : ℕ) - 1)
        (fun i => f i.rev.val) ⟨(0, x), hx.le⟩))) :=
  centered_prefix_tendsto P Q hQ hP hrect x (z k) hx ((k : ℕ) - 1)

/-- DOV `L:reverseW` for the actual Airy ensemble obtained from
`rescaledMelon_actual_ordered_padded_path_limit`. One witness supplies the
padded law, the ordered rectangular projections and all fixed-rank limits. -/
theorem exists_brownian_melon_centered_prefix_tendsto :
    ∃ (Q : ℕ → ProbabilityMeasure (ℕ → C(ℝ, ℝ))) (P : ProbabilityMeasure (ℕ → C(ℝ, ℝ))),
      (∀ n, (Q n).toMeasure =
        (rescaledBrownianMelonLaw ⟨n + 1, Nat.succ_pos n⟩).toMeasure.map
          (fun f i => if h : i < n + 1 then f ⟨i, h⟩ else 0)) ∧
      Tendsto Q atTop (𝓝 P) ∧
      (∀ᵐ f ∂P.toMeasure, ∀ t : ℝ, StrictAnti (fun i : ℕ => f i t)) ∧
      (∀ (d r N : ℕ) (y : Fin d → ℝ) (_hy : StrictMono y)
        (rank : Fin d → Fin r → ℕ) (hN : ∀ i j, rank i j < N + 1),
        Tendsto (orderedRectangleLaw y rank hN) atTop
          (𝓝 (P.map (fun f (i : Fin (d * r)) =>
            f (rank (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2)
              (y (finProdFinEquiv.symm i).1))))) ∧
      ∀ (x : ℝ) (hx : 0 < x) (z : ℕ+ → ℝ) (k : ℕ+),
        Tendsto (fun n => if hk : (k : ℕ) - 1 ≤ n then
          if ht : 2 * x * (n + 1 : ℝ) ^ (-(1 / 3 : ℝ)) <
            rescaledMelonTime ⟨n + 1, by omega⟩ (z k) then
            brownianMelonCenteredPrefixLaw n ((k : ℕ) - 1) hk x (z k) hx ht
          else default
          else default) atTop
          (𝓝 (P.map (fun f => lastPassage (k := (k : ℕ) - 1)
            (fun i => f i.rev.val) ⟨(0, x), hx.le⟩))) := by
  -- Construct the sequence by padding the actual finite rescaled melon laws by zero.
  let Q (n : ℕ) : ProbabilityMeasure (ℕ → C(ℝ, ℝ)) :=
    (rescaledBrownianMelonLaw ⟨n + 1, Nat.succ_pos n⟩).map
      (fun f i => if h : i < n + 1 then f ⟨i, h⟩ else 0)
  have hQ (n : ℕ) : (Q n).toMeasure =
      (rescaledBrownianMelonLaw ⟨n + 1, Nat.succ_pos n⟩).toMeasure.map
        (fun f i => if h : i < n + 1 then f ⟨i, h⟩ else 0) := rfl
  -- Use the path-limit theorem and retain the same law and projections for every rank.
  obtain ⟨P, hP, horder, hrect⟩ := rescaledMelon_actual_ordered_padded_path_limit Q hQ
  exact ⟨Q, P, hQ, hP, horder, hrect, brownian_melon_centered_prefix_tendsto P Q hQ hP hrect⟩

private theorem lastPassage_eq_of_reindexed_rows {b c : ℕ} (h : b = c)
    (f : RowProfiles b) (g : RowProfiles c)
    (he : ∀ (i : Fin (b + 1)) (j : Fin (c + 1)), i.val = j.val → f i = g j)
    (xy : TimeInterval) : lastPassage f xy = lastPassage g xy := by
  subst c
  exact congrArg (fun a => lastPassage a xy) (funext fun i => he i i rfl)

/-- The physical (F_k^N) of DOV `P:longbound` is the seam prefix
`melonSeamF` of `E:triangle2` at the corrected clocks. -/
theorem brownianMelonPhysicalPrefix_eq_melonSeamF (a j : ℕ) (x z : ℝ) (hx : 0 < x)
    (xy : TimeInterval) (s : Set.Icc xy.val.1 xy.val.2) :
    let n := (a + 1) + j
    ∀ (_hstart : xy.val.1 = 2 * x * (n + 1 : ℝ) ^ (-(1 / 3 : ℝ)))
      (_hseam : s.val = rescaledMelonTime ⟨n + 1, by omega⟩ z)
      (ht : 2 * x * (n + 1 : ℝ) ^ (-(1 / 3 : ℝ)) <
        rescaledMelonTime ⟨n + 1, by omega⟩ z)
      (f : Fin (n + 1) → NonnegativePath),
      brownianMelonPhysicalPrefix n j (by omega) x z hx ht f =
        melonSeamF a j (fun i => (f i.rev).comp ⟨Real.toNNReal, continuous_real_toNNReal⟩)
          xy ⟨(n + 1 : ℝ), by positivity⟩ x s := by
  intro n hstart hseam ht f
  let I : TimeInterval := ⟨(2 * x * (n + 1 : ℝ) ^ (-(1 / 3 : ℝ)),
    rescaledMelonTime ⟨n + 1, by omega⟩ z), ht.le⟩
  let R : RowProfiles n := fun i => (f i.rev).comp ⟨Real.toNNReal, continuous_real_toNNReal⟩
  -- Cutting at the corrected seam uses exactly the physical prefix interval.
  have hI : xy.leftOfSeam s = I := Subtype.ext (Prod.ext hstart hseam)
  -- The retained rows run from the bottom through paper rank j + 1.
  have hpass : lastPassage (k := n - j) (fun i => R ⟨i.val, by omega⟩) I =
      lastPassage (prefixRows (a := a + 1) (b := j) R) I := by
    apply lastPassage_eq_of_reindexed_rows (show n - j = a + 1 by omega)
    intro i l hil
    exact congrArg R (Fin.ext hil)
  have hrow : ((⟨a + 1, by omega⟩ : Fin (n + 1)).rev) = ⟨j, by omega⟩ := by
    apply Fin.ext
    simp only [Fin.val_rev]
    dsimp [n]
    omega
  -- The subtracted height uses that same terminal row at the physical seam.
  unfold brownianMelonPhysicalPrefix melonSeamF
  rw [hI]
  change rescaledMelonScale ⟨n + 1, by omega⟩ *
    (lastPassage (k := n - j) (fun i => R ⟨i.val, by omega⟩) I -
      f ⟨j, by omega⟩ (rescaledMelonTime ⟨n + 1, by omega⟩ z).toNNReal) +
    2 * x * (n + 1 : ℝ) ^ (1 / 3 : ℝ) = _
  rw [hpass]
  unfold R
  simp only [ContinuousMap.coe_comp, Function.comp_apply, ContinuousMap.coe_mk, hrow, hseam]
  change ((↑(n + 1 : ℕ) : ℝ) ^ (1 / 6 : ℝ)) * _ + _ = _
  rw [Nat.cast_succ]

end PathLaws.DL
