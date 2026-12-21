/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.FiniteBackwardFirstPassageContinuity
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.FiniteExtremalPathTransport
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianExtremalDisjointProbability
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianMelonLaw
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.RescaledBrownianMelon
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.OrderedMelonReverseFirstPassage
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.PitmanNearChamberInversion

/-! # Rescaled brownian reverse first passage law -/

@[expose] public section

namespace PathLaws.DL

open MeasureTheory ProbabilityTheory
open scoped NNReal Topology

/-- The canonical action in `pitmanCanonicalAction` depends on the rows only
through the evaluation time, by `runningGapMinimum` (DOV E:W-Gdef and E:FnzkW). -/
theorem pitmanCanonicalAction_prefix {n : ℕ} {z : ℝ≥0}
    {f g : Fin n → NonnegativePath} (h : ∀ j t, t ≤ z → f j t = g j t) :
    ∀ j t, t ≤ z → pitmanCanonicalAction f j t = pitmanCanonicalAction g j t := by
  -- Apply the compact word estimate with zero input error to the canonical word.
  intro j t ht
  have hclose : ∀ i s, s ≤ z → |f i s - g i s| ≤ 0 := by
    intro i s hs
    rw [h i s hs]
    simp
  have hbound := pitmanWordAction_compact_bound (pitmanCanonicalWord n) f g z
    (δ := 0) le_rfl hclose j t ht
  have hbound' : |pitmanCanonicalAction f j t - pitmanCanonicalAction g j t| ≤ 0 := by
    simpa [pitmanCanonicalAction] using hbound
  have habs : |pitmanCanonicalAction f j t - pitmanCanonicalAction g j t| = 0 :=
    le_antisymm hbound' (abs_nonneg _)
  have hzero := abs_eq_zero.mp habs
  linarith

private theorem backwardFirstPassage_eq_of_eqOn {k : ℕ}
    {f g : RowProfiles k} (xy : TimeInterval)
    (h : ∀ j, Set.EqOn (f j) (g j) (Set.Icc xy.val.1 xy.val.2)) :
    backwardFirstPassage f xy = backwardFirstPassage g xy := by
  -- In the endpoint and gap formula, every evaluation lies in the interval.
  have hlength (t : jumpSimplex k xy) : pathLength f xy t = pathLength g xy t := by
    rw [pathLength_eq_endpoints_sub_gapSum_aux, pathLength_eq_endpoints_sub_gapSum_aux,
      h _ ⟨xy.property, le_rfl⟩, h _ ⟨le_rfl, xy.property⟩]
    congr 1
    unfold gapSum gap
    apply Finset.sum_congr rfl
    intro i _
    have hi : t.val i ∈ Set.Icc xy.val.1 xy.val.2 :=
      ⟨t.property.1.1 i, t.property.1.2 i⟩
    rw [h _ hi, h _ hi]
  -- Equal lengths on the same simplex give equal infima.
  rw [backwardFirstPassage, backwardFirstPassage, funext hlength]

/-- Positive affine clocks and rowwise offsets transport the backward
first-passage value, by `pathLength_affine` (DOV L:reverseW). -/
theorem backwardFirstPassage_affine {k : ℕ} (f g : RowProfiles k) (b a q : ℝ)
    (ha : 0 < a) (hq : 0 < q) (c : Fin (k + 1) → ℝ)
    (hg : ∀ i u, g i u = f i (b + a * u) / q - c i)
    (xy : TimeInterval) :
    backwardFirstPassage f (affineTimeInterval b a ha xy) =
      q * backwardFirstPassage g xy := by
  -- Transport the attained minimizers through the affine simplex equivalence.
  obtain ⟨t, ht, hmin⟩ := backwardFirstPassage_attained g xy
  obtain ⟨u, hu, hmin'⟩ := backwardFirstPassage_attained f (affineTimeInterval b a ha xy)
  rw [← hu, ← ht]
  apply le_antisymm
  · have h := hmin' (affineJumpSimplexEquiv b a ha xy t)
    rw [pathLength_affine f g b a q ha hq c hg xy t] at h
    exact h
  · let v := (affineJumpSimplexEquiv b a ha xy).symm u
    have hv : affineJumpSimplexEquiv b a ha xy v = u :=
      (affineJumpSimplexEquiv b a ha xy).apply_symm_apply u
    have h := pathLength_affine f g b a q ha hq c hg xy v
    rw [hv] at h
    rw [h]
    exact mul_le_mul_of_nonneg_left (hmin v) hq.le

/-- Reversing and reanchoring independent Brownian rows before applying the
canonical melon preserves its law, by `finite_brownian_reversed_rows_law` and
`continuous_pitmanCanonicalAction` (DOV E:FnzkW). -/
theorem brownian_reverse_melon_law {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {n : ℕ}
    (B : Fin (n + 1) → Ω → C(ℝ, ℝ))
    (hB : ∀ i, IsTwoSidedBrownianReal (B i) μ) (hind : iIndepFun B μ) (z : ℝ) :
    μ.map (fun ω => pitmanCanonicalAction (fun i =>
      (reversedIncrementPath z (B i.rev ω)).comp ⟨((↑) : ℝ≥0 → ℝ), continuous_subtype_val⟩)) =
    μ.map (fun ω => pitmanCanonicalAction (fun i =>
      (B i ω).comp ⟨((↑) : ℝ≥0 → ℝ), continuous_subtype_val⟩)) := by
  let R : (Fin (n + 1) → C(ℝ, ℝ)) → (Fin (n + 1) → NonnegativePath) :=
    fun f i => (f i).comp ⟨((↑) : ℝ≥0 → ℝ), continuous_subtype_val⟩
  have hR : Continuous R := by
    apply continuous_pi
    intro i
    have hc : Continuous (fun f : C(ℝ, ℝ) =>
        (f.comp ⟨((↑) : ℝ≥0 → ℝ), continuous_subtype_val⟩ : NonnegativePath)) :=
      ContinuousMap.continuous_precomp _
    exact hc.comp (continuous_apply i)
  have hF : AEMeasurable (fun ω i => B i ω) μ := AEMeasurable.of_eval
    (fun i => (hB i).aemeasurable_and_zero_provider.1)
  have hG : AEMeasurable (fun ω (i : Fin (n + 1)) => reversedIncrementPath z (B i.rev ω)) μ :=
    AEMeasurable.of_eval (fun i => (continuous_reversedIncrementPath z).measurable.comp_aemeasurable
      (hB i.rev).aemeasurable_and_zero_provider.1)
  -- Push the reversed product law through restriction and the canonical action.
  change μ.map ((pitmanCanonicalAction ∘ R) ∘ _) = μ.map ((pitmanCanonicalAction ∘ R) ∘ _)
  rw [← AEMeasurable.map_map_of_aemeasurable (continuous_pitmanCanonicalAction.comp
    hR).measurable.aemeasurable hG,
    ← AEMeasurable.map_map_of_aemeasurable (continuous_pitmanCanonicalAction.comp
      hR).measurable.aemeasurable hF,
    finite_brownian_reversed_rows_law μ B hB hind z]

/-- The backward first-passage readout of the reversed input melon has the
same law as that of the original melon, by `brownian_reverse_melon_law` and
`continuous_backwardFirstPassage` (DOV E:FnzkW). -/
theorem brownian_reverse_melon_backwardFirstPassage_law
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {n k : ℕ} (hk : k ≤ n) (B : Fin (n + 1) → Ω → C(ℝ, ℝ))
    (hB : ∀ i, IsTwoSidedBrownianReal (B i) μ) (hind : iIndepFun B μ)
    (z : ℝ) (xy : TimeInterval) :
    μ.map (fun ω => backwardFirstPassage (k := k)
      (fun i => ((pitmanCanonicalAction (fun j =>
        (reversedIncrementPath z (B j.rev ω)).comp
          ⟨((↑) : ℝ≥0 → ℝ), continuous_subtype_val⟩))
            ⟨i.val, i.isLt.trans_le (by omega)⟩).comp
              ⟨Real.toNNReal, continuous_real_toNNReal⟩) xy) =
    μ.map (fun ω => backwardFirstPassage (k := k)
      (fun i => ((pitmanCanonicalAction (fun j =>
        (B j ω).comp ⟨((↑) : ℝ≥0 → ℝ), continuous_subtype_val⟩))
            ⟨i.val, i.isLt.trans_le (by omega)⟩).comp
              ⟨Real.toNNReal, continuous_real_toNNReal⟩) xy) := by
  let T : (Fin (n + 1) → NonnegativePath) → RowProfiles k := fun f i =>
    (f ⟨i.val, i.isLt.trans_le (by omega)⟩).comp
      ⟨Real.toNNReal, continuous_real_toNNReal⟩
  have hT : Continuous T := by
    apply continuous_pi
    intro i
    exact (ContinuousMap.continuous_precomp
      (⟨Real.toNNReal, continuous_real_toNNReal⟩ : C(ℝ, ℝ≥0))).comp
        (continuous_apply (⟨i.val, i.isLt.trans_le (by omega)⟩ : Fin (n + 1)))
  let V := fun f => backwardFirstPassage (T f) xy
  have hV : Measurable V :=
    (continuous_backwardFirstPassage.comp (hT.prodMk continuous_const)).measurable
  have hF : AEMeasurable (fun ω => pitmanCanonicalAction (fun i =>
      (B i ω).comp ⟨((↑) : ℝ≥0 → ℝ), continuous_subtype_val⟩)) μ := by
    apply continuous_pitmanCanonicalAction.measurable.comp_aemeasurable
    apply AEMeasurable.of_eval
    intro i
    exact (ContinuousMap.continuous_precomp
      (⟨((↑) : ℝ≥0 → ℝ), continuous_subtype_val⟩ : C(ℝ≥0, ℝ))).measurable.comp_aemeasurable
        (hB i).aemeasurable_and_zero_provider.1
  have hG : AEMeasurable (fun ω => pitmanCanonicalAction (fun i =>
      (reversedIncrementPath z (B i.rev ω)).comp
        ⟨((↑) : ℝ≥0 → ℝ), continuous_subtype_val⟩)) μ := by
    apply continuous_pitmanCanonicalAction.measurable.comp_aemeasurable
    apply AEMeasurable.of_eval
    intro i
    exact (ContinuousMap.continuous_precomp
      (⟨((↑) : ℝ≥0 → ℝ), continuous_subtype_val⟩ : C(ℝ≥0, ℝ))).measurable.comp_aemeasurable
        ((continuous_reversedIncrementPath z).measurable.comp_aemeasurable
          (hB i.rev).aemeasurable_and_zero_provider.1)
  -- Map the common melon law through the actual continuous readout.
  change μ.map (V ∘ _) = μ.map (V ∘ _)
  rw [← AEMeasurable.map_map_of_aemeasurable hV.aemeasurable hG,
    ← AEMeasurable.map_map_of_aemeasurable hV.aemeasurable hF,
    brownian_reverse_melon_law μ B hB hind z]

/-- For Brownian rows, the deterministic reverse first-passage identity holds
almost surely for the actual forward and reflected input melons, by
`ordered_melon_reverse_firstPassage` (DOV L:k-line-prior). -/
theorem brownian_melon_reverse_firstPassage_ae
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {n k : ℕ} (hk : k ≤ n) (B : Fin (n + 1) → Ω → C(ℝ, ℝ))
    (hB : ∀ i, IsTwoSidedBrownianReal (B i) μ)
    (x : ℝ) (z : ℝ≥0) (hx : 0 ≤ x) (hxz : x < (z : ℝ)) :
    ∀ᵐ ω ∂μ,
      lastPassage (k := n - k)
        (fun j => ((pitmanCanonicalAction (fun i =>
          (B i ω).comp ⟨((↑) : ℝ≥0 → ℝ), continuous_subtype_val⟩))
            (⟨j.val, by omega⟩ : Fin (n + 1)).rev).comp
              ⟨Real.toNNReal, continuous_real_toNNReal⟩)
        ⟨(x, (z : ℝ)), hxz.le⟩ =
      pitmanCanonicalAction (fun i =>
        (B i ω).comp ⟨((↑) : ℝ≥0 → ℝ), continuous_subtype_val⟩) ⟨k, by omega⟩ z -
      backwardFirstPassage (k := k)
        (fun i => ((pitmanCanonicalAction (fun j =>
          (let p : NonnegativePath := (B j.rev ω).comp
            ⟨((↑) : ℝ≥0 → ℝ), continuous_subtype_val⟩
           ⟨fun s => p z - p (z - s),
             continuous_const.sub (p.continuous.comp (continuous_const.sub continuous_id))⟩)))
              ⟨i.val, i.isLt.trans_le (by omega)⟩).comp
                ⟨Real.toNNReal, continuous_real_toNNReal⟩)
        ⟨((z : ℝ) - x, (z : ℝ)), by linarith⟩ := by
  -- The finite family of rows is simultaneously pinned at zero.
  have hz : ∀ᵐ ω ∂μ, ∀ i, B i ω 0 = 0 :=
    ae_all_iff.mpr fun i => (hB i).aemeasurable_and_zero_provider.2
  filter_upwards [hz] with ω hzero
  -- Restriction and reversal identify the inputs of the deterministic identity.
  let f : Fin (n + 1) → NonnegativePath := fun i =>
    (B i ω).comp ⟨((↑) : ℝ≥0 → ℝ), continuous_subtype_val⟩
  have h := ordered_melon_reverse_firstPassage n k hk x z hx hxz f
  have hf : (fun i => (⟨fun s => f i s - f i 0,
      (f i).continuous.sub continuous_const⟩ : NonnegativePath)) = f := by
    funext i
    ext s
    change B i ω s - B i ω 0 = B i ω s
    rw [hzero i, sub_zero]
  dsimp only at h
  rw [hf] at h
  exact h

private theorem backwardFirstPassage_reflected_prefix {n k : ℕ} (hk : k ≤ n)
    (b : Fin (n + 1) → C(ℝ, ℝ)) (z : ℝ≥0) (xy : TimeInterval)
    (hl : 0 ≤ xy.val.1) (hr : xy.val.2 ≤ (z : ℝ)) :
    let r : Fin (n + 1) → NonnegativePath := fun j =>
      let p : NonnegativePath := (b j.rev).comp ⟨((↑) : ℝ≥0 → ℝ), continuous_subtype_val⟩
      ⟨fun s => p z - p (z - s),
        continuous_const.sub (p.continuous.comp (continuous_const.sub continuous_id))⟩
    let R : Fin (n + 1) → NonnegativePath := fun j =>
      (reversedIncrementPath z (b j.rev)).comp ⟨((↑) : ℝ≥0 → ℝ), continuous_subtype_val⟩
    backwardFirstPassage (k := k) (fun i =>
      (pitmanCanonicalAction r ⟨i.val, by omega⟩).comp
        ⟨Real.toNNReal, continuous_real_toNNReal⟩) xy =
    backwardFirstPassage (k := k) (fun i =>
      (pitmanCanonicalAction R ⟨i.val, by omega⟩).comp
        ⟨Real.toNNReal, continuous_real_toNNReal⟩) xy := by
  intro r R
  -- On the physical prefix, nonnegative subtraction is ordinary subtraction.
  have hin : ∀ j s, s ≤ z → r j s = R j s := by
    intro j s hs
    change b j.rev z - b j.rev (↑(z - s) : ℝ) = reversedIncrementPath z (b j.rev) s
    rw [NNReal.coe_sub hs, reversedIncrementPath_apply]
  have hout := pitmanCanonicalAction_prefix hin
  -- Every readout evaluation is within this prefix, including both endpoints.
  apply backwardFirstPassage_eq_of_eqOn
  intro j s hs
  change pitmanCanonicalAction r ⟨j.val, by omega⟩ s.toNNReal =
    pitmanCanonicalAction R ⟨j.val, by omega⟩ s.toNNReal
  have hs0 : 0 ≤ s := hl.trans hs.1
  exact hout _ _ (show (s.toNNReal : ℝ) ≤ (z : ℝ) by
    rw [Real.coe_toNNReal s hs0]
    exact hs.2.trans hr)

private theorem continuous_canonicalBackwardFirstPassage {n k : ℕ}
    (hk : k ≤ n) (J : TimeInterval) :
    Continuous (fun f : Fin (n + 1) → NonnegativePath =>
      backwardFirstPassage (k := k) (fun i =>
        (pitmanCanonicalAction f ⟨i.val, by omega⟩).comp
          ⟨Real.toNNReal, continuous_real_toNNReal⟩) J) := by
  -- Compose the canonical action, row restriction and continuous readout.
  let T : (Fin (n + 1) → NonnegativePath) → RowProfiles k := fun f i =>
    (f ⟨i.val, by omega⟩).comp ⟨Real.toNNReal, continuous_real_toNNReal⟩
  have hT : Continuous T := by
    apply continuous_pi
    intro i
    exact (ContinuousMap.continuous_precomp
      (⟨Real.toNNReal, continuous_real_toNNReal⟩ : C(ℝ, ℝ≥0))).comp
        (continuous_apply (⟨i.val, by omega⟩ : Fin (n + 1)))
  exact (continuous_backwardFirstPassage.comp
    (hT.prodMk continuous_const : Continuous (fun f => (T f, J)))).comp
      continuous_pitmanCanonicalAction

/-- DOV E:FnzkW and L:reverseW at finite rank. The centered forward
last-passage readout has the law of minus the backward readout of the
rescaled melon, using `ordered_melon_reverse_firstPassage` and
`finite_brownian_reversed_rows_law`. -/
theorem rescaledBrownian_melon_reverse_firstPassage_law
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {n k : ℕ} (hk : k ≤ n) (B : Fin (n + 1) → Ω → C(ℝ, ℝ))
    (hB : ∀ i, IsTwoSidedBrownianReal (B i) μ) (hind : iIndepFun B μ)
    (x z : ℝ) (hx : 0 < x)
    (hclock : 2 * x * (n + 1 : ℝ) ^ (-(1 / 3 : ℝ)) <
      rescaledMelonTime ⟨n + 1, by omega⟩ z) :
    let N : ℕ+ := ⟨n + 1, by omega⟩
    let M := fun ω => pitmanCanonicalAction (fun i =>
      (B i ω).comp ⟨((↑) : ℝ≥0 → ℝ), continuous_subtype_val⟩)
    let u := 2 * x * (n + 1 : ℝ) ^ (-(1 / 3 : ℝ))
    let v := rescaledMelonTime N z
    μ.map (fun ω => rescaledMelonScale N *
      (lastPassage (k := n - k) (fun j =>
        (M ω (⟨j.val, by omega⟩ : Fin (n + 1)).rev).comp
          ⟨Real.toNNReal, continuous_real_toNNReal⟩) ⟨(u, v), hclock.le⟩ -
        M ω ⟨k, by omega⟩ v.toNNReal) + 2 * x * (n + 1 : ℝ) ^ (1 / 3 : ℝ)) =
    μ.map (fun ω => -backwardFirstPassage (k := k)
      (fun j => rescaledBrownianMelonRow N (M ω ⟨j.val, by omega⟩))
      ⟨(z - x, z), by linarith⟩) := by
  intro N M u v
  let a := 2 * (n + 1 : ℝ) ^ (-(1 / 3 : ℝ))
  let p := rescaledMelonScale N
  have hN : (N : ℝ) = (n + 1 : ℝ) := by
    change ((n + 1 : ℕ) : ℝ) = (n + 1 : ℝ)
    exact Nat.cast_succ n
  have ha : 0 < a := by dsimp [a]; positivity
  have hp : 0 < p := by dsimp [p, rescaledMelonScale, N]; positivity
  have hu0 : 0 ≤ u := by dsimp [u]; positivity
  have hv0 : 0 ≤ v := hu0.trans hclock.le
  let V : ℝ≥0 := ⟨v, hv0⟩
  have hV : v.toNNReal = V := Real.toNNReal_of_nonneg hv0
  let J : TimeInterval := ⟨(v - u, v), by linarith⟩
  let I : TimeInterval := ⟨(z - x, z), by linarith⟩
  let F : Ω → RowProfiles k := fun ω i =>
    (M ω ⟨i.val, by omega⟩).comp ⟨Real.toNNReal, continuous_real_toNNReal⟩
  let G : Ω → RowProfiles k := fun ω i =>
    (pitmanCanonicalAction (fun j =>
      (reversedIncrementPath v (B j.rev ω)).comp ⟨((↑) : ℝ≥0 → ℝ), continuous_subtype_val⟩)
      ⟨i.val, by omega⟩).comp ⟨Real.toNNReal, continuous_real_toNNReal⟩
  let C := fun y : ℝ => 2 * x * (n + 1 : ℝ) ^ (1 / 3 : ℝ) - p * y
  -- Apply the deterministic reverse identity and identify the reflected readout
  -- on the interval where it agrees with the actual two-sided reflection.
  have hreverse := brownian_melon_reverse_firstPassage_ae μ hk B hB u V hu0 hclock
  have hleft :
      μ.map (fun ω => p *
        (lastPassage (k := n - k) (fun j =>
          (M ω (⟨j.val, by omega⟩ : Fin (n + 1)).rev).comp
            ⟨Real.toNNReal, continuous_real_toNNReal⟩) ⟨(u, v), hclock.le⟩ -
          M ω ⟨k, by omega⟩ v.toNNReal) + 2 * x * (n + 1 : ℝ) ^ (1 / 3 : ℝ)) =
      μ.map (fun ω => C (backwardFirstPassage (G ω) J)) := by
    apply Measure.map_congr
    filter_upwards [hreverse] with ω hω
    have hread := backwardFirstPassage_reflected_prefix hk (fun i => B i ω) V J
      (by dsimp [J]; linarith [hclock]) le_rfl
    rw [hV]
    change _ = _ - backwardFirstPassage _ J at hω
    dsimp only at hread
    rw [hread] at hω
    change lastPassage (k := n - k) (fun j =>
      (M ω (⟨j.val, by omega⟩ : Fin (n + 1)).rev).comp
        ⟨Real.toNNReal, continuous_real_toNNReal⟩) ⟨(u, v), hclock.le⟩ =
      M ω ⟨k, by omega⟩ V - backwardFirstPassage (G ω) J at hω
    rw [hω]
    dsimp [C]
    ring
  rw [hleft]
  -- Push the reversed Brownian readout law through the common normalization.
  have hraw := brownian_reverse_melon_backwardFirstPassage_law μ hk B hB hind v J
  change μ.map (fun ω => backwardFirstPassage (G ω) J) =
    μ.map (fun ω => backwardFirstPassage (F ω) J) at hraw
  have hinput : AEMeasurable (fun ω i => (B i ω).comp
      (⟨((↑) : ℝ≥0 → ℝ), continuous_subtype_val⟩ : C(ℝ≥0, ℝ))) μ := by
    apply AEMeasurable.of_eval
    intro i
    exact (ContinuousMap.continuous_precomp _).measurable.comp_aemeasurable
      (hB i).aemeasurable_and_zero_provider.1
  have hrevInput : AEMeasurable (fun ω (i : Fin (n + 1)) =>
      (reversedIncrementPath v (B i.rev ω)).comp
        (⟨((↑) : ℝ≥0 → ℝ), continuous_subtype_val⟩ : C(ℝ≥0, ℝ))) μ := by
    apply AEMeasurable.of_eval
    intro i
    exact (ContinuousMap.continuous_precomp _).measurable.comp_aemeasurable
      ((continuous_reversedIncrementPath v).measurable.comp_aemeasurable
        (hB i.rev).aemeasurable_and_zero_provider.1)
  have hread := continuous_canonicalBackwardFirstPassage hk J
  have hG : AEMeasurable (fun ω => backwardFirstPassage (G ω) J) μ :=
    hread.measurable.comp_aemeasurable hrevInput
  have hF : AEMeasurable (fun ω => backwardFirstPassage (F ω) J) μ :=
    hread.measurable.comp_aemeasurable hinput
  have hC : Measurable C := (continuous_const.sub (continuous_const.mul continuous_id)).measurable
  change μ.map (C ∘ _) = _
  rw [← AEMeasurable.map_map_of_aemeasurable hC.aemeasurable hG, hraw,
    AEMeasurable.map_map_of_aemeasurable hC.aemeasurable hF]
  apply Measure.map_congr
  apply Filter.Eventually.of_forall
  intro ω
  -- The affine clock sends [z-x,z] to [hat z-bar x,hat z].
  have htime (s : ℝ) : rescaledMelonTime N s = 1 + a * s := by
    change 1 + 2 * s * (N : ℝ) ^ (-(1 / 3 : ℝ)) = 1 + a * s
    rw [hN]
    dsimp [a]
    ring
  have huv : u = a * x := by dsimp [u, a]; ring
  have hv : v = 1 + a * z := htime z
  have hJ : affineTimeInterval 1 a ha I = J := by
    apply Subtype.ext
    change (1 + a * (z - x), 1 + a * z) = (v - u, v)
    rw [huv, hv]
    congr 1
    ring
  let H : RowProfiles k := fun i => (F ω i).comp
    ⟨fun s => 1 + a * s, continuous_const.add (continuous_const.mul continuous_id)⟩
  have haff := backwardFirstPassage_affine (F ω) H 1 a 1 ha one_pos
    (fun _ => 0) (fun i s => by
      rw [div_one, sub_zero]
      rfl) I
  rw [hJ, one_mul] at haff
  -- Scale the row values and telescope the common centering increment.
  let d : C(ℝ, ℝ) := ⟨fun s => -p * (2 * Real.sqrt (n + 1 : ℝ)) - 2 * s * p * p,
    by fun_prop⟩
  have hrows : (fun j : Fin (k + 1) => rescaledBrownianMelonRow N (M ω ⟨j.val, by omega⟩)) =
      fun j => p • H j + d := by
    funext j
    ext s
    change p * (M ω ⟨j.val, by omega⟩ (rescaledMelonTime N s).toNNReal -
      2 * Real.sqrt (N : ℝ) - 2 * s * p) =
      p * M ω ⟨j.val, by omega⟩ (Real.toNNReal (1 + a * s)) + d s
    rw [htime, hN]
    dsimp [d]
    ring
  have hp2 : p * p = (n + 1 : ℝ) ^ (1 / 3 : ℝ) := by
    dsimp only [p, rescaledMelonScale]
    rw [hN]
    rw [← Real.rpow_add (by positivity : 0 < (n + 1 : ℝ))]
    norm_num
  change C (backwardFirstPassage (F ω) J) = -backwardFirstPassage _ I
  rw [hrows, backwardFirstPassage_addCommon, backwardFirstPassage_smul _ _ p hp, ← haff]
  change 2 * x * (n + 1 : ℝ) ^ (1 / 3 : ℝ) - p * backwardFirstPassage (F ω) J =
    -(p * backwardFirstPassage (F ω) J +
      ((-p * (2 * Real.sqrt (n + 1 : ℝ)) - 2 * z * p * p) -
        (-p * (2 * Real.sqrt (n + 1 : ℝ)) - 2 * (z - x) * p * p)))
  rw [← hp2]
  ring

end PathLaws.DL

end
