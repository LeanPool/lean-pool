/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianMelonLaw
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.PitmanGreeneEndpoint
public import Mathlib.Topology.ContinuousMap.Basic

import Mathlib.Tactic

/-! The finite rescaling in DOV, theorem `T:airy-line`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal Topology

namespace PathLaws.DL

/-- DOV `T:airy-line`: the rescaled time corresponding to spatial position `y`. -/
noncomputable def rescaledMelonTime (n : ℕ+) (y : ℝ) : ℝ :=
  1 + 2 * y * (n : ℝ) ^ (-(1 / 3 : ℝ))

/-- DOV `T:airy-line`: the deterministic space and height scale. -/
noncomputable def rescaledMelonScale (n : ℕ+) : ℝ := (n : ℝ) ^ (1 / 6 : ℝ)

/-- Continuous total extension of one rescaled Brownian melon row. The use
of `Real.toNNReal` specifies the extension only where the original time is
negative; the exact source formula is recovered under its time guard. -/
noncomputable def rescaledBrownianMelonRow (n : ℕ+) (f : NonnegativePath) : C(ℝ, ℝ) :=
  ⟨fun y => rescaledMelonScale n *
    (f (Real.toNNReal (rescaledMelonTime n y)) -
      2 * Real.sqrt (n : ℝ) - 2 * y * rescaledMelonScale n), by
    dsimp [rescaledMelonTime, rescaledMelonScale]
    fun_prop
  ⟩

/-- On nonnegative rescaled times the extension agrees exactly with the
literal DOV `T:airy-line` formula. -/
theorem rescaledBrownianMelonRow_apply_of_nonneg (n : ℕ+) (f : NonnegativePath)
    (y : ℝ) (hy : 0 ≤ rescaledMelonTime n y) :
    rescaledBrownianMelonRow n f y = rescaledMelonScale n *
      (f ⟨rescaledMelonTime n y, hy⟩ - 2 * Real.sqrt (n : ℝ) -
        2 * y * rescaledMelonScale n) := by
  change rescaledMelonScale n *
    (f (Real.toNNReal (rescaledMelonTime n y)) - 2 * Real.sqrt (n : ℝ) -
      2 * y * rescaledMelonScale n) = _
  rw [Real.toNNReal_of_nonneg hy]
  rfl

/-- The row transformation is continuous in the compact-open topology
(`DOV T:airy-line`). -/
theorem continuous_rescaledBrownianMelonRow (n : ℕ+) :
    Continuous (rescaledBrownianMelonRow n) := by
  -- Uncurry the compact-open map and establish joint evaluation continuity.
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun z : NonnegativePath × ℝ =>
    rescaledBrownianMelonRow n z.1 z.2)
  dsimp [rescaledBrownianMelonRow]
  have ht : Continuous (fun z : NonnegativePath × ℝ =>
      Real.toNNReal (rescaledMelonTime n z.2)) := by
    dsimp [rescaledMelonTime]
    fun_prop
  have he : Continuous (fun z : NonnegativePath × ℝ =>
      z.1 (Real.toNNReal (rescaledMelonTime n z.2))) :=
    continuous_eval.comp (continuous_fst.prodMk ht)
  dsimp [rescaledBrownianMelonRow, rescaledMelonTime, rescaledMelonScale]
  fun_prop

/-- The finite rescaled Brownian melon law, obtained by applying the same
row map to every coordinate of the accepted Brownian melon law. -/
noncomputable def rescaledBrownianMelonLaw (n : ℕ+) :
    ProbabilityMeasure (Fin n → C(ℝ, ℝ)) :=
  (brownianMelonLaw n).map (fun f i => rescaledBrownianMelonRow n (f i))

/-- The time guard holds uniformly on a symmetric compact window at all
sufficiently large row counts, using the `-1/3` time scale in DOV
`T:airy-line`. -/
theorem rescaledMelonTime_guard_on_window (R : ℝ) :
    ∀ᶠ m : ℕ in Filter.atTop, ∀ y : ℝ, |y| ≤ R →
      0 ≤ rescaledMelonTime ⟨m + 1, by omega⟩ y := by
  have hp : Filter.Tendsto (fun m : ℕ => (m + 1 : ℝ) ^ (-(1 / 3 : ℝ)))
      Filter.atTop (𝓝 0) := by
    -- The positive natural sequence tends to infinity, so its negative power vanishes.
    have hn : Filter.Tendsto (fun m : ℕ => (m + 1 : ℝ)) Filter.atTop Filter.atTop := by
      exact Filter.tendsto_atTop_mono (fun m => by norm_num) tendsto_natCast_atTop_atTop
    simpa only [neg_div, Function.comp_def] using
      (tendsto_rpow_neg_atTop (show (0 : ℝ) < 1 / 3 by norm_num)).comp hn
  have hsmall : ∀ᶠ m : ℕ in Filter.atTop,
      2 * R * (m + 1 : ℝ) ^ (-(1 / 3 : ℝ)) < 1 := by
    -- Multiply the vanishing power by the fixed window radius.
    have hlim : Filter.Tendsto (fun m : ℕ => 2 * R * (m + 1 : ℝ) ^ (-(1 / 3 : ℝ)))
        Filter.atTop (𝓝 0) := by
      simpa only [mul_zero] using
        (tendsto_const_nhds.mul hp : Filter.Tendsto
          (fun m : ℕ => (2 * R) * (m + 1 : ℝ) ^ (-(1 / 3 : ℝ)))
          Filter.atTop (𝓝 ((2 * R) * 0)))
    exact hlim.eventually (Iio_mem_nhds (by norm_num))
  filter_upwards [hsmall] with m hm y hy
  let N : ℕ+ := ⟨m + 1, by omega⟩
  have hm' : 2 * R * (N : ℝ) ^ (-(1 / 3 : ℝ)) < 1 := by
    simpa [N, Nat.cast_add, Nat.cast_one] using hm
  have hpow : 0 ≤ (N : ℝ) ^ (-(1 / 3 : ℝ)) :=
    Real.rpow_nonneg (by positivity) _
  have hy' : -R ≤ y := (abs_le.mp hy).1
  have hmul := mul_le_mul_of_nonneg_right hy' hpow
  -- The lower spatial endpoint and the small time correction give positivity.
  change 0 ≤ 1 + 2 * y * (N : ℝ) ^ (-(1 / 3 : ℝ))
  nlinarith [hmul, hm']

/-- For every compact spatial set the DOV `T:airy-line` time guard holds
eventually, by bounding the set inside a symmetric window. -/
theorem rescaledMelonTime_guard_on_compact (K : Set ℝ) (hK : IsCompact K) :
    ∀ᶠ m : ℕ in Filter.atTop, ∀ y ∈ K,
      0 ≤ rescaledMelonTime ⟨m + 1, by omega⟩ y := by
  obtain ⟨R, _, hbound⟩ := hK.isBounded.exists_pos_norm_le
  -- Compact boundedness supplies a symmetric window for the eventual guard.
  filter_upwards [rescaledMelonTime_guard_on_window R] with m hm y hy
  exact hm y (hbound y hy)

/-- For the first `k` output rows, the rescaled endpoint sum is the same
disjoint-family last-passage supremum with `k` deterministic centers removed.
This is the finite Greene identity in DOV `T:airy-line` and `E:sWf-melon`;
the valid-time guard is explicit. `Fin k` includes the empty family and the
one-row case without changing the endpoint indexing. -/
theorem rescaledBrownianMelon_greene_sum (m k : ℕ) (hk : k ≤ m + 1)
    (ℓ : ℤ) (g : Fin (m + 1) → NonnegativePath)
    (hzero : ∀ i, g i 0 = 0) (y : ℝ)
    (hy : 0 ≤ rescaledMelonTime ⟨m + 1, by omega⟩ y) :
    (∑ i : Fin k, rescaledBrownianMelonRow ⟨m + 1, by omega⟩
      (pitmanCanonicalAction g ⟨i.val, by omega⟩) y) =
      rescaledMelonScale ⟨m + 1, by omega⟩ *
        (disjointFamilyLastPassage
          (fun j => ⟨fun s => g j.rev (Real.toNNReal s),
            (g j.rev).continuous.comp continuous_real_toNNReal⟩)
          (fun _ : Fin k => ⟨(0, rescaledMelonTime ⟨m + 1, by omega⟩ y), hy⟩)
          (endpoint_family_admissible m k hk ℓ
            (rescaledMelonTime ⟨m + 1, by omega⟩ y) hy) -
          (k : ℝ) * (2 * Real.sqrt (m + 1 : ℝ) +
            2 * y * rescaledMelonScale ⟨m + 1, by omega⟩)) := by
  let N : ℕ+ := ⟨m + 1, by omega⟩
  let T : ℝ≥0 := ⟨rescaledMelonTime N y, hy⟩
  -- The accepted Greene identity applies at this guarded original time.
  have hg := pitman_greene_endpoint_sum m k hk ℓ T g hzero
  -- Substitute the literal rescaled formula in each of the first `k` rows.
  have hterms : ∀ i : Fin k,
      rescaledBrownianMelonRow N (pitmanCanonicalAction g ⟨i.val, by omega⟩) y =
        rescaledMelonScale N *
          (pitmanCanonicalAction g ⟨i.val, by omega⟩ T -
            (2 * Real.sqrt (m + 1 : ℝ) + 2 * y * rescaledMelonScale N)) := by
    intro i
    rw [rescaledBrownianMelonRow_apply_of_nonneg N _ y hy]
    change rescaledMelonScale N *
      ((pitmanCanonicalAction g ⟨i.val, by omega⟩) (⟨rescaledMelonTime N y, hy⟩ : ℝ≥0) -
        2 * Real.sqrt (N : ℝ) - 2 * y * rescaledMelonScale N) = _
    have hT : (⟨rescaledMelonTime N y, hy⟩ : ℝ≥0) = T := rfl
    rw [hT]
    rw [show Real.sqrt (N : ℝ) = Real.sqrt (m + 1 : ℝ) by
      congr 1
      norm_num [N]]
    ring
  calc
    -- Rewrite every row using the valid-time identity.
    _ = ∑ i : Fin k, rescaledMelonScale N *
        (pitmanCanonicalAction g ⟨i.val, by omega⟩ T -
          (2 * Real.sqrt (m + 1 : ℝ) + 2 * y * rescaledMelonScale N)) := by
            apply Finset.sum_congr rfl
            intro i _
            exact hterms i
    -- Factor out the common spatial scale.
    _ = rescaledMelonScale N * ∑ i : Fin k,
        (pitmanCanonicalAction g ⟨i.val, by omega⟩ T -
          (2 * Real.sqrt (m + 1 : ℝ) + 2 * y * rescaledMelonScale N)) := by
            rw [Finset.mul_sum]
    -- Sum the same deterministic center once for each of the `k` rows.
    _ = rescaledMelonScale N *
        (∑ i : Fin k, pitmanCanonicalAction g ⟨i.val, by omega⟩ T -
          (k : ℝ) * (2 * Real.sqrt (m + 1 : ℝ) + 2 * y * rescaledMelonScale N)) := by
            let C : ℝ := 2 * Real.sqrt (m + 1 : ℝ) + 2 * y * rescaledMelonScale N
            have hsum : (∑ i : Fin k,
                (pitmanCanonicalAction g ⟨i.val, by omega⟩ T - C)) =
                (∑ i : Fin k, pitmanCanonicalAction g ⟨i.val, by omega⟩ T) -
                  (k : ℝ) * C := by
              have hconst : ∑ _i : Fin k, C = (k : ℝ) * C := by
                simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                  nsmul_eq_mul]
              rw [Finset.sum_sub_distrib, hconst]
            simpa only [C] using congrArg (fun z : ℝ => rescaledMelonScale N * z) hsum
    -- Apply the accepted zero-start Greene endpoint theorem.
    _ = rescaledMelonScale N *
        (disjointFamilyLastPassage
          (fun j => ⟨fun s => g j.rev (Real.toNNReal s),
            (g j.rev).continuous.comp continuous_real_toNNReal⟩)
          (fun _ : Fin k => ⟨(0, rescaledMelonTime N y), hy⟩)
          (endpoint_family_admissible m k hk ℓ
            (rescaledMelonTime N y) hy) -
          (k : ℝ) * (2 * Real.sqrt (m + 1 : ℝ) +
            2 * y * rescaledMelonScale N)) := by
            have hLPP :
                disjointFamilyLastPassage
                  (fun j => ⟨fun s => g j.rev (Real.toNNReal s),
                    (g j.rev).continuous.comp continuous_real_toNNReal⟩)
                  (fun _ : Fin k => ⟨(0, (T : ℝ)), T.coe_nonneg⟩)
                  (endpoint_family_admissible m k hk ℓ (T : ℝ) T.coe_nonneg) =
                disjointFamilyLastPassage
                  (fun j => ⟨fun s => g j.rev (Real.toNNReal s),
                    (g j.rev).continuous.comp continuous_real_toNNReal⟩)
                  (fun _ : Fin k => ⟨(0, rescaledMelonTime N y), hy⟩)
                  (endpoint_family_admissible m k hk ℓ
                    (rescaledMelonTime N y) hy) := by
              -- The endpoint tuples agree after coercing the guarded NNReal time.
              have hxy :
                  (fun _ : Fin k => ⟨(0, (T : ℝ)), T.coe_nonneg⟩ : Fin k → TimeInterval) =
                  (fun _ : Fin k => ⟨(0, rescaledMelonTime N y), hy⟩) := by
                funext i
                apply Subtype.ext
                change (0, (T : ℝ)) = (0, rescaledMelonTime N y)
                congr 1
              unfold disjointFamilyLastPassage
              rw [hxy]
            have hsum_endpoint := hg.symm.trans hLPP
            exact congrArg (fun z : ℝ => rescaledMelonScale N *
              (z - (k : ℝ) * (2 * Real.sqrt (m + 1 : ℝ) +
                2 * y * rescaledMelonScale N))) hsum_endpoint

/-- The rescaled row map transports the accepted Brownian melon law to the
finite rescaled law, by composition with the independent-row realization in
DOV `SS:brownian` and `T:airy-line`. -/
theorem hasLaw_rescaledBrownianMelon {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (n : ℕ+) (X : Fin n → Ω → NonnegativePath)
    (hX : ∀ i, HasLaw (X i) (standardWienerPathLaw : Measure NonnegativePath) P)
    (hind : iIndepFun X P) :
    HasLaw (fun ω i => rescaledBrownianMelonRow n
      (pitmanCanonicalAction (fun i => X i ω) i))
      (rescaledBrownianMelonLaw n : Measure (Fin n → C(ℝ, ℝ))) P := by
  -- The product row map is continuous by coordinate evaluation and row continuity.
  let R : (Fin n → NonnegativePath) → (Fin n → C(ℝ, ℝ)) :=
    fun f i => rescaledBrownianMelonRow n (f i)
  have hR : Continuous R := by
    apply continuous_pi
    intro i
    exact (continuous_rescaledBrownianMelonRow n).comp (continuous_apply i)
  -- Map the Brownian melon distribution by the finite rescaling.
  have hRlaw : HasLaw R (rescaledBrownianMelonLaw n : Measure (Fin n → C(ℝ, ℝ)))
      (brownianMelonLaw n : Measure (Fin n → NonnegativePath)) := by
    exact hasLaw_map hR.measurable.aemeasurable
  -- Compose the accepted independent-Wiener realization with this row map.
  exact hRlaw.fun_comp (hasLaw_pitmanCanonicalAction P X hX hind)

end PathLaws.DL

end
