/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Library.Sobolev.BallEmbedding.Defs
public import LeanPool.SolaUnique.Frozen.Definitions
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.EReal.Basic
public import Mathlib.MeasureTheory.Function.EssSup
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import LeanPool.SolaUnique.Library.Common.EuclideanBalls
public import LeanPool.SolaUnique.Library.Common.CoordinateGeometry

/-!
# A Hölder representative from oscillation decay

Let `h` be locally integrable on `B(x, R)`, with finite essential extrema on every
ball `B(y, s)` whose closed ball lies in `B(x, R)`, and with the decay
`osc_{B(y,r)} h ≤ C (r/s)^β osc_{B(y,s)} h` (`0 < r ≤ s`, `β > 0`). Then
`exists_locHolder_of_osc_decay` gives `h'` equal to `h` a.e. on `B(x, R)`, locally `β`-Hölder
there, and equal at every point of `B(x, R)` to the limit of the ball means `⨍_{B(y,t)} h`.

The argument, for any `β > 0`:
* The mean over an admissible ball lies in its essential interval, and these intervals are
  nested (`HD2_mean_mem`, `HD2_esup_mono`, `HD2_einf_anti`). The decay makes the widths tend to
  zero, so the means `⨍_{B(y,t)} h` form a Cauchy filter as `t ↓ 0`; `h' = hd2Rep h` is their
  limit. A limit of means at a point `w` of an admissible ball `B(z, ρ)` lies in the essential
  interval of `B(z, ρ)`.
* `h' = h` a.e.: instead of Lebesgue differentiation, take the countably many balls with centres
  in a countable dense set and rational radii. Almost every `z` lies, for each such admissible
  ball containing it, in its essential interval; `h' z` lies there too, and the balls around `z`
  have arbitrarily small essential oscillation, so `h' z = h z`.
* Hölder: for `z, w ∈ B(y, d)`, `d = (R - |y - x|)/7`, both `h' z` and `h' w` lie in the
  essential interval of `B(z, 2|z - w|)`, whose width is at most
  `|C| (2|z - w|/(4d))^β osc_{B(y,6d)} h`.

The Euclidean length `len` is identified with the norm of `EuclideanSpace ℝ (Fin n)` for its
triangle inequality, symmetry and definiteness.
-/

public section

open MeasureTheory Filter Topology

namespace PLaplace.Positive

section HD2Helpers

open Set

variable {n : ℕ}

/-- Definiteness of the Euclidean distance `len (a - b)`. -/
theorem HD2_eq_of_len_sub_eq_zero {a b : Fin n → ℝ} (h : len (a - b) = 0) : a = b := by
  rw [PLaplace.len_eq_euclideanNorm, norm_eq_zero] at h
  have h' := congrArg WithLp.ofLp h
  rw [WithLp.ofLp_toLp, WithLp.ofLp_zero] at h'
  exact sub_eq_zero.mp h'

/-- The Euclidean distance from a point to itself vanishes. -/
theorem HD2_len_sub_self (a : Fin n → ℝ) : len (a - a) = 0 := by
  rw [sub_self]
  unfold len dot
  simp

/-- Inclusion of open Euclidean balls. -/
theorem HD2_ball_subset {y y' : Fin n → ℝ} {s s' : ℝ} (h : len (y' - y) + s' ≤ s) :
    (euclidBall y' s' : Set (Fin n → ℝ)) ⊆ euclidBall y s := fun z hz => by
  change len (z - y') < s' at hz
  change len (z - y) < s
  linarith [PLaplace.len_sub_le z y' y]

/-- Inclusion of closed Euclidean balls. -/
theorem HD2_closedBall_subset {y y' : Fin n → ℝ} {s s' : ℝ} (h : len (y' - y) + s' ≤ s) :
    {z : Fin n → ℝ | len (z - y') ≤ s'} ⊆ {z | len (z - y) ≤ s} := fun z hz => by
  change len (z - y') ≤ s' at hz
  change len (z - y) ≤ s
  linarith [PLaplace.len_sub_le z y' y]

/-- A closed Euclidean ball well inside an open one. -/
theorem HD2_closedBall_subset_ball {x y : Fin n → ℝ} {R s : ℝ} (h : len (y - x) + s < R) :
    {z : Fin n → ℝ | len (z - y) ≤ s} ⊆ (euclidBall x R : Set (Fin n → ℝ)) := fun z hz => by
  change len (z - y) ≤ s at hz
  change len (z - x) < R
  linarith [PLaplace.len_sub_le z y x]

/-- The essential supremum of `h` on `B(y, s)`, as an extended real. -/
noncomputable def hd2Esup (h : (Fin n → ℝ) → ℝ) (y : Fin n → ℝ) (s : ℝ) : EReal :=
  essSup (fun z => (h z : EReal)) (volume.restrict (euclidBall y s : Set (Fin n → ℝ)))

/-- The essential infimum of `h` on `B(y, s)`, as an extended real. -/
noncomputable def hd2Einf (h : (Fin n → ℝ) → ℝ) (y : Fin n → ℝ) (s : ℝ) : EReal :=
  essInf (fun z => (h z : EReal)) (volume.restrict (euclidBall y s : Set (Fin n → ℝ)))

/-- The limit of the ball means `⨍_{B(y,t)} h` as `t ↓ 0` (a junk value where there is none). -/
noncomputable def hd2Rep (h : (Fin n → ℝ) → ℝ) (y : Fin n → ℝ) : ℝ :=
  limUnder (𝓝[>] (0 : ℝ)) fun t => ⨍ z in (euclidBall y t : Set (Fin n → ℝ)), h z

/-- The essential supremum increases with the ball. -/
theorem HD2_esup_mono (h : (Fin n → ℝ) → ℝ) {y y' : Fin n → ℝ} {s s' : ℝ}
    (hsub : (euclidBall y' s' : Set (Fin n → ℝ)) ⊆ euclidBall y s) :
    hd2Esup h y' s' ≤ hd2Esup h y s :=
  essSup_mono_measure' (Measure.restrict_mono_set volume hsub)

/-- The essential infimum decreases with the ball. -/
theorem HD2_einf_anti (h : (Fin n → ℝ) → ℝ) {y y' : Fin n → ℝ} {s s' : ℝ}
    (hsub : (euclidBall y' s' : Set (Fin n → ℝ)) ⊆ euclidBall y s) :
    hd2Einf h y s ≤ hd2Einf h y' s' :=
  essInf_antitone_measure
    (Measure.absolutelyContinuous_of_le (Measure.restrict_mono_set volume hsub))

/-- With finite essential extrema, `h` lies a.e. on the ball between them. -/
theorem HD2_ae_bounds (h : (Fin n → ℝ) → ℝ) (y : Fin n → ℝ) (t : ℝ)
    (hsup : hd2Esup h y t ≠ ⊤) (hinf : hd2Einf h y t ≠ ⊥) :
    ∀ᵐ z ∂volume.restrict (euclidBall y t : Set (Fin n → ℝ)),
      (hd2Einf h y t).toReal ≤ h z ∧ h z ≤ (hd2Esup h y t).toReal := by
  filter_upwards [ae_le_essSup (f := fun z => (h z : EReal))
      (μ := volume.restrict (euclidBall y t : Set (Fin n → ℝ))),
    ae_essInf_le (f := fun z => (h z : EReal))
      (μ := volume.restrict (euclidBall y t : Set (Fin n → ℝ)))] with z hz1 hz2
  exact ⟨EReal.toReal_le_toReal hz2 hinf (EReal.coe_ne_top _),
    EReal.toReal_le_toReal hz1 (EReal.coe_ne_bot _) hsup⟩

/-- A mean is at most an a.e. upper bound. -/
theorem HD2_average_le {S : Set (Fin n → ℝ)} {h : (Fin n → ℝ) → ℝ} (h0 : volume S ≠ 0)
    (h1 : volume S ≠ ⊤) (hint : IntegrableOn h S volume) {c : ℝ}
    (hc : ∀ᵐ z ∂volume.restrict S, h z ≤ c) : ⨍ z in S, h z ≤ c := by
  have : IsFiniteMeasure (volume.restrict S) := isFiniteMeasure_restrict.mpr h1
  obtain ⟨z, hzN, hz⟩ := exists_notMem_null_average_le (μ := volume.restrict S)
    (Measure.restrict_eq_zero.not.mpr h0) hint (ae_iff.mp hc)
  exact hz.trans (not_not.mp hzN)

/-- A mean is at least an a.e. lower bound. -/
theorem HD2_le_average {S : Set (Fin n → ℝ)} {h : (Fin n → ℝ) → ℝ} (h0 : volume S ≠ 0)
    (h1 : volume S ≠ ⊤) (hint : IntegrableOn h S volume) {c : ℝ}
    (hc : ∀ᵐ z ∂volume.restrict S, c ≤ h z) : c ≤ ⨍ z in S, h z := by
  have : IsFiniteMeasure (volume.restrict S) := isFiniteMeasure_restrict.mpr h1
  obtain ⟨z, hzN, hz⟩ := exists_notMem_null_le_average (μ := volume.restrict S)
    (Measure.restrict_eq_zero.not.mpr h0) hint (ae_iff.mp hc)
  exact (not_not.mp hzN).trans hz

/-- The mean over an admissible ball lies in its essential interval. -/
theorem HD2_mean_mem {x : Fin n → ℝ} {R : ℝ} {h : (Fin n → ℝ) → ℝ}
    (hloc : LocallyIntegrableOn h (euclidBall x R : Set (Fin n → ℝ)) volume)
    {y : Fin n → ℝ} {t : ℝ} (ht : 0 < t)
    (hK : {z : Fin n → ℝ | len (z - y) ≤ t} ⊆ (euclidBall x R : Set (Fin n → ℝ)))
    (hsup : hd2Esup h y t ≠ ⊤) (hinf : hd2Einf h y t ≠ ⊥) :
    (hd2Einf h y t).toReal ≤ ⨍ z in (euclidBall y t : Set (Fin n → ℝ)), h z ∧
      ⨍ z in (euclidBall y t : Set (Fin n → ℝ)), h z ≤ (hd2Esup h y t).toReal := by
  have hBK : (euclidBall y t : Set (Fin n → ℝ)) ⊆ {z | len (z - y) ≤ t} :=
    fun z hz => by
      change len (z - y) < t at hz
      exact le_of_lt hz
  have hKc := PLaplace.isCompact_euclidClosedBall y t
  have hint : IntegrableOn h (euclidBall y t : Set (Fin n → ℝ)) volume :=
    (hloc.integrableOn_compact_subset hK hKc).mono_set hBK
  have h0 : volume (euclidBall y t : Set (Fin n → ℝ)) ≠ 0 :=
    ((euclidBall y t).isOpen.measure_pos volume
      ⟨y, by change len (y - y) < t; rw [HD2_len_sub_self]; exact ht⟩).ne'
  have h1 : volume (euclidBall y t : Set (Fin n → ℝ)) ≠ ⊤ :=
    ((measure_mono hBK).trans_lt hKc.measure_lt_top).ne
  have hae := HD2_ae_bounds h y t hsup hinf
  exact ⟨HD2_le_average h0 h1 hint (hae.mono fun z hz => hz.1),
    HD2_average_le h0 h1 hint (hae.mono fun z hz => hz.2)⟩

/-- For `β > 0`, the bound `A (r/s)^β K` is below any `ε > 0` for small `r > 0`. -/
theorem HD2_exists_small {β : ℝ} (hβ : 0 < β) (A s K : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ > 0, ∀ r, 0 < r → r < ρ → A * (r / s) ^ β * K < ε := by
  have h1 : Tendsto (fun r : ℝ => A * (r / s) ^ β * K) (𝓝[>] 0)
      (𝓝 (A * (0 / s) ^ β * K)) :=
    ((((tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).div_const s).rpow_const
      (Or.inr hβ.le)).const_mul A).mul_const K
  rw [zero_div, Real.zero_rpow hβ.ne', mul_zero, zero_mul] at h1
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (h1.eventually (gt_mem_nhds hε))
  exact ⟨u, hu, fun r hr0 hru => hsub ⟨hr0, hru⟩⟩

end HD2Helpers

/-- Limits of ball averages belong to the essential interval of a larger admissible ball. -/
private theorem HD2_limit_mem_interval {n : ℕ} {x : Fin n → ℝ} {R : ℝ}
    {h : (Fin n → ℝ) → ℝ}
    (hA : ∀ (y : Fin n → ℝ) (t : ℝ), 0 < t →
      {z : Fin n → ℝ | len (z - y) ≤ t} ⊆ (euclidBall x R : Set (Fin n → ℝ)) →
      (hd2Einf h y t).toReal ≤ ⨍ z in (euclidBall y t : Set (Fin n → ℝ)), h z ∧
        ⨍ z in (euclidBall y t : Set (Fin n → ℝ)), h z ≤ (hd2Esup h y t).toReal)
    (hB : ∀ (y : Fin n → ℝ) (t : ℝ) (y' : Fin n → ℝ) (t' : ℝ), 0 < t →
      {z : Fin n → ℝ | len (z - y) ≤ t} ⊆ (euclidBall x R : Set (Fin n → ℝ)) → 0 < t' →
      {z : Fin n → ℝ | len (z - y') ≤ t'} ⊆ (euclidBall x R : Set (Fin n → ℝ)) →
      (euclidBall y' t' : Set (Fin n → ℝ)) ⊆ euclidBall y t →
      (hd2Einf h y t).toReal ≤ (hd2Einf h y' t').toReal ∧
        (hd2Esup h y' t').toReal ≤ (hd2Esup h y t).toReal) :
    ∀ (z : Fin n → ℝ) (ρ : ℝ) (w : Fin n → ℝ) (v : ℝ), 0 < ρ →
      {u : Fin n → ℝ | len (u - z) ≤ ρ} ⊆ (euclidBall x R : Set (Fin n → ℝ)) →
      len (w - z) < ρ →
      Tendsto (fun t : ℝ => ⨍ u in (euclidBall w t : Set (Fin n → ℝ)), h u) (𝓝[>] 0) (𝓝 v) →
      (hd2Einf h z ρ).toReal ≤ v ∧ v ≤ (hd2Esup h z ρ).toReal := by
  intro z ρ w v hρ hK hw hv
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      (hd2Einf h z ρ).toReal ≤ ⨍ u in (euclidBall w t : Set (Fin n → ℝ)), h u ∧
        ⨍ u in (euclidBall w t : Set (Fin n → ℝ)), h u ≤ (hd2Esup h z ρ).toReal := by
    filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hw)] with t ht
    have hKt : {u : Fin n → ℝ | len (u - w) ≤ t} ⊆ (euclidBall x R : Set (Fin n → ℝ)) :=
      (HD2_closedBall_subset (by linarith [ht.2])).trans hK
    have h1 := hA w t ht.1 hKt
    have h2 := hB z ρ w t hρ hK ht.1 hKt (HD2_ball_subset (by linarith [ht.2]))
    exact ⟨h2.1.trans h1.1, h1.2.trans h2.2⟩
  exact ⟨ge_of_tendsto hv (hev.mono fun t ht => ht.1),
    le_of_tendsto hv (hev.mono fun t ht => ht.2)⟩

/-- Averages over shrinking balls converge at every point of the ball. -/
private theorem exists_tendsto_average_of_osc_decay {n : ℕ} {C β : ℝ} (hβ : (0 : ℝ) < β)
    (x : Fin n → ℝ) (R : ℝ) (h : (Fin n → ℝ) → ℝ)
    (hA : ∀ (y : Fin n → ℝ) (t : ℝ),
          (0 : ℝ) < t →
            {z : Fin n → ℝ | len (z - y) ≤ t} ⊆ (↑(euclidBall x R) : Set (Fin n → ℝ)) →
              (hd2Einf h y t).toReal ≤
                  ⨍ (z : Fin n → ℝ) in (↑(euclidBall y t) : Set (Fin n → ℝ)), h z ∧
                ⨍ (z : Fin n → ℝ) in (↑(euclidBall y t) : Set (Fin n → ℝ)), h z ≤
                  (hd2Esup h y t).toReal)
    (hB : ∀ (y : Fin n → ℝ) (t : ℝ) (y' : Fin n → ℝ) (t' : ℝ),
          (0 : ℝ) < t →
            {z : Fin n → ℝ | len (z - y) ≤ t} ⊆ (↑(euclidBall x R) : Set (Fin n → ℝ)) →
              (0 : ℝ) < t' →
                {z : Fin n → ℝ | len (z - y') ≤ t'} ⊆ (↑(euclidBall x R) : Set (Fin n → ℝ)) →
                  (↑(euclidBall y' t') : Set (Fin n → ℝ)) ⊆
                      (↑(euclidBall y t) : Set (Fin n → ℝ)) →
                    (hd2Einf h y t).toReal ≤ (hd2Einf h y' t').toReal ∧
                      (hd2Esup h y' t').toReal ≤ (hd2Esup h y t).toReal)
    (hE : ∀ (y : Fin n → ℝ) (r s : ℝ),
          (0 : ℝ) < r →
            r ≤ s →
              {z : Fin n → ℝ | len (z - y) ≤ s} ⊆ (↑(euclidBall x R) : Set (Fin n → ℝ)) →
                (hd2Esup h y r).toReal - (hd2Einf h y r).toReal ≤
                  |C| * (r / s) ^ β * ((hd2Esup h y s).toReal - (hd2Einf h y s).toReal)) :
    ∀ y ∈ (↑(euclidBall x R) : Set (Fin n → ℝ)),
      ∃ (v : ℝ),
        Tendsto (fun (t : ℝ) ↦ ⨍ (u : Fin n → ℝ) in (↑(euclidBall y t) : Set (Fin n → ℝ)), h u)
          (𝓝[>] (0 : ℝ)) (𝓝 v) := by
  intro y hy
  have hyx : len (y - x) < R := hy
  obtain ⟨s0, hs0⟩ : ∃ s0 : ℝ, s0 = (R - len (y - x)) / 2 := ⟨_, rfl⟩
  have hs0pos : 0 < s0 := by rw [hs0]; linarith
  have hK0 : {z : Fin n → ℝ | len (z - y) ≤ s0} ⊆ (euclidBall x R : Set (Fin n → ℝ)) :=
    HD2_closedBall_subset_ball (by rw [hs0]; linarith)
  refine cauchy_map_iff_exists_tendsto.mp (Metric.cauchy_iff.mpr ⟨inferInstance, ?_⟩)
  intro ε hε
  obtain ⟨ρ0, hρ0, hsmall⟩ := HD2_exists_small hβ |C| s0
    ((hd2Esup h y s0).toReal - (hd2Einf h y s0).toReal) hε
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = min ρ0 s0 / 2 := ⟨_, rfl⟩
  have hρpos : 0 < ρ := by rw [hρ]; exact half_pos (lt_min hρ0 hs0pos)
  have hρ0' : ρ < ρ0 := by
    have := min_le_left ρ0 s0
    rw [hρ]; linarith
  have hρs : ρ ≤ s0 := by
    have := min_le_right ρ0 s0
    rw [hρ]; linarith
  have hKρ : {z : Fin n → ℝ | len (z - y) ≤ ρ} ⊆ (euclidBall x R : Set (Fin n → ℝ)) :=
    (HD2_closedBall_subset (by rw [HD2_len_sub_self]; linarith)).trans hK0
  have hmem : ∀ t ∈ Set.Ioo (0 : ℝ) ρ,
      (hd2Einf h y ρ).toReal ≤ ⨍ u in (euclidBall y t : Set (Fin n → ℝ)), h u ∧
        ⨍ u in (euclidBall y t : Set (Fin n → ℝ)), h u ≤ (hd2Esup h y ρ).toReal := by
    intro t ht
    have hKt : {z : Fin n → ℝ | len (z - y) ≤ t} ⊆ (euclidBall x R : Set (Fin n → ℝ)) :=
      (HD2_closedBall_subset (by rw [HD2_len_sub_self]; linarith [ht.2])).trans hKρ
    have h1 := hA y t ht.1 hKt
    have h2 := hB y ρ y t hρpos hKρ ht.1 hKt
      (HD2_ball_subset (by rw [HD2_len_sub_self]; linarith [ht.2]))
    exact ⟨h2.1.trans h1.1, h1.2.trans h2.2⟩
  have hosc := hE y ρ s0 hρpos hρs hK0
  have hsm := hsmall ρ hρpos hρ0'
  refine ⟨(fun t : ℝ => ⨍ u in (euclidBall y t : Set (Fin n → ℝ)), h u) '' Set.Ioo 0 ρ,
    mem_map.mpr (mem_of_superset (Ioo_mem_nhdsGT hρpos) (Set.subset_preimage_image _ _)), ?_⟩
  rintro _ ⟨t1, ht1, rfl⟩ _ ⟨t2, ht2, rfl⟩
  obtain ⟨a1, a2⟩ := hmem t1 ht1
  obtain ⟨b1, b2⟩ := hmem t2 ht2
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- Construct a locally Hölder representative from decay of essential oscillation. A function `h`,
locally integrable on
`B(x, R)`, with finite essential extrema on every ball `B(y, s)` whose closure lies in `B(x, R)`
and with `osc_{B(y,r)} h ≤ C (r/s)^β osc_{B(y,s)} h` for all such balls and `0 < r ≤ s`, has a
locally `β`-Hölder representative on `B(x, R)` that is the limit of the shrinking ball means of
`h` at every point of `B(x, R)`. -/
theorem exists_locHolder_of_osc_decay {n : ℕ} {C β : ℝ} (hβ : 0 < β) (x : Fin n → ℝ) (R : ℝ)
    (h : (Fin n → ℝ) → ℝ)
    (hloc : LocallyIntegrableOn h (euclidBall x R : Set (Fin n → ℝ)) volume)
    (hfin : ∀ (y : Fin n → ℝ) (s : ℝ), 0 < s →
      {z : Fin n → ℝ | len (z - y) ≤ s} ⊆ (euclidBall x R : Set (Fin n → ℝ)) →
      (essSup (fun z => (h z : EReal))
          (volume.restrict (euclidBall y s : Set (Fin n → ℝ))) ≠ ⊥ ∧
        essSup (fun z => (h z : EReal))
          (volume.restrict (euclidBall y s : Set (Fin n → ℝ))) ≠ ⊤) ∧
      (essInf (fun z => (h z : EReal))
          (volume.restrict (euclidBall y s : Set (Fin n → ℝ))) ≠ ⊥ ∧
        essInf (fun z => (h z : EReal))
          (volume.restrict (euclidBall y s : Set (Fin n → ℝ))) ≠ ⊤))
    (hdecay : ∀ (y : Fin n → ℝ) (r s : ℝ), 0 < r → r ≤ s →
      {z : Fin n → ℝ | len (z - y) ≤ s} ⊆ (euclidBall x R : Set (Fin n → ℝ)) →
      (essSup (fun z => (h z : EReal))
          (volume.restrict (euclidBall y r : Set (Fin n → ℝ)))).toReal -
        (essInf (fun z => (h z : EReal))
          (volume.restrict (euclidBall y r : Set (Fin n → ℝ)))).toReal ≤
      C * (r / s) ^ β *
        ((essSup (fun z => (h z : EReal))
            (volume.restrict (euclidBall y s : Set (Fin n → ℝ)))).toReal -
          (essInf (fun z => (h z : EReal))
            (volume.restrict (euclidBall y s : Set (Fin n → ℝ)))).toReal)) :
    ∃ h' : (Fin n → ℝ) → ℝ,
      h' =ᵐ[volume.restrict (euclidBall x R : Set (Fin n → ℝ))] h ∧
      (∀ y ∈ (euclidBall x R : Set (Fin n → ℝ)), ∃ d L : ℝ, 0 < d ∧ 0 ≤ L ∧
        euclidBall y d ≤ euclidBall x R ∧
        ∀ z ∈ (euclidBall y d : Set (Fin n → ℝ)), ∀ w ∈ (euclidBall y d : Set (Fin n → ℝ)),
          |h' z - h' w| ≤ L * len (z - w) ^ β) ∧
      ∀ y ∈ (euclidBall x R : Set (Fin n → ℝ)),
        Tendsto (fun t : ℝ => ⨍ z in (euclidBall y t : Set (Fin n → ℝ)), h z)
          (𝓝[>] 0) (𝓝 (h' y)) := by
  -- the hypotheses, in terms of `hd2Esup` and `hd2Einf`
  have hfin' : ∀ (y : Fin n → ℝ) (s : ℝ), 0 < s →
      {z : Fin n → ℝ | len (z - y) ≤ s} ⊆ (euclidBall x R : Set (Fin n → ℝ)) →
      (hd2Esup h y s ≠ ⊥ ∧ hd2Esup h y s ≠ ⊤) ∧
        (hd2Einf h y s ≠ ⊥ ∧ hd2Einf h y s ≠ ⊤) := hfin
  have hdec' : ∀ (y : Fin n → ℝ) (r s : ℝ), 0 < r → r ≤ s →
      {z : Fin n → ℝ | len (z - y) ≤ s} ⊆ (euclidBall x R : Set (Fin n → ℝ)) →
      (hd2Esup h y r).toReal - (hd2Einf h y r).toReal ≤
        C * (r / s) ^ β * ((hd2Esup h y s).toReal - (hd2Einf h y s).toReal) := hdecay
  -- (A) the mean over an admissible ball lies in its essential interval
  have hA : ∀ (y : Fin n → ℝ) (t : ℝ), 0 < t →
      {z : Fin n → ℝ | len (z - y) ≤ t} ⊆ (euclidBall x R : Set (Fin n → ℝ)) →
      (hd2Einf h y t).toReal ≤ ⨍ z in (euclidBall y t : Set (Fin n → ℝ)), h z ∧
        ⨍ z in (euclidBall y t : Set (Fin n → ℝ)), h z ≤ (hd2Esup h y t).toReal :=
    fun y t ht hK => HD2_mean_mem hloc ht hK (hfin' y t ht hK).1.2 (hfin' y t ht hK).2.1
  have hosc0 : ∀ (y : Fin n → ℝ) (t : ℝ), 0 < t →
      {z : Fin n → ℝ | len (z - y) ≤ t} ⊆ (euclidBall x R : Set (Fin n → ℝ)) →
      0 ≤ (hd2Esup h y t).toReal - (hd2Einf h y t).toReal := by
    intro y t ht hK
    have := hA y t ht hK
    linarith [this.1, this.2]
  -- (B) the essential intervals are nested
  have hB : ∀ (y : Fin n → ℝ) (t : ℝ) (y' : Fin n → ℝ) (t' : ℝ), 0 < t →
      {z : Fin n → ℝ | len (z - y) ≤ t} ⊆ (euclidBall x R : Set (Fin n → ℝ)) → 0 < t' →
      {z : Fin n → ℝ | len (z - y') ≤ t'} ⊆ (euclidBall x R : Set (Fin n → ℝ)) →
      (euclidBall y' t' : Set (Fin n → ℝ)) ⊆ euclidBall y t →
      (hd2Einf h y t).toReal ≤ (hd2Einf h y' t').toReal ∧
        (hd2Esup h y' t').toReal ≤ (hd2Esup h y t).toReal :=
    fun y t y' t' ht hK ht' hK' hsub =>
      ⟨EReal.toReal_le_toReal (HD2_einf_anti h hsub) (hfin' y t ht hK).2.1
          (hfin' y' t' ht' hK').2.2,
        EReal.toReal_le_toReal (HD2_esup_mono h hsub) (hfin' y' t' ht' hK').1.1
          (hfin' y t ht hK).1.2⟩
  -- (D) limits of means at points of an admissible ball lie in its essential interval
  have hD := HD2_limit_mem_interval hA hB
  -- (E) the decay, with `|C|` in place of `C`
  have hE : ∀ (y : Fin n → ℝ) (r s : ℝ), 0 < r → r ≤ s →
      {z : Fin n → ℝ | len (z - y) ≤ s} ⊆ (euclidBall x R : Set (Fin n → ℝ)) →
      (hd2Esup h y r).toReal - (hd2Einf h y r).toReal ≤
        |C| * (r / s) ^ β * ((hd2Esup h y s).toReal - (hd2Einf h y s).toReal) := by
    intro y r s hr hrs hK
    have hs : 0 < s := hr.trans_le hrs
    have h3 : 0 ≤ (r / s) ^ β := Real.rpow_nonneg (div_nonneg hr.le hs.le) _
    exact (hdec' y r s hr hrs hK).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_abs_self C) h3) (hosc0 y s hs hK))
  -- Step 1: the ball means converge at every point of `B(x, R)`
  have hconv : ∀ y ∈ (euclidBall x R : Set (Fin n → ℝ)), ∃ v : ℝ,
      Tendsto (fun t : ℝ => ⨍ u in (euclidBall y t : Set (Fin n → ℝ)), h u) (𝓝[>] 0)
        (𝓝 v) := by
    exact exists_tendsto_average_of_osc_decay hβ x R h hA hB hE
  have hlim : ∀ y ∈ (euclidBall x R : Set (Fin n → ℝ)),
      Tendsto (fun t : ℝ => ⨍ u in (euclidBall y t : Set (Fin n → ℝ)), h u) (𝓝[>] 0)
        (𝓝 (hd2Rep h y)) :=
    fun y hy => tendsto_nhds_limUnder (hconv y hy)
  refine ⟨hd2Rep h, ?_, ?_, hlim⟩
  · -- Step 2: `hd2Rep h = h` a.e. on `B(x, R)`, through a countable family of balls
    obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense (Fin n → ℝ)
    have : Countable D := hDc.to_subtype
    have hae : ∀ᵐ z ∂(volume : Measure (Fin n → ℝ)), ∀ i : D × ℚ,
        (0 < (i.2 : ℝ) ∧ {u : Fin n → ℝ | len (u - (i.1 : Fin n → ℝ)) ≤ (i.2 : ℝ)} ⊆
          (euclidBall x R : Set (Fin n → ℝ))) →
        z ∈ (euclidBall (i.1 : Fin n → ℝ) (i.2 : ℝ) : Set (Fin n → ℝ)) →
        (hd2Einf h i.1 i.2).toReal ≤ h z ∧ h z ≤ (hd2Esup h i.1 i.2).toReal := by
      rw [ae_all_iff]
      intro i
      by_cases hi : 0 < (i.2 : ℝ) ∧ {u : Fin n → ℝ | len (u - (i.1 : Fin n → ℝ)) ≤ (i.2 : ℝ)} ⊆
          (euclidBall x R : Set (Fin n → ℝ))
      · have h1 := HD2_ae_bounds h i.1 i.2 (hfin' _ _ hi.1 hi.2).1.2 (hfin' _ _ hi.1 hi.2).2.1
        rw [ae_restrict_iff' (euclidBall (i.1 : Fin n → ℝ) (i.2 : ℝ)).isOpen.measurableSet] at h1
        exact h1.mono fun z hz _ => hz
      · exact Eventually.of_forall fun z hi' => absurd hi' hi
    rw [EventuallyEq, ae_restrict_iff' (euclidBall x R).isOpen.measurableSet]
    filter_upwards [hae] with z hz hzΩ
    have hzx : len (z - x) < R := hzΩ
    refine eq_of_forall_dist_le fun ε hε => ?_
    obtain ⟨s0, hs0⟩ : ∃ s0 : ℝ, s0 = (R - len (z - x)) / 3 := ⟨_, rfl⟩
    have hs0pos : 0 < s0 := by rw [hs0]; linarith
    have hK2 : {u : Fin n → ℝ | len (u - z) ≤ 2 * s0} ⊆ (euclidBall x R : Set (Fin n → ℝ)) :=
      HD2_closedBall_subset_ball (by rw [hs0]; linarith)
    obtain ⟨ρ0, hρ0, hsmall⟩ := HD2_exists_small hβ |C| s0
      ((hd2Esup h z (2 * s0)).toReal - (hd2Einf h z (2 * s0)).toReal) hε
    obtain ⟨q, hq0, hq1⟩ := exists_rat_btwn (lt_min hρ0 hs0pos)
    have hqρ : (q : ℝ) < ρ0 := hq1.trans_le (min_le_left _ _)
    have hqs : (q : ℝ) < s0 := hq1.trans_le (min_le_right _ _)
    obtain ⟨c, hcD, hc⟩ := hDd.exists_mem_open (euclidBall z (q : ℝ)).isOpen
      ⟨z, by change len (z - z) < (q : ℝ); rw [HD2_len_sub_self]; exact hq0⟩
    have hcz : len (c - z) < q := hc
    have hzc : len (z - c) < q := by rw [PLaplace.len_sub_comm]; exact hcz
    have hKcs : {u : Fin n → ℝ | len (u - c) ≤ s0} ⊆ (euclidBall x R : Set (Fin n → ℝ)) :=
      (HD2_closedBall_subset (by linarith)).trans hK2
    have hKcq : {u : Fin n → ℝ | len (u - c) ≤ (q : ℝ)} ⊆ (euclidBall x R : Set (Fin n → ℝ)) :=
      (HD2_closedBall_subset (by rw [HD2_len_sub_self]; linarith)).trans hKcs
    have h1 : (hd2Einf h c q).toReal ≤ h z ∧ h z ≤ (hd2Esup h c q).toReal :=
      hz (⟨c, hcD⟩, q) ⟨hq0, hKcq⟩ hzc
    have h2 := hD c q z (hd2Rep h z) hq0 hKcq hzc (hlim z hzΩ)
    have hosc := hE c q s0 hq0 hqs.le hKcs
    have hmono := hB z (2 * s0) c s0 (by linarith) hK2 hs0pos hKcs
      (HD2_ball_subset (by linarith))
    have h3 : |C| * ((q : ℝ) / s0) ^ β * ((hd2Esup h c s0).toReal - (hd2Einf h c s0).toReal) ≤
        |C| * ((q : ℝ) / s0) ^ β *
          ((hd2Esup h z (2 * s0)).toReal - (hd2Einf h z (2 * s0)).toReal) :=
      mul_le_mul_of_nonneg_left (by linarith [hmono.1, hmono.2])
        (mul_nonneg (abs_nonneg C) (Real.rpow_nonneg (div_nonneg hq0.le hs0pos.le) _))
    have hsm := hsmall q hq0 hqρ
    rw [Real.dist_eq, abs_le]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  · -- Step 3: one local Hölder constant
    intro y hy
    have hyx : len (y - x) < R := hy
    obtain ⟨d, hd⟩ : ∃ d : ℝ, d = (R - len (y - x)) / 7 := ⟨_, rfl⟩
    have hdpos : 0 < d := by rw [hd]; linarith
    have hK6 : {u : Fin n → ℝ | len (u - y) ≤ 6 * d} ⊆ (euclidBall x R : Set (Fin n → ℝ)) :=
      HD2_closedBall_subset_ball (by rw [hd]; linarith)
    have hOsc := hosc0 y (6 * d) (by linarith) hK6
    have hL : 0 ≤ |C| * ((hd2Esup h y (6 * d)).toReal - (hd2Einf h y (6 * d)).toReal) /
        (2 * d) ^ β :=
      div_nonneg (mul_nonneg (abs_nonneg C) hOsc) (Real.rpow_nonneg (by linarith) _)
    have hBy : (euclidBall y d : Set (Fin n → ℝ)) ⊆ euclidBall x R :=
      HD2_ball_subset (by linarith)
    refine ⟨d, _, hdpos, hL, SetLike.coe_subset_coe.mp hBy, ?_⟩
    intro z hz w hw
    have hzy : len (z - y) < d := hz
    have hwy : len (w - y) < d := hw
    rcases eq_or_lt_of_le (PLaplace.len_nonneg (z - w)) with h0 | hpos
    · rw [HD2_eq_of_len_sub_eq_zero h0.symm, sub_self, abs_zero]
      exact mul_nonneg hL (Real.rpow_nonneg (PLaplace.len_nonneg _) _)
    · have hzw : len (z - w) < 2 * d := by
        linarith [PLaplace.len_sub_le z y w, PLaplace.len_sub_comm w y]
      have hr : 0 < 2 * len (z - w) := by linarith
      have hK4 : {u : Fin n → ℝ | len (u - z) ≤ 4 * d} ⊆ (euclidBall x R : Set (Fin n → ℝ)) :=
        (HD2_closedBall_subset (by linarith)).trans hK6
      have hKr : {u : Fin n → ℝ | len (u - z) ≤ 2 * len (z - w)} ⊆
          (euclidBall x R : Set (Fin n → ℝ)) :=
        (HD2_closedBall_subset (by rw [HD2_len_sub_self]; linarith)).trans hK4
      have hz' := hD z _ z _ hr hKr (by rw [HD2_len_sub_self]; exact hr)
        (hlim z (hBy hz))
      have hw' := hD z _ w _ hr hKr (by rw [PLaplace.len_sub_comm]; linarith)
        (hlim w (hBy hw))
      have hosc := hE z _ (4 * d) hr (by linarith) hK4
      have hmono := hB y (6 * d) z (4 * d) (by linarith) hK6 (by linarith) hK4
        (HD2_ball_subset (by linarith))
      have hcoef : |C| * (2 * len (z - w) / (4 * d)) ^ β =
          |C| / (2 * d) ^ β * len (z - w) ^ β := by
        rw [show 2 * len (z - w) / (4 * d) = len (z - w) / (2 * d) by
            rw [div_eq_div_iff (ne_of_gt (by linarith)) (ne_of_gt (by linarith))]; ring,
          Real.div_rpow (PLaplace.len_nonneg _) (by linarith)]
        ring
      have hnn : 0 ≤ |C| * (2 * len (z - w) / (4 * d)) ^ β :=
        mul_nonneg (abs_nonneg C) (Real.rpow_nonneg (div_nonneg hr.le (by linarith)) _)
      calc |hd2Rep h z - hd2Rep h w|
          ≤ (hd2Esup h z (2 * len (z - w))).toReal -
              (hd2Einf h z (2 * len (z - w))).toReal :=
            abs_sub_le_iff.mpr ⟨by linarith [hz'.2, hw'.1], by linarith [hz'.1, hw'.2]⟩
        _ ≤ |C| * (2 * len (z - w) / (4 * d)) ^ β *
              ((hd2Esup h z (4 * d)).toReal - (hd2Einf h z (4 * d)).toReal) := hosc
        _ ≤ |C| * (2 * len (z - w) / (4 * d)) ^ β *
              ((hd2Esup h y (6 * d)).toReal - (hd2Einf h y (6 * d)).toReal) :=
            mul_le_mul_of_nonneg_left (by linarith [hmono.1, hmono.2]) hnn
        _ = |C| * ((hd2Esup h y (6 * d)).toReal - (hd2Einf h y (6 * d)).toReal) /
              (2 * d) ^ β * len (z - w) ^ β := by
            rw [hcoef]; ring

end PLaplace.Positive

end
