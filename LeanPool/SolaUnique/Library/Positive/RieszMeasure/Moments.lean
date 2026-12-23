/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Library.Positive.UpperTruncation.Caps
public import LeanPool.SolaUnique.Library.Positive.UpperTruncation.FixedPoint
public import LeanPool.SolaUnique.Library.Positive.UpperTruncation.Defs
public import LeanPool.SolaUnique.Library.Sobolev.BallEmbedding.Defs
public import LeanPool.SolaUnique.Library.Measure.SignedRadon.Positive
public import LeanPool.SolaUnique.Library.Positive.WeakHarnack.Assembly
public import LeanPool.SolaUnique.Library.Sobolev.ScalarChain.Lipschitz
public import LeanPool.SolaUnique.Library.Sobolev.ACL.Defs
public import LeanPool.SolaUnique.Library.Positive.Weak.Defs
public import LeanPool.SolaUnique.Library.Positive.RieszMeasure.Defs
public import LeanPool.SolaUnique.Frozen.Basic.Dot
public import Mathlib.Data.EReal.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Measure.Regular

/-!
# Superharmonic functions are finite a.e. with local moments

For `2 < p < n`, `0 < ν ≤ Λ` and a structural strictly monotone field on the open `Q`, every
superharmonic `u` is finite a.e. on `Q`, and `fun x => (u x).toReal` lies in `Lᵗ(V)` for every
compactly contained open `V` and every `0 < t < n(p - 1)/(n - p)`
`PLaplace.Positive.finiteAE_locLp_of_bSuper`.

The proof: on a small ball `B(x, 2r) ⋐ Q` the function `u` is bounded below by a real `m`
(lower semicontinuity on a compact closed ball). The shifted caps `min(u, k + m) - m` are
nonnegative weak supersolutions (the upper truncation theorem), and the weak Harnack inequality
bounds their
`Lᵠ`-means on `B(x, r)` by the essential infimum of `u - m` there, uniformly in `k`. Hence on
each small ball either `u = ⊤` a.e., or `u` is finite a.e. with all subcritical moments
`SR2_local`. Both alternatives are open conditions, they exclude each other, and by the essential
lower envelope theorem a
finite point of `u` satisfies the second one; so the second one holds along every connected
component of `Q` (`SR2_good`). A compact `closure V ⊆ Q` is then covered by finitely many
balls.
-/

public section

open MeasureTheory Filter Topology
open scoped ContDiff

namespace PLaplace.Positive

section SR2_helpers

theorem SR2_mem_euclidBall {n : ℕ} (x : Fin n → ℝ) {r : ℝ} (hr : 0 < r) :
    x ∈ (euclidBall x r : Set (Fin n → ℝ)) := by
  change len (x - x) < r
  rw [sub_self]
  simpa [len, dot] using hr

theorem SR2_exists_euclidBall_subset {n : ℕ} {U : Set (Fin n → ℝ)} (hU : IsOpen U)
    {x : Fin n → ℝ} (hx : x ∈ U) :
    ∃ r : ℝ, 0 < r ∧ (euclidBall x r : Set (Fin n → ℝ)) ⊆ U := by
  obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.1 hU x hx
  exact ⟨ε, hε, (PLaplace.euclidBall_subset_ball x ε).trans hεU⟩

/-- The real version of a function lower semicontinuous on an open set is a.e. strongly
measurable on each subset. -/
theorem SR2_measurable_toReal {n : ℕ} {Q : TopologicalSpace.Opens (Fin n → ℝ)}
    {u : (Fin n → ℝ) → EReal} (hu : LowerSemicontinuousOn u (Q : Set (Fin n → ℝ)))
    {S : Set (Fin n → ℝ)} (hS : MeasurableSet S) (hSQ : S ⊆ Q) :
    AEStronglyMeasurable (fun y => (u y).toReal) (volume.restrict S) := by
  classical
  set w : (Fin n → ℝ) → EReal := fun y => if y ∈ (Q : Set (Fin n → ℝ)) then u y else ⊥ with hw
  have hlsc : LowerSemicontinuous w := by
    intro y c hc
    by_cases hy : y ∈ (Q : Set (Fin n → ℝ))
    · have hwy : w y = u y := ite_eq_left hy
      rw [hwy] at hc
      have h1 : ∀ᶠ z in 𝓝[(Q : Set (Fin n → ℝ))] y, c < u z := hu y hy c hc
      rw [nhdsWithin_eq_nhds.2 (Q.isOpen.mem_nhds hy)] at h1
      filter_upwards [h1, Q.isOpen.mem_nhds hy] with z hz hzQ
      rw [show w z = u z from ite_eq_left hzQ]
      exact hz
    · have hwy : w y = ⊥ := ite_eq_right hy
      rw [hwy] at hc
      exact absurd hc not_lt_bot
  have hmeas : Measurable fun y => (w y).toReal := hlsc.measurable.ereal_toReal
  refine hmeas.aestronglyMeasurable.congr ?_
  filter_upwards [ae_restrict_mem hS] with y hy
  change (w y).toReal = (u y).toReal
  rw [show w y = u y from ite_eq_left (hSQ hy)]

/-- The moment bound on one ball: below a real `m` on `B(x, 2r) ⊆ Q` and with essential
infimum below a real `M` on `B(x, r)`, the function `u` is finite a.e. on `B(x, r)` and its real
version is in `Lᵠ(B(x, r))` for `0 < q < n(p-1)/(n-p)`. -/
theorem SR2_moment {n : ℕ} {Q : TopologicalSpace.Opens (Fin n → ℝ)} {p ν Λ : ℝ}
    {b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    (hp : 2 < p ∧ p < (n : ℝ)) (hνΛ : 0 < ν ∧ ν ≤ Λ) (hb : StructureOn Q p ν Λ b)
    (hm : ∀ᵐ x ∂(volume.restrict (Q : Set (Fin n → ℝ))), ∀ ξ η : Fin n → ℝ, ξ ≠ η →
      0 < dot (b x ξ - b x η) (ξ - η))
    {u : (Fin n → ℝ) → EReal} (hu : IsSuperharmonic Q p b u) {x : Fin n → ℝ} {r m M : ℝ}
    (hr : 0 < r) (h2r : (euclidBall x (2 * r) : Set (Fin n → ℝ)) ⊆ Q)
    (hlow : ∀ y ∈ (euclidBall x (2 * r) : Set (Fin n → ℝ)), (m : EReal) ≤ u y)
    (hM : essInf u (volume.restrict (euclidBall x r : Set (Fin n → ℝ))) < M)
    {q : ℝ} (hq0 : 0 < q) (hqc : q < (n : ℝ) * (p - 1) / ((n : ℝ) - p)) :
    (∀ᵐ y ∂(volume.restrict (euclidBall x r : Set (Fin n → ℝ))), u y ≠ ⊤) ∧
      MemLp (fun y => (u y).toReal) (ENNReal.ofReal q)
        (volume.restrict (euclidBall x r : Set (Fin n → ℝ))) := by
  have hκ : 1 ≤ Λ / ν := by rw [le_div_iff₀ hνΛ.1]; linarith [hνΛ.2]
  obtain ⟨C, hC1, hWH⟩ := weakHarnack n p (Λ / ν) q hp hκ ⟨hq0, hqc⟩
  have hb' : StructureOn Q p ν (Λ / ν * ν) b := by rwa [div_mul_cancel₀ Λ hνΛ.1.ne']
  set B : Set (Fin n → ℝ) := (euclidBall x r : Set (Fin n → ℝ)) with hB
  have hBm : MeasurableSet B := (euclidBall x r).isOpen.measurableSet
  have hBQ : B ⊆ euclidBall x (2 * r) := PLaplace.euclidBall_mono x (by linarith)
  have hBfin : volume B < ⊤ :=
    (measure_mono (PLaplace.euclidBall_subset_ball x r)).trans_lt measure_ball_lt_top
  have hBpos : 0 < volume B :=
    (euclidBall x r).isOpen.measure_pos volume ⟨x, SR2_mem_euclidBall x hr⟩
  have hmK : ∀ k : ℕ, m ≤ (k : ℝ) + m := fun k => by
    linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  -- the shifted caps
  set v : ℕ → (Fin n → ℝ) → ℝ :=
    fun k y => (min (u y) (((k : ℝ) + m : ℝ) : EReal)).toReal + -m with hv
  have hv0 : ∀ k : ℕ, ∀ y ∈ (euclidBall x (2 * r) : Set (Fin n → ℝ)), 0 ≤ v k y := by
    intro k y hy
    have h1 : (m : EReal) ≤ min (u y) (((k : ℝ) + m : ℝ) : EReal) :=
      le_min (hlow y hy) (EReal.coe_le_coe_iff.2 (hmK k))
    rw [← PLaplace.coe_toReal_min_eq (hlow y hy) (hmK k), EReal.coe_le_coe_iff] at h1
    change 0 ≤ (min (u y) (((k : ℝ) + m : ℝ) : EReal)).toReal + -m
    linarith
  have hvmono : ∀ y ∈ (euclidBall x (2 * r) : Set (Fin n → ℝ)),
      Monotone fun k : ℕ => ENNReal.ofReal (max (v k y) 0 ^ q) := by
    intro y hy k l hkl
    have h1 : min (u y) (((k : ℝ) + m : ℝ) : EReal) ≤ min (u y) (((l : ℝ) + m : ℝ) : EReal) :=
      min_le_min_left _ (EReal.coe_le_coe_iff.2 (by
        have : (k : ℝ) ≤ l := Nat.cast_le.2 hkl
        linarith))
    rw [← PLaplace.coe_toReal_min_eq (hlow y hy) (hmK k), ← PLaplace.coe_toReal_min_eq (hlow y
        hy) (hmK l),
      EReal.coe_le_coe_iff] at h1
    have h2 : v k y ≤ v l y := by
      change (min (u y) (((k : ℝ) + m : ℝ) : EReal)).toReal + -m ≤
        (min (u y) (((l : ℝ) + m : ℝ) : EReal)).toReal + -m
      linarith
    exact ENNReal.ofReal_le_ofReal
      (Real.rpow_le_rpow (le_max_right _ _) (max_le_max h2 le_rfl) hq0.le)
  -- weak Harnack on each cap, uniformly in `k`
  have hWk : ∀ k : ℕ, IntegrableOn (fun y => max (v k y) 0 ^ q) B volume ∧
      ∫ y in B, max (v k y) 0 ^ q ≤ volume.real B * (C * (M - m)) ^ q := by
    intro k
    obtain ⟨G, hG⟩ := super_upperCap_of_bSuper hp hνΛ hb hm hu ((k : ℝ) + m)
    have hGs : IsSupersolution (euclidBall x (2 * r)) p b (v k) G :=
      PLaplace.isSupersolution_mono (PLaplace.isSupersolution_add_const hG (-m)) h2r
    obtain ⟨hint, mk, -, hmkE, hmean⟩ := hWH Q b ν hνΛ.1 hb' x r hr
      (SetLike.coe_subset_coe.1 h2r) (v k) G hGs
      ((ae_restrict_mem (euclidBall x (2 * r)).isOpen.measurableSet).mono
        fun y hy => hv0 k y hy)
    refine ⟨hint, ?_⟩
    have hmkM : mk ≤ M - m := by
      by_contra hlt
      rw [not_le] at hlt
      have hae : ∀ᵐ y ∂(volume.restrict B), (((M - m : ℝ)) : EReal) < (v k y : EReal) := by
        filter_upwards [ae_essInf_le (f := fun y => (v k y : EReal))
          (μ := volume.restrict B)] with y hy
        rw [hmkE] at hy
        exact (EReal.coe_lt_coe_iff.2 hlt).trans_le hy
      have hle : (M : EReal) ≤ essInf u (volume.restrict B) := by
        refine le_essInf_of_ae_le (M : EReal) ?_
        filter_upwards [hae, ae_restrict_mem hBm] with y hy hyB
        have hy2 := hBQ hyB
        rw [EReal.coe_lt_coe_iff] at hy
        have hy' : M - m < (min (u y) (((k : ℝ) + m : ℝ) : EReal)).toReal + -m := hy
        have h3 : (M : EReal) ≤ (((min (u y) (((k : ℝ) + m : ℝ) : EReal)).toReal : ℝ) : EReal) :=
          EReal.coe_le_coe_iff.2 (by linarith)
        rw [PLaplace.coe_toReal_min_eq (hlow y hy2) (hmK k)] at h3
        exact h3.trans (min_le_left _ _)
      exact absurd (hle.trans_lt hM) (lt_irrefl _)
    have hA0 : 0 ≤ ⨍ y in B, max (v k y) 0 ^ q := by
      rw [setAverage_eq, smul_eq_mul]
      exact mul_nonneg (inv_nonneg.2 measureReal_nonneg)
        (setIntegral_nonneg hBm fun y _ => Real.rpow_nonneg (le_max_right _ _) _)
    have hA : (⨍ y in B, max (v k y) 0 ^ q) ≤ (C * (M - m)) ^ q := by
      calc (⨍ y in B, max (v k y) 0 ^ q)
          = ((⨍ y in B, max (v k y) 0 ^ q) ^ (1 / q)) ^ q := by
            rw [← Real.rpow_mul hA0, one_div, inv_mul_cancel₀ hq0.ne', Real.rpow_one]
        _ ≤ (C * (M - m)) ^ q :=
            Real.rpow_le_rpow (Real.rpow_nonneg hA0 _)
              (hmean.trans (mul_le_mul_of_nonneg_left hmkM (by linarith))) hq0.le
    have hpos : 0 < volume.real B := by
      rw [measureReal_def]
      exact ENNReal.toReal_pos hBpos.ne' hBfin.ne
    rw [setAverage_eq, smul_eq_mul, inv_mul_le_iff₀ hpos] at hA
    exact hA
  -- monotone convergence in `k`
  set F : (Fin n → ℝ) → ENNReal := fun y => ⨆ k : ℕ, ENNReal.ofReal (max (v k y) 0 ^ q) with hF
  have hlint : ∫⁻ y in B, F y ≤ ENNReal.ofReal (volume.real B * (C * (M - m)) ^ q) := by
    rw [lintegral_iSup' (fun k => (hWk k).1.aemeasurable.ennreal_ofReal)]
    · refine iSup_le fun k => ?_
      rw [← ofReal_integral_eq_lintegral_ofReal (hWk k).1
        (Eventually.of_forall fun y => Real.rpow_nonneg (le_max_right _ _) _)]
      exact ENNReal.ofReal_le_ofReal (hWk k).2
    · filter_upwards [ae_restrict_mem hBm] with y hy
      exact hvmono y (hBQ hy)
  have hfin : ∀ᵐ y ∂(volume.restrict B), F y < ⊤ :=
    ae_lt_top' (AEMeasurable.iSup fun k => (hWk k).1.aemeasurable.ennreal_ofReal)
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hlint)
  have htop : ∀ᵐ y ∂(volume.restrict B), u y ≠ ⊤ := by
    filter_upwards [hfin] with y hy hyt
    have hk : ∀ k : ℕ, (k : ℝ) ^ q ≤ (F y).toReal := by
      intro k
      have hvk : v k y = k := by
        change (min (u y) (((k : ℝ) + m : ℝ) : EReal)).toReal + -m = k
        rw [hyt, min_eq_right le_top, EReal.toReal_coe]
        ring
      have h1 : ENNReal.ofReal (max (v k y) 0 ^ q) ≤ F y :=
        le_iSup (fun k => ENNReal.ofReal (max (v k y) 0 ^ q)) k
      rw [hvk, max_eq_left (Nat.cast_nonneg k)] at h1
      exact (ENNReal.ofReal_le_iff_le_toReal hy.ne).1 h1
    obtain ⟨k, hk'⟩ := (((tendsto_rpow_atTop hq0).comp
      tendsto_natCast_atTop_atTop).eventually_gt_atTop (F y).toReal).exists
    exact absurd (hk k) (not_le.2 hk')
  -- the moment
  have hmeasu : AEStronglyMeasurable (fun y => (u y).toReal) (volume.restrict B) :=
    SR2_measurable_toReal hu.2.2.2.1 hBm (hBQ.trans h2r)
  have hmeasg : AEStronglyMeasurable (fun y => (u y).toReal + -m) (volume.restrict B) :=
    hmeasu.add aestronglyMeasurable_const
  have hq' : ENNReal.ofReal q ≠ 0 := by
    rw [Ne, ENNReal.ofReal_eq_zero, not_le]
    exact hq0
  have hg : MemLp (fun y => (u y).toReal + -m) (ENNReal.ofReal q) (volume.restrict B) := by
    rw [memLp_iff, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top hq' ENNReal.ofReal_ne_top hmeasg,
      ENNReal.toReal_ofReal hq0.le]
    refine lt_of_le_of_lt (lintegral_mono_ae ?_) (hlint.trans_lt ENNReal.ofReal_lt_top)
    filter_upwards [htop, ae_restrict_mem hBm] with y hyt hyB
    obtain ⟨k, hk⟩ := exists_nat_ge ((u y).toReal - m)
    have hy2 := hBQ hyB
    have hle : u y ≤ (((k : ℝ) + m : ℝ) : EReal) := by
      rw [← EReal.coe_toReal hyt (hu.2.2.1 y (h2r hy2))]
      exact EReal.coe_le_coe_iff.2 (by linarith)
    have hvk : v k y = (u y).toReal + -m := by
      change (min (u y) (((k : ℝ) + m : ℝ) : EReal)).toReal + -m = (u y).toReal + -m
      rw [min_eq_left hle]
    have h0 : 0 ≤ (u y).toReal + -m := by
      rw [← hvk]
      exact hv0 k y hy2
    calc ‖(u y).toReal + -m‖ₑ ^ q = ENNReal.ofReal (max (v k y) 0 ^ q) := by
          rw [hvk, max_eq_left h0, Real.eNorm_eq_ofReal h0,
            ENNReal.ofReal_rpow_of_nonneg h0 hq0.le]
      _ ≤ F y := le_iSup (fun k => ENNReal.ofReal (max (v k y) 0 ^ q)) k
  have hfm : IsFiniteMeasure (volume.restrict B) := isFiniteMeasure_restrict.2 hBfin.ne
  refine ⟨htop, ?_⟩
  have e : (fun y => (u y).toReal) = (fun y => (u y).toReal + -m) + fun _ => m := by
    funext y
    simp
  rw [e]
  exact hg.add (memLp_const m)

/-- Local dichotomy: around each point of `Q` there is a ball in `Q` on which either `u = ⊤`
a.e., or `u` is finite a.e. with all subcritical moments. -/
theorem SR2_local {n : ℕ} {Q : TopologicalSpace.Opens (Fin n → ℝ)} {p ν Λ : ℝ}
    {b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    (hp : 2 < p ∧ p < (n : ℝ)) (hνΛ : 0 < ν ∧ ν ≤ Λ) (hb : StructureOn Q p ν Λ b)
    (hm : ∀ᵐ x ∂(volume.restrict (Q : Set (Fin n → ℝ))), ∀ ξ η : Fin n → ℝ, ξ ≠ η →
      0 < dot (b x ξ - b x η) (ξ - η))
    {u : (Fin n → ℝ) → EReal} (hu : IsSuperharmonic Q p b u) {x : Fin n → ℝ}
    (hx : x ∈ (Q : Set (Fin n → ℝ))) :
    ∃ r : ℝ, 0 < r ∧ (euclidBall x r : Set (Fin n → ℝ)) ⊆ Q ∧
      ((∀ᵐ y ∂(volume.restrict (euclidBall x r : Set (Fin n → ℝ))), u y = ⊤) ∨
        ((∀ᵐ y ∂(volume.restrict (euclidBall x r : Set (Fin n → ℝ))), u y ≠ ⊤) ∧
          ∀ t : ℝ, 0 < t → t < (n : ℝ) * (p - 1) / ((n : ℝ) - p) →
            MemLp (fun y => (u y).toReal) (ENNReal.ofReal t)
              (volume.restrict (euclidBall x r : Set (Fin n → ℝ))))) := by
  obtain ⟨ε, hε, hεQ⟩ := Metric.isOpen_iff.1 Q.isOpen x hx
  set r : ℝ := ε / 4 with hr_def
  have hr : 0 < r := by positivity
  have hKQ : Metric.closedBall x (2 * r) ⊆ (Q : Set (Fin n → ℝ)) :=
    (Metric.closedBall_subset_ball (by linarith)).trans hεQ
  obtain ⟨z, hz, hzmin⟩ := (hu.2.2.2.1.mono hKQ).exists_isMinOn
    ⟨x, Metric.mem_closedBall_self (by positivity)⟩ (isCompact_closedBall x (2 * r))
  obtain ⟨m, -, hmz⟩ :=
    EReal.lt_iff_exists_real_btwn.1 (bot_lt_iff_ne_bot.2 (hu.2.2.1 z (hKQ hz)))
  have h2r : (euclidBall x (2 * r) : Set (Fin n → ℝ)) ⊆ Metric.closedBall x (2 * r) :=
    (PLaplace.euclidBall_subset_ball x _).trans Metric.ball_subset_closedBall
  have hlow : ∀ y ∈ (euclidBall x (2 * r) : Set (Fin n → ℝ)), (m : EReal) ≤ u y := fun y hy =>
    hmz.le.trans (isMinOn_iff.1 hzmin y (h2r hy))
  refine ⟨r, hr, (PLaplace.euclidBall_mono x (by linarith)).trans (h2r.trans hKQ), ?_⟩
  by_cases hM : essInf u (volume.restrict (euclidBall x r : Set (Fin n → ℝ))) = ⊤
  · left
    filter_upwards [ae_essInf_le (f := u)
      (μ := volume.restrict (euclidBall x r : Set (Fin n → ℝ)))] with y hy
    rw [hM] at hy
    exact top_le_iff.1 hy
  · right
    obtain ⟨M, hM1, -⟩ := EReal.lt_iff_exists_real_btwn.1 (lt_top_iff_ne_top.2 hM)
    have hc : 0 < (n : ℝ) * (p - 1) / ((n : ℝ) - p) := by
      have h1 : 0 < (n : ℝ) - p := by linarith [hp.2]
      have h2 : 0 < (n : ℝ) := by linarith [hp.1, hp.2]
      have h3 : 0 < p - 1 := by linarith [hp.1]
      positivity
    refine ⟨(SR2_moment hp hνΛ hb hm hu hr (h2r.trans hKQ) hlow hM1 (q := (n : ℝ) * (p - 1) /
      ((n : ℝ) - p) / 2) (by positivity) (by linarith)).1, fun t ht0 htc => ?_⟩
    exact (SR2_moment hp hνΛ hb hm hu hr (h2r.trans hKQ) hlow hM1 ht0 htc).2

/-- Propagation along the components of `Q`: every point of `Q` has a ball in `Q` on which `u`
is finite a.e. with all subcritical moments. -/
theorem SR2_good {n : ℕ} {Q : TopologicalSpace.Opens (Fin n → ℝ)} {p ν Λ : ℝ}
    {b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    (hp : 2 < p ∧ p < (n : ℝ)) (hνΛ : 0 < ν ∧ ν ≤ Λ) (hb : StructureOn Q p ν Λ b)
    (hm : ∀ᵐ x ∂(volume.restrict (Q : Set (Fin n → ℝ))), ∀ ξ η : Fin n → ℝ, ξ ≠ η →
      0 < dot (b x ξ - b x η) (ξ - η))
    {u : (Fin n → ℝ) → EReal} (hu : IsSuperharmonic Q p b u) :
    ∀ x ∈ (Q : Set (Fin n → ℝ)), ∃ r : ℝ, 0 < r ∧ (euclidBall x r : Set (Fin n → ℝ)) ⊆ Q ∧
      (∀ᵐ y ∂(volume.restrict (euclidBall x r : Set (Fin n → ℝ))), u y ≠ ⊤) ∧
        ∀ t : ℝ, 0 < t → t < (n : ℝ) * (p - 1) / ((n : ℝ) - p) →
          MemLp (fun y => (u y).toReal) (ENNReal.ofReal t)
            (volume.restrict (euclidBall x r : Set (Fin n → ℝ))) := by
  set G : Set (Fin n → ℝ) := {x | ∃ r : ℝ, 0 < r ∧ (euclidBall x r : Set (Fin n → ℝ)) ⊆ Q ∧
      (∀ᵐ y ∂(volume.restrict (euclidBall x r : Set (Fin n → ℝ))), u y ≠ ⊤) ∧
        ∀ t : ℝ, 0 < t → t < (n : ℝ) * (p - 1) / ((n : ℝ) - p) →
          MemLp (fun y => (u y).toReal) (ENNReal.ofReal t)
            (volume.restrict (euclidBall x r : Set (Fin n → ℝ)))} with hG
  set H : Set (Fin n → ℝ) := {x | ∃ r : ℝ, 0 < r ∧ (euclidBall x r : Set (Fin n → ℝ)) ⊆ Q ∧
      ∀ᵐ y ∂(volume.restrict (euclidBall x r : Set (Fin n → ℝ))), u y = ⊤} with hH
  have hGo : IsOpen G := by
    rw [isOpen_iff_mem_nhds]
    rintro x ⟨r, hr, hrQ, hae, hLp⟩
    refine Filter.mem_of_superset
      ((euclidBall x r).isOpen.mem_nhds (SR2_mem_euclidBall x hr)) fun y hy => ?_
    obtain ⟨s, hs, hsub⟩ := SR2_exists_euclidBall_subset (euclidBall x r).isOpen hy
    have hmono : volume.restrict (euclidBall y s : Set (Fin n → ℝ)) ≤
        volume.restrict (euclidBall x r : Set (Fin n → ℝ)) := Measure.restrict_mono hsub le_rfl
    exact ⟨s, hs, hsub.trans hrQ, ae_mono hmono hae,
      fun t ht0 htc => (hLp t ht0 htc).mono_measure hmono⟩
  have hHo : IsOpen H := by
    rw [isOpen_iff_mem_nhds]
    rintro x ⟨r, hr, hrQ, hae⟩
    refine Filter.mem_of_superset
      ((euclidBall x r).isOpen.mem_nhds (SR2_mem_euclidBall x hr)) fun y hy => ?_
    obtain ⟨s, hs, hsub⟩ := SR2_exists_euclidBall_subset (euclidBall x r).isOpen hy
    have hmono : volume.restrict (euclidBall y s : Set (Fin n → ℝ)) ≤
        volume.restrict (euclidBall x r : Set (Fin n → ℝ)) := Measure.restrict_mono hsub le_rfl
    exact ⟨s, hs, hsub.trans hrQ, ae_mono hmono hae⟩
  have hdisj : Disjoint G H := by
    rw [Set.disjoint_left]
    rintro x ⟨r, hr, -, hae, -⟩ ⟨s, hs, -, hae'⟩
    have hrs : 0 < min r s := lt_min hr hs
    have h1 : volume.restrict (euclidBall x (min r s) : Set (Fin n → ℝ)) ≤
        volume.restrict (euclidBall x r : Set (Fin n → ℝ)) :=
      Measure.restrict_mono (PLaplace.euclidBall_mono x (min_le_left _ _)) le_rfl
    have h2 : volume.restrict (euclidBall x (min r s) : Set (Fin n → ℝ)) ≤
        volume.restrict (euclidBall x s : Set (Fin n → ℝ)) :=
      Measure.restrict_mono (PLaplace.euclidBall_mono x (min_le_right _ _)) le_rfl
    have hpos : volume (euclidBall x (min r s) : Set (Fin n → ℝ)) ≠ 0 :=
      ((euclidBall x (min r s)).isOpen.measure_pos volume
        ⟨x, SR2_mem_euclidBall x hrs⟩).ne'
    have := ae_restrict_neBot.2 hpos
    obtain ⟨y, hy, hy'⟩ :=
      ((hae.filter_mono (ae_mono h1)).and (hae'.filter_mono (ae_mono h2))).exists
    exact hy hy'
  have hcover : (Q : Set (Fin n → ℝ)) ⊆ G ∪ H := fun x hx => by
    obtain ⟨r, hr, hrQ, h | h⟩ := SR2_local hp hνΛ hb hm hu hx
    · exact Or.inr ⟨r, hr, hrQ, h⟩
    · exact Or.inl ⟨r, hr, hrQ, h.1, h.2⟩
  intro x hx
  obtain ⟨y, hyC, -, hyT⟩ := hu.2.2.2.2.1 x hx
  have hyQ : y ∈ (Q : Set (Fin n → ℝ)) := connectedComponentIn_subset _ _ hyC
  have hyG : y ∈ G := by
    rcases hcover hyQ with h | ⟨r, hr, hrQ, hae⟩
    · exact h
    · exfalso
      apply hyT
      have he := eq_lowerRep_of_bSuper hp hνΛ hb hm hu hyQ
      simp only at he
      rw [he]
      refine top_unique (le_iSup_of_le (⟨r, hr⟩ : {r : ℝ // 0 < r}) ?_)
      rw [Set.inter_eq_right.2 hrQ]
      refine le_essInf_of_ae_le ⊤ ?_
      filter_upwards [hae] with z hz
      exact hz.ge
  have hC : connectedComponentIn (Q : Set (Fin n → ℝ)) x ⊆ G :=
    IsPreconnected.subset_left_of_subset_union hGo hHo hdisj
      ((connectedComponentIn_subset _ _).trans hcover) ⟨y, hyC, hyG⟩
      isPreconnected_connectedComponentIn
  exact hC (mem_connectedComponentIn hx)

end SR2_helpers

/-- For `2 < p < n`, `0 < ν ≤ Λ`, a structural strictly monotone field on the open `Q`, every
superharmonic `u` is finite a.e. on `Q`, and its real version lies in `Lᵗ` on every compactly
contained open subset for every `0 < t < n(p - 1)/(n - p)`. -/
theorem finiteAE_locLp_of_bSuper {n : ℕ} {Q : TopologicalSpace.Opens (Fin n → ℝ)} {p ν Λ : ℝ}
    {b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    (hp : 2 < p ∧ p < (n : ℝ)) (hνΛ : 0 < ν ∧ ν ≤ Λ) (hb : StructureOn Q p ν Λ b)
    (hm : ∀ᵐ x ∂(volume.restrict (Q : Set (Fin n → ℝ))), ∀ ξ η : Fin n → ℝ, ξ ≠ η →
      0 < dot (b x ξ - b x η) (ξ - η))
    {u : (Fin n → ℝ) → EReal} (hu : IsSuperharmonic Q p b u) :
    (∀ᵐ x ∂(volume.restrict (Q : Set (Fin n → ℝ))), u x ≠ ⊥ ∧ u x ≠ ⊤) ∧
      ∀ t : ℝ, 0 < t → t < (n : ℝ) * (p - 1) / ((n : ℝ) - p) →
        ∀ V : TopologicalSpace.Opens (Fin n → ℝ), IsCompact (closure (V : Set (Fin n → ℝ))) →
          closure (V : Set (Fin n → ℝ)) ⊆ (Q : Set (Fin n → ℝ)) →
          MemLp (fun x => (u x).toReal) (ENNReal.ofReal t)
            (volume.restrict (V : Set (Fin n → ℝ))) := by
  have hgood := SR2_good hp hνΛ hb hm hu
  refine ⟨?_, fun t ht0 htc V hVc hVQ => ?_⟩
  · have h0 : volume ((Q : Set (Fin n → ℝ)) ∩ {y | u y = ⊤}) = 0 := by
      refine measure_null_of_locally_null _ fun x hx => ?_
      obtain ⟨r, hr, -, hae, -⟩ := hgood x hx.1
      refine ⟨((Q : Set (Fin n → ℝ)) ∩ {y | u y = ⊤}) ∩ euclidBall x r,
        inter_mem_nhdsWithin _ ((euclidBall x r).isOpen.mem_nhds (SR2_mem_euclidBall x hr)), ?_⟩
      rw [ae_restrict_iff' (euclidBall x r).isOpen.measurableSet] at hae
      rw [measure_eq_zero_iff_ae_notMem]
      filter_upwards [hae] with y hy hy'
      exact hy hy'.2 hy'.1.2
    have h1 : ∀ᵐ y ∂(volume.restrict (Q : Set (Fin n → ℝ))),
        y ∉ (Q : Set (Fin n → ℝ)) ∩ {y | u y = ⊤} :=
      ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.1 h0)
    filter_upwards [h1, ae_restrict_mem Q.isOpen.measurableSet] with y hy hyQ
    exact ⟨hu.2.2.1 y hyQ, fun h => hy ⟨hyQ, h⟩⟩
  · have key : MemLp (fun x => (u x).toReal) (ENNReal.ofReal t)
        (volume.restrict (closure (V : Set (Fin n → ℝ)))) := by
      refine IsCompact.induction_on hVc ?_ ?_ ?_ ?_
      · simp
      · intro s s' hss' hs'
        exact hs'.mono_measure (Measure.restrict_mono hss' le_rfl)
      · intro s s' hs hs'
        exact (hs.add_measure hs').mono_measure (Measure.restrict_union_le _ _)
      · intro x hx
        obtain ⟨r, hr, -, -, hLp⟩ := hgood x (hVQ hx)
        exact ⟨euclidBall x r, mem_nhdsWithin_of_mem_nhds
          ((euclidBall x r).isOpen.mem_nhds (SR2_mem_euclidBall x hr)), hLp t ht0 htc⟩
    exact key.mono_measure (Measure.restrict_mono subset_closure le_rfl)

end PLaplace.Positive

end
