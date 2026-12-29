/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Library.Potential.WolffUpper.Estimate.TestingAndLocalBounds
public import LeanPool.SolaUnique.Library.Potential.WolffUpper.Estimate.SobolevLevelBounds
public import LeanPool.SolaUnique.Library.Potential.WolffUpper.Estimate.DirichletProblem
public import LeanPool.SolaUnique.Library.Potential.WolffUpper.Estimate.LevelFlux
public import LeanPool.SolaUnique.Library.Potential.WolffUpper.Estimate.LevelIncrement
public import LeanPool.SolaUnique.Library.Potential.WolffUpper.Estimate.PositivePart
public import LeanPool.SolaUnique.Library.Potential.WolffUpper.Estimate.AnnularReplacement
public import LeanPool.SolaUnique.Library.Potential.WolffUpper.Estimate.QuantilesAndAnnuli
public import LeanPool.SolaUnique.Library.Potential.WolffUpper.Estimate.FixedDepth
public import LeanPool.SolaUnique.Library.Potential.WolffUpper.CompactInf
public import LeanPool.SolaUnique.Library.Potential.ObstacleApproximation.Balls
public import LeanPool.SolaUnique.Library.Potential.ObstacleApproximation.Approximation

/-!
# The upper Wolff estimate

Obstacle approximation and weak continuity of the Riesz measures pass
the fixed-depth estimate to a superharmonic function and its Wolff potential.
-/

public section

open MeasureTheory Filter Topology

namespace PLaplace

section PassageToTheLimit

/-- The centre lies in every closed ball around it of nonnegative radius. -/
theorem WU2_len_sub_self {n : ℕ} (x : Fin n → ℝ) : len (x - x) = 0 := by
  rw [sub_self]
  simp only [len, dot, Pi.zero_apply, mul_zero, Finset.sum_const_zero, Real.sqrt_zero]

/-- The final comparison: with `S ≤ k₀ W`, `k₀ ≥ 1`, `C ≥ 0`,
`C (ι + S) ≤ (C k₀) (ι + W)` in `EReal`. -/
theorem WU2_final_le (ι S W : ENNReal) (C k0 : ℝ) (hC : 0 ≤ C) (hk0 : 1 ≤ k0)
    (hS : S ≤ ENNReal.ofReal k0 * W) :
    ((ENNReal.ofReal C * (ι + S) : ENNReal) : EReal) ≤
      ((C * k0 : ℝ) : EReal) * ((ι : EReal) + (W : EReal)) := by
  have hCk : ((C * k0 : ℝ) : EReal) = ((ENNReal.ofReal (C * k0) : ENNReal) : EReal) := by
    rw [EReal.coe_ennreal_ofReal, max_eq_left (by nlinarith)]
  rw [hCk, ← EReal.coe_ennreal_add, ← EReal.coe_ennreal_mul]
  refine EReal.coe_ennreal_le_coe_ennreal_iff.2 ?_
  have hι : ι ≤ ENNReal.ofReal k0 * ι := le_mul_of_one_le_left zero_le
    (ENNReal.one_le_ofReal.2 hk0)
  rw [ENNReal.ofReal_mul hC]
  calc ENNReal.ofReal C * (ι + S) ≤
        ENNReal.ofReal C * (ENNReal.ofReal k0 * ι + ENNReal.ofReal k0 * W) := by gcongr
    _ = ENNReal.ofReal C * ENNReal.ofReal k0 * (ι + W) := by ring

/-- The reduction of the upper Wolff estimate to the fixed-depth estimate: given `wu2FixedDepth n
p ν Λ C`, the estimate
`u(x) ≤ C' (inf_{B(x,R)} u + W^μ(x, 2R))` holds with `C' = C · 2 (2^{n-p})^{1/(p-1)}`. -/
theorem WU2_of_fixedDepth {n : ℕ} (p : ℝ) (hp : 2 < p) (hpn : p < (n : ℝ)) (ν Λ C : ℝ)
    (hC : 1 ≤ C) (hfd : wu2FixedDepth n p ν Λ C) :
    ∃ C' : ℝ, 1 ≤ C' ∧ ∀ (Q : TopologicalSpace.Opens (Fin n → ℝ))
      (b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)), Positive.StructureOn Q p ν Λ b →
      (∀ᵐ x ∂(volume.restrict (Q : Set (Fin n → ℝ))), ∀ ξ η : Fin n → ℝ, ξ ≠ η →
        0 < dot (b x ξ - b x η) (ξ - η)) →
      ∀ (x : Fin n → ℝ) (R : ℝ), 0 < R → euclidBall x (3 * R) ≤ Q →
      ∀ (u : (Fin n → ℝ) → EReal) (μ : Measure (euclidBall x (3 * R))),
        Positive.IsSuperharmonic (euclidBall x (3 * R)) p b u →
        Positive.IsRieszMeasure (euclidBall x (3 * R)) b u μ →
        (∀ y ∈ (euclidBall x (3 * R) : Set (Fin n → ℝ)), 0 ≤ u y) →
        u x ≤ (C' : EReal) * ((⨅ y : (euclidBall x R : Set (Fin n → ℝ)), u y) +
          (wolff p (by linarith) (μ.map Subtype.val) x (2 * R) : EReal)) := by
  have hp1 : 1 < p := by linarith
  set k0 : ℝ := 2 * ((2 : ℝ) ^ ((n : ℝ) - p)) ^ (1 / (p - 1)) with hk0def
  have hk0 : 1 ≤ k0 := by
    have he : 0 ≤ 1 / (p - 1) := by
      have : 0 < p - 1 := by linarith
      positivity
    have h1 : 1 ≤ ((2 : ℝ) ^ ((n : ℝ) - p)) ^ (1 / (p - 1)) :=
      Real.one_le_rpow (Real.one_le_rpow (by norm_num) (by linarith)) he
    rw [hk0def]
    linarith
  refine ⟨C * k0, by nlinarith, ?_⟩
  intro Q b hb hbm x R hR hTQ u μ hu hμ hpos
  have hC0 : 0 ≤ C := by linarith
  -- the ball `D = B(x, 5R/2)`, whose closure lies in `T = B(x, 3R)`
  have hDT : {y : Fin n → ℝ | len (y - x) ≤ 5 * R / 2} ⊆
      (euclidBall x (3 * R) : Set (Fin n → ℝ)) := fun y hy => by
    have hy' : len (y - x) ≤ 5 * R / 2 := hy
    change len (y - x) < 3 * R
    linarith
  have hDsub : (euclidBall x (5 * R / 2) : Set (Fin n → ℝ)) ⊆
      {y : Fin n → ℝ | len (y - x) ≤ 5 * R / 2} := fun y (hy : len (y - x) < 5 * R / 2) =>
    show len (y - x) ≤ 5 * R / 2 from hy.le
  have hDQ : (euclidBall x (5 * R / 2) : Set (Fin n → ℝ)) ⊆ (Q : Set (Fin n → ℝ)) :=
    (hDsub.trans hDT).trans hTQ
  have hbD := PLaplace.structureOn_mono hb hDQ
  have hbmD := ae_restrict_of_ae_restrict_of_subset hDQ hbm
  have hBD : ∀ t : ℝ, t ≤ R → {y : Fin n → ℝ | len (y - x) ≤ t} ⊆
      (euclidBall x (5 * R / 2) : Set (Fin n → ℝ)) := fun t ht y hy => by
    have hy' : len (y - x) ≤ t := hy
    change len (y - x) < 5 * R / 2
    linarith
  have hBRD : (euclidBall x R : Set (Fin n → ℝ)) ⊆ (euclidBall x (5 * R / 2) : Set _) :=
    fun y (hy : len (y - x) < R) => hBD R le_rfl (show len (y - x) ≤ R from hy.le)
  -- step 1: the increasing obstacle approximation on `D`
  obtain ⟨ν', Λ', hν', hΛ', hbT, hbmT⟩ := hu.1
  have : Fact (1 ≤ p) := ⟨hp1.le⟩
  obtain ⟨ψ, h, m, -, -, hsol, hmono, hvague, hnn⟩ :=
    exists_monotone_obstacleApprox p hp hpn ν' Λ' hν' hΛ' (euclidBall x (3 * R)) b hbT hbmT
      u μ hu hμ x (5 * R / 2) (by positivity) hDT
  have hnn' := hnn fun y hy => hpos y (hDT hy)
  have : ∀ j, IsLocallyFiniteMeasure (m j) := fun j => (hsol j).2.2.2.2.2.2.1
  have : IsLocallyFiniteMeasure μ := hμ.2.2.1
  have hmonoE : ∀ y ∈ (euclidBall x (5 * R / 2) : Set (Fin n → ℝ)),
      Monotone (fun j => (h j y : EReal)) :=
    fun y hy i k hik => EReal.coe_le_coe_iff.2 ((hmono y hy).1 hik)
  have hhu : ∀ j, ∀ y ∈ (euclidBall x (5 * R / 2) : Set (Fin n → ℝ)), (h j y : EReal) ≤ u y :=
    fun j y hy => (hmonoE y hy).ge_of_tendsto (hmono y hy).2 j
  -- the limit measure `μ ↾ D` on `D`, a finite measure
  set νD : Measure (euclidBall x (5 * R / 2)) :=
    Measure.comap Subtype.val (μ.map Subtype.val) with hνD
  have hemb : MeasurableEmbedding (Subtype.val : euclidBall x (5 * R / 2) → Fin n → ℝ) :=
    MeasurableEmbedding.subtypeVal (euclidBall x (5 * R / 2)).isOpen.measurableSet
  have hcl : ∀ t : ℝ, MeasurableSet {y : Fin n → ℝ | len (y - x) ≤ t} := fun t =>
    (isClosed_le (PLaplace.continuous_len_sub x) continuous_const).measurableSet
  have hμBc : μ.map Subtype.val {y : Fin n → ℝ | len (y - x) ≤ 5 * R / 2} < ⊤ := by
    rw [Measure.map_apply measurable_subtypeVal (hcl _)]
    exact (PLaplace.isCompact_preimage _ x _ hDT).measure_lt_top
  have : IsFiniteMeasure νD := ⟨by
    rw [hνD, hemb.comap_apply, Set.image_univ, Subtype.range_coe]
    exact (measure_mono hDsub).trans_lt hμBc⟩
  have hνDmap : ∀ t : ℝ, t ≤ R → νD.map Subtype.val {y : Fin n → ℝ | len (y - x) ≤ t} =
      μ.map Subtype.val {y : Fin n → ℝ | len (y - x) ≤ t} := by
    intro t ht
    rw [hνD, hemb.map_comap, Measure.restrict_apply (hcl t), Subtype.range_coe,
      Set.inter_eq_left.2 (hBD t ht)]
  -- the infimum over `B(x, R)`
  set I : EReal := ⨅ y : (euclidBall x R : Set (Fin n → ℝ)), u y with hIdef
  have hI0 : 0 ≤ I := le_iInf fun y => hpos y (hDT (hDsub (hBRD y.property)))
  -- steps 2 and 3: at fixed depth `N`, pass `j → ∞`
  have key : ∀ N : ℕ,
      (⨅ y : ({y : Fin n → ℝ | len (y - x) ≤ R / 2 ^ N} : Set (Fin n → ℝ)), u y) ≤
        ((ENNReal.ofReal C * (I.toENNReal + ∑ k ∈ Finset.range (N + 1),
          wu2Term p (μ.map Subtype.val) x (R / 2 ^ k)) : ENNReal) : EReal) := by
    intro N
    have hRN' : R / 2 ^ N ≤ R := div_le_self hR.le (one_le_pow₀ (by norm_num))
    have hKD := hBD (R / 2 ^ N) hRN'
    have hKne : ({y : Fin n → ℝ | len (y - x) ≤ R / 2 ^ N} : Set (Fin n → ℝ)).Nonempty :=
      ⟨x, show len (x - x) ≤ R / 2 ^ N by rw [WU2_len_sub_self]; positivity⟩
    have htend := tendsto_iInf_of_monotone_on_compact _ (PLaplace.isCompact_euclidClosedBall x
        _) hKne
      (fun j y => (h j y : EReal)) u
      (fun j => (continuous_coe_real_ereal.comp_continuousOn
        ((hsol j).2.1.mono hKD)).lowerSemicontinuousOn)
      (fun y hy => hmonoE y (hKD hy)) (fun y hy => (hmono y (hKD hy)).2)
    refine WU2_le_of_tendsto _ _ I (fun j => ⨅ y : (euclidBall x R : Set (Fin n → ℝ)),
        (h j y : EReal))
      (fun j => ∑ k ∈ Finset.range (N + 1), wu2Term p ((m j).map Subtype.val) x (R / 2 ^ k))
      _ C hC0 htend ?_ ?_ ?_ ?_
    · exact fun j => le_iInf fun y => EReal.coe_nonneg.2 (hnn' j y (hBRD y.property))
    · exact fun j => iInf_mono fun y => hhu j y (hBRD y.property)
    · refine WU2_limsup_sum_le (N + 1)
        (fun k j => (m j).map Subtype.val {y : Fin n → ℝ | len (y - x) ≤ R / 2 ^ k})
        (fun k => μ.map Subtype.val {y : Fin n → ℝ | len (y - x) ≤ R / 2 ^ k})
        (fun k t => (t / ENNReal.ofReal (R / 2 ^ k) ^ ((n : ℝ) - p)) ^ (1 / (p - 1)))
        (fun k => (WU2_term_fn p hp1 _ (by positivity)).1)
        (fun k => (WU2_term_fn p hp1 _ (by positivity)).2) fun k _ => ?_
      have hRk : R / 2 ^ k ≤ R := div_le_self hR.le (one_le_pow₀ (by norm_num))
      rw [← hνDmap _ hRk]
      exact (ball_bounds_of_vague _ m νD hvague x _ (by positivity) (hBD _ hRk)).2
    · exact fun j => hfd b x R hR hbD hbmD (h j) (m j) (hsol j).2.1 (hsol j).2.2.1
        (hsol j).2.2.2.1 (hsol j).2.2.2.2 (hnn' j) N
  -- compare the dyadic sum with the Wolff potential
  have hfinal : ∀ N : ℕ,
      (⨅ y : ({y : Fin n → ℝ | len (y - x) ≤ R / 2 ^ N} : Set (Fin n → ℝ)), u y) ≤
        ((C * k0 : ℝ) : EReal) * (I + (wolff p hp1 (μ.map Subtype.val) x (2 * R) : EReal)) := by
    intro N
    refine (key N).trans ?_
    conv_rhs => rw [← EReal.coe_toENNReal hI0]
    exact WU2_final_le _ _ _ C k0 hC0 hk0
      (WU2_sum_le_wolff p hp1 hpn (μ.map Subtype.val) x N R hR)
  -- step 4: shrink the closed balls to the centre by lower semicontinuity
  have hxT : x ∈ (euclidBall x (3 * R) : Set (Fin n → ℝ)) := by
    change len (x - x) < 3 * R
    rw [WU2_len_sub_self]
    positivity
  refine le_of_forall_lt_imp_le_of_dense fun c hc => ?_
  have hev := hu.2.2.2.1 x hxT c hc
  rw [(euclidBall x (3 * R)).isOpen.nhdsWithin_eq hxT] at hev
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (R / ε) (by norm_num : (1 : ℝ) < 2)
  have hRN : R / 2 ^ N < ε := by
    rw [div_lt_iff₀ hε] at hN
    rw [div_lt_iff₀ (by positivity)]
    linarith
  refine le_trans ?_ (hfinal N)
  refine le_iInf fun y => (hball ?_).le
  exact (WU2_dist_le_len y x).trans_lt (lt_of_le_of_lt y.property hRN)

end PassageToTheLimit

/-- For `2 < p < n` and `ν, Λ > 0` there is `C = C(n, p, ν, Λ) ≥ 1` such that for every open `Q`,
structural strictly monotone field `b` on `Q`, ball `T = B(x, 3R) ≤ Q`, `R > 0`, and nonnegative
superharmonic `u` on `T` with its Riesz measure `μ` on `T`:
`u(x) ≤ C (inf_{B(x,R)} u + W^μ(x, 2R))` in `EReal`. -/
theorem exists_value_le_inf_add_wolff {n : ℕ} (p : ℝ) (hp : 2 < p) (hpn : p < (n : ℝ))
    (ν Λ : ℝ) (hν : 0 < ν) (hΛ : 0 < Λ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (Q : TopologicalSpace.Opens (Fin n → ℝ))
      (b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)), Positive.StructureOn Q p ν Λ b →
      (∀ᵐ x ∂(volume.restrict (Q : Set (Fin n → ℝ))), ∀ ξ η : Fin n → ℝ, ξ ≠ η →
        0 < dot (b x ξ - b x η) (ξ - η)) →
      ∀ (x : Fin n → ℝ) (R : ℝ), 0 < R → euclidBall x (3 * R) ≤ Q →
      ∀ (u : (Fin n → ℝ) → EReal) (μ : Measure (euclidBall x (3 * R))),
        Positive.IsSuperharmonic (euclidBall x (3 * R)) p b u →
        Positive.IsRieszMeasure (euclidBall x (3 * R)) b u μ →
        (∀ y ∈ (euclidBall x (3 * R) : Set (Fin n → ℝ)), 0 ≤ u y) →
        u x ≤ (C : EReal) * ((⨅ y : (euclidBall x R : Set (Fin n → ℝ)), u y) +
          (wolff p (by linarith) (μ.map Subtype.val) x (2 * R) : EReal)) := by
  obtain ⟨C, hC, hfd⟩ := WU2_exists_fixedDepth p hp hpn ν Λ hν hΛ
  exact WU2_of_fixedDepth p hp hpn ν Λ C hC (show wu2FixedDepth n p ν Λ C from hfd)

end PLaplace

end
