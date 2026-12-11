/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.Busemann.Topology.PairedEvaluationMeasurability
public import LeanPool.LPPCommonDirection.Busemann.Topology.PairedTraceLimits
public import LeanPool.LPPCommonDirection.Busemann.Frozen.StrongExistence.Definitions.SkorokhodRealization
public import LeanPool.LPPCommonDirection.LPP_Foundations.Statements.WeightMoments
import LeanPool.LPPCommonDirection.Busemann.Geometry.CoalescingTiltTimeIndex
import LeanPool.LPPCommonDirection.Busemann.Process.MonotoneCocycleLimitAux
import LeanPool.LPPCommonDirection.ProbabilityBasics.Analysis.CountableSidedSampleSet
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable

/-!
# Joint evaluation of paired paths

Countable one-sided samples approximate evaluation of a paired path at a varying time. This
gives joint measurability while preserving forward measurability in the directional construction
supporting the joint measurability in Theorem A.1(3) of arXiv:1908.09040v3.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology

namespace LPP.GeodesicGeometry

private theorem exists_measurable_sided_samples
    {S : Set ℝ} (D : Set {u : ℝ // u ∈ S}) (hD : D.Countable)
    (hne : D.Nonempty) (right : Bool)
    (hside : ∀ t : {u : ℝ // u ∈ S}, t ∉ D →
      t ∈ closure (D ∩ if right then Ioi t else Iio t)) :
    ∃ q : ℕ → {u : ℝ // u ∈ S} → D,
      (∀ n, Measurable (q n)) ∧
      (∀ t, t ∈ D → ∀ n, (q n t).val = t) ∧
      (∀ t, t ∉ D → ∀ n,
        (q n t).val ∈ if right then Ioi t else Iio t) ∧
      ∀ t, Tendsto (fun n => (q n t).val) atTop (𝓝 t) := by
  classical
  let T := {u : ℝ // u ∈ S}
  let : Countable D := hD.to_subtype
  let : Encodable D := Encodable.ofCountable D
  obtain ⟨d, hd⟩ := hne
  let e : ℕ → D := fun n => (Encodable.decode (α := D) n).getD ⟨d, hd⟩
  have he : Function.Surjective e := Encodable.surjective_decode_getD D ⟨d, hd⟩
  let P (n : ℕ) (t : T) (k : ℕ) : Prop :=
    (t ∈ D ∧ (e k).val = t) ∨
    (t ∉ D ∧ (e k).val ∈ (if right then Ioi t else Iio t) ∧
      dist t (e k).val < 1 / ((n : ℝ) + 1))
  -- Take the first enumerated sample on the requested side in a shrinking ball.
  have hex (n : ℕ) (t : T) : ∃ k, P n t k := by
    by_cases ht : t ∈ D
    · obtain ⟨k, hk⟩ := he ⟨t, ht⟩
      exact ⟨k, Or.inl ⟨ht, congrArg Subtype.val hk⟩⟩
    · obtain ⟨s, hs, hdist⟩ := Metric.mem_closure_iff.mp (hside t ht)
        (1 / ((n : ℝ) + 1)) (by positivity)
      obtain ⟨k, hk⟩ := he ⟨s, hs.1⟩
      refine ⟨k, Or.inr ⟨ht, ?_, ?_⟩⟩
      · simpa only [hk] using hs.2
      · simpa only [hk] using hdist
  have hP (n k : ℕ) : MeasurableSet {t : T | P n t k} := by
    have hSideMeas : MeasurableSet
        {t : T | (e k).val ∈ (if right then Ioi t else Iio t)} := by
      cases right
      · exact measurableSet_lt measurable_const measurable_subtype_coe
      · exact measurableSet_lt measurable_subtype_coe measurable_const
    exact ((hD.measurableSet).inter
      (measurableSet_eq_fun measurable_const measurable_id)).union
      ((hD.measurableSet.compl).inter (hSideMeas.inter
        (measurableSet_lt (measurable_id.dist measurable_const) measurable_const)))
  let q : ℕ → T → D := fun n t => e (Nat.find (hex n t))
  have hq (n : ℕ) (t : T) : P n t (Nat.find (hex n t)) := Nat.find_spec (hex n t)
  refine ⟨q, ?_, ?_, ?_, ?_⟩
  · intro n
    exact (measurable_of_countable e).comp (measurable_find (hex n) (hP n))
  · intro t ht n
    exact ((hq n t).resolve_right (fun h => h.1 ht)).2
  · intro t ht n
    exact ((hq n t).resolve_left (fun h => ht h.1)).2.1
  · intro t
    -- The distance bound proves convergence independently of the trace being evaluated.
    have hdist (n : ℕ) : dist (q n t).val t ≤ 1 / ((n : ℝ) + 1) := by
      rcases hq n t with h | h
      · change dist (e (Nat.find (hex n t))).val t ≤ _
        rw [h.2, dist_self]
        positivity
      · exact (dist_comm t _ ▸ h.2.2).le
    apply tendsto_iff_dist_tendsto_zero.mpr
    exact squeeze_zero (fun n => dist_nonneg) hdist
      tendsto_one_div_add_atTop_nhds_zero_nat

/-- Joint time and path evaluation of both traces is measurable. This is the
varying-time ingredient in the Strong Existence construction, supporting
the joint measurability in Theorem A.1(3) of arXiv:1908.09040v3. -/
theorem measurable_joint_evalMinus_evalPlus
    (S : Set ℝ) (J : Type*) [Countable J] (hS : IsClosed S) (j : J) :
    Measurable (fun p : {u : ℝ // u ∈ S} × LPP.Busemann.PairedSkorokhodPath S J =>
      LPP.Busemann.evalMinus p.2 p.1 j) ∧
    Measurable (fun p : {u : ℝ // u ∈ S} × LPP.Busemann.PairedSkorokhodPath S J =>
      LPP.Busemann.evalPlus p.2 p.1 j) := by
  classical
  let T := {u : ℝ // u ∈ S}
  rcases isEmpty_or_nonempty T with hEmpty | hNonempty
  · let : IsEmpty T := hEmpty
    exact ⟨measurable_of_empty _, measurable_of_empty _⟩
  obtain ⟨D, hD, hSides⟩ := ProbabilityBasics.exists_countable_sided_sample_set S
  have hDne : D.Nonempty := by
    by_contra hn
    have hDe : D = ∅ := not_nonempty_iff_eq_empty.mp hn
    obtain ⟨t⟩ := hNonempty
    have ht : t ∉ D := by simp only [hDe, mem_empty_iff_false, not_false_eq_true]
    have hc := (hSides t ht).1
    simp only [hDe, empty_inter, closure_empty, mem_empty_iff_false] at hc
  let : Countable D := hD.to_subtype
  have hOneSide (right : Bool) :
      Measurable (fun p : T × LPP.Busemann.PairedSkorokhodPath S J =>
        if right then LPP.Busemann.evalPlus p.2 p.1 j
        else LPP.Busemann.evalMinus p.2 p.1 j) := by
    obtain ⟨q, hqMeas, hqConstant, hqSide, hqTendsto⟩ :=
      exists_measurable_sided_samples D hD hDne right (by
        intro t ht
        cases right
        · exact (hSides t ht).1
        · exact (hSides t ht).2)
    let E (t : T) (f : LPP.Busemann.PairedSkorokhodPath S J) : ℝ :=
      if right then LPP.Busemann.evalPlus f t j else LPP.Busemann.evalMinus f t j
    -- Fixed sampled times are measurable; their countable selection remains measurable.
    have hSample : Measurable
        (fun p : D × LPP.Busemann.PairedSkorokhodPath S J => E p.1.val p.2) := by
      apply measurable_from_prod_countable_right
      intro t
      cases right
      · exact (LPP.Busemann.measurable_evalMinus_evalPlus S J hS t.val j).1
      · exact (LPP.Busemann.measurable_evalMinus_evalPlus S J hS t.val j).2
    have hApprox (n : ℕ) : Measurable
        (fun p : T × LPP.Busemann.PairedSkorokhodPath S J => E (q n p.1).val p.2) :=
      hSample.comp (((hqMeas n).comp measurable_fst).prodMk measurable_snd)
    -- Relative one-sided continuity identifies the pointwise limit at omitted times.
    apply measurable_of_tendsto_metrizable hApprox
    apply tendsto_pi_nhds.mpr
    intro p
    by_cases ht : p.1 ∈ D
    · simpa only [hqConstant p.1 ht] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => E p.1 p.2) atTop (𝓝 (E p.1 p.2)))
    · have hWithin : Tendsto (fun n => (q n p.1).val) atTop
          (𝓝[if right then Ioi p.1 else Iio p.1] p.1) :=
        tendsto_nhdsWithin_iff.mpr
          ⟨hqTendsto p.1, Filter.Eventually.of_forall (hqSide p.1 ht)⟩
      have hTrace : Tendsto
          (fun t => if right then LPP.Busemann.evalPlus p.2 t
            else LPP.Busemann.evalMinus p.2 t)
          (𝓝[if right then Ioi p.1 else Iio p.1] p.1)
          (𝓝 (if right then LPP.Busemann.evalPlus p.2 p.1
            else LPP.Busemann.evalMinus p.2 p.1)) := by
        cases right
        · exact (LPP.Busemann.pairedPath_oneSidedLimits_of_compactGraph p.2 p.1).1.1
        · exact (LPP.Busemann.pairedPath_oneSidedLimits_of_compactGraph p.2 p.1).2.2
      have hScalar := (continuous_apply j).tendsto _ |>.comp (hTrace.comp hWithin)
      cases right <;> exact hScalar
  exact ⟨hOneSide false, hOneSide true⟩

end LPP.GeodesicGeometry

namespace LPP.GeodesicGeometry

open LPPDifferentiability LPPStatements LPP.Busemann
open scoped ENNReal

/-- Reconstruct either branch from countably many fixed-tilt forward fields.
The Strong Existence construction's common paired realization identifies the
result at every tilt on one event. This preserves exact forward measurability
while supplying the joint measurability in Theorem A.1(3) of
arXiv:1908.09040v3. -/
theorem exists_jointly_measurable_forward_branch
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : NotAPointMass μ)
    (hmoment : HasAbsoluteMomentAbove μ 2)
    (Bm Bp : StrongField μ) (hAgreement : BranchAgreement μ Bm Bp)
    (hClass : ForwardCoalescingClass μ Bm Bp)
    (hRealization : SkorokhodRealization μ Bm Bp) (right : Bool) :
    ∃ C : StrongField μ,
      (∀ h, IsForwardMeasurable (C h)) ∧
      (∀ x y, Measurable (fun p : CoalescingTilt μ × Environment => C p.1 x y p.2)) ∧
      ∀ᵐ ω ∂environmentLaw μ, ∀ h x y,
        C h x y ω = if right then Bp h x y ω else Bm h x y ω := by
  classical
  rcases isEmpty_or_nonempty (CoalescingTilt μ) with hEmpty | hNonempty
  · let : IsEmpty (CoalescingTilt μ) := hEmpty
    refine ⟨Bm, fun h => isEmptyElim h, fun _ _ => measurable_of_empty _, ?_⟩
    exact Filter.Eventually.of_forall (fun _ h => isEmptyElim h)
  let T := {t : ℝ // t ∈ timeSet μ}
  have hPreimage (t : T) : ∃ h : CoalescingTilt μ, timeIndex μ h = t := by
    obtain ⟨h, hh⟩ := t.property
    exact ⟨h, Subtype.ext hh.symm⟩
  let κ : T → CoalescingTilt μ := fun t => Classical.choose (hPreimage t)
  have hκ (t : T) : timeIndex μ (κ t) = t := Classical.choose_spec (hPreimage t)
  have hκIndex (h : CoalescingTilt μ) : κ (timeIndex μ h) = h :=
    (timeIndex_isEmbedding μ hμ hmoment).injective (hκ _)
  have hTimeMeas : Measurable (timeIndex μ) :=
    (timeIndex_isEmbedding μ hμ hmoment).continuous.measurable
  obtain ⟨D, hD, hSides⟩ := ProbabilityBasics.exists_countable_sided_sample_set (timeSet μ)
  have hDne : D.Nonempty := by
    by_contra hn
    have hDe : D = ∅ := not_nonempty_iff_eq_empty.mp hn
    obtain ⟨h⟩ := hNonempty
    have ht : timeIndex μ h ∉ D := by simp only [hDe, mem_empty_iff_false, not_false_eq_true]
    have hc := (hSides (timeIndex μ h) ht).1
    simp only [hDe, empty_inter, closure_empty, mem_empty_iff_false] at hc
  let : Countable D := hD.to_subtype
  obtain ⟨q, hqMeas, hqConstant, hqSide, hqTendsto⟩ :=
    exists_measurable_sided_samples D hD hDne right (by
      intro t ht
      cases right
      · exact (hSides t ht).1
      · exact (hSides t ht).2)
  let C : StrongField μ := fun h x y ω =>
    limUnder atTop (fun n => Bm (κ (q n (timeIndex μ h)).val) x y ω)
  -- Only fixed-tilt forward fields enter each limit, even at exceptional environments.
  have hForward (h : CoalescingTilt μ) : IsForwardMeasurable (C h) :=
    isForwardMeasurable_limUnder
      (fun n => Bm (κ (q n (timeIndex μ h)).val))
      (fun n => (hClass _).2.2.2)
  have hJoint (x y : Lattice) :
      Measurable (fun p : CoalescingTilt μ × Environment => C p.1 x y p.2) := by
    have hSample : Measurable (fun p : D × Environment => Bm (κ p.1.val) x y p.2) := by
      apply measurable_from_prod_countable_right
      intro d
      have hSection : Measurable (fun ω : Environment => ((x, y), ω)) :=
        measurable_const.prodMk measurable_id
      exact ((hClass (κ d.val)).2.1.1.1).comp hSection
    exact (StronglyMeasurable.limUnder (fun n =>
      (hSample.comp ((((hqMeas n).comp hTimeMeas).comp measurable_fst).prodMk
        measurable_snd)).stronglyMeasurable)).measurable
  -- Agreement is intersected over the countable samples, never over all tilts.
  have hSampleAgreement : ∀ᵐ ω ∂environmentLaw μ, ∀ d : D, ∀ x y,
      Bm (κ d.val) x y ω = Bp (κ d.val) x y ω :=
    ae_all_iff.mpr (fun d => hAgreement (κ d.val))
  obtain ⟨_, Φ, _hΦ, hRealized⟩ := hRealization
  refine ⟨C, hForward, hJoint, ?_⟩
  filter_upwards [hRealized, hSampleAgreement] with ω hω ha
  intro h x y
  let t := timeIndex μ h
  have hConv : Tendsto
      (fun n => Bm (κ (q n t).val) x y ω) atTop
      (𝓝 (if right then Bp h x y ω else Bm h x y ω)) := by
    by_cases ht : t ∈ D
    · have hValue : Bm h x y ω = if right then Bp h x y ω else Bm h x y ω := by
        cases right
        · rfl
        · change Bm h x y ω = Bp h x y ω
          have hv := ha ⟨t, ht⟩ x y
          change Bm (κ (timeIndex μ h)) x y ω = Bp (κ (timeIndex μ h)) x y ω at hv
          rw [hκIndex] at hv
          exact hv
      have hSequence : (fun n => Bm (κ (q n t).val) x y ω) =
          (fun _ : ℕ => Bm h x y ω) := by
        funext n
        rw [hqConstant t ht n]
        change Bm (κ (timeIndex μ h)) x y ω = Bm h x y ω
        rw [hκIndex]
      rw [hSequence, ← hValue]
      exact tendsto_const_nhds
    · have hWithin : Tendsto (fun n => (q n t).val) atTop
          (𝓝[if right then Ioi t else Iio t] t) :=
        tendsto_nhdsWithin_iff.mpr
          ⟨hqTendsto t, Filter.Eventually.of_forall (hqSide t ht)⟩
      have hTrace : Tendsto (evalMinus (Φ ω))
          (𝓝[if right then Ioi t else Iio t] t)
          (𝓝 (if right then evalPlus (Φ ω) t else evalMinus (Φ ω) t)) := by
        cases right
        · exact (pairedPath_oneSidedLimits_of_compactGraph (Φ ω) t).1.1
        · exact (pairedPath_oneSidedLimits_of_compactGraph (Φ ω) t).2.1
      have hScalar := (continuous_apply (x, y)).tendsto _ |>.comp (hTrace.comp hWithin)
      have hValues (n : ℕ) : evalMinus (Φ ω) (q n t).val (x, y) =
          Bm (κ (q n t).val) x y ω := by
        have hv := (hω (κ (q n t).val) x y).1
        rw [hκ] at hv
        exact hv
      cases right
      · change Tendsto (fun n => evalMinus (Φ ω) (q n t).val (x, y)) atTop
          (𝓝 (evalMinus (Φ ω) t (x, y))) at hScalar
        simp only [hValues] at hScalar
        rw [(hω h x y).1] at hScalar
        exact hScalar
      · change Tendsto (fun n => evalMinus (Φ ω) (q n t).val (x, y)) atTop
          (𝓝 (evalPlus (Φ ω) t (x, y))) at hScalar
        simp only [hValues] at hScalar
        rw [(hω h x y).2] at hScalar
        exact hScalar
  exact hConv.limUnder_eq

end LPP.GeodesicGeometry
