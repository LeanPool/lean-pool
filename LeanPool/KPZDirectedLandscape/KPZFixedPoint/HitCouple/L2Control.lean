/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.KPZFixedPoint.HitTail.HitPushforward
public import LeanPool.KPZDirectedLandscape.KPZFixedPoint.HitTail.UniformCutoff
import LeanPool.KPZDirectedLandscape.KPZFixedPoint.FreeFactors.FixedCutoff
import LeanPool.KPZDirectedLandscape.KPZFixedPoint.HitCouple.CoreBoundaries
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.Topology.UniformSpace.HeineCantor

/-! Compact (L^2) bounds for the rank-one difference, including cemetery coordinates. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace KPZDirectedLandscape.KPZFixedPoint

/-- A cost on coupled hitting points measuring the discrepancy of the associated Fredholm factors.
A cost on coupled hitting points measuring the discrepancy of the associated Fredholm factors. -/
noncomputable def hitCoupleCost {k m : ℕ} (h : TASEP.PackedWedge k)
    (ε r : TASEP.Positive) (ξ b : Fin m → ℝ)
    (p : (Unit ⊕ HitPoint) × (Unit ⊕ HitPoint)) : ℝ :=
  let μ := fredholmMeasure b
  let A := Sum.elim (fun _ : Unit => 0) (packedHittingFactor h ε r ξ b)
  let B := Sum.elim (fun _ : Unit => 0) (fun q : HitPoint => packedFreeFactor h ε r ξ b q.1)
  let a := Sum.elim (fun _ : Unit => 0) (continuumHittingFactor h r ξ)
  let c := Sum.elim (fun _ : Unit => 0) (fun q : HitPoint => continuumFreeFactor h r ξ q.1)
  factorL2 μ (A p.1 - a p.2) * factorL2 μ (B p.1) +
    factorL2 μ (a p.2) * factorL2 μ (B p.1 - c p.2)

private theorem measurable_extend_zero {Y : Type*} [MeasurableSpace Y]
    {f : HitPoint → Y → ℝ} (hf : Measurable (fun p : HitPoint × Y => f p.1 p.2)) :
    Measurable (fun p : (Unit ⊕ HitPoint) × Y => Sum.elim (fun _ : Unit => 0) f p.1 p.2) := by
  let e := MeasurableEquiv.sumProdDistrib Unit HitPoint Y
  let g : Unit × Y ⊕ HitPoint × Y → ℝ := Sum.elim (fun _ => 0) (fun p => f p.1 p.2)
  have he := (measurable_const.sumElim hf : Measurable g).comp e.measurable
  convert he using 1
  funext p
  rcases p with ⟨p, y⟩
  cases p <;> rfl

private theorem rankOne_cost_measurable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure Y) [SFinite μ] {A B a c : X → Y → ℝ}
    (hA : Measurable (fun p : X × Y => A p.1 p.2)) (hB : Measurable (fun p : X × Y => B p.1 p.2))
    (ha : Measurable (fun p : X × Y => a p.1 p.2)) (hc : Measurable (fun p : X × Y => c p.1 p.2)) :
    Measurable (fun p : X × X =>
      factorL2 μ (A p.1 - a p.2) * factorL2 μ (B p.1) +
        factorL2 μ (a p.2) * factorL2 μ (B p.1 - c p.2)) := by
  have hp : Measurable (fun p : (X × X) × Y => (p.1.1, p.2)) :=
    (measurable_fst.comp measurable_fst).prodMk measurable_snd
  have hq : Measurable (fun p : (X × X) × Y => (p.1.2, p.2)) :=
    (measurable_snd.comp measurable_fst).prodMk measurable_snd
  have hAa : Measurable (fun p : (X × X) × Y => (A p.1.1 - a p.1.2) p.2) :=
    (hA.comp hp).sub (ha.comp hq)
  have hBc : Measurable (fun p : (X × X) × Y => (B p.1.1 - c p.1.2) p.2) :=
    (hB.comp hp).sub (hc.comp hq)
  exact ((packedHitTail_factorL2_measurable μ hAa).mul
    ((packedHitTail_factorL2_measurable μ hB).comp measurable_fst)).add
    (((packedHitTail_factorL2_measurable μ ha).comp measurable_snd).mul
      (packedHitTail_factorL2_measurable μ hBc))

theorem hitCouple_cost_measurable {k m : ℕ} (h : TASEP.PackedWedge k)
    (ε r : TASEP.Positive) (ξ b : Fin m → ℝ) :
    Measurable (hitCoupleCost h ε r ξ b) := by
  let : SigmaFinite (fredholmMeasure b) := Fredholm.sigmaFinite_fredholmMeasure b
  let Y := Fin m × ℝ
  let B (q : HitPoint) := packedFreeFactor h ε r ξ b q.1
  let c (q : HitPoint) := continuumFreeFactor h r ξ q.1
  let j (p : HitPoint × Y) : ℝ × Y := (p.1.1, p.2)
  have hj : Measurable j := (measurable_fst.comp measurable_fst).prodMk measurable_snd
  have hB : Measurable (fun p : HitPoint × Y => B p.1 p.2) := by
    change Measurable ((fun p : ℝ × Y => packedFreeFactor h ε r ξ b p.1 p.2) ∘ j)
    exact (packedHitTail_free_joint h ε r ξ b).comp hj
  have hc : Measurable (fun p : HitPoint × Y => c p.1 p.2) := by
    change Measurable ((fun p : ℝ × Y => continuumFreeFactor h r ξ p.1 p.2) ∘ j)
    exact (packedHitTail_continuum_free_joint h r ξ).comp hj
  have hB' := measurable_extend_zero (f := B) hB
  have hc' := measurable_extend_zero (f := c) hc
  have hA' := measurable_extend_zero (f := packedHittingFactor h ε r ξ b)
    (packedHitTail_hit_joint h ε r ξ b)
  have ha' := measurable_extend_zero (f := continuumHittingFactor h r ξ)
    (packedHitTail_continuum_hit_joint h r ξ)
  unfold hitCoupleCost
  exact rankOne_cost_measurable (fredholmMeasure b) hA' hB' ha' hc'

theorem hitCouple_cost_nonneg {k m : ℕ} (h : TASEP.PackedWedge k)
    (ε r : TASEP.Positive) (ξ b : Fin m → ℝ) (p : (Unit ⊕ HitPoint) × (Unit ⊕ HitPoint)) :
    0 ≤ hitCoupleCost h ε r ξ b p := by
  unfold hitCoupleCost factorL2
  positivity

private theorem factorL2_eq_lpNorm {Y : Type*} [MeasurableSpace Y] {μ : Measure Y} {f : Y → ℝ}
    (hf : AEStronglyMeasurable f μ) : factorL2 μ f = lpNorm f 2 μ := by
  rw [factorL2, lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by simp) hf]
  simp only [ENNReal.toReal_ofNat, Real.norm_eq_abs, Real.rpow_two, sq_abs, Real.sqrt_eq_rpow,
    one_div]

private theorem factorL2_dist {Y : Type*} [MeasurableSpace Y] {μ : Measure Y} {f g : Y → ℝ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    dist (hf.toLp f) (hg.toLp g) = factorL2 μ (f - g) := by
  rw [dist_eq_norm, ← MemLp.toLp_sub, Lp.norm_toLp, toReal_eLpNorm,
    factorL2_eq_lpNorm (hf.sub hg).aestronglyMeasurable]

private theorem factorL2_triangle {Y : Type*} [MeasurableSpace Y] {μ : Measure Y} {f g j : Y → ℝ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) (hj : MemLp j 2 μ) :
    factorL2 μ (f - j) ≤ factorL2 μ (f - g) + factorL2 μ (g - j) := by
  rw [← factorL2_dist hf hj, ← factorL2_dist hf hg, ← factorL2_dist hg hj]
  exact dist_triangle _ _ _

private theorem factorL2_nonneg {Y : Type*} [MeasurableSpace Y] (μ : Measure Y) (f : Y → ℝ) :
    0 ≤ factorL2 μ f := Real.sqrt_nonneg _

private theorem factorL2_zero {Y : Type*} [MeasurableSpace Y] (μ : Measure Y) :
    factorL2 μ 0 = 0 := by
  simp [factorL2]

private theorem factorL2_neg {Y : Type*} [MeasurableSpace Y] (μ : Measure Y) (f : Y → ℝ) :
    factorL2 μ (-f) = factorL2 μ f := by
  simp only [factorL2, Pi.neg_apply, neg_sq]

private theorem continuum_memLp {k m : ℕ} (h : TASEP.PackedWedge k)
    (r : TASEP.Positive) (ξ b : Fin m → ℝ) (p : HitPoint) :
    MemLp (continuumFreeFactor h r ξ p.1) 2 (fredholmMeasure b) ∧
      MemLp (continuumHittingFactor h r ξ p) 2 (fredholmMeasure b) := by
  let R := |p.1| + |p.2.1| + |p.2.2|
  have hR : 0 ≤ R := by dsimp [R]; positivity
  obtain ⟨C, hC, hbox⟩ := packedFactors_continuum_bounds h r ξ b R 1 hR zero_lt_one
  have hp := hbox p
    (by dsimp [R]; linarith [abs_nonneg p.2.1, abs_nonneg p.2.2])
    (by dsimp [R]; linarith [abs_nonneg p.1, abs_nonneg p.2.2])
    (by dsimp [R]; linarith [abs_nonneg p.1, abs_nonneg p.2.1])
  exact ⟨(packedFactors_norm_of_bound b zero_lt_one hC
      (continuumFreeFactor_measurable h r ξ p.1) fun u hu => (hp u hu).1).1,
    (packedFactors_norm_of_bound b zero_lt_one hC
      (continuumHittingFactor_measurable h r ξ p) fun u hu => (hp u hu).2).1⟩

private theorem continuum_modulus {k m : ℕ} (h : TASEP.PackedWedge k)
    (r : TASEP.Positive) (ξ b : Fin m → ℝ) (R α : ℝ) (hα : 0 < α) :
    ∃ d > 0, ∀ x ∈ Metric.closedBall (0 : HitPoint) R,
      ∀ y ∈ Metric.closedBall (0 : HitPoint) R, dist x y < d →
        factorL2 (fredholmMeasure b) (continuumFreeFactor h r ξ x.1 - continuumFreeFactor h r ξ y.1)
          +
        factorL2 (fredholmMeasure b) (continuumHittingFactor h r ξ x - continuumHittingFactor h r ξ
          y) ≤ α := by
  let F (p : HitPoint) := (continuum_memLp h r ξ b p).1.toLp (continuumFreeFactor h r ξ p.1)
  let G (p : HitPoint) := (continuum_memLp h r ξ b p).2.toLp (continuumHittingFactor h r ξ p)
  have hF (x y : HitPoint) : dist (F x) (F y) = _ :=
    factorL2_dist (continuum_memLp h r ξ b x).1 (continuum_memLp h r ξ b y).1
  have hG (x y : HitPoint) : dist (G x) (G y) = _ :=
    factorL2_dist (continuum_memLp h r ξ b x).2 (continuum_memLp h r ξ b y).2
  have hcont : Continuous fun p => (F p, G p) := continuous_iff_continuousAt.2 fun p =>
    tendsto_iff_dist_tendsto_zero.2 <| squeeze_zero (fun _ => dist_nonneg)
      (fun q => by
        rw [Prod.dist_eq, hF, hG]
        exact max_le (le_add_of_nonneg_right (factorL2_nonneg _ _))
          (le_add_of_nonneg_left (factorL2_nonneg _ _)))
      (continuumAiryFactors_continuous_L2 h r ξ b p)
  obtain ⟨d, hd, hclose⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_closedBall (0 : HitPoint) R).uniformContinuousOn_of_continuous hcont.continuousOn)
    (α / 2) (by positivity)
  refine ⟨d, hd, fun x hx y hy hxy => ?_⟩
  have hh := hclose x hx y hy hxy
  rw [Prod.dist_eq, hF, hG, max_lt_iff] at hh
  linarith only [hh.1, hh.2]

private theorem core_coords {R : ℝ} {p : HitPoint} (hp : p ∈ hitCore R) :
    |p.1| ≤ R ∧ |p.2.1| ≤ R ∧ |p.2.2| ≤ R :=
  ⟨hp.1.le, hp.2.1.le, hp.2.2.le⟩

private theorem core_closedBall {R : ℝ} {p : HitPoint} (hp : p ∈ hitCore R) :
    p ∈ Metric.closedBall (0 : HitPoint) R := by
  rw [hitCouple_core_eq_ball] at hp
  exact Metric.ball_subset_closedBall hp

/-- A fixed bound handles unmatched hits, while close pairs have arbitrarily small cost. -/
theorem hitCouple_cost_control {k m : ℕ} (h : TASEP.PackedWedge k)
    (r : TASEP.Positive) (ξ b : Fin m → ℝ) (R : ℝ) (hR : 0 ≤ R) :
    ∃ M > 0, ∀ e > 0, ∃ d > 0, ∀ᶠ ε in positiveAtZero,
      (∀ x ∈ hitCore R, 0 ≤ x.2.1 → ∀ y ∈ hitCore R, dist x y < d →
        hitCoupleCost h ε r ξ b (Sum.inr x, Sum.inr y) ≤ e) ∧
      (∀ x ∈ hitCore R, 0 ≤ x.2.1 →
        hitCoupleCost h ε r ξ b (Sum.inr x, Sum.inl ()) ≤ M) ∧
      (∀ y ∈ hitCore R, hitCoupleCost h ε r ξ b (Sum.inl (), Sum.inr y) ≤ M) := by
  let μ := fredholmMeasure b
  obtain ⟨A, c, hA, hc, hmesh⟩ := packedFactors_mesh_envelope h r ξ b R hR
  obtain ⟨B, hB, hcont⟩ := packedFactors_continuum_bounds h r ξ b R c hR hc
  let N := factorL2 μ (packedFactorsEnvelope b c)
  have hN : 0 ≤ N := factorL2_nonneg _ _
  let C := 1 + A * N + B * N
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C * C, mul_pos hC hC, fun e he => ?_⟩
  let α := e / (2 * C)
  have hα : 0 < α := by dsimp [α]; positivity
  obtain ⟨d, hd, hclose⟩ := continuum_modulus h r ξ b R α hα
  refine ⟨d, hd, ?_⟩
  filter_upwards [hmesh, packedAiryFactors_compact_L2 h r ξ b R α hR hα] with ε hm hdiff
  have hpack (x : HitPoint) (hx : x ∈ hitCore R) (ht : 0 ≤ x.2.1) :
      factorL2 μ (packedFreeFactor h ε r ξ b x.1) ≤ C ∧
      factorL2 μ (packedHittingFactor h ε r ξ b x) ≤ C := by
    obtain ⟨hx₁, hx₂, hx₃⟩ := core_coords hx
    have hh := hm x hx₁ ht ((le_abs_self _).trans hx₂) hx₃
    have hbnd : A * N ≤ C := by dsimp [C]; linarith only [mul_nonneg hB hN]
    exact ⟨(packedFactors_norm_of_bound b hc hA (packedFreeFactor_measurable h ε r ξ b x.1)
      (fun u hu => (hh u hu).1)).2.trans hbnd,
      (packedFactors_norm_of_bound b hc hA (packedHittingFactor_measurable h ε r ξ b x)
        (fun u hu => (hh u hu).2)).2.trans hbnd⟩
  have hcont' (x : HitPoint) (hx : x ∈ hitCore R) :
      factorL2 μ (continuumFreeFactor h r ξ x.1) ≤ C ∧
      factorL2 μ (continuumHittingFactor h r ξ x) ≤ C := by
    obtain ⟨hx₁, hx₂, hx₃⟩ := core_coords hx
    have hh := hcont x hx₁ hx₂ hx₃
    have hbnd : B * N ≤ C := by dsimp [C]; linarith only [mul_nonneg hA hN]
    exact ⟨(packedFactors_norm_of_bound b hc hB (continuumFreeFactor_measurable h r ξ x.1)
      (fun u hu => (hh u hu).1)).2.trans hbnd,
      (packedFactors_norm_of_bound b hc hB (continuumHittingFactor_measurable h r ξ x)
        (fun u hu => (hh u hu).2)).2.trans hbnd⟩
  refine ⟨?_, ?_, ?_⟩
  · intro x hx ht y hy hxy
    obtain ⟨hx₁, hx₂, hx₃⟩ := core_coords hx
    obtain ⟨hF, hG, hf, hg, herror⟩ := hdiff x hx₁ ht ((le_abs_self _).trans hx₂) hx₃
    have hmod := hclose x (core_closedBall hx) y (core_closedBall hy) hxy
    have hL := factorL2_triangle hG hg (continuum_memLp h r ξ b y).2
    have hR' := factorL2_triangle hF hf (continuum_memLp h r ξ b y).1
    dsimp only [hitCoupleCost, Sum.elim_inr]
    calc
      _ ≤ factorL2 μ (packedHittingFactor h ε r ξ b x - continuumHittingFactor h r ξ y) * C +
          factorL2 μ (packedFreeFactor h ε r ξ b x.1 - continuumFreeFactor h r ξ y.1) * C := by
        exact add_le_add (mul_le_mul_of_nonneg_left (hpack x hx ht).1 (factorL2_nonneg _ _))
          ((mul_le_mul_of_nonneg_right (hcont' y hy).2 (factorL2_nonneg _ _)).trans_eq (mul_comm _
            _))
      _ ≤ (2 * α) * C := by
        rw [← add_mul]
        apply mul_le_mul_of_nonneg_right _ hC.le
        linarith only [hL, hR', herror, hmod]
      _ = e := by dsimp [α]; field_simp
  · intro x hx ht
    simp only [hitCoupleCost, Sum.elim_inr, Sum.elim_inl, sub_zero, factorL2_zero, zero_mul,
      add_zero]
    exact mul_le_mul (hpack x hx ht).2 (hpack x hx ht).1 (factorL2_nonneg _ _) hC.le
  · intro y hy
    simp only [hitCoupleCost, Sum.elim_inr, Sum.elim_inl, factorL2_zero, mul_zero, zero_add,
      zero_sub, factorL2_neg]
    exact mul_le_mul (hcont' y hy).2 (hcont' y hy).1 (factorL2_nonneg _ _) hC.le

end KPZDirectedLandscape.KPZFixedPoint
