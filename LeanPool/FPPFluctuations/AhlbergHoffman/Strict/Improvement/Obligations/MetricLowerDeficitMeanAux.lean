/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.MetricLowerDeficitProb
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.MI.AllPairs.Geometry

/-!
# Helpers for `metric_lowerDeficit_mean`

* `deficit`: the maximal positive lower deficit of the box of side `C₁ n` about `a` over
metric-graph pairs;
* `deficit_le_bound`: the deterministic bound `μ_max · 4 C₁ n` (nonnegativity of passage times);
* `deficit_le_of_good`: off the failure event for the lattice vertices of the box enlarged by one
lattice step,
  the deficit is at most `t + 2 μ_max` (trimming the partial end traversals);
* `lintegral_deficit_le`: the expectation is at most `t + 2 μ_max + μ_max · 4 C₁ n · P(failure)`;
* `main`: the conclusion of `metric_lowerDeficit_mean`, from `metric_lowerDeficit_prob` with `2 C₁`
and `k = 1`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement.MetricLowerDeficitMeanAux

open AhlbergHoffman.Strict

/-- The maximal positive lower deficit over metric-graph pairs of the box of side `C₁ n` about `a`.
-/
noncomputable def deficit (μ : PlaneNorm) (C₁ : ℝ) (n : ℕ) (a : Plane) (ω : Config) : ℝ≥0∞ :=
  ⨆ xy : {xy : MetricGraphPoint × MetricGraphPoint //
        (∀ i : Fin 2, |xy.1.val i - a i| ≤ C₁ * n) ∧ (∀ i : Fin 2, |xy.2.val i - a i| ≤ C₁ * n)},
    ENNReal.ofReal (μ.val (xy.val.2.val - xy.val.1.val) -
        (metricGraphPassageTime ω xy.val.1 xy.val.2 : ℝ))

/-- The event that some pair of lattice vertices of the box of radius `r` about `a` has a lower
deficit `t`.
-/
def badEvent (μ : PlaneNorm) (r : ℝ) (a : Plane) (t : ℝ) : Set Config :=
  {ω | ∃ x y : ℤ × ℤ, (∀ i : Fin 2, |toPlane x i - a i| ≤ r) ∧ (∀ i : Fin 2, |toPlane y i - a i| ≤
    r) ∧
    (passageTime ω x y : ℝ) < μ.val (toPlane y - toPlane x) - t}

/-- An endpoint of an edge carrying a point of a box of radius `R` lies in the box of radius `R +
1`.
-/
theorem endpoint_near {x : MetricGraphPoint} (r : MetricGraph.Representation x) {u : ℤ × ℤ}
    (hu : u = r.startVertex ∨ u = r.endVertex) {a : Plane} {R : ℝ}
    (hx : ∀ i : Fin 2, |x.val i - a i| ≤ R) : ∀ i : Fin 2, |toPlane u i - a i| ≤ R + 1 := by
  intro i
  have hd := AllPairs.representation_endpoint_l1_le r hu
  have hc : |x.val i - toPlane u i| ≤ 1 := by
    change |x.val 0 - toPlane u 0| + |x.val 1 - toPlane u 1| ≤ 1 at hd
    fin_cases i
    · change |x.val 0 - toPlane u 0| ≤ 1
      linarith only [hd, abs_nonneg (x.val 1 - toPlane u 1)]
    · change |x.val 1 - toPlane u 1| ≤ 1
      linarith only [hd, abs_nonneg (x.val 0 - toPlane u 0)]
  have h1 := hx i
  rw [abs_le] at hc h1 ⊢
  constructor <;> linarith [hc.1, hc.2, h1.1, h1.2]

/-- Two reals within `r` of `a` are within `2 r` of each other. -/
theorem abs_sub_le_two {u v a r : ℝ} (hu : |u - a| ≤ r) (hv : |v - a| ≤ r) : |v - u| ≤ 2 * r := by
  rw [abs_le] at hu hv ⊢
  constructor <;> linarith [hu.1, hu.2, hv.1, hv.2]

/-- The deterministic bound on the deficit: `T ≥ 0` and `μ ≤ μ_max |·|₁`. -/
theorem deficit_le_bound (μ : PlaneNorm) (C₁ : ℝ) (n : ℕ) (a : Plane) (ω : Config) :
    deficit μ C₁ n a ω ≤ ENNReal.ofReal (muMax μ * (4 * C₁ * n)) := by
  refine iSup_le fun xy => ENNReal.ofReal_le_ofReal ?_
  have hM := AllPairs.muMax_nonneg μ
  have hT : (0 : ℝ) ≤ (metricGraphPassageTime ω xy.val.1 xy.val.2 : ℝ) := NNReal.coe_nonneg _
  have h0 := abs_sub_le_two (xy.property.1 0) (xy.property.2 0)
  have h1 := abs_sub_le_two (xy.property.1 1) (xy.property.2 1)
  have hl1 : planeL1 (xy.val.2.val - xy.val.1.val) ≤ 4 * C₁ * n := by
    change |xy.val.2.val 0 - xy.val.1.val 0| + |xy.val.2.val 1 - xy.val.1.val 1| ≤ _
    linarith only [h0, h1]
  have hmu := (AllPairs.seminorm_le_muMax μ (xy.val.2.val - xy.val.1.val)).trans
    (mul_le_mul_of_nonneg_left hl1 hM)
  linarith only [hmu, hT]

/-- Off the failure event for the vertices of the enlarged box, the deficit is at most `t + 2
μ_max`.
-/
theorem deficit_le_of_good (μ : PlaneNorm) (C₁ : ℝ) (n : ℕ) (a : Plane) (ω : Config) {t : ℝ}
    (ht : 0 ≤ t)
    (hgood : ∀ u v : ℤ × ℤ, (∀ i : Fin 2, |toPlane u i - a i| ≤ C₁ * n + 1) →
      (∀ i : Fin 2, |toPlane v i - a i| ≤ C₁ * n + 1) →
      μ.val (toPlane v - toPlane u) - t ≤ (passageTime ω u v : ℝ)) :
    deficit μ C₁ n a ω ≤ ENNReal.ofReal (t + 2 * muMax μ) := by
  refine iSup_le fun xy => ENNReal.ofReal_le_ofReal ?_
  have hlow := AllPairs.metricGraph_lower_of_vertex_lower μ ω (MetricGraph.representation xy.val.1)
    (MetricGraph.representation xy.val.2) ht fun u v hu hv =>
      hgood u v (endpoint_near _ hu xy.property.1) (endpoint_near _ hv xy.property.2)
  linarith only [hlow]

/-- The expectation of the deficit is at most `t + 2 μ_max` plus the deterministic bound times the
failure
probability of the enlarged box (radius `2 C₁ n ≥ C₁ n + 1`). -/
theorem lintegral_deficit_le {P : Measure Config} [IsProbabilityMeasure P] (μ : PlaneNorm) (C₁ : ℝ)
    (n : ℕ) (a : Plane) {t : ℝ} (ht : 0 ≤ t) (hn : 1 ≤ C₁ * n) :
    ∫⁻ ω, deficit μ C₁ n a ω ∂P ≤ ENNReal.ofReal (t + 2 * muMax μ) +
      ENNReal.ofReal (muMax μ * (4 * C₁ * n)) * P (badEvent μ (2 * C₁ * n) a t) := by
  set B := badEvent μ (2 * C₁ * n) a t with hB
  set c : ℝ≥0∞ := ENNReal.ofReal (muMax μ * (4 * C₁ * n)) with hc
  have hpt : ∀ ω, deficit μ C₁ n a ω ≤
      ENNReal.ofReal (t + 2 * muMax μ) + B.indicator (fun _ => c) ω := by
    intro ω
    by_cases hω : ω ∈ B
    · rw [indicator_of_mem hω]
      exact (deficit_le_bound μ C₁ n a ω).trans le_add_self
    · rw [indicator_of_notMem hω, add_zero]
      refine deficit_le_of_good μ C₁ n a ω ht fun u v hu hv => ?_
      by_contra h
      exact hω ⟨u, v, fun i => (hu i).trans (by linarith only [hn]),
        fun i => (hv i).trans (by linarith only [hn]), not_le.1 h⟩
  calc ∫⁻ ω, deficit μ C₁ n a ω ∂P
      ≤ ∫⁻ ω, (ENNReal.ofReal (t + 2 * muMax μ) + B.indicator (fun _ => c) ω) ∂P :=
        lintegral_mono hpt
    _ = ENNReal.ofReal (t + 2 * muMax μ) + ∫⁻ ω, B.indicator (fun _ => c) ω ∂P := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
    _ ≤ ENNReal.ofReal (t + 2 * muMax μ) + c * P B :=
        add_le_add le_rfl (lintegral_indicator_const_le B c)

/-- The conclusion of `metric_lowerDeficit_mean`. -/
theorem main
    (P : Measure Config) [IsProbabilityMeasure P]
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) (p : ℝ) (hp : 1 < p)
    (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
    (hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞))
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ)
    (C₁ : ℝ) (hC₁ : 0 < C₁) :
    ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → ∀ a : Plane,
      ∫⁻ ω, deficit μ C₁ n a ω ∂P ≤ ENNReal.ofReal (C * (n : ℝ) ^ (9 / 10 : ℝ)) := by
  have hprob := metric_lowerDeficit_prob P F hPF p hp hMoment hAtom μ hμ (2 * C₁) (by positivity) 1
  have hev1 : ∀ᶠ n : ℕ in atTop, (n : ℝ≥0∞) ^ 1 *
      ⨆ a : Plane, P (badEvent μ (2 * C₁ * n) a ((n : ℝ) ^ (9 / 10 : ℝ))) < 1 :=
    (tendsto_order.1 hprob).2 1 one_pos
  have hev2 : ∀ᶠ n : ℕ in atTop, 1 ≤ C₁ * n :=
    (tendsto_natCast_atTop_atTop.const_mul_atTop hC₁).eventually_ge_atTop 1
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (hev1.and hev2)
  set M : ℝ := muMax μ with hM
  have hM0 : 0 ≤ M := AllPairs.muMax_nonneg μ
  set K : ℝ := 4 * M * C₁ with hK
  have hK0 : 0 ≤ K := by positivity
  refine ⟨1 + 2 * M + K + K * N₀, fun n hn a => ?_⟩
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) ≤ n := by positivity
  have hξ : (1 : ℝ) ≤ (n : ℝ) ^ (9 / 10 : ℝ) := Real.one_le_rpow hn1 (by norm_num)
  have hξ0 : (0 : ℝ) ≤ (n : ℝ) ^ (9 / 10 : ℝ) := by positivity
  by_cases hbig : N₀ ≤ n
  · obtain ⟨hlt, hbox⟩ := hN₀ n hbig
    have h1 := lintegral_deficit_le (P := P) μ C₁ n a hξ0 hbox
    have hPB : P (badEvent μ (2 * C₁ * n) a ((n : ℝ) ^ (9 / 10 : ℝ))) ≤
        ⨆ a' : Plane, P (badEvent μ (2 * C₁ * n) a' ((n : ℝ) ^ (9 / 10 : ℝ))) :=
      le_iSup (fun a' : Plane => P (badEvent μ (2 * C₁ * n) a' ((n : ℝ) ^ (9 / 10 : ℝ)))) a
    have hcK : ENNReal.ofReal (M * (4 * C₁ * n)) = ENNReal.ofReal K * (n : ℝ≥0∞) := by
      rw [show M * (4 * C₁ * n) = K * n by rw [hK]; ring, ENNReal.ofReal_mul hK0,
        ENNReal.ofReal_natCast]
    have h2 : ENNReal.ofReal (M * (4 * C₁ * n)) *
        P (badEvent μ (2 * C₁ * n) a ((n : ℝ) ^ (9 / 10 : ℝ))) ≤ ENNReal.ofReal K := by
      rw [hcK, mul_assoc]
      calc ENNReal.ofReal K * ((n : ℝ≥0∞) *
            P (badEvent μ (2 * C₁ * n) a ((n : ℝ) ^ (9 / 10 : ℝ))))
          ≤ ENNReal.ofReal K * 1 := by
            refine mul_le_mul' le_rfl ?_
            rw [pow_one] at hlt
            exact (mul_le_mul' le_rfl hPB).trans hlt.le
        _ = ENNReal.ofReal K := mul_one _
    calc ∫⁻ ω, deficit μ C₁ n a ω ∂P
        ≤ ENNReal.ofReal ((n : ℝ) ^ (9 / 10 : ℝ) + 2 * M) + ENNReal.ofReal K := h1.trans (add_le_add
        le_rfl h2)
      _ = ENNReal.ofReal ((n : ℝ) ^ (9 / 10 : ℝ) + 2 * M + K) :=
          (ENNReal.ofReal_add (by positivity) hK0).symm
      _ ≤ ENNReal.ofReal ((1 + 2 * M + K + K * N₀) * (n : ℝ) ^ (9 / 10 : ℝ)) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have hKN : 0 ≤ K * N₀ := by positivity
          nlinarith [mul_le_mul_of_nonneg_left hξ (by positivity : 0 ≤ 2 * M + K + K * N₀)]
  · have hlt : (n : ℝ) ≤ N₀ := by exact_mod_cast (not_le.1 hbig).le
    calc ∫⁻ ω, deficit μ C₁ n a ω ∂P
        ≤ ∫⁻ _ω, ENNReal.ofReal (M * (4 * C₁ * n)) ∂P :=
          lintegral_mono fun ω => deficit_le_bound μ C₁ n a ω
      _ = ENNReal.ofReal (K * n) := by
          have he : M * (4 * C₁ * n) = K * n := by rw [hK]; ring
          rw [lintegral_const, measure_univ, mul_one, he]
      _ ≤ ENNReal.ofReal ((1 + 2 * M + K + K * N₀) * (n : ℝ) ^ (9 / 10 : ℝ)) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have hKN : K * n ≤ K * N₀ := mul_le_mul_of_nonneg_left hlt hK0
          have hKN' : K * N₀ ≤ K * N₀ * (n : ℝ) ^ (9 / 10 : ℝ) :=
            le_mul_of_one_le_right (by positivity) hξ
          nlinarith [mul_le_mul_of_nonneg_left hξ (by positivity : 0 ≤ 1 + 2 * M + K)]

end AhlbergHoffman.Strict.Improvement.MetricLowerDeficitMeanAux
