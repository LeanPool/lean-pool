/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.ExtractionCoarseAuxFine
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.ExtractionCoarseAuxFrame
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.ExtractionCoarseAuxFinalArith
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.PeriodMeanNonneg

/-!
# Helpers for `extraction_coarse`: small facts for the final assembly

* `nearest_norm_le`: the nearest lattice vertex is within `1` of the point.
* `value_ge_one`: the value of a road pair is at least `1`.
* `fine_both`, `frame_both`: the fine-increment part and the closeness of the frame, uniformly over
the two orders of
  the face endpoints.
* `eps_package`: one nonnegative null sequence dominating both error expressions of the
deterministic stage.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Matrix
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement.ExtractionCoarseAux

theorem nearest_norm_le (y : Plane) : ‖toPlane (nearestVertex y) - y‖ ≤ 1 := by
  have h0 := nearestVertex_coord y 0
  have h1 := nearestVertex_coord y 1
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  apply Real.sqrt_le_one.2
  simp only [Real.norm_eq_abs, sq_abs, PiLp.sub_apply]
  have a0 : |(toPlane (nearestVertex y)).ofLp 0 - y.ofLp 0| ^ 2 ≤ (1 / 2) ^ 2 := by gcongr
  have a1 : |(toPlane (nearestVertex y)).ofLp 1 - y.ofLp 1| ^ 2 ≤ (1 / 2) ^ 2 := by gcongr
  rw [sq_abs] at a0 a1
  nlinarith

theorem value_ge_one (P : Measure Config) [IsProbabilityMeasure P]
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) (p : ℝ) (hp : 1 < p)
    (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
    (hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞))
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ) (f : FlatFace μ) {g : RoadGeometry f} {n : ℕ+}
    (π : RoadPair P g n) : 1 ≤ π.value := by
  have h := periodMean_nonneg P F hPF p hp hMoment hAtom μ hμ f π.roadA
  unfold RoadPair.value
  have := le_max_left (periodMean f.h π.roadA) (periodMean f.h π.roadB)
  linarith

/-- The fine-increment part for both orders of the face endpoints, with a common radius. -/
theorem fine_both (μ : PlaneNorm) (f : FlatFace μ) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ q_s : ℕ, q_s % 8000 = 1 → ∀ η : ℝ, 0 < η →
      ∀ (ϱ : ℝ), 0 < ϱ → ∀ Rm : ℕ, ϱ + 1 ≤ (Rm : ℝ) →
      ∃ δ_d : ℝ, 0 < δ_d ∧ δ_d ≤ δ₀ ∧ ∀ e e' : Plane, ((e = f.a ∧ e' = f.b) ∨ (e = f.b ∧ e' =
        f.a)) →
        ∀ C₀ : ℝ, 0 ≤ C₀ → ∀ g : RoadGeometry f, (g.s : ℝ) = 8000 / (q_s : ℝ) →
        ‖frameV g - e‖ ≤ δ_d → ‖frameW g - e'‖ ≤ δ_d →
        ∃ A_f : ℕ, ∀ τ : ℕ+ → ℝ, (∀ n, 0 ≤ τ n) → Tendsto τ atTop (𝓝 0) →
          ∃ ε : ℕ+ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∃ N₀ : ℕ+, ∀ n : ℕ+, N₀ ≤ n →
            ∀ Nn : ℕ, (n : ℕ) ^ 2 ≤ Nn → ∀ z : ℤ × ℤ, ‖toPlane z - ((n : ℝ) * (Nn : ℝ)) • e‖ ≤ 1 →
              ∀ γ : grid.Walk 0 z, γ.IsPath → (γ.length : ℝ) ≤ C₀ * (n : ℝ) * (Nn : ℝ) →
              ∀ ω : Config, walkExcess f.h n ω γ ≤ (Nn : ℝ) / (n : ℝ) →
              ∀ A : ℕ, A_f ≤ A →
                maxMarkedCells g n Rm ω (A * Nn) ≤ ENNReal.ofReal (τ n * (Nn : ℝ) / (n : ℝ) ^ 3) →
                ∃ (rf : ℕ) (mf : ℕ → ℕ) (Bf : Finset ℕ) (κ : ℝ) (incr : ℕ → Plane),
                  (∀ i, i ≤ rf → exitMark g n ϱ γ i = some (mf i)) ∧
                  exitMark g n ϱ γ (rf + 1) = none ∧
                  (∀ i, incr i = (1 / (n : ℝ)) • (toPlane (if i < rf then γ.support.getD (mf (i +
                    1)) 0 else z) -
                    toPlane (γ.support.getD (mf i) 0))) ∧
                  (Bf ⊆ Finset.range (rf + 1) ∧ (Bf.card : ℝ) ≤ ε n * Nn ∧
                      ∑ i ∈ Bf, μ.val (incr i) ≤
                    ε n * Nn ∧
                    ∑ i ∈ Finset.range (rf + 1), μ.val (incr i) ≤ 2 * Nn ∧ 0 ≤ κ ∧ κ ≤ 1 / 2 ∧
                    ∀ i, i ≤ rf → i ∉ Bf → 0 ≤ abCoord g (incr i) 0 ∧
                      |abCoord g (incr i) 1| ≤ κ * abCoord g (incr i) 0 ∧
                      |uyCoord g (incr i) 1| ≤ (1 / 2) * η * rowSpacing g * μ.val (incr i)) := by
  obtain ⟨δa, hδa, ha⟩ := fine_part μ f f.a f.b (Or.inl ⟨rfl, rfl⟩)
  obtain ⟨δb, hδb, hb⟩ := fine_part μ f f.b f.a (Or.inr ⟨rfl, rfl⟩)
  refine ⟨min δa δb, lt_min hδa hδb, ?_⟩
  intro q_s hq η hη ϱ hϱ Rm hRm
  obtain ⟨da, hda0, hda1, hda⟩ := ha q_s hq η hη ϱ hϱ Rm hRm
  obtain ⟨db, hdb0, hdb1, hdb⟩ := hb q_s hq η hη ϱ hϱ Rm hRm
  refine ⟨min da db, lt_min hda0 hdb0, le_min ((min_le_left _ _).trans hda1)
    ((min_le_right _ _).trans hdb1), ?_⟩
  rintro e e' (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) C₀ hC₀ g hgs hV hW
  · exact hda C₀ hC₀ g hgs (hV.trans (min_le_left _ _)) (hW.trans (min_le_left _ _))
  · exact hdb C₀ hC₀ g hgs (hV.trans (min_le_right _ _)) (hW.trans (min_le_right _ _))

/-- The frame is close to the identity on the face endpoints, for both orders. -/
theorem frame_both (μ : PlaneNorm) (f : FlatFace μ) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ e e' : Plane, ((e = f.a ∧ e' = f.b) ∨ (e = f.b ∧ e' = f.a)) →
      ∀ g : RoadGeometry f, ‖frameV g - e‖ ≤ δ → ‖frameW g - e'‖ ≤ δ →
      |g.frame e 0 - 1| ≤ ε ∧ |g.frame e 1| ≤ ε ∧ |g.frame e' 0| ≤ ε ∧ |g.frame e' 1 - 1| ≤ ε := by
  have hd := flat_det μ f
  obtain ⟨δa, hδa, ha⟩ := frame_close (f := f) f.a f.b hd ε hε
  obtain ⟨δb, hδb, hb⟩ := frame_close (f := f) f.b f.a (by intro h; apply hd; linarith) ε hε
  refine ⟨min δa δb, lt_min hδa hδb, ?_⟩
  rintro e e' (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) g hV hW
  · exact ha g (hV.trans (min_le_left _ _)) (hW.trans (min_le_left _ _))
  · exact hb g (hV.trans (min_le_right _ _)) (hW.trans (min_le_right _ _))

/-- A single nonnegative error sequence tending to zero that dominates both error expressions of the
deterministic
stage. -/
theorem eps_package (Crem cs Ck Cf Cm cc lam m₀ : ℝ) (hCrem : 0 ≤ Crem) (hcs : 0 < cs) (hCk : 0 ≤
Ck)
    (hCf : 0 ≤ Cf) (hCm : 0 ≤ Cm) (hcc : 0 ≤ cc) (hlam : 0 ≤ lam) (hm₀ : 0 ≤ m₀) (τ D : ℕ+ → ℝ)
    (hτ0 : ∀ n, 0 ≤ τ n) (hD0 : ∀ n, 0 ≤ D n) (hτ : Tendsto τ atTop (𝓝 0)) (hD : Tendsto D atTop (𝓝
    0)) :
    ∃ E : ℕ+ → ℝ, Tendsto E atTop (𝓝 0) ∧ (∀ n, 0 ≤ E n) ∧ ∀ (n : ℕ+) (Nn : ℝ), (n : ℝ) ^ 2 ≤ Nn →
      Crem * (((Nn / (n : ℝ) + 2 * (Cf * (n : ℝ))) + (n : ℝ) ^ (9 / 10 : ℝ) * (Cm * Nn) +
        (cs + Ck) * (n : ℝ) * ((cc * (n : ℝ) ^ 2) * (τ n * Nn / (n : ℝ) ^ 3))) / (cs * (n : ℝ))) ≤ E
        n * Nn ∧
      ((Nn / (n : ℝ) + 2 * (Cf * (n : ℝ))) + (cs + Ck) * (n : ℝ) * ((cc * (n : ℝ) ^ 2) * (τ n * Nn /
      (n : ℝ) ^ 3)) +
        2 * lam * (n : ℝ) + 2 * m₀ * (D n * Nn)) ≤ E n * Nn := by
  refine ⟨fun n => Crem * ((1 + 2 * Cf) / (cs * (n : ℝ) ^ 2) + Cm / cs * (n : ℝ) ^ (-(1 / 10 : ℝ)) +
        (cs + Ck) * cc * τ n / (cs * (n : ℝ))) +
      ((1 + 2 * Cf + 2 * lam) / (n : ℝ) + (cs + Ck) * cc * τ n + 2 * m₀ * D n),
    eps_tendsto Crem cs Ck Cf Cm cc lam m₀ τ D hcs hτ hD, ?_, ?_⟩
  · intro n
    have hn0 : (0 : ℝ) < n := by exact_mod_cast n.pos
    have := hτ0 n
    have := hD0 n
    positivity
  · intro n Nn hN
    have hn0 : (0 : ℝ) < n := by exact_mod_cast n.pos
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast n.pos
    have hN0 : 0 ≤ Nn := le_trans (by positivity) hN
    have h1 :=
      bad_arith Crem cs Ck Cf Cm cc (τ n) (n : ℝ) Nn hCrem hcs hCk hCf hCm hcc (hτ0 n) hn1 hN
    have h2 := cost_arith cs Ck Cf cc (τ n) lam m₀ (D n) (n : ℝ) Nn
      hcs hCk hCf hcc (hτ0 n) hlam hm₀ (hD0 n) hn1 hN
    have hX : 0 ≤ Crem * ((1 + 2 * Cf) / (cs * (n : ℝ) ^ 2) + Cm / cs * (n : ℝ) ^ (-(1 / 10 : ℝ)) +
        (cs + Ck) * cc * τ n / (cs * (n : ℝ))) := by
      have := hτ0 n
      positivity
    have hY : 0 ≤ ((1 + 2 * Cf + 2 * lam) / (n : ℝ) + (cs + Ck) * cc * τ n + 2 * m₀ * D n) := by
      have := hτ0 n
      have := hD0 n
      positivity
    constructor
    · refine h1.trans ?_
      nlinarith [mul_nonneg hY hN0]
    · refine h2.trans ?_
      nlinarith [mul_nonneg hX hN0]

end AhlbergHoffman.Strict.Improvement.ExtractionCoarseAux
