/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import LeanPool.FPPFluctuations.Curvature.Upper.Local.Mesh
public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
public import LeanPool.FPPFluctuations.Curvature.Upper.Record.Defs
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
import LeanPool.FPPFluctuations.Curvature.Upper.Local.Tail
import LeanPool.FPPFluctuations.Lattice.ScWidth.Spec
import Mathlib.Tactic.Linarith

/-! The cell extension estimate summed over the mesh in the original coordinates (pl:1017–1022). -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

private theorem upper_local_near_index {H Cw n t w e : ℝ} (hn : 0 < n) (hw : 0 < w)
    (_hCw : 0 < Cw) (hwn : w ≤ Cw * n) {σ : ℤ} (hσ : |(σ : ℝ)| ≤ 1)
    (hlam : 1 ≤ 1 + σ * t) (he : 0 < e) {q : Vertex 1}
    (hR : |upperAdaptedR σ n t q| ≤ H) {i j : ℤ}
    (hi : |scCoordR n q - e * i| ≤ e) (hj : |upperAdaptedY σ n t w q - e * j| ≤ e) :
    e * (|(i : ℝ)| + |(j : ℝ)|) ≤ H + 2 * e + (Cw + 1) * |upperAdaptedY σ n t w q| := by
  let Y := upperAdaptedY σ n t w q
  let r := upperAdaptedR σ n t q
  let w' := w / (1 + (σ : ℝ) * t)
  have hlam₀ := zero_lt_one.trans_le hlam
  have hw' : 0 < w' := div_pos hw hlam₀
  have hW : w' / n ≤ Cw := (div_le_iff₀ hn).2 ((div_le_self hw.le hlam).trans hwn)
  have ha := upper_local_mesh_index he hi
  have hb := upper_local_mesh_index he hj
  rw [upper_local_coordR σ hn.ne' hw.ne' hlam₀.ne'] at ha
  change e * |(i : ℝ)| ≤ |r - (σ : ℝ) * (w' / n) * Y| + e at ha
  have ht := abs_sub r ((σ : ℝ) * (w' / n) * Y)
  rw [abs_mul, abs_mul (σ : ℝ), abs_of_pos (div_pos hw' hn)] at ht
  have hc := mul_le_mul_of_nonneg_right
    (show |(σ : ℝ)| * (w' / n) ≤ Cw by
      simpa only [one_mul] using mul_le_mul hσ hW (div_pos hw' hn).le zero_le_one) (abs_nonneg Y)
  change |r| ≤ H at hR
  change e * |(j : ℝ)| ≤ |Y| + e at hb
  change e * (|(i : ℝ)| + |(j : ℝ)|) ≤ H + 2 * e + (Cw + 1) * |Y|
  linarith only [ha, hb, ht, hc, hR, show
    e * (|(i : ℝ)| + |(j : ℝ)|) = e * |(i : ℝ)| + e * |(j : ℝ)| by ring,
    show (Cw + 1) * |Y| = Cw * |Y| + |Y| by ring]

private theorem upper_local_mesh_rate {b U : ℝ} (hb : 0 < b) (hU : (b⁻¹) ^ (4 : ℕ) ≤ U) :
    1 ≤ b * U ^ (1 / 4 : ℝ) := by
  have hp := Real.rpow_le_rpow (by positivity : 0 ≤ (b⁻¹) ^ (4 : ℕ)) hU
    (by norm_num : 0 ≤ (1 / 4 : ℝ))
  rw [← Real.rpow_natCast_mul (inv_nonneg.mpr hb.le)] at hp
  norm_num at hp
  simpa only [mul_inv_cancel₀ hb.ne'] using mul_le_mul_of_nonneg_left hp hb.le

private theorem upper_local_near_tail_of_inputs_part1 (μ : PtNorm (1 : ℕ)) (ρ : ℝ)
    (_hρ : (0 : ℝ) < ρ) (_hρ' : ρ < (1 / 2 : ℝ)) {Cw H T ε q₀ : ℝ} (hCw : (0 : ℝ) < Cw)
    (hH : (0 : ℝ) < H) (hT : (1 : ℝ) ≤ T) (hε : (0 : ℝ) < ε) (hq₀ : (0 : ℝ) < q₀) :
    let a : ℝ := T + Cw + (2 : ℝ)
    ∀ (_ha : (1 : ℝ) ≤ a),
    ∀ (_ha₀ : (0 : ℝ) < a),
    ∀ (C : ℝ),
    ∀ (θ₀ : ℝ),
    ∀ (_hC : (0 : ℝ) < C),
    ∀ (_hθ₀ : (0 : ℝ) < θ₀),
    let θ : ℝ := min θ₀ a⁻¹
    ∀ (_hθ : (0 : ℝ) < θ),
    ∀ (N : ℕ),
    ∀ (_hN : (1 : ℕ) ≤ N),
    let e : ℝ := θ * a
    ∀ (_he : (0 : ℝ) < e),
    ∀ (_he' : e ≤ (1 : ℝ)),
    let Rmax : ℝ := (2 : ℝ) * H + T + (2 : ℝ) + (2 : ℝ) * a
    let K : ℝ := (3 : ℝ) * Rmax
    ∀ (_hK : (0 : ℝ) < K),
    let M : ℝ := (1 : ℝ) + ((2 : ℝ) * H + (4 : ℝ) * e + Cw + (1 : ℝ)) / e
    let η : ℝ := min (1 : ℝ) ε
    ∀ (_hη : (0 : ℝ) < η),
    let b₀ : ℝ := min (1 : ℝ) (η / ((4 : ℝ) * C * K * M))
    ∀ (_hb₀ : (0 : ℝ) < b₀),
    ∀ (_hb₁ : b₀ ≤ (1 : ℝ)),
    ∀ (_hbM : C * K * b₀ * M ≤ η / (4 : ℝ)),
    let L : ℝ := (1 : ℝ) + b₀⁻¹ ^ (4 : ℕ) + (2 : ℝ) * ((2 : ℝ) * e + (2 : ℝ) * Rmax + C * e + C /
      q₀)
    ∀ (n : ℕ),
    ∀ (Z : ℝ),
    ∀ (x : ℝ),
    ∀ (t : ℝ),
    ∀ (σ : ℤ),
    ∀ (_hn : N ≤ n),
    ∀ (_hx : (1 : ℝ) ≤ x),
    ∀ (_hσ : |↑σ| ≤ (1 : ℝ)),
    ∀ (_hlam : (1 : ℝ) ≤ (1 : ℝ) + ↑σ * t),
    let Q : ℝ := envelopeB μ ρ Z (↑n) t
    let w : ℝ := upperWidth μ ρ Z n t
    let p : ℝ := upperSecant μ ρ Z n t
    ∀ (_hQ : q₀ ≤ Q),
    ∀ (_hwN : w ≤ Cw * ↑n),
    ∀ (c : ℝ),
    ∀ (_hc : c ≤ (1 : ℝ)),
    ∀ (o : Vertex (1 : ℕ)),
    ∀ (l : ℝ),
    ∀ (_hl : L ≤ l),
    ∀ (_hn₀ : (0 : ℝ) < ↑n),
    ∀ (_hQ₀ : (0 : ℝ) < Q),
    ∀ (_hw : (0 : ℝ) < w),
    ∀ (_hspec : ↑n * secondDiff μ t (w / ↑n) = Q),
    ∀ (_hd : (0 : ℝ) < secondDiff μ t (w / ↑n)),
    ∀ (_hlu : (1 : ℝ) ≤ l),
    ∀ (_hsmall : (2 : ℝ) * e + (2 : ℝ) * Rmax + C * e + C / q₀ ≤ l / (2 : ℝ)),
    let R : Vertex (1 : ℕ) → ℝ := fun (q : Vertex (1 : ℕ)) ↦ upperAdaptedR σ (↑n) t (q - o)
    let Y : Vertex (1 : ℕ) → ℝ := fun (q : Vertex (1 : ℕ)) ↦ upperAdaptedY σ (↑n) t w (q - o)
    let X : Vertex (1 : ℕ) → ℝ := fun (q : Vertex (1 : ℕ)) ↦ scCoordR (↑n) (q - o)
    ∀ (i : ℤ),
    ∀ (j : ℤ),
    ∀ (k : ℤ),
    ∀ (m : ℤ),
    let r : ℝ := e * ↑k - e * ↑i + (2 : ℝ) * a
    let y : ℝ := e * ↑m - e * ↑j
    let U : ℝ := (1 : ℝ) + l + |↑i| + |↑j| + |↑k| + |↑m|
    ∀ (_hU : (1 : ℝ) ≤ U),
    ∀ (_hyU : |y| ≤ U),
    let v : ℝ := b₀ * U ^ (1 / 4 : ℝ)
    ∀ (_hv : (1 : ℝ) ≤ v),
    ∀ (_hr : a ≤ r),
    ∀ (_hr' : r ≤ Rmax),
    ∀ (_hr₀ : (0 : ℝ) < r),
    ∀ (_hshape : |y| - (2 : ℝ) * r ≤ r * reducedSlopeCost μ t (w / ↑n) (y / r)),
    ∀ (_hW : a ^ ρ + scPairWeight ρ r y ≤ (3 : ℝ) * Rmax * √U),
    ∀ (_herror : C * max (b₀ * U ^ (1 / 4 : ℝ) / x) ((b₀ * U ^ (1 / 4 : ℝ) / x) ^ (2 : ℕ)) *
            (a ^ ρ + scPairWeight ρ r y) ≤
          C * K * b₀ * U),
    ∀ (ω : Config (1 : ℕ)),
    ∀ (u₁ : Vertex (1 : ℕ)),
    ∀ (u₂ : Vertex (1 : ℕ)),
    ∀ (_hbad : (↑(passageTime ω u₁ u₂) - upperForm μ t p (point (u₂ - u₁))) / Q <
          c * |Y u₂ - Y u₁| - ε * (|Y u₁| + |Y u₂|) - l),
    ∀ (_h₁' : -H ≤ R u₁),
    ∀ (_h₁₂' : R u₁ ≤ R u₂),
    ∀ (_h₂' : R u₂ ≤ H),
    ∀ (_hi' : |X u₁ - e * ↑i| ≤ e),
    ∀ (_hj' : |Y u₁ - e * ↑j| ≤ e),
    ∀ (_hk' : |X u₂ - e * ↑k| ≤ e),
    ∀ (_hm' : |Y u₂ - e * ↑m| ≤ e),
    let S : ℝ := |Y u₁| + |Y u₂|
    ∀ (_hS : (0 : ℝ) ≤ S),
    (↑(passageTime ω u₁ u₂) -
          scLinear μ t (symmSecant μ t (scWidth μ (↑n) t (envelopeB μ ρ Z (↑n) t) / ↑n))
            (u₂ - u₁)) /
        envelopeB μ ρ Z (↑n) t <
      (e * ↑k - e * ↑i + (2 : ℝ) * a) *
              reducedSlopeCost μ t (scWidth μ (↑n) t (envelopeB μ ρ Z (↑n) t) / ↑n)
                ((e * ↑m - e * ↑j) / (e * ↑k - e * ↑i + (2 : ℝ) * a)) -
            C * θ * a -
          C * max (v / x) ((v / x) ^ (2 : ℕ)) *
            (a ^ ρ + scPairWeight ρ (e * ↑k - e * ↑i + (2 : ℝ) * a) (e * ↑m - e * ↑j)) -
        C / envelopeB μ ρ Z (↑n) t := by
  intro a ha ha₀ C θ₀ hC hθ₀ θ hθ N hN e he he' Rmax K hK M η hη b₀ hb₀ hb₁ hbM L n Z x t σ hn hx
    hσ hlam Q w p hQ hwN c hc o l hl hn₀ hQ₀ hw hspec hd hlu hsmall R Y X i j k m r y U hU hyU v
      hv hr hr' hr₀ hshape hW herror ω u₁ u₂ hbad h₁' h₁₂' h₂' hi' hj' hk' hm' S hS
  have hidx₁ := upper_local_near_index hn₀ hw hCw hwN hσ hlam he
    (abs_le.mpr ⟨h₁', h₁₂'.trans h₂'⟩) hi' hj'
  have hidx₂ := upper_local_near_index hn₀ hw hCw hwN hσ hlam he
    (abs_le.mpr ⟨h₁'.trans h₁₂', h₂'⟩) hk' hm'
  have hU' : U ≤ M * (1 + l + S) := by
    let A := (2 * H + 4 * e + Cw + 1) / e
    have hA : 0 ≤ A := by dsimp [A]; positivity
    have hsum' : |(i : ℝ)| + |(j : ℝ)| + |(k : ℝ)| + |(m : ℝ)| ≤ A * (1 + S) := by
      dsimp only [A]
      rw [mul_comm (_ / e), ← mul_div_assoc, mul_comm (1 + S), le_div_iff₀ he]
      have h := mul_nonneg (show 0 ≤ 2 * H + 4 * e by positivity) hS
      change e * (|(i : ℝ)| + |(j : ℝ)|) ≤ H + 2 * e + (Cw + 1) * |Y u₁| at hidx₁
      change e * (|(k : ℝ)| + |(m : ℝ)|) ≤ H + 2 * e + (Cw + 1) * |Y u₂| at hidx₂
      dsimp only [S] at h ⊢
      linarith only [h, hidx₁, hidx₂, hCw, show
        (|(i : ℝ)| + |(j : ℝ)| + |(k : ℝ)| + |(m : ℝ)|) * e =
          e * (|(i : ℝ)| + |(j : ℝ)|) + e * (|(k : ℝ)| + |(m : ℝ)|) by ring,
        show (2 * H + 4 * e + Cw + 1) * (1 + (|Y u₁| + |Y u₂|)) =
          2 * H + 4 * e + Cw + 1 + (Cw + 1) * |Y u₁| + (Cw + 1) * |Y u₂| +
            (2 * H + 4 * e) * (|Y u₁| + |Y u₂|) by ring]
    change U ≤ (1 + A) * (1 + l + S)
    dsimp only [U]
    linarith only [hsum', mul_nonneg hA (zero_le_one.trans hlu), hS, show
      (1 + A) * (1 + l + S) = 1 + l + S + A * (1 + S) + A * l by ring]
  have hbudget : C * K * b₀ * U ≤ l / 2 + ε * S := calc
    _ ≤ (C * K * b₀) * (M * (1 + l + S)) :=
      mul_le_mul_of_nonneg_left hU' (by positivity)
    _ = (C * K * b₀ * M) * (1 + l + S) := by ring
    _ ≤ (η / 4) * (1 + l + S) := mul_le_mul_of_nonneg_right hbM (by positivity)
    _ ≤ _ := by
      have hh := mul_le_mul_of_nonneg_left (show 1 + l + S ≤ 2 * (l + S) by linarith only [hlu, hS])
        (show 0 ≤ η / 4 by positivity)
      have hη₁ := mul_le_mul_of_nonneg_right (min_le_left 1 ε) (zero_le_one.trans hlu)
      have hη₂ := mul_le_mul_of_nonneg_right (min_le_right 1 ε) hS
      linarith only [hh, hη₁, hη₂, mul_nonneg hη.le hS, show
        η / 4 * (2 * (l + S)) = (η * l + η * S) / 2 by ring]
  have hy' := abs_sub y (y - (Y u₂ - Y u₁))
  rw [sub_sub_cancel, abs_sub_comm y (Y u₂ - Y u₁)] at hy'
  have hy'' := (upper_local_mesh_delta hj' hm' : |(Y u₂ - Y u₁) - y| ≤ 2 * e)
  have hc' := mul_le_mul_of_nonneg_right hc (abs_nonneg (Y u₂ - Y u₁))
  rw [one_mul] at hc'
  have hq := div_le_div_of_nonneg_left hC.le hq₀ hQ
  rw [← upper_local_form_eq_scLinear, mul_assoc C θ a]
  change ((passageTime ω u₁ u₂ : ℝ) - upperForm μ t p (point (u₂ - u₁))) / Q <
    r * reducedSlopeCost μ t (w / n) (y / r) - C * e -
      C * max (v / x) ((v / x) ^ 2) * (a ^ ρ + scPairWeight ρ r y) - C / Q
  change _ < c * |Y u₂ - Y u₁| - ε * S - l at hbad
  change C * max (v / x) ((v / x) ^ 2) * (a ^ ρ + scPairWeight ρ r y) ≤ _ at herror
  linarith only [hshape, herror, hbudget, hsmall, hr', hbad, hc', hy', hy'', hq]

theorem upper_local_near_tail_of_inputs
    (h_extend : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (_hF : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (ρ : ℝ) (_hρ : 0 < ρ) (_hρ' : ρ < 1 / 2)
    (D Cw a₁ K c₁ : ℝ) (_hD : 0 < D) (_hCw : 0 < Cw) (_ha₁ : 1 ≤ a₁) (_hc₁ : 0 < c₁),
    ∃ C θ₀ : ℝ, 0 < C ∧ 0 < θ₀ ∧ ∀ θ a₀ : ℝ, 0 < θ → θ ≤ θ₀ → 0 < a₀ → a₀ ≤ a₁ →
      ∃ n₁ : ℕ, 1 ≤ n₁ ∧ ∀ (n : ℕ) (Z x t a : ℝ), n₁ ≤ n → a₀ ≤ a → a ≤ a₁ → 1 ≤ Z → 1 ≤ x →
        |t| ≤ 1 →
        UpperTailProfile P μ ρ D x (fun s => Z * max 1 (((s : ℝ) / n) ^ ((1 - ρ) / 4))) →
        Z ^ 2 * scWidth μ n t (envelopeB μ ρ Z n t) ≤ envelopeB μ ρ Z n t ^ 2 →
        scWidth μ n t (envelopeB μ ρ Z n t) ≤ Cw * n →
        ∀ (o : Vertex 1) (r₁ y₁ r₂ y₂ : ℝ), c₁ * a ≤ r₂ - r₁ + 2 * a →
          |t + scWidth μ n t (envelopeB μ ρ Z n t) / n * ((y₂ - y₁) / (r₂ - r₁ + 2 * a))| ≤ K →
          ∀ v : ℝ, 1 ≤ v →
          P {ω | ∃ q₁ q₂ : Vertex 1,
              |scCoordR n (q₁ - o) - r₁| ≤ θ * a ∧
              |scCoordY t (scWidth μ n t (envelopeB μ ρ Z n t)) (q₁ - o) - y₁| ≤ θ * a ∧
              |scCoordR n (q₂ - o) - r₂| ≤ θ * a ∧
              |scCoordY t (scWidth μ n t (envelopeB μ ρ Z n t)) (q₂ - o) - y₂| ≤ θ * a ∧
              ((passageTime ω q₁ q₂ : ℝ) - scLinear μ t
                  (symmSecant μ t (scWidth μ n t (envelopeB μ ρ Z n t) / n)) (q₂ - q₁)) /
                  envelopeB μ ρ Z n t <
                (r₂ - r₁ + 2 * a) * reducedSlopeCost μ t
                    (scWidth μ n t (envelopeB μ ρ Z n t) / n)
                    ((y₂ - y₁) / (r₂ - r₁ + 2 * a)) - C * θ * a -
                  C * max (v / x) ((v / x) ^ 2) *
                    (a ^ ρ + scPairWeight ρ (r₂ - r₁ + 2 * a) (y₂ - y₁)) -
                  C / envelopeB μ ρ Z n t} ≤
            ENNReal.ofReal (C * Real.exp (-v)))
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hF : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (ρ : ℝ) (hρ : 0 < ρ) (hρ' : ρ < 1 / 2)
    {D Cw H T ε q₀ : ℝ} (hD : 0 < D) (hCw : 0 < Cw) (hH : 0 < H) (hT : 1 ≤ T)
    (hε : 0 < ε) (hq₀ : 0 < q₀) :
    ∃ (B b L : ℝ) (N : ℕ), 0 < B ∧ 0 < b ∧ 0 ≤ L ∧ 1 ≤ N ∧
      ∀ (n : ℕ) (Z x t : ℝ) (σ : ℤ), N ≤ n → 1 ≤ Z → 1 ≤ x → |t| ≤ 1 →
      |(σ : ℝ)| ≤ 1 → 1 ≤ 1 + σ * t → 1 + σ * t ≤ 2 →
      UpperTailProfile P μ ρ D x (fun s => Z * max 1 (((s : ℝ) / n) ^ ((1 - ρ) / 4))) →
      let Q := envelopeB μ ρ Z n t
      let w := upperWidth μ ρ Z n t
      let p := upperSecant μ ρ Z n t
      q₀ ≤ Q → Z ^ 2 * w ≤ Q ^ 2 → w ≤ Cw * n →
      ∀ (c : ℝ), c ≤ 1 → ∀ (o : Vertex 1) (l : ℝ), L ≤ l →
      P {ω | ∃ q₁ q₂ : Vertex 1,
        (-H ≤ upperAdaptedR σ n t (q₁ - o) ∧
          upperAdaptedR σ n t (q₁ - o) ≤ upperAdaptedR σ n t (q₂ - o) ∧
          upperAdaptedR σ n t (q₂ - o) ≤ H) ∧
        (w / (1 + σ * t)) *
          |upperAdaptedY σ n t w (q₂ - o) - upperAdaptedY σ n t w (q₁ - o)| ≤ T * n ∧
        ((passageTime ω q₁ q₂ : ℝ) - upperForm μ t p (point (q₂ - q₁))) / Q <
          c * |upperAdaptedY σ n t w (q₂ - o) - upperAdaptedY σ n t w (q₁ - o)| -
          ε * (|upperAdaptedY σ n t w (q₁ - o)| + |upperAdaptedY σ n t w (q₂ - o)|) - l} ≤
        ENNReal.ofReal (B * Real.exp (-(b * (1 + l) ^ (1 / 4 : ℝ)))) := by
  let a := T + Cw + 2
  have ha : 1 ≤ a := by dsimp [a]; linarith only [hT, hCw]
  have ha₀ := zero_lt_one.trans_le ha
  obtain ⟨C, θ₀, hC, hθ₀, hExt⟩ :=
    h_extend F hF P hP μ hμ ρ hρ hρ' D Cw a 3 1 hD hCw ha one_pos
  let θ := min θ₀ a⁻¹
  have hθ : 0 < θ := lt_min hθ₀ (inv_pos.mpr ha₀)
  obtain ⟨N, hN, hExt⟩ := hExt θ a hθ (min_le_left _ _) ha₀ le_rfl
  let e := θ * a
  have he : 0 < e := mul_pos hθ ha₀
  have he' : e ≤ 1 := (mul_le_mul_of_nonneg_right (min_le_right θ₀ a⁻¹) ha₀.le).trans_eq
    (inv_mul_cancel₀ ha₀.ne')
  let Rmax := 2 * H + T + 2 + 2 * a
  have hRmax : 0 < Rmax := by dsimp [Rmax]; linarith only [hH, hT, ha]
  let K := 3 * Rmax
  have hK : 0 < K := by positivity
  let M := 1 + (2 * H + 4 * e + Cw + 1) / e
  have hM : 1 ≤ M := le_add_of_nonneg_right (by positivity)
  let η := min 1 ε
  have hη : 0 < η := lt_min one_pos hε
  let b₀ := min 1 (η / (4 * C * K * M))
  have hb₀ : 0 < b₀ := lt_min one_pos (div_pos hη (by positivity))
  have hb₁ : b₀ ≤ 1 := min_le_left _ _
  have hbM : C * K * b₀ * M ≤ η / 4 := by
    have hh := (le_div_iff₀ (show 0 < 4 * C * K * M by positivity)).1
      (min_le_right 1 (η / (4 * C * K * M)))
    change b₀ * (4 * C * K * M) ≤ η at hh
    linarith only [hh, show b₀ * (4 * C * K * M) = 4 * (C * K * b₀ * M) by ring]
  obtain ⟨B, hB, hsum⟩ := upper_local_sum_mesh P hC hb₀
  let L := 1 + (b₀⁻¹) ^ (4 : ℕ) + 2 * (2 * e + 2 * Rmax + C * e + C / q₀)
  have hL : 0 ≤ L := by dsimp [L]; positivity
  refine ⟨B, b₀ / 3 / 3, L, N, hB, by positivity, hL, hN, ?_⟩
  intro n Z x t σ hn hZ hx ht hσ hlam hlam' hprof Q w p hQ hw₂ hwN c hc o l hl
  have hn₀ : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hQ₀ := hq₀.trans_le hQ
  obtain ⟨hw, hspec⟩ := scWidth_spec μ hn₀ hQ₀ t
  change 0 < w at hw
  change (n : ℝ) * secondDiff μ t (w / n) = Q at hspec
  have hd : 0 < secondDiff μ t (w / n) := by
    have hh : secondDiff μ t (w / n) = Q / n :=
      (eq_div_iff hn₀.ne').2 ((mul_comm _ _).trans hspec)
    rw [hh]
    exact div_pos hQ₀ hn₀
  have hlu : 1 ≤ l := by
    refine le_trans ?_ hl
    dsimp only [L]
    have hh : 0 ≤ 2 * (2 * e + 2 * Rmax + C * e + C / q₀) := by positivity
    linarith only [hh, pow_nonneg (inv_nonneg.mpr hb₀.le) 4]
  have hsmall : 2 * e + 2 * Rmax + C * e + C / q₀ ≤ l / 2 := by
    dsimp only [L] at hl
    linarith only [hl, pow_nonneg (inv_nonneg.mpr hb₀.le) 4]
  let w' := w / (1 + (σ : ℝ) * t)
  have hlam₀ := zero_lt_one.trans_le hlam
  let R (q : Vertex 1) := upperAdaptedR σ n t (q - o)
  let Y (q : Vertex 1) := upperAdaptedY σ n t w (q - o)
  let X (q : Vertex 1) := scCoordR n (q - o)
  let domain (q₁ q₂ : Vertex 1) :=
    (-H ≤ R q₁ ∧ R q₁ ≤ R q₂ ∧ R q₂ ≤ H) ∧ w' * |Y q₂ - Y q₁| ≤ T * n
  let mesh (i j k m : ℤ) (q₁ q₂ : Vertex 1) :=
    |X q₁ - e * i| ≤ e ∧ |Y q₁ - e * j| ≤ e ∧
      |X q₂ - e * k| ≤ e ∧ |Y q₂ - e * m| ≤ e
  let E (i j k m : ℤ) : Set (Config 1) := {ω | ∃ q₁ q₂ : Vertex 1,
    (domain q₁ q₂ ∧ mesh i j k m q₁ q₂) ∧
      ((passageTime ω q₁ q₂ : ℝ) - upperForm μ t p (point (q₂ - q₁))) / Q <
        c * |Y q₂ - Y q₁| - ε * (|Y q₁| + |Y q₂|) - l}
  refine (measure_mono ?_).trans (hsum l (zero_le_one.trans hlu) E fun i j k m => ?_)
  · rintro ω ⟨q₁, q₂, hdom, hnear, hbad⟩
    obtain ⟨i, hi⟩ := upper_local_mesh_cover he (X q₁)
    obtain ⟨j, hj⟩ := upper_local_mesh_cover he (Y q₁)
    obtain ⟨k, hk⟩ := upper_local_mesh_cover he (X q₂)
    obtain ⟨m, hm⟩ := upper_local_mesh_cover he (Y q₂)
    exact mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨k, mem_iUnion.mpr
      ⟨m, q₁, q₂, ⟨⟨hdom, hnear⟩, hi, hj, hk, hm⟩, hbad⟩⟩⟩⟩
  let r := e * k - e * i + 2 * a
  let y := e * m - e * j
  let U := 1 + l + |(i : ℝ)| + |(j : ℝ)| + |(k : ℝ)| + |(m : ℝ)|
  have hU : 1 ≤ U := by
    dsimp only [U]
    linarith only [hlu, abs_nonneg (i : ℝ), abs_nonneg (j : ℝ), abs_nonneg (k : ℝ), abs_nonneg (m :
      ℝ)]
  have hyU : |y| ≤ U := by
    have hh := abs_sub (e * (m : ℝ)) (e * (j : ℝ))
    rw [abs_mul, abs_mul e (j : ℝ), abs_of_pos he] at hh
    dsimp only [U]
    linarith only [hh, show y = e * m - e * j from rfl,
      mul_le_mul_of_nonneg_right he' (abs_nonneg (m : ℝ)),
      mul_le_mul_of_nonneg_right he' (abs_nonneg (j : ℝ)), hlu, abs_nonneg (i : ℝ), abs_nonneg (k :
        ℝ)]
  let v := b₀ * U ^ (1 / 4 : ℝ)
  have hv : 1 ≤ v := by
    apply upper_local_mesh_rate hb₀
    dsimp only [U]
    dsimp only [L] at hl
    have hh : 0 ≤ 2 * (2 * e + 2 * Rmax + C * e + C / q₀) := by positivity
    linarith only [hl, hh, abs_nonneg (i : ℝ), abs_nonneg (j : ℝ), abs_nonneg (k : ℝ),
      abs_nonneg (m : ℝ)]
  by_cases hdom : ∃ q₁ q₂, domain q₁ q₂ ∧ mesh i j k m q₁ q₂
  swap
  · have heq : E i j k m = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.2
      rintro ω ⟨q₁, q₂, h, _⟩
      exact hdom ⟨q₁, q₂, h⟩
    rw [heq, measure_empty]
    exact zero_le
  obtain ⟨q₁, q₂, ⟨⟨h₁, h₁₂, h₂⟩, hnear⟩, hi, hj, hk, hm⟩ := hdom
  obtain ⟨hr, hr', hτ⟩ := upper_local_mesh_geometry hH hCw hT hn₀ hw ht rfl he he' hwN
    hσ hlam hlam' h₁ h₁₂ h₂ hnear hi hj hk hm
  change a ≤ r at hr
  change r ≤ Rmax at hr'
  have hr₀ := ha₀.trans_le hr
  have hshape := upper_local_mesh_shape μ (div_pos hw hn₀) hd hr₀ (d := y)
  have hW := upper_local_pairWeight_le hρ hρ' ha hr hr' hU hyU
  have herror := upper_local_mesh_error hC hK hx hb₀ hb₁ hU hv hW
  have htail := hExt n Z x t a hn le_rfl le_rfl hZ hx ht hprof hw₂ hwN
    o (e * i) (e * j) (e * k) (e * m) (by simpa only [one_mul] using hr) hτ v hv
  refine (measure_mono ?_).trans htail
  rintro ω ⟨u₁, u₂, ⟨⟨⟨h₁', h₁₂', h₂'⟩, _⟩, hi', hj', hk', hm'⟩, hbad⟩
  have hY₁ := upper_local_coordY σ hn₀.ne' hw.ne' hlam₀.ne' (u₁ - o)
  have hY₂ := upper_local_coordY σ hn₀.ne' hw.ne' hlam₀.ne' (u₂ - o)
  refine ⟨u₁, u₂, hi', ?_, hk', ?_, ?_⟩
  · change |scCoordY t w (u₁ - o) - e * j| ≤ e
    rwa [hY₁]
  · change |scCoordY t w (u₂ - o) - e * m| ≤ e
    rwa [hY₂]
  let S := |Y u₁| + |Y u₂|
  have hS : 0 ≤ S := by dsimp [S]; positivity
  exact upper_local_near_tail_of_inputs_part1 μ ρ hρ hρ' hCw hH hT hε hq₀ ha ha₀ C θ₀ hC hθ₀ hθ N
    hN he he' hK hη hb₀ hb₁ hbM n Z x t σ hn hx hσ hlam hQ hwN c hc o l hl hn₀ hQ₀ hw hspec hd hlu
    hsmall i j k m hU hyU hv hr hr' hr₀ hshape hW herror ω u₁ u₂ hbad h₁' h₁₂' h₂' hi' hj' hk' hm'
    hS

end FPPCurvature
