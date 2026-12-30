/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.DVRaisedGridChannels
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.DVPhysicalBridgeDomination

/-! The good-exterior clearance estimate in Dauvergne–Virág Lemma 7.3. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set PathLaws.DL
open PathLaws.LastPassage.DVRaisedGridChannels
open scoped ENNReal

namespace PathLaws.LastPassage

/-- On the good exterior, the literal conditioned suffix has the clearance
bound of Dauvergne–Virág Lemma 7.3, equation (56), by
`good_grid_bridge_suffix` and `dvPhysicalBridge_parabolic_clearance_mono`. -/
theorem good_exterior_conditioned_clearance {k m : ℕ} {γ T b : ℝ}
    (hk : 3 ≤ k) (hm : 1 ≤ m) (hmcap : 4 * m < k)
    (hγ : 0 ≤ γ) (hγupper : γ ≤ 2) (hT : 0 < T)
    (htime : T ≤ (k : ℝ) ^ (-(2 : ℝ) / 3 - γ)) (hb : 1 ≤ b)
    (hbudget : b ≤ (k : ℝ) ^ (γ / 4) / (m : ℝ))
    (hlog : 4 * Real.log (1 + 3 / ((3 * Real.pi / 2) ^ ((2 : ℝ) / 3) *
      ((2 : ℝ) ^ ((2 : ℝ) / 3) - ((3 : ℝ) / 2) ^ ((2 : ℝ) / 3)))) ≤
      γ * Real.log k)
    (a : AiryBridgeGraph.Vertex (2 * k) 1 → AiryBridgeGraph.Vertex (2 * k) 1 → Bool)
    (z : AiryBridgeRepresentationLaw.LegalFiber
      (5 * (k : ℝ) ^ (-(1 : ℝ) / 3 - γ / 4)) a)
    (hcaps : ∀ v, (AiryBridgeRepresentationLaw.componentRows a v).card ≤ m)
    (L : ℝ → ℝ) (hL : ContinuousOn L (Icc 0 T))
    (hwall : ∀ u ∈ Icc (0 : ℝ) T, L u ≤
      -(3 * Real.pi / 2) ^ ((2 : ℝ) / 3) *
        ((2 * k + 1 : ℕ) : ℝ) ^ ((2 : ℝ) / 3) - u ^ 2 +
          b * (k : ℝ) ^ (-(1 : ℝ) / 3))
    (hmid : ∀ node : Fin 2,
      -(3 * Real.pi / 2) ^ ((2 : ℝ) / 3) *
        ((3 * k / 2 : ℕ) : ℝ) ^ ((2 : ℝ) / 3) -
          (if node = 0 then 0 else T) ^ 2 - b * (k : ℝ) ^ (-(1 : ℝ) / 3) ≤
        z.val ⟨3 * k / 2 - 1, by omega⟩ node)
    (horder : let Δ := (k : ℝ) ^ (-(1 : ℝ) / 3 - γ / 4)
      let J := AiryBridgeSeparatingRank.maximalCut Δ z.val (by omega)
      StrictMono (fun i => z.val (suffixRow J i) 0) ∧
        StrictMono (fun i => z.val (suffixRow J i) 1))
    (habove : let Δ := (k : ℝ) ^ (-(1 : ℝ) / 3 - γ / 4)
      let J := AiryBridgeSeparatingRank.maximalCut Δ z.val (by omega)
      (∀ i, L 0 < z.val (suffixRow J i) 0) ∧
        (∀ i, L T < z.val (suffixRow J i) 1)) :
    let Δ := (k : ℝ) ^ (-(1 : ℝ) / 3 - γ / 4)
    let J := AiryBridgeSeparatingRank.maximalCut Δ z.val (by omega)
    Measurable (fun w : Fin (2 * k) → Fin 2 → ℝ =>
      AiryBridgeSeparatingRank.maximalCut Δ w (by omega)) ∧
    1 - (2 * k - J.val : ℕ) * ENNReal.ofReal (4 * Real.exp (-(b ^ 2) / 64)) ≤
      cond (dvBridgeProduct hT (fun i => z.val (suffixRow J i) 0)
        (fun i => z.val (suffixRow J i) 1) standardWienerPathLaw)
        {p | (∀ i u, L u.val < p i u) ∧ ∀ u, StrictMono (fun i => p i u)}
        (dvBridgeClearance Δ (z.val ⟨J.val - 1, by omega⟩ 0)
          (z.val ⟨J.val - 1, by omega⟩ 1)) := by
  let Δ := (k : ℝ) ^ (-(1 : ℝ) / 3 - γ / 4)
  let J := AiryBridgeSeparatingRank.maximalCut Δ z.val (by omega)
  let n := 2 * k - J.val - 1
  let c := -(3 * Real.pi / 2) ^ ((2 : ℝ) / 3) *
    ((2 * k + 1 : ℕ) : ℝ) ^ ((2 : ℝ) / 3) + b * (k : ℝ) ^ (-(1 : ℝ) / 3)
  let x := suffixEndpoint J z.val 0 (b * Real.sqrt T) c
  let y := suffixEndpoint J z.val 1 (b * Real.sqrt T) (c - T ^ 2)
  -- The good grid gives the measurable cut and the channel margins.
  obtain ⟨hn, _, _, hmeas, hT₁, hw, _, hxy, hgap, hl₀, hl₁, hv₀, hv₁⟩ :=
    good_grid_bridge_suffix hk hm hmcap hγ hγupper hT htime (by linarith) hbudget
      hlog a z hcaps L hwall hmid
  have hs : 0 < b * Real.sqrt T := mul_pos (by linarith) (Real.sqrt_pos.2 hT)
  have hx : StrictMono x := Fin.strictMono_iff_lt_succ.mpr fun i => by
    have h := (hgap i).1
    change b * Real.sqrt T ≤ x i.succ - x i.castSucc at h
    linarith
  have hy : StrictMono y := Fin.strictMono_iff_lt_succ.mpr fun i => by
    have h := (hgap i).2
    change b * Real.sqrt T ≤ y i.succ - y i.castSucc at h
    linarith
  have hcx : ∀ i, c < x i := fun i => by
    have h := hx.monotone (Fin.zero_le i)
    change b * Real.sqrt T ≤ x 0 - c at hl₀
    linarith
  have hcy : ∀ i, c - T ^ 2 < y i := fun i => by
    have h := hy.monotone (Fin.zero_le i)
    change b * Real.sqrt T ≤ y 0 - (c - T ^ 2) at hl₁
    linarith
  -- Channels give the raised law its clearance probability.
  have hc := dvParabolicBridge_conditioned_clearance hT hT₁ hb x y c
    (z.val ⟨J.val - 1, by omega⟩ 0) (z.val ⟨J.val - 1, by omega⟩ 1)
    standardWienerPathLaw standardWienerPathLaw_isBrownian
    (fun i => (hgap i).1) (fun i => (hgap i).2) hl₀ hl₁ hv₀ hv₁
  -- Ordered coupling transfers this downward-closed event to the original law.
  have hcomp := dvPhysicalBridge_parabolic_clearance_mono T hT n L hL c
    (fun i => z.val (suffixRow J i) 0) (fun i => z.val (suffixRow J i) 1) x y
    horder.1 horder.2 hx hy habove.1 habove.2 hcx hcy
    (fun i => (hxy i).1) (fun i => (hxy i).2) hw Δ
    (z.val ⟨J.val - 1, by omega⟩ 0) (z.val ⟨J.val - 1, by omega⟩ 1)
  refine ⟨hmeas, ?_⟩
  have he : ((2 * k - J.val : ℕ) : ℝ≥0∞) = ((n + 1 : ℕ) : ℝ≥0∞) := congrArg (fun q : ℕ => (q :
    ℝ≥0∞)) hn.symm
  rw [he]
  exact hc.trans hcomp

end PathLaws.LastPassage
