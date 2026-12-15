/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Gate.Defs
import LeanPool.FPPFluctuations.Gate.Route
import LeanPool.FPPFluctuations.Gate.Aff
import LeanPool.FPPFluctuations.Gate.Save

/-! # Access to the low crossing (growth.tex l.622–645): assembly with eq. `aff` and eq. `save` -/

public section

open IsotropicVariance IsotropicVariance.Paper Set Metric

namespace FPPFluctuations.Gate

open Strip

/-- l.622–645: every new route from either source with total time at most `U' + C₀h' + 1`
(`C₀ = 1 + 2M`, `h' = ϑH`) visits the offset segment of the rectangle's sign at a parameter `t`
before its first visit to `ℬ`, and its time there is at most the first-visit bound of eq.
`upperfirst`, `r + (P+1)ℓ + 2 + (B₂+1)H`. `K₀` depends on `B₂` through `C₄` (eq. `across`:
`K > 4(C₄+2)`); `P ≥ 20` is arbitrary. -/
theorem route_of_regular (m M : ℝ) : ∀ g ϑ B₂ : ℝ, 0 < g → 0 < ϑ →
    ϑ < g / (100 * (1 + 2 * M)) → 1 ≤ B₂ →
    ∃ K₀ : ℝ, ∀ K ≥ K₀, ∀ P : ℝ, 20 ≤ P →
    ∃ Λ₀ : ℝ, ∀ Λ ≥ Λ₀, ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ ∈ Ioc (0 : ℝ) δ₀,
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε ∈ Ioc (0 : ℝ) ε₀,
    ∀ (Fr : Frame m M) (h ℓ H c : ℝ) (p : ℤ × ℤ) (θ σ : ℝ),
      1 ≤ h → h ≤ ε * H → H ≤ ε * ℓ →
      ℓ ≤ ε * Pt.lon (label p) → ℓ ≤ ε * (Fr.n - Pt.lon (label p)) →
      Fr.IsContact h c p → Regular Fr (label p) Λ ℓ δ H → IsTailDir Fr (label p) Λ ℓ θ →
      σ ∈ ({-1, 1} : Finset ℝ) →
      ∀ Fr' : Frame m M, Fr'.n = Fr.n → Fr'.a = Fr.a → Fr'.b = Fr.b →
        (∀ x ∉ gateBox (label p) θ σ K P ℓ H, Fr'.σ x = Fr.σ x) →
        Fr'.d (gateLo (label p) θ σ K P ℓ H) (gateHi (label p) θ σ K P ℓ H) ≤ ℓ - g * H →
        (∀ x ∈ gateBox (label p) θ σ K P ℓ H, ∀ y ∈ gateBox (label p) θ σ K P ℓ H,
          dist x y - B₂ * H ≤ Fr'.d x y) →
        ∀ (i : Bool) (γ : RectifiableCurve (Pt 1)), γ.toFun 0 = source Fr i →
          γ.toFun 1 ∈ terminal Fr.n → (∀ t ∈ Icc (0 : ℝ) 1, γ.toFun t ∈ strip Fr.n) →
          startTime c i + curveCost Fr' γ ≤ Fr'.U c + (1 + 2 * M) * (ϑ * H) + 1 →
          ∃ t ∈ Icc (0 : ℝ) 1, γ.toFun t ∈ offsetSeg (label p) θ σ K P ℓ H ∧
            startTime c i + arcCost Fr' γ t ≤
              Fr.D c (label p) + (P + 1) * ℓ + 2 + (B₂ + 1) * H :=
  route_of_regular_of_aff_of_save m M (aff_of_regular m M) (save_of_regular m M)

end FPPFluctuations.Gate
