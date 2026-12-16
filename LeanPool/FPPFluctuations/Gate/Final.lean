/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Gate.Defs
import LeanPool.FPPFluctuations.Gate.Last
import LeanPool.FPPFluctuations.Gate.Main
import LeanPool.FPPFluctuations.Gate.Aff
import LeanPool.FPPFluctuations.Gate.Join
import LeanPool.FPPFluctuations.Gate.Keep
import LeanPool.FPPFluctuations.Gate.RouteMain
import LeanPool.FPPFluctuations.Gate.Side
import LeanPool.FPPFluctuations.Gate.TailDir

/-! # Proposition `gate` (growth.tex §5): assembly of eq. `last` and `gate` from the landed
sub-statements
-/

public section

open IsotropicVariance IsotropicVariance.Paper Set Metric

namespace FPPFluctuations.Gate

open Strip

/-- l.649–660, conditional on the sign property: for every change in `ℛ` satisfying `goodlow` and
`goodlower`, the label `p` is a new contact at `h' = ϑH`, and every new contact `q` at `h'` has
`D'(q) ≤ D'(p) + (P+2)ℓ` (eq. `last` with the explicit constant `C = P + 2`). -/
theorem last_of_regular (m M : ℝ) : ∀ g ϑ B₂ : ℝ, 0 < g → 0 < ϑ →
    ϑ < g / (100 * (1 + 2 * M)) → 1 ≤ B₂ →
    ∃ K₀ : ℝ, ∀ K ≥ K₀, ∃ P₀ : ℝ, ∀ P ≥ P₀, ∃ Λ₀ : ℝ, ∀ Λ ≥ Λ₀,
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ ∈ Ioc (0 : ℝ) δ₀, ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε ∈ Ioc (0 : ℝ) ε₀,
    ∀ (Fr : Frame m M) (h ℓ H c : ℝ) (p : ℤ × ℤ) (θ σ : ℝ),
      1 ≤ h → h ≤ ε * H → H ≤ ε * ℓ →
      ℓ ≤ ε * Pt.lon (label p) → ℓ ≤ ε * (Fr.n - Pt.lon (label p)) →
      Fr.IsContact h c p → Regular Fr (label p) Λ ℓ δ H → IsTailDir Fr (label p) Λ ℓ θ →
      σ ∈ ({-1, 1} : Finset ℝ) →
      (∀ y ∈ offsetSeg (label p) θ σ K P ℓ H, Fr.IsTypeA c y) →
      ∀ Fr' : Frame m M, Fr'.n = Fr.n → Fr'.a = Fr.a → Fr'.b = Fr.b →
        (∀ x ∉ gateBox (label p) θ σ K P ℓ H, Fr'.σ x = Fr.σ x) →
        Fr'.d (gateLo (label p) θ σ K P ℓ H) (gateHi (label p) θ σ K P ℓ H) ≤ ℓ - g * H →
        (∀ x ∈ gateBox (label p) θ σ K P ℓ H, ∀ y ∈ gateBox (label p) θ σ K P ℓ H,
          dist x y - B₂ * H ≤ Fr'.d x y) →
        Fr'.IsContact (ϑ * H) c p ∧
          ∀ q : ℤ × ℤ, Fr'.IsContact (ϑ * H) c q →
            Fr'.D c (label q) ≤ Fr'.D c (label p) + (P + 2) * ℓ :=
  last_of_regular_of_subs m M (route_of_regular m M) (aff_box_of_regular m M) (keep_of_regular m M)
    (join_of_regular m M)

/-- **Proposition `gate`** (l.535–545). Constants in the paper's order (l.510–518, l.662, R3-01):
`g, ϑ` (eq. `savingconstants`; here only `0 < g` is needed, `g ≤ min(1, c₁)` is the consumer's
condition), `B₂ ≥ 1`, then successively large `K`, `P`, `Λ`, then small `δ`, then the abstract
"`h` sufficiently large": `h ≤ εH`, `H ≤ εℓ`, and `ℓ ≤ ε·(distance of p to either face)` (the
paper's `h^{6000}`, l.518). Given the old frame, a contact `p` at `h, c` and `regular`, there are
a net direction `θ` and a sign `σ` such that for *every* new frame (same strip and sources) whose
density agrees with the old one off `ℬ` and which satisfies `goodlow` and `goodlower`, `p` is a
contact at `h' = ϑH` and every such contact `q` has `D'(q) ≤ D'(p) + (P+2)ℓ` (eq. `last`). -/
theorem gate (m M : ℝ) :
    ∀ g ϑ B₂ : ℝ, 0 < g → 0 < ϑ → ϑ < g / (100 * (1 + 2 * M)) → 1 ≤ B₂ →
    ∃ K₀ : ℝ, ∀ K ≥ K₀, ∃ P₀ : ℝ, ∀ P ≥ P₀, ∃ Λ₀ : ℝ, ∀ Λ ≥ Λ₀,
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ ∈ Ioc (0 : ℝ) δ₀, ∃ ε : ℝ, 0 < ε ∧
    ∀ (Fr : Frame m M) (h ℓ H c : ℝ) (p : ℤ × ℤ),
      1 ≤ h → h ≤ ε * H → H ≤ ε * ℓ →
      ℓ ≤ ε * Pt.lon (label p) → ℓ ≤ ε * (Fr.n - Pt.lon (label p)) →
      Fr.IsContact h c p → Regular Fr (label p) Λ ℓ δ H →
      ∃ θ ∈ dirNet ℓ, ∃ σ ∈ ({-1, 1} : Finset ℝ),
        ∀ Fr' : Frame m M, Fr'.n = Fr.n → Fr'.a = Fr.a → Fr'.b = Fr.b →
          (∀ x ∉ gateBox (label p) θ σ K P ℓ H, Fr'.σ x = Fr.σ x) →
          Fr'.d (gateLo (label p) θ σ K P ℓ H) (gateHi (label p) θ σ K P ℓ H) ≤ ℓ - g * H →
          (∀ x ∈ gateBox (label p) θ σ K P ℓ H, ∀ y ∈ gateBox (label p) θ σ K P ℓ H,
            dist x y - B₂ * H ≤ Fr'.d x y) →
          Fr'.IsContact (ϑ * H) c p ∧
            ∀ q : ℤ × ℤ, Fr'.IsContact (ϑ * H) c q →
              Fr'.D c (label q) ≤ Fr'.D c (label p) + (P + 2) * ℓ :=
  gate_of_subs m M (@exists_isTailDir m M) (side_of_regular m M) (last_of_regular m M)

end FPPFluctuations.Gate
