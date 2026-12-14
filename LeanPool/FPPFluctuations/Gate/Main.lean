/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Gate.Defs
import Mathlib.Tactic.Linarith

/-! # The deterministic gate proposition -/

public section

open IsotropicVariance IsotropicVariance.Paper Set Metric

namespace FPPFluctuations.Gate

open Strip

/-- **Proposition `gate`** (l.535–545). Constants in the paper's order (l.510–518, l.662, R3-01):
`g, ϑ` (eq. `savingconstants`; here only `0 < g` is needed, `g ≤ min(1, c₁)` is the consumer's
condition), `B₂ ≥ 1`, then successively large `K`, `P`, `Λ`, then small `δ`, then the abstract
"`h` sufficiently large": `h ≤ εH`, `H ≤ εℓ`, and `ℓ ≤ ε·(distance of p to either face)` (the
paper's `h^{6000}`, l.518). Given the old frame, a contact `p` at `h, c` and `regular`, there are
a net direction `θ` and a sign `σ` such that for *every* new frame (same strip and sources) whose
density agrees with the old one off `ℬ` and which satisfies `goodlow` and `goodlower`, `p` is a
contact at `h' = ϑH` and every such contact `q` has `D'(q) ≤ D'(p) + (P+2)ℓ` (eq. `last`).
The tail-direction, side-selection, and last-contact results are explicit inputs. -/
theorem gate_of_subs (m M : ℝ)
    (tail : ∀ (Fr : Frame m M) {x : Pt 1} {Λ ℓ : ℝ} (_hx : x ∈ strip Fr.n),
        0 < Λ * ℓ → Λ * ℓ < Fr.n - Pt.lon x → 0 < ℓ → ∃ θ, IsTailDir Fr x Λ ℓ θ)
    (side : ∀ K P : ℝ, 0 < K → 20 ≤ P →
        ∃ Λ₀ : ℝ, ∀ Λ ≥ Λ₀, ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ ∈ Ioc (0 : ℝ) δ₀,
        ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε ∈ Ioc (0 : ℝ) ε₀,
        ∀ (Fr : Frame m M) (h ℓ H c : ℝ) (p : ℤ × ℤ) (θ : ℝ),
          1 ≤ h → h ≤ ε * H → H ≤ ε * ℓ →
          ℓ ≤ ε * Pt.lon (label p) → ℓ ≤ ε * (Fr.n - Pt.lon (label p)) →
          Fr.IsContact h c p → Regular Fr (label p) Λ ℓ δ H → IsTailDir Fr (label p) Λ ℓ θ →
          ∃ σ ∈ ({-1, 1} : Finset ℝ), ∀ y ∈ offsetSeg (label p) θ σ K P ℓ H, Fr.IsTypeA c y)
    (last : ∀ g ϑ B₂ : ℝ, 0 < g → 0 < ϑ →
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
                Fr'.D c (label q) ≤ Fr'.D c (label p) + (P + 2) * ℓ)
    : ∀ g ϑ B₂ : ℝ, 0 < g → 0 < ϑ → ϑ < g / (100 * (1 + 2 * M)) → 1 ≤ B₂ →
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
              Fr'.D c (label q) ≤ Fr'.D c (label p) + (P + 2) * ℓ := by
  intro g ϑ B₂ hg hϑ hϑg hB₂
  obtain ⟨K₀, hK₀⟩ := last g ϑ B₂ hg hϑ hϑg hB₂
  refine ⟨max K₀ 1, fun K hK => ?_⟩
  have hK1 : (1 : ℝ) ≤ K := le_trans (le_max_right _ _) hK
  obtain ⟨P₀, hP₀⟩ := hK₀ K (le_trans (le_max_left _ _) hK)
  refine ⟨max P₀ 20, fun P hP => ?_⟩
  have hP20 : (20 : ℝ) ≤ P := le_trans (le_max_right _ _) hP
  obtain ⟨Λl, hΛl⟩ := hP₀ P (le_trans (le_max_left _ _) hP)
  obtain ⟨Λs, hΛs⟩ := side K P (by linarith only [hK1]) hP20
  refine ⟨max (max Λl Λs) 1, fun Λ hΛ => ?_⟩
  have hΛ1 : (1 : ℝ) ≤ Λ := le_trans (le_max_right _ _) hΛ
  obtain ⟨δl, hδl, hδl'⟩ := hΛl Λ (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hΛ)
  obtain ⟨δs, hδs, hδs'⟩ := hΛs Λ (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hΛ)
  refine ⟨min δl δs, lt_min hδl hδs, fun δ hδ => ?_⟩
  obtain ⟨εl, hεl, hεl'⟩ := hδl' δ ⟨hδ.1, le_trans hδ.2 (min_le_left _ _)⟩
  obtain ⟨εs, hεs, hεs'⟩ := hδs' δ ⟨hδ.1, le_trans hδ.2 (min_le_right _ _)⟩
  have hΛpos : (0 : ℝ) < Λ := zero_lt_one.trans_le hΛ1
  set ε := min (min εl εs) (1 / (2 * Λ))
  have hεpos : 0 < ε := lt_min (lt_min hεl hεs) (by positivity)
  have hεl1 : ε ≤ εl := le_trans (min_le_left _ _) (min_le_left _ _)
  have hεs1 : ε ≤ εs := le_trans (min_le_left _ _) (min_le_right _ _)
  have hεΛ : ε ≤ 1 / (2 * Λ) := min_le_right _ _
  refine ⟨ε, hεpos, ?_⟩
  intro Fr h ℓ H c p h1 hhH hHℓ hℓp hℓn hp hreg
  have hH : 0 < H := pos_of_mul_pos_right (zero_lt_one.trans_le (h1.trans hhH)) hεpos.le
  have hℓ : 0 < ℓ := pos_of_mul_pos_right (hH.trans_le hHℓ) hεpos.le
  have hgap : 0 < Fr.n - Pt.lon (label p) :=
    pos_of_mul_pos_right (hℓ.trans_le hℓn) hεpos.le
  have hΛℓ : 0 < Λ * ℓ := mul_pos hΛpos hℓ
  have hfar : Λ * ℓ < Fr.n - Pt.lon (label p) := by
    have h2 : 2 * Λ * ℓ ≤ Fr.n - Pt.lon (label p) := by
      have : ℓ ≤ 1 / (2 * Λ) * (Fr.n - Pt.lon (label p)) :=
        le_trans hℓn (mul_le_mul_of_nonneg_right hεΛ hgap.le)
      rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)] at this
      nlinarith only [this]
    linarith only [h2, hΛℓ]
  obtain ⟨θ, hθ⟩ := tail Fr hp.1 hΛℓ hfar hℓ
  obtain ⟨σ, hσ, hside⟩ := hεs' ε ⟨hεpos, hεs1⟩ Fr h ℓ H c p θ h1 hhH hHℓ hℓp hℓn hp hreg hθ
  refine ⟨θ, hθ.1, σ, hσ, fun Fr' hn ha hb hag hlow hlower => ?_⟩
  exact hεl' ε ⟨hεpos, hεl1⟩ Fr h ℓ H c p θ σ h1 hhH hHℓ hℓp hℓn hp hreg hθ hσ hside Fr' hn ha hb
    hag hlow hlower

end FPPFluctuations.Gate
