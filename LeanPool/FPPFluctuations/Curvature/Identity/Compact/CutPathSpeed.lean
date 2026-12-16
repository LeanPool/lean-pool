/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Identity.Defs.Sites
public import LeanPool.FPPFluctuations.Curvature.Identity.Defs.Tests
import LeanPool.FPPFluctuations.Curvature.Identity.Compact.CutVisits
import LeanPool.FPPFluctuations.Curvature.Identity.Compact.CutCosts
import LeanPool.FPPFluctuations.Curvature.Identity.Compact.PrefixSpeed
import LeanPool.FPPFluctuations.Curvature.Profile.Defs.BasicAPI
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Initial and terminal displacement estimates for a near-minimizing layered walk. -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice

/-- Apply the dyadic contraction to transition visits, reading from either endpoint. -/
theorem compact_cut_path_speed {μ : PtNorm 1} {t r γ ρ E H C u ε b : ℝ} {ω : Config 1}
    {L : ℕ} (hL : 2 ≤ L) {i j y w : ℤ} {N : ℕ} (hj : j = i + N)
    (hr : 0 < r) (hγ : 0 ≤ γ) (hρ : 0 ≤ ρ) (hρ' : ρ < 1)
    (hE : 0 ≤ E) (hH : 0 ≤ H) (hC : 0 < C)
    (hQ : ∀ l : ℝ, (L : ℝ) ≤ l → 0 < scaleR μ l t)
    (hbQ : ∀ l : ℝ, (L : ℝ) ≤ l → b ≤ scaleR μ l t)
    (hg : ∀ l : ℝ, (L : ℝ) ≤ l → scaleR μ (2 * l) t ≤ 2 * scaleR μ l t)
    (hiter : ∀ l : ℝ, (L : ℝ) ≤ l → ∀ w₁ w₂ A₁ A₂ E₁ E₂ E₃ : ℝ,
      0 ≤ E₁ → 0 ≤ E₂ → 0 ≤ E₃ → |w₁| ≤ u * l → |w₂| ≤ u * l →
      (1 - ε) * profileK μ t l w₁ - E₁ ≤ A₁ → (1 - ε) * profileK μ t l w₂ - E₂ ≤ A₂ →
      A₁ + A₂ ≤ (1 + ε) * profileK μ t (2 * l) (w₁ + w₂) + E₃ + b →
      |w₁| / scaleW μ l t ≤ ρ * (|w₁ + w₂| / scaleW μ (2 * l) t) +
        C * (1 + (b + E₁ + E₂ + E₃) / scaleR μ l t))
    (π : (latticeGraph 1).Walk (cutSite L i y) (cutSite L j w)) (hπ : IsLayeredWalk L i j π)
    {S : ℝ} (hS : cutReduced μ t L ω i j y w = (S : EReal))
    (hcost : reducedCost μ t (deriv (slopeCost μ) t) ω π ≤ S + b) :
    let z := fun a : ℤ => cutSite L a (walkCutHeight L a π)
    let W := fun a k : ℤ => lineOffset t 0 (z k - z a)
    let Sij := fun a k : ℤ => (cutReduced μ t L ω a k (walkCutHeight L a π)
      (walkCutHeight L k π)).toReal
    (∀ a k : ℤ, i ≤ a → a < k → k ≤ j →
      let l := ((k : ℝ) - a) * L
      |W a k| ≤ u * l ∧
        (1 - ε) * profileK μ t l (W a k) - E * (1 + r / l) ^ γ * scaleR μ l t ≤ Sij a k ∧
        Sij a k ≤ (1 + ε) * profileK μ t l (W a k) + E * (1 + r / l) ^ γ * scaleR μ l t) →
    (∀ m : ℕ, 0 < m → m ≤ N → N < 2 * m →
      |W i (i + m)| / scaleW μ ((m : ℝ) * L) t ≤ H ∧
      |W (j - m) j| / scaleW μ ((m : ℝ) * L) t ≤ H) →
    ∀ m : ℕ, 0 < m → m ≤ N →
      |W i (i + m)| / scaleW μ ((m : ℝ) * L) t ≤
        (H + C * (2 + 4 * E) / (1 - ρ)) * (1 + r / ((m : ℝ) * L)) ^ γ ∧
      |W (j - m) j| / scaleW μ ((m : ℝ) * L) t ≤
        (H + C * (2 + 4 * E) / (1 - ρ)) * (1 + r / ((m : ℝ) * L)) ^ γ := by
  dsimp only
  let z := fun a : ℤ => cutSite L a (walkCutHeight L a π)
  let Y := fun a : ℤ => lineOffset t 0 (z a)
  let Sij := fun a k : ℤ => (cutReduced μ t L ω a k (walkCutHeight L a π)
    (walkCutHeight L k π)).toReal
  have hL' : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have he (a k : ℤ) : lineOffset t 0
      (cutSite L k (walkCutHeight L k π) - cutSite L a (walkCutHeight L a π)) = Y k - Y a :=
    (lineOffset_sub t 0 (z a) (z k)).symm
  have hEq {a k : ℤ} (h : a < k) :
      cutReduced μ t L ω a k (walkCutHeight L a π) (walkCutHeight L k π) =
        (Sij a k : EReal) := by
    have hh := compact_cutReduced_eq_real hL h μ t ω (walkCutHeight L a π) (walkCutHeight L k π)
    dsimp [Sij]
    rw [hh, EReal.toReal_coe]
  have hNear (a k l : ℤ) (hia : i ≤ a) (hak : a < k) (hkl : k < l) (hlj : l ≤ j) :
      Sij a k + Sij k l ≤ Sij a l + b :=
    compact_cut_costs_add_le (by omega : 1 ≤ L) hia hak.le hkl.le hlj π hπ hS
      (hEq hak) (hEq hkl) (hEq (hak.trans hkl)) hcost
  intro hTests hBase
  have hleft (a k : ℕ) (hak : a < k) (hkN : k ≤ N) :
      let l := ((k - a : ℕ) : ℝ) * L
      let v := Y (i + k) - Y (i + a)
      |v| ≤ u * l ∧
        (1 - ε) * profileK μ t l v - E * (1 + r / l) ^ γ * scaleR μ l t ≤ Sij (i + a) (i + k) ∧
        Sij (i + a) (i + k) ≤ (1 + ε) * profileK μ t l v + E * (1 + r / l) ^ γ * scaleR μ l t := by
    have hh := hTests (i + a) (i + k) (by omega) (by omega) (by omega)
    have hlen : (i : ℝ) + k - ((i : ℝ) + a) = ((k - a : ℕ) : ℝ) := by
      rw [Nat.cast_sub hak.le]
      ring
    simpa only [Int.cast_add, Int.cast_natCast, hlen, he] using hh
  have hright (a k : ℕ) (hak : a < k) (hkN : k ≤ N) :
      let l := ((k - a : ℕ) : ℝ) * L
      let v := (-Y (j - k)) - (-Y (j - a))
      |v| ≤ u * l ∧
        (1 - ε) * profileK μ t l v - E * (1 + r / l) ^ γ * scaleR μ l t ≤ Sij (j - k) (j - a) ∧
        Sij (j - k) (j - a) ≤ (1 + ε) * profileK μ t l v + E * (1 + r / l) ^ γ * scaleR μ l t := by
    have hh := hTests (j - k) (j - a) (by omega) (by omega) (by omega)
    have hlen : (j : ℝ) - a - ((j : ℝ) - k) = ((k - a : ℕ) : ℝ) := by
      rw [Nat.cast_sub hak.le]
      ring
    simp only [Int.cast_sub, Int.cast_natCast, hlen, he] at hh
    simpa only [neg_sub_neg] using hh
  have hleft' := compact_prefix_speed hL' hr hγ hρ hρ' hE hH hC hQ hbQ hg hiter
    (fun m => Y (i + m)) (fun a k => Sij (i + a) (i + k))
    (fun a k ha hk => (hleft a k ha hk).1)
    (fun m hm hN => by simpa only [Nat.cast_zero, add_zero] using (hNear i (i + m) (i + (2 * m :
      ℕ)) le_rfl (by omega) (by omega) (by omega)))
    (fun a k ha hk => (hleft a k ha hk).2.1)
    (fun m hm hN => by simpa only [Nat.sub_zero] using (hleft 0 (2 * m) (by omega) hN).2.2)
    (fun m hm hN hl => by simpa only [Nat.cast_zero, add_zero, he] using (hBase m hm hN hl).1)
  have hright' := compact_prefix_speed hL' hr hγ hρ hρ' hE hH hC hQ hbQ hg hiter
    (fun m => -Y (j - m)) (fun a k => Sij (j - k) (j - a))
    (fun a k ha hk => (hright a k ha hk).1)
    (fun m hm hN => by simpa only [Nat.cast_zero, sub_zero, add_comm] using (hNear (j - (2 * m :
      ℕ)) (j - m) j (by omega) (by omega) (by omega) le_rfl))
    (fun a k ha hk => (hright a k ha hk).2.1)
    (fun m hm hN => by simpa only [Nat.sub_zero] using (hright 0 (2 * m) (by omega) hN).2.2)
    (fun m hm hN hl => by simpa only [Nat.cast_zero, sub_zero, neg_sub_neg, he] using
      (hBase m hm hN hl).2)
  intro m hm hmN
  exact ⟨by simpa only [he, Nat.cast_zero, add_zero] using hleft' m hm hmN,
    by simpa only [he, Nat.cast_zero, sub_zero, neg_sub_neg] using hright' m hm hmN⟩

end FPPCurvature
