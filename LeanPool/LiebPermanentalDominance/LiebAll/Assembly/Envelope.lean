/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Scalar.Parameters
public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Peel
public import LeanPool.LiebPermanentalDominance.LiebAll.Permanent.Principal

/-! # Comparing the cycle envelope with the four permanent bounds -/

public section
namespace Lieb.AllOrders
open scoped ComplexOrder
open Matrix Lieb.Frame Phase LiebAll.Cycles LiebAll.Cycles.Bands Real

variable {n : ℕ}

/-- The loss-free part of the permanent estimate. -/
@[expose] def BaseBound (M r s α : ℝ) : Prop :=
  ∀ {n : ℕ} (V X : Mat n) (q : Fin n → ℝ), (∀ i, (V * Vᴴ) i i = 1) →
    X.PosSemidef → q = weights V X r s → Capped V q M →
    M * X.trace.re = ∑ i, q i * row V X i →
    exp (cost q + α * frobSq (V * Vᴴ) q) ≤ (V * Vᴴ).permanent.re

theorem envelope_lower {P H x : ℝ}
    (h₀ : exp (H + 279849 / 5000000 * x) ≤ P)
    (h₁ : exp (H + (10 / 100 * x - 17 / 1000 * n)) ≤ P)
    (h₂ : exp (H + (12 / 100 * x - 25 / 1000 * n)) ≤ P)
    (h₃ : exp (H + (14 / 100 * x - 52 / 1000 * n)) ≤ P)
    (m : ℕ) (hm : n ≤ m) :
    exp (H + envelope m x) ≤ P := by
  have hnm : (n:ℝ) ≤ m := by exact_mod_cast hm
  have hp : 0 < P := (exp_pos _).trans_le h₀
  rw [← le_log_iff_exp_le hp] at h₀ h₁ h₂ h₃ ⊢
  rw [envelope, ← le_sub_iff_add_le', max_le_iff, max_le_iff, max_le_iff]
  exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

theorem frame_comparison (hb : BaseBound (15 / 4) (14 / 100) (59 / 100) (279849 / 5000000))
    (A : Mat n) (ha : A.PosSemidef) (hd : ∀ i, A i i = 1) :
    ∃ H x : ℝ, 0 ≤ H ∧ 0 ≤ x ∧ SignedHypothesis A H x (15/4) (matchCap n) ∧
      ∀ m : ℕ, n ≤ m → exp (H + envelope m x) ≤ A.permanent.re := by
  obtain ⟨V,rfl⟩ := gram_repr ha
  obtain ⟨X,hX,hc,he⟩ := exists_multiplier V (M := 15/4) (r := 14/100) (s := 59/100)
    (by norm_num) (by norm_num) (by norm_num)
  let q := weights V X (14/100) (59/100)
  have hq : ∀ i, 0 < q i := fun i => response_pos _ _ (by norm_num)
  refine ⟨cost q, frobSq (V * Vᴴ) q, cost_nonneg hq, frobSq_nonneg _ hq,
    hc.signed (by norm_num) hq, envelope_lower (hb V X q hd hX rfl hc he) ?_ ?_ ?_⟩
  · have h := Scalar.Data.low375_row
    rw [show (375:ℝ)/100 = 15/4 by norm_num] at h
    exact h.lower (by norm_num) (by norm_num) (by norm_num) (by norm_num) hd hX rfl hc he
  · have h := Scalar.Data.mid375_row
    rw [show (375:ℝ)/100 = 15/4 by norm_num] at h
    exact h.lower (by norm_num) (by norm_num) (by norm_num) (by norm_num) hd hX rfl hc he
  · have h := Scalar.Data.high375_row
    rw [show (375:ℝ)/100 = 15/4 by norm_num] at h
    exact h.lower (by norm_num) (by norm_num) (by norm_num) (by norm_num) hd hX rfl hc he

open YoungDiagram LiebAll.Cycles.Shape

/-- The finite comparison at a given partition with the remaining
permanent, width and short-support assumptions made explicit. -/
theorem finite_comparison (hb : BaseBound (15 / 4) (14 / 100) (59 / 100) (279849 / 5000000))
    {h : ℕ} (p : Nat.Partition n) (he : (ofPartition p).colLen 0 = h)
    (hl : 144 ≤ n) (hu : n ≤ 528) (hh : 12 ≤ h)
    (hrow : ∀ i < h, h ≤ (ofPartition p).rowLen i)
    (hwide : (ofPartition p).rowLen 0 ≤ LiebAll.Rank.widthBound n h)
    (hsmall : n ≤ 219 → (datum n h).Spec p → Short p (cellFor n h) (targets n))
    (hmid : 220 ≤ n → (datum n h).Spec p →
      Short p (midFor n h).cell (midFor n h).target)
    (A : Mat n) (ha : A.PosSemidef) (hd : ∀ i, A i i = 1) :
    (normImmanant p A).re ≤ A.permanent.re := by
  obtain ⟨H,x,hH,hx,hs,henv⟩ := frame_comparison hb A ha hd
  obtain ⟨m,hm,h⟩ := immanant_le_of_width p he hl hu hh hrow hwide hsmall hmid hd hH hx hs
  exact h.trans (henv m hm)

end Lieb.AllOrders
