/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Freeze.Transfer
public import LeanPool.OrdinaryChowla.Freeze.Slow
public import LeanPool.OrdinaryChowla.Freeze.Period
public import LeanPool.OrdinaryChowla.Progressions.Estimates.NativeRationalRepresentatives
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # Quantitative freezing on one long arithmetic progression

The weighted form only needs an equality of observable values on the
input interval, so the factorization may hold modulo a lattice factor.
-/

@[expose] public section
noncomputable section
open OAI.Erdos3 OAI.Erdos3.RationalFilteredNilmanifold Finset
open scoped TensorProduct BigOperators

namespace Chowla.Freeze

theorem exists_weighted (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {L : Type*} [LieRing L] [LieAlgebra ℚ L]
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      {d : ℕ} (D : RationalFilteredNilmanifold L s d) (T : D.Niltest wt)
      (E b R : Poly D) (H : ℝ) (ℓ : ℕ) (p : ℝ) (m : ℕ) (w : ℕ → ℂ),
      1 ≤ p → Real.exp ((p + C) ^ C) ≤ H → Real.exp (-p) * H ≤ ℓ → (ℓ : ℝ) ≤ Real.exp p * H →
      T.ComplexityLE p → (∀ i < ℓ, ‖w i‖ ≤ 1) →
      (∀ i < ℓ, T.eval (fun _ => i) = sample D T.observable b (valAt D i E) (valAt D i R) i) →
      D.filtration.PolynomialSlowBound D.basis wt (fun _ => H) (Real.exp p) E →
      D.filtration.PolynomialRationalGrid D.basis wt m R → 0 < m → (m : ℝ) ≤ Real.exp p →
      Real.exp (-p) ≤ ‖𝔼 j ∈ range ℓ, w j * T.eval (fun _ => j)‖ →
      Weighted D T.observable b H ℓ (Real.exp ((p + C) ^ C)) w := by
  obtain ⟨a, _, hslow⟩ := exists_slow s
  obtain ⟨b', _, hperiod⟩ := exists_period s
  obtain ⟨c, _, hreps⟩ := exists_native_rational_representatives s
  obtain ⟨C, hC, hlim⟩ := limits a b' c
  refine ⟨C, hC, ?_⟩
  intro L _ _ _ _ _ _ d D T E b R H ℓ p m w hp hH hlo hhi hT hw hf hE hR hm hmp hsig
  have hp0 := zero_le_one.trans hp
  have hh := (Real.exp_pos _).trans_le hH
  have hℓ := (mul_pos (Real.exp_pos _) hh).trans_le hlo
  obtain ⟨B, hB, hpB, hprod, ha, hb, hc, hV⟩ := hlim p hp0
  have hBV : B ≤ Real.exp ((p + C) ^ C) := by linarith only [hB, big hB hV]
  obtain ⟨hsize, hdist⟩ := hslow D p H ℓ hp0 hT.1 hh hℓ hhi E hE
  obtain ⟨t, ht, htb, htp⟩ := hperiod D p hp hT.1 m hm hmp
  obtain ⟨q, hq, hqb, hrep⟩ := hreps D p hp0 hT.1 m hm hmp
  rw [Real.exp_neg] at hlo hsig
  have hlow : H ≤ ℓ * B := by
    have h := (inv_mul_le_iff₀ (Real.exp_pos p)).mp hlo
    rw [mul_comm] at h
    exact h.trans (mul_le_mul_of_nonneg_left hpB (Nat.cast_nonneg ℓ))
  have hsignal := (inv_anti₀ (Real.exp_pos _) hpB).trans hsig
  refine weighted_of_bounds T E b R w hw hf hB hV hH hlow hsignal ht (htb.trans hb)
    (fun x hx i => (hsize x (Nat.cast_le.mpr hx.le) i).trans (ha.trans hBV)) ?_ ?_
  · intro x hx y hy δ hδ hxy
    have hlip : (T.lipBound : ℝ) ≤ Real.exp p := by
      linarith only [Niltest.observable_budget hT, T.normBound.coe_nonneg]
    have hh' := hdist x y (Nat.cast_le.mpr hx.le) (Nat.cast_le.mpr hy.le) δ hδ hxy
    refine (mul_le_mul_of_nonneg_left hh' T.lipBound.coe_nonneg).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_right hlip (Real.exp_pos _).le).trans hprod) hδ
  intro x _
  obtain ⟨r, hbr, hgr, γ, hγ, he⟩ := (hrep _ (grid_value hR x)).1
  refine ⟨r, fun i => (hbr i).trans (hc.trans hBV), ⟨q, hq, hqb.trans (hc.trans hBV), hgr⟩, ?_⟩
  intro j
  refine (htp R hR (x + t * j) x (Nat.add_mul_mod_self_left _ _ _)).trans ?_
  rw [he]
  exact QuotientGroup.mk_mul_of_mem _ hγ

theorem exists_freezing (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {L : Type*} [LieRing L] [LieAlgebra ℚ L]
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      {d : ℕ} (D : RationalFilteredNilmanifold L s d) (T : D.Niltest wt)
      (E b R : Poly D) (H : ℝ) (ℓ : ℕ) (p : ℝ) (m : ℕ),
      1 ≤ p → Real.exp ((p + C) ^ C) ≤ H → Real.exp (-p) * H ≤ ℓ → (ℓ : ℝ) ≤ Real.exp p * H →
      T.ComplexityLE p → E * b * R = D.filtration.realification.polynomialOrbitCoordinates wt
        T.orbit →
      D.filtration.PolynomialSlowBound D.basis wt (fun _ => H) (Real.exp p) E →
      D.filtration.PolynomialRationalGrid D.basis wt m R → 0 < m → (m : ℝ) ≤ Real.exp p →
      Real.exp (-p) ≤ ‖𝔼 j ∈ range ℓ, T.eval (fun _ => j)‖ →
      Conclusion T b H ℓ (Real.exp ((p + C) ^ C)) := by
  obtain ⟨C, hC, h⟩ := exists_weighted s
  refine ⟨C, hC, ?_⟩
  intro L _ _ _ _ _ _ d D T E b R H ℓ p m hp hH hlo hhi hT he hE hR hm hmp hsig
  apply unweighted
  refine h D T E b R H ℓ p m _ hp hH hlo hhi hT (by simp) ?_ hE hR hm hmp
    (by simpa only [one_mul] using hsig)
  intro i _
  rw [sample, ← map_mul, ← map_mul, he]
  rfl

end Chowla.Freeze
