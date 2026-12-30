/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Paper.Prelim.Energylem.EnergyBound
import LeanPool.SolaUnique.Paper.Prelim.Poincare
import LeanPool.SolaUnique.Library.Common.Sobolev.EnergyNorms
import LeanPool.SolaUnique.Library.Sobolev.TraceRange.Quotient

/-! # Compact: Reference Norm -/

public section

open MeasureTheory

namespace PLaplace.Paper

private theorem ref_norm_of_poincare {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    {p : ℝ} [Fact (1 ≤ p)] {C : ℝ} (hC : 0 ≤ C) (w : SobolevSpace Ω p)
    (hw : eLpNorm (⇑w.value) (ENNReal.ofReal p) (volume.restrict (Ω : Set (Fin n → ℝ))) ≤
      ENNReal.ofReal C * eLpNorm (⇑w.grad) (ENNReal.ofReal p)
        (volume.restrict (Ω : Set (Fin n → ℝ)))) :
    ‖w‖ ≤ (C + 1) * ‖w.grad‖ := by
  have h := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top w.grad)) hw
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC, ← Lp.norm_def, ← Lp.norm_def] at h
  linarith only [sobolev_norm_le_add w, h]

private theorem reference_load_norm_nonneg {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    {p : ℝ} [Fact (1 ≤ p)] (S : Submodule ℝ (SobolevSpace Ω p)) (F : ↥S →L[ℝ] ℝ) :
    0 ≤ ‖F‖ :=
  @ContinuousLinearMap.opNorm_nonneg ℝ ℝ ↥S ℝ _ _ _ _ (Submodule.normedSpace S) _
    (RingHom.id ℝ) F

/-- `lem:compact#reference-norm`: the reference solutions have uniformly
bounded full Sobolev norms. The loads here are the loads of the reference equations, so in the
Neumann branch they are the corrected, balanced loads. -/
theorem lem_compact.reference_norm {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩc : IsConnected (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
    (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (hpn : p < n)
    (ν Λ : ℝ) (hν : 0 < ν) (hνΛ : ν < Λ) (P : Problem)
    (B : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (hB : IsCaratheodory Ω B) (hgrowth : SatisfiesGrowth Ω p hp hpn ν Λ hν hνΛ B)
    (F : ℕ → ↥(P.testSubmodule Ω p) →L[ℝ] ℝ)
    (H : ℕ → SobolevSpace Ω p)
    (hF : ∃ M : ℝ, ∀ j, ‖F j‖ ≤ M)
    (hEq : ∀ j (φ : ↥(P.testSubmodule Ω p)),
      (∫ x in (Ω : Set (Fin n → ℝ)), dot (B x (WithLp.ofLp ((H j).grad x)))
        (WithLp.ofLp ((φ : SobolevSpace Ω p).grad x))) = F j φ)
    (hP : match P, F with
      | .dirichlet, _ =>
        ∃ M : ℝ, ∀ j, ‖(Submodule.Quotient.mk (H j) : TraceSpace Ω hΩb hΩL p)‖ ≤ M
      | .neumann, F =>
        (∀ j, F j ⟨oneSobolev Ω hΩb p, Submodule.mem_top⟩ = 0) ∧
        ∀ j, ∫ x in (Ω : Set (Fin n → ℝ)), (H j).value x = 0) :
    ∃ M : ℝ, ∀ j, ‖H j‖ ≤ M := by
  obtain ⟨M, hM⟩ := hF
  have he : 0 ≤ 1 / (p - 1) := div_nonneg zero_le_one (by linarith)
  have hn : 2 ≤ n := by exact_mod_cast (hp.trans hpn).le
  obtain ⟨D, hD, hPoincare⟩ := eq_poincare Ω hΩb hΩc hΩL p
  obtain ⟨hDir, hNeu⟩ := hPoincare p hp hpn le_rfl
  have hD₀ : 0 ≤ D := zero_le_one.trans hD
  obtain ⟨c, hc, hEnergy⟩ := energylem.energy_bound Ω hΩb hΩc hΩL p hp hpn ν Λ hν hνΛ
  obtain ⟨hED, hEN⟩ := hEnergy B hB hgrowth
  cases P with
  | dirichlet =>
    obtain ⟨T, hT⟩ := hP
    let A := c * (1 + M ^ (1 / (p - 1)) + T)
    refine ⟨(D + 1) * (A + 2 * T) + 2 * T, fun j => ?_⟩
    let g : TraceSpace Ω hΩb hΩL p := Submodule.Quotient.mk (H j)
    have hGj : ‖(H j).grad‖ ≤ A :=
      (hED (F j) g (H j) rfl (hEq j)).trans
        (mul_le_mul_of_nonneg_left
          (add_le_add (add_le_add_right (Real.rpow_le_rpow (reference_load_norm_nonneg _ (F j))
              (hM j) he) _) (hT j))
          hc.le)
    obtain ⟨G, hG, hGn⟩ := exists_lift_le_two hn Ω hΩb hΩL p (one_lt_two.trans hp) g
    have hGT : ‖G‖ ≤ 2 * T := hGn.trans (mul_le_mul_of_nonneg_left (hT j) (by norm_num))
    have hw : H j - G ∈ zeroTraceSubspace Ω p := (Submodule.Quotient.eq _).1 hG.symm
    have hwgrad : ‖(H j - G).grad‖ ≤ A + 2 * T := by
      change ‖(H j).grad - G.grad‖ ≤ _
      exact (norm_sub_le _ _).trans (add_le_add hGj ((WithLp.norm_snd_le _ G.val).trans hGT))
    calc
      ‖H j‖ = ‖(H j - G) + G‖ := by rw [sub_add_cancel]
      _ ≤ ‖H j - G‖ + ‖G‖ := norm_add_le _ _
      _ ≤ (D + 1) * (A + 2 * T) + 2 * T := by
        exact add_le_add ((ref_norm_of_poincare hD₀ _ (hDir _ hw)).trans
          (mul_le_mul_of_nonneg_left hwgrad (by positivity))) hGT
  | neumann =>
    let A := c * (1 + M ^ (1 / (p - 1)))
    refine ⟨(D + 1) * A, fun j => ?_⟩
    have hGj : ‖(H j).grad‖ ≤ A :=
      (hEN (F j) (hP.1 j) (H j) (hP.2 j) (hEq j)).trans
        (mul_le_mul_of_nonneg_left
          (add_le_add_right (Real.rpow_le_rpow (reference_load_norm_nonneg _ (F j)) (hM j) he)
              _) hc.le)
    exact (ref_norm_of_poincare hD₀ _ (hNeu _ (hP.2 j))).trans
      (mul_le_mul_of_nonneg_left hGj (by positivity))

end PLaplace.Paper

end
