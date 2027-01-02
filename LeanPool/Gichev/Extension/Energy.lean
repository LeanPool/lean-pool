/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module

public import LeanPool.Gichev.Three.Uniform

/-!
# Maximizing the Niven energy on a compact box
-/

@[expose] public section

/-! An elementary parameter-dependent maximization principle for positive
    products of affine gaps. Endpoints of the parameter interval are included. -/
noncomputable section
namespace Niven
open Finset Filter Topology
variable {I J : Type} [Fintype J]

/-- The unit cube of configurations indexed by `I`. -/
def box (I : Type) := Set.Icc (0 : I → ℝ) 1

/-- A family of weighted affine gaps with bounded feasible configurations. -/
structure System (I J : Type) where
  /-- Signed gap at a given parameter, configuration and constraint index. -/
  gap : ℝ → (I → ℝ) → J → ℝ
  /-- Positive integer exponent assigned to each gap in the energy product. -/
  wt : J → ℕ
  positive : ∀ j, 0 < wt j
  cont : ∀ j, Continuous fun p : ℝ × (I → ℝ) => gap p.1 p.2 j
  mid : ∀ t x y j, gap t (fun i => (x i + y i) / 2) j = (gap t x j + gap t y j) / 2
  separates : ∀ t x y, (∀ j, gap t x j = gap t y j) → x = y
  bounded : ∀ t x, (∀ j, 0 < gap t x j) → x ∈ box I
  feasible : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∃ x, ∀ j, 0 < gap t x j

namespace System
variable (S : System I J)
/-- Weighted product of the positive parts of all gaps. -/
def energy (t : ℝ) (x : I → ℝ) := ∏ j, max (S.gap t x j) 0 ^ S.wt j
/-- Weighted sum of log gaps, equal to log energy on the feasible region. -/
def phi (t : ℝ) (x : I → ℝ) := ∑ j, (S.wt j : ℝ) * Real.log (S.gap t x j)

theorem energy_cont : Continuous fun p : ℝ × (I → ℝ) => S.energy p.1 p.2 := by
  unfold energy
  exact continuous_finsetProd _ fun j _ => ((S.cont j).max continuous_const).pow _

theorem energy_pos {t : ℝ} {x : I → ℝ} :
    0 < S.energy t x ↔ ∀ j, 0 < S.gap t x j := by
  constructor
  · intro h j
    by_contra! hle
    apply h.ne'
    unfold energy
    exact prod_eq_zero (mem_univ j) (by rw [max_eq_right hle, zero_pow (S.positive j).ne'])
  · exact fun h => prod_pos fun j _ => pow_pos (lt_of_lt_of_le (h j) (le_max_left _ _)) _

theorem phi_eq {t : ℝ} {x : I → ℝ} (h : ∀ j, 0 < S.gap t x j) :
    S.phi t x = Real.log (S.energy t x) := by
  have hp (j : J) : max (S.gap t x j) 0 = S.gap t x j := max_eq_left (h j).le
  simp only [energy, phi, hp, Real.log_prod (fun j _ => (pow_pos (h j) (S.wt j)).ne'), Real.log_pow]

/-- A configuration with positive gaps that maximizes the energy over all configurations. -/
structure Best (t : ℝ) (x : I → ℝ) : Prop where
  pos : ∀ j, 0 < S.gap t x j
  best : ∀ y, S.energy t y ≤ S.energy t x

variable {S}
theorem Best.phi {t : ℝ} {x : I → ℝ} (h : S.Best t x) (y : I → ℝ) (hy : ∀ j, 0 < S.gap t y j) :
    S.phi t y ≤ S.phi t x := by
  rw [S.phi_eq hy, S.phi_eq h.pos]
  exact Real.log_le_log (S.energy_pos.mpr hy) (h.best y)

theorem Best.unique {t : ℝ} {x y : I → ℝ} (h : S.Best t x) (g : S.Best t y) : x = y := by
  by_contra hne
  let m := fun i => (x i + y i) / 2
  have hm (j : J) : 0 < S.gap t m j := by
    rw [show S.gap t m j = _ from S.mid t x y j]
    linarith [h.pos j, g.pos j]
  have claim (j : J) :
      Real.log (S.gap t m j ^ 2) = 2 * Real.log (S.gap t m j) := by rw [Real.log_pow]; norm_num
  have val (j : J) : Real.log (S.gap t x j * S.gap t y j) =
      Real.log (S.gap t x j) + Real.log (S.gap t y j) :=
    Real.log_mul (h.pos j).ne' (g.pos j).ne'
  have strict : S.phi t x + S.phi t y < 2 * S.phi t m := by
    unfold System.phi
    rw [← sum_add_distrib, mul_sum]
    apply sum_lt_sum
    · intro j _
      have hh := Real.log_le_log (mul_pos (h.pos j) (g.pos j))
        (show S.gap t x j * S.gap t y j ≤ S.gap t m j ^ 2 by
          rw [show S.gap t m j = _ from S.mid t x y j]
          nlinarith [sq_nonneg (S.gap t x j - S.gap t y j)])
      rw [claim, val] at hh
      linear_combination (S.wt j : ℝ) * hh
    · have diff : ¬∀ j, S.gap t x j = S.gap t y j := fun hh => hne (S.separates t x y hh)
      obtain ⟨j, hj⟩ := not_forall.mp diff
      refine ⟨j, mem_univ _, ?_⟩
      have hh := Real.log_lt_log (mul_pos (h.pos j) (g.pos j))
        (show S.gap t x j * S.gap t y j < S.gap t m j ^ 2 by
          rw [show S.gap t m j = _ from S.mid t x y j]
          nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hj)])
      rw [claim, val] at hh
      have hj' : 0 < (S.wt j : ℝ) := by exact_mod_cast S.positive j
      nlinarith only [mul_lt_mul_of_pos_left hh hj']
  linarith [h.phi m hm, g.phi m hm]
variable (S)

theorem exists_best (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : ∃ x, S.Best t x := by
  obtain ⟨u, hu⟩ := S.feasible t ht
  have hc : IsCompact (box I) := isCompact_Icc
  have hct : Continuous (S.energy t) := S.energy_cont.comp (continuous_const.prodMk continuous_id)
  obtain ⟨x, _, hx⟩ := hc.exists_isMaxOn ⟨u, S.bounded t u hu⟩ hct.continuousOn
  have hp : 0 < S.energy t x := lt_of_lt_of_le (S.energy_pos.mpr hu) (hx (S.bounded t u hu))
  refine ⟨x, S.energy_pos.mp hp, fun y => ?_⟩
  by_cases hy : 0 < S.energy t y
  · exact hx (S.bounded t y (S.energy_pos.mp hy))
  · exact (le_of_not_gt hy).trans hp.le
end System
end Niven
end
