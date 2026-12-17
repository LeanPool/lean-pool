/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Minimax.Residues
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Passing a comparison from atoms to closed mixtures -/

@[expose] public section
noncomputable section
open Finset
open scoped ComplexConjugate BigOperators

namespace Chowla.Minimax
open Levels Entropy Entropy.Row Raise

variable {N p : ℕ} {W : Waves} {g : Block N} {A : ℝ}

/-- The maximum exists even when the supremum over individual waves is not attained. -/
theorem support (W : Waves) (g : Block N) :
    ∃ a ∈ W.hull, 0 ≤ (pair (front N a) g).re ∧
      ∀ x ∈ W.atoms, (pair (front N x) g).re ≤ (pair (front N a) g).re := by
  let F : Word → ℝ := fun a => (pair (front N a) g).re
  have hc : Continuous F := by
    simp only [F, pair_re, avg, front]
    refine continuous_finsetSum _ fun i _ => ?_
    exact continuous_const.mul (Complex.continuous_re.comp ((continuous_apply i.val).mul
      continuous_const))
  obtain ⟨a, ha, hmax⟩ := (compact_hull W).exists_isMaxOn ⟨_, W.hull_zero⟩ hc.continuousOn
  refine ⟨a, ha, ?_, fun _ hx => hmax (Waves.mem_hull hx)⟩
  have he : F 0 = 0 := by simp [F, pair, front, cav]
  exact he.symm.trans_le (hmax W.hull_zero)

theorem line_continuous (b : Fin p) (g : Block N) : Continuous fun x => line b x g := by
  simp only [line, expect_eq_sum_div_card]
  refine Continuous.div_const (continuous_finsetSum _ fun i _ => ?_) _
  exact Complex.continuous_re.comp ((continuous_apply i).mul continuous_const)

theorem line_linear (b : Fin p) (g : Block N) (x y : Word) (s t : ℝ) :
    line b (s • x + t • y) g = s * line b x g + t * line b y g := by
  unfold line
  rw [mul_expect, mul_expect, ← expect_add_distrib]
  refine expect_congr rfl fun i _ => ?_
  simp only [Pi.add_apply, Pi.smul_apply, Complex.real_smul, add_mul, mul_assoc,
    Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

theorem line_hull {b : Fin p} (h : ∀ x ∈ W.atoms, line b x g ≤ A)
    {x : Word} (hx : x ∈ W.hull) : line b x g ≤ A := by
  let C := {x : Word | line b x g ≤ A}
  have hc : IsClosed C := isClosed_le (line_continuous b g) continuous_const
  have hv : Convex ℝ C := by
    intro x hx y hy s t hs ht hst
    change line b x g ≤ A at hx
    change line b y g ≤ A at hy
    change line b (s • x + t • y) g ≤ A
    rw [line_linear]
    exact (add_le_add (mul_le_mul_of_nonneg_left hx hs) (mul_le_mul_of_nonneg_left hy ht)).trans_eq
      (by rw [← add_mul, hst, one_mul])
  exact closedConvexHull_min (show W.atoms ⊆ C from fun _ => h _) hv hc hx

/-- The local comparison with any global upper bound on the atomic pairings. -/
def Compare (W : Waves) (b : Fin p) (g : Block N) (ε : ℝ) : Prop :=
  ∀ A : ℝ, (∀ x ∈ W.atoms, (pair (front N x) g).re ≤ A) →
    ∀ x ∈ W.atoms, line b x g ≤ A + ε

theorem Compare.mono {b : Fin p} {ε ε' : ℝ} (h : Compare W b g ε) (he : ε ≤ ε') :
    Compare W b g ε' :=
  fun A hA x hx => (h A hA x hx).trans (add_le_add_right he _)

/-- Local control for a fixed prime, including every exceptional residue in full. -/
theorem pair_prime (hp : 0 < p) (hpN : p ≤ N) {v : Block N} {ε : ℝ}
    (hv : ∀ b : Fin p, ∃ x : Word, W.Scaled 1 x ∧
      ∀ i : Fin N, i.val % p = b.val → v i = x (i.val / p))
    (hg : ∀ i, ‖g i‖ ≤ 1) (hA : ∀ x ∈ W.atoms, (pair (front N x) g).re ≤ A)
    (hε : 0 ≤ A + ε) (E : Finset (Fin p))
    (he : ∀ b, b ∉ E → Compare W b g ε) :
    (pair v g).re ≤ A + ε + ∑ b ∈ E, mass N b := by
  choose x hx hxr using hv
  have hx' (b : Fin p) : x b ∈ W.hull := by
    obtain ⟨a, ha, he⟩ := hx b
    rwa [he, one_smul]
  rw [pair_lines hp v g x hxr]
  calc
    _ ≤ ∑ b : Fin p, (mass N b * (A + ε) + if b ∈ E then mass N b else 0) := by
      refine sum_le_sum fun b _ => ?_
      have hm := mass_nonneg N b
      by_cases hb : b ∈ E
      · rw [ite_eq_left hb]
        have hh := line_le_one hpN b (Waves.hull_bound (hx' b)) hg
        exact (mul_le_of_le_one_right hm hh).trans (le_add_of_nonneg_left (mul_nonneg hm hε))
      · rw [ite_eq_right hb, add_zero]
        exact mul_le_mul_of_nonneg_left (line_hull (he b hb A hA) (hx' b)) hm
    _ = _ := by
      rw [sum_add_distrib, ← sum_mul, sum_mass hp (hp.trans_le hpN), one_mul,
        sum_ite_mem, univ_inter]

end Chowla.Minimax
