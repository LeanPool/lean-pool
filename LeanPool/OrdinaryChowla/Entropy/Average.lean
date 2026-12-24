/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Entropy.StageBins
public import LeanPool.OrdinaryChowla.Entropy.Period
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Passing from second moments to weighted first moments -/

@[expose] public section
noncomputable section
open Finset Chowla.Erase
open scoped BigOperators
namespace Chowla.Entropy.Haar

variable (M : ℕ) [NeZero M] {f : ℕ → ℝ}

theorem mean_abs_sq_le (f : ℕ → ℝ) : (mean M (fun z => |f z|)) ^ 2 ≤ second M f := by
  let c := mean M (fun z => |f z|)
  have h := mean_nonneg M (fun z => sq_nonneg (|f z| - c))
  simp only [sub_sq, sq_abs] at h
  rw [mean_add, mean_sub, mean_mul_const, mean_const_mul, mean_const] at h
  unfold second
  unfold c at h
  linarith

theorem mean_abs_le {R : ℝ} (h : mean M (fun z => (f z) ^ 2) ≤ R) :
    mean M (fun z => |f z|) ≤ √R :=
  Real.le_sqrt_of_sq_le ((mean_abs_sq_le M f).trans h)

/-- A weight on a coprime period of mass at most one can be inserted
without loss. -/
theorem mean_mul_abs_le {m n : ℕ} {w : ℕ → ℝ}
    (hm : m ∣ M) (hn : n ∣ M) (hc : m.Coprime n)
    (hw : Depends m w) (hf : Depends n f)
    (hW : mean M w ≤ 1) {R : ℝ} (h : mean M (fun z => (f z) ^ 2) ≤ R) :
    mean M (fun z => w z * |f z|) ≤ √R := by
  rw [mean_mul M hm hn hc hw (hf.map abs)]
  exact (mul_le_of_le_one_left (mean_nonneg M (fun z => abs_nonneg (f z))) hW).trans
    (mean_abs_le M h)

/-- Second moment for an arbitrary prior on primes. -/
theorem variance_primes {P : Finset ℕ}
    (hp : ∀ p ∈ P, Nat.Prime p) (hd : ∀ p ∈ P, p ∣ M)
    {w : P → ℝ} (hw : ∀ p, 0 ≤ w p) (hn : ∑ p, w p = 1)
    {δ : ℝ} (hδ : ∀ p, w p * p.val ≤ δ) :
    mean M (fun z => ((∑ p, w p * mark p.val z) - 1) ^ 2) ≤ δ := by
  have hc : Pairwise (fun p q : P => p.val.Coprime q.val) :=
    fun p q h => (Nat.coprime_primes (hp _ p.property) (hp _ q.property)).mpr
      (fun he => h (Subtype.ext he))
  have hF (p : P) := mark_density (hd _ p.property)
  have hv := (density_mixture (dvd_refl M) (fun p => hd _ p.property) hw hn hF).variance
  change mean M (fun z => (mixture w (fun p => mark p.val) z - 1) ^ 2) ≤ δ
  rw [hv, sub_le_iff_le_add, add_comm]
  refine second_mixture_le hc hw hn hF (fun p => ?_)
  exact le_trans (mul_le_mul_of_nonneg_left ((sub_le_self _ zero_le_one).trans
    ((hF p).second_le (mark_le _))) (hw p)) (hδ p)

end Chowla.Entropy.Haar
