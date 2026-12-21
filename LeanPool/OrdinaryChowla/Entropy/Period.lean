/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Entropy.Haar
public import LeanPool.OrdinaryChowla.Law.Actions
public import LeanPool.OrdinaryChowla.Law.Band

/-! # Transfer of complete-period expectations to the ordinary law -/

@[expose] public section
noncomputable section
open Finset Chowla.Law
open scoped BigOperators
namespace Chowla.Entropy.Haar

theorem Depends.bdd {M : ℕ} [NeZero M] {f : ℕ → ℝ} (hf : Depends M f) :
    Bdd fun _ n => f n := by
  refine ⟨∑ z : ZMod M, |f z.val|, fun _ n => ?_⟩
  have h : f n = f (n : ZMod M).val := hf _ _ (by simp [Nat.ModEq, ZMod.val_natCast])
  dsimp only
  rw [h]
  exact single_le_sum (f := fun z : ZMod M => |f z.val|) (fun _ _ => abs_nonneg _)
    (mem_univ (n : ZMod M))

/-- Shift invariance averages the original function over a complete period. -/
theorem I_eq_mean (u : Cut) (k M : ℕ) [NeZero M] {f : ℕ → ℝ} (hf : Depends M f) :
    I u k (fun _ n => f n) = k * mean M f := by
  have he (n : ℕ) : (𝔼 z : ZMod M, f (n + z.val)) = mean M f := by
    simpa only [mean, Nat.add_comm n] using (mean_shift M hf n)
  calc
    _ = 𝔼 z : ZMod M, I u k (fun _ n => f (n + z.val)) := by
      simp only [I_shift u k hf.bdd, Fintype.expect_const]
    _ = I u k (fun _ n => 𝔼 z : ZMod M, f (n + z.val)) :=
      (I_expect u k univ (fun z : ZMod M => fun _ n => f (n + z.val))
        (fun z _ => (hf.shift z.val).bdd)).symm
    _ = _ := by simp only [he, I_const]

theorem mean_of_dvd {m M : ℕ} [NeZero m] [NeZero M] {f : ℕ → ℝ}
    (hd : m ∣ M) (hf : Depends m f) : mean M f = mean m f := by
  let L := (ZMod.castHom hd (ZMod m)).toAddMonoidHom
  have he (z : ZMod M) : f z.val = f (L z).val := by
    apply hf
    rw [← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val]
    change (z.val : ZMod m) = ZMod.castHom hd (ZMod m) z
    simp only [ZMod.castHom_apply, ZMod.cast_eq_val]
  unfold mean
  rw [← Sieve.expect_hom L (ZMod.castHom_surjective hd) (fun z => f z.val)]
  exact expect_congr rfl fun z _ => he z

end Chowla.Entropy.Haar
