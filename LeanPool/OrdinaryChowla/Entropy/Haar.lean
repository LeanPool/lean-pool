/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Entropy.Incidence
public import LeanPool.OrdinaryChowla.Sieve.CRT
import Mathlib.Tactic.Positivity

/-! # Residue averages over a complete period -/

@[expose] public section
noncomputable section
open Finset Chowla.Erase
open scoped BigOperators
namespace Chowla.Entropy.Haar

/-- The value depends only on the residue class modulo q. -/
def Depends (q : ℕ) (f : ℕ → ℝ) : Prop :=
  ∀ x y, x ≡ y [MOD q] → f x = f y

variable {ι : Type*} {m n : ℕ} {f g : ℕ → ℝ}

theorem Depends.of_dvd (h : Depends m f) (hd : m ∣ n) : Depends n f :=
  fun x y he => h x y (he.of_dvd hd)

theorem Depends.const (q : ℕ) (c : ℝ) : Depends q (fun _ => c) :=
  fun _ _ _ => rfl

theorem Depends.mul (h : Depends m f) (h' : Depends m g) :
    Depends m (fun z => f z * g z) := by
  intro x y he
  exact congrArg₂ (· * ·) (h x y he) (h' x y he)

theorem Depends.map (h : Depends m f) (F : ℝ → ℝ) :
    Depends m (fun z => F (f z)) := fun x y he => congrArg F (h x y he)

theorem Depends.shift (h : Depends m f) (v : ℕ) : Depends m (fun z => f (z + v)) :=
  fun _ _ he => h _ _ (he.add_right v)

theorem Depends.prod (S : Finset ι) {q : ι → ℕ} {F : ι → ℕ → ℝ}
    (h : ∀ i ∈ S, Depends (q i) (F i)) : Depends (∏ i ∈ S, q i) (fun z => ∏ i ∈ S, F i z) :=
  fun x y he => prod_congr rfl fun i hi => h i hi x y (he.of_dvd (dvd_prod_of_mem _ hi))

theorem Depends.mark (q : ℕ) : Depends q (Erase.mark q) := by
  intro x y he
  simp only [Erase.mark, Nat.dvd_iff_mod_eq_zero, show x % q = y % q from he]

theorem Depends.exclusion (q : ℕ) : Depends q (Entropy.exclusion q) := by
  intro x y he
  simp only [Entropy.exclusion, Nat.dvd_iff_mod_eq_zero, show x % q = y % q from he]

/-- Uniform residue average at a positive period. -/
def mean (M : ℕ) [NeZero M] (F : ℕ → ℝ) : ℝ := 𝔼 z : ZMod M, F z.val

variable (M : ℕ) [NeZero M]

@[simp] theorem mean_const (c : ℝ) : mean M (fun _ => c) = c :=
  Fintype.expect_const _

theorem mean_add (f g : ℕ → ℝ) :
    mean M (fun z => f z + g z) = mean M f + mean M g := expect_add_distrib _ _ _

theorem mean_sub (f g : ℕ → ℝ) :
    mean M (fun z => f z - g z) = mean M f - mean M g := expect_sub_distrib _ _ _

theorem mean_mul_const (f : ℕ → ℝ) (c : ℝ) :
    mean M (fun z => f z * c) = mean M f * c := (expect_mul _ _ _).symm

theorem mean_const_mul (c : ℝ) (f : ℕ → ℝ) :
    mean M (fun z => c * f z) = c * mean M f := (mul_expect _ _ _).symm

theorem mean_sum (S : Finset ι) (F : ι → ℕ → ℝ) :
    mean M (fun z => ∑ i ∈ S, F i z) = ∑ i ∈ S, mean M (F i) :=
  expect_sum_comm _ _ _

theorem mean_mono (h : ∀ z, f z ≤ g z) : mean M f ≤ mean M g :=
  expect_le_expect (fun z _ => h z.val)

theorem mean_nonneg (h : ∀ z, 0 ≤ f z) : 0 ≤ mean M f :=
  (mean_const M 0).symm.le.trans (mean_mono M h)

theorem mean_shift (h : Depends M f) (v : ℕ) :
    mean M (fun z => f (z + v)) = mean M f := by
  apply Fintype.expect_equiv (Equiv.addRight (v : ZMod M))
  intro z
  refine h _ _ ((ZMod.natCast_eq_natCast_iff _ _ _).mp ?_)
  simp

theorem mean_mark {p : ℕ} (hd : p ∣ M) : mean M (mark p) = 1 := by
  have hp : 0 < p := Nat.pos_of_dvd_of_pos hd (NeZero.pos _)
  let : NeZero p := ⟨hp.ne'⟩
  let L := (ZMod.castHom hd (ZMod p)).toAddMonoidHom
  have hm (z : ZMod M) : mark p z.val = (if L z = 0 then (1 : ℝ) else 0) * p := by
    have he : p ∣ z.val ↔ L z = 0 := by
      rw [← ZMod.natCast_eq_zero_iff]
      change ((z.val : ZMod p) = 0) ↔ (ZMod.castHom hd (ZMod p) z = 0)
      simp only [ZMod.castHom_apply, ZMod.cast_eq_val]
    simp only [mark, he, ite_mul, one_mul, zero_mul]
  simp only [mean, hm, ← expect_mul, Sieve.expect_hom_value L (ZMod.castHom_surjective hd)
    (0 : ZMod p), ZMod.card]
  exact inv_mul_cancel₀ (by positivity)

theorem mean_exclusion {p : ℕ} (hp : p.Prime) (hd : p ∣ M) :
    mean M (exclusion p) = 1 := by
  have hp' : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hpos : (0 : ℝ) < p := by positivity
  have hm : exclusion p = fun z =>
      (1 - mark p z * (p : ℝ)⁻¹) * (1 - (p : ℝ)⁻¹)⁻¹ := by
    funext z
    by_cases h : p ∣ z <;> simp [exclusion, mark, h, hpos.ne']
  rw [hm, mean_mul_const, mean_sub, mean_const, mean_mul_const, mean_mark M hd, one_mul]
  exact mul_inv_cancel₀ (sub_pos.mpr (inv_lt_one_of_one_lt₀ hp')).ne'

private theorem cast_agree {p : ℕ} (hd : p ∣ M) {x y : ZMod M}
    (he : ZMod.castHom hd (ZMod p) x = ZMod.castHom hd (ZMod p) y) :
    x.val ≡ y.val [MOD p] := by
  rw [← ZMod.natCast_eq_natCast_iff]
  simpa only [ZMod.castHom_apply, ZMod.cast_eq_val] using he

/-- Use the CRT idempotent to translate just one block of residues. -/
theorem mean_mul (hm : m ∣ M) (hn : n ∣ M) (hc : m.Coprime n)
    (hf : Depends m f) (hg : Depends n g) :
    mean M (fun z => f z * g z) = mean M f * mean M g := by
  obtain ⟨d, h1, h0⟩ := Nat.chineseRemainder hc 1 0
  have h1' : (d : ZMod m) = 1 := by
    simpa using (ZMod.natCast_eq_natCast_iff _ _ _).mpr h1
  have h0' : (d : ZMod n) = 0 := by
    simpa using (ZMod.natCast_eq_natCast_iff _ _ _).mpr h0
  have hf' (x y : ZMod M) : f (x + d • y).val = f (x + y).val := by
    apply hf
    apply cast_agree M hm
    simp only [nsmul_eq_mul, map_add, map_mul, map_natCast, h1', one_mul]
  have hg' (x y : ZMod M) : g (x + d • y).val = g x.val := by
    apply hg
    apply cast_agree M hn
    simp only [nsmul_eq_mul, map_add, map_mul, map_natCast, h0', zero_mul, add_zero]
  have h (y : ZMod M) :
      (𝔼 x, f (x + y).val * g x.val) = 𝔼 x : ZMod M, f x.val * g x.val := by
    simpa only [hf', hg'] using
      Sieve.expect_translate (fun x : ZMod M => f x.val * g x.val) (d • y)
  unfold mean
  calc
    _ = 𝔼 y : ZMod M, 𝔼 x, f (x + y).val * g x.val := by simp only [h, Fintype.expect_const]
    _ = 𝔼 x : ZMod M, 𝔼 y, f (x + y).val * g x.val := expect_comm _ _ _
    _ = _ := by
      have ht (x : ZMod M) : (𝔼 y, f (x + y).val) = 𝔼 y : ZMod M, f y.val :=
        Fintype.expect_equiv (Equiv.addLeft x) _ _ (fun _ => rfl)
      simp only [← expect_mul, ht, ← mul_expect]

omit [NeZero M] in
theorem prod_dvd {q : ι → ℕ} (hc : Pairwise (fun i j => (q i).Coprime (q j)))
    (hd : ∀ i, q i ∣ M) (S : Finset ι) : (∏ i ∈ S, q i) ∣ M := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [prod_insert hi]
    have hcop : (q i).Coprime (∏ j ∈ S, q j) :=
      Nat.Coprime.prod_right (fun j hj => hc (fun he => hi (he ▸ hj)))
    exact hcop.mul_dvd_of_dvd_of_dvd (hd i) ih

theorem mean_prod {q : ι → ℕ} {F : ι → ℕ → ℝ}
    (hc : Pairwise (fun i j => (q i).Coprime (q j)))
    (hd : ∀ i, q i ∣ M) (hf : ∀ i, Depends (q i) (F i)) (S : Finset ι) :
    mean M (fun z => ∏ i ∈ S, F i z) = ∏ i ∈ S, mean M (F i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    have hcop : (q i).Coprime (∏ j ∈ S, q j) :=
      Nat.Coprime.prod_right (fun j hj => hc (fun he => hi (he ▸ hj)))
    simp only [prod_insert hi]
    rw [mean_mul M (hd i) (prod_dvd M hc hd S) hcop (hf i)
      (Depends.prod S (fun j _ => hf j)), ih]

end Chowla.Entropy.Haar
