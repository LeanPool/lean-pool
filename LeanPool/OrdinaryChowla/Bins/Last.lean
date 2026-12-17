/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Bins.Supply
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The final prime band

These bounds allow any indexing of the selected suffix sites. They also
allow either integer or dyadic rounding when choosing the prime band.
Three suffix slots suffice for the separation used in record counting.
-/

@[expose] public section
noncomputable section
open Finset Chowla.Entropy Chowla.Sample.Schedule
open Chowla.Entropy.StageBins (Label chosen)
namespace Chowla.Bins

variable {ι : Type*} [Fintype ι] {Q K P : ℕ}

namespace Supply

private theorem prod_ratios (Q z : ℕ) :
    X Q 0 * ∏ t ∈ range z, (X Q (t + 1) / X Q t) = X Q z := by
  induction z with
  | zero => simp
  | succ z ih =>
    rw [prod_range_succ, ← mul_assoc, ih, mul_div_cancel₀ _ (X_pos ..).ne']

variable (s : Supply Q)

/-- The product of any selection of earlier bin lengths is bounded by
the deterministic envelope immediately before the next site. -/
theorem selection_X (t : ι → ℕ) (hi : Function.Injective t) {z : ℕ} (hz : ∀ i, t i < z)
    (a : Label (s.site ∘ t)) :
    Fixed.X (chosen (s.site ∘ t) a) ≤ X Q z := by
  let b := chosen (s.site ∘ t) a
  let g := fun u => X Q (u + 1) / X Q u
  have h₁ (u : ℕ) : 1 ≤ g u := (one_le_div (X_pos ..)).mpr (X_mono Q (Nat.le_succ u))
  have ht : univ.image t ⊆ range z := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := mem_image.mp hx
    exact mem_range.mpr (hz i)
  calc
    _ ≤ ∏ u ∈ range z, g u := by
      refine prod_le_prod_of_injOn₀ t hi.injOn ht (fun i _ => ?_)
        (fun i _ => (b i).x_pos.le) (fun u _ _ => h₁ u)
      exact (le_div_iff₀ (X_pos ..)).mpr
        ((mul_comm _ _).le.trans (s.site_X (t i) (a i)))
    _ ≤ _ := (le_mul_of_one_le_left
      (prod_nonneg (fun u _ => zero_le_one.trans (h₁ u))) (X_gt_one Q 0).le).trans_eq
        (prod_ratios Q z)

/-- The geometric input to the last-slot atom estimate. -/
theorem last_dominates (t : ι → ℕ) (hi : Function.Injective t) {z : ℕ} (hz : ∀ i, t i < z)
    (a : Label (s.site ∘ t)) (i : (s.site z).Label) :
    (200 : ℝ) ^ 4 * 2 ≤ ((s.site z).bin i).x ∧
      Fixed.X (chosen (s.site ∘ t) a) ≤ ((s.site z).bin i).x := by
  have hl : (200 : ℝ) ^ 4 ≤ X Q z := s.ranges.large.trans (X_mono _ (Nat.zero_le _))
  have h₁ := (s.adm z).lo i
  constructor
  · exact (by norm_num : (200 : ℝ) ^ 4 * 2 ≤ ((200 : ℝ) ^ 4) ^ 4).trans
      ((pow_le_pow_left₀ (by norm_num) hl _).trans h₁)
  · exact (s.selection_X t hi hz a).trans
      ((le_self_pow₀ (X_gt_one Q z).le (by decide)).trans h₁)

omit [Fintype ι] in
theorem selection_lower (t : ι → ℕ) {z : ℕ} (hz : ∀ i, z ≤ t i)
    (hK : (K : ℝ) ≤ X Q z) (a : Label (s.site ∘ t)) (i : ι) :
    (K : ℝ) ^ 4 ≤ (chosen (s.site ∘ t) a i).x :=
  (pow_le_pow_left₀ (by positivity) (hK.trans (X_mono Q (hz i))) _).trans
    ((s.adm (t i)).lo (a i))

omit [Fintype ι] in
theorem selection_separate (t : ι → ℕ) (hi : Function.Injective t) :
    StageBins.Separate (s.site ∘ t) :=
  fun _ _ h => s.site_separate (hi.ne h)

theorem selection_d_le (t : ι → ℕ) (a : Label (s.site ∘ t))
    (c : Fixed.Choice (chosen (s.site ∘ t) a)) :
    (Fixed.d (chosen (s.site ∘ t) a) c : ℝ) ≤
      (1 + 1 / (n Q : ℝ) ^ 2) ^ (Fintype.card ι) * Fixed.X (chosen (s.site ∘ t) a) := by
  let b := chosen (s.site ∘ t) a
  let w := 1 + 1 / (n Q : ℝ) ^ 2
  unfold Fixed.d step
  rw [Nat.cast_prod]
  calc
    _ ≤ ∏ i, w * (b i).x :=
      prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (fun i _ =>
        (s.adm (t i)).narrow (a i) _ (c i).property)
    _ = _ := by rw [prod_mul_distrib, prod_const, card_univ]; rfl

end Supply

/-- A suffix with sufficiently many slots above the prefix cutoff K. -/
structure SeparatedBand (K P : ℕ) (b : ι → Bin) : Prop where
  cutoff : 4 ≤ K
  count : 3 ≤ Fintype.card ι
  wide : ∀ i, (K : ℝ) ^ 4 ≤ (b i).x
  lo : (P : ℝ) ≤ Fixed.X b
  hi : Fixed.X b < 2 * (P : ℝ)

namespace SeparatedBand

variable {b : ι → Bin}

theorem of_floor (hK : 4 ≤ K) (hc : 3 ≤ Fintype.card ι)
    (hw : ∀ i, (K : ℝ) ^ 4 ≤ (b i).x) :
    SeparatedBand K ⌊Fixed.X b⌋₊ b := by
  have hone : 1 ≤ Fixed.X b := one_le_prod₀ fun i _ => (b i).hx
  have h₁ : (1 : ℝ) ≤ ⌊Fixed.X b⌋₊ :=
    by exact_mod_cast (show 1 ≤ ⌊Fixed.X b⌋₊ from Nat.floor_pos.mpr hone)
  exact ⟨hK, hc, hw, Nat.floor_le (Fixed.X_pos b).le,
    by linarith only [h₁, Nat.lt_floor_add_one (Fixed.X b)]⟩

variable (g : SeparatedBand K P b)
include g

theorem large : K ^ 9 ≤ P := by
  have hk : (4 : ℝ) ≤ K := by exact_mod_cast g.cutoff
  have he : (K : ℝ) ^ 12 ≤ Fixed.X b := by
    calc
      _ = ((K : ℝ) ^ 4) ^ 3 := by rw [← pow_mul]
      _ ≤ ((K : ℝ) ^ 4) ^ (Fintype.card ι) :=
        pow_le_pow_right₀ (one_le_pow₀ (by linarith)) g.count
      _ = ∏ _i : ι, (K : ℝ) ^ 4 := by rw [prod_const, card_univ]
      _ ≤ _ := prod_le_prod₀ (fun _ _ => by positivity) (fun i _ => g.wide i)
  have h₃ : 2 ≤ (K : ℝ) ^ 3 :=
    (by linarith : (2 : ℝ) ≤ K).trans (le_self_pow₀ (by linarith) (by decide))
  have h : 2 * (K : ℝ) ^ 9 ≤ (K : ℝ) ^ 12 := by
    rw [show 12 = 3 + 9 by rfl, pow_add]
    exact mul_le_mul_of_nonneg_right h₃ (by positivity)
  exact_mod_cast (by linarith only [h, he, g.hi] : (K : ℝ) ^ 9 ≤ P)

theorem lower : ∀ p ∈ Fixed.S b, K ^ 3 < p := by
  intro p hp
  obtain ⟨i, _, hi⟩ := mem_biUnion.mp hp
  have h : K ^ 4 ≤ p := by exact_mod_cast (g.wide i).trans ((b i).lo p hi)
  exact (Nat.pow_lt_pow_right (by have := g.cutoff; omega) (by decide : 3 < 4)).trans_le h

/-- Separation by a power of the prefix cutoff pays for the public
residue table of the suffix. -/
theorem record : ∀ p ∈ Fixed.S b, p * K ^ 7 ≤ P := by
  classical
  intro p hp
  obtain ⟨i, _, hi⟩ := mem_biUnion.mp hp
  have hk : (4 : ℝ) ≤ K := by exact_mod_cast g.cutoff
  let S := (univ : Finset ι).erase i
  have hc : 2 ≤ S.card := by
    rw [show S = univ.erase i from rfl, card_erase_of_mem (mem_univ i), card_univ]
    have := g.count
    omega
  have hs : (K : ℝ) ^ 8 ≤ ∏ j ∈ S, (b j).x := by
    calc
      _ = ((K : ℝ) ^ 4) ^ 2 := by rw [← pow_mul]
      _ ≤ ((K : ℝ) ^ 4) ^ S.card := pow_le_pow_right₀ (one_le_pow₀ (by linarith)) hc
      _ = ∏ _j ∈ S, (K : ℝ) ^ 4 := by rw [prod_const]
      _ ≤ _ := prod_le_prod₀ (fun _ _ => by positivity) (fun j _ => g.wide j)
  have hh : 2 * ((p : ℝ) * K ^ 7) ≤ Fixed.X b := by
    calc
      _ = (2 * p : ℝ) * K ^ 7 := (mul_assoc _ _ _).symm
      _ ≤ ((b i).x * K) * (K : ℝ) ^ 7 := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        linarith only [(b i).hi p hi, mul_le_mul_of_nonneg_left hk (b i).x_pos.le]
      _ = (b i).x * (K : ℝ) ^ 8 := by ring
      _ ≤ (b i).x * ∏ j ∈ S, (b j).x :=
        mul_le_mul_of_nonneg_left hs (b i).x_pos.le
      _ = Fixed.X b := mul_prod_erase _ (fun j => (b j).x) (mem_univ i)
  exact_mod_cast (by linarith only [hh, g.hi] : (p : ℝ) * K ^ 7 ≤ P)

theorem upper : ∀ p ∈ Fixed.S b, p < P := by
  intro p hp
  have hk := g.cutoff
  have h : 1 < K ^ 7 := one_lt_pow₀ (by omega) (by decide)
  exact (lt_mul_of_one_lt_right (Fixed.prime b hp).pos h).trans_le (g.record p hp)

theorem d_lower (c : Fixed.Choice b) : P ≤ Fixed.d b c := by
  exact_mod_cast g.lo.trans (Fixed.X_le b c)

theorem d_upper (c : Fixed.Choice b) (hc : (Fixed.d b c : ℝ) ≤ 3 / 2 * Fixed.X b) :
    Fixed.d b c ≤ 3 * P := by
  exact_mod_cast (by linarith only [hc, g.hi] : (Fixed.d b c : ℝ) ≤ 3 * P)

end SeparatedBand

end Chowla.Bins
