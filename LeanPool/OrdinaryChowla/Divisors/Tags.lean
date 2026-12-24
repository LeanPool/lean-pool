/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Divisors.Rows
public import LeanPool.OrdinaryChowla.Divisors.Blocks
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Tags -/

@[expose] public section
noncomputable section
open Finset Chowla.Law
namespace Chowla.Divisors

open Real

/-- Smallest positive multiplier taking a positive `k` to at least `Q` when `Q` is positive. -/
def pad (Q k : ℕ) := (Q - 1) / k + 1

lemma pad_bounds {Q k : ℕ} (hk : Q < 16 * k) (hu : k ≤ Q) :
    pad Q k ∈ Icc 1 16 ∧ Q ≤ k * pad Q k ∧ k * pad Q k < 2 * Q := by
  have hk0 : 0 < k := by omega
  have h1 := (Nat.div_lt_iff_lt_mul hk0).mpr (show Q - 1 < 16 * k by omega)
  have h2 := (Nat.div_lt_iff_lt_mul hk0).mp (Nat.lt_succ_self ((Q - 1) / k))
  have h3 := Nat.div_mul_le_self (Q - 1) k
  unfold pad
  rw [mem_Icc, mul_comm k, Nat.succ_mul]
  rw [Nat.succ_mul] at h2
  exact ⟨⟨Nat.succ_pos _, h1⟩, by omega, by omega⟩

/-- Product of the selected primes with the fixed factor `D`. -/
def core (D : ℕ) (h : Finset ℕ) := D * (∏ p ∈ h, p)
/-- Admissible tags in the block scaled by the reciprocal core. -/
def tags (Q D : ℕ) (h : Finset ℕ) := block ((Q : ℝ) / core D h)
/-- Divisor formed by padding the product of a core and its tag. -/
def code (Q D : ℕ) (z : (_h : Finset ℕ) × ℕ) :=
  let k := core D z.1 * z.2
  k * pad Q k
/-- Divisors encoded by all subsets of size `m` and their admissible tags. -/
def family (Q D m : ℕ) (S : Finset ℕ) :=
  ((S.powersetCard m).sigma (fun h => tags Q D h)).image (code Q D)
/-- Primes in the half-open interval `(C,Q]`. -/
def sector (Q C : ℕ) := (Ioc C Q).filter Nat.Prime

/-- The tag-prime construction only needs the simple numerical room condition
for a final prime larger than the whole small sector. -/
structure Room (Q D m C : ℕ) (S : Finset ℕ) : Prop where
  pos : 0 < D
  cD : D ≤ C
  cBig : 100000000 ≤ C
  enough : 16 * (C : ℝ) * (D * (C : ℝ) ^ m) ≤ Q
  small : ∀ p ∈ S, p.Prime ∧ 16 < p ∧ D < p ∧ m ≤ p ∧ p ≤ C

variable {Q D m C : ℕ} {S h : Finset ℕ} {r : ℕ}

lemma Room.sep (H : Room Q D m C S) : Separated D m S (sector Q C) where
  pos := H.pos
  small p hp := by
    obtain ⟨hp₁, hp₂, hp₃, hp₄, _⟩ := H.small p hp
    exact ⟨hp₁, hp₂, hp₃, hp₄⟩
  large r hr := by
    obtain ⟨hr, hp⟩ := mem_filter.mp hr
    have hc := (mem_Ioc.mp hr).1
    exact ⟨hp, by have := H.cBig; omega, H.cD.trans_lt hc,
      fun p hp => (H.small p hp).2.2.2.2.trans_lt hc⟩

lemma Room.core_bounds (H : Room Q D m C S) (hh : h ∈ S.powersetCard m) :
    0 < core D h ∧ 16 * (C : ℝ) ≤ (Q : ℝ) / core D h ∧ (Q : ℝ) / core D h ≤ Q := by
  obtain ⟨hh', hm⟩ := mem_powersetCard.mp hh
  have hcore : 0 < core D h :=
    Nat.mul_pos H.pos (prod_pos (fun p hp => (H.small p (hh' hp)).1.pos))
  have hu : core D h ≤ D * C ^ m := by
    unfold core
    apply Nat.mul_le_mul_left
    rw [← hm, ← prod_const]
    exact prod_le_prod (fun p hp => (H.small p (hh' hp)).2.2.2.2)
  refine ⟨hcore, ?_, div_le_self (by positivity) (by exact_mod_cast hcore)⟩
  rw [le_div_iff₀ (by positivity)]
  exact (mul_le_mul_of_nonneg_left (by exact_mod_cast hu :
    (core D h : ℝ) ≤ D * (C : ℝ) ^ m) (by positivity)).trans H.enough

lemma Room.data (H : Room Q D m C S) (hh : h ∈ S.powersetCard m)
    (hr : r ∈ tags Q D h) :
    r ∈ sector Q C ∧ pad Q (core D h * r) ∈ Icc 1 16 ∧
    Q ≤ code Q D ⟨h, r⟩ ∧ code Q D ⟨h, r⟩ < 2 * Q := by
  obtain ⟨hpos, hlo, hhi⟩ := H.core_bounds hh
  obtain ⟨hr₀, hr₁, hr₂⟩ := (mem_block (by positivity)).mp hr
  have hrC : C < r := by exact_mod_cast (show (C : ℝ) < r by linarith)
  have hrQ : r ≤ Q := by exact_mod_cast hr₂.trans hhi
  rw [div_lt_iff₀ (by norm_num), div_lt_iff₀ (by positivity)] at hr₁
  rw [le_div_iff₀ (by positivity)] at hr₂
  refine ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨hrC, hrQ⟩, hr₀⟩, pad_bounds ?_ ?_⟩
  · exact_mod_cast (show (Q : ℝ) < 16 * (core D h * r) by linarith)
  · exact_mod_cast (show (core D h : ℝ) * r ≤ Q by linarith)

lemma Room.inj (H : Room Q D m C S) :
    Set.InjOn (code Q D) (↑((S.powersetCard m).sigma (fun h => tags Q D h))) := by
  have he (h : Finset ℕ) (r : ℕ) (hh : h ∈ S.powersetCard m) (hr : r ∈ tags Q D h) :
      hits S (code Q D ⟨h, r⟩) = h ∧ hits (sector Q C) (code Q D ⟨h, r⟩) = {r} := by
    obtain ⟨hr', ha, _⟩ := H.data hh hr
    exact H.sep.hits_exact hh hr' ha rfl
  rintro ⟨h, r⟩ hx ⟨k, s⟩ hy heq
  obtain ⟨hh, hr⟩ := mem_sigma.mp hx
  obtain ⟨hk, hs⟩ := mem_sigma.mp hy
  obtain ⟨hh', hr'⟩ := he h r hh hr
  obtain ⟨hk', hs'⟩ := he k s hk hs
  rw [heq, hk'] at hh'
  rw [heq, hs'] at hr'
  simp only [singleton_inj] at hr'
  rw [hh', hr']

lemma Room.output (H : Room Q D m C S) {d : ℕ} (hd : d ∈ family Q D m S) :
    (Q ≤ d ∧ d < 2 * Q) ∧ Tagged D m S (sector Q C) d := by
  obtain ⟨⟨h, r⟩, hmem, rfl⟩ := mem_image.mp hd
  obtain ⟨hh, hr⟩ := mem_sigma.mp hmem
  obtain ⟨hr', ha, hspan⟩ := H.data hh hr
  exact ⟨hspan, h, hh, r, hr', pad Q (core D h * r), ha, rfl⟩

lemma Room.qpos (H : Room Q D m C S) : 0 < Q := by
  have := H.pos
  have hc : 0 < C := H.pos.trans_le H.cD
  exact Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) H.enough)

lemma Room.tags_lower (H : Room Q D m C S) (hh : h ∈ S.powersetCard m) :
    (Q : ℝ) * weight h ≤ 8 * D * log Q * ((tags Q D h).card : ℝ) := by
  obtain ⟨hpos, hlo, hhi⟩ := H.core_bounds hh
  have hx : (100000000 : ℝ) ≤ (Q : ℝ) / core D h := by
    have : (100000000 : ℝ) ≤ C := by exact_mod_cast H.cBig
    linarith
  have hx0 : 0 < (Q : ℝ) / core D h := by linarith
  have hlog := log_pos (show 1 < (Q : ℝ) / core D h by linarith)
  have hu := (div_le_iff₀ (by positivity)).mp (card_block_lower hx)
  have hlog' := log_le_log hx0 hhi
  have hD := H.pos
  calc
    _ = (D : ℝ) * ((Q : ℝ) / core D h) := by
      unfold weight core
      rw [Nat.cast_mul, div_eq_mul_inv, mul_inv, ← mul_assoc, mul_comm (D : ℝ) (Q : ℝ),
        mul_assoc, ← mul_assoc (D : ℝ), mul_inv_cancel₀ (by positivity), one_mul]
    _ ≤ (D : ℝ) * (((tags Q D h).card : ℝ) * (8 * log ((Q : ℝ) / core D h))) :=
      mul_le_mul_of_nonneg_left hu (by positivity)
    _ ≤ _ := by
      have h' := mul_le_mul_of_nonneg_left hlog'
        (show 0 ≤ (D : ℝ) * (tags Q D h).card by positivity)
      linarith only [h']

lemma Room.mass_lower (H : Room Q D m C S) :
    elementary S m ≤ 16 * D * log Q * mass (family Q D m S) := by
  have hQ : 0 < (Q : ℝ) := Nat.cast_pos.mpr H.qpos
  have e : (family Q D m S).card = ∑ h ∈ S.powersetCard m, (tags Q D h).card := by
    unfold family
    rw [card_image_of_injOn H.inj, card_sigma]
  have h1 : (Q : ℝ) * elementary S m ≤ 8 * D * log Q * ((family Q D m S).card : ℝ) := by
    rw [elementary, e, Nat.cast_sum, mul_sum, mul_sum]
    exact sum_le_sum fun h hh => H.tags_lower hh
  have h2 := card_le_mass H.qpos (fun d hd => (H.output hd).1)
  have h3 := log_nonneg (show 1 ≤ (Q : ℝ) by exact_mod_cast H.qpos)
  apply le_of_mul_le_mul_left _ hQ
  apply h1.trans
  exact (mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ 8 * D * log Q by positivity)).trans
    (le_of_eq (by ring))

end Chowla.Divisors
