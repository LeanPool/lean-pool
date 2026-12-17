/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Witness.Error
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Concatenation on the exact progression intervals -/

@[expose] public section
noncomputable section

/-! ## Lower bounds from normalized row Gowers norms

The rows may have their exact lengths or any larger padding up to the
ambient word length. The cube-count bound is uniform in the choice of
padding.
-/

section

open scoped BigOperators
open OAI.Erdos3 Chowla.Extract Chowla.Reverse

namespace Chowla.Witness

variable {L N p a M s : ℕ} {f : ℤ → ℂ} {S : Finset ℕ} {m : ℕ → ℕ → ℕ}

/-- Average of normalized row energies with possibly varying lengths. -/
def rowEnergy (s : ℕ) (m : ℕ → ℕ → ℕ) (S : Finset ℕ) (f : ℤ → ℂ) : ℝ :=
  𝔼 p ∈ S, 𝔼 a ∈ Finset.range p, rowNorm s (m p a) f p a ^ (2 ^ s)

theorem window_gowers_nonneg (hs : 0 < s) (M : ℕ) (f : ℤ → ℂ) :
    0 ≤ finiteSupportGowersNorm s (window M) f := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs.ne'
  have h := window_fits (show 10 * M ≤ 10 * M + 1 by omega)
  rw [finiteSupportGowersNorm_eq_restricted h.reflects]
  exact restrictedGowersNorm_nonneg _ _ _

theorem rowEnergy_nonneg (hs : 0 < s) (m : ℕ → ℕ → ℕ) (S : Finset ℕ) (f : ℤ → ℂ) :
    0 ≤ rowEnergy s m S f :=
  Finset.expect_nonneg fun _ _ => Finset.expect_nonneg fun _ _ =>
    pow_nonneg (window_gowers_nonneg hs _ _) _

theorem rowEnergy_le_one (hs : 0 < s) (m : ℕ → ℕ → ℕ) (hS : S.Nonempty)
    (hp : ∀ p ∈ S, 0 < p) (hu : ∀ x, ‖f x‖ ≤ 1) :
    rowEnergy s m S f ≤ 1 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs.ne'
  apply Finset.expect_le hS
  intro p hp'
  apply Finset.expect_le ⟨0, Finset.mem_range.mpr (hp p hp')⟩
  intro a _
  have h := window_fits (show 10 * m p a ≤ 10 * m p a + 1 by omega)
  exact Direct.finiteSupportGowersNorm_pow_le_one_of_embedding h.reflects j
    (strand p a f) (fun _ _ => hu _)

/-- The cost of normalizing a single progression by the number of its cubes. -/
def cubeLoss (s : ℕ) : ℝ := (2 * ((s : ℝ) + 1)) ^ (s + 1)

theorem cubeLoss_pos (s : ℕ) : 0 < cubeLoss s := by
  unfold cubeLoss
  positivity

theorem cover_count (s : ℕ) (ha : a < p) (hM : 0 < M) (hm : N ≤ a + p * M) :
    (N : ℝ) ^ (s + 1) ≤ cubeLoss s * (p : ℝ) ^ (s + 1) * Nat.card (Cube s M) := by
  have hpm : p ≤ p * M := Nat.le_mul_of_pos_right p hM
  have h : N ≤ 2 * p * M := by rw [mul_assoc]; omega
  have hu : N ^ (s + 1) ≤ (2 * (s + 1)) ^ (s + 1) * p ^ (s + 1) * Nat.card (Cube s M) := by
    calc
      _ ≤ (2 * p * M) ^ (s + 1) := Nat.pow_le_pow_left h _
      _ = (2 * p) ^ (s + 1) * M ^ (s + 1) := mul_pow _ _ _
      _ ≤ (2 * p) ^ (s + 1) * ((s + 1) ^ (s + 1) * Nat.card (Cube s M)) :=
        Nat.mul_le_mul_left _ (card_cube_lower s hM)
      _ = _ := by rw [mul_pow, mul_pow]; ring
  unfold cubeLoss
  exact_mod_cast hu

variable [NeZero L]

theorem strand_moment (hs : 0 < s) (hl : 10 * N ≤ L) (hf : Supported N f)
    (ha : a < p) (hM : 0 < M) (hMN : M ≤ N) (hm : N ≤ a + p * M) :
    (gowersMoment s (placed L (strand p a f))).re =
      (Nat.card (Cube s M) : ℝ) * rowNorm s M f p a ^ (2 ^ s) / (L : ℝ) ^ (s + 1) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs.ne'
  have hl' : 10 * M ≤ L := by omega
  have he : (window M).Nonempty := ⟨0, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩⟩
  have h := (window_fits hl').reflects
  rw [placed_eq (support_strand hf ha hm) hl', gowersMoment_imageExtension_re h, ZMod.card,
      ← finiteSupportGowersNorm_pow_mul_count h he]
  rfl

theorem individual_lower (hs : 0 < s) (hl : 10 * N ≤ L) (hf : Supported N f)
    (ha : a < p) (hM : 0 < M) (hMN : M ≤ N) (hm : N ≤ a + p * M) :
    ((N : ℝ) / L) ^ (s + 1) * rowNorm s M f p a ^ (2 ^ s) ≤
      cubeLoss s * (p : ℝ) ^ (s + 1) * (gowersMoment s (placed L (strand p a f))).re := by
  have hrow : 0 ≤ rowNorm s M f p a := window_gowers_nonneg hs _ (strand p a f)
  rw [strand_moment hs hl hf ha hM hMN hm, div_pow, div_mul_eq_mul_div, ← mul_div_assoc,
    ← mul_assoc _ (Nat.card (Cube s M) : ℝ)]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (cover_count s ha hM hm)
    (pow_nonneg hrow _)) (by positivity)

theorem row_lower (hs : 0 < s) (hl : 10 * N ≤ L) (hf : Supported N f)
    (hp : 0 < p) (hm : ∀ a < p, 0 < m p a ∧ m p a ≤ N ∧ N ≤ a + p * m p a) :
    ((N : ℝ) / L) ^ (s + 1) *
      (𝔼 a ∈ Finset.range p, rowNorm s (m p a) f p a ^ (2 ^ s)) ≤ cubeLoss s * rowPower s L
        p f := by
  rw [Finset.mul_expect]
  have hp' : (p : ℝ) ≠ 0 := by positivity
  calc
    _ ≤ 𝔼 a ∈ Finset.range p, cubeLoss s * (p : ℝ) ^ (s + 1) *
          (gowersMoment s (placed L (strand p a f))).re := by
      apply Finset.expect_le_expect
      intro a ha
      obtain ⟨h₀, h₁, h₂⟩ := hm a (Finset.mem_range.mp ha)
      exact individual_lower hs hl hf (Finset.mem_range.mp ha) h₀ h₁ h₂
    _ = _ := by
      rw [← Finset.mul_expect, Finset.expect_eq_sum_div_card, Finset.card_range, rowPower, pow_succ]
      field_simp

/-- Lower bound for the cyclic mean before choosing the period. -/
theorem mean_lower (hs : 0 < s) (hl : 10 * N ≤ L)
    (hf : Supported N f) (hu : ∀ x, ‖f x‖ ≤ 1) (hS : S.Nonempty)
    (hp : ∀ p ∈ S, 0 < p ∧ p ≤ N)
    (hm : ∀ p ∈ S, ∀ a < p, 0 < m p a ∧ m p a ≤ N ∧ N ≤ a + p * m p a) :
    ((N : ℝ) / L) ^ (s + 1) * rowEnergy s m S f ≤
      cubeLoss s * ((𝔼 p ∈ S, gridPower s L p f) + leakage s * ((N : ℝ) / L) ^ (s + 2)) := by
  rw [rowEnergy, Finset.mul_expect,
    ← Finset.expect_const hS (leakage s * ((N : ℝ) / L) ^ (s + 2)),
    ← Finset.expect_add_distrib, Finset.mul_expect]
  apply Finset.expect_le_expect
  intro p hp'
  obtain ⟨hp₀, hpN⟩ := hp p hp'
  refine (row_lower hs hl hf hp₀ (hm p hp')).trans ?_
  apply mul_le_mul_of_nonneg_left _ (cubeLoss_pos _).le
  exact sub_le_iff_le_add'.mp ((le_abs_self _).trans (by
    rw [abs_sub_comm]; exact power_error hp₀ hpN hl hf hu s))

end Chowla.Witness

end

/-! ## Choosing the period to absorb the boundary error -/

section

open scoped BigOperators
open OAI.Erdos3 Chowla.Extract Chowla.Reverse

namespace Chowla.Witness

variable {N s : ℕ} {f : ℤ → ℂ} {S : Finset ℕ} {m : ℕ → ℕ → ℕ}

/-- Padding length sufficient to absorb the boundary contribution at order `s`. -/
def padding (s : ℕ) : ℝ := 10 + 2 * cubeLoss s * leakage s

/-- Loss in the transfer of one padded cube estimate. -/
def transferLoss (s : ℕ) : ℝ := 2 * cubeLoss s * (padding s + 1) ^ (s + 1)

theorem padding_ge (s : ℕ) : 10 ≤ padding s := by
  have hc := cubeLoss_pos s
  have he := leakage_nonneg s
  unfold padding
  exact le_add_of_nonneg_right (by positivity)

theorem transferLoss_pos (s : ℕ) : 0 < transferLoss s := by
  have hc := cubeLoss_pos s
  have ha := padding_ge s
  unfold transferLoss
  positivity

/-- Choose the period at a fixed multiple of the word length divided by
    the observed row energy. -/
theorem choose_period (s : ℕ) (hN : 0 < N) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1) :
    ∃ L : ℕ, 10 * N ≤ L ∧
      2 * cubeLoss s * leakage s * ((N : ℝ) / L) ≤ δ ∧
      δ ≤ (padding s + 1) * ((N : ℝ) / L) := by
  let L := ⌈padding s * N / δ⌉₊
  have ha := padding_ge s
  have h₀ : padding s * N ≤ (L : ℝ) * δ := (div_le_iff₀ hδ).mp (Nat.le_ceil _)
  have hl : 10 * N ≤ L := by
    have hh : 10 * (N : ℝ) ≤ L := calc
      _ ≤ padding s * N := mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg _)
      _ ≤ (L : ℝ) * δ := h₀
      _ ≤ L := mul_le_of_le_one_right (Nat.cast_nonneg _) hδ'
    exact_mod_cast hh
  have hL : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  refine ⟨L, hl, ?_, ?_⟩
  · rw [← mul_div_assoc, div_le_iff₀ hL, mul_comm δ]
    exact le_trans (mul_le_mul_of_nonneg_right (by unfold padding; linarith) (Nat.cast_nonneg _)) h₀
  · rw [← mul_div_assoc, le_div_iff₀ hL, mul_comm δ]
    have h₁ : (L : ℝ) < padding s * N / δ + 1 := Nat.ceil_lt_add_one (by positivity)
    have h₂ : ((L : ℝ) - 1) * δ ≤ padding s * N :=
      (le_div_iff₀ hδ).mp (sub_le_iff_le_add.mpr h₁.le)
    have hn : (1 : ℝ) ≤ N := by exact_mod_cast hN
    linarith

theorem absorb (s : ℕ) {δ u g : ℝ} (hδ : 0 ≤ δ) (hu : 0 ≤ u)
    (hb : 2 * cubeLoss s * leakage s * u ≤ δ) (hc : δ ≤ (padding s + 1) * u)
    (hm : u ^ (s + 1) * δ ≤ cubeLoss s * (g + leakage s * u ^ (s + 2))) :
    δ ^ (s + 2) ≤ transferLoss s * g := by
  have hb' := mul_le_mul_of_nonneg_right hb (pow_nonneg hu (s + 1))
  have hm' : u ^ (s + 1) * δ ≤ 2 * cubeLoss s * g := by
    rw [pow_succ _ (s + 1)] at hm
    linarith
  have ha := padding_ge s
  calc
    _ = δ ^ (s + 1) * δ := pow_succ _ _
    _ ≤ ((padding s + 1) * u) ^ (s + 1) * δ :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hδ hc _) hδ
    _ = (padding s + 1) ^ (s + 1) * (u ^ (s + 1) * δ) := by rw [mul_pow, mul_assoc]
    _ ≤ (padding s + 1) ^ (s + 1) * (2 * cubeLoss s * g) :=
      mul_le_mul_of_nonneg_left hm' (by positivity)
    _ = _ := by unfold transferLoss; ring

end Chowla.Witness

end

/-! ## Concatenating coprime arithmetic progressions

A quantitative bound valid with exact individual progression lengths
and also when the rows have been padded by zeros to a common length.
The constants and exponents are independent of all scale parameters.
-/

section

open scoped BigOperators
open OAI.Erdos3 Chowla.Extract Chowla.Reverse

namespace Chowla.Witness

variable {N P s : ℕ} {f : ℤ → ℂ} {S : Finset ℕ} {m : ℕ → ℕ → ℕ}

/-- Gowers order after concatenating one repeated block of order s. -/
def joinOrder (s : ℕ) : ℕ := 2 ^ s - 1

/-- Power used after combining the tests through the full depth. -/
def joinPower (s : ℕ) : ℕ := (s + 2) * 2 ^ depth s

/-- Transfer loss raised to the power required at the final depth. -/
def joinLoss (s : ℕ) : ℝ := transferLoss s ^ (2 ^ depth s)

theorem joinOrder_pos (hs : 0 < s) : 0 < joinOrder s :=
  Nat.sub_pos_of_lt (one_lt_pow₀ (by decide) hs.ne')

theorem joinPower_pos (s : ℕ) : 0 < joinPower s := by unfold joinPower; positivity

theorem joinLoss_pos (s : ℕ) : 0 < joinLoss s := pow_pos (transferLoss_pos s) _

/-- The cyclic box bound after transport back to the integer word. -/
theorem global_upper {L : ℕ} [NeZero L] (hs : 0 < s)
    (hP : 0 < P) (hN : 4 * P ≤ N) (hl : 10 * N ≤ L)
    (hS : S.Nonempty) (hband : ∀ p ∈ S, P ≤ p ∧ p < 2 * P)
    (hc : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → p.Coprime q)
    (hf : Supported N f) (hu : ∀ x, ‖f x‖ ≤ 1) :
    (𝔼 p ∈ S, gridPower s L p f) ^ (2 ^ depth s) ≤
      finiteSupportGowersNorm (joinOrder s) (window N) f ^ (2 ^ joinOrder s) +
        cost s * (32 * (P : ℝ) ^ 2 / N + 1 / S.card) := by
  have hL : 4 * P ≤ L := by omega
  have hplaced : ∀ x, ‖placed L f x‖ ≤ 1 := fun _ => hu _
  refine (cyclic_join hP hL hS hband hc hs hplaced).trans (add_le_add ?_ ?_)
  · rw [placed_eq hf hl]
    refine pow_le_pow_left₀ ?_ ((window_fits hl).gowersNorm_le (joinOrder_pos hs) f) _
    obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero (joinOrder_pos hs).ne'
    rw [hj]
    exact gowersNorm_nonneg _ _
  · apply mul_le_mul_of_nonneg_left _ (cost_nonneg _)
    refine add_le_add ?_ le_rfl
    exact div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast (by omega : 0 < N))
      (by exact_mod_cast (by omega : N ≤ L))

/-- Quantitative concatenation, allowing an independent amount of zero
    padding for each progression. -/
theorem join (hs : 0 < s) (hP : 0 < P) (hN : 4 * P ≤ N)
    (hS : S.Nonempty) (hband : ∀ p ∈ S, P ≤ p ∧ p < 2 * P)
    (hc : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → p.Coprime q)
    (hf : Supported N f) (hu : ∀ x, ‖f x‖ ≤ 1)
    (hm : ∀ p ∈ S, ∀ a < p, 0 < m p a ∧ m p a ≤ N ∧ N ≤ a + p * m p a) :
    rowEnergy s m S f ^ joinPower s ≤ joinLoss s *
      (finiteSupportGowersNorm (joinOrder s) (window N) f ^ (2 ^ joinOrder s) +
        cost s * (32 * (P : ℝ) ^ 2 / N + 1 / S.card)) := by
  have hδ := rowEnergy_nonneg hs m S f
  have hps (p : ℕ) (hp : p ∈ S) : 0 < p ∧ p ≤ N := by
    obtain ⟨h, h'⟩ := hband p hp
    omega
  rcases hδ.eq_or_lt with he | hpos
  · rw [← he, zero_pow (joinPower_pos s).ne']
    have h₀ := joinLoss_pos s
    have h₁ := window_gowers_nonneg (joinOrder_pos hs) N f
    have h₂ := cost_nonneg s
    positivity
  obtain ⟨L, hl, hb, hd⟩ := choose_period s (by omega : 0 < N) hpos
    (rowEnergy_le_one hs m hS (fun p hp => (hps p hp).1) hu)
  let : NeZero L := ⟨by omega⟩
  have hh := mean_lower hs hl hf hu hS hps hm
  have ha := absorb s hδ (by positivity) hb hd hh
  rw [joinPower, pow_mul, joinLoss]
  refine (pow_le_pow_left₀ (pow_nonneg hδ _) ha (2 ^ depth s)).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left (global_upper hs hP hN hl hS hband hc hf hu)
    (pow_nonneg (transferLoss_pos s).le _)

/-- Equal-length zero-padded progressions as used in both extraction cases. -/
theorem join_rows {M : ℕ} (hs : 0 < s) (hP : 0 < P) (hN : 4 * P ≤ N)
    (hS : S.Nonempty) (hband : ∀ p ∈ S, P ≤ p ∧ p < 2 * P)
    (hc : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → p.Coprime q)
    (hf : Supported N f) (hu : ∀ x, ‖f x‖ ≤ 1)
    (hM : 0 < M) (hMN : M ≤ N) (hcover : N ≤ P * M) :
    rows s M S f ^ joinPower s ≤ joinLoss s *
      (finiteSupportGowersNorm (joinOrder s) (window N) f ^ (2 ^ joinOrder s) +
        cost s * (32 * (P : ℝ) ^ 2 / N + 1 / S.card)) := by
  refine join (m := fun _ _ => M) hs hP hN hS hband hc hf hu ?_
  intro p hp a _
  exact ⟨hM, hMN, (hcover.trans (Nat.mul_le_mul_right _ (hband p hp).1)).trans
    (Nat.le_add_left _ _)⟩

end Chowla.Witness

end

open scoped BigOperators
open OAI.Erdos3 Chowla.Extract Chowla.Reverse

namespace Chowla.Witness

variable {N P s p a i : ℕ} {f : ℤ → ℂ} {S : Finset ℕ} {m : ℕ → ℕ → ℕ}

/-- Exact number of terms in the progression a + p i < N. -/
def rowLength (N p a : ℕ) : ℕ := (N - a + p - 1) / p

theorem lt_rowLength (hp : 0 < p) : i < rowLength N p a ↔ a + p * i < N := by
  rw [rowLength, Nat.lt_iff_add_one_le, Nat.le_div_iff_mul_le hp, Nat.succ_mul,
    Nat.mul_comm i p]
  omega

theorem rowLength_eq_card (hp : 0 < p) (N a : ℕ) :
    rowLength N p a = ((Finset.range N).filter fun i => a + p * i < N).card := by
  have he : (Finset.range N).filter (fun i => a + p * i < N) =
      Finset.range (rowLength N p a) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, lt_rowLength hp]
    have h := Nat.le_mul_of_pos_left i hp
    omega
  rw [he, Finset.card_range]

theorem rowLength_spec (hp : 0 < p) (hpn : p ≤ N) (ha : a < p) :
    0 < rowLength N p a ∧ rowLength N p a ≤ N ∧ N ≤ a + p * rowLength N p a := by
  constructor
  · exact (lt_rowLength hp).mpr (by simp; omega)
  constructor
  · exact le_of_not_gt fun h => by
      have := (lt_rowLength hp).mp h
      have := Nat.le_mul_of_pos_left N hp
      omega
  · exact le_of_not_gt fun h => (lt_irrefl _) ((lt_rowLength hp).mpr h)

theorem strand_mem (hp : 0 < p) {x : ℤ} (hx : x ∈ window (rowLength N p a)) :
    (a : ℤ) + p * x ∈ window N := by
  obtain ⟨h₀, h₁⟩ := Finset.mem_Ico.mp hx
  have h : x.toNat < rowLength N p a := by omega
  have h' : (a : ℤ) + p * (x.toNat : ℤ) < N := by exact_mod_cast (lt_rowLength hp).mp h
  rw [Int.toNat_of_nonneg h₀] at h'
  exact Finset.mem_Ico.mpr ⟨by positivity, h'⟩

/-- The exact-length progression inequality. Only the values on the
    integer interval are constrained. -/
theorem join_exact (hs : 0 < s) (hP : 0 < P) (hN : 4 * P ≤ N)
    (hS : S.Nonempty) (hband : ∀ p ∈ S, P ≤ p ∧ p < 2 * P)
    (hc : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → p.Coprime q)
    (hu : ∀ x ∈ window N, ‖f x‖ ≤ 1) :
    rowEnergy s (rowLength N) S f ^ joinPower s ≤ joinLoss s *
      (finiteSupportGowersNorm (joinOrder s) (window N) f ^ (2 ^ joinOrder s) +
        cost s * (32 * (P : ℝ) ^ 2 / N + 1 / S.card)) := by
  let g : ℤ → ℂ := fun x => if x ∈ window N then f x else 0
  have hg : ∀ x ∈ window N, f x = g x := fun x hx => (ite_eq_left hx).symm
  have hgu : ∀ x, ‖g x‖ ≤ 1 := by
    intro x
    by_cases hx : x ∈ window N
    · rw [← hg x hx]
      exact hu x hx
    · simp only [g, ite_eq_right hx, norm_zero, zero_le_one]
  have hgs : Supported N g := fun _ hx => ite_eq_right hx
  have hr : rowEnergy s (rowLength N) S f = rowEnergy s (rowLength N) S g := by
    apply Finset.expect_congr rfl
    intro p hp
    apply Finset.expect_congr rfl
    intro a _
    have he : rowNorm s (rowLength N p a) f p a = rowNorm s (rowLength N p a) g p a := by
      apply finiteSupportGowersNorm_congr_on
      intro x hx
      exact hg _ (strand_mem (hP.trans_le (hband p hp).1) hx)
    rw [he]
  rw [hr, finiteSupportGowersNorm_congr_on _ _ _ _ hg]
  refine join hs hP hN hS hband hc hgs hgu ?_
  intro p hp a ha
  obtain ⟨h₀, h₁⟩ := hband p hp
  exact rowLength_spec (hP.trans_le h₀) (by omega) ha

end Chowla.Witness
