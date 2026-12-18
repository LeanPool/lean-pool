/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.MarkedGraph.Window
public import LeanPool.OrdinaryChowla.Lift.Kernel
public import LeanPool.OrdinaryChowla.Lift.Denominator
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Locality and multiplicity of the cofactor overlaps -/

@[expose] public section
open Finset
open scoped ComplexConjugate
noncomputable section
namespace Chowla.MarkedGraph
open Chowla.Levels.Band

open Chowla.Lift

variable {ι : Type*} {P U : Finset ℕ} {Q : ℝ}
  {X h M p q : ℕ} {z : ι → ℕ} {f : ι → ℕ → ℂ}

theorem nat_sep (m n : ℕ) (h : m ≠ n) : 1 ≤ |(m : ℝ) - n| := by
  rcases lt_or_gt_of_ne h with lt | gt
  · have h₁ : (m : ℝ) + 1 ≤ n := by exact_mod_cast Nat.succ_le_of_lt lt
    linarith only [h₁, neg_le_abs ((m : ℝ) - n)]
  · have h₁ : (n : ℝ) + 1 ≤ m := by exact_mod_cast Nat.succ_le_of_lt gt
    linarith only [h₁, le_abs_self ((m : ℝ) - n)]

theorem overlap_le (a : Scale X h Q) {x : ℕ} {u v : ℕ → ℂ}
    (hs : Supported x h u) (hu : UnitTest u) (hv : UnitTest v) (hq : Q ≤ q) :
    ‖overlap M u v p q‖ ≤ 2 * width h Q := by
  let S := (range M).filter fun t => u (q * t) ≠ 0
  have ht : ∑ t ∈ range M, pair u v p q t = ∑ t ∈ S, pair u v p q t := by
    symm
    apply sum_subset (filter_subset _ _)
    intro m hm hm'
    have he : u (q * m) = 0 := by
      by_contra hn
      exact hm' (mem_filter.mpr ⟨hm, hn⟩)
    simp [pair, he]
  have h₁ : ∀ t ∈ S, 0 ≤ (q : ℝ) * t - x ∧ (q : ℝ) * t - x ≤ h := by
    intro t ht
    obtain ⟨hl, hr⟩ := hs _ (mem_filter.mp ht).2
    exact ⟨sub_nonneg.mpr (by exact_mod_cast hl),
      (sub_le_iff_le_add.mpr (by rw [add_comm]; exact_mod_cast hr.le))⟩
  have h₂ : ∀ t ∈ S, ∀ w ∈ S, |(t : ℝ) - w| ≤ width h Q := by
    intro t ht w hw
    have hq₀ := a.qpos
    rw [width, le_div_iff₀ hq₀, mul_comm]
    apply (mul_le_mul_of_nonneg_right hq (abs_nonneg _)).trans
    rw [← abs_of_nonneg (Nat.cast_nonneg q : (0 : ℝ) ≤ q), ← abs_mul, mul_sub, abs_le]
    constructor <;> linarith only [(h₁ t ht).1, (h₁ t ht).2, (h₁ w hw).1, (h₁ w hw).2]
  rw [overlap, ht]
  apply (norm_sum_le _ _).trans
  apply le_trans (b := ∑ _t ∈ S, (1 : ℝ))
  · apply sum_le_sum
    intro t _
    rw [pair, norm_mul, RCLike.norm_conj]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hu _)).trans (hv _)
  rw [sum_const, nsmul_eq_mul, mul_one]
  apply (separated_count S Nat.cast nat_sep (zero_le_one.trans a.wide) h₂).trans
  linarith only [a.wide]

theorem supported_loc {x y : ℕ} {u v : ℕ → ℂ}
    (a : Scale X h Q) (hu : Supported x h u) (hv : Supported y h v)
    (hp : (p : ℝ) ≤ 2 * Q) (hq : (q : ℝ) ≤ 2 * Q) (he : overlap M u v p q ≠ 0) :
    |p * position h x - q * position h y| ≤ Q / 10 := by
  obtain ⟨t, _, ht⟩ := exists_ne_zero_of_sum_ne_zero he
  obtain ⟨hx₁, hx₂⟩ := hu (q * t) (left_ne_zero_of_mul ht)
  have hv' : v (p * t) ≠ 0 := fun h => ht (by simp [pair, h])
  obtain ⟨hy₁, hy₂⟩ := hv _ hv'
  have hu₁ : (p : ℝ) * x ≤ p * (q * t : ℝ) := by exact_mod_cast Nat.mul_le_mul_left p hx₁
  have hu₂ : (p : ℝ) * (q * t : ℝ) ≤ p * (x + h : ℝ) := by
    exact_mod_cast Nat.mul_le_mul_left p hx₂.le
  have hv₁ : (q : ℝ) * y ≤ q * (p * t : ℝ) := by exact_mod_cast Nat.mul_le_mul_left q hy₁
  have hv₂ : (q : ℝ) * (p * t : ℝ) ≤ q * (y + h : ℝ) := by
    exact_mod_cast Nat.mul_le_mul_left q hy₂.le
  have hh := a.hpos
  have hc : 0 < (100 : ℝ) * h := by positivity
  have hp₁ := mul_le_mul_of_nonneg_right hp hh.le
  have hq₁ := mul_le_mul_of_nonneg_right hq hh.le
  have h₁ := mul_pos a.qpos hh
  rw [position, position, ← mul_div_assoc, ← mul_div_assoc, ← sub_div, abs_div, abs_of_pos hc,
    div_le_iff₀ hc, abs_le]
  constructor <;> linarith only [hu₁, hu₂, hv₁, hv₂, hp₁, hq₁, h₁]

/-- Prime pairs with nonzero overlap between the two blocks. -/
def live (M : ℕ) (U : Finset ℕ) (f : ι → ℕ → ℂ) : Edges ι :=
  fun i l => (U ×ˢ U).filter (fun pq => overlap M (f i) (f l) pq.1 pq.2 ≠ 0)

theorem mem_live {i l : ι} : (p, q) ∈ live M U f i l ↔
    p ∈ U ∧ q ∈ U ∧ overlap M (f i) (f l) p q ≠ 0 := by
  simp [live, and_assoc]

theorem Blocks.positions (a : Scale X h Q) (b : Blocks X h z)
    (g : Primes P U Q) (hf : ∀ i, Supported (z i) h (f i)) (M : ℕ) :
    Positions (live M U f) (fun i => position h (z i)) U (height X h) Q := by
  have hh := a.hpos
  have ht : 0 < 100 * (h : ℝ) := by positivity
  refine ⟨a.one.trans a.small, a.one, ?_, ?_, g.outer, g.band, ?_, ?_⟩
  · intro i
    obtain ⟨hi, hj⟩ := b.extent i
    unfold height position
    rw [← mul_div_assoc]
    exact ⟨div_le_div_of_nonneg_right (by exact_mod_cast hi) ht.le,
      div_le_div_of_nonneg_right (by exact_mod_cast hj.le) ht.le⟩
  · intro i l hne
    rw [position, position, ← sub_div, abs_div, abs_of_pos ht, one_le_div ht]
    rcases b.sep _ _ hne with hl | hr
    · have h : (z i : ℝ) + 100 * h ≤ z l := by exact_mod_cast hl
      linarith only [h, neg_le_abs ((z i : ℝ) - z l)]
    · have h : (z l : ℝ) + 100 * h ≤ z i := by exact_mod_cast hr
      linarith only [h, le_abs_self ((z i : ℝ) - z l)]
  · intro i l p q he
    exact ⟨(mem_live.mp he).1, (mem_live.mp he).2.1⟩
  · intro i l p q he
    obtain ⟨hp, hq, hne⟩ := mem_live.mp he
    exact supported_loc a (hf _) (hf _) (g.band _ hp).2 (g.band _ hq).2 hne

theorem diag_iff {T : ι → ℝ} {Y : ℝ} {E : Edges ι} (hpos : Positions E T U Y Q)
    (hQ : Q ≤ Y) {i l : ι} (h : (p, q) ∈ E i l) : i = l ↔ p = q := by
  have he := hpos.loc h
  have hp := (hpos.band p (hpos.labels h).1).1
  have hq := hpos.qpos
  constructor
  · rintro rfl
    by_contra hne
    rw [← sub_mul, abs_mul, abs_of_pos (hpos.xpos i)] at he
    have h₁ := le_mul_of_one_le_left (hpos.xpos i).le (nat_sep p q hne)
    linarith only [he, h₁, (hpos.scale i).1, hQ, hq]
  · rintro rfl
    by_contra hne
    rw [← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg p)] at he
    have h₁ := le_mul_of_one_le_right (Nat.cast_nonneg (α := ℝ) p) (hpos.sep i l hne)
    linarith only [he, h₁, hp, hq]

end Chowla.MarkedGraph
