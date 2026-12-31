/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Consequences
public import LeanPool.OrdinaryChowla.Paper.RealCutoffs
public import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Relative natural densities of prescribed Liouville signs

The shifts and the residue class may be signed integers. The denominator
counts the actual positive starts in the chosen class up to the real cutoff.
The main input is ordinary Chowla. The proof also covers the empty pattern.
-/

@[expose] public section
noncomputable section

/-! ## Centered sign patterns at integer shifts

A common translation moves all shifts into the naturals. Expansion over
the nonempty subsets then uses ordinary Chowla with a fixed periodic test.
The argument retains the whole starting interval, including its finite
prefix where a nonpositive argument makes the prescribed pattern fail.
-/

section

open Filter Finset ArithmeticFunction
open scoped Topology

namespace Chowla

private theorem exists_nat_translate (s : Finset ℤ) :
    ∃ (t : ℕ) (u : ℤ → ℕ), (∀ i ∈ s, (u i : ℤ) = (t : ℤ) + i) ∧ Set.InjOn u (s : Set ℤ) := by
  let T := ∑ i ∈ s, i.natAbs
  let u (i : ℤ) := ((T : ℤ) + i).toNat
  have hu (i : ℤ) (hi : i ∈ s) : (u i : ℤ) = (T : ℤ) + i := by
    have hle : i.natAbs ≤ T := single_le_sum (f := Int.natAbs) (fun _ _ => Nat.zero_le _) hi
    exact Int.toNat_of_nonneg (by omega)
  refine ⟨T, u, hu, ?_⟩
  intro i hi j hj e
  apply add_left_cancel (a := (T : ℤ))
  rw [← hu i hi, ← hu j hj, e]

/-- A common translation makes all shifts nonnegative. Restoring the omitted
finite prefix preserves the zero limit. -/
theorem shiftChowla_iff_signed :
    ShiftChowla ↔ ∀ s : Finset ℤ, s.Nonempty →
      Tendsto (fun N : ℕ =>
        (∑ n ∈ range N, ∏ i ∈ s, (liouville (((n + 1 : ℕ) : ℤ) + i).toNat : ℝ)) / (N : ℝ))
        atTop (𝓝 0) := by
  constructor
  · intro h s hs
    obtain ⟨t, u, hu, hinj⟩ := exists_nat_translate s
    refine Affine.mean_zero_of_translate t (fun n => ∏ i ∈ s, L ((n : ℤ) + i).toNat) ?_
    have hprod (n : ℕ) : (∏ i ∈ s, L (((n + t : ℕ) : ℤ) + i).toNat) =
        ∏ j ∈ s.image u, L (n + j) := by
      rw [prod_image hinj]
      refine prod_congr rfl fun i hi => ?_
      rw [Nat.cast_add, add_assoc, ← hu i hi, ← Nat.cast_add, Int.toNat_natCast]
    simp only [hprod]
    exact h _ (hs.image u)
  · intro h s hs
    have hinj : Function.Injective (fun i : ℕ => (i : ℤ)) := Int.ofNat_injective
    simpa only [mean, L, prod_image hinj.injOn, ← Nat.cast_add, Int.toNat_natCast] using
      h _ (hs.image fun i => (i : ℤ))

private theorem signs (s : Finset ℤ) (f ε : ℤ → ℤ)
    (hf : ∀ i ∈ s, f i = 1 ∨ f i = -1) (hε : ∀ i ∈ s, ε i = 1 ∨ ε i = -1) :
    (if ∀ i ∈ s, f i = ε i then (2 : ℝ) ^ s.card else 0) =
      ∏ i ∈ s, (1 + (ε i : ℝ) * (f i : ℝ)) := by
  split_ifs with h
  · rw [← prod_const]
    refine prod_congr rfl ?_
    intro i hi
    rw [h i hi]
    rcases hε i hi with he|he <;> simp [he, one_add_one_eq_two]
  · push Not at h
    obtain ⟨i, hi, hne⟩ := h
    symm
    apply prod_eq_zero hi
    rcases hf i hi with he|he <;> rcases hε i hi with ht|ht <;> simp_all

/-- After centering at the uniform sign probability, the discrepancy against
each fixed periodic weight tends to zero. All shifts can be signed. -/
theorem ShiftChowla.signed_pattern (h : ShiftChowla) (s : Finset ℤ)
    (ε : ℤ → ℤ) (hε : ∀ i ∈ s, ε i = 1 ∨ ε i = -1)
    (c : ℕ → ℝ) (d : ℕ) (hd : 0 < d) (hc : Function.Periodic c d) :
    Tendsto (fun N => mean N (fun n => c n *
      ((if ∀ i ∈ s, liouville ((n : ℤ) + i).toNat = ε i then (2 : ℝ) ^ s.card else 0) - 1)))
      atTop (𝓝 0) := by
  obtain ⟨T, u, hu, hij⟩ := exists_nat_translate s
  have hc' : Function.Periodic (fun n => c (n + T)) d := by
    intro n
    change c (n + d + T) = c (n + T)
    rw [Nat.add_right_comm n d T]
    exact hc _
  let pieces := s.powerset.erase ∅
  have hpart (t : Finset ℤ) (ht : t ∈ pieces) :
      Tendsto (fun N => mean N (fun n => c (n + T) *
        ∏ i ∈ t, ((ε i : ℝ) * L (n + u i)))) atTop (𝓝 0) := by
    obtain ⟨hne, ht⟩ := mem_erase.mp ht
    have hinj := hij.mono (show (t : Set ℤ) ⊆ s from mem_powerset.mp ht)
    have hm := h.periodic (t.image u) ((Finset.ne_empty_iff_nonempty.mp hne).image u) _ _ hd hc'
    have hm' := hm.const_mul (∏ i ∈ t, (ε i : ℝ))
    rw [mul_zero] at hm'
    refine hm'.congr' (Eventually.of_forall ?_)
    intro N
    simp only [mean, prod_image hinj, prod_mul_distrib, ← mul_div_assoc, mul_sum]
    exact congrArg (· / (N : ℝ)) (sum_congr rfl fun i _ => by ring)
  have hlim := tendsto_finsetSum pieces hpart
  rw [sum_const_zero] at hlim
  apply Affine.mean_zero_of_translate T
  refine hlim.congr' (Eventually.of_forall ?_)
  intro N
  unfold mean
  rw [← sum_div, sum_comm]
  refine congrArg (· / (N : ℝ)) (sum_congr rfl ?_)
  intro j _
  let f (i : ℤ) := liouville (((j + 1 + T : ℕ) : ℤ) + i).toNat
  have hf (i : ℤ) (hi : i ∈ s) : f i = liouville (j + 1 + u i) := by
    unfold f
    rw [Nat.cast_add, add_assoc, ← hu i hi, ← Nat.cast_add, Int.toNat_natCast]
  have hsg : ∀ i ∈ s, f i = 1 ∨ f i = -1 := by
    intro i hi
    rw [hf i hi, liouville_apply (by omega)]
    exact neg_one_pow_eq_or ℤ _
  have he := signs s f ε hsg hε
  have hprod : (∏ i ∈ s, (1 + (ε i : ℝ) * (f i : ℝ))) =
      ∏ i ∈ s, (1 + (ε i : ℝ) * L (j + 1 + u i)) :=
    prod_congr rfl fun i hi => by rw [hf i hi, L]
  rw [hprod, prod_one_add, ← sum_erase_add _ _ (show ∅ ∈ s.powerset by simp), prod_empty] at he
  rw [← mul_sum]
  exact congrArg (fun x => c (j + 1 + T) * x) (eq_sub_iff_add_eq.mpr he.symm)

end Chowla

end

open Filter Finset ArithmeticFunction
open scoped Topology
namespace Chowla
namespace Paper

/-- Positive starts in a fixed congruence class, with the endpoint included. -/
def progression (a d : ℤ) (N : ℕ) : Finset ℕ :=
  (Icc 1 N).filter fun n : ℕ => (n : ℤ) ≡ a [ZMOD d]

private theorem lower {a d : ℤ} (hd : 0 < d) {N : ℕ} (hN : d.toNat ≤ N) :
    N ≤ 2 * d.toNat * (progression a d N).card := by
  let D := d.toNat
  let b := ((a - 1)%d).toNat
  have hD : (D : ℤ) = d := Int.toNat_of_nonneg hd.le
  have hD' : 0 < D := by omega
  have hb : (b : ℤ) = (a - 1)%d := Int.toNat_of_nonneg (Int.emod_nonneg _ hd.ne')
  have hb' : b < D := by have := Int.emod_lt_of_pos (a - 1) hd; omega
  have hn : N / D ≤ (progression a d N).card := by
    rw [← card_range (N / D)]
    apply card_le_card_of_injOn (fun i => i * D + (b + 1))
    · intro i hi
      have hm := Nat.mul_le_mul_right D (show i + 1 ≤ N / D from mem_range.mp hi)
      rw [Nat.succ_mul] at hm
      have hl := Nat.div_mul_le_self N D
      change i * D + (b + 1) ∈ progression a d N
      refine mem_filter.mpr ⟨mem_Icc.mpr ⟨(Nat.succ_pos b).trans_le (Nat.le_add_left _ _),
        (Nat.add_le_add_left hb' _).trans (hm.trans hl)⟩, ?_⟩
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, hD, hb]
      apply Int.modEq_iff_dvd.mpr
      refine ⟨(a - 1) / d - i, ?_⟩
      rw [Int.emod_def]
      ring
    · exact fun _ _ _ _ he => Nat.eq_of_mul_eq_mul_right hD' (Nat.add_right_cancel he)
  have h1 := Nat.div_add_mod N D
  have h2 : D ≤ D * (N / D) := Nat.le_mul_of_pos_right D (Nat.div_pos hN hD')
  have h3 := Nat.mod_lt N hD'
  refine le_trans ?_ (Nat.mul_le_mul_left (2 * D) hn)
  rw [mul_assoc, two_mul]
  omega

private theorem relative {A B : ℕ → ℝ} {K C : ℝ} (hK : 0 < K) (hC : 0 < C)
    (hB : ∀ᶠ N : ℕ in atTop, (N : ℝ) ≤ C * B N)
    (h : Tendsto (fun N : ℕ => (K * A N - B N) / (N : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun N => A N / B N) atTop (𝓝 K⁻¹) := by
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hε
  filter_upwards [eventually_gt_atTop (0 : ℕ), hB,
    Metric.tendsto_nhds.mp h (ε * K / C) (by positivity)] with N hN hsize he
  have hn : 0 < (N : ℝ) := by positivity
  have hb := pos_of_mul_pos_right (hn.trans_le hsize) hC.le
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hn, div_lt_iff₀ hn] at he
  rw [Real.dist_eq, show A N / B N - K⁻¹ = (K * A N - B N) / (K * B N) by field_simp,
    abs_div, abs_of_pos (mul_pos hK hb), div_lt_iff₀ (mul_pos hK hb)]
  exact he.trans_le ((mul_le_mul_of_nonneg_left hsize (by positivity : 0 ≤ ε * K / C)).trans_eq
    (by field_simp))

end Paper

/-- Relative density among all starts in a prescribed arithmetic progression.
For modulus one, this is the ordinary natural density for signed shifts. -/
theorem ShiftChowla.patterns_progression (h : ShiftChowla) (s : Finset ℤ)
    (ε : ℤ → ℤ) (hε : ∀ i ∈ s, ε i = 1 ∨ ε i = -1)
    (a d : ℤ) (hd : 0 < d) :
    Tendsto (fun x : ℝ =>
      let I := Paper.progression a d ⌊x⌋₊
      ((I.filter fun n : ℕ => ∀ i ∈ s, liouville ((n : ℤ) + i).toNat = ε i).card : ℝ) / I.card)
      atTop (𝓝 (((2 : ℝ) ^ s.card)⁻¹)) := by
  let c (n : ℕ) : ℝ := if (n : ℤ) ≡ a [ZMOD d] then 1 else 0
  have hp : Function.Periodic c d.toNat := by
    intro n
    simp only [c, Nat.cast_add, Int.toNat_of_nonneg hd.le, Int.add_modulus_modEq_iff]
  have hd' : 0 < d.toNat := by omega
  have hB : ∀ᶠ N : ℕ in atTop, (N : ℝ) ≤ 2 * d.toNat * (Paper.progression a d N).card := by
    filter_upwards [eventually_ge_atTop d.toNat] with N hN
    exact_mod_cast Paper.lower (a:=a) hd hN
  let A (N : ℕ) : ℝ := ((Paper.progression a d N).filter fun n : ℕ =>
    ∀ i ∈ s, liouville ((n : ℤ) + i).toNat = ε i).card
  refine (Paper.relative (A:=A) (K:=(2 : ℝ) ^ s.card) (by positivity) (by positivity)
    hB ?_).comp (tendsto_nat_floor_atTop (α:=ℝ))
  refine (h.signed_pattern s ε hε c _ hd' hp).congr' (Eventually.of_forall ?_)
  intro N
  unfold mean
  rw [← Paper.sum_starts N (fun n => c n *
    ((if ∀ i ∈ s, liouville ((n : ℤ) + i).toNat = ε i then (2 : ℝ) ^ s.card else 0) - 1))]
  simp only [c, A, Paper.progression, ite_mul, one_mul, zero_mul, ← sum_filter, sum_sub_distrib,
    sum_const, nsmul_eq_mul, mul_one, mul_comm ((2 : ℝ) ^ s.card)]

/-- In the full sequence, the count is normalized by the real cutoff itself. -/
theorem ShiftChowla.signed_patterns (h : ShiftChowla) (s : Finset ℤ)
    (ε : ℤ → ℤ) (hε : ∀ i ∈ s, ε i = 1 ∨ ε i = -1) :
    Tendsto (fun x : ℝ =>
      (((Icc 1 ⌊x⌋₊).filter fun n : ℕ => ∀ i ∈ s,
        liouville ((n : ℤ) + i).toNat = ε i).card : ℝ) / x)
      atTop (𝓝 (((2 : ℝ) ^ s.card)⁻¹)) := by
  have hi (N : ℕ) : Paper.progression 0 1 N = Icc 1 N := by
    simp [Paper.progression, Int.ModEq]
  have hlim := (h.patterns_progression s ε hε 0 1 one_pos).mul
    (tendsto_nat_floor_div_atTop (R:=ℝ))
  simp only [hi, Nat.card_Icc, Nat.add_sub_cancel, mul_one] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  have hn : (⌊x⌋₊:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.floor_pos.mpr hx).ne'
  rw [← mul_div_assoc, div_mul_cancel₀ _ hn]

end Chowla
