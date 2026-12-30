/-
Copyright (c) 2026 Mohammad Razeghi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad Razeghi
-/

module
import Mathlib.Data.Nat.Choose.Cast

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
public import LeanPool.LargePrimeGaps.Section3.Theorem33

/-!
# Theorem 4.1: counting prime powers in windows

For `2 ≤ l < m`, `κ ≥ 2`, `r₀, r₁ ≥ 1` with `r₁ ≤ κ`, `N = r₀ + r₁`, put
`Z_κ = l ^ (r₁ (κ + r₀)) / (2 m ^ r₁ Π)` (`vandermondeLowerFactor`) and `T₀ = (sf(N - 1) Z_κ) ^ (2 /
(N (N - 1)))` (`spacingThreshold`).

`prime_power_count_bound` (**Theorem 4.1**): under (NV*),
`N_κ^{≤ Y} ≤ (N - 1)(Y - l) / T₀ + N (1 + (κ + 1) log (Y / l))`.

The proof applies Theorem 3.3 to any `N` primes of `P_κ` that lie in one window
`[l q^j, l q^{j+1})`, `q = 1 + 1/κ`, and in one interval `[l + i T₀, l + (i + 1) T₀)`, and shows
that their spread exceeds `T₀` (`exists_spacing_gt_threshold`); so each such cell holds at most `N -
1` of them. The cells are indexed by a pair `(j, i)` that is monotone in `p`, so at most `J + I + 1`
cells are occupied (`card_le_cells`). This replaces the paper's chains `t = 0, N - 1, 2(N - 1), …`
inside each window by a pigeonhole on cells; the bound obtained has `N - 1` in place of `N` in the
second term, which implies the stated bound.
-/

@[expose] public section

namespace LargePrimeGaps

open Finset Real

/-- `Z_κ` in the paper, `l ^ (r₁ (κ + r₀)) / (2 m ^ r₁ Π)`: by Theorem 3.3,
`sf(N - 1) Z_κ` bounds the Vandermonde product of `N` nodes of `P_κ` from below. -/
noncomputable def vandermondeLowerFactor (m l κ r0 r1 : ℕ) : ℝ :=
  (l : ℝ) ^ (r1 * (κ + r0)) / (2 * (m : ℝ) ^ r1 * piProd κ r0 r1)

/-- `T₀` in the paper, `(sf(N - 1) Z_κ) ^ (2 / (N (N - 1)))`: the spacing threshold of
Theorem 4.1 (`exists_spacing_gt_threshold`). -/
noncomputable def spacingThreshold (m l κ r0 r1 : ℕ) : ℝ :=
  ((superfactorial (r0 + r1 - 1) : ℝ) * vandermondeLowerFactor m l κ r0 r1) ^
    ((2 : ℝ) / (((r0 + r1 : ℕ) : ℝ) * (((r0 + r1 : ℕ) : ℝ) - 1)))

/-- `Π > 0` when `r₁ ≤ κ`. -/
theorem piProd_pos {κ r0 r1 : ℕ} (hκ : r1 ≤ κ) : 0 < piProd κ r0 r1 :=
  prod_pos fun α _ => prod_pos fun γ hγ => by
    rw [mem_range] at hγ
    omega

/-- `Z_κ > 0`. -/
theorem vandermondeLowerFactor_pos {m l κ r0 r1 : ℕ} (hl : 1 ≤ l) (hm : 1 ≤ m) (hκ : r1 ≤ κ) :
    0 < vandermondeLowerFactor m l κ r0 r1 := by
  unfold vandermondeLowerFactor
  have : (0 : ℝ) < piProd κ r0 r1 := by exact_mod_cast piProd_pos hκ
  have : (0 : ℝ) < l := by exact_mod_cast hl
  have : (0 : ℝ) < m := by exact_mod_cast hm
  positivity

/-- `T₀ > 0`. -/
theorem spacingThreshold_pos {m l κ r0 r1 : ℕ} (hl : 1 ≤ l) (hm : 1 ≤ m) (hκ : r1 ≤ κ) :
    0 < spacingThreshold m l κ r0 r1 := by
  unfold spacingThreshold
  have := vandermondeLowerFactor_pos (r0 := r0) hl hm hκ
  have : (0 : ℝ) < superfactorial (r0 + r1 - 1) := by exact_mod_cast superfactorial_pos _
  positivity

/-- `(1 + 1/κ) ^ κ ≤ e`. -/
theorem one_add_inv_pow_le_exp (κ : ℕ) : (1 + 1 / (κ : ℝ)) ^ κ ≤ exp 1 := by
  rcases Nat.eq_zero_or_pos κ with rfl | hκ
  · simp
  have hκ' : (0 : ℝ) < κ := by exact_mod_cast hκ
  calc (1 + 1 / (κ : ℝ)) ^ κ ≤ (exp (1 / κ)) ^ κ :=
        pow_le_pow_left₀ (by positivity) (by linarith [add_one_le_exp (1 / (κ : ℝ))]) κ
    _ = exp 1 := by rw [← exp_natCast_mul]; field_simp

/-- **Spacing**: `N` primes of `P_κ` in `(l, Y]` whose ratio is below
`1 + 1/κ` spread more than `T₀`. -/
theorem exists_spacing_gt_threshold {m l κ r0 r1 : ℕ} {Y : ℝ} (hl : 2 ≤ l) (hlm : l < m)
    (hr0 : 1 ≤ r0) (hr1 : 1 ≤ r1) (hr1κ : r1 ≤ κ)
    (hNV : (1 + exp r0) * r1 * ((r0 + r1 : ℕ) : ℝ) * ((r0 + r1 - 1 : ℕ) : ℝ) ^ (r1 - 1) *
      ((l : ℝ) - 1) * Y ^ (r0 + r1 - 1) < m)
    (S : Finset ℕ) (hSc : S.card = r0 + r1) (hSP : ∀ p ∈ S, PowDvdBlock m l κ p)
    (hSY : ∀ p ∈ S, (p : ℝ) ≤ Y) (hratio : ∀ p ∈ S, ∀ p' ∈ S, (p' : ℝ) < (1 + 1 / κ) * p) :
    ∃ p ∈ S, ∃ p' ∈ S, spacingThreshold m l κ r0 r1 < (p' : ℝ) - p := by
  set N := r0 + r1 with hN
  set v := S.orderEmbOfFin hSc
  have hvS : ∀ i, v i ∈ S := fun i => orderEmbOfFin_mem S hSc i
  have hvmono : StrictMono v := v.strictMono
  set i0 : Fin N := ⟨0, by omega⟩
  set i1 : Fin N := ⟨N - 1, by omega⟩
  set vlo := v i0
  set vhi := v i1
  have hvb : ∀ i, vlo ≤ v i ∧ v i ≤ vhi := fun i =>
    ⟨hvmono.monotone (Fin.le_iff_val_le_val.2 (Nat.zero_le _)),
      hvmono.monotone (Fin.le_iff_val_le_val.2 (by have := i.isLt; simp only [i1]; omega))⟩
  have hPlo := hSP vlo (hvS i0)
  have hlo : l < vlo := hPlo.2.1
  have hlo0 : 0 < vlo := by omega
  have hm : 1 ≤ m := by omega
  -- the data of Theorem 3.3
  have had : ∀ i, m / v i ^ κ * v i ^ κ + m % v i ^ κ = m := fun i => Nat.div_add_mod' m _
  have hd : ∀ i, m % v i ^ κ ≤ l - 1 := fun i => by
    have := ((powDvdBlock_iff hlm.le).1 (hSP _ (hvS i))).2.2
    omega
  have hloR : (0 : ℝ) < vlo := by exact_mod_cast hlo0
  have hYhi : (vhi : ℝ) ≤ Y := hSY _ (hvS i1)
  have hq1 : (1 : ℝ) ≤ 1 + 1 / κ := by
    have : (0 : ℝ) ≤ 1 / κ := by positivity
    linarith
  have hτ : ((vhi : ℝ) / vlo) ^ (r0 * (κ - r1)) ≤ exp r0 := by
    have h1 : (vhi : ℝ) / vlo ≤ 1 + 1 / κ := by
      rw [div_le_iff₀ hloR]
      exact (hratio _ (hvS i0) _ (hvS i1)).le
    have h0 : (0 : ℝ) ≤ (vhi : ℝ) / vlo := by positivity
    calc ((vhi : ℝ) / vlo) ^ (r0 * (κ - r1)) ≤ (1 + 1 / (κ : ℝ)) ^ (r0 * (κ - r1)) :=
          pow_le_pow_left₀ h0 h1 _
      _ ≤ (1 + 1 / (κ : ℝ)) ^ (κ * r0) :=
          pow_le_pow_right₀ hq1 (by rw [mul_comm]; exact Nat.mul_le_mul_right _ (by omega))
      _ = ((1 + 1 / (κ : ℝ)) ^ κ) ^ r0 := pow_mul _ _ _
      _ ≤ (exp 1) ^ r0 := pow_le_pow_left₀ (by positivity) (one_add_inv_pow_le_exp κ) _
      _ = exp r0 := by rw [← exp_natCast_mul, mul_one]
  have hNV' : (1 + ((vhi : ℝ) / vlo) ^ (r0 * (κ - r1))) * r1 * ((N : ℕ) : ℝ) *
      ((N - 1 : ℕ) : ℝ) ^ (r1 - 1) * ((l - 1 : ℕ) : ℝ) * (vhi : ℝ) ^ (N - 1) < m := by
    have hl1 : ((l - 1 : ℕ) : ℝ) = (l : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]; simp
    rw [hl1]
    refine lt_of_le_of_lt ?_ hNV
    have : (0 : ℝ) ≤ (l : ℝ) - 1 := by
      have : (2 : ℝ) ≤ l := by exact_mod_cast hl
      linarith
    gcongr
  obtain ⟨-, hR⟩ :=
      interpolation_det_bound hr0 hr1 hr1κ v (fun i => m / v i ^ κ) (fun i => m % v i ^ κ)
    hlo0 hvmono hvb hm hd had hNV'
  -- from (R) to the spread
  set D : ℝ := (vhi : ℝ) - vlo
  have hD0 : 0 ≤ D := by
    have : (vlo : ℝ) ≤ vhi := by exact_mod_cast (hvb i1).1
    simp only [D]; linarith
  have hV : vandermondeProd (fun i => (v i : ℝ)) ≤ D ^ N.choose 2 := by
    refine vandermondeProd_le_pow _ fun i j => ?_
    have hi := hvb i
    have hj := hvb j
    have h1 : (vlo : ℝ) ≤ v i := by exact_mod_cast hi.1
    have h2 : (v i : ℝ) ≤ vhi := by exact_mod_cast hi.2
    have h3 : (vlo : ℝ) ≤ v j := by exact_mod_cast hj.1
    have h4 : (v j : ℝ) ≤ vhi := by exact_mod_cast hj.2
    rw [abs_le]
    constructor <;> simp only [D] <;> linarith
  have hPi : (0 : ℝ) < piProd κ r0 r1 := by exact_mod_cast piProd_pos hr1κ
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hsfZ : (superfactorial (N - 1) : ℝ) * vandermondeLowerFactor m l κ r0 r1 <
      D ^ N.choose 2 := by
    have hlv : (l : ℝ) ^ (r1 * (κ + r0)) ≤ (vlo : ℝ) ^ (r1 * (κ + r0)) :=
      pow_le_pow_left₀ (by positivity) (by exact_mod_cast hlo.le) _
    have hden : 0 < 2 * (m : ℝ) ^ r1 * piProd κ r0 r1 := by positivity
    have hsf : (0 : ℝ) < superfactorial (N - 1) := by exact_mod_cast superfactorial_pos _
    calc (superfactorial (N - 1) : ℝ) * vandermondeLowerFactor m l κ r0 r1
        = (superfactorial (N - 1) : ℝ) * (l : ℝ) ^ (r1 * (κ + r0)) /
            (2 * (m : ℝ) ^ r1 * piProd κ r0 r1) := by
          rw [vandermondeLowerFactor, mul_div_assoc]
      _ ≤ (superfactorial (N - 1) : ℝ) * (vlo : ℝ) ^ (r1 * (κ + r0)) /
            (2 * (m : ℝ) ^ r1 * piProd κ r0 r1) := by gcongr
      _ < vandermondeProd (fun i => (v i : ℝ)) := by
          rw [div_lt_iff₀ hden]
          linarith
      _ ≤ D ^ N.choose 2 := hV
  have hC : N.choose 2 ≠ 0 := by
    rw [Nat.choose_two_right]
    have : 2 ≤ N * (N - 1) := by
      have : 1 ≤ N - 1 := by omega
      nlinarith
    omega
  have hexp : (2 : ℝ) / (((N : ℕ) : ℝ) * (((N : ℕ) : ℝ) - 1)) = ((N.choose 2 : ℕ) : ℝ)⁻¹ := by
    rw [Nat.cast_choose_two]
    field_simp
  have hT : spacingThreshold m l κ r0 r1 < D := by
    rw [spacingThreshold, hexp]
    have h0 : (0 : ℝ) ≤ (superfactorial (N - 1) : ℝ) * vandermondeLowerFactor m l κ r0 r1 :=
      mul_nonneg (Nat.cast_nonneg _) (vandermondeLowerFactor_pos (by omega) hm hr1κ).le
    have hCpos : (0 : ℝ) < (N.choose 2 : ℕ) := by exact_mod_cast Nat.pos_of_ne_zero hC
    calc ((superfactorial (N - 1) : ℝ) * vandermondeLowerFactor m l κ r0 r1) ^
        ((N.choose 2 : ℕ) : ℝ)⁻¹
        < (D ^ N.choose 2) ^ ((N.choose 2 : ℕ) : ℝ)⁻¹ :=
          rpow_lt_rpow h0 hsfZ (inv_pos.2 hCpos)
      _ = D := pow_rpow_inv_natCast hD0 hC
  exact ⟨vlo, hvS i0, vhi, hvS i1, hT⟩

/-- Pigeonhole on cells indexed by a pair `(j, i)` that is monotone in `p`. -/
theorem card_le_cells {A : Finset ℕ} {n J I : ℕ} (jf ifn : ℕ → ℕ)
    (hmono : ∀ p ∈ A, ∀ p' ∈ A, p ≤ p' → jf p ≤ jf p' ∧ ifn p ≤ ifn p')
    (hJ : ∀ p ∈ A, jf p ≤ J) (hI : ∀ p ∈ A, ifn p ≤ I)
    (hfib : ∀ S ⊆ A, (∀ p ∈ S, ∀ p' ∈ S, jf p = jf p' ∧ ifn p = ifn p') → S.card ≤ n) :
    A.card ≤ n * (J + I + 1) := by
  calc A.card ≤ n * (A.image fun p => jf p + ifn p).card := by
        refine card_le_mul_card_image A n fun b _ => hfib _ (filter_subset _ _) ?_
        intro p hp p' hp'
        rw [mem_filter] at hp hp'
        rcases le_total p p' with h | h
        · have := hmono p hp.1 p' hp'.1 h
          omega
        · have := hmono p' hp'.1 p hp.1 h
          omega
    _ ≤ n * (range (J + I + 1)).card := by
        refine Nat.mul_le_mul_left _ (card_le_card fun b hb => ?_)
        obtain ⟨p, hp, rfl⟩ := mem_image.1 hb
        have := hJ p hp
        have := hI p hp
        rw [mem_range]
        omega
    _ = n * (J + I + 1) := by rw [card_range]

/-- **Theorem 4.1**. -/
theorem prime_power_count_bound {m l κ r0 r1 : ℕ} {Y : ℝ} (hl : 2 ≤ l) (hlm : l < m)
    (hY : (l : ℝ) ≤ Y) (hκ2 : 2 ≤ κ) (hr0 : 1 ≤ r0) (hr1 : 1 ≤ r1) (hr1κ : r1 ≤ κ)
    (hNV : (1 + exp r0) * r1 * ((r0 + r1 : ℕ) : ℝ) * ((r0 + r1 - 1 : ℕ) : ℝ) ^ (r1 - 1) *
      ((l : ℝ) - 1) * Y ^ (r0 + r1 - 1) < m) :
    (powDvdBlockCount m l κ Y : ℝ) ≤ (((r0 + r1 : ℕ) : ℝ) - 1) * (Y - l) /
        spacingThreshold m l κ r0 r1 +
      ((r0 + r1 : ℕ) : ℝ) * (1 + (κ + 1) * log (Y / l)) := by
  set A := (Iic ⌊Y⌋₊).filter (PowDvdBlock m l κ) with hA
  set q : ℝ := 1 + 1 / κ with hq
  set T := spacingThreshold m l κ r0 r1 with hTdef
  have hm : 1 ≤ m := by omega
  have hT : 0 < T := spacingThreshold_pos (by omega) hm hr1κ
  have hκR : (0 : ℝ) < κ := by exact_mod_cast (show 0 < κ by omega)
  have hq0 : 0 < q := by positivity
  have hlogq : 1 / ((κ : ℝ) + 1) ≤ log q := by
    have h := one_sub_inv_le_log_of_pos hq0
    have : 1 - q⁻¹ = 1 / ((κ : ℝ) + 1) := by
      rw [hq]; field_simp; ring
    linarith
  have hlogq0 : 0 < log q := lt_of_lt_of_le (by positivity) hlogq
  have hlR : (0 : ℝ) < l := by exact_mod_cast (show 0 < l by omega)
  have hY0 : 0 ≤ Y := hlR.le.trans hY
  have hmemA : ∀ p ∈ A, PowDvdBlock m l κ p ∧ (p : ℝ) ≤ Y := by
    intro p hp
    rw [hA, mem_filter, mem_Iic] at hp
    exact ⟨hp.2, (Nat.le_floor_iff hY0).1 hp.1⟩
  have hlp : ∀ p ∈ A, (l : ℝ) < p := fun p hp => by exact_mod_cast (hmemA p hp).1.2.1
  set jf : ℕ → ℕ := fun p => ⌊log ((p : ℝ) / l) / log q⌋₊
  set ifn : ℕ → ℕ := fun p => ⌊((p : ℝ) - l) / T⌋₊
  have hjmono : ∀ p : ℕ, ∀ y : ℝ, (l : ℝ) < p → (p : ℝ) ≤ y →
      log ((p : ℝ) / l) / log q ≤ log (y / l) / log q := by
    intro p y hp hpy
    refine div_le_div_of_nonneg_right ?_ hlogq0.le
    exact log_le_log (div_pos (hlR.trans hp) hlR) (div_le_div_of_nonneg_right hpy hlR.le)
  have hmono : ∀ p ∈ A, ∀ p' ∈ A, p ≤ p' → jf p ≤ jf p' ∧ ifn p ≤ ifn p' := by
    intro p hp p' hp' h
    have h' : (p : ℝ) ≤ p' := by exact_mod_cast h
    exact ⟨Nat.floor_le_floor (hjmono p p' (hlp p hp) h'),
      Nat.floor_le_floor (div_le_div_of_nonneg_right (by linarith) hT.le)⟩
  have hJ : ∀ p ∈ A, jf p ≤ ⌊log (Y / l) / log q⌋₊ := fun p hp =>
    Nat.floor_le_floor (hjmono p Y (hlp p hp) (hmemA p hp).2)
  have hI : ∀ p ∈ A, ifn p ≤ ⌊(Y - l) / T⌋₊ := fun p hp =>
    Nat.floor_le_floor (div_le_div_of_nonneg_right (by linarith [(hmemA p hp).2]) hT.le)
  have hfib : ∀ S ⊆ A, (∀ p ∈ S, ∀ p' ∈ S, jf p = jf p' ∧ ifn p = ifn p') →
      S.card ≤ r0 + r1 - 1 := by
    intro S hSA hcell
    by_contra hcon
    obtain ⟨S', hS'S, hS'c⟩ := exists_subset_card_eq (show r0 + r1 ≤ S.card by omega)
    have hratio : ∀ p ∈ S', ∀ p' ∈ S', (p' : ℝ) < (1 + 1 / κ) * p := by
      intro p hp p' hp'
      have hpA := hSA (hS'S hp)
      have hp'A := hSA (hS'S hp')
      have hj := (hcell p (hS'S hp) p' (hS'S hp')).1
      have hl1 := hlp p hpA
      have hl2 := hlp p' hp'A
      have hpos : 0 < (p : ℝ) := hlR.trans hl1
      have hnn : 0 ≤ log ((p : ℝ) / l) / log q :=
        div_nonneg (log_nonneg (by rw [le_div_iff₀ hlR]; linarith)) hlogq0.le
      have h1 : (jf p : ℝ) ≤ log ((p : ℝ) / l) / log q := Nat.floor_le hnn
      have h2 : log ((p' : ℝ) / l) / log q < (jf p' : ℝ) + 1 := Nat.lt_floor_add_one _
      rw [← hj] at h2
      have h3 : log ((p' : ℝ) / l) < log ((p : ℝ) / l) + log q := by
        have h1' := (le_div_iff₀ hlogq0).1 h1
        have h2' := (div_lt_iff₀ hlogq0).1 h2
        rw [add_mul, one_mul] at h2'
        linarith
      rw [← log_mul (div_pos hpos hlR).ne' hq0.ne'] at h3
      have h4 := (log_lt_log_iff (div_pos (hlR.trans hl2) hlR)
        (mul_pos (div_pos hpos hlR) hq0)).1 h3
      rw [div_mul_eq_mul_div, div_lt_div_iff_of_pos_right hlR] at h4
      linarith
    obtain ⟨p, hp, p', hp', hTp⟩ := exists_spacing_gt_threshold hl hlm hr0 hr1 hr1κ hNV S' hS'c
      (fun p hp => (hmemA p (hSA (hS'S hp))).1) (fun p hp => (hmemA p (hSA (hS'S hp))).2)
      hratio
    have hi := (hcell p (hS'S hp) p' (hS'S hp')).2
    have hl1 := hlp p (hSA (hS'S hp))
    have hl2 := hlp p' (hSA (hS'S hp'))
    have h1 : (ifn p : ℝ) ≤ ((p : ℝ) - l) / T := Nat.floor_le (div_nonneg (by linarith) hT.le)
    have h2 : ((p' : ℝ) - l) / T < (ifn p' : ℝ) + 1 := Nat.lt_floor_add_one _
    rw [← hi] at h2
    have h5 : ((p' : ℝ) - l) / T - ((p : ℝ) - l) / T < 1 := by linarith
    rw [← sub_div, div_lt_one hT] at h5
    linarith
  have hcard := card_le_cells jf ifn hmono hJ hI hfib
  have hcardR : (powDvdBlockCount m l κ Y : ℝ) ≤ ((r0 + r1 - 1 : ℕ) : ℝ) *
      (⌊log (Y / l) / log q⌋₊ + ⌊(Y - l) / T⌋₊ + 1) := by
    unfold powDvdBlockCount
    exact_mod_cast hcard
  have hlogY : 0 ≤ log (Y / l) := log_nonneg (by rw [le_div_iff₀ hlR]; linarith)
  have hf1 : (⌊log (Y / l) / log q⌋₊ : ℝ) ≤ (κ + 1) * log (Y / l) := by
    refine (Nat.floor_le (div_nonneg hlogY hlogq0.le)).trans ?_
    rw [div_le_iff₀ hlogq0]
    have : 1 ≤ ((κ : ℝ) + 1) * log q := by
      rw [div_le_iff₀ (by positivity)] at hlogq
      linarith
    nlinarith
  have hf2 : (⌊(Y - l) / T⌋₊ : ℝ) ≤ (Y - l) / T := Nat.floor_le (div_nonneg (by linarith) hT.le)
  have hN1 : ((r0 + r1 - 1 : ℕ) : ℝ) = ((r0 + r1 : ℕ) : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]; simp
  rw [hN1] at hcardR
  have hNm : (0 : ℝ) ≤ ((r0 + r1 : ℕ) : ℝ) - 1 := by
    have : (1 : ℝ) ≤ ((r0 + r1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ r0 + r1 by omega)
    linarith
  have hpos : 0 ≤ 1 + ((κ : ℝ) + 1) * log (Y / l) := by positivity
  calc (powDvdBlockCount m l κ Y : ℝ)
      ≤ (((r0 + r1 : ℕ) : ℝ) - 1) * ((κ + 1) * log (Y / l) + (Y - l) / T + 1) := by
        refine hcardR.trans (mul_le_mul_of_nonneg_left ?_ hNm)
        linarith
    _ = (((r0 + r1 : ℕ) : ℝ) - 1) * (Y - l) / T +
          (((r0 + r1 : ℕ) : ℝ) - 1) * (1 + (κ + 1) * log (Y / l)) := by ring
    _ ≤ (((r0 + r1 : ℕ) : ℝ) - 1) * (Y - l) / T +
          ((r0 + r1 : ℕ) : ℝ) * (1 + (κ + 1) * log (Y / l)) := by nlinarith

end LargePrimeGaps
