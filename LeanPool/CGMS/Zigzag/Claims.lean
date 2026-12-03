/-
Copyright (c) 2026 Brian Sanders. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brian Sanders
-/
module

public import LeanPool.CGMS.BoundingX.RedBlueSteps
import LeanPool.CGMS.BoundingX.DensityBoost
import LeanPool.CGMS.RedSteps.Lemma
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Tactic.Positivity.Finset

/-!
# The Zigzag Lemma: claims in the proof of Lemma 8.1

This file contains the preparatory claims in the proof of the Zigzag Lemma 8.1. For each height
`h` the density `pseq i` is clamped to `pp i h`, and the increments `ΔΔ i h := pp (i+1) h - pp i h`
telescope: summing `ΔΔ i h / alpha h` over `h` up to `maxh` and over the steps below the halting
point gives a bound `1 + 2·ln k/ε` (Isabelle's claim `34`). The file then proves the lower bounds
on these sums coming from the density-boost steps (claim 8.2, which involves `bigbeta`'s summands
`(1 - beta i)/beta i` over `dboost_star`) and from the red steps (claim 8.3). The claims are
combined into Lemma 8.1 in `CGMS.Zigzag.Lemma`.

This file translates part of the Isabelle theory `Zigzag.thy` (lines 9–320) from L. C. Paulson's
AFP entry *An Exponential Improvement for Diagonal Ramsey*.

## Main declarations

* `CGMS.Book.pp`: the height-`h`-clamped value of `pseq i`.
* `CGMS.Book.zzMaxh`: the maximal height `maxh`.
* `CGMS.Book.zz_33`, `CGMS.Book.zz_34`: the telescoping identity for `Δ i` and the bound `34`.
* `CGMS.Book.zz_35`, `CGMS.Book.zz_82`: the pointwise bound `35` for `dboost_star` steps and the
  resulting claim 8.2.
* `CGMS.Book.zz_83`: claim 8.3, the bound from the red steps.
* `CGMS.BigZZ81`, `CGMS.BigZZ82`: the size thresholds for Lemma 8.1 and claim 8.2.

## References

* [M. Campos, S. Griffiths, R. Morris and J. Sahasrabudhe, *An exponential improvement for
  diagonal Ramsey*](https://doi.org/10.4007/annals.2026.203.3.4)
* [L. C. Paulson, *An Exponential Improvement for Diagonal Ramsey*, Archive of Formal Proofs,
  2024](https://isa-afp.org/entries/Diagonal_Ramsey.html)
-/

public section

/-!
### `ZZ_8_1`'s `pp`/`ΔΔ` clamped-telescoping setup

Lean counterpart of the opening definitions and basic facts inside Isabelle's `ZZ_8_1`
(`Zigzag.thy` lines 39–84, the proof of the Zigzag Lemma): the local definitions
`pp`, `Δ`, `ΔΔ` and `maxh`, and the basic facts `pp_eq_hgt`, `pp_less_hgt` and `pp_gt_hgt`
characterizing `pp i h` by comparing `h` to `hgt (pseq i)`.
-/

section ZZ81Setup

namespace CGMS

namespace Book

variable (B : Book)

/-- **`maxh`**: `⌊2·ln k/ε⌋₊ + 1`. Lean counterpart of Isabelle's
local `define "maxh ≡ nat⌊2 * ln k / ε⌋ + 1"` (`Zigzag.thy` line 55).
-/
noncomputable def zzMaxh (B : Book) : ℕ := ⌊2 * Real.log B.k / eps B.k⌋₊ + 1

/-- **`pp i h`**: the height-`h`-clamped value of `pseq i`. Lean
counterpart of Isabelle's local `define "pp ≡ λi h. ..."`
(`Zigzag.thy` lines 45–48), already rewritten in the equivalent
`max`/`min` form Isabelle itself derives as `pp_eq` (line 51–53). -/
@[expose] noncomputable def pp (B : Book) (i h : ℕ) : ℝ :=
  if h = 1 then min (B.pseq i) (B.qfun 1)
  else max (B.qfun (h - 1)) (min (B.pseq i) (B.qfun h))

/-- **`Δ i`**: `pseq(i+1) - pseq i`. Lean counterpart of Isabelle's
local `define "Δ ≡ λi. pseq (Suc i) - pseq i"` (`Zigzag.thy` line 49).
-/
@[expose] noncomputable def zzDelta (B : Book) (i : ℕ) : ℝ := B.pseq (i + 1) - B.pseq i

/-- **`ΔΔ i h`**: `pp(i+1) h - pp i h`. Lean counterpart of Isabelle's
local `define "ΔΔ ≡ λi h. pp (Suc i) h - pp i h"` (`Zigzag.thy` line
50). -/
@[expose] noncomputable def zzDeltaDelta (B : Book) (i h : ℕ) : ℝ := B.pp (i + 1) h - B.pp i h

/-- **`pseq i ≤ 1`** for every `i`. -/
theorem pseq_le_one (i : ℕ) : B.pseq i ≤ 1 := by unfold pseq; exact genDensity_le_one _ _ _

/-- **`1 ≤ 2·ln k/ε`**, i.e. `1 ≤ hgtMaximum k`. Lean counterpart of
Isabelle's local facts (`Zigzag.thy` lines 56–61). -/
theorem one_le_hgtMaximum (big : BigHeightUpperBound B.k) : (1 : ℝ) ≤ hgtMaximum B.k := by
  have h1 := B.height_upper_bound (le_refl (1 : ℝ)) big
  have h2 : (1 : ℕ) ≤ B.hgt 1 := B.hgt_pos 1
  have h2R : (1 : ℝ) ≤ (B.hgt (1 : ℝ) : ℝ) := by exact_mod_cast h2
  linarith [h1, h2R]

/-- **`maxh > 1`**. Lean counterpart of Isabelle's local facts (`Zigzag.thy` lines 56–61). -/
theorem zzMaxh_gt_one (big : BigHeightUpperBound B.k) : 1 < B.zzMaxh := by
  have h2 : (1 : ℝ) ≤ 2 * Real.log B.k / eps B.k := B.one_le_hgtMaximum big
  have h3 : 1 ≤ ⌊2 * Real.log B.k / eps B.k⌋₊ := Nat.le_floor (by exact_mod_cast h2)
  rw [Book.zzMaxh]; omega

/-- **`hgt(pseq i) < maxh` for every `i`.** Lean counterpart of
Isabelle's local fact `hgt_le_maxh` (`Zigzag.thy` lines 62–65). -/
theorem hgt_lt_zzMaxh (big : BigHeightUpperBound B.k) (i : ℕ) : B.hgt (B.pseq i) < B.zzMaxh
    := by
  have h3 := (B.height_upper_bound (B.pseq_le_one i) big).trans_lt
    (Nat.lt_floor_add_one (hgtMaximum B.k))
  rw [hgtMaximum] at h3
  rw [Book.zzMaxh]; exact_mod_cast h3

/-- **`pp i (hgt(pseq i)) = pseq i`.** Lean counterpart of Isabelle's
local fact `pp_eq_hgt` (`Zigzag.thy` lines 67–69). -/
@[simp] theorem pp_eq_hgt (i : ℕ) : B.pp i (B.hgt (B.pseq i)) = B.pseq i := by
  rw [Book.pp]
  have hle : B.pseq i ≤ B.qfun (B.hgt (B.pseq i)) := B.hgt_le_qfun_hgt (B.pseq i)
  have hpos := B.hgt_pos (B.pseq i)
  by_cases hcase : B.hgt (B.pseq i) = 1
  · rw [ite_eq_left hcase]
    rw [hcase] at hle
    exact min_eq_left hle
  · rw [ite_eq_right hcase, min_eq_left hle,
      max_eq_right (B.qfun_lt_of_lt_hgt (by omega) (by omega)).le]

/-- **`pp i h = qfun h` for `0<h<hgt(pseq i)`.** Lean counterpart of
Isabelle's local fact `pp_less_hgt` (`Zigzag.thy` lines 71–80). -/
@[simp] theorem pp_less_hgt {i h : ℕ} (hh : 0 < h) (hlt : h < B.hgt (B.pseq i)) :
    B.pp i h = B.qfun h := by
  rw [Book.pp]
  have hqlt : B.qfun h < B.pseq i := B.qfun_lt_of_lt_hgt hh hlt
  by_cases hcase : h = 1
  · subst hcase
    rw [ite_eq_left rfl]
    exact min_eq_right hqlt.le
  · rw [ite_eq_right hcase]
    have hmono : B.qfun (h - 1) ≤ B.qfun h := B.qfun_mono (by omega)
    rw [min_eq_right hqlt.le, max_eq_right hmono]

/-- **`pp i h = qfun(h-1)` for `h > hgt(pseq i)`.** Lean counterpart
of Isabelle's local fact `pp_gt_hgt` (`Zigzag.thy` lines 82–84). -/
@[simp] theorem pp_gt_hgt {i h : ℕ} (hgt_lt : B.hgt (B.pseq i) < h) :
    B.pp i h = B.qfun (h - 1) := by
  rw [Book.pp]
  have hle : B.hgt (B.pseq i) ≤ h - 1 := by omega
  have hqle : B.pseq i ≤ B.qfun (h - 1) := B.qfun_ge_of_hgt_le hle
  have hcase : h ≠ 1 := by
    have := B.hgt_pos (B.pseq i); omega
  rw [ite_eq_right hcase]
  have hmono : B.qfun (h - 1) ≤ B.qfun h := B.qfun_mono (by omega)
  rw [min_eq_left (le_trans hqle hmono), max_eq_left hqle]

/-- **`pp` is monotone in `pseq`**: if `pseq i' ≤ pseq i` then `pp i' h ≤ pp i h`, for any `h`.
A reusable clamp-monotonicity fact used by several of the later claims in the proof of
`ZZ_8_1`. -/
theorem pp_mono {i' i h : ℕ} (hpseq : B.pseq i' ≤ B.pseq i) : B.pp i' h ≤ B.pp i h := by
  unfold Book.pp
  by_cases hc : h = 1
  · simp only [ite_eq_left hc]
    exact min_le_min hpseq (le_refl _)
  · simp only [ite_eq_right hc]
    exact max_le_max (le_refl _) (min_le_min hpseq (le_refl _))

end Book

end CGMS

end ZZ81Setup

/-!
### `ZZ_8_1`'s telescoping sum facts (`33`, `34`)

Lean counterpart of the `sum_pp`/`33`/`34` block inside Isabelle's `ZZ_8_1` (`Zigzag.thy`
lines 102–143): `Δ i = ∑h∈[1,maxh], ΔΔ i h` (`33`), and
`∑h∈[1,maxh], ∑i<halted_point, ΔΔ i h/alpha h ≤ 1+2·ln k/ε` (`34`).
-/

section ZZ81Sum

namespace CGMS

namespace Book

variable (B : Book)

/-- **`sum_pp_aux`**: for `0<n`, `∑h∈[1,n], pp i h` equals `pseq i +
∑h∈[1,n-1], qfun h` when `hgt(pseq i)≤n`, else `∑h∈[1,n], qfun h`.
Lean counterpart of Isabelle's local fact `sum_pp_aux` (`Zigzag.thy`
lines 102–119), proved by induction on `n` via `Nat.le_induction`
rather than Isabelle's `Suc`-case-split induction. -/
theorem sum_pp_aux (i : ℕ) : ∀ n : ℕ, 0 < n →
    ∑ h ∈ Finset.Icc 1 n, B.pp i h =
      if B.hgt (B.pseq i) ≤ n then B.pseq i + ∑ h ∈ Finset.Icc 1 (n - 1), B.qfun h
      else ∑ h ∈ Finset.Icc 1 n, B.qfun h := by
  have hextend : ∀ m : ℕ, 1 ≤ m →
      ∑ h ∈ Finset.Icc 1 m, B.qfun h = ∑ h ∈ Finset.Icc 1 (m - 1), B.qfun h + B.qfun m := by
    intro m hm
    have hm' : m - 1 + 1 = m := by omega
    have := Finset.sum_Icc_succ_top (a := 1) (b := m - 1) (by omega) B.qfun
    rwa [hm'] at this
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
    simp only [Finset.Icc_self, Finset.sum_singleton]
    by_cases hcase : B.hgt (B.pseq i) ≤ 1
    · have heq1 : B.hgt (B.pseq i) = 1 := le_antisymm hcase (B.hgt_pos (B.pseq i))
      have hpp1 : B.pp i 1 = B.pseq i := by rw [← heq1]; exact B.pp_eq_hgt i
      rw [ite_eq_left hcase, hpp1]
      simp
    · rw [ite_eq_right hcase]
      have hlt : (1 : ℕ) < B.hgt (B.pseq i) := by omega
      rw [B.pp_less_hgt (by norm_num) hlt]
  | succ n hn ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1)]
    by_cases hcaseSn : B.hgt (B.pseq i) ≤ n + 1
    · rw [ite_eq_left hcaseSn]
      by_cases hcasen : B.hgt (B.pseq i) ≤ n
      · rw [ite_eq_left hcasen] at ih
        rw [ih, B.pp_gt_hgt (by omega)]
        have heq : n + 1 - 1 = n := by omega
        rw [heq]
        have := hextend n (by omega)
        linarith [this]
      · have heq : B.hgt (B.pseq i) = n + 1 := by omega
        have hppeq : B.pp i (n + 1) = B.pseq i := by rw [← heq]; exact B.pp_eq_hgt i
        rw [ite_eq_right hcasen] at ih
        rw [ih, hppeq]
        have heqn : n + 1 - 1 = n := by omega
        rw [heqn]
        ring
    · rw [ite_eq_right hcaseSn]
      have hcasen : ¬ B.hgt (B.pseq i) ≤ n := by omega
      rw [ite_eq_right hcasen] at ih
      rw [ih, B.pp_less_hgt (by omega) (by omega)]
      have := hextend (n + 1) (by omega)
      have heqn : n + 1 - 1 = n := by omega
      rw [heqn] at this
      linarith [this]

/-- **`sum_pp`**: `∑h∈[1,maxh], pp i h = pseq i + ∑h∈[1,maxh-1], qfun
h`. Lean counterpart of Isabelle's local fact `sum_pp` (`Zigzag.thy`
lines 120–121). -/
theorem sum_pp (big : BigHeightUpperBound B.k) (i : ℕ) :
    ∑ h ∈ Finset.Icc 1 B.zzMaxh, B.pp i h =
      B.pseq i + ∑ h ∈ Finset.Icc 1 (B.zzMaxh - 1), B.qfun h := by
  have hgt1 := B.zzMaxh_gt_one big
  have h := B.sum_pp_aux i B.zzMaxh (by omega)
  rwa [ite_eq_left (le_of_lt (B.hgt_lt_zzMaxh big i))] at h

/-- **`33`**: `Δ i = ∑h∈[1,maxh], ΔΔ i h`. Lean counterpart of
Isabelle's local fact `33` (`Zigzag.thy` lines 122–123). -/
theorem zz_33 (big : BigHeightUpperBound B.k) (i : ℕ) :
    B.zzDelta i = ∑ h ∈ Finset.Icc 1 B.zzMaxh, B.zzDeltaDelta i h := by
  have h1 := B.sum_pp big (i + 1)
  have h2 := B.sum_pp big i
  have hsplit : ∑ h ∈ Finset.Icc 1 B.zzMaxh, B.zzDeltaDelta i h =
      (∑ h ∈ Finset.Icc 1 B.zzMaxh, B.pp (i + 1) h) - ∑ h ∈ Finset.Icc 1 B.zzMaxh, B.pp i h := by
    unfold Book.zzDeltaDelta
    rw [← Finset.sum_sub_distrib]
  unfold Book.zzDelta
  rw [hsplit, h1, h2]
  ring

/-- **`34`**: `∑h∈[1,maxh], ∑i<halted_point, ΔΔ i h/alpha h ≤
1+2·ln k/ε`. Lean counterpart of Isabelle's local fact `34`
(`Zigzag.thy` lines 125–143). -/
theorem zz_34 (big : BigHeightUpperBound B.k) :
    ∑ h ∈ Finset.Icc 1 B.zzMaxh, ∑ i ∈ Finset.range B.haltedPoint, B.zzDeltaDelta i h / B.alpha h ≤
      1 + 2 * Real.log B.k / eps B.k := by
  have hstep : ∀ h ∈ Finset.Icc 1 B.zzMaxh,
      ∑ i ∈ Finset.range B.haltedPoint, B.zzDeltaDelta i h / B.alpha h ≤ 1 := by
    intro h hh
    rw [Finset.mem_Icc] at hh
    have htel : ∑ i ∈ Finset.range B.haltedPoint, B.zzDeltaDelta i h =
        B.pp B.haltedPoint h - B.pp 0 h := Finset.sum_range_sub (fun i => B.pp i h) _
    have hle : B.pp B.haltedPoint h - B.pp 0 h ≤ B.alpha h := by
      rw [Book.alpha]
      have hp0 : B.pp 0 h ≥ B.qfun (h - 1) := by
        by_cases hc : h = 1
        · subst hc
          have hqfun0 : B.qfun 0 = B.pseq 0 := by
            rw [Book.qfun, B.pseq_zero]
            unfold qfunBase
            simp
          rw [ge_iff_le, Book.pp, ite_eq_left (rfl : (1 : ℕ) = 1), Nat.sub_self, hqfun0]
          exact le_min le_rfl (hqfun0 ▸ B.qfun_mono (Nat.zero_le 1))
        · rw [Book.pp, ite_eq_right hc]; exact le_max_left _ _
      have hph : B.pp B.haltedPoint h ≤ B.qfun h := by
        rw [Book.pp]
        by_cases hc : h = 1
        · rw [ite_eq_left hc, hc]; exact min_le_right _ _
        · rw [ite_eq_right hc]
          exact max_le (B.qfun_mono (by omega)) (min_le_right _ _)
      linarith
    rw [← Finset.sum_div, htel, div_le_one (B.alpha_pos (by omega))]
    exact hle
  calc ∑ h ∈ Finset.Icc 1 B.zzMaxh,
        ∑ i ∈ Finset.range B.haltedPoint, B.zzDeltaDelta i h / B.alpha h ≤
      ∑ _h ∈ Finset.Icc 1 B.zzMaxh, (1 : ℝ) := Finset.sum_le_sum hstep
    _ = B.zzMaxh := by rw [Finset.sum_const, Nat.card_Icc]; simp
    _ ≤ 1 + 2 * Real.log B.k / eps B.k := by
        have hgt1 := B.zzMaxh_gt_one big
        have h1 := B.one_le_hgtMaximum big
        rw [hgtMaximum] at h1
        have hfl : (⌊2 * Real.log B.k / eps B.k⌋₊ : ℝ) ≤ 2 * Real.log B.k / eps B.k :=
          Nat.floor_le (by linarith)
        rw [Book.zzMaxh]
        push_cast
        linarith

end Book

end CGMS

end ZZ81Sum

/-!
### `ZZ_8_1`'s claim 8.2 (`35`, `82`)

Lean counterpart of the `35`/`82` block inside Isabelle's `ZZ_8_1` (`Zigzag.thy` lines 145–254):
`oneminus·sum_SS ≤ ∑h∈[1,maxh], ∑i∈Step_class{dboost_step}, ΔΔ i h/alpha h`, where
`oneminus := 1-ε^(1/2)` and `sum_SS := ∑_{dboost_star} (1-beta i)/beta i`.
-/

section ZZ81Claim82

namespace CGMS

/-- **`Big_ZZ_8_2 k`**: the `real_asymp`-derived inequality `ZZ_8_1`
needs for claim 8.2. Lean counterpart of Isabelle's `Big_ZZ_8_2`
(`Zigzag.thy` line 9). -/
@[expose] def BigZZ82 (k : ℕ) : Prop :=
  1 + eps k ^ ((1 : ℝ) / 2) ≥ (1 + eps k) ^ (eps k ^ ((-1 : ℝ) / 4))

/-- **`Big_ZZ_8_1 μ l`**: the combined size threshold `ZZ_8_1` needs.
Lean counterpart of Isabelle's `Big_ZZ_8_1` (`Zigzag.thy` lines
21–24). -/
@[expose] def BigZZ81 (μ : ℝ) (l : ℕ) : Prop :=
  BigBlue41 μ l ∧ BigRed51 μ l ∧ BigRed53 μ l ∧ BigY65Bblue l ∧
    ∀ k : ℕ, l ≤ k → BigHeightUpperBound k ∧ BigZZ82 k ∧ 16 ≤ k

namespace Book

variable (B : Book)

/-- **`alpha b = alpha a · (1+ε)^(b-a)`** (as reals), for `0<a,0<b`. A
reusable bridge between `alpha`'s two nat-indexed values via a single
real-valued `rpow` factor. -/
theorem alpha_rpow_diff {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    B.alpha b = B.alpha a * (1 + eps B.k) ^ ((b : ℝ) - (a : ℝ)) := by
  have hep1pos : 0 < 1 + eps B.k := by linarith [eps_pos B.toNoCliques.k_pos]
  have hpoweq : (1 + eps B.k) ^ (b - 1) =
      (1 + eps B.k) ^ (a - 1) * (1 + eps B.k) ^ ((b : ℝ) - (a : ℝ)) := by
    rw [← Real.rpow_natCast (1 + eps B.k) (b - 1), ← Real.rpow_natCast (1 + eps B.k) (a - 1),
      ← Real.rpow_add hep1pos]
    congr 1
    rw [Nat.cast_sub ha, Nat.cast_sub hb]
    ring
  rw [B.alpha_eq ha, B.alpha_eq hb, hpoweq]
  ring

/-- **`ΔΔ i h ≥ 0` for `i ∈ Step_class{dboost_step}`, `h ≥ 1`.** Lean
counterpart of Isabelle's local fact `ΔΔ_ge0` (`Zigzag.thy` lines
167–168). -/
theorem zzDeltaDelta_ge0_of_dboostStep {i h : ℕ} (hi : i ∈ B.StepClass
    {StepKind.dboostStep})
    (big53 : BigRed53 B.μ B.l) (hh : 1 ≤ h) : B.zzDeltaDelta i h ≥ 0 := by
  have hmono := (B.pseq_le_succ_and_beta_ge_of_dboostStep hi big53).1
  unfold Book.zzDeltaDelta Book.pp
  by_cases hc : h = 1
  · subst hc
    simp only [ge_iff_le, sub_nonneg]
    exact min_le_min hmono (le_refl _)
  · simp only [ite_eq_right hc, ge_iff_le, sub_nonneg]
    exact max_le_max (le_refl _) (min_le_min hmono (le_refl _))

/-- **`ΔΔ i h = 0` when `hgt(pseq i)≤hgt(pseq(i+1))<h`.** Lean
counterpart of Isabelle's local fact `ΔΔ_eq_0` (`Zigzag.thy` line
169–170). -/
theorem zzDeltaDelta_eq_0 {i h : ℕ} (h1 : B.hgt (B.pseq i) ≤ B.hgt (B.pseq (i + 1)))
    (h2 : B.hgt (B.pseq (i + 1)) < h) : B.zzDeltaDelta i h = 0 := by
  unfold Book.zzDeltaDelta
  rw [B.pp_gt_hgt (lt_of_le_of_lt h1 h2), B.pp_gt_hgt h2, sub_self]

/-- **`oneminus`**: `1-ε^(1/2)`. Lean counterpart of Isabelle's local
`define "oneminus ≡ 1 - ε powr (1/2)"` (`Zigzag.thy` line 171). -/
@[expose] noncomputable def zzOneMinus (B : Book) : ℝ := 1 - eps B.k ^ ((1 : ℝ) / 2)

/-- **`35`**: `oneminus·((1-beta i)/beta i) ≤ ∑h∈[1,maxh], ΔΔ i h/
alpha h`, for `i ∈ dboost_star`. Lean counterpart of Isabelle's local
fact `35` (`Zigzag.thy` lines 172–243). -/
theorem zz_35 (big : BigZZ81 B.μ B.l) (hub : BigHeightUpperBound B.k) {i : ℕ}
    (hi : i ∈ B.dboostStar) :
    B.zzOneMinus * ((1 - B.beta i) / B.beta i) ≤
      ∑ h ∈ Finset.Icc 1 B.zzMaxh, B.zzDeltaDelta i h / B.alpha h := by
  obtain ⟨big41, big51, big53, bigY65B, bigall⟩ := big
  have hiS : i ∈ B.StepClass {StepKind.dboostStep} := B.dboostStar_subset hi
  have hzz82 := (bigall B.k B.l_le_k).2.1
  have hepspos : 0 < eps B.k := eps_pos B.toNoCliques.k_pos
  have hep1pos : 0 < 1 + eps B.k := by linarith
  have hbetapos : 0 < B.beta i := B.beta_gt0 hiS big53
  have hR53 := B.pseq_le_succ_and_beta_ge_of_dboostStep hiS big53
  have hΔnn : 0 ≤ B.zzDelta i := by unfold Book.zzDelta; linarith [hR53.1]
  have hhgtipos : 0 < B.hgt (B.pseq i) := B.hgt_pos _
  have hhgtSipos : 0 < B.hgt (B.pseq (i + 1)) := B.hgt_pos _
  have halphaipos : 0 < B.alpha (B.hgt (B.pseq i)) := B.alpha_pos hhgtipos
  -- `36`: `(1-ε)·((1-β)/β) ≤ Δ i/alpha(hgt(pseq i))`.
  have hR52 := B.pseq_succ_sub_ge_of_dboostStep hiS big51
  have h36 : (1 - eps B.k) * ((1 - B.beta i) / B.beta i) ≤
      B.zzDelta i / B.alpha (B.hgt (B.pseq i)) := by
    unfold Book.zzDelta Book.beta at *
    rw [le_div_iff₀ halphaipos]
    linarith [hR52.1]
  -- `oneminus·(1+ε^(1/2)) = 1-ε`, hence `?L = (1-ε)·((1-β)/β)/(1+ε^(1/2))`.
  have hepshalfpos : 0 < eps B.k ^ ((1 : ℝ) / 2) := Real.rpow_pos_of_pos hepspos _
  have hsq : eps B.k ^ ((1 : ℝ) / 2) * eps B.k ^ ((1 : ℝ) / 2) = eps B.k := by
    rw [← Real.rpow_add hepspos]; norm_num
  have h1pepshalfpos : 0 < 1 + eps B.k ^ ((1 : ℝ) / 2) := by linarith
  have hLeq : B.zzOneMinus * ((1 - B.beta i) / B.beta i) =
      (1 - eps B.k) * ((1 - B.beta i) / B.beta i) / (1 + eps B.k ^ ((1 : ℝ) / 2)) := by
    rw [Book.zzOneMinus, eq_div_iff h1pepshalfpos.ne']
    linear_combination (-((1 - B.beta i) / B.beta i)) * hsq
  -- `(1+ε)^(hgt(Suc i)-hgt i) ≤ 1+ε^(1/2)`.
  have hpow_le : (1 + eps B.k) ^ ((B.hgt (B.pseq (i + 1)) : ℝ) - (B.hgt (B.pseq i) : ℝ)) ≤
      1 + eps B.k ^ ((1 : ℝ) / 2) :=
    (Real.rpow_le_rpow_of_exponent_le (by linarith) hi.2).trans hzz82
  have hpow_pos : 0 < (1 + eps B.k) ^ ((B.hgt (B.pseq (i + 1)) : ℝ) - (B.hgt (B.pseq i) : ℝ)) :=
    Real.rpow_pos_of_pos hep1pos _
  have halpha_eq := B.alpha_rpow_diff hhgtipos hhgtSipos
  -- `33` (`Δ i = ∑ΔΔ i h`), then pointwise `ΔΔ i h/alpha(hgt(Suc i)) ≤ ΔΔ i h/alpha h`.
  have hstep4 : B.zzDelta i / B.alpha (B.hgt (B.pseq (i + 1))) ≤
      ∑ h ∈ Finset.Icc 1 B.zzMaxh, B.zzDeltaDelta i h / B.alpha h := by
    rw [B.zz_33 hub i, Finset.sum_div]
    refine Finset.sum_le_sum fun h hh => ?_
    rw [Finset.mem_Icc] at hh
    rcases lt_or_ge (B.hgt (B.pseq (i + 1))) h with hlt | hge
    · rw [B.zzDeltaDelta_eq_0 (B.hgt_mono hR53.1) hlt]
      simp
    · exact div_le_div_of_nonneg_left (B.zzDeltaDelta_ge0_of_dboostStep hiS big53 hh.1)
        (B.alpha_pos hh.1) (B.alpha_mono hge hh.1)
  calc B.zzOneMinus * ((1 - B.beta i) / B.beta i)
      = (1 - eps B.k) * ((1 - B.beta i) / B.beta i) / (1 + eps B.k ^ ((1 : ℝ) / 2)) := hLeq
    _ ≤ B.zzDelta i / B.alpha (B.hgt (B.pseq i)) / (1 + eps B.k ^ ((1 : ℝ) / 2)) := by gcongr
    _ ≤ B.zzDelta i / B.alpha (B.hgt (B.pseq i)) /
        (1 + eps B.k) ^ ((B.hgt (B.pseq (i + 1)) : ℝ) - (B.hgt (B.pseq i) : ℝ)) :=
      div_le_div_of_nonneg_left (div_nonneg hΔnn halphaipos.le) hpow_pos hpow_le
    _ = B.zzDelta i / B.alpha (B.hgt (B.pseq (i + 1))) := by rw [div_div, ← halpha_eq]
    _ ≤ _ := hstep4

/-- **`82`**: `oneminus·sum_SS ≤ ∑h∈[1,maxh], ∑i∈Step_class{dboost_
step}, ΔΔ i h/alpha h`, where `sum_SS := ∑_{dboost_star} (1-beta i)/
beta i`. Lean counterpart of Isabelle's local fact `82` (`Zigzag.thy`
lines 244–254). -/
theorem zz_82 (big : BigZZ81 B.μ B.l) (hub : BigHeightUpperBound B.k) :
    B.zzOneMinus * ∑ i ∈ B.finite_dboostStar.toFinset, (1 - B.beta i) / B.beta i ≤
      ∑ h ∈ Finset.Icc 1 B.zzMaxh, ∑ i ∈ B.stepClass_dboostStep_finite.toFinset,
        B.zzDeltaDelta i h / B.alpha h := by
  have big53 := big.2.2.1
  rw [Finset.mul_sum]
  calc ∑ i ∈ B.finite_dboostStar.toFinset, B.zzOneMinus * ((1 - B.beta i) / B.beta i)
      ≤ ∑ i ∈ B.finite_dboostStar.toFinset,
        ∑ h ∈ Finset.Icc 1 B.zzMaxh, B.zzDeltaDelta i h / B.alpha h :=
        Finset.sum_le_sum fun i hi => by
          rw [Set.Finite.mem_toFinset] at hi
          exact B.zz_35 big hub hi
    _ = ∑ h ∈ Finset.Icc 1 B.zzMaxh, ∑ i ∈ B.finite_dboostStar.toFinset,
        B.zzDeltaDelta i h / B.alpha h := Finset.sum_comm
    _ ≤ _ := Finset.sum_le_sum fun h hh => by
        rw [Finset.mem_Icc] at hh
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun i hiSS => ?_) fun i hi _ => ?_
        · rw [Set.Finite.mem_toFinset] at hiSS ⊢
          exact B.dboostStar_subset hiSS
        · rw [Set.Finite.mem_toFinset] at hi
          exact div_nonneg (B.zzDeltaDelta_ge0_of_dboostStep hi big53 hh.1) (B.alpha_nonneg h)

end Book

end CGMS

end ZZ81Claim82

/-!
### `ZZ_8_1`'s claim 8.3 (`83`)

Lean counterpart of the `83` block inside Isabelle's `ZZ_8_1` (`Zigzag.thy` lines 255–320):
`-(1+ε)²·card(Step_class{red_step}) ≤ ∑h∈[1,maxh], ∑i∈Step_class{red_step}, ΔΔ i h/alpha h`.
-/

section ZZ81Claim83

namespace CGMS

namespace Book

variable (B : Book)

/-- **`Δalpha`**: `-1 ≤ Δ i/alpha(hgt(pseq i))`, for `i ∈ Step_class
{red_step}`. Lean counterpart of Isabelle's local fact `Δalpha`
(`Zigzag.thy` lines 256–259). -/
theorem zzDeltaAlpha {i : ℕ} (hi : i ∈ B.StepClass {StepKind.redStep}) :
    -1 ≤ B.zzDelta i / B.alpha (B.hgt (B.pseq i)) := by
  have h64 := B.pseq_succ_ge_of_redStep hi
  have hαpos : 0 < B.alpha (B.hgt (B.pseq i)) := B.alpha_pos (B.hgt_pos _)
  unfold Book.zzDelta
  rw [le_div_iff₀ hαpos]
  linarith [h64]

/-- **Pointwise bound at `i ∈ Step_class{red_step}`**: `-(1+ε)² ≤
∑h∈[1,maxh], ΔΔ i h/alpha h`. Lean counterpart of Isabelle's local
`sum_mono`-proved fact (`Zigzag.thy` lines 261–318). -/
theorem zz_83_pointwise (hub : BigHeightUpperBound B.k) (hk16 : 16 ≤ B.k) {i : ℕ}
    (hi : i ∈ B.StepClass {StepKind.redStep}) :
    -(1 + eps B.k) ^ 2 ≤ ∑ h ∈ Finset.Icc 1 B.zzMaxh, B.zzDeltaDelta i h / B.alpha h := by
  have hepspos : 0 < eps B.k := eps_pos B.toNoCliques.k_pos
  have hep1pos : 0 < 1 + eps B.k := by linarith
  by_cases hΔneg : B.zzDelta i < 0
  · -- `Δ i < 0`.
    have hle0 : ∀ h, B.zzDeltaDelta i h ≤ 0 := fun h => by
      unfold Book.zzDeltaDelta
      have hpseqlt : B.pseq (i + 1) ≤ B.pseq i := by unfold Book.zzDelta at hΔneg; linarith
      linarith [B.pp_mono (h := h) hpseqlt]
    have heq0 : ∀ h, 1 ≤ h → h < B.hgt (B.pseq i) - 2 → B.zzDeltaDelta i h = 0 := by
      intro h hh1 hh2
      have hY65 := B.hgt_succ_ge_of_redStep hi hk16
      unfold Book.zzDeltaDelta
      rw [B.pp_less_hgt hh1 (by omega), B.pp_less_hgt hh1 (by omega), sub_self]
    have hαipos : 0 < B.alpha (B.hgt (B.pseq i)) := B.alpha_pos (B.hgt_pos _)
    have hstep : (1 + eps B.k) ^ 2 * -1 ≤
        (1 + eps B.k) ^ 2 * (B.zzDelta i / B.alpha (B.hgt (B.pseq i))) :=
      mul_le_mul_of_nonneg_left (B.zzDeltaAlpha hi) (sq_nonneg _)
    have hchain : (1 + eps B.k) ^ 2 * (B.zzDelta i / B.alpha (B.hgt (B.pseq i))) ≤
        ∑ h ∈ Finset.Icc 1 B.zzMaxh, B.zzDeltaDelta i h / B.alpha h := by
      rw [B.zz_33 hub i, Finset.sum_div, Finset.mul_sum]
      refine Finset.sum_le_sum fun h hh => ?_
      rw [Finset.mem_Icc] at hh
      by_cases hcase : h < B.hgt (B.pseq i) - 2
      · rw [heq0 h hh.1 hcase]; simp
      · push Not at hcase
        have hhpos : 0 < h := hh.1
        have hkpos : (0 : ℝ) < (B.k : ℝ) := by exact_mod_cast B.toNoCliques.k_pos
        -- `alpha(hgt(pseq i)) ≤ (1+ε)²·alpha h`.
        have hstarstar : B.alpha (B.hgt (B.pseq i)) ≤ (1 + eps B.k) ^ 2 * B.alpha h := by
          rw [B.alpha_eq (B.hgt_pos (B.pseq i)), B.alpha_eq hhpos, mul_div_assoc',
            ← mul_assoc, mul_comm _ (eps B.k), mul_assoc, ← pow_add]
          gcongr
          · linarith
          · omega
        have halphahpos : 0 < B.alpha h := B.alpha_pos hhpos
        have hcross : B.zzDeltaDelta i h * ((1 + eps B.k) ^ 2 * B.alpha h) ≤
            B.zzDeltaDelta i h * B.alpha (B.hgt (B.pseq i)) :=
          mul_le_mul_of_nonpos_left hstarstar (hle0 h)
        rw [mul_div_assoc', div_le_div_iff₀ hαipos halphahpos]
        nlinarith [hcross]
    linarith
  · -- `Δ i ≥ 0`.
    push Not at hΔneg
    have hsumnn : 0 ≤ ∑ h ∈ Finset.Icc 1 B.zzMaxh, B.zzDeltaDelta i h / B.alpha h :=
      Finset.sum_nonneg fun h _ => div_nonneg (by
        unfold Book.zzDeltaDelta
        have hpseqle : B.pseq i ≤ B.pseq (i + 1) := by unfold Book.zzDelta at hΔneg; linarith
        linarith [B.pp_mono (h := h) hpseqle]) (B.alpha_nonneg h)
    nlinarith [hsumnn, sq_nonneg (1 + eps B.k)]

/-- **`83`**: `-(1+ε)²·card(Step_class{red_step}) ≤ ∑h∈[1,maxh],
∑i∈Step_class{red_step}, ΔΔ i h/alpha h`. Lean counterpart of
Isabelle's local fact `83` (`Zigzag.thy` lines 319–320). -/
theorem zz_83 (hub : BigHeightUpperBound B.k) (hk16 : 16 ≤ B.k) :
    -(1 + eps B.k) ^ 2 * (B.redSteps B.haltedPoint).card ≤
      ∑ h ∈ Finset.Icc 1 B.zzMaxh, ∑ i ∈ B.redSteps B.haltedPoint, B.zzDeltaDelta i h / B.alpha h
          := by
  have hstep1 : ∑ i ∈ B.redSteps B.haltedPoint, (-(1 + eps B.k) ^ 2) ≤
      ∑ i ∈ B.redSteps B.haltedPoint, ∑ h ∈ Finset.Icc 1 B.zzMaxh, B.zzDeltaDelta i h / B.alpha h :=
    Finset.sum_le_sum fun i hi => B.zz_83_pointwise hub hk16 (by
      rw [B.stepClass_redStep_eq, Finset.mem_coe]; exact hi)
  rw [Finset.sum_const, nsmul_eq_mul, mul_comm] at hstep1
  rw [Finset.sum_comm] at hstep1
  exact hstep1

end Book

end CGMS

end ZZ81Claim83
