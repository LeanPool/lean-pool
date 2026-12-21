/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Paper.Interval
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.Data.Nat.Periodic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Data.Int.ModEq
import LeanPool.OrdinaryChowla.Correlations

/-!
# Ordinary Chowla correlations of all orders

The sums in `shifts`, `patterns` and `affine` run over `1 ≤ n ≤ N`.
The shifts and affine forms stay fixed as `N` tends to infinity. The theorem
`indexedShifts` writes the same Liouville correlation with an injective family
of shifts and the closed interval `Finset.Icc 1 N`.

`signedShifts` allows negative shifts. `patternsInProgression` also prescribes
a fixed residue class for the starting point.
`affineRealCutoff` gives the little-o statement of Theorem 1 for every real cutoff.

The appendix uses `OrdinaryChowla.intervalNorm`. Both the local criterion
and the growing-length estimate are stated for integer and real starting scales.
-/

public section

open Filter ArithmeticFunction
open scoped Topology Asymptotics

namespace OrdinaryChowla

/-- The ordinary Chowla conjecture for the Liouville function at all finite orders. -/
theorem shifts (s : Finset ℕ) (hs : s.Nonempty) :
    Tendsto (fun N : ℕ =>
      (∑ n ∈ Finset.range N, ∏ h ∈ s, (liouville (n + 1 + h) : ℝ)) / (N : ℝ))
      atTop (𝓝 0) :=
  Chowla.shift_chowla s hs

/-- The indexed formulation of the Liouville correlation, with endpoints included. -/
theorem indexedShifts (k : ℕ) (hk : 1 ≤ k) (h : Fin k → ℕ) (hh : Function.Injective h) :
    Tendsto (fun N : ℕ =>
      (∑ n ∈ Finset.Icc 1 N, ∏ i, (liouville (n + h i) : ℝ)) / (N : ℝ))
      atTop (𝓝 0) := by
  have hs : (Finset.univ.image h).Nonempty :=
    ⟨_, Finset.mem_image_of_mem h (Finset.mem_univ (⟨0, hk⟩ : Fin k))⟩
  apply (shifts _ hs).congr'
  refine Filter.Eventually.of_forall fun N => ?_
  dsimp only
  rw [Chowla.Paper.sum_starts]
  simp only [Finset.prod_image hh.injOn]

/-- Signed shifts as in Theorem 2(i). Nonpositive arguments contribute zero. -/
theorem signedShifts (s : Finset ℤ) (hs : s.Nonempty) :
    Tendsto (fun N : ℕ =>
      (∑ n ∈ Finset.range N, ∏ h ∈ s,
        (liouville (((n + 1 : ℕ) : ℤ) + h).toNat : ℝ)) / (N : ℝ))
        atTop (𝓝 0) :=
  Chowla.shiftChowla_iff_signed.mp Chowla.shift_chowla s hs

/-- Any pattern of signs at distinct shifts has the predicted natural density. -/
theorem patterns (s : Finset ℕ) (hs : s.Nonempty) (ε : ℕ → ℤ)
    (hε : ∀ h ∈ s, ε h = 1 ∨ ε h = -1) :
    Tendsto (fun N : ℕ =>
      (((Finset.range N).filter fun n => ∀ h ∈ s, liouville (n + 1 + h) = ε h).card : ℝ) /
        (N : ℝ)) atTop (𝓝 (((2 : ℝ) ^ s.card)⁻¹)) :=
  Chowla.shift_chowla.target_patterns s hs ε hε

/-- The sign-pattern density is unchanged when we prescribe a residue class
for the starting point. Shifts can be negative. The denominator counts the
starts in the chosen residue class, including the finitely many for which a
shifted argument is nonpositive. -/
theorem patternsInProgression (s : Finset ℤ) (ε : ℤ → ℤ)
    (hε : ∀ i ∈ s, ε i = 1 ∨ ε i = -1) (a d : ℤ) (hd : 0 < d) :
    Tendsto (fun x : ℝ =>
      let I := (Finset.Icc 1 ⌊x⌋₊).filter fun n : ℕ => (n : ℤ) ≡ a [ZMOD d]
      ((I.filter fun n : ℕ => ∀ i ∈ s, liouville ((n : ℤ) + i).toNat = ε i).card : ℝ) / I.card)
      atTop (𝓝 (((2 : ℝ) ^ s.card)⁻¹)) :=
  Chowla.shift_chowla.patterns_progression s ε hε a d hd

/-- The affine form, with a fixed periodic weight, optional odd Möbius powers in place
of Liouville factors and any number of additional positive even Möbius powers.
The `k` main forms have pairwise distinct rational roots. The extra `m` forms only need
positive slopes. Nonpositive arguments contribute zero by `Int.toNat` and the value
of the arithmetic functions at zero. -/
theorem affine {k m : ℕ} (hk : 0 < k) (a : Fin k → ℕ) (b : Fin k → ℤ)
    (ha : ∀ i, 0 < a i)
    (hab : ∀ i j, i ≠ j → (a i : ℤ) * b j ≠ (a j : ℤ) * b i)
    (s : Finset (Fin k)) (r : Fin k → ℕ) (hr : ∀ i ∈ s, Odd (r i))
    (a' : Fin m → ℕ) (b' : Fin m → ℤ) (ha' : ∀ j, 0 < a' j)
    (e : Fin m → ℕ) (he : ∀ j, Even (e j)) (hepos : ∀ j, 0 < e j)
    (c : ℕ → ℂ) (d : ℕ) (hd : 0 < d) (hc : Function.Periodic c d) :
    Tendsto (fun N : ℕ =>
      (∑ n ∈ Finset.range N, c (n + 1) *
        (∏ i, if i ∈ s then
          (moebius (((a i : ℤ) * (n + 1 : ℕ) + b i).toNat) : ℂ) ^ r i
        else (liouville (((a i : ℤ) * (n + 1 : ℕ) + b i).toNat) : ℂ)) *
        ∏ j, (moebius (((a' j : ℤ) * (n + 1 : ℕ) + b' j).toNat) : ℂ) ^ e j) /
      (N : ℂ)) atTop (𝓝 0) :=
  Chowla.shift_chowla.target_affine hk a b ha hab s r hr a' b' ha' e he hepos c d hd hc

/-- The paper's main theorem, including the optional Möbius powers, as an
ordinary little-o estimate over all real cutoffs. -/
theorem affineRealCutoff {k m : ℕ} (hk : 0 < k)
    (a : Fin k → ℕ) (b : Fin k → ℤ) (ha : ∀ i, 0 < a i)
    (hab : ∀ i j, i ≠ j → (a i : ℤ) * b j ≠ (a j : ℤ) * b i)
    (s : Finset (Fin k)) (r : Fin k → ℕ) (hr : ∀ i ∈ s, Odd (r i))
    (a' : Fin m → ℕ) (b' : Fin m → ℤ) (ha' : ∀ j, 0 < a' j)
    (e : Fin m → ℕ) (he : ∀ j, Even (e j)) (hepos : ∀ j, 0 < e j)
    (c : ℤ → ℂ) (d : ℤ) (hd : 0 < d) (hc : Function.Periodic c d) :
    (fun x : ℝ =>
      ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, c n *
        (∏ i, if i ∈ s then
          (moebius (((a i : ℤ) * n + b i).toNat) : ℂ) ^ r i
        else (liouville (((a i : ℤ) * n + b i).toNat) : ℂ)) *
        ∏ j, (moebius (((a' j : ℤ) * n + b' j).toNat) : ℂ) ^ e j) =o[atTop]
      (fun x : ℝ => (x : ℂ)) :=
  Chowla.shift_chowla.real_affine hk a b ha hab s r hr a' b' ha' e he hepos c d hd hc

/-! ## Appendix. Local uniformity -/

/-- In the integer formulation, the threshold for `X` can depend on `H`.
The equivalence itself uses no estimate for Dirichlet L-functions. -/
theorem localCriterion :
    (∀ S : Finset ℕ, S.Nonempty →
      Tendsto (fun N : ℕ =>
        (∑ n ∈ Finset.range N, ∏ h ∈ S, (liouville (n + 1 + h) : ℝ)) / (N : ℝ))
        atTop (𝓝 0)) ↔
    (∀ s : ℕ, 2 ≤ s → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ H : ℕ in atTop, ∀ᶠ X : ℕ in atTop,
        (∑ n ∈ Finset.Ico X (2 * X), intervalNorm s H n) / (X : ℝ) < ε) :=
  Chowla.shiftChowla_iff_localUniformity.trans Chowla.intervalLocal_iff.symm

/-- Theorem 2(i) ⇔ (ii). The shifts are integers. The starting scale `x` is real,
so the integer starts in `[x, 2x)` run from `⌈x⌉₊` up to but excluding `⌈2 * x⌉₊`. -/
theorem localCriterionReal :
    (∀ S : Finset ℤ, S.Nonempty →
      Tendsto (fun N : ℕ =>
        (∑ n ∈ Finset.range N, ∏ h ∈ S,
          (liouville (((n + 1 : ℕ) : ℤ) + h).toNat : ℝ)) / (N : ℝ))
        atTop (𝓝 0)) ↔
    (∀ s : ℕ, 2 ≤ s → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ H : ℕ in atTop, ∀ᶠ x : ℝ in atTop,
        (∑ n ∈ Finset.Ico ⌈x⌉₊ ⌈2 * x⌉₊, intervalNorm s H n) / x < ε) :=
  Chowla.shiftChowla_iff_signed.symm.trans
    (Chowla.shiftChowla_iff_localUniformity.trans Chowla.realIntervalLocal_iff.symm)

/-- Local uniformity at every growing length. The starts run through
the integers X ≤ n < 2X and the length H(X) may vary arbitrarily subject
to H(X) tending to infinity and eventually being at most X. -/
theorem localUniformity (s : ℕ) (hs : 2 ≤ s)
    (H : ℕ → ℕ) (hg : Tendsto H atTop atTop) (hle : ∀ᶠ X in atTop, H X ≤ X) :
    Tendsto (fun X : ℕ =>
      (∑ n ∈ Finset.Ico X (2 * X), intervalNorm s (H X) n) / (X : ℝ))
      atTop (𝓝 0) :=
  Chowla.all_lengths.interval s hs H hg hle

/-- The first assertion of Theorem A.1. The average is divided by the real scale
`x`, and the integer length `H x` may vary with the scale. -/
theorem localUniformityReal (s : ℕ) (hs : 2 ≤ s)
    (H : ℝ → ℕ) (hg : Tendsto H atTop atTop)
    (hle : ∀ᶠ x in atTop, (H x : ℝ) ≤ x) :
    Tendsto (fun x : ℝ =>
      (∑ n ∈ Finset.Ico ⌈x⌉₊ ⌈2 * x⌉₊, intervalNorm s (H x) n) / x)
      atTop (𝓝 0) :=
  Chowla.all_lengths.interval_real s hs H hg hle

end OrdinaryChowla
