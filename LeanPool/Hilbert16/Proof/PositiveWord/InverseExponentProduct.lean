/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.PositiveWord
public import LeanPool.Hilbert16.Proof.PositiveWord.AppendLegality
public import LeanPool.Hilbert16.Proof.PositiveWord.EvalAppend
public import LeanPool.Hilbert16.Proof.PositiveWord.ExponentAppend
public import LeanPool.Hilbert16.Proof.PositiveWord.LegalDomain
public import LeanPool.Hilbert16.Proof.PositiveWord.PowerAsymptotic
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Interval.Set.OrdConnected
public import Mathlib.Topology.Compactness.Compact

/-!
# Exponent products of represented local inverse words

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §1.1, lines 53–78,
and §3.3, lines 330 and 378–379. DAG node: `C09_InverseExponentProduct`.

The source checks reciprocal exponent products for its atomic blocks, then uses
stored short inverse words in the family invariant. This theorem supplies the
representation-level justification for those inverse products. Its analytic
continuation and leading-power proof expands a step omitted by the manuscript.

The words are the actual supplied lists. No new inverse representation is chosen.
The domain is expressed using the existing `LegalOn` predicate, so every prefix,
including the input and final output, must be positive.
-/

@[expose] public section

namespace Hilbert16.PositiveWord

/-- Local inverse words have reciprocal exponent products, and their inverse
identity extends throughout the positive legal domain of the round trip.

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §1.1, lines 61–78,
and §3.3, lines 330 and 378–379; the word definition is in §1.1, lines 53–58.
This is DAG node `C09_InverseExponentProduct`. The proof details below are the
agent-written justification of the source's implicit inverse-product accounting.

`O` is a nonempty positive open interval, expressed by `Nonempty`, `IsOpen` and
`Set.OrdConnected`. No boundedness is imposed. `U` acts first, then `V`, so the
round-trip list is `U ++ V`. The local let `D` is its entire positive legal domain.
The left inverse identity extends to `D`; the right inverse identity is on the
natural image `U.eval '' D`. These sets are not assumed equal. The compact-set
clause includes every compact interval mentioned in the source and also follows
for arbitrary compact subsets, by taking the same open domain `D`.

Proof, following the nine steps of the DAG node:

1. Put `W = U ++ V`. By `LegalOn.append`, the hypotheses `hU` and `hV` imply
   `W.LegalOn O`; `eval_append` identifies `W.eval x` with `V.eval (U.eval x)`.
   Thus `O` is contained in `D`, and `hInv` says `W.eval x = x` for every `x` in
   `O`. Legality on the maximal domain `D` follows directly from its definition:
   each point satisfies every prefix inequality. In particular `D` is positive.

2. Apply `C09_WordLegalDomain` to the actual list `W`. It gives an open,
   nonempty, preconnected legal domain `D`, real analyticity on full neighborhoods
   of its points, and a positive `R` such that `(R, infinity)` is contained in `D`.
   The child's tail argument is independent of any inverse equation: every
   prefix tends to infinity because its coefficient and exponent are positive.
   Intersecting finitely many eventual positivity conditions supplies the tail.
   Its upper-set argument supplies connectedness, even with negative translations.

3. Choose `z0` in `O`. Since `O` is open, equality on `O` is equality in a full
   neighborhood of `z0`. Both `W.eval` and the identity function are real analytic
   on neighborhoods of `D`, and `z0` belongs to `D`. Apply the existing Mathlib
   leaf `M_C07_AnalyticIdentity`, namely
   `AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq`, to conclude `W.eval = id`
   on all of `D`. Therefore this equality also holds eventually at infinity.
   Equality at just one point would not meet the analytic theorem's hypothesis.

4. Let `p = W.exponentProduct`. `C09_WordPowerAsymptotic` gives `p > 0` and
   `A > 0` with `W.eval x / x^p` tending to `A` as `x` tends to infinity. The
   eventual identity from step 3 transfers that limit to `x / x^p`. The child's
   induction starts with coefficient and exponent one for the empty word. On
   appending the atom `a + c*x^nu`, it sends `(A,p)` to `(c*A^nu,p*nu)`; the
   normalized additive constant tends to zero. Thus it uses the given list.

5. For positive `x`, `Real.rpow_add` gives `x^(1-p) * x^p = x`. The factor
   `x^p` is positive by `Real.rpow_pos_of_pos`, so division gives
   `x / x^p = x^(1-p)`. Consequently `h(x) = x^(1-p)` has finite positive limit
   `A`. All power rewrites are made only on a positive tail.

6. If `p < 1`, the positive-power limit `tendsto_rpow_atTop` implies
   `h(x)` tends to infinity. Its finite limit implies eventually
   `abs (h(x) - A) < 1`, and hence `h(x) < A + 1`. Divergence implies eventually
   `h(x) > A + 1`. A common sufficiently large real input contradicts these
   inequalities. Therefore `1 <= p`.

7. If `p > 1`, write `1-p = -(p-1)` and use `tendsto_rpow_neg_atTop` to obtain
   `h(x)` tending to zero. Its limit `A > 0` implies eventually
   `abs (h(x) - A) < A/3`, hence `h(x) > 2*A/3`. Its zero limit implies
   eventually `abs (h(x)) < A/3`, hence `h(x) < A/3`. A common sufficiently large
   input is again impossible. Therefore `p <= 1`; together with step 6, `p = 1`.
   Both power-limit declarations are at top level, without a `Real.` qualifier.

8. By `exponentProduct_append`, `1 = p = U.exponentProduct * V.exponentProduct`.
   Commutativity gives the requested reversed order. The product of the positive
   exponents of `U` is positive, including empty product one; it is therefore
   nonzero. Multiply by its inverse and cancel to get the reciprocal formula.
   Neither supplied word has been replaced, so all representation lengths remain
   available unchanged to the compiler and terminal-closure arguments.

9. The identity from step 3 gives `V.eval (U.eval x) = x` throughout `D`.
   For `y = U.eval x` with `x` in `D`, it implies `V.eval y = x` in `D` and
   `U.eval (V.eval y) = y`. This proves both `MapsTo` and the reverse identity
   on `U.eval '' D`. Every prefix of `V` at `y` is a suffix prefix of `U ++ V`
   at `x`; after `V` returns to `x`, every prefix of `U` is positive. Thus
   `V ++ U` is legal on that image. For a compact `K` contained in `D`, take
   `N = D`: it is open, contains `K`, is legal and carries the left inverse
   identity. This actually uses only `K`'s inclusion, so covers empty compact
   sets and singleton or nondegenerate compact intervals alike. No identity is
   extended across a boundary where an intermediate prefix ceases to be positive.

An empty `O` would make the local assumptions vacuous and is excluded. A singleton
`O` is excluded by nonempty openness; the stored inverse counterexample at `x = 1`
therefore cannot satisfy these hypotheses. Empty words and arbitrary positive real
exponents are allowed. No extra global inverse, product-one or self-map hypothesis
is used. The only placeholder is `Hilbert16.PositiveWord.inverse_exponent_product`.
-/
theorem inverse_exponent_product (U V : PositiveWord) (O : Set ℝ)
    (hO_nonempty : O.Nonempty) (hO_open : IsOpen O) (_hO_interval : Set.OrdConnected O)
    (_hO_pos : O ⊆ Set.Ioi 0) (hU : U.LegalOn O) (hV : V.LegalOn (U.eval '' O))
    (hInv : Set.EqOn (fun x ↦ V.eval (U.eval x)) id O) :
    let D : Set ℝ := {x | (U ++ V).LegalOn {x}}
    V.exponentProduct * U.exponentProduct = 1 ∧
    V.exponentProduct = (U.exponentProduct)⁻¹ ∧
    IsOpen D ∧ D ⊆ Set.Ioi 0 ∧ (U ++ V).LegalOn D ∧
    Set.EqOn (fun x ↦ V.eval (U.eval x)) id D ∧
    Set.MapsTo V.eval (U.eval '' D) D ∧
    (V ++ U).LegalOn (U.eval '' D) ∧
    Set.EqOn (fun y ↦ U.eval (V.eval y)) id (U.eval '' D) ∧
    (∀ K : Set ℝ, IsCompact K → K ⊆ D →
      ∃ N : Set ℝ, IsOpen N ∧ K ⊆ N ∧ N ⊆ D ∧ (U ++ V).LegalOn N ∧
        Set.EqOn (fun x ↦ V.eval (U.eval x)) id N) := by
  let D : Set ℝ := {x | (U ++ V).LegalOn {x}}
  obtain ⟨_, hDopen, _, hDpos, _, hDconn, hDlegal, ⟨R, _, hRD⟩, hDana, _, _⟩ :=
    word_legal_domain (U ++ V)
  have hOD : O ⊆ D := by
    intro x hx y hy k hk
    have hyx := Set.mem_singleton_iff.mp hy
    subst y
    exact (hU.append hV) x hx k hk
  obtain ⟨z, hz⟩ := hO_nonempty
  have hId : Set.EqOn (U ++ V).eval id D := by
    apply hDana.eqOn_of_preconnected_of_eventuallyEq
      (fun _ _ ↦ analyticAt_id) hDconn (hOD hz)
    filter_upwards [hO_open.mem_nhds hz] with x hx
    simpa only [eval_append] using hInv hx
  have hInvD : Set.EqOn (fun x ↦ V.eval (U.eval x)) id D := by
    intro x hx
    simpa only [eval_append] using hId hx
  obtain ⟨_, A, hApos, hAlim⟩ := word_power_asymptotic (U ++ V)
  have hpowlim : Filter.Tendsto
      (fun x : ℝ ↦ x ^ (1 - (U ++ V).exponentProduct))
      Filter.atTop (nhds A) := by
    apply hAlim.congr'
    filter_upwards [Filter.eventually_gt_atTop R, Filter.eventually_gt_atTop (0 : ℝ)]
      with x hx hxpos
    rw [hId (hRD hx)]
    simp only [Real.rpow_eq_pow]
    apply (div_eq_iff (ne_of_gt (Real.rpow_pos_of_pos hxpos _))).2
    rw [← Real.rpow_add hxpos, sub_add_cancel, Real.rpow_one]
    rfl
  have hprod : (U ++ V).exponentProduct = 1 := by
    rcases lt_trichotomy (U ++ V).exponentProduct 1 with hlt | heq | hgt
    · have hinfty := tendsto_rpow_atTop (sub_pos.mpr hlt)
      have hlarge := hinfty.eventually (Filter.eventually_gt_atTop (A + 1))
      have hsmall := hpowlim.eventually (Iio_mem_nhds (lt_add_one A))
      obtain ⟨x, hxlarge, hxsmall⟩ := (hlarge.and hsmall).exists
      exact False.elim (lt_asymm hxlarge hxsmall)
    · exact heq
    · have hzero : Filter.Tendsto
          (fun x : ℝ ↦ x ^ (1 - (U ++ V).exponentProduct))
          Filter.atTop (nhds 0) := by
        simpa only [neg_sub] using tendsto_rpow_neg_atTop (sub_pos.mpr hgt)
      exact False.elim (ne_of_gt hApos (tendsto_nhds_unique hpowlim hzero))
  have hVU : V.exponentProduct * U.exponentProduct = 1 := by
    simpa only [exponentProduct_append, mul_comm] using hprod
  have hUpos := (word_power_asymptotic U).1
  have hrecip : V.exponentProduct = (U.exponentProduct)⁻¹ := by
    simpa only [one_div] using
      ((eq_div_iff (ne_of_gt hUpos)).2 hVU : V.exponentProduct = 1 / U.exponentProduct)
  have hUD : U.LegalOn D := by
    intro x hx k hk
    have hk' : k ≤ (U ++ V).length := le_trans hk (by simp)
    simpa only [prefixEval, List.take_append_of_le_length hk] using hDlegal x hx k hk'
  have hVD : V.LegalOn (U.eval '' D) := by
    rintro _ ⟨x, hx, rfl⟩ k hk
    have hk' : U.length + k ≤ (U ++ V).length := by simpa using hk
    have htake : (U ++ V).take (U.length + k) = U ++ V.take k := by
      rw [List.take_append, List.take_of_length_le (Nat.le_add_right _ _)]
      simp
    simpa only [prefixEval, htake, eval_append] using hDlegal x hx (U.length + k) hk'
  have hmaps : Set.MapsTo V.eval (U.eval '' D) D := by
    rintro _ ⟨x, hx, rfl⟩
    simpa only [hInvD hx, id_eq] using hx
  have hreverse : (V ++ U).LegalOn (U.eval '' D) := by
    apply hVD.append
    intro x hx
    obtain ⟨y, hy, rfl⟩ := hx
    exact hUD _ (hmaps hy)
  refine ⟨hVU, hrecip, hDopen, hDpos, hDlegal, hInvD, hmaps, hreverse, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact congrArg U.eval (hInvD hx)
  · intro K _ hKD
    exact ⟨D, hDopen, hKD, Set.Subset.rfl, hDlegal, hInvD⟩

end Hilbert16.PositiveWord
