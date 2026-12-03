/-
Copyright (c) 2026 Brian Sanders. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brian Sanders
-/
module

public import LeanPool.CGMS.Main.Numerics
import LeanPool.CGMS.Ramsey.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Paulson's `From_11_1` and the calculus of the bounding functions

This file proves Paulson's `From_11_1`, an Isabelle variant of the paper's Theorem 11.1.
It yields `log₂ (RN k k) / k ≤ ffGGSup μ η` for `0 < μ ≤ 2/5` with the inner supremum
of the `ffGG` envelope over `0 ≤ y ≤ 3/4`. The proof first builds a `Book`
from a colouring with no monochromatic `k`-clique (`from_11_1_setup`), then bounds the number of
density-boost steps (`from_11_1_s_le_34`), and combines these with the bounds `from_11_1_DD` and
`from_11_1_le_bigG` into `from_11_1_body`. The theorem `logb_ramseyNumber_div_le_ffGGSup` removes
the assumption that the red
density is at least `1/2` by symmetry between the two colours.

The second half of the file is the calculus needed for the "monster calculation" of the paper's
appendix A: continuity and derivatives of `binEntropyTwo`, `f1`, `f2`, the fact that `ff` is
antitone on
`[1/2, 1]`, the reparametrisation `xOf`/`yOf` and its derivatives, the inequality `appendixA3`, and
the
concavity of `y ↦ gg (xOf y) y`, which is used in `CGMS/Main/Theorem.lean` to prove the remaining
numerical inequalities `appendixA2` and `appendixA4`.

This file translates part of the Isabelle theory `The_Proof.thy` (lines 285–838) from L. C.
Paulson's AFP entry *An Exponential Improvement for Diagonal Ramsey*.

## Main declarations

* `CGMS.logb_ramseyNumber_div_le_ffGGSup`: Paulson's `From_11_1`,
  `log₂ (RN k k) / k ≤ ffGGSup μ η`.
* `CGMS.from_11_1_body`: the same conclusion for a given colouring with red density at least `1/2`.
* `CGMS.from_11_1_setup`: the construction of a `Book` from such a colouring.
* `CGMS.Book.from_11_1_s_le_34`: the number of density-boost steps is at most `3k/4`.
* `CGMS.antimono_on_ff`: `ff` is antitone on `[1/2, 1]`.
* `CGMS.hasDerivAt_f1`, `CGMS.hasDerivAt_f2`: the derivatives of `f1` and `f2` in their first
  argument.
* `CGMS.xOf`, `CGMS.yOf`: the affine reparametrisation linking `gg` to `f1` and `f2`.
* `CGMS.appendixA3`: `f1 (xOf y) y ≤ 2 - 1/2 ^ 11` for `y ∈ [0, 0.341]`.
* `CGMS.concaveOn_gg_xOf`: `y ↦ gg (xOf y) y` is concave on `[0, 3/4]`.

## References

* [M. Campos, S. Griffiths, R. Morris and J. Sahasrabudhe, *An exponential improvement for
  diagonal Ramsey*](https://doi.org/10.4007/annals.2026.203.3.4)
* [L. C. Paulson, *An Exponential Improvement for Diagonal Ramsey*, Archive of Formal Proofs,
  2024](https://isa-afp.org/entries/Diagonal_Ramsey.html)
-/

public section

/-!
### The `to_Book` setup of `From_11_1_Body`

Lean counterpart of `The_Proof.thy` lines 304–318, inside the proof of `From_11_1_Body`: it builds
a `Book` via `NoCliques.toBook` and converts its existential outputs into the exact hypotheses that
`from_11_1_DD` and `from_11_1_le_bigG` need (`B.n / 2 ≤ B.Y0.card`, `B.n / 2 ≤ B.X0.card` and
`1 / 2 ≤ B.p0`, with the appropriate casts between `ℕ` and `ℝ`).
-/

section TheProofFromEleven1Setup

namespace CGMS

/-- **`From_11_1_Body`'s `to_Book` setup**: builds a `Book` from a
`NoCliques` bundle whose red density is `≥1/2` and whose basis meets
`p0Min≤1/2`, with `l=k`. Lean counterpart of `The_Proof.thy` lines
304–318. -/
private theorem from_11_1_setup (P : NoCliques) (basis : BookBasis) (μ : ℝ) (hμ0 : 0 < μ) (hμ1 : μ
    < 1)
    (hlk : P.l = P.k) (hp0min12 : basis.p0Min ≤ 1 / 2) (hRed : 1 / 2 ≤ graphDensity P.Red) :
    ∃ B : Book, B.toNoCliques = P ∧ B.basis = basis ∧ B.μ = μ ∧ B.l = B.k ∧
      B.n / 2 ≤ B.Y0.card ∧ B.n / 2 ≤ B.X0.card ∧ 1 / 2 ≤ B.p0 := by
  have hgd : basis.p0Min ≤ graphDensity P.Red := le_trans hp0min12 hRed
  obtain ⟨B, hBP, hBbasis, hBμ, hPl2, hX0cardR, hY0cardeq, hX0eq, hgdle⟩ :=
    NoCliques.toBook P basis μ hμ0 hμ1 hgd
  have hBk : B.k = P.k := by rw [hBP]
  have hBl : B.l = P.l := by rw [hBP]
  have hBn : B.n = P.n := by rw [hBP]
  have hn2eq : B.n / 2 = P.n / 2 := by rw [hBn]
  refine ⟨B, hBP, hBbasis, hBμ, by rw [hBl, hBk, hlk], ?_, ?_, ?_⟩
  · rw [hn2eq, hY0cardeq]
  · rw [hn2eq]
    have h1 : ((P.n / 2 : ℕ) : ℝ) ≤ (P.n : ℝ) / 2 := Nat.cast_div_le
    have h2 : ((P.n / 2 : ℕ) : ℝ) ≤ (B.X0.card : ℝ) := le_trans h1 hX0cardR
    exact_mod_cast h2
  · unfold Book.p0
    linarith [hRed, hgdle]

end CGMS

end TheProofFromEleven1Setup

/-!
### The bound `y ≤ 3/4` in `From_11_1_Body`

Lean counterpart of `The_Proof.thy` lines 355–380, inside the proof of `From_11_1_Body` (in a
`Book` context with `l = k`): `card (Step_class {dboost_step}) ≤ (3/4) * k`, that is,
`y := s / k ≤ 3/4`. It chains `card_dboostSteps_le` with `bigbeta_le` and the hypothesis
`(2 / (1 - μ)) * k ^ (-1/20) ≤ η'` (Isabelle's `powr_le`, part of the `Big_From_11_1` bundle, which
is taken as an explicit hypothesis rather than derived from an `∀^∞` statement, in line with the
unbundled `Big...` predicates used throughout the library).
-/

section TheProofFromEleven1YLe34

namespace CGMS

namespace Book

variable (B : Book)

/-- **`From_11_1_Body`'s `y ≤ 3/4` bound**: `card(Step_class
{dboost_step}) ≤ (3/4)·k`. Lean counterpart of `The_Proof.thy` lines
355–380. -/
theorem from_11_1_s_le_34
    (bigX75 : BigX75 B.μ B.l) (big53 : BigRed53 B.μ B.l) (ineq85 : Inequality85 B.k)
    (hbig41 : BigBlue41 B.μ B.l) (bigzz81 : BigZZ81 B.μ B.l) (hub : BigHeightUpperBound B.k)
    (hk16 : 16 ≤ B.k) (big39 : Big39 B.k) (bigY65B : BigY65Bblue B.l)
    (big42a : Big42a B.k) (big42b : Big42b B.k) (hμle25 : B.μ ≤ 2 / 5) {η' : ℝ}
    (hpowrle : (2 / (1 - B.μ)) * (B.k : ℝ) ^ ((-1 : ℝ) / 20) ≤ η') (hη'le : η' ≤ 1 / 12) :
    (B.stepClass_dboostStep_finite.toFinset.card : ℝ) ≤ 3 / 4 * B.k := by
  have hμ0 := B.mu_pos
  have hμ1 := B.mu_lt_one
  have hk : (0 : ℝ) < B.k := by exact_mod_cast B.k_pos
  have htk : (B.redSteps B.haltedPoint).card < B.k := by
    have h := B.red_step_limit
    rwa [B.stepClass_redStep_eq, Set.ncard_coe_finset] at h
  have htkR : ((B.redSteps B.haltedPoint).card : ℝ) < B.k := by exact_mod_cast htk
  have hzz := B.card_dboostSteps_le bigX75 big53 ineq85 hbig41 bigzz81 hub hk16 big39 bigY65B
      big42a big42b
  have hbb := B.bigbeta_le big53
  have hbb1 := B.bigbeta_less1 big53
  -- `bigbeta / (1 - bigbeta) ≤ μ / (1 - μ) ≤ 2 / 3`
  have hratio : B.bigbeta / (1 - B.bigbeta) ≤ B.μ / (1 - B.μ) := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  have hμ23 : B.μ / (1 - B.μ) ≤ 2 / 3 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  have hpow : (2 / (1 - B.μ)) * (B.k : ℝ) ^ ((19 : ℝ) / 20) ≤ η' * B.k :=
    calc _ = (2 / (1 - B.μ)) * (B.k : ℝ) ^ ((-1 : ℝ) / 20) * B.k := by
          rw [mul_assoc, ← Real.rpow_add_one hk.ne']; norm_num
      _ ≤ _ := by gcongr
  have hc : (0 : ℝ) ≤ (B.redSteps B.haltedPoint).card := Nat.cast_nonneg _
  linarith [mul_le_mul_of_nonneg_right hratio hc, mul_le_mul_of_nonneg_right hμ23 hc,
    mul_le_mul_of_nonneg_right hη'le hk.le]

end Book

end CGMS

end TheProofFromEleven1YLe34

/-!
### `From_11_1_Body`, the top-level assembly

Lean counterpart of `The_Proof.thy` lines 285–486: the full `From_11_1_Body` lemma. It assembles
`from_11_1_setup`, `from_11_1_DD`, `from_11_1_le_bigG`, `from_11_1_s_le_34` and
`from_11_1_body_core`,
and closes with a `Real.logb_le_logb_of_le` step (using `ge_RN`) to reach the target
`log₂ (RN k k) / k ≤ ffGGSup μ η`.
-/

section TheProofFromEleven1Body

namespace CGMS

open SimpleGraph

/-- **The size conditions of Paulson's `From_11_1`.** Each field gives a numerical hypothesis
used by `logb_ramseyNumber_div_le_ffGGSup` to bound `logb 2 R(k, k) / k`.
For `μ = 2/5` and `η' = 1/2^19`, `CGMS.eventually_sizeConditions` proves these hypotheses for
all sufficiently large `k`. -/
structure SizeConditions (basis : BookBasis) (μ η' : ℝ) (k : ℕ) : Prop where
  hp0min12 : basis.p0Min ≤ 1 / 2
  bigX71 : BigX71 μ k
  big53 : BigRed53 μ k
  big41 : BigBlue41 μ k
  bigY65B : BigY65Bblue k
  hk16 : 16 ≤ k
  big1 : (1 + eps k) ^ 2 * eps k ^ ((1 : ℝ) / 2) ≤ 1
  big2 : (1 + eps k) ^ (2 * eps k ^ ((-1 : ℝ) / 2)) ≤ 2
  big13 : eps k ^ ((1 : ℝ) / 2) ≤ 1 / 3
  hp0Min613 : 2 * eps k ^ ((1 : ℝ) / 2) < basis.p0Min
  hεk : 1 / (k : ℝ) < 1 / 2 - 3 * eps k
  hbigμ : 1 ≤ μ ^ 2 * (k : ℝ)
  hbig_le1 : (2 / (1 - μ)) * (k : ℝ) ^ ((-1 : ℝ) / 40) < 1
  bigX75 : BigX75 μ k
  ineq85 : Inequality85 k
  bigzz81 : BigZZ81 μ k
  hub : BigHeightUpperBound k
  big39 : Big39 k
  big42a : Big42a k
  big42b : Big42b k
  ineq86 : Inequality86 μ k
  hpowrle : (2 / (1 - μ)) * (k : ℝ) ^ ((-1 : ℝ) / 20) ≤ η'
  hok111_le : okFun111 basis μ k / k ≤ η'
  hxsmall : ∀ t : ℕ, t < k → (3 / 4 ≤ (t : ℝ) / k → (t : ℝ) / k < 0.99 →
    okFun101 basis (((k - t : ℕ) : ℝ) / ((k : ℝ) + ((k - t : ℕ) : ℝ))) k = 3)
  hok10_1_le : 3 / ((k : ℝ) * Real.log 2) ≤ η'

/-- **`From_11_1_Body`**. Lean counterpart of `The_Proof.thy` lines
285–486. -/
private theorem from_11_1_body (P : NoCliques) (basis : BookBasis) (μ η η' : ℝ)
    (hμ0 : 0 < μ) (hμle25 : μ ≤ 2 / 5)
    (hη0 : 0 < η) (hηle : η ≤ 1 / 12) (hη'eq : η' = η / 2)
    (hlk : P.l = P.k) (hRed : 1 / 2 ≤ graphDensity P.Red)
    (ge_RN : ramseyNumber ![P.k, P.k] ≤ P.n + 1) (hsize : SizeConditions basis μ η' P.k) :
    Real.logb 2 (ramseyNumber ![P.k, P.k] : ℝ) / P.k ≤ ffGGSup μ η := by
  have ⟨hp0min12, bigX71, big53, big41, bigY65B, hk16, big1, big2, big13, hp0Min613, hεk, hbigμ,
    hbig_le1, bigX75, ineq85, bigzz81, hub, big39, big42a, big42b, ineq86, hpowrle, hok111_le,
    hxsmall, hok10_1_le⟩ := hsize
  obtain ⟨B, hBP, hBbasis, hBμ, hBlk, hY0card, hX0card, hp0half⟩ :=
    from_11_1_setup P basis μ hμ0 (by linarith [hμle25, hμ0]) hlk hp0min12 hRed
  have hBk : B.k = P.k := by rw [hBP]
  have hBl : B.l = P.l := by rw [hBP]
  have hBμ' : B.basis.p0Min = basis.p0Min := by rw [hBbasis]
  have hlk' : B.l = B.k := hBlk
  have hkpos : 0 < B.k := B.k_pos
  have hεbound : 1 / (B.k : ℝ) < B.p0 - 3 * eps B.k := by
    rw [hBk]; linarith [hεk, hp0half]
  have hDD := B.from_11_1_DD hlk' (by rw [hBl, hlk, hBμ]; exact big53)
    (by rw [hBl, hlk, hBμ]; exact big41) (by rw [hBl, hlk]; exact bigY65B) (by rw [hBk]; exact hk16)
    (by rw [hBk]; exact big1) (by rw [hBk]; exact big2) (by rw [hBk]; exact big13)
    (by rw [hBμ', hBk]; exact hp0Min613) hY0card hp0half
  have hleGG := B.from_11_1_le_bigG hlk' (by rw [hBk, hBμ]; exact bigX71)
    (by rw [hBl, hlk, hBμ]; exact big53) (by rw [hBl, hlk, hBμ]; exact big41)
    (by rw [hBl, hlk]; exact bigY65B) (by rw [hBk]; exact hk16) (by rw [hBk]; exact big1)
    (by rw [hBk]; exact big2) hX0card hεbound (by rw [hBk, hBμ]; exact hbigμ)
    (by rw [hBk, hBμ]; exact hbig_le1) (by rw [hBl, hlk, hBμ]; exact bigX75)
    (by rw [hBk]; exact ineq85) (by rw [hBl, hlk, hBμ]; exact bigzz81) (by rw [hBk]; exact hub)
    (by rw [hBk]; exact big39) (by rw [hBk]; exact big42a) (by rw [hBk]; exact big42b)
    (by rw [hBk, hBμ]; exact ineq86)
  have hs34 := B.from_11_1_s_le_34 (η' := η') (by rw [hBl, hlk, hBμ]; exact bigX75)
    (by rw [hBl, hlk, hBμ]; exact big53) (by rw [hBk]; exact ineq85)
    (by rw [hBl, hlk, hBμ]; exact big41) (by rw [hBl, hlk, hBμ]; exact bigzz81)
    (by rw [hBk]; exact hub) (by rw [hBk]; exact hk16) (by rw [hBk]; exact big39)
    (by rw [hBl, hlk]; exact bigY65B) (by rw [hBk]; exact big42a) (by rw [hBk]; exact big42b)
    (by rw [hBμ]; exact hμle25) (by rw [hBk, hBμ]; exact hpowrle)
    (by linarith [hηle, hη'eq])
  have htk : (B.redSteps B.haltedPoint).card < B.k := by
    have h := B.red_step_limit
    rwa [B.stepClass_redStep_eq, Set.ncard_coe_finset] at h
  have htkP : (B.redSteps B.haltedPoint).card < P.k := by rw [← hBk]; exact htk
  have hxsmall' : 3 / 4 ≤ ((B.redSteps B.haltedPoint).card : ℝ) / B.k →
      ((B.redSteps B.haltedPoint).card : ℝ) / B.k < 0.99 →
      okFun101 basis
        (((B.k - (B.redSteps B.haltedPoint).card : ℕ) : ℝ) /
          ((B.k : ℝ) + ((B.k - (B.redSteps B.haltedPoint).card : ℕ) : ℝ))) B.k = 3 := by
    rw [hBk]
    exact hxsmall (B.redSteps B.haltedPoint).card htkP
  have hok111_le' : okFun111 basis B.μ B.k / B.k ≤ η' := by rw [hBk, hBμ]; exact hok111_le
  have hok10_1_le' : 3 / ((B.k : ℝ) * Real.log 2) ≤ η' := by rw [hBk]; exact hok10_1_le
  rw [hBbasis] at hDD hleGG
  have hcore := from_11_1_body_core (k := B.k) (t := (B.redSteps B.haltedPoint).card)
    (s := B.stepClass_dboostStep_finite.toFinset.card) (μ := B.μ) (η := η) (η' := η')
    (logn1 := Real.logb 2 ((B.n : ℝ) + 1)) basis hη0 hηle
    hη'eq hp0min12 hkpos htk hDD hleGG hs34 hok111_le' hxsmall' hok10_1_le'
  have hBn : B.n = P.n := by rw [hBP]
  rw [hBk, hBμ, hBn] at hcore
  have hPk : 0 < P.k := by omega
  have hRN : Real.logb 2 (ramseyNumber ![P.k, P.k] : ℝ) ≤ Real.logb 2 ((P.n : ℝ) + 1) :=
    Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast ramseyNumber_pos hPk hPk)
      (by exact_mod_cast ge_RN)
  have := div_le_div_of_nonneg_right hRN (by positivity : (0 : ℝ) ≤ P.k)
  linarith

end CGMS

end TheProofFromEleven1Body

/-!
### `From_11_1`, the top-level theorem

Lean counterpart of `The_Proof.thy` lines 493–558: `From_11_1`, the top-level theorem, which is
the goal of `From_11_1_Body`.
-/

section TheProofFromEleven1

namespace CGMS

open SimpleGraph

/-- **`From_11_1`**. Lean counterpart of `The_Proof.thy` lines
493–558. -/
theorem logb_ramseyNumber_div_le_ffGGSup (basis : BookBasis) (k : ℕ) (μ η η' : ℝ)
    (hμ0 : 0 < μ) (hμle25 : μ ≤ 2 / 5)
    (hη0 : 0 < η) (hηle : η ≤ 1 / 12) (hη'eq : η' = η / 2)
    (hsize : SizeConditions basis μ η' k) :
    Real.logb 2 (ramseyNumber ![k, k] : ℝ) / k ≤ ffGGSup μ η := by
  have ⟨hp0min12, bigX71, big53, big41, bigY65B, hk16, big1, big2, big13, hp0Min613, hεk, hbigμ,
    hbig_le1, bigX75, ineq85, bigzz81, hub, big39, big42a, big42b, ineq86, hpowrle, hok111_le,
    hxsmall, hok10_1_le⟩ := hsize
  have hkpos : 0 < k := by omega
  have hRNpos : 0 < ramseyNumber ![k, k] := ramseyNumber_pos hkpos hkpos
  set n : ℕ := ramseyNumber ![k, k] - 1 with hndef
  have hn_lt : n < ramseyNumber ![k, k] := by omega
  have hnotRP : ¬ RamseyProperty n k k := by
    rw [ramseyProperty_iff_ramseyNumber_le]; omega
  unfold RamseyProperty at hnotRP
  push Not at hnotRP
  obtain ⟨C, hnoRed', hnoBlue'⟩ := hnotRP
  have hnoRed : ¬ HasRedClique C k := fun ⟨s, hs⟩ => hnoRed' s hs
  have hnoBlue : ¬ HasBlueClique C k := fun ⟨s, hs⟩ => hnoBlue' s hs
  have hnP1 : n + 1 = ramseyNumber ![k, k] := by omega
  let P : NoCliques :=
    { V := Fin n, C := C, k := k, l := k, l_le_k := le_refl k,
      noRedClique := hnoRed, noBlueClique := hnoBlue }
  have hPk : P.k = k := rfl
  have hPl : P.l = k := rfl
  have hPn : P.n = n := Fintype.card_fin n
  have hlk : P.l = P.k := by rw [hPl, hPk]
  have hgeRN : ramseyNumber ![P.k, P.k] ≤ P.n + 1 := by rw [hPk, hPn, hnP1]
  have hn2 : 2 ≤ P.n := by
    have hkleRN : k ≤ ramseyNumber ![k, k] := le_ramseyNumber_of_two_le (by omega)
    rw [hPn]; omega
  have hdensum : graphDensity P.Red + graphDensity P.Blue = 1 := by
    have heq := graphDensity_congr P.blue_eq_compl_red
    have hcompl := graphDensity_add_graphDensity_compl P.Red hn2
    linarith [heq, hcompl]
  rcases le_total (1 / 2 : ℝ) (graphDensity P.Red) with hRedge | hRedlt
  · -- Red case: apply `from_11_1_body` to `P` directly.
    have hgoal := from_11_1_body P basis μ η η' hμ0 hμle25 hη0 hηle hη'eq hlk hRedge hgeRN
      (hPk ▸ hsize)
    rwa [hPk] at hgoal
  · -- Blue case: apply `from_11_1_body` to the swapped `NoCliques` instance.
    have hBluege : (1 / 2 : ℝ) ≤ graphDensity P.Blue := by linarith [hdensum, hRedlt]
    let P' : NoCliques :=
      { V := Fin n, C := swapColoring C, k := k, l := k, l_le_k := le_refl k,
        noRedClique := by rw [hasRedClique_swapColoring_iff]; exact hnoBlue,
        noBlueClique := by rw [hasBlueClique_swapColoring_iff]; exact hnoRed }
    have hP'k : P'.k = k := rfl
    have hP'l : P'.l = k := rfl
    have hP'n : P'.n = n := Fintype.card_fin n
    have hP'lk : P'.l = P'.k := by rw [hP'l, hP'k]
    have hP'geRN : ramseyNumber ![P'.k, P'.k] ≤ P'.n + 1 := by rw [hP'k, hP'n, hnP1]
    have hP'Red : P'.Red = P.Blue := colorGraph_swapColoring_red C
    have hP'Redge : (1 / 2 : ℝ) ≤ graphDensity P'.Red := by
      rw [graphDensity_congr hP'Red]; exact hBluege
    have hgoal := from_11_1_body P' basis μ η η' hμ0 hμle25 hη0 hηle hη'eq hP'lk hP'Redge
      hP'geRN (hP'k ▸ hsize)
    rwa [hP'k] at hgoal

end CGMS

end TheProofFromEleven1

/-!
### Continuity of `binEntropyTwo` and `f1`

Lean counterpart of `The_Proof.thy` lines 574–606 ("the monster calculation from appendix A"):
continuity of `x ↦ x·ln x` at `0` (Isabelle's `continuous_on_x_ln`, which needs a dedicated limit
argument there) and of `x ↦ f1 x y` on `(-∞, 1]` (`continuous_on_f1`), a prerequisite for
`antimono_on_ff`.
-/

section TheProofContinuousF1

namespace CGMS

/-- **`binEntropyTwo` is continuous everywhere.** Stronger than what Isabelle's
`continuous_on_x_ln` needs (that lemma is about `x·ln x` restricted to
`[0,∞)`) — via the `binEntropyTwo = binEntropy / log 2` bridge
(`binEntropyTwo_eq_binEntropy_div_log2`) and Mathlib's
`Real.binEntropy_continuous`. -/
theorem continuous_binEntropyTwo : Continuous binEntropyTwo := by
  have heq : binEntropyTwo = fun p => Real.binEntropy p / Real.log 2 := funext
      binEntropyTwo_eq_binEntropy_div_log2
  rw [heq]
  exact Real.binEntropy_continuous.div_const _

/-- **`continuous_on_f1`**: `x ↦ f1 x y` is continuous on `(-∞,1]`.
Lean counterpart of `The_Proof.thy` lines 590–606. -/
private theorem continuousOn_f1 (y : ℝ) : ContinuousOn (fun x => f1 x y) (Set.Iic (1 : ℝ)) := by
  have hne : ∀ x ∈ Set.Iic (1 : ℝ), (2 : ℝ) - x ≠ 0 := by
    intro x hx
    simp only [Set.mem_Iic] at hx
    linarith
  have hsub : ContinuousOn (fun x : ℝ => (2 : ℝ) - x) (Set.Iic (1 : ℝ)) :=
    continuousOn_const.sub continuousOn_id
  have hinv : ContinuousOn (fun x : ℝ => 1 / (2 - x)) (Set.Iic (1 : ℝ)) :=
    continuousOn_const.div hsub hne
  have hHcomp : ContinuousOn (fun x : ℝ => binEntropyTwo (1 / (2 - x))) (Set.Iic (1 : ℝ)) :=
    continuous_binEntropyTwo.comp_continuousOn hinv
  have hmul : ContinuousOn (fun x : ℝ => (2 - x) * binEntropyTwo (1 / (2 - x))) (Set.Iic (1 : ℝ)) :=
    hsub.mul hHcomp
  have hcont : ContinuousOn (fun x : ℝ => x + (y + (2 - x) * binEntropyTwo (1 / (2 - x)))) (Set.Iic
      (1 : ℝ)) :=
    continuousOn_id.add (continuousOn_const.add hmul)
  have heq : (fun x : ℝ => f1 x y) = fun x => x + (y + (2 - x) * binEntropyTwo (1 / (2 - x))) := by
    funext x; unfold f1; ring
  rw [heq]
  exact hcont

end CGMS

end TheProofContinuousF1

/-!
### The derivative `hasDerivAt_f1` of `f1`

Lean counterpart of `The_Proof.thy` lines 608–624 ("the monster calculation from appendix A"): the
derivative of `f1` in its first argument.
-/

section TheProofDf1

namespace CGMS

/-- Derivative of `binEntropyTwo` at `p`, given `p ≠ 0` and `p ≠ 1`, via the `binEntropyTwo =
binEntropy / log 2` bridge
and Mathlib's `Real.hasDerivAt_binEntropy`. -/
private theorem hasDerivAt_binEntropyTwo {p : ℝ} (hp0 : p ≠ 0) (hp1 : p ≠ 1) :
    HasDerivAt binEntropyTwo (Real.logb 2 (1 - p) - Real.logb 2 p) p := by
  have heq : binEntropyTwo = fun q => Real.binEntropy q / Real.log 2 := funext
      binEntropyTwo_eq_binEntropy_div_log2
  have hlogb : Real.logb 2 (1 - p) - Real.logb 2 p =
      (Real.log (1 - p) - Real.log p) / Real.log 2 := by
    unfold Real.logb; ring
  rw [heq, hlogb]
  exact (Real.hasDerivAt_binEntropy hp0 hp1).div_const _

/-- **`df1`**: `log₂(2·(1-x)/(2-x))`, the derivative of `f1 x y` in
`x`. Lean counterpart of Isabelle's `df1` (`The_Proof.thy` line 608). -/
@[expose] noncomputable def df1 (x : ℝ) : ℝ := Real.logb 2 (2 * ((1 - x) / (2 - x)))

/-- **`Df1`**: `x ↦ f1 x y` has derivative `df1 x` at `x`, given
`x < 1`. Lean counterpart of Isabelle's `Df1` (`The_Proof.thy` lines
610–624). -/
private theorem hasDerivAt_f1 {x : ℝ} (hx : x < 1) (y : ℝ) :
    HasDerivAt (fun x => f1 x y) (df1 x) x := by
  have h2mx_pos : (0 : ℝ) < 2 - x := by linarith
  have h2mx_ne : (2 : ℝ) - x ≠ 0 := h2mx_pos.ne'
  have h1mx_pos : (0 : ℝ) < 1 - x := by linarith
  set u : ℝ := 1 / (2 - x) with hu_def
  have hu_pos : 0 < u := by rw [hu_def]; positivity
  have hu_lt1 : u < 1 := by rw [hu_def, div_lt_one h2mx_pos]; linarith
  have hu_ne0 : u ≠ 0 := hu_pos.ne'
  have hu_ne1 : u ≠ 1 := hu_lt1.ne
  have h1mu : 1 - u = (1 - x) / (2 - x) := by rw [hu_def]; field_simp; ring
  -- derivative of `x ↦ 2 - x`.
  have hg : HasDerivAt (fun x : ℝ => (2 : ℝ) - x) (-1) x := by
    simpa using (hasDerivAt_id x).const_sub (2 : ℝ)
  -- derivative of `x ↦ 1/(2-x)`.
  have hu' : HasDerivAt (fun x : ℝ => 1 / ((2 : ℝ) - x)) (1 / (2 - x) ^ 2) x := by
    have hdiv := (hasDerivAt_const x (1 : ℝ)).fun_div hg h2mx_ne
    simpa using hdiv
  -- derivative of `binEntropyTwo` at `u`, composed with `hu'`.
  have hHcomp0 :=
      HasDerivAt.comp_of_eq (hh₂ := hasDerivAt_binEntropyTwo hu_ne0 hu_ne1) (hh := hu') (hy :=
          hu_def)
  have hHcomp : HasDerivAt (fun x : ℝ => binEntropyTwo (1 / (2 - x)))
      ((Real.logb 2 (1 - u) - Real.logb 2 u) * (1 / (2 - x) ^ 2)) x := hHcomp0
  -- product rule for `(2-x)·binEntropyTwo(1/(2-x))`.
  have hmul : HasDerivAt (fun x : ℝ => (2 - x) * binEntropyTwo (1 / (2 - x)))
      ((-1) * binEntropyTwo u + (2 - x) * ((Real.logb 2 (1 - u) - Real.logb 2 u) * (1 / (2 - x) ^
          2))) x :=
    hg.mul hHcomp
  -- combine with `x + y`.
  have hidy : HasDerivAt (fun x : ℝ => x + y) 1 x := (hasDerivAt_id x).add_const y
  have hsum : HasDerivAt (fun x : ℝ => x + y + (2 - x) * binEntropyTwo (1 / (2 - x)))
      (1 + ((-1) * binEntropyTwo u + (2 - x) * ((Real.logb 2 (1 - u) - Real.logb 2 u) * (1 / (2 -
          x) ^ 2)))) x
          :=
    hidy.add hmul
  have heqf1 : (fun x : ℝ => f1 x y) = fun x : ℝ => x + y + (2 - x) * binEntropyTwo (1 / (2 - x))
      := by
    funext x; unfold f1; ring
  rw [heqf1]
  have hderiv_eq :
      1 + ((-1) * binEntropyTwo u + (2 - x) * ((Real.logb 2 (1 - u) - Real.logb 2 u) * (1 / (2 - x)
          ^ 2))) =
      df1 x := by
    have hlogu : Real.logb 2 u = -Real.logb 2 (2 - x) := by
      rw [hu_def, one_div, Real.logb_inv]
    have hlog1mu : Real.logb 2 (1 - u) = Real.logb 2 (1 - x) - Real.logb 2 (2 - x) := by
      rw [h1mu, Real.logb_div h1mx_pos.ne' h2mx_ne]
    have hHu : binEntropyTwo u = -u * Real.logb 2 u - (1 - u) * Real.logb 2 (1 - u) := rfl
    have hlog2self : Real.logb 2 (2 : ℝ) = 1 := Real.logb_self_eq_one (by norm_num)
    have hdf1eq : df1 x = Real.logb 2 (1 - x) - Real.logb 2 (2 - x) + 1 := by
      unfold df1
      rw [Real.logb_mul (by norm_num) (div_ne_zero h1mx_pos.ne' h2mx_ne),
        Real.logb_div h1mx_pos.ne' h2mx_ne, hlog2self]
      ring
    rw [hdf1eq, hHu, hlogu, hlog1mu, hu_def, h1mu]
    field_simp
    ring
  rw [hderiv_eq] at hsum
  exact hsum

end CGMS

end TheProofDf1

/-!
### The derivative `hasDerivAt_f2` of `f2`

Lean counterpart of `The_Proof.thy` lines 626–637 ("the monster calculation from appendix A"): the
derivative of `f2` in its first argument, built from `hasDerivAt_f1` plus the derivative of the
extra term
`(1 / (40·ln 2)) * ((1 - x) / (2 - x))` subtracted in the definition of `f2`.
-/

section TheProofDf2

namespace CGMS

/-- **`delta`**: `1/(ln 2·40·(2-u)²)`. Lean counterpart of Isabelle's
`delta` (`The_Proof.thy` line 626). -/
@[expose] noncomputable def delta (u : ℝ) : ℝ := 1 / (Real.log 2 * 40 * (2 - u) ^ 2)

/-- **`Df2`**: `x ↦ f2 x y` has derivative `df1 x + delta x` at `x`,
given `1/2 ≤ x < 1`. Lean counterpart of Isabelle's `Df2` (`The_Proof.thy`
lines 628–637). -/
private theorem hasDerivAt_f2 {x : ℝ} (hx1 : 1 / 2 ≤ x) (hx2 : x < 1) (y : ℝ) :
    HasDerivAt (fun x => f2 x y) (df1 x + delta x) x := by
  have h2mx_pos : (0 : ℝ) < 2 - x := by linarith
  have h2mx_ne : (2 : ℝ) - x ≠ 0 := h2mx_pos.ne'
  have hln2pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  -- derivative of `x ↦ 2 - x` and `x ↦ 1 - x`.
  have hg : HasDerivAt (fun x : ℝ => (2 : ℝ) - x) (-1) x := by
    simpa using (hasDerivAt_id x).const_sub (2 : ℝ)
  have hc : HasDerivAt (fun x : ℝ => (1 : ℝ) - x) (-1) x := by
    simpa using (hasDerivAt_id x).const_sub (1 : ℝ)
  -- derivative of `x ↦ (1-x)/(2-x)`.
  have hq0 := hc.fun_div hg h2mx_ne
  have hq : HasDerivAt (fun x : ℝ => (1 - x) / (2 - x)) (-1 / (2 - x) ^ 2) x := by
    have heq : (-1 * (2 - x) - (1 - x) * (-1)) / (2 - x) ^ 2 = (-1 : ℝ) / (2 - x) ^ 2 := by
      ring
    rwa [heq] at hq0
  -- derivative of the subtracted `(1/(40·ln2))·q(x)` term.
  have hscaled : HasDerivAt (fun x : ℝ => (1 / (40 * Real.log 2)) * ((1 - x) / (2 - x)))
      ((1 / (40 * Real.log 2)) * (-1 / (2 - x) ^ 2)) x :=
    hq.const_mul (1 / (40 * Real.log 2))
  have hDf1 : HasDerivAt (fun x => f1 x y) (df1 x) x := hasDerivAt_f1 hx2 y
  have hsub : HasDerivAt (fun x => f1 x y - (1 / (40 * Real.log 2)) * ((1 - x) / (2 - x)))
      (df1 x - (1 / (40 * Real.log 2)) * (-1 / (2 - x) ^ 2)) x :=
    hDf1.sub hscaled
  have heqf2 : (fun x : ℝ => f2 x y) =
      fun x : ℝ => f1 x y - (1 / (40 * Real.log 2)) * ((1 - x) / (2 - x)) := by
    funext x; unfold f2; ring
  rw [heqf2]
  have hval : df1 x - (1 / (40 * Real.log 2)) * (-1 / (2 - x) ^ 2) = df1 x + delta x := by
    unfold delta
    have h2mx_sq_pos : (0 : ℝ) < (2 - x) ^ 2 := by positivity
    field_simp
    ring
  rwa [hval] at hsub

end CGMS

end TheProofDf2

/-!
### `ff` is antitone on `[1/2, 1]`

Lean counterpart of `The_Proof.thy` lines 639–692 ("the monster calculation from appendix A"):
`ff` is antitone on `[1/2, 1]`.
-/

section TheProofAntimonoFF

namespace CGMS

/-- `df1 x ≤ 0` for `0 ≤ x < 1`. -/
private theorem df1_nonpos {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) : df1 x ≤ 0 := by
  have h2mx_pos : (0 : ℝ) < 2 - x := by linarith
  unfold df1
  have harg_pos : (0 : ℝ) < 2 * ((1 - x) / (2 - x)) := by positivity
  rw [Real.logb_le_iff_le_rpow (by norm_num : (1 : ℝ) < 2) harg_pos, Real.rpow_zero]
  have hfrac : (1 - x) / (2 - x) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ h2mx_pos (by norm_num : (0 : ℝ) < 2)]
    nlinarith
  linarith [hfrac]

/-- `df1 u ≤ -1` for `2/3 ≤ u < 1`. -/
private theorem df1_le_neg_one {u : ℝ} (hu23 : 2 / 3 ≤ u) (hu1 : u < 1) : df1 u ≤ -1 := by
  have h2mu_pos : (0 : ℝ) < 2 - u := by linarith
  unfold df1
  have harg_pos : (0 : ℝ) < 2 * ((1 - u) / (2 - u)) := by positivity
  rw [Real.logb_le_iff_le_rpow (by norm_num : (1 : ℝ) < 2) harg_pos, Real.rpow_neg_one]
  have hfrac : (1 - u) / (2 - u) ≤ 1 / 4 := by
    rw [div_le_div_iff₀ h2mu_pos (by norm_num : (0 : ℝ) < 4)]
    nlinarith
  have h2inv : (2 : ℝ)⁻¹ = 1 / 2 := by norm_num
  rw [h2inv]
  linarith [hfrac]

/-- `delta u ≤ 1` for `u < 1`. -/
private theorem delta_le_one {u : ℝ} (hu1 : u < 1) : delta u ≤ 1 := by
  unfold delta
  have h2mu_gt1 : (1 : ℝ) < 2 - u := by linarith
  have hln2gt : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hsqgt1 : (1 : ℝ) < (2 - u) ^ 2 := by nlinarith
  have hdenom : (1 : ℝ) ≤ Real.log 2 * 40 * (2 - u) ^ 2 := by nlinarith
  rw [div_le_one (by nlinarith : (0 : ℝ) < Real.log 2 * 40 * (2 - u) ^ 2)]
  linarith

/-- **`f1` is antitone on `[0,1]`.** -/
private theorem f1_antitoneOn (y : ℝ) : AntitoneOn (fun x => f1 x y) (Set.Icc (0 : ℝ) 1) := by
  have hD : Convex ℝ (Set.Icc (0 : ℝ) 1) := convex_Icc 0 1
  have hint : interior (Set.Icc (0 : ℝ) 1) = Set.Ioo 0 1 := interior_Icc
  apply antitoneOn_of_hasDerivWithinAt_nonpos hD (f' := df1)
  · exact (continuousOn_f1 y).mono (fun x hx => hx.2)
  · intro x hx
    rw [hint] at hx
    exact (hasDerivAt_f1 hx.2 y).hasDerivWithinAt
  · intro x hx
    rw [hint] at hx
    exact df1_nonpos hx.1.le hx.2

/-- `f2` is continuous on `Set.Icc (3/4) 1`. -/
private theorem continuousOn_f2 (y : ℝ) : ContinuousOn (fun x => f2 x y) (Set.Icc (3 / 4 : ℝ) 1) :=
    by
  have hne : ∀ x ∈ Set.Icc (3 / 4 : ℝ) 1, (2 : ℝ) - x ≠ 0 := by
    intro x hx; have := hx.2; linarith
  have hsub1 : ContinuousOn (fun x : ℝ => (1 : ℝ) - x) (Set.Icc (3 / 4 : ℝ) 1) :=
    continuousOn_const.sub continuousOn_id
  have hsub2 : ContinuousOn (fun x : ℝ => (2 : ℝ) - x) (Set.Icc (3 / 4 : ℝ) 1) :=
    continuousOn_const.sub continuousOn_id
  have hquot : ContinuousOn (fun x : ℝ => (1 - x) / (2 - x)) (Set.Icc (3 / 4 : ℝ) 1) :=
    hsub1.div hsub2 hne
  have hf1cont : ContinuousOn (fun x => f1 x y) (Set.Icc (3 / 4 : ℝ) 1) :=
    (continuousOn_f1 y).mono (fun x hx => hx.2)
  have heq : (fun x : ℝ => f2 x y) =
      fun x => f1 x y - (1 / (40 * Real.log 2)) * ((1 - x) / (2 - x)) := by
    funext x; unfold f2; ring
  rw [heq]
  exact hf1cont.sub (continuousOn_const.mul hquot)

/-- **`f2` is antitone on `[3/4,1]`.** -/
private theorem f2_antitoneOn (y : ℝ) : AntitoneOn (fun x => f2 x y) (Set.Icc (3 / 4 : ℝ) 1) := by
  have hD : Convex ℝ (Set.Icc (3 / 4 : ℝ) 1) := convex_Icc (3 / 4) 1
  have hint : interior (Set.Icc (3 / 4 : ℝ) 1) = Set.Ioo (3 / 4) 1 := interior_Icc
  apply antitoneOn_of_hasDerivWithinAt_nonpos hD (f' := fun x => df1 x + delta x)
  · exact continuousOn_f2 y
  · intro x hx
    rw [hint] at hx
    exact (hasDerivAt_f2 (by linarith [hx.1]) hx.2 y).hasDerivWithinAt
  · intro x hx
    rw [hint] at hx
    have h1 : df1 x ≤ -1 := df1_le_neg_one (by linarith [hx.1]) hx.2
    have h2 : delta x ≤ 1 := delta_le_one hx.2
    linarith

/-- **`antimono_on_ff`**: `ff` is antitone on `[1/2,1]`. Lean
counterpart of `The_Proof.thy` lines 641–692. -/
theorem antimono_on_ff (y : ℝ) : AntitoneOn (fun x => ff x y) (Set.Icc (1 / 2 : ℝ) 1) := by
  intro a ha b hb hab
  simp only [Set.mem_Icc] at ha hb
  unfold ff
  by_cases ha34 : a < 3 / 4
  · by_cases hb34 : b < 3 / 4
    · simp only [ite_eq_left ha34, ite_eq_left hb34]
      exact f1_antitoneOn y ⟨by linarith [ha.1], by linarith [ha.2]⟩
        ⟨by linarith [hb.1], by linarith [hb.2]⟩ hab
    · push Not at hb34
      simp only [ite_eq_left ha34, ite_eq_right (not_lt.mpr hb34)]
      have hf2_le_f1 : f2 b y ≤ f1 b y := by
        unfold f2
        have h2mb_pos : (0 : ℝ) < 2 - b := by linarith [hb.2]
        have h1mb_nn : (0 : ℝ) ≤ 1 - b := by linarith [hb.2]
        have hln2pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
        have hnn : (0 : ℝ) ≤ (1 / (40 * Real.log 2)) * ((1 - b) / (2 - b)) := by positivity
        linarith
      have hf1mono : f1 b y ≤ f1 a y := f1_antitoneOn y
        ⟨by linarith [ha.1], by linarith [ha.2]⟩ ⟨by linarith [hb.1], by linarith [hb.2]⟩ hab
      linarith
  · push Not at ha34
    have hb34 : ¬ b < 3 / 4 := by intro h; linarith [hab]
    simp only [ite_eq_right (not_lt.mpr ha34), ite_eq_right hb34]
    exact f2_antitoneOn y ⟨ha34, ha.2⟩ ⟨by linarith [hab, ha34], hb.2⟩ hab

end CGMS

end TheProofAntimonoFF

/-!
### The reparametrisation `x_of` and `y_of`

Lean counterpart of `The_Proof.thy` lines 696–707 ("Claims A.2–A.4"): the affine reparametrisation
`x_of`, `y_of`, which links the `y`-parametrisation of `gg` to the `x`-parametrisation of `f1` and
`f2` along the line where their arguments coincide.
-/

section TheProofXOfYOf

namespace CGMS

/-- **`x_of`**: `3y/5 + 0.5454`. Lean counterpart of Isabelle's `x_of`
(`The_Proof.thy` line 697). -/
@[expose] noncomputable def xOf (y : ℝ) : ℝ := 3 * y / 5 + 0.5454

/-- **`x_of`** maps `[0,3/4]` into `[1/2,1]`. Lean counterpart of
Isabelle's `x_of` lemma (`The_Proof.thy` lines 699–700). -/
theorem xOf_mapsTo : Set.MapsTo xOf (Set.Icc (0 : ℝ) (3 / 4)) (Set.Icc (1 / 2 : ℝ) 1) := by
  intro y hy
  simp only [Set.mem_Icc] at hy ⊢
  unfold xOf
  constructor <;> linarith [hy.1, hy.2]

/-- **`y_of`**: `5x/3 - 0.909`. Lean counterpart of Isabelle's `y_of`
(`The_Proof.thy` line 702). -/
noncomputable def yOf (x : ℝ) : ℝ := 5 * x / 3 - 0.909

/-- **`y_of_x_of`**: `y_of (x_of y) = y`. Lean counterpart of
Isabelle's `y_of_x_of` (`The_Proof.thy` lines 704–705). -/
@[simp] theorem yOf_xOf (y : ℝ) : yOf (xOf y) = y := by
  unfold yOf xOf; ring

/-- **`x_of_y_of`**: `x_of (y_of x) = x`. Lean counterpart of
Isabelle's `x_of_y_of` (`The_Proof.thy` lines 707–708). -/
@[simp] theorem xOf_yOf (x : ℝ) : xOf (yOf x) = x := by
  unfold xOf yOf; ring

end CGMS

end TheProofXOfYOf

/-!
### The derivatives `hasDerivAt_f1_yOf` and `hasDerivAt_f2_yOf`

Lean counterpart of `The_Proof.thy` lines 710–727 ("Claims A.2–A.4"): the derivatives of
`x ↦ f1 x (y_of x)` and `x ↦ f2 x (y_of x)`, that is, of `f1` and `f2` restricted to the line
`y = y_of x` that links them to the parametrisation of `gg`.
-/

section TheProofDf1yDf2y

namespace CGMS

/-- Derivative of the shared `(2-x)·binEntropyTwo(1/(2-x))` core of `f1`, isolated
from `hasDerivAt_f1` (independent of `y`, since `y` only contributes additively
to `f1`). -/
theorem hasDerivAt_two_sub_mul_binEntropyTwo {x : ℝ} (hx : x < 1) :
    HasDerivAt (fun x : ℝ => (2 - x) * binEntropyTwo (1 / (2 - x))) (df1 x - 1) x := by
  have h1 : HasDerivAt (fun x => f1 x (0 : ℝ)) (df1 x) x := hasDerivAt_f1 hx 0
  have h2 : HasDerivAt (fun x : ℝ => x + (0 : ℝ)) 1 x := (hasDerivAt_id x).add_const 0
  have heq : (fun x : ℝ => (2 - x) * binEntropyTwo (1 / (2 - x))) =
      fun x => f1 x (0 : ℝ) - (x + (0 : ℝ)) := by
    funext x; unfold f1; ring
  rw [heq]
  exact h1.sub h2

/-- **`Df1_y`**: `x ↦ f1 x (y_of x)` has derivative `5/3 + df1 x` at
`x`, given `x < 1`. Lean counterpart of Isabelle's `Df1_y`
(`The_Proof.thy` lines 710–724). -/
private theorem hasDerivAt_f1_yOf {x : ℝ} (hx : x < 1) : HasDerivAt (fun x => f1 x (yOf x)) (5 / 3
    + df1 x)
    x := by
  have h3 : HasDerivAt (fun x : ℝ => (2 - x) * binEntropyTwo (1 / (2 - x))) (df1 x - 1) x :=
    hasDerivAt_two_sub_mul_binEntropyTwo hx
  have hlin : HasDerivAt (fun x : ℝ => x + yOf x) (8 / 3) x := by
    have heq : (fun x : ℝ => x + yOf x) = fun x => (8 / 3 : ℝ) * x + (-0.909 : ℝ) := by
      funext x; unfold yOf; ring
    rw [heq]
    have := (hasDerivAt_id x).const_mul (8 / 3 : ℝ)
    simpa using this.add_const (-0.909 : ℝ)
  have hsum := hlin.add h3
  have heqf1y : (fun x => f1 x (yOf x)) = fun x => x + yOf x + (2 - x) * binEntropyTwo (1 / (2 -
      x)) := by
    funext x; unfold f1; ring
  rw [heqf1y]
  have hval : (8 : ℝ) / 3 + (df1 x - 1) = 5 / 3 + df1 x := by ring
  rwa [hval] at hsum

/-- **`Df2_y`**: `x ↦ f2 x (y_of x)` has derivative `5/3 + df1 x +
delta x` at `x`, given `1/2 ≤ x < 1`. Lean counterpart of Isabelle's
`Df2_y` (`The_Proof.thy` lines 726–730). -/
private theorem hasDerivAt_f2_yOf {x : ℝ} (hx1 : 1 / 2 ≤ x) (hx2 : x < 1) :
    HasDerivAt (fun x => f2 x (yOf x)) (5 / 3 + df1 x + delta x) x := by
  have hf1y := hasDerivAt_f1_yOf hx2
  have hg : HasDerivAt (fun x : ℝ => (2 : ℝ) - x) (-1) x := by
    simpa using (hasDerivAt_id x).const_sub (2 : ℝ)
  have hc : HasDerivAt (fun x : ℝ => (1 : ℝ) - x) (-1) x := by
    simpa using (hasDerivAt_id x).const_sub (1 : ℝ)
  have h2mx_ne : (2 : ℝ) - x ≠ 0 := by linarith
  have hq0 := hc.fun_div hg h2mx_ne
  have hq : HasDerivAt (fun x : ℝ => (1 - x) / (2 - x)) (-1 / (2 - x) ^ 2) x := by
    have heq : (-1 * (2 - x) - (1 - x) * (-1)) / (2 - x) ^ 2 = (-1 : ℝ) / (2 - x) ^ 2 := by ring
    rwa [heq] at hq0
  have hscaled : HasDerivAt (fun x : ℝ => (1 / (40 * Real.log 2)) * ((1 - x) / (2 - x)))
      ((1 / (40 * Real.log 2)) * (-1 / (2 - x) ^ 2)) x :=
    hq.const_mul (1 / (40 * Real.log 2))
  have hsub := hf1y.sub hscaled
  have heqf2y : (fun x => f2 x (yOf x)) =
      fun x => f1 x (yOf x) - (1 / (40 * Real.log 2)) * ((1 - x) / (2 - x)) := by
    funext x; unfold f2; ring
  rw [heqf2y]
  have hval : (5 / 3 + df1 x) - (1 / (40 * Real.log 2)) * (-1 / (2 - x) ^ 2) =
      5 / 3 + df1 x + delta x := by
    unfold delta
    have h2mx_pos : (0 : ℝ) < 2 - x := by linarith
    have hln2pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
    have h2mx_sq_pos : (0 : ℝ) < (2 - x) ^ 2 := by positivity
    field_simp
    ring
  rwa [hval] at hsub

end CGMS

end TheProofDf1yDf2y

/-!
### The derivative `Dg_x` of `y ↦ gg (x_of y) y`

Lean counterpart of `The_Proof.thy` lines 732–738 ("Claims A.2–A.4"): the derivative of
`y ↦ gg (x_of y) y`.
-/

section TheProofDgx

namespace CGMS

/-- **`Dg_x`**: the derivative of `y ↦ gg (x_of y) y`. Lean
counterpart of Isabelle's `Dg_x` (`The_Proof.thy` lines 732–733). -/
@[expose] noncomputable def dgX (y : ℝ) : ℝ :=
  3 * Real.logb 2 (5 / 3) / 5 + Real.logb 2 ((2727 + y * 8000) / (y * 12500)) -
    2727 / (Real.log 2 * (2727 + y * 8000))

/-- **`Dg_x`**: `y ↦ gg (x_of y) y` has derivative `Dg_x y` at `y`,
given `0 < y`. Lean counterpart of Isabelle's `Dg_x` derivative lemma
(`The_Proof.thy` lines 734–738). -/
theorem hasDerivAt_dgX {y : ℝ} (hy0 : 0 < y) :
    HasDerivAt (fun y => gg (xOf y) y) (dgX y) y := by
  have hne : (12500 : ℝ) * y ≠ 0 := by positivity
  have hr : HasDerivAt (fun y : ℝ => (2727 + 8000 * y) / (12500 * y))
      (-2727 / (12500 * y ^ 2)) y := by
    have := (((hasDerivAt_id' y).const_mul (8000 : ℝ)).const_add 2727).fun_div
      ((hasDerivAt_id' y).const_mul (12500 : ℝ)) hne
    convert this using 1
    field_simp
    ring
  have hrpos : (0 : ℝ) < (2727 + 8000 * y) / (12500 * y) := by positivity
  have h := ((hasDerivAt_const y (Real.logb 2 (5 / 2))).add
    ((((hasDerivAt_id' y).const_mul (3 / 5 : ℝ)).add_const (0.5454 : ℝ)).mul_const
      (Real.logb 2 (5 / 3)))).add
    ((hasDerivAt_id' y).mul ((hr.log hrpos.ne').div_const (Real.log 2)))
  convert h using 1
  · funext y
    simp only [Pi.add_apply, Pi.mul_apply]
    rw [gg_eq]
    by_cases hy : y = 0
    · simp [hy, xOf]
    · have : 2 * (xOf y + y) / (5 * y) = (2727 + 8000 * y) / (12500 * y) := by
        unfold xOf
        field_simp
        ring
      simp only [this, Real.logb]
      unfold xOf
      ring
  · have hln : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
    unfold dgX
    simp only [Real.logb]
    field_simp
    ring

end CGMS

end TheProofDgx

/-!
### The inequality `appendixA3`

Lean counterpart of `The_Proof.thy` lines 819–838 ("Claims A.2–A.4"): `f1 (x_of y) y ≤ 2 - 1/2^11`
for `y ∈ [0, 0.341]`.
-/

section TheProofA3

namespace CGMS

/-- `5/3 + df1 x ≥ 0` for `x ≤ 3/4` (hence in particular on
`[0.5454, 3/4]`). Lean counterpart of Isabelle's `Dgt0`
(`The_Proof.thy` line 828). -/
private theorem five_thirds_add_df1_nonneg {x : ℝ} (hx34 : x ≤ 3 / 4) (hx1 : x < 1) :
    0 ≤ 5 / 3 + df1 x := by
  have h2mx_pos : (0 : ℝ) < 2 - x := by linarith
  unfold df1
  have hr_ge : (2 / 5 : ℝ) ≤ 2 * ((1 - x) / (2 - x)) := by
    rw [show (2 : ℝ) * ((1 - x) / (2 - x)) = 2 * (1 - x) / (2 - x) from by ring,
      div_le_div_iff₀ (by norm_num) h2mx_pos]
    nlinarith
  have hlogb_ge : Real.logb 2 (2 / 5 : ℝ) ≤ Real.logb 2 (2 * ((1 - x) / (2 - x))) :=
    Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by norm_num) hr_ge
  have hlogb25 : (-5 / 3 : ℝ) ≤ Real.logb 2 (2 / 5 : ℝ) := by
    have hkey : (0 : ℝ) ≤ Real.log ((2 / 5 : ℝ) ^ 3 * 2 ^ 5) := by
      apply Real.log_nonneg; norm_num
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at hkey
    have hln2pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
    rw [Real.logb, le_div_iff₀ hln2pos]
    push_cast at hkey ⊢
    nlinarith [hkey]
  linarith [hlogb_ge, hlogb25]

/-- `x ↦ f1 x (y_of x)` is monotone on `[0.5454, 3/4]`. -/
theorem f1_y_monotoneOn : MonotoneOn (fun x => f1 x (yOf x)) (Set.Icc (0.5454 : ℝ) (3 / 4)) := by
  have hD : Convex ℝ (Set.Icc (0.5454 : ℝ) (3 / 4)) := convex_Icc _ _
  have hint : interior (Set.Icc (0.5454 : ℝ) (3 / 4)) = Set.Ioo (0.5454 : ℝ) (3 / 4) := interior_Icc
  apply monotoneOn_of_hasDerivWithinAt_nonneg hD (f' := fun x => 5 / 3 + df1 x)
  · intro x hx
    have hx1 : x < 1 := by linarith [hx.2]
    exact (hasDerivAt_f1_yOf hx1).continuousAt.continuousWithinAt
  · intro x hx
    rw [hint] at hx
    have hx1 : x < 1 := by linarith [hx.2]
    exact (hasDerivAt_f1_yOf hx1).hasDerivWithinAt
  · intro x hx
    rw [hint] at hx
    have hx1 : x < 1 := by linarith [hx.2]
    exact five_thirds_add_df1_nonneg hx.2.le hx1

/-- `log₂ 5 ≤ 93/40`, via the pure-integer-power fact `5^40 ≤ 2^93`. -/
private theorem logb_five_le : Real.logb 2 (5 : ℝ) ≤ 93 / 40 := by
  have hpow : (5 : ℝ) ^ 40 ≤ (2 : ℝ) ^ 93 := by norm_num
  have hlog_le : Real.log ((5 : ℝ) ^ 40) ≤ Real.log ((2 : ℝ) ^ 93) :=
    (Real.log_le_log_iff (by positivity) (by positivity)).mpr hpow
  rw [Real.log_pow, Real.log_pow] at hlog_le
  have hln2pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  rw [Real.logb, div_le_iff₀ hln2pos]
  push_cast at hlog_le ⊢
  linarith [hlog_le]

/-- `binEntropyTwo (4/5) = log₂ 5 - 1.6`. -/
private theorem binEntropyTwo_four_fifths : binEntropyTwo (4 / 5 : ℝ) = Real.logb 2 5 - 1.6 := by
  unfold binEntropyTwo
  have h2 : (1 : ℝ) - 4 / 5 = 1 / 5 := by norm_num
  rw [h2]
  have hlogb4 : Real.logb 2 (4 / 5 : ℝ) = 2 - Real.logb 2 5 := by
    rw [Real.logb_div (by norm_num) (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.logb_pow]
    norm_num [Real.logb_self_eq_one]
  have hlogb15 : Real.logb 2 (1 / 5 : ℝ) = -Real.logb 2 5 := by
    rw [Real.logb_div (by norm_num) (by norm_num), Real.logb_one]
    ring
  rw [hlogb4, hlogb15]
  ring

/-- `f1 (3/4) (y_of (3/4)) ≤ 1.999`. -/
theorem f1_34_bound : f1 (3 / 4 : ℝ) (yOf (3 / 4)) ≤ 1.999 := by
  have hyof : yOf (3 / 4 : ℝ) = 0.341 := by unfold yOf; norm_num
  rw [hyof]
  have h2mx : (2 : ℝ) - 3 / 4 = 5 / 4 := by norm_num
  have hinv : (1 : ℝ) / (2 - 3 / 4 : ℝ) = 4 / 5 := by rw [h2mx]; norm_num
  unfold f1
  rw [hinv, binEntropyTwo_four_fifths, h2mx]
  nlinarith [logb_five_le]

/-- **`A3`**: `f1 (x_of y) y ≤ 2 - 1/2^11` for `y ∈ [0,0.341]`. Lean
counterpart of Isabelle's `A3` (`The_Proof.thy` lines 819–838). -/
theorem appendixA3 {y : ℝ} (hy0 : 0 ≤ y) (hy341 : y ≤ 0.341) :
    f1 (xOf y) y ≤ 2 - 1 / 2 ^ 11 := by
  have hxlo : (0.5454 : ℝ) ≤ xOf y := by unfold xOf; linarith
  have hxhi : xOf y ≤ (3 / 4 : ℝ) := by unfold xOf; linarith
  have hmono : f1 (xOf y) (yOf (xOf y)) ≤ f1 (3 / 4 : ℝ) (yOf (3 / 4 : ℝ)) :=
    f1_y_monotoneOn ⟨hxlo, hxhi⟩ ⟨by norm_num, le_refl _⟩ hxhi
  rw [yOf_xOf] at hmono
  calc f1 (xOf y) y ≤ f1 (3 / 4 : ℝ) (yOf (3 / 4 : ℝ)) := hmono
    _ ≤ 1.999 := f1_34_bound
    _ ≤ 2 - 1 / 2 ^ 11 := by norm_num

end CGMS

end TheProofA3

/-!
### The second derivative of `Dg_x`

This section has no direct counterpart in `The_Proof.thy`. Isabelle proves `appendixA2` and
`appendixA4` with the
`approximation` tactic's certified interval arithmetic, split across about twelve or thirteen
subintervals, rather than by a concavity argument. Here we instead show that `y ↦ gg (x_of y) y` is
concave on `[0, 3/4]`, via the closed-form second derivative
`D2g_x y = -2727² / (ln 2 · y · (2727 + 8000y)²)`, which is manifestly negative for `y > 0`. The
tangent line of a concave function is a global upper bound (`ConcaveOn.slope_le_of_hasDerivAt` and
`le_slope_of_hasDerivAt`), so `gg (x_of y) y` is bounded on `[0, 3/4]` by its tangent line at one
well-chosen point. This replaces Isabelle's interval splitting by a single closed-form derivative
computation and one numerical evaluation.
-/

section TheProofDgxSecondDeriv

namespace CGMS

/-- **`D2g_x`**: the second derivative of `Dg_x` (hence of
`y ↦ gg (x_of y) y`). -/
noncomputable def d2gX (y : ℝ) : ℝ := -(2727 ^ 2) / (Real.log 2 * y * (2727 + 8000 * y) ^ 2)

/-- `D2g_x y < 0` for `y > 0`. -/
private theorem d2gX_neg {y : ℝ} (hy0 : 0 < y) : d2gX y < 0 := by
  unfold d2gX
  have hln2pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hspos : (0 : ℝ) < 2727 + 8000 * y := by positivity
  have hdenom : (0 : ℝ) < Real.log 2 * y * (2727 + 8000 * y) ^ 2 := by positivity
  have hnum : (0 : ℝ) < (2727 : ℝ) ^ 2 := by norm_num
  exact div_neg_of_neg_of_pos (by linarith) hdenom

/-- **`hasDerivAt_D2g_x`**: `Dg_x` has derivative `D2g_x y` at `y`,
given `0 < y`. -/
private theorem hasDerivAt_d2gX {y : ℝ} (hy0 : 0 < y) : HasDerivAt dgX (d2gX y) y := by
  have hln : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hne : (12500 : ℝ) * y ≠ 0 := by positivity
  have hr : HasDerivAt (fun y : ℝ => (2727 + 8000 * y) / (12500 * y))
      (-2727 / (12500 * y ^ 2)) y := by
    have := (((hasDerivAt_id' y).const_mul (8000 : ℝ)).const_add 2727).fun_div
      ((hasDerivAt_id' y).const_mul (12500 : ℝ)) hne
    convert this using 1
    field_simp
    ring
  have hrpos : (0 : ℝ) < (2727 + 8000 * y) / (12500 * y) := by positivity
  have hg : HasDerivAt (fun y : ℝ => Real.log 2 * (2727 + 8000 * y)) (Real.log 2 * 8000) y :=
    (((hasDerivAt_id' y).const_mul (8000 : ℝ)).const_add 2727).const_mul _ |>.congr_deriv
      (by ring)
  have h := ((hasDerivAt_const y (3 * Real.logb 2 (5 / 3) / 5)).add
    ((hr.log hrpos.ne').div_const (Real.log 2))).sub
    ((hasDerivAt_const y (2727 : ℝ)).fun_div hg (by positivity))
  convert h using 1
  · funext y
    simp only [dgX, Pi.add_apply, Pi.sub_apply, Real.logb]
    ring_nf
  · unfold d2gX
    field_simp
    ring

end CGMS

end TheProofDgxSecondDeriv

/-!
### Concavity of `y ↦ gg (x_of y) y`

This section has no direct counterpart in `The_Proof.thy`; see the previous section for the overall
strategy used for `appendixA2` and `appendixA4` in place of Isabelle's interval splitting. We
establish continuity
of `y ↦ gg (x_of y) y` on `[0, 3/4]`, including at the boundary `y = 0` (using
`Real.continuous_mul_log : Continuous fun x ↦ x * log x`, which is continuous everywhere, so no
one-sided limit argument is needed), and then concavity there, via `D2g_x`.
-/

section TheProofGgConcave

namespace CGMS

/-- Splits `y·logb₂((2727+8000y)/(12500y))` into a piece continuous at
`y=0` for free (`y·logb₂((2727+8000y)/12500)`) minus `y·logb₂ y`
(continuous everywhere via `Real.continuous_mul_log`). Valid for all
`y ≥ 0`: at `y=0` both sides are literally `0` (multiplication by the
literal `0`), regardless of the log terms' junk values; for `y>0` it's
`Real.logb_div`. -/
private theorem gg_xOf_split {y : ℝ} (hy0 : 0 ≤ y) :
    y * Real.logb 2 ((2727 + y * 8000) / (y * 12500)) =
      y * Real.logb 2 ((2727 + 8000 * y) / 12500) - y * Real.logb 2 y := by
  rcases hy0.eq_or_lt with hy | hy
  · simp [← hy]
  · have hAne : ((2727 : ℝ) + 8000 * y) / 12500 ≠ 0 := by positivity
    have hyne : y ≠ 0 := hy.ne'
    have hsplit : (2727 + y * 8000) / (y * 12500) =
        ((2727 + 8000 * y) / 12500) / y := by ring
    rw [hsplit, Real.logb_div hAne hyne]
    ring

/-- `(fun y => gg (x_of y) y)` in closed form, matching `Dg_x`'s own
decomposition. Valid for `y ≥ 0`. -/
private theorem gg_xOf_eq {y : ℝ} (hy0 : 0 ≤ y) :
    gg (xOf y) y =
      Real.logb 2 (5 / 2) + xOf y * Real.logb 2 (5 / 3) +
        (y * Real.logb 2 ((2727 + 8000 * y) / 12500) - y * Real.logb 2 y) := by
  have heq_r : 2 * (xOf y + y) / (5 * y) = (2727 + y * 8000) / (y * 12500) := by
    by_cases hy : y = 0
    · simp [hy]
    · unfold xOf; field_simp; ring
  rw [gg_eq, heq_r, gg_xOf_split hy0]

/-- **`continuousOn_gg_x_of`**: `y ↦ gg (x_of y) y` is continuous on
`[0,3/4]`. -/
private theorem continuousOn_gg_xOf : ContinuousOn (fun y => gg (xOf y) y) (Set.Icc (0 : ℝ) (3 /
    4)) := by
  have heqon : Set.EqOn (fun y => gg (xOf y) y) (fun y : ℝ =>
      Real.logb 2 (5 / 2) + xOf y * Real.logb 2 (5 / 3) +
        (y * Real.logb 2 ((2727 + 8000 * y) / 12500) - y * Real.logb 2 y))
      (Set.Icc (0 : ℝ) (3 / 4)) := fun y hy => gg_xOf_eq hy.1
  apply ContinuousOn.congr _ heqon
  have hxof_cont : ContinuousOn xOf (Set.Icc (0 : ℝ) (3 / 4)) := by
    have heq : xOf = fun y => (3 / 5 : ℝ) * y + 0.5454 := by funext y; unfold xOf; ring
    rw [heq]
    exact (continuousOn_const.mul continuousOn_id).add continuousOn_const
  have hAterm_cont : ContinuousOn (fun y : ℝ => y * Real.logb 2 ((2727 + 8000 * y) / 12500))
      (Set.Icc (0 : ℝ) (3 / 4)) := by
    apply continuousOn_id.mul
    apply ContinuousOn.logb
    · exact (continuousOn_const.add (continuousOn_const.mul continuousOn_id)).div_const _
    · intro y hy
      have hy0 : (0 : ℝ) ≤ y := hy.1
      positivity
  have hylogy_cont : Continuous (fun y : ℝ => y * Real.logb 2 y) := by
    have heq : (fun y : ℝ => y * Real.logb 2 y) = fun y => y * Real.log y / Real.log 2 := by
      funext y; unfold Real.logb; ring
    rw [heq]
    exact Real.continuous_mul_log.div_const _
  exact (continuousOn_const.add (hxof_cont.mul continuousOn_const)).add
    (hAterm_cont.sub hylogy_cont.continuousOn)

/-- **`concaveOn_gg_x_of`**: `y ↦ gg (x_of y) y` is concave on
`[0,3/4]`. -/
theorem concaveOn_gg_xOf : ConcaveOn ℝ (Set.Icc (0 : ℝ) (3 / 4)) (fun y => gg (xOf y) y) := by
  have hD : Convex ℝ (Set.Icc (0 : ℝ) (3 / 4)) := convex_Icc _ _
  have hint : interior (Set.Icc (0 : ℝ) (3 / 4)) = Set.Ioo (0 : ℝ) (3 / 4) := interior_Icc
  apply concaveOn_of_hasDerivWithinAt2_nonpos hD (f' := dgX) (f'' := d2gX)
    continuousOn_gg_xOf
  · intro y hy
    rw [hint] at hy
    exact (hasDerivAt_dgX hy.1).hasDerivWithinAt
  · intro y hy
    rw [hint] at hy
    exact (hasDerivAt_d2gX hy.1).hasDerivWithinAt
  · intro y hy
    rw [hint] at hy
    exact (d2gX_neg hy.1).le

end CGMS

end TheProofGgConcave
