/-
Copyright (c) 2026 Brian Sanders. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brian Sanders
-/
module

public import LeanPool.CGMS.RedSteps.Basic
import LeanPool.CGMS.Ramsey.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Tactic.Positivity.Finset

/-!
# Lemma 5.1 of the paper: the two branches, and Lemmas 5.7 and 5.8

Lemma 5.1 of the paper (`Red_5_1`) says that at a red or density-boost step, with central vertex
`x`, either the red neighbourhoods `NRX`, `NRY` of `x` in `X` and `Y` have red density at least `p -
alpha (hgt p)`, or the pair `NBX`, `NRY` (the blue neighbourhood of `x` in `X` and the red
neighbourhood in `Y`) has red density at least `p + (1-ε)((1-β)/β) alpha (hgt p)`. Its proof splits
on whether the sum of `edgeWeight X Y x y` over the red neighbours `y` of the central vertex `x`
clears
a threshold. This file proves the pieces of that proof: the `True` branch (`red51True`) and the
several steps of the longer `False` branch, assembled in `red51_false_branch`, and the "outer setup
block" `red51_setup` collecting the structural and numeric facts both branches need. The final
assembly of Lemma 5.1 is in `CGMS.RedSteps.Lemma`.

The file also contains the three bounds `eps_div_le_alpha_hgt`, `alpha_hgt_le_eps_mul` and
`alpha_hgt_eq_of_le_qfun_one` on
`alpha (hgt p)` (Lemma 5.7), Lemma 5.8 (`card_redNeighbour_ge_of_degreeReg`, which says that after
a degree regularisation
step every surviving vertex of `X` has a decent red neighbourhood in `Y`), and its corollaries
`y_neighbours_nonempty_succ` and `y_neighbours_nonempty`.

This file translates part of the Isabelle theory `Red_Steps.thy` (lines 376–811) from L. C.
Paulson's AFP entry *An Exponential Improvement for Diagonal Ramsey*.

## Main declarations

* `CGMS.Book.red51True`: the `True` branch of the proof of Lemma 5.1.
* `CGMS.Book.red51_false_branch`: the `False` branch of the proof of Lemma 5.1.
* `CGMS.Book.red51_setup`: the structural and numeric facts needed by both branches.
* `CGMS.Book.eps_div_le_alpha_hgt`, `CGMS.Book.alpha_hgt_le_eps_mul`,
  `CGMS.Book.alpha_hgt_eq_of_le_qfun_one`: bounds on `alpha (hgt p)`.
* `CGMS.Book.card_redNeighbour_ge_of_degreeReg`: a surviving vertex of `X` keeps a large red
  neighbourhood in `Y`.
* `CGMS.Book.y_neighbours_nonempty`: the red neighbourhood in `Y` of a vertex reached by a red or
  density-boost step is nonempty.

## References

* [M. Campos, S. Griffiths, R. Morris and J. Sahasrabudhe, *An exponential improvement for
  diagonal Ramsey*](https://doi.org/10.4007/annals.2026.203.3.4)
* [L. C. Paulson, *An Exponential Improvement for Diagonal Ramsey*, Archive of Formal Proofs,
  2024](https://isa-afp.org/entries/Diagonal_Ramsey.html)
-/
public section

/-!
### `Red_5_1`, the `True`-branch

Lean counterpart of the `True` case of the `cases` split inside
Isabelle's `Red_5_1` (`Red_Steps.thy` lines 612–627): when the red-neighbour sum
`∑ y ∈ NRX, edgeWeight X Y x y` clears the threshold
`-alpha (hgt p) * |NRX| * |NRY| / |Y|`, the red density of `NRX`,`NRY`
already exceeds `p - alpha (hgt p)` outright, via the `calc` chain
converting the `edgeWeight`-sum into an `edgeCard` and back into a
`genDensity`. This is the shorter, more self-contained of `Red_5_1`'s
two branches; the substantially larger `False` branch (`Red_Steps.thy`
lines 628–811) is treated in the following sections.
-/

section Red51True

namespace CGMS

open SimpleGraph

namespace Book

variable (B : Book)

/-- **`Red_5_1`, `True` branch.** Lean counterpart of the `case True`
block of Isabelle's `Red_5_1` (`Red_Steps.thy` lines 612–627): if the
`edgeWeight`-sum over `NRX := X.filter (Red.Adj x)` clears the threshold
`-alpha (hgt p) * |NRX| * |NRY| / |Y|` (where `NRY := Y.filter
(Red.Adj x)` and `p := genDensity Red X Y`), then `red_density NRX NRY`
already exceeds `p - alpha (hgt p)`. -/
theorem red51True {X Y : Finset B.V} {x : B.V}
    (hY : Y.card ≠ 0)
    (hNRX : 0 < (X.filter (B.Red.Adj x)).card)
    (hNRY : 0 < (Y.filter (B.Red.Adj x)).card)
    (hTrue : (∑ y ∈ X.filter (B.Red.Adj x), B.edgeWeight X Y x y) ≥
      -(B.alpha (B.hgt (genDensity B.Red X Y))) *
        (X.filter (B.Red.Adj x)).card * (Y.filter (B.Red.Adj x)).card / Y.card) :
    genDensity B.Red (X.filter (B.Red.Adj x)) (Y.filter (B.Red.Adj x)) ≥
      genDensity B.Red X Y - B.alpha (B.hgt (genDensity B.Red X Y)) := by
  set NRX := X.filter (B.Red.Adj x) with hNRXdef
  set NRY := Y.filter (B.Red.Adj x) with hNRYdef
  set p := genDensity B.Red X Y with hpdef
  set a := B.alpha (B.hgt p) with hadef
  have hYpos : (0 : ℝ) < (Y.card : ℝ) := by positivity
  -- Step 1: clear the `edgeWeight`-sum threshold into an additive form.
  have step1 : (p - a) * ((NRX.card : ℝ) * NRY.card) ≤
      ∑ y ∈ NRX, (p * NRY.card + B.edgeWeight X Y x y * Y.card) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, ← Finset.sum_mul, nsmul_eq_mul]
    have hTrue' : -(a * NRX.card * NRY.card) ≤ (∑ y ∈ NRX, B.edgeWeight X Y x y) * Y.card := by
      rw [ge_iff_le, div_le_iff₀ hYpos] at hTrue
      linarith [hTrue]
    nlinarith [hTrue']
  -- Step 2: rewrite each summand via `edgeWeight`'s definition.
  have step2 : ∀ y ∈ NRX, p * (NRY.card : ℝ) + B.edgeWeight X Y x y * Y.card =
      ((NRY.filter (B.Red.Adj y)).card : ℝ) := by
    intro y _
    unfold edgeWeight
    rw [← hNRYdef, ← hpdef]
    field_simp
    ring
  rw [Finset.sum_congr rfl step2] at step1
  -- Step 3: the sum over `NRX` of `NRY`-red-neighbour counts is an `edgeCard`.
  have step3 : ∑ y ∈ NRX, ((NRY.filter (B.Red.Adj y)).card : ℝ) =
      (edgeCard B.Red NRY NRX : ℝ) := by
    rw [edgeCard_eq_sum_neighbours]
    push_cast
    ring
  rw [step3] at step1
  -- Step 4: commute the `edgeCard`.
  rw [edgeCard_comm] at step1
  -- Conclude via `genDensity`'s definition.
  have hNRXpos : (0 : ℝ) < (NRX.card : ℝ) := by exact_mod_cast hNRX
  have hNRYpos : (0 : ℝ) < (NRY.card : ℝ) := by exact_mod_cast hNRY
  unfold genDensity
  rw [ge_iff_le, le_div_iff₀ (mul_pos hNRXpos hNRYpos)]
  nlinarith [step1]

end Book

end CGMS

end Red51True

/-!
### `Red_5_1`, the `False`-branch's `NBX ≠ ∅` sub-proof

Lean counterpart of the nested proof-by-contradiction inside the
`False` case of Isabelle's `Red_5_1` (`Red_Steps.thy` lines 664–696): the first self-contained
sub-piece of the `False` branch (`Red_Steps.thy` lines 628–811).
-/

section Red51NbxNonempty

namespace CGMS

open SimpleGraph

namespace Book

variable (B : Book)

/-- **`Red_5_1`, `False`-branch, `NBX ≠ ∅` sub-proof.** Lean counterpart
of the nested `proof/qed` block inside Isabelle's `Red_5_1`
(`Red_Steps.thy` lines 664–696): under the numeric hypotheses the outer
`Red_5_1` proof already establishes (`k ≥ 256`, `X.card > k`, `Y.card ≠
0`, `Y_NRY`, the `NRX`/`NBX` cardinality split, `Red_5_4`, and fact `15`
— the `False`-branch's lower bound on `∑ y ∈ NBX, edgeWeight X Y x y`),
`NBX := X.filter (Blue.Adj x)` cannot be empty. -/
theorem red51_NBX_nonempty {X Y : Finset B.V} {x : B.V}
    (hk256 : 256 ≤ B.k)
    (hXk : (B.k : ℝ) < X.card)
    (hY0 : Y.card ≠ 0)
    (hYNRY : (Y.card : ℝ) / (2 * B.k) ≤ (Y.filter (B.Red.Adj x)).card)
    (hcardNRBX :
      (X.filter (B.Red.Adj x)).card + (X.filter (B.Blue.Adj x)).card = X.card - 1)
    (hRed54 : -(X.card : ℝ) / (B.k : ℝ) ^ 5 ≤ B.weight X Y x)
    (h15 : (∑ y ∈ X.filter (B.Blue.Adj x), B.edgeWeight X Y x y) ≥
      B.weight X Y x + B.alpha (B.hgt (genDensity B.Red X Y)) *
        (X.filter (B.Red.Adj x)).card * (Y.filter (B.Red.Adj x)).card / Y.card) :
    (X.filter (B.Blue.Adj x)).Nonempty := by
  by_contra hcon
  rw [Finset.not_nonempty_iff_eq_empty] at hcon
  set NBX := X.filter (B.Blue.Adj x) with hNBXdef
  set NRX := X.filter (B.Red.Adj x) with hNRXdef
  set NRY := Y.filter (B.Red.Adj x) with hNRYdef
  set p := genDensity B.Red X Y with hpdef
  set a := B.alpha (B.hgt p) with hadef
  set w := B.weight X Y x with hwdef
  clear_value NBX NRX NRY p a w
  have hk256R : (256 : ℝ) ≤ B.k := by exact_mod_cast hk256
  have hkpos : (0 : ℝ) < B.k := by linarith
  have hYpos : (0 : ℝ) < Y.card := by exact_mod_cast Nat.pos_of_ne_zero hY0
  have hX3 : (3 : ℝ) < X.card := by linarith
  have hNRXeq : (NRX.card : ℝ) = X.card - 1 := by
    have : NBX.card = 0 := by rw [hcon]; simp
    have h1 : 1 ≤ X.card := by exact_mod_cast (by linarith : (1 : ℝ) ≤ X.card)
    rw [show NRX.card = X.card - 1 by omega, Nat.cast_sub h1, Nat.cast_one]
  -- `3 ≤ eps k · k^3 = k^(11/4)`
  have heps3 : (3 : ℝ) ≤ eps B.k * (B.k : ℝ) ^ 3 := by
    have h : eps B.k * (B.k : ℝ) ^ 3 = (B.k : ℝ) ^ ((11 : ℝ) / 4) := by
      rw [eps, ← Real.rpow_natCast (B.k : ℝ) 3, ← Real.rpow_add hkpos]
      norm_num
    rw [h]
    calc (3 : ℝ) ≤ B.k := by linarith
      _ = (B.k : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  -- clear denominators in `Red_5_4`, fact `15`, `alpha_ge` and `Y_NRY`
  have hR54 : -(X.card : ℝ) ≤ w * (B.k : ℝ) ^ 5 := by
    exact (div_le_iff₀ (by positivity : (0 : ℝ) < (B.k : ℝ) ^ 5)).1 hRed54
  have h15c : w * Y.card + a * NRX.card * NRY.card ≤ 0 := by
    have h : w + a * NRX.card * NRY.card / Y.card ≤ 0 := by
      have := h15
      rw [show (∑ y ∈ NBX, B.edgeWeight X Y x y) = 0 by rw [hcon]; simp] at this
      linarith
    have := mul_le_mul_of_nonneg_right h hYpos.le
    rwa [zero_mul, add_mul, div_mul_cancel₀ _ hYpos.ne'] at this
  have ha : eps B.k ≤ a * B.k := by
    have : eps B.k / B.k ≤ a := by rw [hadef, hpdef]; exact B.alpha_ge (B.hgt_pos _)
    rwa [div_le_iff₀ hkpos] at this
  have hYT : (Y.card : ℝ) ≤ NRY.card * (2 * B.k) := by
    rwa [div_le_iff₀ (by positivity)] at hYNRY
  have ha0 : 0 ≤ a := by rw [hadef]; exact B.alpha_nonneg _
  have hε := eps_nonneg B.k
  -- `a · |NRX| · |NRY| · k^5 ≤ |X| · |Y|`
  have h1 : a * NRX.card * NRY.card * (B.k : ℝ) ^ 5 ≤ X.card * Y.card := by
    nlinarith [mul_le_mul_of_nonneg_right hR54 hYpos.le,
      mul_le_mul_of_nonneg_right h15c (by positivity : (0 : ℝ) ≤ (B.k : ℝ) ^ 5)]
  have h2 : eps B.k * NRX.card * Y.card * (B.k : ℝ) ^ 3 ≤ 2 * (X.card * Y.card) :=
    calc eps B.k * NRX.card * Y.card * (B.k : ℝ) ^ 3
        ≤ eps B.k * NRX.card * (NRY.card * (2 * B.k)) * (B.k : ℝ) ^ 3 := by gcongr
      _ = 2 * (eps B.k * NRY.card * NRX.card * (B.k : ℝ) ^ 4) := by ring
      _ ≤ 2 * (a * B.k * NRY.card * NRX.card * (B.k : ℝ) ^ 4) := by gcongr
      _ = 2 * (a * NRX.card * NRY.card * (B.k : ℝ) ^ 5) := by ring
      _ ≤ 2 * (X.card * Y.card) := by gcongr
  have h3 : eps B.k * (B.k : ℝ) ^ 3 * NRX.card ≤ 2 * X.card :=
    le_of_mul_le_mul_right (by linarith [h2]) hYpos
  nlinarith [mul_le_mul_of_nonneg_right heps3 (by linarith : (0 : ℝ) ≤ NRX.card)]

end Book

end CGMS

end Red51NbxNonempty

/-!
### `Red_5_1`, the `False`-branch's `β`/`cNRX`/`cNBX` facts

Lean counterpart of the short, mechanical stretch of Isabelle's
`Red_5_1` immediately after the `NBX ≠ ∅` sub-proof (`Red_Steps.thy`
lines 697–706):
`card NBX > 0`, `0 < β`, `card NRX = (1-β)·|X| - 1`, `card NBX = β·|X|`
where `β := card NBX / card X` — pure algebra from `NBX ≠ ∅`, `card X >
0`, and the `NRX.card + NBX.card = X.card - 1` split. `β ≤ μ`
(`Red_Steps.thy` line 701) already follows directly from
`card_cvx_Neighbours`'s own first conjunct divided by `card X`, so it is
not separately restated here — `β` is inlined throughout rather
than named.
-/

section Red51BetaFacts

namespace CGMS

namespace Book

variable (B : Book)

/-- **`Red_5_1`, `False`-branch, `β`/`cNRX`/`cNBX` facts.** Lean
counterpart of Isabelle's `Red_Steps.thy` lines 697–706: with `β :=
card NBX / card X`, `NBX` nonempty forces `0 < β`, and `card NRX =
(1-β)·|X| - 1` and `card NBX = β·|X|` follow by pure algebra from the
`card NRX + card NBX = card X - 1` split. -/
theorem red51_beta_facts {X : Finset B.V} {NRX NBX : Finset B.V}
    (hNBXne : NBX.Nonempty) (hXpos : 0 < X.card)
    (hcardNRBX : NRX.card + NBX.card = X.card - 1) :
    (0 : ℝ) < (NBX.card : ℝ) / (X.card : ℝ) ∧
      (NRX.card : ℝ) = (1 - (NBX.card : ℝ) / (X.card : ℝ)) * X.card - 1 ∧
      (NBX.card : ℝ) = ((NBX.card : ℝ) / (X.card : ℝ)) * X.card := by
  have hXposR : (0 : ℝ) < (X.card : ℝ) := by exact_mod_cast hXpos
  have hNBXpos : 0 < NBX.card := Finset.card_pos.mpr hNBXne
  have hNBXposR : (0 : ℝ) < (NBX.card : ℝ) := by exact_mod_cast hNBXpos
  have h1 : 1 ≤ X.card := hXpos
  have hcardR : (NRX.card : ℝ) + (NBX.card : ℝ) = (X.card : ℝ) - 1 := by
    have : ((NRX.card + NBX.card : ℕ) : ℝ) = ((X.card - 1 : ℕ) : ℝ) := by
      exact_mod_cast hcardNRBX
    rwa [Nat.cast_add, Nat.cast_sub h1, Nat.cast_one] at this
  refine ⟨div_pos hNBXposR hXposR, ?_, ?_⟩
  · field_simp
    linarith [hcardR]
  · field_simp

end Book

end CGMS

end Red51BetaFacts

/-!
### `Red_5_1`, the `False`-branch's `Red_bound` `calc` chain

Lean counterpart of the `calc` chain inside the `False` case of
Isabelle's `Red_5_1` immediately after the `β`/`cNRX`/`cNBX` facts
(`Red_Steps.thy` lines 708–720): structurally identical to the `True`-branch
chain (`red51True`) — the same `edgeWeight`-sum-to-`edgeCard` conversion via
`edgeCard_eq_sum_neighbours`/`edgeCard_comm` — but over `NBX` (fact
`15`'s lower bound on `∑ y ∈ NBX, edgeWeight X Y x y`) instead of `NRX`,
and with an extra additive `alpha (hgt p) · |NRX| · |NRY|` term carried
through from fact `15` itself.
-/

section Red51RedBound

namespace CGMS

open SimpleGraph

namespace Book

variable (B : Book)

/-- **`Red_5_1`, `False`-branch, `Red_bound`.** Lean counterpart of
Isabelle's `Red_Steps.thy` lines 708–720: from fact `15` (the
`False`-branch's lower bound on `∑ y ∈ NBX, edgeWeight X Y x y`), `p·|NBX|·
|NRY| + alpha(hgt p)·|NRX|·|NRY| + weight X Y x·|Y| ≤ edge_card Red
NBX NRY`, where `NBX := X.filter (Blue.Adj x)`, `NRX := X.filter
(Red.Adj x)`, `NRY := Y.filter (Red.Adj x)`, `p := genDensity Red X Y`. -/
theorem red51_red_bound {X Y : Finset B.V} {x : B.V}
    (hY : Y.card ≠ 0)
    (h15 : (∑ y ∈ X.filter (B.Blue.Adj x), B.edgeWeight X Y x y) ≥
      B.weight X Y x + B.alpha (B.hgt (genDensity B.Red X Y)) *
        (X.filter (B.Red.Adj x)).card * (Y.filter (B.Red.Adj x)).card / Y.card) :
    genDensity B.Red X Y * (X.filter (B.Blue.Adj x)).card * (Y.filter (B.Red.Adj x)).card +
        B.alpha (B.hgt (genDensity B.Red X Y)) * (X.filter (B.Red.Adj x)).card *
          (Y.filter (B.Red.Adj x)).card + B.weight X Y x * Y.card ≤
      (edgeCard B.Red (X.filter (B.Blue.Adj x)) (Y.filter (B.Red.Adj x)) : ℝ) := by
  set NBX := X.filter (B.Blue.Adj x) with hNBXdef
  set NRX := X.filter (B.Red.Adj x) with hNRXdef
  set NRY := Y.filter (B.Red.Adj x) with hNRYdef
  set p := genDensity B.Red X Y with hpdef
  set a := B.alpha (B.hgt p) with hadef
  set w := B.weight X Y x with hwdef
  clear_value NBX NRX NRY p a w
  have hYpos : (0 : ℝ) < (Y.card : ℝ) := by positivity
  -- Step 1: clear fact `15`'s division into an additive form.
  have h15' : w * (Y.card : ℝ) + a * (NRX.card : ℝ) * (NRY.card : ℝ) ≤
      (∑ y ∈ NBX, B.edgeWeight X Y x y) * Y.card := by
    have hmul : (w + a * (NRX.card : ℝ) * (NRY.card : ℝ) / (Y.card : ℝ)) * Y.card ≤
        (∑ y ∈ NBX, B.edgeWeight X Y x y) * Y.card :=
      mul_le_mul_of_nonneg_right h15 hYpos.le
    rwa [add_mul, div_mul_cancel₀ _ hYpos.ne'] at hmul
  have step1 : p * (NBX.card : ℝ) * NRY.card + a * (NRX.card : ℝ) * NRY.card + w * Y.card ≤
      ∑ y ∈ NBX, (p * NRY.card + B.edgeWeight X Y x y * Y.card) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, ← Finset.sum_mul, nsmul_eq_mul]
    nlinarith [h15']
  -- Step 2: rewrite each summand via `edgeWeight`'s definition.
  have step2 : ∀ y ∈ NBX, p * (NRY.card : ℝ) + B.edgeWeight X Y x y * Y.card =
      ((NRY.filter (B.Red.Adj y)).card : ℝ) := by
    intro y _
    unfold edgeWeight
    rw [← hNRYdef, ← hpdef]
    field_simp
    ring
  rw [Finset.sum_congr rfl step2] at step1
  -- Step 3: the sum over `NBX` of `NRY`-red-neighbour counts is an `edgeCard`.
  have step3 : ∑ y ∈ NBX, ((NRY.filter (B.Red.Adj y)).card : ℝ) =
      (edgeCard B.Red NRY NBX : ℝ) := by
    rw [edgeCard_eq_sum_neighbours]
    push_cast
    ring
  rw [step3] at step1
  -- Step 4: commute the `edgeCard`.
  rwa [edgeCard_comm] at step1

end Book

end CGMS

end Red51RedBound

/-!
### `Red_5_1`, the `False`-branch's fact `16`

Lean counterpart of the division step of Isabelle's `Red_5_1`
immediately after `Red_bound` (`Red_Steps.thy` lines 721–728): dividing `Red_bound`
(`red51_red_bound`) through by `|NBX|·|NRY|`.
-/

section Red51Fact16

namespace CGMS

open SimpleGraph

namespace Book

variable (B : Book)

/-- **`Red_5_1`, `False`-branch, fact `16` (pre-`β`-substitution
form).** Lean counterpart of Isabelle's `Red_Steps.thy` lines 721–728:
dividing `Red_bound` (`red51_red_bound`) through by `|NBX|·|NRY|`. -/
theorem red51_fact16 {X Y : Finset B.V} {x : B.V}
    (hNBXpos : 0 < (X.filter (B.Blue.Adj x)).card)
    (hNRYpos : 0 < (Y.filter (B.Red.Adj x)).card)
    (hRedBound :
      genDensity B.Red X Y * (X.filter (B.Blue.Adj x)).card * (Y.filter (B.Red.Adj x)).card +
          B.alpha (B.hgt (genDensity B.Red X Y)) * (X.filter (B.Red.Adj x)).card *
            (Y.filter (B.Red.Adj x)).card + B.weight X Y x * Y.card ≤
        (edgeCard B.Red (X.filter (B.Blue.Adj x)) (Y.filter (B.Red.Adj x)) : ℝ)) :
    genDensity B.Red X Y +
        B.alpha (B.hgt (genDensity B.Red X Y)) * (X.filter (B.Red.Adj x)).card /
          (X.filter (B.Blue.Adj x)).card +
        B.weight X Y x * Y.card /
          ((X.filter (B.Blue.Adj x)).card * (Y.filter (B.Red.Adj x)).card) ≤
      genDensity B.Red (X.filter (B.Blue.Adj x)) (Y.filter (B.Red.Adj x)) := by
  set NBX := X.filter (B.Blue.Adj x) with hNBXdef
  set NRX := X.filter (B.Red.Adj x) with hNRXdef
  set NRY := Y.filter (B.Red.Adj x) with hNRYdef
  set p := genDensity B.Red X Y with hpdef
  set a := B.alpha (B.hgt p) with hadef
  set w := B.weight X Y x with hwdef
  clear_value NBX NRX NRY p a w
  have hNBXposR : (0 : ℝ) < (NBX.card : ℝ) := by exact_mod_cast hNBXpos
  have hNRYposR : (0 : ℝ) < (NRY.card : ℝ) := by exact_mod_cast hNRYpos
  unfold genDensity
  rw [le_div_iff₀ (mul_pos hNBXposR hNRYposR)]
  have expand : (p + a * (NRX.card : ℝ) / NBX.card + w * (Y.card : ℝ) / (NBX.card * NRY.card)) *
      ((NBX.card : ℝ) * NRY.card) = p * NBX.card * NRY.card + a * NRX.card * NRY.card + w *
          Y.card := by
    field_simp
  rw [expand]
  exact hRedBound

end Book

end CGMS

end Red51Fact16

/-!
### `Red_5_7a`, `Red_5_7b`, `Red_5_7c`

Lean counterpart of Isabelle's `Red_5_7a`/`Red_5_7b`/`Red_5_7c`
(`Red_Steps.thy` lines 376–395): three bounds on `alpha (hgt p)`, following directly from the
`qfun`/`hgt`/`alpha` machinery (`Book.thy` lines 259–419).
-/

section Red57

namespace CGMS

namespace Book

variable (B : Book)

/-- **`Red_5_7a`**: `ε/k ≤ alpha (hgt p)`. Lean counterpart of Isabelle's
`Red_5_7a` (`Red_Steps.thy` lines 376–377). -/
theorem eps_div_le_alpha_hgt (p : ℝ) : eps B.k / B.k ≤ B.alpha (B.hgt p) :=
  B.alpha_ge (B.hgt_pos p)

/-- **`Red_5_7b`**: for `p ≥ qfun 0`, `alpha (hgt p) ≤ ε·(p - qfun 0 +
1/k)`. Lean counterpart of Isabelle's `Red_5_7b` (`Red_Steps.thy` lines
379–391). -/
theorem alpha_hgt_le_eps_mul {p : ℝ} (hp : B.qfun 0 ≤ p) :
    B.alpha (B.hgt p) ≤ eps B.k * (p - B.qfun 0 + 1 / B.k) := by
  have hkpos : (0 : ℝ) < (B.k : ℝ) := by exact_mod_cast B.toNoCliques.k_pos
  have hqle : B.qfun (B.hgt p - 1) ≤ p := by
    rcases Nat.eq_zero_or_pos (B.hgt p - 1) with h0 | hpos
    · rw [h0]; exact hp
    · have hlt : B.hgt p - 1 < B.hgt p := by omega
      exact (B.qfun_lt_of_lt_hgt hpos hlt).le
  have heq : B.alpha (B.hgt p) = eps B.k * (B.qfun (B.hgt p - 1) - B.qfun 0 + 1 / B.k) := by
    rw [B.alpha_hgt_eq]
    unfold qfun qfunBase
    field_simp
    ring
  rw [heq]
  exact mul_le_mul_of_nonneg_left (by linarith [hqle]) (eps_nonneg B.k)

/-- **`Red_5_7c`**: for `p ≤ qfun 1`, `alpha (hgt p) = ε/k`. Lean
counterpart of Isabelle's `Red_5_7c` (`Red_Steps.thy` lines 393–395). -/
theorem alpha_hgt_eq_of_le_qfun_one {p : ℝ} (hp : p ≤ B.qfun 1) : B.alpha (B.hgt p) = eps B.k / B.k
    := by
  have hle : B.hgt p ≤ 1 := B.hgt_le_of_qfun_le (by norm_num) hp
  have hge : 1 ≤ B.hgt p := B.hgt_pos p
  have heq1 : B.hgt p = 1 := le_antisymm hle hge
  rw [heq1, B.alpha_eq (by norm_num)]
  simp

end Book

end CGMS

end Red57

/-!
### `Red_5_1`, the `False`-branch's `alpha_le_1`

Lean counterpart of the `qfun 0 ≤ p ∨ p ≤ qfun 1` case split inside the
`False` case of Isabelle's `Red_5_1` (`Red_Steps.thy` lines 729–749): `alpha (hgt p) ≤ 1` at
`p := pseq i` for a red/dboost step `i`, via `Red_5_7b`/`Red_5_7c`
(`alpha_hgt_le_eps_mul`/`alpha_hgt_eq_of_le_qfun_one` above) — a clean, self-contained numeric fact
independent of everything `NBX`/`NRY`-specific in the rest of the
`False` branch.
-/

section Red51AlphaLe1

namespace CGMS

namespace Book

variable (B : Book)

/-- **`alpha (hgt p) ≤ 1`** at `p := pseq i`, for a red or density-boost
step `i`. Lean counterpart of Isabelle's `Red_Steps.thy` lines 729–749. -/
theorem red51_alpha_le_1 {i : ℕ} (hi : i ∈ B.StepClass {StepKind.redStep, .dboostStep}) :
    B.alpha (B.hgt (B.pseq i)) ≤ 1 := by
  have hkpos : (0 : ℝ) < (B.k : ℝ) := by exact_mod_cast B.toNoCliques.k_pos
  have hkR1 : (1 : ℝ) ≤ (B.k : ℝ) := by exact_mod_cast B.toNoCliques.k_pos
  have hnothalted : i ∉ B.StepClass {StepKind.halted} := by
    intro hhalted
    have h1 : B.stepperKind i = .halted := (B.mem_stepClass_singleton_iff .halted i).mp hhalted
    have h2 : B.stepperKind i ∈ ({StepKind.redStep, .dboostStep} : Set StepKind) :=
      B.mem_stepClass_iff.mp hi
    rw [h1] at h2
    exact absurd h2 (by decide)
  by_cases hge : B.qfun 0 ≤ B.pseq i
  · -- Case `qfun 0 ≤ p`, via `Red_5_7b`.
    have hnothalted0 : (0 : ℕ) ∉ B.StepClass {StepKind.halted} :=
      B.stepClass_not_halted hnothalted (Nat.zero_le i)
    have hp0gt : 1 / (B.k : ℝ) < B.p0 := by
      have h := B.not_halted_pee_gt hnothalted0
      rwa [B.pseq_zero] at h
    have hp1 : B.pseq i ≤ 1 := by unfold pseq; exact genDensity_le_one B.Red _ _
    have hp0nn : (0 : ℝ) ≤ B.pseq i := by unfold pseq; exact genDensity_nonneg B.Red _ _
    have heps1 : eps B.k ≤ 1 := eps_le_one (by exact_mod_cast hkR1)
    have h1 : B.pseq i * eps B.k ≤ 1 := by nlinarith [hp1, heps1, hp0nn, eps_nonneg B.k]
    have h2 : eps B.k / (B.k : ℝ) ≤ eps B.k * B.p0 := by
      rw [div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left hp0gt.le (eps_nonneg B.k)
    have hb := B.alpha_hgt_le_eps_mul hge
    rw [B.qfun_zero] at hb
    have hexpand : eps B.k * (B.pseq i - B.p0 + 1 / (B.k : ℝ)) =
        B.pseq i * eps B.k - B.p0 * eps B.k + eps B.k / (B.k : ℝ) := by ring
    rw [hexpand] at hb
    linarith [hb, h1, h2]
  · -- Case `p ≤ qfun 1`, via `Red_5_7c`.
    have hlt : B.pseq i < B.qfun 0 := not_le.mp hge
    have hple1 : B.pseq i ≤ B.qfun 1 := hlt.le.trans (B.qfun_mono (by norm_num))
    have hc := B.alpha_hgt_eq_of_le_qfun_one hple1
    rw [hc]
    have heps1 : eps B.k ≤ 1 := eps_le_one (by exact_mod_cast hkR1)
    have hstep : eps B.k ≤ eps B.k * B.k := le_mul_of_one_le_right (eps_nonneg B.k) hkR1
    have hdiv : eps B.k / (B.k : ℝ) ≤ eps B.k := (div_le_iff₀ hkpos).mpr hstep
    linarith [hdiv, heps1]

end Book

end CGMS

end Red51AlphaLe1

/-!
### `Red_5_1`, the `False`-branch's fact `†` (dagger)

Lean counterpart of Isabelle's `Red_5_1`, the short numeric chain
deriving `k52` (`Red_Steps.thy` lines 565–567) and fact `†`
(`Red_Steps.thy` lines 766–776): `3/k^4 ≤ (1-β)·ε·alpha(hgt p)` where `β := |NBX|/|X|`, from
`Big_Red_5_1`'s own `l^(5/2) ≥ 3/(1-μ)` conjunct (combined with `l ≤
k`), `β ≤ μ` (`card_cvx_Neighbours`), and `Red_5_7a`.
-/

section Red51Dagger

namespace CGMS

namespace Book

variable (B : Book)

/-- **`k52`**: `3/(1-μ) ≤ k^(5/2)`. Lean counterpart of Isabelle's
`Red_Steps.thy` lines 565–567: `Big_Red_5_1`'s own `l^(5/2) ≥ 3/(1-μ)`
conjunct, transported from `l` to `k` via `l ≤ k` and rpow
monotonicity. -/
theorem red51_k52 (big : BigRed51 B.μ B.l) : 3 / (1 - B.μ) ≤ (B.k : ℝ) ^ ((5 : ℝ) / 2) := by
  obtain ⟨-, hl52, -, -, -⟩ := big
  have hlk : (B.l : ℝ) ≤ (B.k : ℝ) := by exact_mod_cast B.l_le_k
  have hl0 : (0 : ℝ) ≤ (B.l : ℝ) := by positivity
  have hmono : (B.l : ℝ) ^ ((5 : ℝ) / 2) ≤ (B.k : ℝ) ^ ((5 : ℝ) / 2) :=
    Real.rpow_le_rpow hl0 hlk (by norm_num)
  linarith [hl52, hmono]

/-- **Fact `†` (dagger)**: `3/k^4 ≤ (1-β)·ε·alpha(hgt p)`, where `β :=
|NBX|/|X|`. Lean counterpart of Isabelle's `Red_Steps.thy` lines
750–751 and 766–776 combined: `k52` plus `β ≤ μ`
(`card_cvx_Neighbours`) plus `Red_5_7a` (`ε/k ≤ alpha(hgt p)`). -/
theorem red51_dagger {X : Finset B.V} {NBX : Finset B.V} (p : ℝ)
    (hXpos : 0 < X.card) (hNBXle : (NBX.card : ℝ) ≤ B.μ * X.card)
    (big : BigRed51 B.μ B.l) :
    3 / (B.k : ℝ) ^ 4 ≤ (1 - (NBX.card : ℝ) / X.card) * eps B.k * B.alpha (B.hgt p) := by
  have hkpos : (0 : ℝ) < (B.k : ℝ) := by exact_mod_cast B.toNoCliques.k_pos
  have hXposR : (0 : ℝ) < (X.card : ℝ) := by exact_mod_cast hXpos
  have hmuOne : (0 : ℝ) < 1 - B.μ := by linarith [B.mu_lt_one]
  have hβleμ : (NBX.card : ℝ) / X.card ≤ B.μ := by
    rw [div_le_iff₀ hXposR]; linarith [hNBXle]
  have hβnonneg : (0 : ℝ) ≤ (NBX.card : ℝ) / X.card := by positivity
  -- `k52`: `3/(1-μ) ≤ k^(5/2)`.
  have hk52 := B.red51_k52 big
  have hk52mul : (3 : ℝ) ≤ (1 - B.μ) * (B.k : ℝ) ^ ((5 : ℝ) / 2) := by
    have := (div_le_iff₀ hmuOne).mp hk52
    linarith [this]
  -- `eps k * eps k * k^3 = k^(5/2)`.
  have heq : eps B.k * eps B.k * (B.k : ℝ) ^ 3 = (B.k : ℝ) ^ ((5 : ℝ) / 2) := by
    unfold eps
    rw [show (B.k : ℝ) ^ 3 = (B.k : ℝ) ^ ((3 : ℝ)) by
          rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast],
      ← Real.rpow_add hkpos, ← Real.rpow_add hkpos]
    norm_num
  -- Step 1: `3/k^4 ≤ (1-μ)·ε²/k`.
  have hstep1 : 3 / (B.k : ℝ) ^ 4 ≤ (1 - B.μ) * (eps B.k * eps B.k) / B.k := by
    have hk4pos : (0 : ℝ) < (B.k : ℝ) ^ 4 := by positivity
    rw [div_le_div_iff₀ hk4pos hkpos]
    calc (3 : ℝ) * B.k ≤ (1 - B.μ) * (B.k : ℝ) ^ ((5 : ℝ) / 2) *
        B.k := by nlinarith [hk52mul, hkpos]
      _ = (1 - B.μ) * (eps B.k * eps B.k * (B.k : ℝ) ^ 3) * B.k := by rw [heq]
      _ = (1 - B.μ) * (eps B.k * eps B.k) * (B.k : ℝ) ^ 4 := by ring
  have hβle1 : (0 : ℝ) ≤ 1 - (NBX.card : ℝ) / X.card := by linarith [hβleμ, B.mu_lt_one]
  -- Step 2: `(1-μ)·ε²/k ≤ (1-β)·ε²/k`.
  have hstep2 : (1 - B.μ) * (eps B.k * eps B.k) / B.k ≤
      (1 - (NBX.card : ℝ) / X.card) * (eps B.k * eps B.k) / B.k := by
    have hnum : (1 - B.μ) * (eps B.k * eps B.k) ≤ (1 - (NBX.card : ℝ) / X.card) *
        (eps B.k * eps B.k) :=
      mul_le_mul_of_nonneg_right (by linarith [hβleμ])
          (mul_nonneg (eps_nonneg B.k) (eps_nonneg B.k))
    rw [div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right hnum (by positivity)
  -- Step 3: `(1-β)·ε²/k ≤ (1-β)·ε·alpha(hgt p)`.
  have hstep3 : (1 - (NBX.card : ℝ) / X.card) * (eps B.k * eps B.k) / B.k ≤
      (1 - (NBX.card : ℝ) / X.card) * eps B.k * B.alpha (B.hgt p) := by
    have hrewrite : (1 - (NBX.card : ℝ) / X.card) * (eps B.k * eps B.k) / B.k =
        ((1 - (NBX.card : ℝ) / X.card) * eps B.k) * (eps B.k / B.k) := by ring
    rw [hrewrite]
    have h7a := B.eps_div_le_alpha_hgt p
    exact mul_le_mul_of_nonneg_left h7a (mul_nonneg hβle1 (eps_nonneg B.k))
  linarith [hstep1, hstep2, hstep3]

end Book

end CGMS

end Red51Dagger

/-!
### `Red_5_1`, the `False`-branch's fact `B`-chain (≡ fact `17`)

Lean counterpart of the five-step `calc` chain inside Isabelle's
`Red_5_1` (`Red_Steps.thy` lines 750–763): fact `B` (`-(3/k^4) ≤ -2/k^4 -
alpha(hgt p)/|X|`, from `|X| > k^4` and `alpha_le_1`) divided by `β :=
|NBX|/|X|` and combined with `Y_NRY`/`Red_5_4`, reaching exactly what
Isabelle names fact `17` once trivially rearranged (adding `p +
((1-β)/β)·alpha(hgt p)` to both sides, which the final assembly does).
-/

section Red51FactBChain

namespace CGMS

namespace Book

variable (B : Book)

/-- **`Red_5_1`, `False`-branch, fact `B`-chain.** Lean counterpart of
Isabelle's `Red_Steps.thy` lines 750–763: with `β := |NBX|/|X|`,
`-(3/(β·k^4)) ≤ weight X Y x·|Y| / (|NBX|·|NRY|) - alpha(hgt p)/|NBX|`. -/
theorem red51_fact_B_chain {X Y : Finset B.V} {x : B.V} {NBX NRY : Finset B.V}
    (hk4 : (B.k : ℝ) ^ 4 < X.card)
    (hY0 : Y.card ≠ 0)
    (hNRYpos : 0 < NRY.card)
    (hXpos : 0 < X.card)
    (hNBXpos : 0 < NBX.card)
    (hYNRY : (Y.card : ℝ) / (2 * B.k) ≤ NRY.card)
    (hRed54 : -(X.card : ℝ) / (B.k : ℝ) ^ 5 ≤ B.weight X Y x)
    (halphale1 : B.alpha (B.hgt (genDensity B.Red X Y)) ≤ 1) :
    -(3 / ((NBX.card : ℝ) / X.card * (B.k : ℝ) ^ 4)) ≤
      B.weight X Y x * (Y.card : ℝ) / ((NBX.card : ℝ) * NRY.card) -
        B.alpha (B.hgt (genDensity B.Red X Y)) / NBX.card := by
  set w := B.weight X Y x with hwdef
  set a := B.alpha (B.hgt (genDensity B.Red X Y)) with hadef
  clear_value w a
  have hNBXposR : (0 : ℝ) < NBX.card := by exact_mod_cast hNBXpos
  have hkpos : (0 : ℝ) < B.k := by exact_mod_cast B.toNoCliques.k_pos
  have hXposR : (0 : ℝ) < X.card := by exact_mod_cast hXpos
  have hNRYposR : (0 : ℝ) < NRY.card := by exact_mod_cast hNRYpos
  have hYposR : (0 : ℝ) < Y.card := by exact_mod_cast Nat.pos_of_ne_zero hY0
  -- clear `Y_NRY` and `Red_5_4` of their divisions
  have hYNRYc : (Y.card : ℝ) ≤ NRY.card * (2 * B.k) := by
    rwa [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * B.k)] at hYNRY
  have hRed54c : -(X.card : ℝ) ≤ w * (B.k : ℝ) ^ 5 := by
    rwa [div_le_iff₀ (by positivity : (0 : ℝ) < (B.k : ℝ) ^ 5)] at hRed54
  -- the core polynomial inequality, after clearing every division
  have hcore : a * NRY.card * (B.k : ℝ) ^ 5 ≤
      w * Y.card * (B.k : ℝ) ^ 5 + 3 * X.card * NRY.card * B.k := by
    have step1 : a * NRY.card * (B.k : ℝ) ^ 5 ≤ NRY.card * (B.k : ℝ) ^ 5 := by
      nlinarith [mul_nonneg (sub_nonneg.2 halphale1) (mul_nonneg hNRYposR.le (by positivity :
        (0 : ℝ) ≤ (B.k : ℝ) ^ 5))]
    nlinarith [mul_le_mul_of_nonneg_right hRed54c hYposR.le,
      mul_le_mul_of_nonneg_left hYNRYc hXposR.le,
      mul_le_mul_of_nonneg_right hk4.le (mul_nonneg hNRYposR.le hkpos.le)]
  -- Clear the target's divisions via a single common-denominator identity.
  rw [← sub_nonneg]
  have hident : w * (Y.card : ℝ) / ((NBX.card : ℝ) * NRY.card) - a / NBX.card -
      -(3 / ((NBX.card : ℝ) / X.card * (B.k : ℝ) ^ 4)) =
      (w * Y.card * (B.k : ℝ) ^ 5 - a * NRY.card * (B.k : ℝ) ^ 5 +
          3 * (X.card : ℝ) * NRY.card * (B.k : ℝ)) /
        ((NBX.card : ℝ) * NRY.card * (B.k : ℝ) ^ 5) := by
    field_simp
    ring
  rw [hident]
  apply div_nonneg
  · linarith [hcore]
  · positivity

end Book

end CGMS

end Red51FactBChain

/-!
### `Red_5_1`, the `False`-branch final assembly

Lean counterpart of the closing lines of the `False` case of Isabelle's
`Red_5_1` (`Red_Steps.thy` lines 764–782): combining fact `16` (`red51_fact16`),
the fact `B`-chain (`red51_fact_B_chain`, ≡ fact `17`), and fact `†`
(`red51_dagger`) to reach `p + (1-ε)·((1-β)/β)·alpha(hgt p) ≤
red_density NBX NRY ∧ β > 0`, where `β := |NBX|/|X|`.
-/

section Red51FalseBranch

namespace CGMS

open SimpleGraph

namespace Book

variable (B : Book)

/-- **`Red_5_1`, `False`-branch, final assembly.** Lean counterpart of
Isabelle's `Red_Steps.thy` lines 764–782: combining fact `16`, the fact
`B`-chain (≡ fact `17`), and fact `†`. -/
theorem red51_false_branch {X Y : Finset B.V} {x : B.V}
    (hNBXne : (X.filter (B.Blue.Adj x)).Nonempty)
    (hXpos : 0 < X.card)
    (hcNRX : (X.filter (B.Red.Adj x)).card =
      (1 - (X.filter (B.Blue.Adj x)).card / (X.card : ℝ)) * X.card - 1)
    (hfact16 :
      genDensity B.Red X Y +
          B.alpha (B.hgt (genDensity B.Red X Y)) * (X.filter (B.Red.Adj x)).card /
            (X.filter (B.Blue.Adj x)).card +
          B.weight X Y x * Y.card /
            ((X.filter (B.Blue.Adj x)).card * (Y.filter (B.Red.Adj x)).card) ≤
        genDensity B.Red (X.filter (B.Blue.Adj x)) (Y.filter (B.Red.Adj x)))
    (hfactBchain :
      -(3 / ((X.filter (B.Blue.Adj x)).card / (X.card : ℝ) * (B.k : ℝ) ^ 4)) ≤
        B.weight X Y x * (Y.card : ℝ) /
            ((X.filter (B.Blue.Adj x)).card * (Y.filter (B.Red.Adj x)).card) -
          B.alpha (B.hgt (genDensity B.Red X Y)) / (X.filter (B.Blue.Adj x)).card)
    (hdagger :
      3 / (B.k : ℝ) ^ 4 ≤
        (1 - (X.filter (B.Blue.Adj x)).card / (X.card : ℝ)) * eps B.k *
          B.alpha (B.hgt (genDensity B.Red X Y))) :
    genDensity B.Red X Y +
        (1 - eps B.k) *
          ((1 - (X.filter (B.Blue.Adj x)).card / (X.card : ℝ)) /
            ((X.filter (B.Blue.Adj x)).card / (X.card : ℝ))) *
          B.alpha (B.hgt (genDensity B.Red X Y)) ≤
      genDensity B.Red (X.filter (B.Blue.Adj x)) (Y.filter (B.Red.Adj x)) ∧
    0 < (X.filter (B.Blue.Adj x)).card / (X.card : ℝ) := by
  set NBX := X.filter (B.Blue.Adj x) with hNBXdef
  set NRX := X.filter (B.Red.Adj x) with hNRXdef
  set NRY := Y.filter (B.Red.Adj x) with hNRYdef
  set p := genDensity B.Red X Y with hpdef
  set a := B.alpha (B.hgt p) with hadef
  set w := B.weight X Y x with hwdef
  set β := (NBX.card : ℝ) / X.card with hβdef
  clear_value NBX NRX NRY p a w
  have hXposR : (0 : ℝ) < (X.card : ℝ) := by exact_mod_cast hXpos
  have hNBXposR : (0 : ℝ) < (NBX.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hNBXne
  have hβpos : 0 < β := by rw [hβdef]; exact div_pos hNBXposR hXposR
  refine ⟨?_, hβpos⟩
  have hNBXeq : (NBX.card : ℝ) = β * X.card := by rw [hβdef]; field_simp
  -- divide fact `†` by `β`
  have hdaggerdiv : 3 / (β * (B.k : ℝ) ^ 4) ≤ (1 - β) * eps B.k * a / β := by
    calc 3 / (β * (B.k : ℝ) ^ 4) = 3 / (B.k : ℝ) ^ 4 * β⁻¹ := by field_simp
      _ ≤ (1 - β) * eps B.k * a * β⁻¹ :=
        mul_le_mul_of_nonneg_right hdagger (inv_nonneg.mpr hβpos.le)
      _ = (1 - β) * eps B.k * a / β := (div_eq_mul_inv _ _).symm
  -- `a·|NRX|/|NBX| + a/|NBX| = a·(1-β)/β`
  have hident : a * NRX.card / NBX.card + a / NBX.card = a * (1 - β) / β := by
    rw [← add_div, ← mul_add_one, hcNRX, hNBXeq,
      div_eq_div_iff (mul_ne_zero hβpos.ne' hXposR.ne') hβpos.ne']
    ring
  have hfinal : a * NRX.card / NBX.card + w * Y.card / (NBX.card * NRY.card) ≥
      (1 - eps B.k) * ((1 - β) / β) * a := by
    have hrw : (1 - eps B.k) * ((1 - β) / β) * a = a * (1 - β) / β - (1 - β) * eps B.k * a / β := by
      field_simp
    rw [hrw, ← hident]
    linarith [hfactBchain, hdaggerdiv]
  linarith [hfact16, hfinal]

end Book

end CGMS

end Red51FalseBranch

/-!
### `Red_5_8`

Lean counterpart of Isabelle's `Red_5_8` (`Red_Steps.thy` lines
397–452): after a degree-regularisation step, every surviving `X`-vertex
still has a decent red-neighbourhood within `Y`.
-/

section Red58

namespace CGMS

open SimpleGraph

namespace Book

variable (B : Book)

/-- **`Red_5_8`**: after a degree-regularisation step, every surviving
`X`-vertex has red-neighbourhood at least `(1-ε^(1/2))·pseq i·card Y`
within `Y`. Lean counterpart of Isabelle's `Red_5_8` (`Red_Steps.thy`
lines 397–452). -/
theorem card_redNeighbour_ge_of_degreeReg {i : ℕ} (hi : i ∈ B.StepClass {StepKind.dregStep}) {x :
    B.V}
    (hx : x ∈ B.xSeq (i + 1)) :
    (1 - eps B.k ^ ((1 : ℝ) / 2)) * B.pseq i * ((B.ySeq (i + 1)).card : ℝ) ≤
      (((B.ySeq (i + 1)).filter (B.Red.Adj x)).card : ℝ) := by
  classical
  have hepspos : 0 < eps B.k := eps_pos B.toNoCliques.k_pos
  obtain ⟨hnt, hEven⟩ := (B.stepperKind_eq_dregStep_iff i).mp
    ((B.mem_stepClass_singleton_iff .dregStep i).mp hi)
  have hXsucc : B.xSeq (i + 1) = B.xDegreeReg (B.xSeq i) (B.ySeq i) := by
    change (B.stepper (i + 1)).1 = B.xDegreeReg (B.stepper i).1 (B.stepper i).2.1
    conv_lhs => unfold stepper
    dsimp only
    split_ifs with hterm'
    · exact absurd hterm' hnt
    · unfold degreeReg
      rfl
  have hYsucc : B.ySeq (i + 1) = B.ySeq i := by
    change (B.stepper (i + 1)).2.1 = (B.stepper i).2.1
    conv_lhs => unfold stepper
    dsimp only
    split_ifs with hterm'
    · rfl
    · unfold degreeReg
      rfl
  rw [hXsucc] at hx
  unfold xDegreeReg at hx
  have hRD : (B.pseq i - eps B.k ^ ((-1 : ℝ) / 2) * B.alpha (B.hgt (B.pseq i))) *
      ((B.ySeq i).card : ℝ) ≤ (((B.ySeq i).filter (B.Red.Adj x)).card : ℝ) :=
    (Finset.mem_filter.mp hx).2
  have hnothalted : i ∉ B.StepClass {StepKind.halted} := fun h => by
    have h1 := (B.mem_stepClass_singleton_iff .dregStep i).mp hi
    rw [(B.mem_stepClass_singleton_iff .halted i).mp h] at h1
    exact absurd h1 (by decide)
  have hp_gt : 1 / (B.k : ℝ) < B.pseq i := B.not_halted_pee_gt hnothalted
  have hexppow : eps B.k ^ ((-1 : ℝ) / 2) * eps B.k = eps B.k ^ ((1 : ℝ) / 2) := by
    rw [← Real.rpow_add_one hepspos.ne']
    norm_num
  have hnn := Real.rpow_nonneg hepspos.le ((-1 : ℝ) / 2)
  have h12 := Real.rpow_nonneg hepspos.le ((1 : ℝ) / 2)
  have hkey : eps B.k ^ ((-1 : ℝ) / 2) * B.alpha (B.hgt (B.pseq i)) ≤
      eps B.k ^ ((1 : ℝ) / 2) * B.pseq i := by
    by_cases hge : B.qfun 0 ≤ B.pseq i
    · have hp0 : 1 / (B.k : ℝ) < B.p0 := by
        simpa [B.pseq_zero] using
          B.not_halted_pee_gt (B.stepClass_not_halted hnothalted (Nat.zero_le i))
      calc eps B.k ^ ((-1 : ℝ) / 2) * B.alpha (B.hgt (B.pseq i))
          ≤ eps B.k ^ ((-1 : ℝ) / 2) * (eps B.k * (B.pseq i - B.qfun 0 + 1 / B.k)) :=
            mul_le_mul_of_nonneg_left (B.alpha_hgt_le_eps_mul hge) hnn
        _ = eps B.k ^ ((1 : ℝ) / 2) * (B.pseq i - B.qfun 0 + 1 / B.k) := by
            rw [← mul_assoc, hexppow]
        _ ≤ eps B.k ^ ((1 : ℝ) / 2) * B.pseq i :=
            mul_le_mul_of_nonneg_left (by rw [B.qfun_zero]; linarith) h12
    · rw [B.alpha_hgt_eq_of_le_qfun_one ((not_le.mp hge).le.trans (B.qfun_mono (by norm_num))),
        ← mul_div_assoc,
        hexppow, div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left hp_gt.le h12
  rw [hYsucc]
  exact (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)).trans hRD

end Book

end CGMS

end Red58

/-!
### `y_neighbours_nonempty_succ`, `y_neighbours_nonempty`

Lean counterpart of Isabelle's `Y_Neighbours_nonempty_Suc`/`Y_
Neighbours_nonempty` (`Red_Steps.thy` lines 454–490), `Red_5_8`'s two
corollaries: a surviving `X`-vertex always keeps at least one red
neighbour in `Y`.
-/

section YNeighboursNonempty

namespace CGMS

open SimpleGraph

namespace Book

variable (B : Book)

/-- **`Yseq i` is nonempty for a not-yet-halted `i`.** A building block
for `y_neighbours_nonempty_succ`, since `pseq i = genDensity Red (Xseq i)
(Yseq i) > 0` (from `not_halted_pee_gt`) forces `Yseq i ≠ ∅`. -/
theorem ySeq_pos_of_not_halted {i : ℕ} (h : i ∉ B.StepClass {StepKind.halted}) :
    0 < (B.ySeq i).card := by
  by_contra hle
  push Not at hle
  have hY0 : B.ySeq i = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hle)
  have hkpos : (0 : ℝ) < (B.k : ℝ) := by exact_mod_cast B.toNoCliques.k_pos
  have hppos : 0 < B.pseq i := lt_trans (by positivity) (B.not_halted_pee_gt h)
  have hp0 : B.pseq i = 0 := by unfold pseq; rw [hY0]; simp
  linarith [hp0, hppos]

/-- **`Y_Neighbours_nonempty_Suc`**: after a degree-regularisation
step, every surviving `X`-vertex has a nonempty red-neighbourhood
within `Y`. Lean counterpart of Isabelle's `Y_Neighbours_nonempty_Suc`
(`Red_Steps.thy` lines 454–473). -/
theorem y_neighbours_nonempty_succ {i : ℕ} (hi : i ∈ B.StepClass {StepKind.dregStep})
    {x : B.V} (hx : x ∈ B.xSeq (i + 1)) (hk2 : 2 ≤ B.k) :
    ((B.ySeq (i + 1)).filter (B.Red.Adj x)).Nonempty := by
  by_contra hcon
  rw [Finset.not_nonempty_iff_eq_empty] at hcon
  have hnothalted : i ∉ B.StepClass {StepKind.halted} := by
    intro hhalted
    have h1 : B.stepperKind i = .dregStep := (B.mem_stepClass_singleton_iff .dregStep i).mp hi
    have h2 : B.stepperKind i = .halted := (B.mem_stepClass_singleton_iff .halted i).mp hhalted
    rw [h1] at h2
    exact absurd h2 (by decide)
  have hkpos : (0 : ℝ) < (B.k : ℝ) := by exact_mod_cast B.toNoCliques.k_pos
  have hppos : 0 < B.pseq i := lt_trans (by positivity) (B.not_halted_pee_gt hnothalted)
  have hYsucc : B.ySeq (i + 1) = B.ySeq i := by
    obtain ⟨hnt, _⟩ := (B.stepperKind_eq_dregStep_iff i).mp
      ((B.mem_stepClass_singleton_iff .dregStep i).mp hi)
    change (B.stepper (i + 1)).2.1 = (B.stepper i).2.1
    conv_lhs => unfold stepper
    dsimp only
    split_ifs with hterm'
    · rfl
    · unfold degreeReg
      rfl
  have hYpos : 0 <
      (B.ySeq (i + 1)).card := by rw [hYsucc]; exact B.ySeq_pos_of_not_halted hnothalted
  have hRD := B.card_redNeighbour_ge_of_degreeReg hi hx
  rw [hcon] at hRD
  simp only [Finset.card_empty, Nat.cast_zero] at hRD
  have heps1 : 1 < B.k := by omega
  have heps01 : eps B.k < 1 := eps_lt_one heps1
  have heps12lt1 : eps B.k ^ ((1 : ℝ) / 2) < 1 :=
    Real.rpow_lt_one (eps_nonneg B.k) heps01 (by norm_num)
  have hYposR : (0 : ℝ) < ((B.ySeq (i + 1)).card : ℝ) := by exact_mod_cast hYpos
  have hpos1 : (0 : ℝ) < 1 - eps B.k ^ ((1 : ℝ) / 2) := by linarith [heps12lt1]
  have hmulpos : (0 : ℝ) < (1 - eps B.k ^ ((1 : ℝ) / 2)) * B.pseq i * ((B.ySeq (i + 1)).card : ℝ) :=
    mul_pos (mul_pos hpos1 hppos) hYposR
  linarith [hRD, hmulpos]

/-- **`Y_Neighbours_nonempty`**: every `X`-vertex reached by a red or
density-boost step has a nonempty red-neighbourhood within `Y`. Lean
counterpart of Isabelle's `Y_Neighbours_nonempty` (`Red_Steps.thy`
lines 475–490). -/
theorem y_neighbours_nonempty {i : ℕ} (hi : i ∈ B.StepClass {StepKind.redStep, .dboostStep})
    {x : B.V} (hx : x ∈ B.xSeq i) (hk2 : 2 ≤ B.k) :
    0 < ((B.ySeq i).filter (B.Red.Adj x)).card := by
  have hiRBS : i ∈ B.StepClass {StepKind.redStep, .bblueStep, .dboostStep} := by
    have hmem := B.mem_stepClass_iff.mp hi
    apply B.mem_stepClass_iff.mpr
    rcases hmem with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr h)
  rcases Nat.eq_zero_or_pos i with hi0 | hipos
  · exfalso
    subst hi0
    have hodd := B.step_odd hiRBS
    exact hodd (by decide)
  · obtain ⟨i', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hipos.ne'
    have hi'dreg : i' ∈ B.StepClass {StepKind.dregStep} := B.dreg_before_step hiRBS
    have hne := B.y_neighbours_nonempty_succ hi'dreg hx hk2
    exact Finset.card_pos.mpr hne

end Book

end CGMS

end YNeighboursNonempty

/-!
### `Red_5_1`'s outer setup block

Lean counterpart of the `obtain`/numeric-setup block opening Isabelle's `Red_5_1` (`Red_Steps.thy`
lines 556–611): every structural and numeric fact the `True`/`False`-branch case split (`red51True`
and `red51_false_branch`) needs as a hypothesis, bundled into one lemma so the top-level `Red_5_1`
assembly doesn't have to re-derive each piece inline.
-/

section Red51Setup

namespace CGMS

open SimpleGraph

namespace Book

variable (B : Book)

/-- **`Red_5_1`'s outer setup block.** Lean counterpart of `Red_Steps.
thy` lines 556–611: at a red/dboost step `i` with `Big_Red_5_1 μ l`,
`256 ≤ k`, `k^4 < |X|`, `cvx i ∈ X`, the `NRX`/`NRY` and `NBX`/`NRY`
disjointness facts, `|NRX| > 0`, `|NRY| > 0`, `|Y| ≠ 0`, and the
`|NRX| + |NBX| = |X| - 1` cardinality split (`X := Xseq i`, `Y := Yseq
i`, `x := cvx i`, `NRX := X.filter (Red.Adj x)`, `NBX := X.filter
(Blue.Adj x)`, `NRY := Y.filter (Red.Adj x)`). -/
theorem red51_setup {i : ℕ} (hi : i ∈ B.StepClass {StepKind.redStep, .dboostStep})
    (big : BigRed51 B.μ B.l) :
    256 ≤ B.k ∧
      (B.k : ℝ) ^ 4 < (B.xSeq i).card ∧
      B.cvx i ∈ B.xSeq i ∧
      Disjoint ((B.xSeq i).filter (B.Red.Adj (B.cvx i))) ((B.ySeq i).filter (B.Red.Adj (B.cvx i))) ∧
      Disjoint ((B.xSeq i).filter (B.Blue.Adj (B.cvx i)))
          ((B.ySeq i).filter (B.Red.Adj (B.cvx i))) ∧
      0 < ((B.xSeq i).filter (B.Red.Adj (B.cvx i))).card ∧
      0 < ((B.ySeq i).filter (B.Red.Adj (B.cvx i))).card ∧
      (B.ySeq i).card ≠ 0 ∧
      ((B.xSeq i).filter (B.Red.Adj (B.cvx i))).card +
          ((B.xSeq i).filter (B.Blue.Adj (B.cvx i))).card = (B.xSeq i).card - 1 := by
  obtain ⟨hlA, hl52, hl144, hbig54, hbig56⟩ := big
  set X := B.xSeq i with hXdef
  set Y := B.ySeq i with hYdef
  set x := B.cvx i with hxdef
  obtain ⟨hnt, hmb⟩ := B.not_term_not_manyBluish_of_red_dboost hi
  have hcentral : B.CentralVertex X x := by
    rw [hxdef, hXdef]; exact B.chooseCentralVx_central hnt hmb
  have hxX : x ∈ X := hcentral.1
  -- `256 ≤ k`.
  have hlpos : (0 : ℝ) < B.l := by exact_mod_cast B.toNoCliques.l_pos
  have hlk : (B.l : ℝ) ≤ B.k := by exact_mod_cast B.l_le_k
  have hkR1 : (1 : ℝ) ≤ B.k := by
    linarith [(by exact_mod_cast B.toNoCliques.l_pos : (1 : ℝ) ≤ B.l)]
  have hk14 : (4 : ℝ) ≤ (B.k : ℝ) ^ ((1 : ℝ) / 4) :=
    hl144.trans (Real.rpow_le_rpow hlpos.le hlk (by norm_num))
  have h256 : (256 : ℝ) ≤ B.k := by
    have h := pow_le_pow_left₀ (by norm_num) hk14 4
    rw [← Real.rpow_natCast ((B.k : ℝ) ^ ((1 : ℝ) / 4)) 4,
      ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ B.k)] at h
    norm_num at h
    exact_mod_cast h
  have hk256 : 256 ≤ B.k := by exact_mod_cast h256
  -- `k^4 < |X|`.
  set R := ramseyNumber ![B.k, (mOf B.l)] with hRdef
  have hRpos : 0 < R :=
    ramseyNumber_pos (by omega) (Nat.ceil_pos.mpr (Real.rpow_pos_of_pos hlpos _))
  have h3 : B.k ^ 6 * R < X.card := by
    refine lt_of_le_of_lt (ramseyNumber_ceil_rpow_ge_pow_mul B hbig56) ?_
    unfold TerminationCondition at hnt
    push Not at hnt
    exact hnt.1
  have hk4X : (B.k : ℝ) ^ 4 < X.card :=
    calc (B.k : ℝ) ^ 4 ≤ (B.k : ℝ) ^ 6 := pow_le_pow_right₀ hkR1 (by norm_num)
      _ ≤ (B.k : ℝ) ^ 6 * R :=
        le_mul_of_one_le_right (by positivity) (by exact_mod_cast hRpos)
      _ < X.card := by exact_mod_cast h3
  -- Disjointness.
  have hXYdisj : Disjoint X Y := (B.validState_stepper i).1.1
  have hdisjNRXNRY : Disjoint (X.filter (B.Red.Adj x)) (Y.filter (B.Red.Adj x)) :=
    (hXYdisj.mono_left (Finset.filter_subset _ _)).mono_right (Finset.filter_subset _ _)
  have hdisjNBXNRY : Disjoint (X.filter (B.Blue.Adj x)) (Y.filter (B.Red.Adj x)) :=
    (hXYdisj.mono_left (Finset.filter_subset _ _)).mono_right (Finset.filter_subset _ _)
  -- `|NRX| > 0`.
  obtain ⟨hNBXle, hNRXge⟩ := B.card_cvx_Neighbours hi
  have hNRXpos : 0 < (X.filter (B.Red.Adj x)).card := by
    have hlX : (B.l : ℝ) ≤ X.card :=
      hlk.trans ((le_self_pow₀ hkR1 (by norm_num)).trans hk4X.le)
    have : (1 - B.μ) * (X.card : ℝ) > 1 := by nlinarith [hlA, B.mu_lt_one]
    exact_mod_cast (by linarith : (0 : ℝ) < (X.filter (B.Red.Adj x)).card)
  -- `|NRY| > 0`.
  have hk2 : 2 ≤ B.k := by omega
  have hNRYpos : 0 < (Y.filter (B.Red.Adj x)).card := by
    rw [hYdef, hxdef]
    exact B.y_neighbours_nonempty hi (by rw [← hXdef]; exact hxX) hk2
  -- `|Y| ≠ 0`.
  have hnothalted : i ∉ B.StepClass {StepKind.halted} := by
    intro hhalted
    have hh1 : B.stepperKind i = .halted := (B.mem_stepClass_singleton_iff .halted i).mp hhalted
    have hh2 : B.stepperKind i ∈ ({StepKind.redStep, .dboostStep} : Set StepKind) :=
      B.mem_stepClass_iff.mp hi
    rw [hh1] at hh2
    exact absurd hh2 (by decide)
  have hY0 : Y.card ≠ 0 := by
    rw [hYdef]; exact (B.ySeq_pos_of_not_halted hnothalted).ne'
  -- `|NRX| + |NBX| = |X| - 1`.
  have hunion := B.filter_red_union_filter_blue (X := X) (x := x)
  have hdisj := B.disjoint_filter_red_filter_blue (X := X) (x := x)
  have hcardunion : (X.filter (B.Red.Adj x)).card + (X.filter (B.Blue.Adj x)).card = X.card -
      1 := by
    have hu1 := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hxX),
      Finset.card_singleton] at hu1
    omega
  exact ⟨hk256, hk4X, hxX, hdisjNRXNRY, hdisjNBXNRY, hNRXpos, hNRYpos, hY0, hcardunion⟩

end Book

end CGMS

end Red51Setup
