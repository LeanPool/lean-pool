/-
Copyright (c) 2026 Brian Sanders. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brian Sanders
-/
module

public import LeanPool.CGMS.FarFromDiagonal.HighDensity
import LeanPool.CGMS.Ramsey.Bounds
import LeanPool.CGMS.Ramsey.Pullback
import LeanPool.CGMS.ForMathlib.Combinatorics
import LeanPool.CGMS.ForMathlib.SimpleGraph

/-!
# Paulson's `Far_9_1`: the main theorem far from the diagonal

Paulson's variant of Theorem 9.1 (`Far_9_1` in Isabelle) bounds the Ramsey number `R(k,l)` by
`exp(-δk+1)·(k+l choose l)` with `δ := γ/20`, `γ := l/(k+l)`, provided `γ ≤ 1/10` and `l` is large
enough. The proof is by contradiction: from a colouring on `RN k l - 1` vertices with no Red
`k`-clique and no Blue `l`-clique (a `NoCliques` bundle) it extracts a cardinality-maximal good
Blue clique `W` (see `CGMS.FarFromDiagonal.GoodCliques`), lets `U` be the common Blue neighbourhood
of `W`, and splits on whether `γ' < γ²` (with `γ' := (l-m)/(k+l-m)`, `m := card W`). In the `True`
branch a Blue `l`-clique is built directly; in the `False` branch the proof recurses into Lemma 9.2
(`false_of_graphDensity_ge_far`) for the `(l-m,k)` instance on the restriction to `U`. This file
proves the two
branches, the preamble of purely arithmetic facts, and the final assembly
`ramseyNumber_le_exp_mul_choose_far`.

This file translates part of the Isabelle theory `Far_From_Diagonal.thy` (lines 297–1697) from
L. C. Paulson's AFP entry *An Exponential Improvement for Diagonal Ramsey*.

## Main declarations

* `CGMS.ramseyNumber_le_exp_mul_choose_far`: Paulson's bound, `RN k l ≤ exp(-δk+1)·(k+l choose l)`.
* `CGMS.far91_preamble`: the arithmetic consequences of the contradiction hypothesis.
* `CGMS.noCliques_of_lt_ramseyNumber`: a `NoCliques` bundle on fewer than `RN k l` vertices.
* `CGMS.NoCliques.far91_true_branch`: the branch `γ' < γ²` of the final case split.
* `CGMS.NoCliques.far91_false_branch`: the branch `γ² ≤ γ'`, recursing into Lemma 9.2.
* `CGMS.far91_gammaPrime_lt_gammaSq_iff`: the case-split condition `γ' < γ²` as a bound on `m`.
* `CGMS.far91_RN_le_choose_sub_m`: the binomial chain giving `card U ≥ RN k (l-m)`.
* `CGMS.Far91Guard`, `CGMS.CloserGuard`: the size thresholds for the hypotheses of Big-type.

## References

* [M. Campos, S. Griffiths, R. Morris and J. Sahasrabudhe, *An exponential improvement for
  diagonal Ramsey*](https://doi.org/10.4007/annals.2026.203.3.4)
* [L. C. Paulson, *An Exponential Improvement for Diagonal Ramsey*, Archive of Formal Proofs,
  2024](https://isa-afp.org/entries/Diagonal_Ramsey.html)
-/

public section

/-!
### `Far_9_1`: the `False` branch

Lean counterpart of `Far_From_Diagonal.thy` lines 332–460 (inside the final `show False` case
split on `γ'<γ²` of `Far_9_1`): the `False` case, recursing into `Far_9_2`
(`false_of_graphDensity_ge_far`) on the
`(l-m,k)` instance via `NoCliques.restrictL`.
-/

section Far91FalseBranch

namespace CGMS

open SimpleGraph

namespace NoCliques

variable (P : NoCliques.{0})

/-- **`Far_9_1`, `False` branch.** Given `¬(γ'<γ²)`, derives `False`
by recursing into `Far_9_2` on the `(l-m,k)` instance. Lean counterpart of
`Far_From_Diagonal.thy` lines 332–460. -/
theorem far91_false_branch {W U : Finset P.V}
    (hUdef : U = Finset.univ.filter (fun v => ∀ w ∈ W, P.Blue.Adj v w))
    (hWgood : P.isGoodClique P.n W)
    (hWmax : ∀ K : Finset P.V, P.isGoodClique P.n K → K.card ≤ W.card)
    (hl9k : 9 * P.l ≤ P.k) (hUcard1 : 1 < U.card)
    (hnum : NumericExpOneTwentieth)
    (hnexp_gt : ((P.k + P.l).choose P.l : ℝ) <
      (P.n : ℝ) * Real.exp ((P.l : ℝ) / ((P.k : ℝ) + P.l) / 20 * P.k))
    (hn2exp_gt : ((P.k + P.l).choose P.l : ℝ) <
      (P.n : ℝ) / 2 * Real.exp ((P.l : ℝ) / ((P.k : ℝ) + P.l) / 20 * P.k))
    (basis : BookBasis) (hp0min91 : basis.p0Min ≤ 1 - (1 / 10) * (1 + 1 / 15))
    (hγ10 : (P.l : ℝ) / ((P.k : ℝ) + P.l) ≤ 1 / 10)
    -- `false_of_graphDensity_ge_far`'s own `Big_Far_9_2`-sourced hypotheses, for the `(l-m,k)`
    -- instance (`γ' := (l-m)/(k+l-m)`), threaded as pass-through parameters:
    (hbook : BookSizeConditions basis P.k)
    (bigX75 :
      BigX75 (((P.l - W.card : ℕ) : ℝ) / ((P.k : ℝ) + ((P.l - W.card : ℕ) : ℝ))) (P.l - W.card))
    (big53 :
      BigRed53 (((P.l - W.card : ℕ) : ℝ) / ((P.k : ℝ) + ((P.l - W.card : ℕ) : ℝ))) (P.l - W.card))
    (hbig41 :
      BigBlue41 (((P.l - W.card : ℕ) : ℝ) / ((P.k : ℝ) + ((P.l - W.card : ℕ) : ℝ))) (P.l - W.card))
    (bigzz81 :
      BigZZ81 (((P.l - W.card : ℕ) : ℝ) / ((P.k : ℝ) + ((P.l - W.card : ℕ) : ℝ))) (P.l - W.card))
    (bigY65B : BigY65Bblue (P.l - W.card))
    (bigX71 :
      BigX71 (((P.l - W.card : ℕ) : ℝ) / ((P.k : ℝ) + ((P.l - W.card : ℕ) : ℝ))) (P.l - W.card))
    (hnum93 :
      BigFar93Numeric (((P.l - W.card : ℕ) : ℝ) / ((P.k : ℝ) + ((P.l - W.card : ℕ) : ℝ))) P.k)
    (hok95b : 0 ≤ okFun95b basis.p0Min P.k +
      (((P.l - W.card : ℕ) : ℝ) / ((P.k : ℝ) + ((P.l - W.card : ℕ) : ℝ))) * P.k / 60)
    (hnumlog : Book.NumericLogBound)
    (hall : ∀ (hnoBlue : ¬ HasBlueClique
        (P.C.pullback (Function.Embedding.subtype (· ∈ U))) (P.l - W.card)) (B : Book.{0}),
      B.toNoCliques = P.restrictL U (P.l - W.card)
          (by omega : P.l - W.card ≤ P.k) hnoBlue →
        B.basis = basis →
        B.μ = (((P.l - W.card : ℕ) : ℝ) / ((P.k : ℝ) + ((P.l - W.card : ℕ) : ℝ))) →
      PhiIneq B.μ B.bigbeta ∧ (1 / (B.k : ℝ) < B.p0 - 3 * eps B.k)) :
    False := by
  have hml : W.card < P.l := P.isGoodClique_card_lt hWgood
  have hl'k : P.l - W.card ≤ P.k := by omega
  set f : ↥U ↪ P.V := (Function.Embedding.subtype (· ∈ U)) with hfdef
  set γ' : ℝ := ((P.l - W.card : ℕ) : ℝ) / ((P.k : ℝ) + ((P.l - W.card : ℕ) : ℝ)) with hγ'def
  set η : ℝ := (1 / 15) * γ' with hηdef
  have hlR : (0 : ℝ) < P.l := by exact_mod_cast (show 0 < P.l by omega)
  have hkR : (0 : ℝ) < P.k := by exact_mod_cast (show 0 < P.k by omega)
  have hklR : (0 : ℝ) < (P.k : ℝ) + P.l := by linarith
  have hWcardR : (W.card : ℝ) < P.l := by exact_mod_cast hml
  have hklmR : (0 : ℝ) < (P.k : ℝ) + ((P.l : ℝ) - W.card) := by linarith
  -- bridge the `ℕ`-cast-subtraction form (matching `restrictL`'s fields exactly) to the
  -- real-subtraction form that `far91_gd_RedU_ge` and `far91_hnV_le` use
  have hgoal_eq : ((P.l - W.card : ℕ) : ℝ) / ((P.k : ℝ) + ((P.l - W.card : ℕ) : ℝ)) =
      ((P.l : ℝ) - W.card) / (((P.k : ℝ) + P.l) - W.card) := by
    rw [Nat.cast_sub hml.le]; ring
  have hγ'leγ : γ' ≤ (P.l : ℝ) / ((P.k : ℝ) + P.l) := by
    rw [hγ'def, hgoal_eq, div_le_div_iff₀ (by linarith) hklR]
    nlinarith [Nat.cast_nonneg (α := ℝ) P.k, Nat.cast_nonneg (α := ℝ) W.card]
  have hγ10' : γ' ≤ 1 / 10 := hγ'leγ.trans hγ10
  have hηnn : (0 : ℝ) ≤ η := by positivity
  have hγ'full : γ' = ((P.l : ℝ) - W.card) / (((P.k : ℝ) + P.l) - W.card) := hgoal_eq
  have hη'full : η = (1 / 15) * (((P.l : ℝ) - W.card) / (((P.k : ℝ) + P.l) - W.card)) := by
    rw [hηdef, hγ'full]
  -- `by_contra` on `HasBlueClique`, matching `restrictL`'s own hypothesis shape
  have hexists : HasBlueClique (P.C.pullback f) (P.l - W.card) := by
    by_contra hnoBlue
    apply (P.restrictL U (P.l - W.card) hl'k hnoBlue).false_of_graphDensity_ge_far basis η hbook
        bigX75 big53
      hbig41 bigzz81 bigY65B bigX71
      (hall hnoBlue) hnum93 hok95b hnumlog
    · -- `gd`
      have hgdR := P.far91_gd_RedU_ge hUdef hWgood hWmax hl9k hUcard1
      rw [← hfdef] at hgdR
      have hRedeq : P.Red.comap f = (P.restrictL U (P.l - W.card) hl'k hnoBlue).Red :=
        (P.restrictL_Red (U := U) (l' := P.l - W.card) (hl'k := hl'k) (hnb := hnoBlue)).symm
      -- both decidability instances are built at their own vertex types
      have hgdeq := @graphDensity_congr _ _ _ _
        (inferInstance : DecidableRel (P.Red.comap f).Adj)
        (inferInstance : DecidableRel (P.restrictL U (P.l - W.card) hl'k hnoBlue).Red.Adj)
        hRedeq
      rw [hgdeq] at hgdR
      rw [restrictL_l, restrictL_k, hgoal_eq, hη'full]
      calc (1 : ℝ) - ((P.l : ℝ) - W.card) / (((P.k : ℝ) + P.l) - W.card) -
            1 / 15 * (((P.l : ℝ) - W.card) / (((P.k : ℝ) + P.l) - W.card))
          = 1 - (((P.l : ℝ) - W.card) / (((P.k : ℝ) + P.l) - W.card) +
              1 / 15 * (((P.l : ℝ) - W.card) / (((P.k : ℝ) + P.l) - W.card))) := by ring
        _ ≤ _ := hgdR
    · -- `hp0MinOK`
      rw [restrictL_l, restrictL_k, hgoal_eq, hη'full]
      nlinarith [hp0min91, hγ'full ▸ hγ10']
    · rw [restrictL_l, restrictL_k]; exact hγ10'
    · exact hηnn
    · rw [restrictL_l, restrictL_k]; exact le_of_eq (by rw [hηdef]; ring)
    · -- `hnV`
      have hcardU : (P.n : ℝ) * uLowerBoundRatio P.l P.k W.card - W.card ≤ (U.card : ℝ) := by
        rw [hUdef]; exact hWgood.2
      have hle := far91_hnV_le hml (by omega : 0 < P.k) hnum hl9k hn2exp_gt hnexp_gt hcardU
      rw [restrictL_l, restrictL_k, restrictL_n, hgoal_eq, show P.k + (P.l - W.card) =
        P.k + P.l - W.card by omega]
      exact hle
  -- extract the actual clique and bridge back to `P.V`
  obtain ⟨s, hs⟩ := hexists
  rw [BlueClique, TopEdgeLabeling.labelGraph_pullback P.C f false] at hs
  have hpush : P.Blue.IsNClique (P.l - W.card) (s.map f) := isNClique_of_isNClique_comap hs
  have hKsub : (s.map f) ⊆ U := by
    intro x hx
    obtain ⟨y, -, rfl⟩ := Finset.mem_map.1 hx
    exact y.property
  have hUW : Disjoint U W := by
    rw [Finset.disjoint_left]
    intro v hvU hvW
    rw [hUdef, Finset.mem_filter] at hvU
    exact P.Blue.irrefl (hvU.2 v hvW)
  exact P.noBlueClique (P.extend_blue_clique hWgood.1 hpush.isClique (hUdef ▸ hKsub)
    (hUW.mono_left hKsub) (by have := hpush.card_eq; omega))

end NoCliques

end CGMS

end Far91FalseBranch

/-!
### `γ' < γ² ↔ l(k+l)/(k+2l) < m`

Lean counterpart of `Far_From_Diagonal.thy` lines 297–304 (inside `Far_9_1`, credited there to
"Bhavik's gamma'_le_gamma_iff"): the case-split condition driving the final assembly of
`Far_9_1`, `γ' < γ²` rephrased as a bound on `m` (`γ := l/(k+l)`, `γ' := (l-m)/(k+l-m)`).
-/

section Far91GammaPrimeSq

namespace CGMS

/-- **`γ' < γ² ↔ l(k+l)/(k+2l) < m`**. Lean counterpart of `Far_From_Diagonal.thy` lines 297–304
(`γ'γ2`/`γ'γ2_iff`), the case-split condition of `Far_9_1`. -/
private theorem far91_gammaPrime_lt_gammaSq_iff {k l m : ℕ} (hml : m < l) (hk : 0 < k) :
    (((l : ℝ) - m) / (((k : ℝ) + l) - m) < ((l : ℝ) / ((k : ℝ) + l)) ^ 2) ↔
      ((l : ℝ) * ((k : ℝ) + l)) / ((k : ℝ) + 2 * l) < (m : ℝ) := by
  have hmR : (m : ℝ) < l := by exact_mod_cast hml
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hlpos : (0 : ℝ) < l := by linarith
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hklR : (0 : ℝ) < (k : ℝ) + l := by linarith
  have hkl2R : (0 : ℝ) < (k : ℝ) + 2 * l := by linarith
  have hdenpos : (0 : ℝ) < (k : ℝ) + l - m := by linarith
  rw [div_pow, div_lt_div_iff₀ hdenpos (by positivity : (0 : ℝ) < ((k : ℝ) + l) ^ 2),
    div_lt_iff₀ hkl2R]
  set X : ℝ := (l : ℝ) * ((k : ℝ) + l) - (m : ℝ) * ((k : ℝ) + 2 * l) with hXdef
  have hident : ((l : ℝ) - m) * ((k : ℝ) + l) ^ 2 - (l : ℝ) ^ 2 * ((k : ℝ) + l - m) =
      (k : ℝ) * X := by rw [hXdef]; ring
  constructor
  · intro h
    have hlt : (k : ℝ) * X < 0 := by rw [← hident]; linarith
    have hXneg : X < 0 := by
      by_contra hX
      push Not at hX
      nlinarith [mul_nonneg hkR.le hX]
    linarith [hXneg]
  · intro h
    have hXneg : X < 0 := by rw [hXdef]; linarith
    have hlt : (k : ℝ) * X < 0 := mul_neg_of_pos_of_neg hkR hXneg
    rw [← hident] at hlt
    linarith

end CGMS

end Far91GammaPrimeSq

/-!
### `Far_9_1` preamble

Lean counterpart of the opening arithmetic of Isabelle's `Far_9_1` (`Far_From_Diagonal.thy`
lines 1228–1266, inside the final theorem): from the by-contradiction assumption
`¬(RN k l ≤ exp(-δk+1)·(k+l choose l))`, it derives every purely arithmetic fact the rest of the
proof needs before the graph-theoretic content (the fresh `NoCliques` witness, the `is_good_clique`
extremal argument, the `q`-induction) begins: `9l ≤ k`, `l ≤ k`, `k > 0`, `k ≥ 27`,
`27 ≤ RN k l`, and the key inequalities `n·exp(δk) > (k+l choose l)` (`nexp_gt`) and the tighter
`(n/2)·exp(δk) > (k+l choose l)` (`n2exp_gt`, needed by the `False` branch) for
`n := RN k l - 1`. Both are derived from the same intermediate `step_b`/`step_c` facts, `n2exp_gt`
simply skipping the final "loosen `n/2` to `n`" step (`step_d`) that `nexp_gt` needs.
-/

section Far91Preamble

namespace CGMS

open SimpleGraph

open Real

/-- **`Far_9_1`'s preamble**: the purely-arithmetic facts derived from the
by-contradiction assumption before the graph-theoretic content of the proof
begins. Lean counterpart of `Far_From_Diagonal.thy` lines 1228–1266. -/
private theorem far91_preamble (l k : ℕ) (hl3 : 3 ≤ l)
    (hγ10 : (l : ℝ) / ((k : ℝ) + l) ≤ 1 / 10)
    (hcon : ¬ (ramseyNumber ![k, l] : ℝ) ≤
      Real.exp (-((l : ℝ) / ((k : ℝ) + l) / 20) * k + 1) * ((k + l).choose l : ℝ)) :
    9 * l ≤ k ∧ l ≤ k ∧ 0 < k ∧ 27 ≤ k ∧ 27 ≤ ramseyNumber ![k, l] ∧
      ramseyNumber ![k, l] - 1 < ramseyNumber ![k, l] ∧
      ((ramseyNumber ![k, l] - 1 : ℕ) : ℝ) *
          Real.exp ((l : ℝ) / ((k : ℝ) + l) / 20 * k) > ((k + l).choose l : ℝ) ∧
      ((ramseyNumber ![k, l] - 1 : ℕ) : ℝ) / 2 *
          Real.exp ((l : ℝ) / ((k : ℝ) + l) / 20 * k) > ((k + l).choose l : ℝ) := by
  set δ : ℝ := (l : ℝ) / ((k : ℝ) + l) / 20 with hδdef
  have hklpos : (0 : ℝ) < (k : ℝ) + l := by positivity
  have l9k : 9 * l ≤ k := by
    have : (9 : ℝ) * l ≤ (k : ℝ) := by
      rw [div_le_iff₀ hklpos] at hγ10
      linarith
    exact_mod_cast this
  have hRN27 : 27 ≤ ramseyNumber ![k, l] :=
    (by omega : 27 ≤ k).trans (le_ramseyNumber_of_two_le (by omega : 2 ≤ l))
  have hRNR : (27 : ℝ) ≤ (ramseyNumber ![k, l] : ℝ) := by exact_mod_cast hRN27
  have hn : ((ramseyNumber ![k, l] - 1 : ℕ) : ℝ) = (ramseyNumber ![k, l] : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]; norm_num
  -- `RN k l / exp 1 < n / 2`, via Mathlib's `exp_one_gt_d9`
  have step12 : (ramseyNumber ![k, l] : ℝ) / Real.exp 1 <
      ((ramseyNumber ![k, l] - 1 : ℕ) : ℝ) / 2 := by
    have := Real.exp_one_gt_d9
    rw [hn, div_lt_div_iff₀ (Real.exp_pos 1) two_pos]
    nlinarith [mul_nonneg (sub_nonneg.2 hRNR) (by linarith : (0 : ℝ) ≤ Real.exp 1 - 2)]
  push Not at hcon
  have hE : 0 < Real.exp (δ * k) := Real.exp_pos _
  have hFE : Real.exp (-δ * k + 1) * Real.exp (δ * k) = Real.exp 1 := by
    rw [← Real.exp_add]; congr 1; ring
  have step_b : ((k + l).choose l : ℝ) <
      (ramseyNumber ![k, l] : ℝ) / Real.exp 1 * Real.exp (δ * k) := by
    rw [div_mul_eq_mul_div, lt_div_iff₀ (Real.exp_pos 1)]
    calc ((k + l).choose l : ℝ) * Real.exp 1
        = (Real.exp (-δ * k + 1) * ((k + l).choose l : ℝ)) * Real.exp (δ * k) := by
          rw [← hFE]; ring
      _ < _ := by gcongr
  have h2 : ((k + l).choose l : ℝ) <
      ((ramseyNumber ![k, l] - 1 : ℕ) : ℝ) / 2 * Real.exp (δ * k) :=
    step_b.trans (mul_lt_mul_of_pos_right step12 hE)
  refine ⟨l9k, by omega, by omega, by omega, hRN27, by omega, ?_, h2⟩
  have := mul_nonneg (Nat.cast_nonneg (ramseyNumber ![k, l] - 1) : (0 : ℝ) ≤ _) hE.le
  linarith

end CGMS

end Far91Preamble

/-!
### `RN k (l-m) + m ≤ (k+l-m).choose(l-m)`

Lean counterpart of the binomial-coefficient chain inside the `True` case of `Far_9_1`
(`Far_From_Diagonal.thy` lines 329–347): `RN_le_choose_strong`, `choose_reduce_nat` (twice),
`binomial_symmetric`, and `m_le_choose` (itself using `binomial_mono`) chained together to show
`card U ≥ RN k (l-m)`.
-/

section Far91RNChooseSubM

namespace CGMS

open SimpleGraph



/-- **`RN k (l-m) + m ≤ (k+l-m).choose(l-m)`**: the binomial-coefficient
chain inside the `True` case of `Far_9_1`, giving `card U ≥ RN k (l-m)` once
combined with the defining inequality of `isGoodClique` for `W` (`cardU`). Lean
counterpart of `Far_From_Diagonal.thy` lines 329–347. -/
private theorem far91_RN_le_choose_sub_m {k l m : ℕ} (hlk : l ≤ k) (hml : m < l) :
    ramseyNumber ![k, (l - m)] + m ≤ (k + l - m).choose (l - m) := by
  set d := l - m with hddef
  have hd1 : 1 ≤ d := by omega
  rw [show k + l - m = k + d by omega]
  -- `RN k d ≤ (k+d-1).choose(d-1)`, via the binomial bound, Pascal and symmetry
  have h1 : ramseyNumber ![k, d] ≤ (k + d - 2).choose (k - 1) := by
    have h := ramseyNumber_le_binomialBound k d
    unfold ramseyBinomialBound Combinatorics.Ramsey.binomialBound at h
    exact h
  have h2 := choose_le_choose_succ_succ (k + d - 2) (k - 1)
  rw [show k + d - 2 + 1 = k + d - 1 by omega, show k - 1 + 1 = k by omega] at h2
  have h3 := Nat.choose_symm (n := k + d - 1) (k := k) (by omega)
  rw [show k + d - 1 - k = d - 1 by omega] at h3
  -- Pascal: `(k+d-1).choose(d-1) + (k+d-1).choose d = (k+d).choose d`
  have h4 := Nat.choose_succ_succ' (k + d - 1) (d - 1)
  rw [show k + d - 1 + 1 = k + d by omega, show d - 1 + 1 = d by omega] at h4
  -- `m ≤ (k+d-1).choose d`
  have h5 : m ≤ (k + d - 1).choose d := by
    rcases Nat.eq_zero_or_pos m with hm0 | hmpos
    · simp [hm0]
    · have hmono := choose_one_le_choose_of_le_half hd1 (by omega : d ≤ (k + d - 1) / 2)
      rw [Nat.choose_one_right] at hmono
      omega
  omega

end CGMS

end Far91RNChooseSubM

/-!
### `n·(1+ξ)^m ≥ (k+l choose l)`, the `True`-case numeric chain

Lean counterpart of `Far_From_Diagonal.thy` lines 306–318 (inside the `True` case of the final
`γ'<γ²` split of `Far_9_1`): from `YKK` (`γ·k ≤ m`) and the already-established `nexp_gt`
(`n·exp(δk) > (k+l choose l)`, a conclusion of `far91_preamble`), it derives
`n·(1+ξ)^m > (k+l choose l)` (`ξ := 1/15`), via `ln1ξ`/`§`/`powerm`.
-/

section Far91TrueBranchPow

namespace CGMS

/-- **`n·(1+ξ)^m > (k+l choose l)`**, the `True`-case numeric chain. Lean
counterpart of `Far_From_Diagonal.thy` lines 306–318 (`ln1ξ`/`§`/`powerm`
plus the final combination with `nexp_gt`). -/
private theorem far91_n_pow_gt_choose {l k m n : ℕ}
    (hnum : NumericExpOneTwentieth)
    (hYKK : ((l : ℝ) / ((k : ℝ) + l)) * k ≤ m)
    (hnexp_gt : ((k + l).choose l : ℝ) <
      (n : ℝ) * Real.exp (((l : ℝ) / ((k : ℝ) + l)) / 20 * k)) :
    ((k + l).choose l : ℝ) < (n : ℝ) * (1 + 1 / 15 : ℝ) ^ m := by
  set γ : ℝ := (l : ℝ) / ((k : ℝ) + l) with hγdef
  have hln : (1 : ℝ) / 20 ≤ Real.log (1 + 1 / 15) :=
    (Real.le_log_iff_exp_le (by norm_num)).2 hnum
  have hsec : γ / 20 * k ≤ (m : ℝ) * Real.log (1 + 1 / 15) := by
    nlinarith [mul_le_mul_of_nonneg_left hln (Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  have hpowerm : Real.exp (γ / 20 * k) ≤ (1 + 1 / 15 : ℝ) ^ m := by
    have := Real.exp_le_exp.mpr hsec
    rwa [Real.exp_natCast_mul, Real.exp_log (by norm_num)] at this
  exact hnexp_gt.trans_le (mul_le_mul_of_nonneg_left hpowerm (Nat.cast_nonneg n))

end CGMS

end Far91TrueBranchPow

/-!
### `n·uLowerBoundRatio l k m > (k+l-m choose(l-m))`

Lean counterpart of `Far_From_Diagonal.thy` lines 319–320 (inside the `True` case of the final
`γ'<γ²` split of `Far_9_1`): the Isabelle `**` step converting the bound
`n·(1+ξ)^m > (k+l choose l)` of `far91_n_pow_gt_choose` into the `uLowerBoundRatio`-phrased form
needed to invoke `far91_RN_le_choose_sub_m`.
-/

section Far91TrueBranchULB

namespace CGMS

/-- **`n·uLowerBoundRatio l k m > (k+l-m choose(l-m))`**. Lean counterpart
of `Far_From_Diagonal.thy` lines 319–320 (Isabelle's `**`). -/
private theorem far91_n_ulb_gt_choose_sub_m {l k m n : ℕ} (hml : m < l)
    (hpow : ((k + l).choose l : ℝ) < (n : ℝ) * (1 + 1 / 15 : ℝ) ^ m) :
    ((k + l - m).choose (l - m) : ℝ) < (n : ℝ) * uLowerBoundRatio l k m := by
  have hPMpos : (0 : ℝ) < ∏ i ∈ Finset.range m, ((l : ℝ) - i) / ((k + l : ℝ) - i) :=
    Finset.prod_pos fun i hi => by
      have : (i : ℝ) < l := by exact_mod_cast (Finset.mem_range.1 hi).trans hml
      exact div_pos (by linarith) (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])
  rw [show ((k + l - m).choose (l - m) : ℝ) = ((k + l).choose l : ℝ) *
      ∏ i ∈ Finset.range m, ((l : ℝ) - i) / ((k + l : ℝ) - i) by
    rw [kl_choose l k m hml]; field_simp]
  unfold uLowerBoundRatio
  linarith [mul_lt_mul_of_pos_right hpow hPMpos]

end CGMS

end Far91TrueBranchULB

/-!
### `Far_9_1`: the `True` branch

Lean counterpart of `Far_From_Diagonal.thy` lines 305–331 (inside the final `show False` case
split on `γ'<γ²` of `Far_9_1`): the `True` case, deriving `card U ≥ RN k (l-m)` and then a Blue
`l`-clique via `red_blue_ramsey`/`extend_blue_clique`, contradicting `noBlueClique`. It assembles
`far91_RN_le_choose_sub_m`, `far91_gammaPrime_lt_gammaSq_iff`, `far91_n_pow_gt_choose` and
`far91_n_ulb_gt_choose_sub_m` into the branch itself.
-/

section Far91TrueBranch

namespace CGMS

open SimpleGraph

namespace NoCliques

variable (P : NoCliques.{0})

/-- **`Far_9_1`, `True` branch.** Given the case-split condition
`γ'<γ²`, derives `False` via `card U ≥ RN k (l-m)` and a Blue `l`-clique
contradicting `noBlueClique`. Lean counterpart of `Far_From_Diagonal.thy`
lines 305–331. -/
theorem far91_true_branch {W U : Finset P.V}
    (hUdef : U = Finset.univ.filter (fun v => ∀ w ∈ W, P.Blue.Adj v w))
    (hWgood : P.isGoodClique P.n W) (hl9k : 9 * P.l ≤ P.k)
    (hgammaP : (((P.l : ℝ) - W.card) / (((P.k : ℝ) + P.l) - W.card) <
        ((P.l : ℝ) / ((P.k : ℝ) + P.l)) ^ 2))
    (hnum : NumericExpOneTwentieth)
    (hnexp_gt : ((P.k + P.l).choose P.l : ℝ) <
      (P.n : ℝ) * Real.exp (((P.l : ℝ) / ((P.k : ℝ) + P.l)) / 20 * P.k)) :
    False := by
  have hml : W.card < P.l := P.isGoodClique_card_lt hWgood
  have hkpos : 0 < P.k := by omega
  have hlR : (0 : ℝ) < P.l := by exact_mod_cast (show 0 < P.l by omega)
  have hkR : (0 : ℝ) < P.k := by exact_mod_cast hkpos
  have hklR : (0 : ℝ) < (P.k : ℝ) + P.l := by linarith
  have hkl2R : (0 : ℝ) < (P.k : ℝ) + 2 * P.l := by linarith
  -- `γ·k ≤ l(k+l)/(k+2l)`: `k(k+2l) ≤ (k+l)²`, i.e. `0 ≤ l²`
  have hle : ((P.l : ℝ) / ((P.k : ℝ) + P.l)) * P.k ≤
      ((P.l : ℝ) * ((P.k : ℝ) + P.l)) / ((P.k : ℝ) + 2 * P.l) := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ hklR hkl2R]
    nlinarith [mul_nonneg (mul_nonneg hlR.le hlR.le) hlR.le]
  have hYKK : ((P.l : ℝ) / ((P.k : ℝ) + P.l)) * P.k ≤ (W.card : ℝ) :=
    hle.trans ((far91_gammaPrime_lt_gammaSq_iff hml hkpos).mp hgammaP).le
  have hulb := far91_n_ulb_gt_choose_sub_m hml (far91_n_pow_gt_choose hnum hYKK hnexp_gt)
  have hcardU : (P.n : ℝ) * uLowerBoundRatio P.l P.k W.card - W.card ≤ (U.card : ℝ) := by
    rw [hUdef]; exact hWgood.2
  have hRNchooseR : ((ramseyNumber ![P.k, (P.l - W.card)] : ℝ) + W.card) ≤
      ((P.k + P.l - W.card).choose (P.l - W.card) : ℝ) := by
    exact_mod_cast far91_RN_le_choose_sub_m (by omega : P.l ≤ P.k) hml
  have hfinal : ramseyNumber ![P.k, (P.l - W.card)] < U.card := by
    have : (ramseyNumber ![P.k, (P.l - W.card)] : ℝ) < (U.card : ℝ) := by linarith
    exact_mod_cast this
  obtain ⟨K, hKsub, hKred | hKblue⟩ := P.red_blue_ramsey (m := P.k) (l := P.l - W.card) (X := U)
    hfinal.le
  · exact P.noRedClique ⟨K, hKred⟩
  · have hUW : Disjoint U W := by
      rw [Finset.disjoint_left]
      intro v hvU hvW
      rw [hUdef, Finset.mem_filter] at hvU
      exact P.Blue.irrefl (hvU.2 v hvW)
    exact P.noBlueClique (P.extend_blue_clique hWgood.1 hKblue.isClique (hUdef ▸ hKsub)
      (hUW.mono_left hKsub) (by rw [hKblue.card_eq]; omega))

end NoCliques

end CGMS

end Far91TrueBranch

/-!
### Bridging `ramseyNumber` and `NoCliques`

Lean counterpart of the bridge that Isabelle's `Far_9_1` needs between the abstract
`RN`/`less_RN_Red_Blue` facts (from the base `Ramsey_Bounds` AFP entry, used in
`Far_From_Diagonal.thy` lines 1228–1697) and the `No_Cliques` locale in which it builds its
`n := RN k l - 1`-vertex witness graph.
-/

section RamseyBridge

namespace CGMS

open SimpleGraph

open CGMS

/-- **A `NoCliques` witness below the Ramsey number.** Lean counterpart of
the existence step inside Isabelle's `Far_9_1` proof (`Far_From_Diagonal.thy`
lines 1274–1277, via `less_RN_Red_Blue`): for `n < ramseyNumber ![k, l]`,
some two-colouring of `Fin n` has neither a red `k`-clique nor a blue
`l`-clique, giving a `NoCliques` bundle with these exact parameters. -/
theorem noCliques_of_lt_ramseyNumber {n k l : ℕ} (hlk : l ≤ k)
    (hn : n < ramseyNumber ![k, l]) :
    ∃ P : NoCliques.{0}, P.n = n ∧ P.k = k ∧ P.l = l := by
  have hnot : ¬ RamseyProperty n k l := not_ramseyProperty_of_lt_ramseyNumber hn
  unfold RamseyProperty at hnot
  push Not at hnot
  obtain ⟨C, hRed, hBlue⟩ := hnot
  exact ⟨NoCliques.mk (V := Fin n) C k l hlk (fun ⟨s, hs⟩ => hRed s hs)
    (fun ⟨s, hs⟩ => hBlue s hs), Fintype.card_fin n, rfl, rfl⟩

end CGMS

end RamseyBridge

/-!
### `Far_9_1`

Lean counterpart of Isabelle's `Far_9_1` (`Far_From_Diagonal.thy` lines 1228–1697), the final
private theorem of that file: `RN k l ≤ exp(-δk+1)·(k+l choose l)` (`δ := γ/20`, `γ := l/(k+l)`),
given
`γ ≤ 1/10` and `Big_Far_9_1 γ l`.
-/

section Far91

namespace CGMS

open SimpleGraph

/-- The size threshold of Isabelle's `Big_Far_9_1 μ l`
(`Far_From_Diagonal.thy` line 1198): `Big_Far_9_2 γ' l'` is only demanded for
`l' ≥ (10/11)·μ·l`. Without such a guard the `∀ m < l` clauses would reach `l' = 1` and
become unsatisfiable. -/
@[expose] noncomputable def Far91Guard (l k : ℕ) : ℝ := (10 / 11) * ((l : ℝ) / ((k : ℝ) + l)) * l

/-- The size threshold of Isabelle's `Big101c`/`Big101d` (`Closer_To_Diagonal.thy`
lines 239–241, `l' ≥ ⌊2/5·l⌋`, composed with `Big_Far_9_1`'s `(10/11)·γ0·l'` and
`γ0 = min γ 0.07`): `(10/11)·γ0·(2/5)·l = (4/11)·γ0·l`. -/
@[expose] noncomputable def CloserGuard (l k : ℕ) : ℝ :=
  (4 / 11) * min ((l : ℝ) / ((k : ℝ) + l)) (7 / 100) * l

/-- In `ramseyNumber_le_exp_mul_choose_far`'s false branch (`γ² ≤ γ'`), the extremal clique leaves
`l - m ≥ (10/11)·γ·l` (Isabelle, `Far_From_Diagonal.thy` lines 1664–1670). -/
private theorem far91Guard_le_of_not_lt (l k m : ℕ) (hm : m < l)
    (hγ10 : (l : ℝ) / ((k : ℝ) + l) ≤ 1 / 10)
    (hcase : ¬ (((l : ℝ) - m) / (((k : ℝ) + l) - m) < ((l : ℝ) / ((k : ℝ) + l)) ^ 2)) :
    Far91Guard l k ≤ ((l - m : ℕ) : ℝ) := by
  have hmR : (m : ℝ) < l := by exact_mod_cast hm
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have hlpos : (0 : ℝ) < l := by linarith
  have hklpos : (0 : ℝ) < (k : ℝ) + l := by linarith
  have hkmpos : (0 : ℝ) < ((k : ℝ) + l) - m := by linarith
  set γ : ℝ := (l : ℝ) / ((k : ℝ) + l) with hγdef
  have hγ0 : 0 ≤ γ := by rw [hγdef]; positivity
  have hγk : γ * ((k : ℝ) + l) = l := by rw [hγdef]; field_simp
  have hγ2 : γ ^ 2 * ((k : ℝ) + l) = γ * l := by rw [pow_two, mul_assoc, hγk]
  have h := not_lt.mp hcase
  rw [le_div_iff₀ hkmpos] at h
  have h2 : (1 - γ) * ((1 + γ) * m - l) ≤ 0 := by nlinarith [h, hγ2]
  have h1 : (1 + γ) * m ≤ l := by
    by_contra hneg
    push Not at hneg
    have : 0 < (1 - γ) * ((1 + γ) * m - l) := mul_pos (by linarith) (by linarith)
    linarith
  unfold Far91Guard
  rw [← hγdef, Nat.cast_sub hm.le]
  nlinarith [mul_nonneg (sub_nonneg.mpr hmR.le) (sub_nonneg.mpr hγ10), h1]


open Classical in
/-- **`Far_9_1`**: `RN k l ≤ exp(-δk+1)·(k+l choose l)` for `δ := l/(k+l)/20`. Lean counterpart of
Isabelle's `Far_From_Diagonal.thy` lines 1228–1697. -/
theorem ramseyNumber_le_exp_mul_choose_far (l k : ℕ) (hl3 : 3 ≤ l)
    (hγ10 : (l : ℝ) / ((k : ℝ) + l) ≤ 1 / 10)
    (basis : BookBasis) (hp0min91 : basis.p0Min ≤ 1 - (1 / 10) * (1 + 1 / 15))
    (hnum : NumericExpOneTwentieth) (hnumlog : Book.NumericLogBound)
    (hbook : BookSizeConditions basis k)
    -- `Big_Far_9_2`-sourced hypotheses depending on the
    -- (internally-chosen, unknown in advance) instance `l' := l - m`:
    (hbigX75 : ∀ m, m < l → Far91Guard l k ≤ ((l - m : ℕ) : ℝ) →
      BigX75 (((l - m : ℕ) : ℝ) / ((k : ℝ) + ((l - m : ℕ) : ℝ))) (l - m))
    (hbig53 : ∀ m, m < l → Far91Guard l k ≤ ((l - m : ℕ) : ℝ) →
      BigRed53 (((l - m : ℕ) : ℝ) / ((k : ℝ) + ((l - m : ℕ) : ℝ))) (l - m))
    (hbig41 : ∀ m, m < l → Far91Guard l k ≤ ((l - m : ℕ) : ℝ) →
      BigBlue41 (((l - m : ℕ) : ℝ) / ((k : ℝ) + ((l - m : ℕ) : ℝ))) (l - m))
    (hbigzz81 : ∀ m, m < l → Far91Guard l k ≤ ((l - m : ℕ) : ℝ) →
      BigZZ81 (((l - m : ℕ) : ℝ) / ((k : ℝ) + ((l - m : ℕ) : ℝ))) (l - m))
    (hbigY65B : ∀ m, m < l → Far91Guard l k ≤ ((l - m : ℕ) : ℝ) → BigY65Bblue (l - m))
    (hbigX71 : ∀ m, m < l → Far91Guard l k ≤ ((l - m : ℕ) : ℝ) →
      BigX71 (((l - m : ℕ) : ℝ) / ((k : ℝ) + ((l - m : ℕ) : ℝ))) (l - m))
    (hnum93 : ∀ m, m < l → Far91Guard l k ≤ ((l - m : ℕ) : ℝ) →
      BigFar93Numeric (((l - m : ℕ) : ℝ) / ((k : ℝ) + ((l - m : ℕ) : ℝ))) k)
    (hok95b : ∀ m, m < l → Far91Guard l k ≤ ((l - m : ℕ) : ℝ) → 0 ≤ okFun95b basis.p0Min k +
      (((l - m : ℕ) : ℝ) / ((k : ℝ) + ((l - m : ℕ) : ℝ))) * k / 60)
    (hall : ∀ m, m < l → Far91Guard l k ≤ ((l - m : ℕ) : ℝ) → ∀ B : Book.{0}, B.basis = basis →
        B.k = k → B.l = l - m →
        B.μ = (((l - m : ℕ) : ℝ) / ((k : ℝ) + ((l - m : ℕ) : ℝ))) →
      PhiIneq B.μ B.bigbeta ∧ (1 / (B.k : ℝ) < B.p0 - 3 * eps B.k)) :
    (ramseyNumber ![k, l] : ℝ) ≤
      Real.exp (-((l : ℝ) / ((k : ℝ) + l) / 20) * k + 1) * ((k + l).choose l : ℝ) := by
  by_contra hcon
  obtain ⟨l9k, hlek, hkpos, hk27, hRN27, hnlt, hnexp_gt0, hn2exp_gt0⟩ :=
    far91_preamble l k hl3 hγ10 hcon
  obtain ⟨P, hPn, rfl, rfl⟩ := noCliques_of_lt_ramseyNumber hlek hnlt
  have hnexp_gt : ((P.k + P.l).choose P.l : ℝ) <
      (P.n : ℝ) * Real.exp ((P.l : ℝ) / ((P.k : ℝ) + P.l) / 20 * P.k) := by
    rw [hPn]; exact hnexp_gt0
  have hn2exp_gt : ((P.k + P.l).choose P.l : ℝ) <
      (P.n : ℝ) / 2 * Real.exp ((P.l : ℝ) / ((P.k : ℝ) + P.l) / 20 * P.k) := by
    rw [hPn]; exact hn2exp_gt0
  obtain ⟨W, hWgood, hWmax⟩ := P.exists_max_isGoodClique (le_refl P.n)
  set U : Finset P.V := Finset.univ.filter (fun v => ∀ w ∈ W, P.Blue.Adj v w) with hUdef
  have hml : W.card < P.l := P.isGoodClique_card_lt hWgood
  have hcardU : (P.n : ℝ) * uLowerBoundRatio P.l P.k W.card - W.card ≤ (U.card : ℝ) := by
    rw [hUdef]; exact hWgood.2
  have hUcard1 : 1 < U.card := by
    have := far91_cardU_gt l9k hml hnum hcardU hnexp_gt
    have : (1 : ℝ) < (U.card : ℝ) := by linarith [(Nat.cast_nonneg P.l : (0 : ℝ) ≤ P.l)]
    exact_mod_cast this
  by_cases hcase : (((P.l : ℝ) - W.card) / (((P.k : ℝ) + P.l) - W.card) <
      ((P.l : ℝ) / ((P.k : ℝ) + P.l)) ^ 2)
  · exact P.far91_true_branch hUdef hWgood l9k hcase hnum hnexp_gt
  · -- `False` branch: instantiate the `∀ m` hypotheses at `m := W.card`
    have hguard := far91Guard_le_of_not_lt P.l P.k W.card hml hγ10 hcase
    exact P.far91_false_branch hUdef hWgood hWmax l9k hUcard1 hnum hnexp_gt hn2exp_gt
      basis hp0min91 hγ10 hbook (hbigX75 W.card hml hguard) (hbig53 W.card hml hguard)
      (hbig41 W.card hml hguard) (hbigzz81 W.card hml hguard)
      (hbigY65B W.card hml hguard) (hbigX71 W.card hml hguard)
      (hnum93 W.card hml hguard) (hok95b W.card hml hguard) hnumlog
      (fun _ B hBP hBb hBμ => hall W.card hml hguard B hBb (by rw [hBP]; rfl)
        (by rw [hBP]; rfl) hBμ)

end CGMS

end Far91
