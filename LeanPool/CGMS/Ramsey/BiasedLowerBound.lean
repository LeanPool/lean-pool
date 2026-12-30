/-
Copyright (c) 2026 Brian Sanders. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brian Sanders
-/
module

public import LeanPool.FiniteRamsey.RamseyNumber
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import LeanPool.CGMS.Ramsey.BiasedFirstMoment
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Data.Nat.Choose.Bounds

/-!
# A biased first-moment lower bound for Ramsey numbers

Colour each edge of `K_n` red independently with probability `p` and blue otherwise.  If the
expected number of red `k`-cliques plus blue `l`-cliques is below `1`, some colouring has neither,
so `n < R(k, l)`.  The argument is the finite counting form of this first-moment bound: the
probability is approximated by a rational `a / M`, a colouring with values in `Fin M` is counted
(`CGMS.Ramsey.BiasedFirstMoment`), and continuity passes from the rational to the real bound.

## Main declarations

* `SimpleGraph.lt_ramseyNumber_of_biased_choose`: if
  `n.choose k * p ^ k.choose 2 + n.choose l * (1 - p) ^ l.choose 2 < 1` with `0 < p < 1`, then
  `n < ramseyNumber ![k, l]`.
* `SimpleGraph.lt_ramseyNumber_of_biased`: the choose-free form, with `n ^ k * p ^ (k ^ 2 / 4)`
  and `n ^ l * exp (-p * l ^ 2 / 4)` in place of the binomial terms.

## Implementation notes

The statements are in the vocabulary of `LeanPool.FiniteRamsey.RamseyNumber`: the conclusion is
`n < ramseyNumber ![k, l]`, proved by exhibiting a `TwoColoring (Fin n)` with no red `k`-clique
and no blue `l`-clique.

## Provenance

`lt_ramseyNumber_of_biased_choose` restates `Ramsey_number_lower_gen` of L. C. Paulson's Archive
of Formal Proofs entry `Ramsey_Bounds`, and `lt_ramseyNumber_of_biased` restates
`Ramsey_number_lower_simple` of `Red_Steps.thy` in the entry `Diagonal_Ramsey`, where it is
credited to Bhavik Mehta. See the file `NOTICE`.

## References

* [P. Erdős, *Some remarks on the theory of
  graphs*](https://doi.org/10.1090/S0002-9904-1947-08785-1)
* [L. C. Paulson, *Ramsey Number Bounds*, Archive of Formal Proofs,
  2024](https://isa-afp.org/entries/Ramsey_Bounds.html)
-/

public section

namespace SimpleGraph

/-- The `TwoColoring` read off a biased colouring: an edge is red if its value is below `a`. -/
private noncomputable def biasedColoring {n M : ℕ} (a : ℕ) (ω : Sym2 (Fin n) → Fin M) :
    TwoColoring (Fin n) :=
  fun e => decide ((ω e.val : ℕ) < a)

private theorem biasedColoring_adj_true {n M a : ℕ} {ω : Sym2 (Fin n) → Fin M} {x y : Fin n} :
    ((biasedColoring a ω).labelGraph true).Adj x y ↔ x ≠ y ∧ (ω s(x, y) : ℕ) < a := by
  rw [TopEdgeLabeling.labelGraph_adj]
  simp [EdgeLabeling.get, biasedColoring]

private theorem biasedColoring_adj_false {n M a : ℕ} {ω : Sym2 (Fin n) → Fin M} {x y : Fin n} :
    ((biasedColoring a ω).labelGraph false).Adj x y ↔ x ≠ y ∧ a ≤ (ω s(x, y) : ℕ) := by
  rw [TopEdgeLabeling.labelGraph_adj]
  simp [EdgeLabeling.get, biasedColoring]

/-- A good biased colouring gives a lower bound on the Ramsey number. -/
private theorem lt_ramseyNumber_of_biased_coloring {n k l M a : ℕ} (ω : Sym2 (Fin n) → Fin M)
    (hred : ∀ S : Finset (Fin n), S.card = k → ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ a ≤ (ω s(x, y) : ℕ))
    (hblue : ∀ S : Finset (Fin n), S.card = l → ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ (ω s(x, y) : ℕ) < a) :
    n < ramseyNumber ![k, l] := by
  refine not_le.mp (mt ramseyProperty_iff_ramseyNumber_le.mpr fun h => ?_)
  rcases h (biasedColoring a ω) with ⟨t, ht⟩ | ⟨t, ht⟩
  · obtain ⟨x, hx, y, hy, hxy, hge⟩ := hred t ht.card_eq
    have hlt := (biasedColoring_adj_true.mp (ht.isClique hx hy hxy)).2
    omega
  · obtain ⟨x, hx, y, hy, hxy, hlt⟩ := hblue t ht.card_eq
    have hge := (biasedColoring_adj_false.mp (ht.isClique hx hy hxy)).2
    omega

/-- The edge count `Fintype.card (Sym2 (Fin n))` of the first-moment space is `(n + 1).choose 2`,
as the diagonal pairs are included. -/
private theorem card_sym2_fin (n : ℕ) : Fintype.card (Sym2 (Fin n)) = (n + 1).choose 2 := by
  have huniv : (Finset.univ : Finset (Fin n)).sym2 = (Finset.univ : Finset (Sym2 (Fin n))) := by
    ext e
    simp
  rw [← Finset.card_univ (α := Sym2 (Fin n)), ← huniv, Finset.card_sym2, Finset.card_univ,
    Fintype.card_fin]

/-- Cancelling the shared factor `M ^ c`: `(a / M) ^ c * M ^ e = a ^ c * M ^ (e - c)` for
`c ≤ e`. -/
private theorem frac_pow_mul_pow {a c e M : ℕ} (hc : c ≤ e) (hM : (M : ℝ) ≠ 0) :
    ((a : ℝ) / M) ^ c * (M : ℝ) ^ e = (a : ℝ) ^ c * (M : ℝ) ^ (e - c) := by
  obtain ⟨d, rfl⟩ := Nat.le.dest hc
  rw [Nat.add_sub_cancel_left, pow_add, div_pow]
  field_simp

/-- A real first-moment term casts exactly to its natural-number form, either because the
exponent fits or because the coefficient vanishes. -/
private theorem real_term_cast_eq {m c edges M a : ℕ} (hM : (M : ℝ) ≠ 0)
    (h : c ≤ edges ∨ m = 0) :
    (m : ℝ) * ((a : ℝ) / M) ^ c * (M : ℝ) ^ edges =
      ((m * a ^ c * M ^ (edges - c) : ℕ) : ℝ) := by
  rcases h with hc | hm
  · push_cast
    rw [mul_assoc, frac_pow_mul_pow hc hM]
    ring
  · simp [hm]

/-- The first-moment space has at least `k.choose 2` edges unless there are no `k`-subsets. -/
private theorem choose_two_le_card_sym2_or (n k : ℕ) :
    k.choose 2 ≤ Fintype.card (Sym2 (Fin n)) ∨ n.choose k = 0 := by
  rw [card_sym2_fin]
  rcases lt_or_ge (n + 1) k with hk | hk
  · exact Or.inr (Nat.choose_eq_zero_of_lt (by omega))
  · exact Or.inl (Nat.choose_le_choose 2 hk)

/-- The natural-number first-moment bound for the rational probability `⌊p * M⌋ / M`, derived from
the real bound by continuity in `p`. -/
private theorem exists_nat_bound {n k l : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (h : (n.choose k : ℝ) * p ^ (k.choose 2) + (n.choose l : ℝ) * (1 - p) ^ (l.choose 2) < 1) :
    ∃ M a : ℕ, a ≤ M ∧
      n.choose k * a ^ (k.choose 2) * M ^ (Fintype.card (Sym2 (Fin n)) - k.choose 2) +
        n.choose l * (M - a) ^ (l.choose 2) *
          M ^ (Fintype.card (Sym2 (Fin n)) - l.choose 2) < M ^ Fintype.card (Sym2 (Fin n)) := by
  have hfcont : Continuous (fun x : ℝ => (n.choose k : ℝ) * x ^ (k.choose 2) +
      (n.choose l : ℝ) * (1 - x) ^ (l.choose 2)) := by fun_prop
  have htendM : Filter.Tendsto (fun M : ℕ => (⌊p * (M : ℝ)⌋₊ : ℝ) / (M : ℝ))
      Filter.atTop (nhds p) :=
    (tendsto_nat_floor_mul_div_atTop hp0.le).comp tendsto_natCast_atTop_atTop
  have hev := ((hfcont.tendsto p).comp htendM).eventually_lt_const h
  obtain ⟨M, hMlt, hM1⟩ := (hev.and (Filter.eventually_atTop.2 ⟨1, fun M hM => hM⟩)).exists
  dsimp only [Function.comp] at hMlt
  set a := ⌊p * (M : ℝ)⌋₊ with hadef
  have hMR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM1
  have hMR' : (M : ℝ) ≠ 0 := hMR.ne'
  have haM : (a : ℝ) ≤ p * (M : ℝ) := Nat.floor_le (by positivity)
  have haMle : a ≤ M := by
    have hle1 : p * (M : ℝ) ≤ (M : ℝ) := by
      nlinarith [mul_lt_mul_of_pos_right hp1 hMR]
    exact_mod_cast haM.trans hle1
  have hcast : ((M - a : ℕ) : ℝ) = (M : ℝ) - (a : ℝ) := Nat.cast_sub haMle
  have heq : (1 : ℝ) - (a : ℝ) / M = ((M : ℝ) - a) / M := by field_simp
  rw [heq] at hMlt
  have hmulE := mul_lt_mul_of_pos_right hMlt (pow_pos hMR (Fintype.card (Sym2 (Fin n))))
  rw [one_mul, add_mul] at hmulE
  have heqk : (n.choose k : ℝ) * ((a : ℝ) / M) ^ (k.choose 2) *
        (M : ℝ) ^ Fintype.card (Sym2 (Fin n)) =
      ((n.choose k * a ^ (k.choose 2) *
        M ^ (Fintype.card (Sym2 (Fin n)) - k.choose 2) : ℕ) : ℝ) :=
    real_term_cast_eq hMR' (choose_two_le_card_sym2_or n k)
  have heql : (n.choose l : ℝ) * (((M : ℝ) - a) / M) ^ (l.choose 2) *
        (M : ℝ) ^ Fintype.card (Sym2 (Fin n)) =
      ((n.choose l * (M - a) ^ (l.choose 2) *
        M ^ (Fintype.card (Sym2 (Fin n)) - l.choose 2) : ℕ) : ℝ) := by
    have hthis := real_term_cast_eq (m := n.choose l) (a := M - a) hMR'
      (choose_two_le_card_sym2_or n l)
    rwa [hcast] at hthis
  rw [heqk, heql] at hmulE
  refine ⟨M, a, haMle, ?_⟩
  have hR : ((n.choose k * a ^ (k.choose 2) *
        M ^ (Fintype.card (Sym2 (Fin n)) - k.choose 2) +
      n.choose l * (M - a) ^ (l.choose 2) *
        M ^ (Fintype.card (Sym2 (Fin n)) - l.choose 2) : ℕ) : ℝ) <
      ((M ^ Fintype.card (Sym2 (Fin n)) : ℕ) : ℝ) := by
    push_cast
    push_cast at hmulE
    linarith [hmulE]
  exact_mod_cast hR

/-- **Biased first-moment lower bound.**  If `0 < p < 1` and
`n.choose k * p ^ k.choose 2 + n.choose l * (1 - p) ^ l.choose 2 < 1`, then
`n < ramseyNumber ![k, l]`: colouring each edge red with probability `p` leaves in expectation
fewer than one red `k`-clique and blue `l`-clique. -/
theorem lt_ramseyNumber_of_biased_choose (n k l : ℕ) (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    (h : (n.choose k : ℝ) * p ^ (k.choose 2) + (n.choose l : ℝ) * (1 - p) ^ (l.choose 2) < 1) :
    n < ramseyNumber ![k, l] := by
  obtain ⟨M, a, ha, hnat⟩ := exists_nat_bound hp0 hp1 h
  obtain ⟨ω, hred, hblue⟩ := exists_biased_coloring k l M a ha hnat
  exact lt_ramseyNumber_of_biased_coloring ω hred hblue

/-- Crude bound `n.choose r ≤ n ^ r`. -/
private theorem choose_le_pow_self (n r : ℕ) : (n.choose r : ℝ) ≤ (n : ℝ) ^ r :=
  (Nat.choose_le_pow_div r n).trans
    (div_le_self (by positivity)
      (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr r.factorial_ne_zero))

/-- The red term is dominated: `n.choose k * p ^ k.choose 2 ≤ n ^ k * p ^ (k ^ 2 / 4)`. -/
private theorem red_term_le {n k : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hk : 1 < k) :
    (n.choose k : ℝ) * p ^ (k.choose 2) ≤ (n : ℝ) ^ k * p ^ ((k : ℝ) ^ 2 / 4) := by
  have h2 : p ^ (k.choose 2) ≤ p ^ ((k : ℝ) ^ 2 / 4) := by
    rw [← Real.rpow_natCast p (k.choose 2)]
    apply Real.rpow_le_rpow_of_exponent_ge hp0 hp1.le
    rw [Nat.cast_choose_two]
    have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    nlinarith [hk2]
  calc (n.choose k : ℝ) * p ^ (k.choose 2)
      ≤ (n : ℝ) ^ k * p ^ (k.choose 2) :=
        mul_le_mul_of_nonneg_right (choose_le_pow_self n k) (by positivity)
    _ ≤ (n : ℝ) ^ k * p ^ ((k : ℝ) ^ 2 / 4) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)

/-- The exponential estimate `(1 - p) ^ l.choose 2 ≤ exp (-p * l ^ 2 / 4)` for `2 ≤ l`. -/
private theorem pow_choose_le_exp {l : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hl : 1 < l) :
    (1 - p) ^ (l.choose 2) ≤ Real.exp (-p * (l : ℝ) ^ 2 / 4) := by
  have hlog : Real.log (1 - p) ≤ -p := by
    linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 - p by linarith)]
  have hl2 : (2 : ℝ) ≤ l := by exact_mod_cast hl
  have key : Real.log (1 - p) * (l.choose 2 : ℝ) ≤ -p * (l : ℝ) ^ 2 / 4 := by
    have := mul_le_mul_of_nonneg_right hlog (Nat.cast_nonneg (α := ℝ) (l.choose 2))
    rw [Nat.cast_choose_two] at this ⊢
    nlinarith [mul_nonneg (mul_nonneg hp0.le (by linarith : (0 : ℝ) ≤ l)) (sub_nonneg.2 hl2)]
  rw [← Real.rpow_natCast (1 - p) (l.choose 2),
    Real.rpow_def_of_pos (show (0 : ℝ) < 1 - p by linarith)]
  exact Real.exp_le_exp.mpr key

/-- **Choose-free biased first-moment lower bound.**  If `0 < p < 1`, `1 < k`, `1 < l` and
`n ^ k * p ^ (k ^ 2 / 4) + n ^ l * exp (-p * l ^ 2 / 4) < 1`, then `n < ramseyNumber ![k, l]`. -/
theorem lt_ramseyNumber_of_biased (n k l : ℕ) (p : ℝ)
    (hbound : (n : ℝ) ^ k * p ^ ((k : ℝ) ^ 2 / 4) +
        (n : ℝ) ^ l * Real.exp (-p * (l : ℝ) ^ 2 / 4) < 1)
    (hp0 : 0 < p) (hp1 : p < 1) (hk : 1 < k) (hl : 1 < l) :
    n < ramseyNumber ![k, l] := by
  refine lt_ramseyNumber_of_biased_choose n k l p hp0 hp1 ?_
  have hblue : (n.choose l : ℝ) * (1 - p) ^ (l.choose 2) ≤
      (n : ℝ) ^ l * Real.exp (-p * (l : ℝ) ^ 2 / 4) :=
    calc (n.choose l : ℝ) * (1 - p) ^ (l.choose 2)
        ≤ (n : ℝ) ^ l * (1 - p) ^ (l.choose 2) :=
          mul_le_mul_of_nonneg_right (choose_le_pow_self n l)
            (pow_nonneg (by linarith) _)
      _ ≤ (n : ℝ) ^ l * Real.exp (-p * (l : ℝ) ^ 2 / 4) :=
          mul_le_mul_of_nonneg_left (pow_choose_le_exp hp0 hp1 hl) (by positivity)
  linarith [hbound, red_term_le (n := n) hp0 hp1 hk, hblue]

end SimpleGraph
