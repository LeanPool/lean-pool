/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.PositiveWord
public import LeanPool.Hilbert16.Paper.Template
public import LeanPool.Hilbert16.Paper.RootCertification
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import LeanPool.Hilbert16.Proof.Seed
public import LeanPool.Hilbert16.Proof.Compiler
public import LeanPool.Hilbert16.Proof.TerminalClosure
public import LeanPool.Hilbert16.Proof.AnalyticFamily.Nondegenerate

/-!
# Iterating the template compiler and closing at a finite depth

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §4.2, lines 412–415
and 429–436; the compiler and closure in §1.2, lines 90–100, and §3.3, lines 362–379.
DAG node: `A02_Iteration`.

The two natural budgets are explicit data given by primitive recursion. The theorem is
unconditional: the seed, compiler and terminal closure are proof obligations in the DAG,
not hypotheses on an arbitrary family or word. Their modules are imported when their
declarations become available. The stated template and root certificate are imported here.

At a selected depth one word carries all the selected fixed points. Its legality is on
a positive compact interval; it need not map that interval into itself. The selected
points lie strictly inside the interval and are pairwise distinct.
-/

@[expose] public section

namespace Hilbert16

/-- At every finite depth, one legal word has `367 ^ j` distinct hyperbolic interior
fixed points within the source's two-budget length bound.

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §4.2, lines 412–415
(seed and recursion), 429–436 (terminal length and fixed points); §1.1, lines 71–78
(family invariant); §3.3, lines 362–379 (compiler output and terminal closure).
This is DAG node `A02_Iteration`.

The local function `budgets` is the pair `(n_j, b_j)`: it starts at `(1, 0)` and its
successor is `(200 * n_j + 198 * b_j + 796, 4 * n_j + 2 * b_j + 8)`. These are upper
budgets, not the actual lengths of the word representations. All powers in the statement
are natural powers. `P.length` is the actual representation length `L_j`.

Proof, following the seven steps in the DAG node:

1. Define the budget pair by the displayed natural recursion. Its first component is
   at least one: initially it is one, and every successor is at least 796. Family-class
   membership is monotone in both length budgets. If the budgets increase, the same four
   direct, inverse, base and inverse-base representations still satisfy their length
   inequalities by transitivity. Their maps, parameter radius, interval, exponent
   products, analyticity and selected simple zeros are unchanged.

2. Fix once and for all the template supplied by `R03_RootCertification`
   (`root_certification`). Its 49 pairs and 367 distinct simple roots meet the compiler's
   hypotheses, with `N = 49` and `R = 367`. This is the independent dyadic witness
   authorized by `coord/PROOF_ROUTE.md`. Neither an external checker run nor a source
   citation is used as a hypothesis. Additional roots of this template are irrelevant.

3. Induct on depth `r` with the stronger assertion that an analytic family belongs to
   `F(n_r, b_r, 367 ^ r)`. The invariant retains a positive compact input interval, one
   positive parameter radius, legal direct and inverse words, a short base and its
   inverse, exponent product one, and the selected simple zeros of the first variation.
   At zero, `A01_Seed` gives `W_u(x) = 2 + exp(u) * (x - 2)` on `[1, 3]`. Its base is
   the empty identity word, its budgets are `(1, 0)`, and its variation `x - 2` has the
   simple interior zero 2. Since `367 ^ 0 = 1`, this is the induction base.

4. Apply `C10_Compiler` to the family at depth `r` and the fixed template. It produces
   another family, retaining its short base, with `367 * 367 ^ r = 367 ^ (r + 1)` simple
   variation zeros. Substitute 49 in the compiler bounds: `4 * 49 + 4 = 200`,
   `4 * 49 + 2 = 198`, and `16 * 49 + 12 = 796`. Thus its new budgets are at most the
   displayed recursive pair at `r + 1`; use step 1 to enlarge to that pair. This completes
   the induction on families. Each finite step has its own interval and parameter radius;
   no common radius or interval over all depths is required.

5. After choosing the desired depth `j`, first verify the nondegenerate-tube hypothesis
   of the corrected `C11_TerminalClosure`. Since `0 < 367 ^ j`, the family has an index
   `0 : Fin (367 ^ j)`. Its selected root lies strictly between the two tube endpoints;
   transitivity gives `lower < upper`. This is also the proved helper
   `AnalyticFamily.lower_lt_upper_of_pos` (`C11_NondegenerateOfPositiveRoots`).
   Now close by `P_u = W_u ∘ B⁻¹` on `J = B(I)`. Nondegeneracy allows the stored base
   and inverse equations to extend from the compact intervals to analytic local inverse
   identities. The increasing base maps `I` to a positive nondegenerate compact interval.
   In traversal order the inverse-base word precedes the family word, so every prefix
   remains positive, the exponent product is one, and length is at most `b_j + n_j`.
   The zero-root singleton counterexample is excluded by this proved input condition;
   it does not add a hypothesis to the iteration theorem, including at `j = 0`.

6. The first variation of this terminal family is `V ∘ B⁻¹`. At the image of an old
   simple zero its derivative is `V'(x) / B'(x)`, which is nonzero since `B'(x) > 0`.
   These `367 ^ j` images are distinct interior points of `J`. Choose disjoint small
   closed neighborhoods around them inside the interior, with variation derivatives
   bounded away from zero and opposite signs at each pair of endpoints. The convergence
   of `(P_u - id) / u` to `V ∘ B⁻¹` in `C¹`, supplied by `C11_TerminalClosure`, preserves
   all these signs for one sufficiently small positive `u`, since there are finitely many
   neighborhoods. The intermediate value theorem gives a zero in every neighborhood.
   The derivative there is nonzero, so `P_u' - 1` is nonzero because `u ≠ 0`. Fix that
   single `u` and let `P = P_u`. Enumerate the selected zeros by `Fin (367 ^ j)`; disjointness
   makes this enumeration injective. Legality gives positive inputs at all prefixes;
   near each selected interior point they remain positive by continuity. Every segment
   is analytic there, using `x ^ ν = exp (log x * ν)` for positive `x`, and finite
   composition is analytic. Thus `P.eval` is differentiable at each selected point.

7. Let the actual length be `P.length`. Its upper bound was proved in step 5. Since
   `367 ^ j ≥ 1`, step 6 gives a point where the derivative is not one. A length-zero
   word is the empty list, whose evaluated map is identity with derivative one. Hence
   this word has positive length, proving the lower bound. This also covers `j = 0`:
   the seed at sufficiently small positive `u` fixes 2, has derivative `exp(u) > 1`,
   and has length one, while its short base has length zero.

The interval and word are chosen before the entire finite family of points. There is
no assertion that these are all fixed points. Explicit differentiability ensures that
`deriv ≠ 1` denotes an actual nonunit multiplier; Mathlib's total derivative alone is
zero at a nondifferentiable point. This explicit clause follows from the source's legal
analytic words and adds no construction hypothesis.
-/
theorem iteration (j : ℕ) :
    let budgets : ℕ → ℕ × ℕ :=
      Nat.rec (1, 0) (fun _ previous ↦
        (200 * previous.1 + 198 * previous.2 + 796, 4 * previous.1 + 2 * previous.2 + 8))
    ∃ (lower upper : ℝ) (P : PositiveWord) (p : Fin (367 ^ j) → ℝ),
      0 < lower ∧ lower < upper ∧
      P.LegalOn (Set.Icc lower upper) ∧
      1 ≤ P.length ∧ P.length ≤ (budgets j).1 + (budgets j).2 ∧
      P.exponentProduct = 1 ∧ Function.Injective p ∧
      ∀ i, p i ∈ Set.Ioo lower upper ∧ P.eval (p i) = p i ∧
        DifferentiableAt ℝ P.eval (p i) ∧ deriv P.eval (p i) ≠ 1 := by
  let budgets : ℕ → ℕ × ℕ :=
    Nat.rec (1, 0) (fun _ previous ↦
      (200 * previous.1 + 198 * previous.2 + 796, 4 * previous.1 + 2 * previous.2 + 8))
  obtain ⟨a, γ, α, β, ha, _, hcoeff, _, _, _, _, z, hz, _, hroots⟩ :=
    root_certification
  have families (r : ℕ) : Nonempty (AnalyticFamily (budgets r).1 (budgets r).2 (367 ^ r)) := by
    induction r with
    | zero =>
        obtain ⟨F, _⟩ := seed
        exact ⟨F⟩
    | succ r ih =>
        obtain ⟨F⟩ := ih
        obtain ⟨n, b, hn, hb, ⟨G⟩⟩ :=
          compiler (budgets r).1 (budgets r).2 (367 ^ r) 367 49 (by norm_num) F
            a γ α β ha (fun i ↦ (hcoeff i).2) z hz
            (fun i ↦ (hroots i).2.1) (fun i ↦ (hroots i).2.2.2)
        have hn' : n ≤ (budgets (r + 1)).1 := by
          change n ≤ 200 * (budgets r).1 + 198 * (budgets r).2 + 796
          norm_num at hn
          omega
        have hb' : b ≤ (budgets (r + 1)).2 := hb
        rw [pow_succ']
        -- Enlarge only the four length bounds, retaining all the family data.
        exact ⟨{ G with
          forward_length := G.forward_length.trans hn'
          inverse_length := G.inverse_length.trans hn'
          base_length := G.base_length.trans hb'
          baseInverse_length := G.baseInverse_length.trans hb' }⟩
  obtain ⟨F⟩ := families j
  have hcount : 0 < 367 ^ j := pow_pos (by norm_num) _
  obtain ⟨hlower, hinterval, _, hwords, _, _, _, ρ, hρ, hρradius, hpoints⟩ :=
    terminal_closure F (F.lower_lt_upper_of_pos hcount)
  have hu : 0 < ρ / 2 := half_pos hρ
  have huρ : ρ / 2 < ρ := half_lt_self hρ
  obtain ⟨p, hp, hfixed⟩ := hpoints (ρ / 2) hu huρ
  have huradius : |ρ / 2| ≤ F.radius := by
    rw [abs_of_pos hu]
    exact huρ.le.trans hρradius
  obtain ⟨hlegal, hlength, hproduct, _⟩ := hwords (ρ / 2) huradius
  let P := F.baseInverse ++ F.forward.word (ρ / 2)
  have hnonempty : 1 ≤ P.length := by
    by_contra h
    have hnil : P = [] := List.eq_nil_of_length_eq_zero (by omega)
    have hmultiplier := (hfixed ⟨0, hcount⟩).2.2.2
    change deriv P.eval (p ⟨0, hcount⟩) ≠ 1 at hmultiplier
    apply hmultiplier
    rw [hnil]
    change deriv (fun x : ℝ ↦ x) _ = 1
    exact deriv_id _
  exact ⟨F.base.eval F.lower, F.base.eval F.upper, P, p,
    hlower, hinterval, hlegal, hnonempty, hlength, hproduct, hp, hfixed⟩

end Hilbert16
