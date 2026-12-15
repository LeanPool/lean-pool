/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.PositiveWord
public import LeanPool.Hilbert16.Proof.PositiveWord.OpenNeighborhood
public import LeanPool.Hilbert16.Proof.PositiveWord.EvalAppend
public import LeanPool.Hilbert16.Proof.PositivePowerAtomRegularity
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Order.UpperLower.Basic
public import Mathlib.Topology.Order.IntermediateValue

/-!
# The maximal positive legal domain of a word

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, Definition `def:word`,
§1.1, lines 53–58, and the inverse-word accounting at lines 61–78 and §3.3, line 379.
DAG node: `C09_WordLegalDomain`.

The manuscript states local analyticity and strict increase on positive legal tubes.
This module states the global domain bridge needed for the identity principle in inverse
exponent accounting. The domain uses the existing `LegalOn` predicate on singletons, and
therefore retains every intermediate positivity constraint of the supplied representation.
Its tail is obtained directly from positive coefficients and exponents, independently of
inverse identities and normalized power asymptotics. The empty word is included, as required
for the seed base in §4.2 and by `coord/PROOF_ROUTE.md`, Section 3, item 1.
-/

@[expose] public section

namespace Hilbert16.PositiveWord

/-- Every positive-power word has an open upper legal domain with an analytic increasing
evaluation, and both the domain and its evaluation extend to positive infinity.

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, Definition `def:word`,
§1.1, lines 53–58; inverse accounting at lines 61–78 and §3.3, line 379.
This is the agent-supplied global-domain argument of node `C09_WordLegalDomain`.

The local `D` is exactly the set of inputs for which every prefix, including the empty and
full prefixes, is positive. `AnalyticOnNhd` asserts ambient analytic germs, as required by
the downstream identity principle. No exponent-product-one condition, initial legal interval,
inverse equation, or self-map property is assumed. In particular, applying this theorem to
`W.take k` gives all the same conclusions for the actual prefix list and its own legal domain.

Natural-language proof (the eight steps of the node):

1. Let `n = W.length` and `f_k(x) = W.prefixEval k x`. Unfolding singleton legality gives
   `x ∈ D` exactly when `0 < f_k(x)` for every `k ≤ n`. Thus `W.LegalOn D`, and a set is
   legal precisely when it is contained in `D`. The zero prefix is the identity, so
   `D ⊆ (0, infinity)`. The full prefix is `W.eval`. For `k < n`, the list identity for
   `take (k+1)` and `eval_append` give `f_{k+1}(x) = a_k + c_k*f_k(x)^nu_k`.

2. If `x ∈ D` and `x < y`, induct on prefixes to get `0 < f_k(x) < f_k(y)`. The zero
   prefix is immediate. For the induction step, apply `Real.rpow_lt_rpow` to the
   nonnegative smaller base, the strict comparison, and `nu_k > 0`. Multiplication by
   `c_k > 0` and addition of `a_k` preserve the comparison. Positivity of the next value
   at `x` comes from legality, even when `a_k` is negative. All prefixes at `y` are positive,
   so `y ∈ D`; equality of inputs is trivial. This proves that `D` is an upper set.
   Taking the full prefix proves `StrictMonoOn W.eval D`.

3. Apply `exists_open_legal_neighborhood` to the arbitrary set `D` with its tautological
   legality. That theorem requires no compactness hypothesis. It returns an open legal
   set `U` containing `D`. Maximality from step 1 gives `U ⊆ D`, hence `U = D` and `D`
   is open. There is no assertion across a zero intermediate base.

4. Prove divergence of every word by reverse-list induction. The empty evaluation is
   the identity and has limit `atTop`. Suppose `V.eval` tends to infinity and append
   the segment `s`. Compose the global theorem `tendsto_rpow_atTop s.nu_pos` with the
   induction hypothesis. For any real bound `B`, the resulting power is eventually
   greater than `(B-s.a)/s.c`. Since `s.c > 0`, this yields
   `s.a + s.c*(V.eval x)^s.nu > B`. By `eval_append`, this is the evaluation of the
   appended word. The argument uses total functions at infinity and needs no global
   monotonicity on negative inputs. It applies to each word `W.take k` as well.

5. The prefix limits in step 4 make every `f_k` eventually positive. Intersect these
   events over the finite set `Finset.range (n+1)`, which includes zero even for an empty
   word. `Filter.eventually_atTop` gives a real `t` above which all prefixes are positive.
   Set `R = max t 0 + 1`. Then `R > 0` and `(R, infinity) ⊆ D`; `R+1` witnesses
   nonemptiness. The threshold is for this finite word, not an infinite family.

6. If `u,v ∈ D` and `u ≤ z ≤ v`, upward closure from `u` gives `z ∈ D`. This is
   `Set.OrdConnected D`, also provided by `IsUpperSet.ordConnected`. Apply
   `Set.OrdConnected.isPreconnected` with the standard real order and topology to obtain
   `IsPreconnected D`. All completeness and density assumptions hold for the reals.

7. Fix `x ∈ D` and induct on `k ≤ n` to prove `AnalyticAt ℝ f_k x`. The zero prefix is
   analytic. For the next segment, specialize `positive_power_atom_regularity` to the
   parameter space `Fin 0 → ℝ`, constant coefficients, and `H(p,y) = f_k(y)`. Composition
   of the analytic germ of `f_k` with `analyticAt_snd` proves joint analyticity of `H`;
   legality supplies its positive value at `(0,x)`. The analytic implication of the atom
   theorem gives a joint analytic germ for the next power expression. Pull it back along
   `y ↦ (0,y)`, analytic by `analyticAt_const.prod analyticAt_id`. Step 1 identifies this
   expression with `f_{k+1}`. At `k=n` we have the desired ambient analytic germ of
   `W.eval`, and arbitrary `x ∈ D` gives `AnalyticOnNhd ℝ W.eval D`.

8. The theorem is quantified over every word, so it applies to each actual prefix
   `P = W.take k`. Its domain can be larger than `D`: for `j ≤ P.length`, `List.take_take`
   identifies its prefix with `W.take (min j k)`, an allowed prefix of `W`. Thus `D` is
   contained in the prefix domain. For `W = []`, legality tests only the identity prefix,
   and consequently `D = (0, infinity)` exactly. Translating by `-2` and then by `2`
   illustrates why equal final maps need not have equal domains: this identity word has
   domain `(2, infinity)`. A single translation by `-2` also shows that `W.eval` need not
   map `D` into itself. Neither such extra conclusion is asserted here.
-/
theorem word_legal_domain (W : PositiveWord) :
    let D : Set ℝ := {x | W.LegalOn {x}}
    D.Nonempty ∧ IsOpen D ∧ IsUpperSet D ∧ D ⊆ Set.Ioi 0 ∧
    Set.OrdConnected D ∧ IsPreconnected D ∧ W.LegalOn D ∧
    (∃ R : ℝ, 0 < R ∧ Set.Ioi R ⊆ D) ∧
    AnalyticOnNhd ℝ W.eval D ∧ StrictMonoOn W.eval D ∧
    Filter.Tendsto W.eval Filter.atTop Filter.atTop := by
  -- Structural induction implements the same domain argument using legalOn_cons.
  induction W with
  | nil =>
    have hD : {x : ℝ | LegalOn [] {x}} = Set.Ioi 0 := by
      ext x
      simp [LegalOn, prefixEval, eval]
    dsimp only
    rw [hD]
    refine ⟨⟨1, by norm_num⟩, isOpen_Ioi, IsUpperSet.Ioi 0, Set.Subset.rfl,
      Set.ordConnected_Ioi, Set.ordConnected_Ioi.isPreconnected, ?_,
      ⟨1, by norm_num, fun x hx ↦ lt_trans (show (0 : ℝ) < 1 from zero_lt_one) hx⟩,
      ?_, ?_, ?_⟩
    · intro x hx k hk
      simpa [prefixEval, eval] using hx
    · exact fun _ _ ↦ analyticAt_id
    · intro x hx y hy hxy
      exact hxy
    · change Filter.Tendsto (fun x : ℝ ↦ x) Filter.atTop Filter.atTop
      exact Filter.tendsto_id
  | cons s W ih =>
    dsimp only at ih ⊢
    let E : Set ℝ := {x | LegalOn W {x}}
    let D : Set ℝ := Set.Ioi 0 ∩ s.eval ⁻¹' E
    have hD : {x : ℝ | LegalOn (s :: W) {x}} = D := by
      ext x
      simp [legalOn_cons, D, E]
    rw [hD]
    obtain ⟨_, hEopen, hEupper, _, _, _, _, ⟨R, _, hR⟩, hEana, hEmono, hElim⟩ := ih
    have hscont : Continuous s.eval :=
      continuous_const.add ((Real.continuous_rpow_const s.nu_pos.le).const_mul s.c)
    have hsmono : StrictMonoOn s.eval (Set.Ioi 0) := by
      intro x hx y hy hxy
      exact add_lt_add_right
        (mul_lt_mul_of_pos_left (Real.rpow_lt_rpow hx.le hxy s.nu_pos) s.c_pos) s.a
    have hslim : Filter.Tendsto s.eval Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_add_const_left _ s.a
        ((tendsto_rpow_atTop s.nu_pos).const_mul_atTop s.c_pos)
    have hupper : IsUpperSet D := by
      intro x y hxy hx
      exact ⟨lt_of_lt_of_le hx.1 hxy,
        hEupper (hsmono.monotoneOn hx.1 (lt_of_lt_of_le hx.1 hxy) hxy) hx.2⟩
    have htail : ∃ T : ℝ, 0 < T ∧ Set.Ioi T ⊆ D := by
      have hevent : ∀ᶠ x in Filter.atTop, 0 < x ∧ R < s.eval x :=
        (Filter.eventually_gt_atTop 0).and (hslim.eventually (Filter.eventually_gt_atTop R))
      obtain ⟨t, ht⟩ := Filter.eventually_atTop.mp hevent
      refine ⟨max t 0 + 1, by linarith [le_max_right t 0], ?_⟩
      intro x hx
      have htx : t ≤ x := by
        have := le_max_left t 0
        change max t 0 + 1 < x at hx
        linarith
      exact ⟨(ht x htx).1, hR (ht x htx).2⟩
    have hsana : ∀ x : ℝ, 0 < x → AnalyticAt ℝ s.eval x := by
      intro x hx
      have hatom := (positive_power_atom_regularity 0
        (fun _ ↦ s.a) (fun _ ↦ s.c) (fun _ ↦ s.nu)
        (fun z ↦ z.2) (0, x) hx).2
        analyticAt_const analyticAt_const analyticAt_const analyticAt_snd
      exact hatom.comp (analyticAt_const.prod analyticAt_id)
    obtain ⟨T, hT, hTD⟩ := htail
    refine ⟨⟨T + 1, hTD (by change T < T + 1; linarith)⟩,
      isOpen_Ioi.inter (hEopen.preimage hscont), hupper, fun _ hx ↦ hx.1,
      hupper.ordConnected, hupper.ordConnected.isPreconnected, ?_,
      ⟨T, hT, hTD⟩, ?_, ?_, ?_⟩
    · intro x hx k hk
      have hxlegal : LegalOn (s :: W) {x} := by
        change x ∈ {y | LegalOn (s :: W) {y}}
        rw [hD]
        exact hx
      exact hxlegal x (Set.mem_singleton x) k hk
    · intro x hx
      exact (hEana (s.eval x) hx.2).comp (hsana x hx.1)
    · intro x hx y hy hxy
      exact hEmono hx.2 hy.2 (hsmono hx.1 hy.1 hxy)
    · exact hElim.comp hslim

end Hilbert16.PositiveWord
