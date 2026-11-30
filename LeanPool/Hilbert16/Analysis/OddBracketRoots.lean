/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Analysis.Calculus.Deriv.Shift
public import Mathlib.Analysis.Calculus.LocalExtr.Rolle
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Tactic.Linarith

/-!
# Counting simple roots of an odd function from positive brackets

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §4.1, lines 391 and
397–403; DAG node `R03_OddBracketRoots`. The source uses 183 positive brackets and
radius 22. This module states the scalar argument for any finite number of brackets
and any positive radius, independently of the particular template or certificate.

The hypotheses use the ordinary real derivative. Nonvanishing throughout each open
bracket suffices for simplicity and uniqueness; a fixed derivative sign or a continuous
derivative is not an extra hypothesis. The range conclusion describes the selected roots
and does not assert that the function has no other roots.
-/

@[expose] public section

namespace Hilbert16

/-- Ordered positive brackets for an odd function give `2 * K + 1` distinct simple roots.

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §4.1, lines 391 and
397–403. This is DAG node `R03_OddBracketRoots`. The source's closed-bracket derivative
enclosures imply the interior nonvanishing used here. The following proof supplies the
source's omitted selection, reflection and enumeration details.

Proof:

1. By `Differentiable.continuous`, `f` is continuous. By `Continuous.neg`, so is `-f`.
   Restrict both functions to any closed interval using `Continuous.continuousOn`.

2. For each `i`, `f (u i) * f (v i) < 0` implies both endpoint values are nonzero and
   have opposite signs. If `f (u i) > 0 > f (v i)`, apply `intermediate_value_Icc'`
   to `f` on `[u i, v i]`, with target 0. In the other sign order apply it to `-f`.
   A zero of `-f` is a zero of `f`. Thus there is a zero in the closed bracket.
   Nonzero endpoint values exclude its endpoints, so this zero belongs to `(u i, v i)`.
   Its derivative is nonzero by `hderiv`, and `hf` gives differentiability there.

3. If two distinct zeros `x < y` belonged to the closed bracket, neither would be
   an endpoint. Continuity on `[x, y]` and their equal values let `exists_deriv_eq_zero`
   produce `c ∈ (x, y)` with `deriv f c = 0`. The inequalities
   `u i < x < c < y < v i` contradict `hderiv`. Exchanging `x` and `y` handles the
   opposite order. This proves uniqueness among all zeros in the closed bracket.

4. Choose this unique root for every `i`, obtaining `p : Fin K → ℝ`. The construction
   is valid for an empty index type. If `i < j`, then
   `p i < v i < u j < p j`. Hence `p` is injective by the total order on `Fin K`.
   The bracket bounds also give `0 < p i < B` for every `i`.

5. Oddness at zero yields `f 0 = -f 0`, hence `f 0 = 0` over the reals. The origin
   is simple by `hzero` and `hf`. Oddness also gives `f (-p i) = -f (p i) = 0`.
   Since `0 < p i < B`, each negative root belongs to `(-B, 0)`; `hB` places zero
   itself in `(-B, B)`.

6. By function extensionality, oddness identifies `(fun x ↦ f (-x))` with `-f`.
   Their derivatives at any `x` are equal. The identity `deriv_comp_neg` rewrites the
   first as `-deriv f (-x)`, while `deriv.neg` rewrites the second as `-deriv f x`.
   Cancelling negation gives `deriv f (-x) = deriv f x`. Therefore every reflected
   root has nonzero derivative. Global differentiability supplies its differentiability.

7. For the natural value `n` of an index in `Fin (2 * K + 1)`, define `r 0 = 0`,
   `r n = p (n - 1)` when `1 ≤ n ≤ K`, and `r n = -p (n - K - 1)` when
   `K + 1 ≤ n ≤ 2 * K`. In the positive branch `n - 1 < K`; in the negative branch
   `n - K - 1 < K`. These bounds give valid `Fin K` indices. The cases are exhaustive.

8. In each nonzero branch, equality of outputs implies equality of the `p` indices,
   by its injectivity (and cancellation of negation in the negative branch). Adding
   the respective offsets recovers equality of the original indices. Between distinct
   branches, the signs zero, positive and negative exclude equality. Thus `r` is injective.

9. Every value of `r` is zero, a value of `p`, or a negative value of `p`. Conversely,
   zero occurs at index 0, `p i` at natural index `i + 1`, and `-p i` at natural
   index `K + i + 1`; both indices are smaller than `2 * K + 1` since `i < K`.
   This proves exactly the stated equality of ranges.

10. The bounds, zero identities, differentiability and nonzero derivatives established
    above apply in every branch of `r`. When `K = 0`, only the index 0 remains,
    and `hB`, oddness and `hzero` give all conclusions. Additional roots are immaterial.

Edge cases: the strict sign test excludes bracket endpoint roots. A derivative test
only at the endpoints would allow the multiple root of `(x - c)^3` inside a bracket.
With no positive brackets, `f x = x^3` shows why the separate origin derivative
hypothesis is needed. A positive radius is necessary even when `K = 0`.
-/
theorem odd_bracket_roots (K : ℕ) (B : ℝ) (f : ℝ → ℝ) (u v : Fin K → ℝ)
    (hB : 0 < B) (hf : Differentiable ℝ f) (hodd : ∀ x : ℝ, f (-x) = -f x)
    (hzero : deriv f 0 ≠ 0)
    (hbrackets : ∀ i, 0 < u i ∧ u i < v i ∧ v i < B)
    (hordered : ∀ i j : Fin K, i < j → v i < u j)
    (hsigns : ∀ i, f (u i) * f (v i) < 0)
    (hderiv : ∀ i, ∀ x ∈ Set.Ioo (u i) (v i), deriv f x ≠ 0) :
    ∃ p : Fin K → ℝ,
      (∀ i, p i ∈ Set.Ioo (u i) (v i) ∧ f (p i) = 0 ∧
        DifferentiableAt ℝ f (p i) ∧ deriv f (p i) ≠ 0 ∧
        ∀ x ∈ Set.Icc (u i) (v i), f x = 0 → x = p i) ∧
      ∃ r : Fin (2 * K + 1) → ℝ,
        Function.Injective r ∧ r 0 = 0 ∧
        Set.range r = ({0} ∪ Set.range p ∪ Set.range (fun i ↦ -p i)) ∧
        ∀ j, r j ∈ Set.Ioo (-B) B ∧ f (r j) = 0 ∧
          DifferentiableAt ℝ f (r j) ∧ deriv f (r j) ≠ 0 := by
  classical
  have hroots : ∀ i, ∃ x ∈ Set.Ioo (u i) (v i), f x = 0 := by
    intro i
    have huv := (hbrackets i).2.1.le
    have hends := mul_ne_zero_iff.mp (hsigns i).ne
    have hex : ∃ x ∈ Set.Icc (u i) (v i), f x = 0 := by
      rcases mul_neg_iff.mp (hsigns i) with h | h
      · exact intermediate_value_Icc' huv hf.continuous.continuousOn ⟨h.2.le, h.1.le⟩
      · obtain ⟨x, hx, hfx⟩ := intermediate_value_Icc' huv
          hf.continuous.neg.continuousOn ⟨neg_nonpos.mpr h.2.le, neg_nonneg.mpr h.1.le⟩
        exact ⟨x, hx, neg_eq_zero.mp hfx⟩
    obtain ⟨x, hx, hfx⟩ := hex
    refine ⟨x, ⟨lt_of_le_of_ne hx.1 ?_, lt_of_le_of_ne hx.2 ?_⟩, hfx⟩
    · rintro rfl
      exact hends.1 hfx
    · rintro rfl
      exact hends.2 hfx
  let p : Fin K → ℝ := fun i ↦ (hroots i).choose
  have hp (i : Fin K) : p i ∈ Set.Ioo (u i) (v i) ∧ f (p i) = 0 :=
    (hroots i).choose_spec
  have hpos (i : Fin K) : 0 < p i := lt_trans (hbrackets i).1 (hp i).1.1
  have hbound (i : Fin K) : p i < B := lt_trans (hp i).1.2 (hbrackets i).2.2
  have hmono : StrictMono p := by
    intro i j hij
    exact lt_trans (hp i).1.2 (lt_trans (hordered i j hij) (hp j).1.1)
  have hpderiv (i : Fin K) : deriv f (p i) ≠ 0 := hderiv i _ (hp i).1
  refine ⟨p, ?_, ?_⟩
  · intro i
    refine ⟨(hp i).1, (hp i).2, hf _, hpderiv i, ?_⟩
    intro x hx hfx
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · obtain ⟨c, hc, hdc⟩ := exists_deriv_eq_zero hlt hf.continuous.continuousOn
        (hfx.trans (hp i).2.symm)
      exact hderiv i c ⟨lt_of_le_of_lt hx.1 hc.1, lt_trans hc.2 (hp i).1.2⟩ hdc
    · obtain ⟨c, hc, hdc⟩ := exists_deriv_eq_zero hgt hf.continuous.continuousOn
        ((hp i).2.trans hfx.symm)
      exact hderiv i c ⟨lt_trans (hp i).1.1 hc.1, lt_of_lt_of_le hc.2 hx.2⟩ hdc
  · have hfzero : f 0 = 0 := by
      have hz := hodd 0
      simp only [neg_zero] at hz
      linarith
    have heven (x : ℝ) : deriv f (-x) = deriv f x := by
      apply neg_injective
      calc
        -deriv f (-x) = deriv (fun t ↦ f (-t)) x := (deriv_comp_neg f x).symm
        _ = deriv (-f) x := congrArg (fun g : ℝ → ℝ ↦ deriv g x) (funext hodd)
        _ = -deriv f x := deriv.neg
    let a : Fin (K + K) → ℝ := Fin.append p (fun i ↦ -p i)
    have harange : Set.range a = Set.range p ∪ Set.range (fun i ↦ -p i) := by
      ext x
      constructor
      · rintro ⟨i, rfl⟩
        refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i
        · simp only [a, Fin.append_left]
          exact Or.inl ⟨j, rfl⟩
        · simp only [a, Fin.append_right]
          exact Or.inr ⟨j, rfl⟩
      · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
        · exact ⟨Fin.castAdd K i, Fin.append_left _ _ _⟩
        · exact ⟨Fin.natAdd K i, Fin.append_right _ _ _⟩
    have hainj : Function.Injective a := by
      apply Fin.append_injective_iff.mpr
      refine ⟨hmono.injective, ?_, ?_⟩
      · intro i j hij
        exact hmono.injective (neg_injective hij)
      · intro i j hij
        have hi := hpos i
        have hj := hpos j
        linarith
    have hane : (0 : ℝ) ∉ Set.range a := by
      rw [harange]
      rintro (⟨i, hi⟩ | ⟨i, hi⟩)
      · exact (hpos i).ne' hi
      · have hpi := hpos i
        dsimp at hi
        linarith
    rw [two_mul]
    refine ⟨Fin.cons 0 a, Fin.cons_injective_of_injective hane hainj,
      Fin.cons_zero _ _, ?_, ?_⟩
    · rw [Fin.range_cons, harange, Set.insert_eq, Set.union_assoc]
    · intro j
      have hmem : (Fin.cons 0 a : Fin (K + K + 1) → ℝ) j ∈
          insert 0 (Set.range p ∪ Set.range (fun i ↦ -p i)) := by
        rw [← harange, ← Fin.range_cons]
        exact Set.mem_range_self j
      rcases hmem with hz | (⟨i, hi⟩ | ⟨i, hi⟩)
      · rw [hz]
        exact ⟨⟨neg_neg_of_pos hB, hB⟩, hfzero, hf _, hzero⟩
      · rw [← hi]
        exact ⟨⟨by linarith [hpos i], hbound i⟩, (hp i).2, hf _, hpderiv i⟩
      · rw [← hi]
        exact ⟨⟨neg_lt_neg (hbound i), by linarith [hpos i]⟩,
          by rw [hodd, (hp i).2, neg_zero], hf _, by rw [heven]; exact hpderiv i⟩

end Hilbert16
