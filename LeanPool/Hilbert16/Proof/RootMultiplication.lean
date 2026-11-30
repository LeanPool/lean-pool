/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Topology.Order.IntermediateValue
public import LeanPool.Hilbert16.Proof.Analysis.FiniteSimpleZeroStability
public import Mathlib.Tactic.Ring

/-!
# Multiplication of simple roots by a common dilation

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §3.2, lines 307–310.
DAG node: `C02_RootMultiplication`.

For the source family, `B` is the positive base map and `V` its first variation.
The quotient `V / B` crosses zero near each selected old simple zero. A single
sufficiently large positive dilation makes each crossing traverse every selected
positive template root. The product of the two finite index sets records all roots
for the same dilation, including the case where either index set is empty.

The theorem uses only native real functions and finite types. In particular it does
not import the downstream outer-transport module to use its root-count predicate.
-/

@[expose] public section

namespace Hilbert16

/-- One common dilation produces a distinct simple root for each old-root/template-root pair.

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §3.2, lines 307–310,
and `coord/PROOF_ROUTE.md`, Section 3, item 2. DAG node: `C02_RootMultiplication`.

The old roots are strictly inside `[a,b]`; `B` and `V` are `C¹` on an open neighborhood,
and positivity of `B` is required only on `[a,b]`. The template is required to be
differentiable at its selected simple roots. It need not be globally smooth for this
root-count conclusion. The actual source template is analytic. Positivity of `a`
and of `B'` is not used here; when `[a,b]` is positive, the resulting roots are positive.

The threshold is chosen before `T`, and all roots are produced simultaneously for
each `T` above it. The root family has `M * R = R * M` distinct elements, with no claim
that these exhaust the roots. `HasDerivAt` records the chain-rule formula as well as
ordinary differentiability; the final conjunct explicitly records simplicity.

Proof, following the eight steps of the DAG:

1. If `M = 0` or `R = 0`, the product index type is empty. Take `T₀ = 1` and the empty
   root family. All indexed conclusions and injectivity are vacuous. Below assume both
   counts are positive, so every finite minimum is over a nonempty index set.

2. On the open interval `(a,b)`, division by the nonzero `B` makes `g = V / B` of class
   `C¹`. Thus `g` and its ambient derivative are continuous there, and `g` is ordinarily
   differentiable at every point of this interval. At an old root `p i`, the quotient
   rule gives `g(p i) = 0` and
   `g'(p i) = (V'(p i) * B(p i) - V(p i) * B'(p i)) / B(p i)^2
            = V'(p i) / B(p i) ≠ 0`.

3. Set `qᵢ = |g'(p i)| > 0`. Continuity of `g'` at `p i` within `(a,b)` gives `ηᵢ > 0`
   such that `|x - p i| < ηᵢ` implies `|g'(x) - g'(p i)| < qᵢ/2` for `x ∈ (a,b)`.
   For `i,k : Fin M`, form
   `D(i,k) = min(ηᵢ, min(p i - a, min(b - p i, if i=k then 1 else |p i - p k|)))`.
   Injectivity and the interior hypotheses make all entries positive. Let `e > 0` be
   their finite minimum and set `r = e/4`, `lᵢ = p i - r`, `hᵢ = p i + r`.
   Then `a < lᵢ < p i < hᵢ < b`, and all points of `Jᵢ = [lᵢ,hᵢ]` satisfy the derivative
   bound. Distinct centers have distance at least `e > 2*r`, so the closed intervals
   are pairwise disjoint by the triangle inequality. The diagonal entry `1` also
   handles the single-old-root case without taking a minimum of absent distances.

4. On `Jᵢ`, the derivative is greater than `qᵢ/2` if `g'(p i) > 0`, or less than
   `-qᵢ/2` if `g'(p i) < 0`. In both cases it is nowhere zero on the closed interval.
   The derivative-sign monotonicity theorems give strict increase or strict decrease.
   Since `g(p i)=0`, the two endpoint values have opposite strict signs, in the
   corresponding order.

5. Let `δ > 0` be the finite minimum of `min(|g(lᵢ)|, |g(hᵢ)|)` over all `i`.
   The smaller endpoint value is at most `-δ` and the larger at least `δ`.
   Set `T₀ = 1 + d/δ > 0`. For every `T ≥ T₀`, we have `T > 0` and
   `T*δ ≥ δ+d > d`, hence `d/T < δ`. Thus `[c/T,d/T]`, which contains every `u j / T`,
   lies strictly between the endpoint values for every old-root interval.
   The same construction covers all fixed positive root brackets by choosing `[c,d]`
   to contain their union before selecting this threshold.

6. Fix `T ≥ T₀`. The ascending or descending intermediate value theorem on `Jᵢ`
   gives a point `y(i,j)` with `g(y(i,j)) = u j / T`. The strict endpoint inequalities
   put it in `(lᵢ,hᵢ)`, and strict monotonicity or antitonicity makes it unique in `Jᵢ`.
   Choose these finitely many points simultaneously. They are interior to `[a,b]`
   and satisfy `T * g(y(i,j)) = u j`.

7. If two selected points coincide, disjointness of the old-root intervals forces
   their old-root indices to coincide. Evaluating `T*g` at the common point and using
   injectivity of `u` forces the template indices to coincide as well. This proves
   injectivity of the product-indexed family.

8. The derivative of `x ↦ T*g(x)` at `y(i,j)` is `T*g'(y(i,j))`. The template is
   differentiable at its image `u j`. The chain rule therefore gives derivative
   `ψ'(u j) * T * g'(y(i,j))` of `x ↦ ψ(T*g(x))` at the selected point. All three
   factors are nonzero, so this derivative is nonzero, while the function value is
   `ψ(u j)=0`. These are the required distinct simple roots for this single `T`.
-/
theorem rootMultiplication
    (a b c d : ℝ) (hab : a < b) (hc : 0 < c) (hcd : c < d)
    (B V ψ : ℝ → ℝ) (U : Set ℝ) (hU : IsOpen U) (hIU : Set.Icc a b ⊆ U)
    (hB : ContDiffOn ℝ 1 B U) (hV : ContDiffOn ℝ 1 V U)
    (hBpos : ∀ x ∈ Set.Icc a b, 0 < B x)
    (M R : ℕ) (p : Fin M → ℝ) (u : Fin R → ℝ)
    (hp : Function.Injective p) (hu : Function.Injective u)
    (hp_mem : ∀ i, p i ∈ Set.Ioo a b)
    (hp_zero : ∀ i, V (p i) = 0) (hp_simple : ∀ i, deriv V (p i) ≠ 0)
    (hu_mem : ∀ j, u j ∈ Set.Icc c d)
    (hu_diff : ∀ j, DifferentiableAt ℝ ψ (u j))
    (hu_zero : ∀ j, ψ (u j) = 0) (hu_simple : ∀ j, deriv ψ (u j) ≠ 0) :
    let g : ℝ → ℝ := fun x ↦ V x / B x
    ∃ T₀ : ℝ, 0 < T₀ ∧ ∀ T : ℝ, T₀ ≤ T →
      ∃ y : Fin M × Fin R → ℝ, Function.Injective y ∧
        ∀ ij, y ij ∈ Set.Ioo a b ∧
          T * g (y ij) = u ij.2 ∧
          ψ (T * g (y ij)) = 0 ∧
          HasDerivAt (fun x ↦ ψ (T * g x))
            (deriv ψ (u ij.2) * T * deriv g (y ij)) (y ij) ∧
          deriv (fun x ↦ ψ (T * g x)) (y ij) ≠ 0 := by
  classical
  dsimp only
  let g : ℝ → ℝ := fun x ↦ V x / B x
  let W : Set ℝ := U ∩ B ⁻¹' Set.Ioi 0
  have hW : IsOpen W := hB.continuousOn.isOpen_inter_preimage hU isOpen_Ioi
  have hIW : Set.Icc a b ⊆ W := fun x hx ↦ ⟨hIU hx, hBpos x hx⟩
  have hg : ContDiffOn ℝ 1 g W :=
    (hV.mono Set.inter_subset_left).div (hB.mono Set.inter_subset_left)
      (fun x hx ↦ ne_of_gt hx.2)
  have hgd (x : ℝ) (hx : x ∈ Set.Icc a b) : DifferentiableAt ℝ g x :=
    hg.differentiableOn_one.differentiableAt (hW.mem_nhds (hIW hx))
  have hpI (i : Fin M) : p i ∈ Set.Icc a b :=
    ⟨(hp_mem i).1.le, (hp_mem i).2.le⟩
  have hgzero (i : Fin M) : g (p i) = 0 := by simp [g, hp_zero i]
  have hgsimple (i : Fin M) : deriv g (p i) ≠ 0 := by
    have hBp := (hBpos (p i) (hpI i)).ne'
    have hdV := hV.differentiableOn_one.differentiableAt (hU.mem_nhds (hIU (hpI i)))
    have hdB := hB.differentiableOn_one.differentiableAt (hU.mem_nhds (hIU (hpI i)))
    have hd := hdV.hasDerivAt.fun_div hdB.hasDerivAt hBp
    change deriv (fun x ↦ V x / B x) (p i) ≠ 0
    rw [hd.deriv, hp_zero i, zero_mul, sub_zero]
    exact div_ne_zero (mul_ne_zero (hp_simple i) hBp) (pow_ne_zero _ hBp)
  obtain ⟨l, h, ε, hε, hedges, hdisj, hpersist⟩ :=
    finiteSimpleZeroStability a b hab g ⟨W, hW, hIW, hg⟩ M p hp hp_mem hgzero hgsimple
  have hgc : ContinuousOn g (Set.Icc a b) := hg.continuousOn.mono hIW
  have hdpos : 0 < d := hc.trans hcd
  refine ⟨1 + d / ε, by positivity, ?_⟩
  intro T hTlarge
  have hT : 0 < T := lt_of_lt_of_le (by positivity : (0 : ℝ) < 1 + d / ε) hTlarge
  have hbound : d / T < ε := by
    apply (div_lt_iff₀ hT).mpr
    have hmul := mul_le_mul_of_nonneg_right hTlarge hε.le
    have hid : (1 + d / ε) * ε = ε + d := by
      rw [add_mul, one_mul, div_mul_cancel₀ _ hε.ne']
    rw [hid] at hmul
    nlinarith
  have hshift (j : Fin R) :
      ∃ q : Fin M → ℝ, Function.Injective q ∧
        ∀ i, q i ∈ Set.Ioo (l i) (h i) ∧
          (g (q i) - u j / T) = 0 ∧
          deriv (fun x ↦ g x - u j / T) (q i) ≠ 0 ∧
          ∀ z ∈ Set.Icc (l i) (h i), (g z - u j / T) = 0 → z = q i := by
    apply hpersist (fun x ↦ g x - u j / T)
      ⟨W, hW, hIW, hg.sub contDiffOn_const⟩
    · apply (isCompact_Icc.sSup_lt_iff_of_continuous
        (Set.nonempty_Icc.mpr hab.le)
        ((hgc.sub continuousOn_const).sub hgc).abs ε).mpr
      intro x hx
      change |g x - u j / T - g x| < ε
      have hid : g x - u j / T - g x = -(u j / T) := by ring
      rw [hid, abs_neg, abs_of_pos (div_pos (hc.trans_le (hu_mem j).1) hT)]
      exact (div_le_div_of_nonneg_right (hu_mem j).2 hT.le).trans_lt hbound
    · simp only [deriv_sub_const, sub_self, abs_zero]
      exact (isCompact_Icc.sSup_lt_iff_of_continuous
        (Set.nonempty_Icc.mpr hab.le) continuousOn_const ε).mpr (fun _ _ ↦ hε)
  choose q hqinj hq using hshift
  have hqI (i : Fin M) (j : Fin R) : q j i ∈ Set.Ioo a b :=
    ⟨(hedges i).1.trans (hq j i).1.1, (hq j i).1.2.trans (hedges i).2.2.2⟩
  have hqpre (i : Fin M) (j : Fin R) : T * g (q j i) = u j := by
    rw [mul_comm]
    exact (eq_div_iff hT.ne').mp (sub_eq_zero.mp (hq j i).2.1)
  refine ⟨fun ij ↦ q ij.2 ij.1, ?_, ?_⟩
  · intro ij kl heq
    change q ij.2 ij.1 = q kl.2 kl.1 at heq
    have hi : ij.1 = kl.1 := by
      by_contra hne
      apply Set.disjoint_left.mp (hdisj ij.1 kl.1 hne)
        ⟨(hq ij.2 ij.1).1.1.le, (hq ij.2 ij.1).1.2.le⟩
      rw [heq]
      exact ⟨(hq kl.2 kl.1).1.1.le, (hq kl.2 kl.1).1.2.le⟩
    have hj : ij.2 = kl.2 := hu (by
      rw [← hqpre ij.1 ij.2, ← hqpre kl.1 kl.2, heq])
    exact Prod.ext hi hj
  · intro ij
    have hi := hqI ij.1 ij.2
    have hpre := hqpre ij.1 ij.2
    have hdg := (hgd (q ij.2 ij.1) ⟨hi.1.le, hi.2.le⟩).hasDerivAt
    have hdψ : HasDerivAt ψ (deriv ψ (u ij.2)) (T * g (q ij.2 ij.1)) := by
      rw [hpre]
      exact (hu_diff ij.2).hasDerivAt
    have hder : HasDerivAt (fun x ↦ ψ (T * g x))
        (deriv ψ (u ij.2) * T * deriv g (q ij.2 ij.1)) (q ij.2 ij.1) := by
      simpa only [Function.comp_def, mul_assoc] using hdψ.comp (q ij.2 ij.1) (hdg.const_mul T)
    have hdgne : deriv g (q ij.2 ij.1) ≠ 0 := by
      simpa only [deriv_sub_const] using (hq ij.2 ij.1).2.2.1
    refine ⟨hi, hpre, ?_, hder, ?_⟩
    · change ψ (T * g (q ij.2 ij.1)) = 0
      rw [hpre, hu_zero ij.2]
    · change deriv (fun x ↦ ψ (T * g x)) (q ij.2 ij.1) ≠ 0
      rw [hder.deriv]
      exact mul_ne_zero (mul_ne_zero (hu_simple ij.2) hT.ne') hdgne

end Hilbert16
