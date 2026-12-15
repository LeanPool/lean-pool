/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Analysis.Calculus.MeanValue

/-!
# Scalar progress after the last entry into a ball

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §§2.1–2.3,
lines 166–250, and the regular transition discussion at lines 269–274;
`coord/PROOF_ROUTE.md`, Section 2, items 1–4.
DAG node: `G08_LastEntryProgress`.

This generic estimate supplies a step omitted from the source's regular-section argument.
It is an agent-written expansion used by `G08_SourceSectionBoundaryIsolation`, rather than
a separately stated lemma of the manuscript. A scalar derivative that dominates curve
speed inside a closed ball bounds the displacement after the last entry into that ball.
The normed space need not be complete or finite-dimensional.

This stage 2 module states the estimate. Its proof remains a named obligation, with the
complete natural-language proof recorded below and in the DAG.
-/

@[expose] public section

namespace Hilbert16

open Set

/-- Nonnegative scalar progress inside a ball controls the depth reached by a curve
that starts outside the open ball and ends inside it.

Source: §§2.1–2.3, lines 166–250, and lines 269–274 of
`literature/source/Hilbert16_PowerLowerBound_Proof.tex`;
`coord/PROOF_ROUTE.md`, Section 2, items 1–4; DAG `G08_LastEntryProgress`.
The proof is an agent-written expansion of the regular-section argument.

All continuity and derivative hypotheses concern `[a,b]`. Nonnegativity of `f` and the
derivative bound are required only where the curve lies in the closed ball, including
its boundary. The curve may enter and leave the ball repeatedly. Neither continuity of
the derivatives nor injectivity or global monotonicity of either function is assumed.

Proof:
1. Put `d(t) = dist(γ(t),p)` and `K = [a,b] ∩ d⁻¹([R,∞))`. The reverse triangle
   inequality gives `|d(t)-d(u)| ≤ ‖γ(t)-γ(u)‖`, so `d` is continuous on `[a,b]`.
   The initial distance assumption and `a ≤ b` give `a ∈ K`. If `a = b`, the
   two endpoint distance assumptions contradict each other. Also `0 ≤ d(b) < R`
   implies `R > 0`, without any additional radius hypothesis.
2. Both `[a,b]` and `[R,∞)` are closed. Apply
   `ContinuousOn.preimage_isClosed_of_isClosed`
   (`M_G08_ClosedRestrictedPreimage`) to see that `K` is closed in the real line.
   The interval `[a,b]` is compact (`M_G01T_CompactRealInterval`), and `K` is its
   closed subset, hence compact by `IsCompact.of_isClosed_subset`
   (`M_G08_CompactClosedSubset`). No continuity outside `[a,b]` is used.
3. Apply `IsCompact.exists_isMaxOn` to the identity function on the nonempty
   compact set `K` (`M_C07_CompactMaximum`). Obtain `t₀ ∈ K` with `t ≤ t₀` for
   every `t ∈ K`. Thus `a ≤ t₀ ≤ b` and `R ≤ d(t₀)`. Since `d(b) < R`,
   `b ∉ K`, so `t₀ < b`.
4. Suppose `R < d(t₀)` and set `v = (d(t₀)+R)/2`. Then
   `d(b) < R < v < d(t₀)`. The descending intermediate value theorem on `[t₀,b]`
   (`M_G10_IntermediateValueDescending`) gives `u ∈ [t₀,b]` with `d(u) = v`.
   Since `v ≠ d(t₀)`, we have `u > t₀`. But `u ∈ [a,b]` and `R < d(u)`, so
   `u ∈ K`, contradicting maximality. Therefore `d(t₀) = R`.
5. For `t ∈ (t₀,b]`, the inequality `R ≤ d(t)` would also put `t` in `K` and
   contradict maximality. Hence `d(t) < R` there, and `d(t) ≤ R` on `[t₀,b]`.
   The hypotheses give `0 ≤ f(t₀)` and `c * ‖γ'(t)‖ ≤ f'(t)` throughout
   this last closed interval.
6. Define `h(t) = c • (γ(t)-γ(t₀))` and `B(t) = f(t)-f(t₀)` on `[t₀,b]`.
   They are continuous by restriction, subtraction and constant scalar multiplication.
   Subtracting constants preserves the difference quotients, and multiplying by `c`
   multiplies their limits, so their ordinary derivatives are `c • γ'(t)` and
   `f'(t)`. Restricting those limits supplies right derivatives on `[t,∞)` for
   every `t ∈ [t₀,b)`. Both initial values vanish. Since `c ≥ 0`,
   `‖c • γ'(t)‖ = c * ‖γ'(t)‖ ≤ f'(t)`.
7. Apply `image_norm_le_of_norm_deriv_right_le_deriv_boundary'`
   (`M_G08_NormDerivativeFence`) to `h` and `B`. At `b` it gives
   `c * ‖γ(b)-γ(t₀)‖ ≤ f(b)-f(t₀)`. This estimate uses neither completeness
   of the ambient space nor continuity of the derivatives.
8. The triangle inequality and step 4 give
   `R ≤ ‖γ(b)-γ(t₀)‖ + dist(γ(b),p)`. Multiply the resulting displacement
   lower bound by `c ≥ 0`, apply step 7, and use `f(t₀) ≥ 0` to obtain
   `c * (R-dist(γ(b),p)) ≤ f(b)-f(t₀) ≤ f(b)`.
   There is no division by `c`, so `c = 0` is included.
-/
theorem last_entry_progress {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {γ γ' : ℝ → E} {f f' : ℝ → ℝ} {a b c R : ℝ} {p : E}
    (hab : a ≤ b) (hc : 0 ≤ c)
    (hγ : ContinuousOn γ (Icc a b)) (hf : ContinuousOn f (Icc a b))
    (hγ' : ∀ t ∈ Icc a b, HasDerivAt γ (γ' t) t)
    (hf' : ∀ t ∈ Icc a b, HasDerivAt f (f' t) t)
    (hnonneg : ∀ t ∈ Icc a b, dist (γ t) p ≤ R → 0 ≤ f t)
    (ha : R ≤ dist (γ a) p) (hb : dist (γ b) p < R)
    (hbound : ∀ t ∈ Icc a b, dist (γ t) p ≤ R → c * ‖γ' t‖ ≤ f' t) :
    c * (R - dist (γ b) p) ≤ f b := by
  let d t := dist (γ t) p
  have hd : ContinuousOn d (Icc a b) := by
    simpa only [d, dist_eq_norm, Pi.sub_apply] using (hγ.sub continuousOn_const).norm
  let K := Icc a b ∩ d ⁻¹' Ici R
  have hK : IsCompact K := isCompact_Icc.of_isClosed_subset
    (hd.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici) inter_subset_left
  obtain ⟨t₀, ht₀, hmax⟩ :=
    hK.exists_isMaxOn ⟨a, ⟨⟨le_rfl, hab⟩, ha⟩⟩ (f := id) continuousOn_id
  have hsub : Icc t₀ b ⊆ Icc a b := Icc_subset_Icc ht₀.1.1 le_rfl
  have htR : d t₀ = R := by
    apply le_antisymm _ ht₀.2
    by_contra hn
    have hlt : R < d t₀ := lt_of_not_ge hn
    have hlo : R < (R + d t₀) / 2 := left_lt_add_div_two.mpr hlt
    have hhi : (R + d t₀) / 2 < d t₀ := add_div_two_lt_right.mpr hlt
    obtain ⟨t, ht, he⟩ := intermediate_value_Icc' ht₀.1.2 (hd.mono hsub)
      (show (R + d t₀) / 2 ∈ Icc (d b) (d t₀) from ⟨hb.le.trans hlo.le, hhi.le⟩)
    have hmem : t ∈ K := ⟨hsub ht, by change R ≤ d t; rw [he]; exact hlo.le⟩
    have heq : t = t₀ := le_antisymm (hmax hmem) ht.1
    rw [heq] at he
    exact hhi.ne he.symm
  have hins : ∀ t ∈ Icc t₀ b, d t ≤ R := by
    intro t ht
    rcases ht.1.eq_or_lt with heq | hlt
    · simp [← heq, htR]
    · by_contra hn
      exact (not_le.mpr hlt) (hmax ⟨hsub ht, (lt_of_not_ge hn).le⟩)
  have hnorm := image_norm_le_of_norm_deriv_right_le_deriv_boundary'
    (f := fun t ↦ c • (γ t - γ t₀)) (f' := fun t ↦ c • γ' t)
    (B := fun t ↦ f t - f t₀) (B' := f')
    (((hγ.mono hsub).sub continuousOn_const).const_smul c)
    (fun t ht ↦ ((hγ' t (hsub (Ico_subset_Icc_self ht))).sub_const (γ t₀)
      |>.const_smul c).hasDerivWithinAt)
    (by simp) ((hf.mono hsub).sub continuousOn_const)
    (fun t ht ↦ ((hf' t (hsub (Ico_subset_Icc_self ht))).sub_const (f t₀)).hasDerivWithinAt)
    (fun t ht ↦ by
      simpa only [norm_smul, Real.norm_eq_abs, abs_of_nonneg hc] using
        hbound t (hsub (Ico_subset_Icc_self ht)) (hins t (Ico_subset_Icc_self ht)))
    (show b ∈ Icc t₀ b from ⟨ht₀.1.2, le_rfl⟩)
  have hp : c * ‖γ b - γ t₀‖ ≤ f b - f t₀ := by
    simpa only [norm_smul, Real.norm_eq_abs, abs_of_nonneg hc] using hnorm
  have htri : R ≤ ‖γ b - γ t₀‖ + dist (γ b) p := by
    have h := dist_triangle (γ t₀) (γ b) p
    rw [← htR]
    simpa only [d, dist_eq_norm, norm_sub_rev] using h
  calc
    c * (R - dist (γ b) p) ≤ c * ‖γ b - γ t₀‖ :=
      mul_le_mul_of_nonneg_left (sub_le_iff_le_add.mpr htri) hc
    _ ≤ f b - f t₀ := hp
    _ ≤ f b := sub_le_self _ (hnonneg t₀ ht₀.1 htR.le)

end Hilbert16
