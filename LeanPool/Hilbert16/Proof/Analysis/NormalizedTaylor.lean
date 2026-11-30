/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Normed.Group.Bounded
public import LeanPool.Hilbert16.Proof.Analysis.TwoSidedTaylorBound
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Uniform normalized Taylor remainders

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.4, lines 269–274,
and `coord/PROOF_ROUTE.md`, Section 2, items 4–5. DAG: `G09E_NormalizedTaylor`.
This is the scalar estimate used when regular section coordinates are composed with
the corrected forward Dulac map. The quantitative argument expands an omitted source step.

The parameter space is only topological. The hypotheses are the five fields of the
existing `Hilbert16.RegularSectionTransport.ScalarC2On`, written separately so this
independent helper does not import its downstream caller. In particular no parameter
differentiability, nonempty interior of the compact set, or zero offset is required.

`C07_TwoSidedTaylorBound` supplies the two unnormalized estimates used below.
It is imported as a proved theorem, not introduced as a hypothesis.
-/

@[expose] public section

noncomputable section

open Set

namespace Hilbert16

/-- A positive linear coefficient gives a uniform normalized Taylor estimate on both sides of zero.

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.4, lines 269–274;
`coord/PROOF_ROUTE.md`, Section 2, items 4–5. DAG: `G09E_NormalizedTaylor`.

The local functions `d`, `a`, and `u` are explicit, not existential error data. The
quotient `u` is used only at nonzero inputs: totalized division would give `u p 0 = -1`.
The separate `u₀` sets its value at zero to zero and is jointly continuous. No derivative
value at zero is claimed. The derivative displayed below is an ordinary scalar derivative.

Proof, following the nine-step DAG argument:

1. If `P` is empty all assertions about it are vacuous; for each `r` use `A = 0` and
   `δ = r`. Otherwise fix `0 < r < R`. The zero slice gives continuity of `d` and `a`
   on `P`, and `P × [-r,r]` is compact and contained in the given open scalar strip.
2. Since `a` is positive, its reciprocal is continuous on `P`. Apply the general theorem
   `IsCompact.exists_bound_of_continuousOn` to obtain `B` bounding `|1/a|`, and set
   `L = max 1 B > 0`. Apply it on `P × [-r,r]` to the joint second derivative, obtaining
   a nonnegative bound `M`. Thus `1/a ≤ L` and `|f''| ≤ M` uniformly. This uses the
   general compact-domain theorem recorded by `M_G10_CompactContinuousBound`.
3. Restrict the three continuity assumptions to a fixed parameter. Apply
   `contDiffOn_succ_iff_deriv_of_isOpen` at the finite orders zero and one, first to
   `deriv (f p)`, then to `f p`. The analytic side condition is vacuous at these orders.
   The result is `ContDiffOn ℝ 2 (f p) (-R,R)`. The existing project lemma
   `C07_TwoSidedTaylorBound`, with this common `M`, gives
   `|f'(p,t)-a(p)| ≤ M*|t|` and `|f(p,t)-d(p)-a(p)*t| ≤ M*t²` for `|t| ≤ r`.
   Its proof applies the mean value theorem to `f'` on the ordered segment from zero
   to `t`, then to `f-d-a*t`; negative `t` and zero are therefore covered as well.
4. At nonzero `t`, cancellation gives `u = (f-d-a*t)/(a*t)`. Put `K = M*L ≥ 0`.
   The second estimate gives `|u| ≤ K*|t|`, since `a > 0` and `t ≠ 0`.
5. On the entire punctured original strip the ordinary sum, product and quotient
   derivative rules give
   `u' = (f'*(a*t)-(f-d)*a)/(a*t)²` and hence
   `t*u' = (f'-a)/a-u`. This proves the displayed `HasDerivAt` formula. On the
   smaller closed strip it gives `|t*u'| ≤ 2*K*|t|`; adding yields a bound `3*K*|t|`.
   These are derivatives of the explicit quotient, not derivatives of error bounds.
6. Choose `A = 3*K` and `δ = min r (1/(2*(A+1)))`. Both minimum arguments are positive,
   `δ ≤ r`, and `A*δ ≤ 1/2`. Thus the requested sum bound and `|u| ≤ 1/2` hold for
   `0 < |t| < δ`. This choice also works when `M = 0` or `A = 0`.
7. Rearrange the quotient to get the displayed factorization on the entire punctured
   original strip. For `0 < t < δ`, multiply `1/2 ≤ 1+u ≤ 3/2` by the positive
   `a*t`, obtaining the two centered-value comparisons. The offset `d` is unrestricted.
8. On `P × ((-R,R) \ {0})`, the explicit quotient and the derivative expression from
   step 5 are jointly continuous: their numerators are continuous and their denominators
   never vanish. `HasDerivAt.deriv` identifies the expression with `deriv (u p) t`.
9. Away from zero, `u₀` locally equals `u`. At `(p₀,0)` use the constants for, say,
   `r = R/2`. For any `ε > 0` and all parameters in `P`, the condition
   `|t| < min δ (ε/(A+1))` gives `|u₀(p,t)| < ε`, including `t = 0`.
   This proves joint continuity at the zero section in the relative product topology.

Edge cases: an empty or singleton parameter set is allowed; affine fibers have zero
punctured remainder. For `f = d+a*t+c*t²`, both `u` and `t*u'` equal `(c/a)*t`,
so absolute values are essential on negative inputs. Positive-input comparisons concern
`f-d`, not `f`; no positivity assumption on the offset is introduced.
-/
theorem normalized_taylor
    {E : Type*} [TopologicalSpace E]
    (P : Set E) (hP : IsCompact P) (R : ℝ) (hR : 0 < R) (f : E → ℝ → ℝ)
    (hf : ∀ p ∈ P, DifferentiableOn ℝ (f p) (Ioo (-R) R))
    (hf' : ∀ p ∈ P, DifferentiableOn ℝ (deriv (f p)) (Ioo (-R) R))
    (hc : ContinuousOn (fun z : E × ℝ ↦ f z.1 z.2) (P ×ˢ Ioo (-R) R))
    (hc' : ContinuousOn (fun z : E × ℝ ↦ deriv (f z.1) z.2) (P ×ˢ Ioo (-R) R))
    (hc'' : ContinuousOn (fun z : E × ℝ ↦ deriv (deriv (f z.1)) z.2)
      (P ×ˢ Ioo (-R) R))
    (ha : ∀ p ∈ P, 0 < deriv (f p) 0) :
    let d : E → ℝ := fun p ↦ f p 0
    let a : E → ℝ := fun p ↦ deriv (f p) 0
    let u : E → ℝ → ℝ := fun p t ↦ (f p t - d p) / (a p * t) - 1
    letI : DecidablePred (fun t : ℝ ↦ t = 0) := fun _ ↦ Classical.propDecidable _
    let u₀ : E → ℝ → ℝ := fun p t ↦ if t = 0 then 0 else u p t
    ContinuousOn (fun z : E × ℝ ↦ u z.1 z.2) (P ×ˢ (Ioo (-R) R \ {0})) ∧
    ContinuousOn (fun z : E × ℝ ↦ deriv (u z.1) z.2) (P ×ˢ (Ioo (-R) R \ {0})) ∧
    ContinuousOn (fun z : E × ℝ ↦ u₀ z.1 z.2) (P ×ˢ Ioo (-R) R) ∧
    (∀ p ∈ P, ∀ t ∈ Ioo (-R) R, t ≠ 0 →
      HasDerivAt (u p) (((deriv (f p) t - a p) / a p - u p t) / t) t ∧
      f p t = d p + a p * t * (1 + u p t)) ∧
    (∀ r : ℝ, 0 < r → r < R → ∃ A δ : ℝ, 0 ≤ A ∧ 0 < δ ∧ δ ≤ r ∧
      (∀ p ∈ P, ∀ t : ℝ, 0 < |t| → |t| < δ →
        |u p t| + |t * deriv (u p) t| ≤ A * |t| ∧ |u p t| ≤ (1 / 2 : ℝ)) ∧
      (∀ p ∈ P, ∀ t ∈ Ioo 0 δ,
        a p * t / 2 ≤ f p t - d p ∧ f p t - d p ≤ 3 * a p * t / 2)) := by
  classical
  intro d a u u₀
  have hzero : (0 : ℝ) ∈ Ioo (-R) R := ⟨by linarith, hR⟩
  have hd : ContinuousOn d P := hc.comp
    (continuous_id.prodMk continuous_const).continuousOn (fun p hp ↦ ⟨hp, hzero⟩)
  have hac : ContinuousOn a P := hc'.comp
    (continuous_id.prodMk continuous_const).continuousOn (fun p hp ↦ ⟨hp, hzero⟩)
  have hane : ∀ p ∈ P, a p ≠ 0 := fun p hp ↦ ne_of_gt (ha p hp)
  have hdiff : ∀ p ∈ P, ∀ t ∈ Ioo (-R) R, t ≠ 0 →
      HasDerivAt (u p) (((deriv (f p) t - a p) / a p - u p t) / t) t ∧
      f p t = d p + a p * t * (1 + u p t) := by
    intro p hp t ht ht0
    have hft := ((hf p hp t ht).differentiableAt (isOpen_Ioo.mem_nhds ht)).hasDerivAt
    have hu := ((hft.sub_const (d p)).div
      ((hasDerivAt_id t).const_mul (a p)) (mul_ne_zero (hane p hp) ht0)).sub_const 1
    constructor
    · convert hu using 1 <;> dsimp [u]
      field_simp [hane p hp, ht0]
      ring
    · dsimp [u]
      field_simp [hane p hp, ht0]
      ring
  have hest : ∀ r : ℝ, 0 < r → r < R → ∃ K : ℝ, 0 ≤ K ∧
      ∀ p ∈ P, ∀ t : ℝ, 0 < |t| → |t| ≤ r →
        |u p t| ≤ K * |t| ∧ |t * deriv (u p) t| ≤ 2 * K * |t| := by
    intro r hr hrR
    have hsub : Icc (-r) r ⊆ Ioo (-R) R := by
      intro t ht
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    obtain ⟨B, hB⟩ := hP.exists_bound_of_continuousOn (hac.inv₀ hane)
    let L := max 1 B
    have hL : 0 ≤ L := le_trans (by norm_num) (le_max_left _ _)
    have hinv : ∀ p ∈ P, |(a p)⁻¹| ≤ L := by
      intro p hp
      exact le_trans (by simpa only [Real.norm_eq_abs, Pi.inv_apply] using hB p hp)
        (le_max_right _ _)
    obtain ⟨B₂, hB₂⟩ := (hP.prod isCompact_Icc).exists_bound_of_continuousOn
      (hc''.mono (prod_mono Subset.rfl hsub))
    let M := max 0 B₂
    have hM : 0 ≤ M := le_max_left _ _
    have hbound : ∀ p ∈ P, ∀ t ∈ Icc (-r) r, |deriv (deriv (f p)) t| ≤ M := by
      intro p hp t ht
      exact le_trans (by simpa only [Real.norm_eq_abs] using hB₂ (p, t) ⟨hp, ht⟩)
        (le_max_right _ _)
    refine ⟨M * L, mul_nonneg hM hL, ?_⟩
    intro p hp t ht0 htr
    have htne : t ≠ 0 := abs_pos.mp ht0
    have ht : t ∈ Ioo (-R) R := hsub (abs_le.mp htr)
    have hcont : ContinuousOn (deriv (deriv (f p))) (Ioo (-R) R) :=
      hc''.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun x hx ↦ ⟨hp, hx⟩)
    have hC1 : ContDiffOn ℝ 1 (deriv (f p)) (Ioo (-R) R) := by
      rw [show (1 : WithTop ENat) = 0 + 1 by rfl, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
      exact ⟨hf' p hp, by simp, contDiffOn_zero.mpr hcont⟩
    have hC2 : ContDiffOn ℝ 2 (f p) (Ioo (-R) R) := by
      rw [show (2 : WithTop ENat) = 1 + 1 by rfl, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
      exact ⟨hf p hp, by simp, hC1⟩
    obtain ⟨hfirst, hsecond⟩ := two_sided_taylor_bound (f p) (Ioo (-R) R) r M
      isOpen_Ioo hr.le hM hC2 hsub (hbound p hp) t htr
    have hueq : u p t = (f p t - f p 0 - t * a p) * (a p)⁻¹ / t := by
      dsimp [u, d]
      field_simp [hane p hp, htne]
    have hub : |u p t| ≤ M * L * |t| := by
      rw [hueq, abs_div, abs_mul]
      apply (div_le_iff₀ ht0).2
      calc
        |f p t - f p 0 - t * a p| * |(a p)⁻¹| ≤ (M * t ^ 2) * L :=
          mul_le_mul hsecond (hinv p hp) (abs_nonneg _) (mul_nonneg hM (sq_nonneg _))
        _ = M * L * |t| * |t| := by rw [← sq_abs]; ring
    have hfb : |(deriv (f p) t - a p) / a p| ≤ M * L * |t| := by
      rw [div_eq_mul_inv, abs_mul]
      calc
        |deriv (f p) t - a p| * |(a p)⁻¹| ≤ (M * |t|) * L :=
          mul_le_mul hfirst (hinv p hp) (abs_nonneg _) (mul_nonneg hM (abs_nonneg _))
        _ = M * L * |t| := by ring
    refine ⟨hub, ?_⟩
    rw [(hdiff p hp t ht htne).1.deriv, mul_div_cancel₀ _ htne]
    calc
      |(deriv (f p) t - a p) / a p - u p t| ≤
          |(deriv (f p) t - a p) / a p| + |u p t| := abs_sub _ _
      _ ≤ 2 * (M * L) * |t| := by linarith
  have hucAt : ∀ z ∈ P ×ˢ Ioo (-R) R, z.2 ≠ 0 →
      ContinuousWithinAt (fun y : E × ℝ ↦ u y.1 y.2) (P ×ˢ Ioo (-R) R) z := by
    intro z hz ht0
    have hdAt := hd.comp continuous_fst.continuousOn
      (show MapsTo Prod.fst (P ×ˢ Ioo (-R) R) P from fun _ hx ↦ hx.1)
    have haAt := hac.comp continuous_fst.continuousOn
      (show MapsTo Prod.fst (P ×ˢ Ioo (-R) R) P from fun _ hx ↦ hx.1)
    exact (((hc z hz).sub (hdAt z hz)).div
      ((haAt z hz).mul continuous_snd.continuousWithinAt)
      (mul_ne_zero (hane z.1 hz.1) ht0)).sub continuousWithinAt_const
  have huc : ContinuousOn (fun z : E × ℝ ↦ u z.1 z.2)
      (P ×ˢ (Ioo (-R) R \ {0})) := by
    intro z hz
    exact (hucAt z ⟨hz.1, hz.2.1⟩ hz.2.2).mono (prod_mono Subset.rfl sdiff_subset)
  have hdc : ContinuousOn (fun z : E × ℝ ↦ deriv (u z.1) z.2)
      (P ×ˢ (Ioo (-R) R \ {0})) := by
    have hac' : ContinuousOn (fun z : E × ℝ ↦ a z.1)
        (P ×ˢ (Ioo (-R) R \ {0})) :=
      hac.comp continuous_fst.continuousOn (fun _ hx ↦ hx.1)
    have hc'₁ : ContinuousOn (fun z : E × ℝ ↦ deriv (f z.1) z.2)
        (P ×ˢ (Ioo (-R) R \ {0})) := hc'.mono (prod_mono Subset.rfl sdiff_subset)
    have hformula := (((hc'₁.sub hac').div hac' (fun z hz ↦ hane z.1 hz.1)).sub huc).div
      continuous_snd.continuousOn (fun z hz ↦ hz.2.2)
    apply hformula.congr
    intro z hz
    exact (hdiff z.1 hz.1 z.2 hz.2.1 hz.2.2).1.deriv
  have huc₀ : ContinuousOn (fun z : E × ℝ ↦ u₀ z.1 z.2) (P ×ˢ Ioo (-R) R) := by
    intro z hz
    by_cases ht0 : z.2 = 0
    · obtain ⟨K, hK, hKb⟩ := hest (R / 2) (by linarith) (by linarith)
      change Filter.Tendsto _ _ (nhds (u₀ z.1 z.2))
      simp only [u₀, ht0, ite_true]
      apply squeeze_zero_norm' (a := fun y : E × ℝ ↦ K * |y.2|)
      · have hsmall : ∀ᶠ y : E × ℝ in nhds z, |y.2| < R / 2 :=
          (isOpen_lt (continuous_abs.comp continuous_snd) continuous_const).mem_nhds
            (by change |z.2| < R / 2; simpa only [ht0, abs_zero] using half_pos hR)
        filter_upwards [self_mem_nhdsWithin, hsmall.filter_mono nhdsWithin_le_nhds] with y hy hyt
        simp only [Real.norm_eq_abs]
        by_cases hy0 : y.2 = 0
        · simp [hy0]
        · simpa only [ite_eq_right hy0] using (hKb y.1 hy.1 y.2 (abs_pos.mpr hy0) hyt.le).1
      · have hmajorant : Continuous (fun y : E × ℝ ↦ K * |y.2|) :=
          continuous_const.mul (continuous_abs.comp continuous_snd)
        have htend := (hmajorant.continuousAt (x := z)).tendsto.mono_left
          (nhdsWithin_le_nhds (s := P ×ˢ Ioo (-R) R))
        simpa only [ht0, abs_zero, mul_zero] using htend
    · apply (hucAt z hz ht0).congr_of_eventuallyEq
      · have hne : ∀ᶠ y : E × ℝ in nhds z, y.2 ≠ 0 :=
          (isOpen_ne.preimage continuous_snd).mem_nhds ht0
        filter_upwards [hne.filter_mono nhdsWithin_le_nhds] with y hy
        exact ite_eq_right hy
      · exact ite_eq_right ht0
  refine ⟨huc, hdc, huc₀, hdiff, ?_⟩
  intro r hr hrR
  obtain ⟨K, hK, hKb⟩ := hest r hr hrR
  let δ := min r (1 / (2 * (3 * K + 1)))
  have hden : 0 < 2 * (3 * K + 1) := by positivity
  have hδ : 0 < δ := lt_min hr (div_pos zero_lt_one hden)
  have hδr : δ ≤ r := min_le_left _ _
  have hhalf : ∀ t : ℝ, |t| < δ → K * |t| ≤ (1 / 2 : ℝ) := by
    intro t ht
    have ht' : |t| ≤ 1 / (2 * (3 * K + 1)) := ht.le.trans (min_le_right _ _)
    have hprod := (le_div_iff₀ hden).mp ht'
    nlinarith [abs_nonneg t]
  have hsmall : ∀ p ∈ P, ∀ t : ℝ, 0 < |t| → |t| < δ →
      |u p t| + |t * deriv (u p) t| ≤ 3 * K * |t| ∧ |u p t| ≤ (1 / 2 : ℝ) := by
    intro p hp t ht0 htδ
    obtain ⟨h₁, h₂⟩ := hKb p hp t ht0 (htδ.le.trans hδr)
    exact ⟨by linarith, h₁.trans (hhalf t htδ)⟩
  refine ⟨3 * K, δ, by positivity, hδ, hδr, hsmall, ?_⟩
  intro p hp t ht
  have habs : |t| < δ := by simpa only [abs_of_pos ht.1] using ht.2
  have hu : |u p t| ≤ (1 / 2 : ℝ) := (hsmall p hp t (abs_pos.mpr (ne_of_gt ht.1)) habs).2
  have htR : t ∈ Ioo (-R) R := ⟨by linarith [ht.1], lt_trans ht.2 (hδr.trans_lt hrR)⟩
  have heq := (hdiff p hp t htR (ne_of_gt ht.1)).2
  have hpos : 0 < a p * t := mul_pos (ha p hp) ht.1
  obtain ⟨hul, huur⟩ := abs_le.mp hu
  constructor <;> nlinarith [mul_nonneg hpos.le (by linarith : 0 ≤ u p t + 1 / 2),
    mul_nonneg hpos.le (by linarith : 0 ≤ 1 / 2 - u p t)]

end Hilbert16
