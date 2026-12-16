/-
Copyright (c) 2026 The Formal Conjectures Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Conjectures Authors
-/

/- Modified by OpenAI and Lean Pool. -/

module

public import LeanPool.ExtendedRiemannHypothesis.Main

/-!
# The extended Riemann hypothesis in the formulation of Formal Conjectures

Uniqueness of analytic continuation gives the formulation over number fields in any universe.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory

open ExtendedRiemannHypothesis Transcendence.Arith
open NumberField Filter
open scoped Topology

namespace ERH

open scoped Classical in
/-- `Z` is a Dedekind zeta function of the number field `K`: it is holomorphic away from $s = 1$
and agrees with the Dedekind zeta series of `K` on $\operatorname{Re} s > 1$, where that series
converges. Such a `Z` is uniquely determined on $\mathbb{C} \setminus \{1\}$.

Mathlib's `NumberField.dedekindZeta` is only the Dirichlet series. Outside
$\operatorname{Re} s > 1$ it takes the junk value $0$, so we quantify over continuations
instead. -/
def IsDedekindZeta (K : Type*) [Field K] [NumberField K] (Z : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ Z {1}ᶜ ∧ ∀ s : ℂ, 1 < s.re → Z s = NumberField.dedekindZeta K s

open scoped Classical in
/-- The **Extended Riemann Hypothesis** for a number field $K$: every zero of (the analytic
continuation of) the Dedekind zeta function $\zeta_K$ in the critical strip
$0 < \operatorname{Re} s < 1$ has real part $\frac{1}{2}$. -/
def ExtendedRiemannHypothesis (K : Type*) [Field K] [NumberField K] : Prop :=
  ∀ Z : ℂ → ℂ, IsDedekindZeta K Z → ∀ s : ℂ, 0 < s.re → s.re < 1 → Z s = 0 → s.re = 1 / 2

-- The same ideal correspondence as Artin.Dedekind.transport, allowing K in any universe.
open scoped Classical in
private theorem dedekindZeta_eq {K : Type*} [Field K] [NumberField K]
    {F : Type} [Field F] [NumberField F] (e : K ≃+* F) :
    dedekindZeta K = dedekindZeta F := by
  let f := RingOfIntegers.mapRingEquiv e
  let r := f.symm.idealComapOrderIso.toEquiv
  have he (I) : I.absNorm = (r I).absNorm := by
    rw [Ideal.absNorm_apply, Ideal.absNorm_apply]
    exact Nat.card_congr (Ideal.quotientEquiv I (r I) f (Ideal.map_comap_of_equiv f).symm).toEquiv
  exact congrArg LSeries (funext fun n => congrArg Nat.cast
    (Nat.card_congr (r.subtypeEquiv (fun I => by rw [he]))))

open scoped Classical in
/-- The **Extended Riemann Hypothesis**: for every number field $K$, all zeros of the Dedekind
zeta function $\zeta_K$ in the critical strip $0 < \operatorname{Re} s < 1$ have real part
$\frac{1}{2}$. -/
theorem extended_riemann_hypothesis (K : Type*) [Field K] [NumberField K] :
    ExtendedRiemannHypothesis K := by
  intro Z hZ s h0 h1 hs
  -- Realize K in ℂ so that we can apply the critical-line theorem in universe zero.
  let ι : K →ₐ[ℚ] ℂ := IsAlgClosed.lift
  let e := ι.equivFieldRange.toRingEquiv
  let := NumberField.of_ringEquiv _ _ e
  obtain ⟨g, hg, hg1, heq, hline⟩ := dedekindZeta_criticalLine ι.fieldRange
  have hc : IsContinuation ι.fieldRange g := ⟨hg, hg1, heq⟩
  have hEq : Set.EqOn Z (meromorphicZeta g) {1}ᶜ := by
    refine AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
      (hZ.1.analyticOnNhd isOpen_compl_singleton) (fun z hz => hc.analyticAt hz)
      (isConnected_compl_singleton_of_one_lt_rank (by rw [Complex.rank_real_complex]; norm_num)
        (1 : ℂ)).isPreconnected (z₀ := 2) (by norm_num) ?_
    filter_upwards [eventually_one_lt_re] with z hz
    rw [hZ.2 z hz, dedekindZeta_eq e, hc.meromorphicZeta_eq hz]
  have hne : s ≠ 1 := by rintro rfl; simp at h1
  exact hline s h0 h1 ((meromorphicZeta_zero_iff hne).mp ((hEq hne).symm.trans hs))

end ERH

end OAI.NumberTheory
