/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import LeanPool.Hilbert16.Proof.Analysis.PositiveOrbitBounds
public import LeanPool.Hilbert16.Proof.Analysis.ScalarLogPassageEstimate
public import LeanPool.Hilbert16.Proof.Analysis.LogExitRegularity

/-!
# Uniform logarithmic error in a normalized forward saddle passage

Source: `coord/PROOF_ROUTE.md`, Section 2, item 4, supplying the corrected forward
passage argument omitted in `literature/source/Hilbert16_PowerLowerBound_Proof.tex`,
§2.4, proof of Lemma 2.3, lines 265–267. DAG node: `G09C_LogPassageEstimate`.

The input section is `x = 1` at `y = s`; the output is at `y = 1`. The exponent
is the stable-to-unstable rate ratio `nu`. The conclusion includes an actual unique
solution, so the weighted estimate is not a hypothesis about a freely chosen map.
No regularity of `nu` is needed for the uniform bounds or smoothness at fixed `p`.
Joint parameter regularity is asserted only under the corresponding extra premise.
-/

@[expose] public section

noncomputable section

open Set
open scoped ContDiff

namespace Hilbert16

/-- The positive normalized passage and its uniform weighted logarithmic error.

Source: `coord/PROOF_ROUTE.md`, Section 2, item 4; manuscript §2.4, lines 265–267.
DAG node: `G09C_LogPassageEstimate`. Its three proof children are
`G09C_PositiveOrbitBounds`, `G09C_PowerIntegralMajorant`, and
`G09C_MovingInitialLogVariation`.

The coordinates of `Ω` are `(p,x,y)`. The existential `X p s y` is the solution
with moving initial time `s` and fixed initial value `1`. Its local open smooth
domain contains the whole positive triangular passage, including both sides of
the diagonal `y = s`. Thus partial derivatives in `s` at fixed `y` are ordinary
derivatives. The displayed `d`, `I`, and `e` are concrete expressions in `X`;
the integral for `I` is a proper interval integral, since `s > 0`.
Uniqueness is stated on `[s,1]` for continuous paths in `Ω` solving the ODE in
the interior, so it does not depend on arbitrary values of total functions outside
the passage. The final clause provides smooth extensions of the three exit functions
to an open neighborhood when `nu` is smooth near `P`.

Proof, following the six steps of the DAG:

1. If `P` is empty all assertions about its points are vacuous; take positive
constants and arbitrary total functions. Otherwise the mixed bound at `x=y=1`
implies `M ≥ 0`, and the rate bounds imply `0 < nu_min ≤ nu_max`. Apply
`G09C_PositiveOrbitBounds`. Locally, the smooth vector field with independent rate
`r` is `x*(-r+E(p,x,y))/y` on `y>0`. G09D on a singleton reference interval gives
local existence without assuming the passage already exists. While `0<x≤1`,
`-(nu_max+M)/y ≤ (log x)' ≤ -c/y`. Integration and a first-exit argument give
`(s/y)^(nu_max+M) ≤ x ≤ (s/y)^c ≤ 1`. The resulting compact positive rectangle
for each fixed `s>0` permits finite continuation through `y=1`. G09D along the
completed reference path gives a smooth local family, also across `y=s`.
Uniqueness identifies overlapping families, giving the open domain in the statement.

2. Put `A=M/(1-eta)`. For any `s≤b≤1`, the power-integral child uses
`x≤(s/y)^c≤s^eta*y^(-eta)` and integrates to obtain
`∫_s^b x dy ≤ s^eta/(1-eta)`. The mixed bounds therefore give
`|I|≤A*s^eta` and `∫_s^b |x*E_x|dy/y≤A*s^eta`. All integrands are continuous
on a positive closed interval. No improper integral or differentiation at zero occurs.

3. At fixed `p`, the moving-initial variation child gives
`log d=nu*log s+I`, hence `d=s^nu*exp I`. With `Z=s*partial_s(log X)`,
differentiating the diagonal `log X(s,s)=0` gives `Z(s,s)=nu-E(p,1,s)`.
Commuting the smooth mixed derivatives gives `partial_y Z=(x*E_x/y)*Z`.
The integrating factor yields
`Z(s,y)=(nu-E(p,1,s))*exp(∫_s^y x*E_x/r dr)`. Step 2 then bounds
`|Z|` by `B=(nu_max+M)*exp A`, uniformly in `p,s,y` on the passage.

4. On a compact positive-time neighborhood of each reference passage, differentiate
the integral with its moving lower endpoint. The exact identity is
`s*I'(s)=-E(p,1,s)+∫_s^1 x*E_x*Z dy/y`. The boundary term is bounded by
`M*s`; the integral is bounded by `B*A*s^eta`. Since `s≤s^eta`, one may take
`K=1+M+A*(1+B)` for `|I|+|s*I'|`. The alternative identity
`s*I'=Z(s,1)-nu` checks the boundary sign. Smoothness of `I` also follows
from `I=log d-nu*log s` on `0<s<1`.

5. Since `|I|≤A`, the mean-value theorem gives `|exp I-1|≤exp A*|I|`.
The chain rule gives `s*e'=exp I*(s*I')`. Thus `K'=exp A*K` works.
The lower comparison proves `d>0`, and `d≤s^c<1` proves the strict upper bound.

6. The independent-rate local solution map is smooth in `(p,r,s,y)`. If `nu`
is continuous on `P`, composition with `(p,nu(p))` makes the exit and its
`s` derivative jointly continuous. The logarithmic exit identity and chain rule
give the same conclusion for `I,e` and their `s` derivatives. If `nu` is smooth
on an open set containing `P`, the corresponding local smooth exit maps agree
by ODE uniqueness and glue to an open neighborhood of `P × (0,1)`. This yields
the final smooth extensions. No denominator `nu-1` or `c-1` occurs, so resonance
is allowed. No smoothness at `s=0` or bound on parameter derivatives there is asserted.

Edge checks: for `E=0`, `X=(s/y)^nu`, `I=e=0`, and `Z=nu`. A discontinuous
bounded `nu(p)` can make this exit discontinuous in `p`; hence joint regularity
is conditional. `eta=1` and `s=0` are excluded. Ratios below one, `c=1`, zero
error, an empty parameter set, and zero-dimensional parameter spaces are allowed.
-/
theorem logPassageEstimate
    {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
    (P : Set Q) (hP : IsCompact P)
    (Ω : Set (Q × ℝ × ℝ)) (hΩ : IsOpen Ω)
    (hbox : P ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ⊆ Ω)
    (E : Q → ℝ → ℝ → ℝ)
    (hE : ContDiffOn ℝ ∞ (fun z : Q × ℝ × ℝ ↦ E z.1 z.2.1 z.2.2) Ω)
    (nu : Q → ℝ) (nu_min nu_max M c eta : ℝ)
    (hnu_min : 0 < nu_min)
    (hnu : ∀ p ∈ P, nu_min ≤ nu p ∧ nu p ≤ nu_max)
    (hc : 0 < c) (heta : 0 < eta) (heta_one : eta < 1) (heta_c : eta < c)
    (hrate : ∀ p ∈ P, ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1,
      c ≤ nu p - E p x y)
    (hmixed : ∀ p ∈ P, ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1,
      |E p x y| + |x * deriv (fun u ↦ E p u y) x| ≤ M * x * y) :
    ∃ (X : Q → ℝ → ℝ → ℝ) (K K' : ℝ),
      let d : Q → ℝ → ℝ := fun p s ↦ X p s 1
      let I : Q → ℝ → ℝ := fun p s ↦ ∫ y in s..1, E p (X p s y) y / y
      let e : Q → ℝ → ℝ := fun p s ↦ Real.exp (I p s) - 1
      0 < K ∧ 0 < K' ∧
      (∀ p ∈ P, ∃ U : Set (ℝ × ℝ), IsOpen U ∧
        {z : ℝ × ℝ | z.1 ∈ Ioo 0 1 ∧ z.2 ∈ Icc z.1 1} ⊆ U ∧
        ContDiffOn ℝ ∞ (fun z : ℝ × ℝ ↦ X p z.1 z.2) U ∧
        ∀ z ∈ U, 0 < z.2 ∧ 0 < X p z.1 z.2 ∧ (p, X p z.1 z.2, z.2) ∈ Ω ∧
          HasDerivAt (X p z.1) (X p z.1 z.2 * (-nu p + E p (X p z.1 z.2) z.2) /
            z.2) z.2) ∧
      (∀ p ∈ P, ∀ s ∈ Ioo (0 : ℝ) 1, X p s s = 1 ∧
        ∀ y ∈ Icc s 1, (s / y) ^ (nu_max + M) ≤ X p s y ∧
          X p s y ≤ (s / y) ^ c ∧ X p s y ≤ 1) ∧
      (∀ p ∈ P, ∀ s ∈ Ioo (0 : ℝ) 1, ∀ z : ℝ → ℝ,
        ContinuousOn z (Icc s 1) → z s = 1 →
        (∀ y ∈ Icc s 1, (p, z y, y) ∈ Ω) →
        (∀ y ∈ Ioo s 1, HasDerivAt z (z y * (-nu p + E p (z y) y) / y) y) →
        ∀ y ∈ Icc s 1, z y = X p s y) ∧
      (∀ p ∈ P, ContDiffOn ℝ ∞ (d p) (Ioo 0 1) ∧
        ContDiffOn ℝ ∞ (I p) (Ioo 0 1) ∧ ContDiffOn ℝ ∞ (e p) (Ioo 0 1)) ∧
      (∀ p ∈ P, ∀ s ∈ Ioo (0 : ℝ) 1,
        0 < d p s ∧ d p s < 1 ∧
        Real.log (d p s) = nu p * Real.log s + I p s ∧
        d p s = s ^ nu p * Real.exp (I p s) ∧
        d p s = s ^ nu p * (1 + e p s) ∧
        |I p s| + |s * deriv (I p) s| ≤ K * s ^ eta ∧
        |e p s| + s * |deriv (e p) s| ≤ K' * s ^ eta) ∧
      (ContinuousOn nu P →
        ContinuousOn (fun z : Q × ℝ ↦ d z.1 z.2) (P ×ˢ Ioo 0 1) ∧
        ContinuousOn (fun z : Q × ℝ ↦ deriv (d z.1) z.2) (P ×ˢ Ioo 0 1) ∧
        ContinuousOn (fun z : Q × ℝ ↦ I z.1 z.2) (P ×ˢ Ioo 0 1) ∧
        ContinuousOn (fun z : Q × ℝ ↦ deriv (I z.1) z.2) (P ×ˢ Ioo 0 1) ∧
        ContinuousOn (fun z : Q × ℝ ↦ e z.1 z.2) (P ×ˢ Ioo 0 1) ∧
        ContinuousOn (fun z : Q × ℝ ↦ deriv (e z.1) z.2) (P ×ˢ Ioo 0 1)) ∧
      (∀ V : Set Q, IsOpen V → P ⊆ V → ContDiffOn ℝ ∞ nu V →
        ∃ (W : Set (Q × ℝ)) (d₀ I₀ e₀ : Q × ℝ → ℝ),
          IsOpen W ∧ P ×ˢ Ioo (0 : ℝ) 1 ⊆ W ∧
          ContDiffOn ℝ ∞ d₀ W ∧ ContDiffOn ℝ ∞ I₀ W ∧ ContDiffOn ℝ ∞ e₀ W ∧
          ∀ z ∈ P ×ˢ Ioo (0 : ℝ) 1,
            d₀ z = d z.1 z.2 ∧ I₀ z = I z.1 z.2 ∧ e₀ z = e z.1 z.2) := by
  classical
  by_cases hne : P.Nonempty
  · obtain ⟨p0, hp0⟩ := hne
    have horder : nu_min ≤ nu_max := (hnu p0 hp0).1.trans (hnu p0 hp0).2
    have hM : 0 ≤ M := by
      have h := hmixed p0 hp0 1 ⟨by norm_num, le_rfl⟩ 1 ⟨by norm_num, le_rfl⟩
      simp only [mul_one] at h
      exact (add_nonneg (abs_nonneg _) (abs_nonneg _)).trans h
    have herror : ∀ p ∈ P, ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1,
        |E p x y| ≤ M * x * y := by
      intro p hp x hx y hy
      exact (le_add_of_nonneg_right (abs_nonneg _)).trans (hmixed p hp x hx y hy)
    obtain ⟨A, Z, hA, hAT, hZ, hconn, hdata, hlocal, hbounds, huniq,
        hd, hcont, hext⟩ := positiveOrbitBounds P hP Ω hΩ hbox E hE nu
      nu_min nu_max M c hnu_min horder hnu hM hc hrate herror
    let X : Q → ℝ → ℝ → ℝ := fun p s y ↦ Z p (nu p) s y
    let d : Q → ℝ → ℝ := fun p s ↦ X p s 1
    let I : Q → ℝ → ℝ := fun p s ↦ ∫ y in s..1, E p (X p s y) y / y
    let e : Q → ℝ → ℝ := fun p s ↦ Real.exp (I p s) - 1
    let a := M / (1 - eta)
    let b := (nu_max + M) * Real.exp a
    let K := 1 + M + a * (1 + b)
    let K' := Real.exp a * K
    have hscalar (p : Q) (hp : p ∈ P) :
        0 < K ∧ 0 < K' ∧
        ContDiffOn ℝ ∞ (I p) (Ioo 0 1) ∧ ContDiffOn ℝ ∞ (e p) (Ioo 0 1) ∧
        ∀ s ∈ Ioo (0 : ℝ) 1,
          0 < d p s ∧ d p s < 1 ∧
          Real.log (d p s) = nu p * Real.log s + I p s ∧
          d p s = s ^ nu p * Real.exp (I p s) ∧
          d p s = s ^ nu p * (1 + e p s) ∧
          |I p s| + |s * deriv (I p) s| ≤ K * s ^ eta ∧
          |e p s| + s * |deriv (e p) s| ≤ K' * s ^ eta := by
      obtain ⟨U, hU, hpass, hX, hXdata⟩ := hlocal p hp
      let Ωp : Set (ℝ × ℝ) := (fun z : ℝ × ℝ ↦ (p, z)) ⁻¹' Ω
      have hΩp : IsOpen Ωp := hΩ.preimage (continuous_const.prodMk continuous_id)
      have hEp : ContDiffOn ℝ ∞ (fun z : ℝ × ℝ ↦ E p z.1 z.2) Ωp :=
        hE.comp (contDiffOn_const.prodMk contDiffOn_id) (fun _ hz ↦ hz)
      exact scalarLogPassageEstimate (nu p) nu_max M c eta
        (hnu_min.le.trans (hnu p hp).1) (hnu p hp).2 hM heta heta_one heta_c.le
        Ωp hΩp (E p) hEp U hU hpass (X p) hX hXdata
        (fun s hs ↦ (hbounds p hp s hs).1)
        (fun s hs y hy ↦ ⟨((hbounds p hp s hs).2 y hy).2.2.1,
          ((hbounds p hp s hs).2 y hy).2.2.1.trans
            ((hbounds p hp s hs).2 y hy).2.2.2⟩)
        (hmixed p hp)
    have hpos : ∀ p ∈ P, ∀ s ∈ Ioo (0 : ℝ) 1, 0 < d p s :=
      fun p hp s hs ↦ ((hscalar p hp).2.2.2.2 s hs).1
    have hlog : ∀ p ∈ P, ∀ s ∈ Ioo (0 : ℝ) 1,
        I p s = Real.log (d p s) - nu p * Real.log s := by
      intro p hp s hs
      linarith [((hscalar p hp).2.2.2.2 s hs).2.2.1]
    have hcd : ContinuousOn nu P →
        ContinuousOn (fun z : Q × ℝ ↦ d z.1 z.2) (P ×ˢ Ioo 0 1) ∧
        ContinuousOn (fun z : Q × ℝ ↦ deriv (d z.1) z.2) (P ×ˢ Ioo 0 1) :=
      fun hn ↦ ⟨(hcont hn).2.2.1, (hcont hn).2.2.2⟩
    have hexd : ∀ V : Set Q, IsOpen V → P ⊆ V → ContDiffOn ℝ ∞ nu V →
        ∃ (W : Set (Q × ℝ)) (d0 : Q × ℝ → ℝ),
          IsOpen W ∧ P ×ˢ Ioo (0 : ℝ) 1 ⊆ W ∧ ContDiffOn ℝ ∞ d0 W ∧
            ∀ z ∈ P ×ˢ Ioo (0 : ℝ) 1, d0 z = d z.1 z.2 := by
      intro V hV hPV hn
      obtain ⟨W0, hW0, hPW0, hZW0, hEq⟩ := hext V nu hV hPV (fun _ _ ↦ rfl) hn
      let f : Q × ℝ → Q × ℝ × ℝ := fun z ↦ (z.1, z.2, 1)
      let W := f ⁻¹' W0
      have hf : ContDiff ℝ ∞ f := contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const)
      refine ⟨W, fun z ↦ Z z.1 (nu z.1) z.2 1, hW0.preimage hf.continuous, ?_,
        hZW0.comp hf.contDiffOn (fun _ hz ↦ hz), ?_⟩
      · intro z hz
        exact hPW0 ⟨hz.1, hz.2, hz.2.2.le, le_rfl⟩
      · intro z hz
        rfl
    obtain ⟨hregular, hsmooth⟩ := logExitRegularity P nu d I hpos hd hlog hcd hexd
    refine ⟨X, K, K', (hscalar p0 hp0).1, (hscalar p0 hp0).2.1, hlocal, ?_,
      huniq, ?_, ?_, hregular, hsmooth⟩
    · intro p hp s hs
      refine ⟨(hbounds p hp s hs).1, ?_⟩
      intro y hy
      have hb := (hbounds p hp s hs).2 y hy
      exact ⟨hb.2.1, hb.2.2.1, hb.2.2.1.trans hb.2.2.2⟩
    · intro p hp
      exact ⟨hd p hp, (hscalar p hp).2.2.1, (hscalar p hp).2.2.2.1⟩
    · intro p hp
      exact (hscalar p hp).2.2.2.2
  · have hPempty : P = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
    subst P
    refine ⟨fun _ _ _ ↦ 0, 1, 1, by norm_num, by norm_num, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp
    · simp
    · simp
    · simp
    · simp
    · intro hn
      simp
    · intro V hV hPV hn
      exact ⟨∅, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0, isOpen_empty,
        by simp, contDiffOn_const, contDiffOn_const, contDiffOn_const, by simp⟩

end Hilbert16
