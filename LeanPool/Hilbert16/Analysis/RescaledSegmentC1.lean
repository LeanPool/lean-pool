/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Topology.MetricSpace.Pseudo.Basic
public import Mathlib.Topology.Order.LeftRightNhds
public import LeanPool.Hilbert16.Analysis.WeightedErrorRescaling
public import LeanPool.Hilbert16.Proof.Analysis.VariablePowerC1
public import Mathlib.Topology.MetricSpace.Algebra

/-!
# C¹ convergence of a rescaled corner segment

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.4, lines 269–280;
`coord/PROOF_ROUTE.md`, Section 2, items 4–5. DAG node: `G11_RescaledSegmentC1`.

This is the analytic step from a weighted Dulac remainder to the normalized segment
limit. The host supplies the scale, coefficient, exponent and remainder satisfying the
displayed hypotheses. All functions below are explicit local abbreviations in real
functions; no alternative word, host or C¹ convergence definition is introduced.
-/

@[expose] public section

namespace Hilbert16

open Set Filter
open scoped Topology

/-- Singularly rescaled weighted errors and a varying exponent give a C¹ segment limit.

Source: §2.4, lines 269–280, of
`literature/source/Hilbert16_PowerLowerBound_Proof.tex`; the seven-step agent expansion
in DAG node `G11_RescaledSegmentC1`. This supplies the segment limit on the source's
positive compact tube after the authorized forward-Dulac and approximate-calibration
corrections. It does not assume a host realization or invoke the downstream return theorem.

The scale, coefficient and exponent paths need only converge as sigma tends to zero
from above. `hsmall` is one eventual condition, with a uniform remainder bound on the
positive physical interval `(0,tStar)`. The constant C has no sign hypothesis: tStar>0
and the nonnegative left side force C≥0. No sign assumption is made on a, b or c.

The error estimates are pointwise on `Icc m M`, equivalently bounds for their suprema.
The `IsGreatest` clause identifies the derivative-bound constant with the actual maximum
of `x^(η-1)` on that interval. All derivatives are ordinary derivatives in the spatial
variable. The fixed open positive neighborhood V makes these derivatives meaningful at
the endpoints and when m=M. Neither a derivative at the physical input zero nor a
derivative in sigma is asserted. The two `TendstoUniformlyOn` clauses express C¹ convergence.

Natural-language proof:

1. Intersect the eventual hypotheses into one positive sigma interval. Choose one sigma
   there and substitute t=tStar/2 in its weighted bound. The left side is nonnegative and
   t^η>0, so C≥0. This supplies the nonnegative-constant premise of the weighted-error
   child without adding any assumption to this theorem.

2. Apply G11_WeightedErrorRescaling. For all sufficiently small sigma, lambda>0 and
   2M*lambda<tStar. The fixed interval V=(m/2,2M) contains J=[m,M] and maps into
   (0,tStar) under x↦lambda*x. The composition E_sigma is C¹ on V. The chain rule gives
   E_sigma'(x)=lambda*e_sigma'(lambda*x). Substituting t=lambda*x in the weighted bound
   and dividing only by positive numbers gives
   |E_sigma(x)|≤C*lambda^η*x^η and
   |E_sigma'(x)|≤C*lambda^η*x^(η-1).
   Positive-base power identities separate lambda and x. Since η>0, x^η≤M^η on J.
   For exponent η-1, monotonicity when η≥1 and antitonicity when η≤1 show that the
   maximum is Bη=max(m^(η-1),M^(η-1)), attained at an endpoint. This proves `IsGreatest`
   and the two quantitative bounds. Put A_sigma=C*lambda^η*M^η and
   B_sigma=C*lambda^η*Bη. Both tend to zero because lambda→0 and η>0.

3. Apply G11_VariablePowerC1 to v→ν on J. Write P_sigma(x)=x^(v(sigma)),
   D_sigma(x)=v(sigma)*x^(v(sigma)-1), P(x)=x^ν and D(x)=ν*x^(ν-1).
   It gives uniform convergence P_sigma→P and D_sigma→D and a common bound B>0
   for all four functions on J for small sigma. Its proof uses joint continuity on
   a compact exponent/input rectangle whose inputs are bounded below by m>0.
   Also b→c gives the eventual bound |b(sigma)|≤B_b=|c|+1.

4. For each such sigma, positive real powers are C¹ on V and E_sigma is C¹ there.
   Addition and multiplication make f_sigma and f C¹ on V. The real-power, product,
   sum and chain derivative rules give
   f_sigma'=b(sigma)*(D_sigma*(1+E_sigma)+P_sigma*E_sigma') and f'=c*D.
   Every parameter is frozen during this differentiation. Ordinary derivatives exist
   throughout the open V, so these formulas also apply at both endpoints of J.

5. Expand f_sigma-f=(b-c)*P_sigma+c*(P_sigma-P)+b*P_sigma*E_sigma.
   At every x∈J its absolute value is at most
   B*|b-c|+|c|*|P_sigma(x)-P(x)|+B_b*B*A_sigma.
   The first and third terms tend to zero independently of x and the second does so
   uniformly. The unrestricted constant translation a cancels exactly.

6. Expand the derivative error as
   (b-c)*D_sigma+c*(D_sigma-D)+b*D_sigma*E_sigma+b*P_sigma*E_sigma'.
   Its absolute value on J is at most
   B*|b-c|+|c|*|D_sigma(x)-D(x)|+B_b*B*(A_sigma+B_sigma).
   Again all three contributions tend uniformly to zero. No bound on the physical
   derivative e_sigma' alone near zero is needed: the chain-rule factor lambda has
   already given the ordinary derivative error its full lambda^η decay.

7. Given θ>0, intersect the finitely many eventual conditions making each contribution
   in steps 5 and 6 less than θ/3. Use the tolerance θ/(3*(1+|c|)) for both power
   errors, avoiding division by a possibly zero coefficient. The metric characterization
   of uniform convergence gives the two final limits. Retain the common domain and
   regularity threshold from steps 2 and 4 and their quantitative estimates. Continuous
   functions on J attain their extrema, so the pointwise bounds also give the advertised
   supremum bounds. This includes C=0, η=1, η<1, ν<1 and m=M without extra cases.
-/
theorem rescaled_segment_c1 (a c C ν η tStar m M : ℝ)
    (scale b v : ℝ → ℝ) (error : ℝ → ℝ → ℝ)
    (hm : 0 < m) (hmM : m ≤ M) (_hν : 0 < ν) (hη : 0 < η) (htStar : 0 < tStar)
    (hscale : Tendsto scale (𝓝[>] (0 : ℝ)) (𝓝 0))
    (hb : Tendsto b (𝓝[>] (0 : ℝ)) (𝓝 c))
    (hv : Tendsto v (𝓝[>] (0 : ℝ)) (𝓝 ν))
    (hsmall : ∀ᶠ σ in 𝓝[>] (0 : ℝ),
      0 < scale σ ∧ ContDiffOn ℝ 1 (error σ) (Ioo 0 tStar) ∧
      ∀ t ∈ Ioo 0 tStar,
        |error σ t| + t * |deriv (error σ) t| ≤ C * Real.rpow t η) :
    let E : ℝ → ℝ → ℝ := fun σ x ↦ error σ (scale σ * x)
    let fParam : ℝ → ℝ → ℝ := fun σ x ↦
      a + b σ * Real.rpow x (v σ) * (1 + E σ x)
    let f : ℝ → ℝ := fun x ↦ a + c * Real.rpow x ν
    let Bη : ℝ := max (Real.rpow m (η - 1)) (Real.rpow M (η - 1))
    IsGreatest ((fun x : ℝ ↦ Real.rpow x (η - 1)) '' Icc m M) Bη ∧
    (∃ ε : ℝ, 0 < ε ∧ ∃ V : Set ℝ,
      IsOpen V ∧ Icc m M ⊆ V ∧ V ⊆ Ioi 0 ∧ ContDiffOn ℝ 1 f V ∧
      ∀ σ ∈ Ioo 0 ε,
        MapsTo (fun x ↦ scale σ * x) V (Ioo 0 tStar) ∧
        ContDiffOn ℝ 1 (E σ) V ∧ ContDiffOn ℝ 1 (fParam σ) V ∧
        ∀ x ∈ Icc m M,
          |E σ x| ≤ C * Real.rpow (scale σ) η * Real.rpow M η ∧
          |deriv (E σ) x| ≤ C * Real.rpow (scale σ) η * Bη) ∧
    TendstoUniformlyOn fParam f (𝓝[>] (0 : ℝ)) (Icc m M) ∧
    TendstoUniformlyOn (fun σ ↦ deriv (fParam σ)) (deriv f)
      (𝓝[>] (0 : ℝ)) (Icc m M) := by
  dsimp only
  have hC : 0 ≤ C := by
    obtain ⟨σ, hσ⟩ := hsmall.exists
    have ht : 0 < tStar / 2 := half_pos htStar
    have hbound := hσ.2.2 (tStar / 2) ⟨ht, half_lt_self htStar⟩
    have hnonneg := add_nonneg (abs_nonneg (error σ (tStar / 2)))
      (mul_nonneg ht.le (abs_nonneg (deriv (error σ) (tStar / 2))))
    exact nonneg_of_mul_nonneg_left (hnonneg.trans hbound) (Real.rpow_pos_of_pos ht η)
  obtain ⟨hVo, hJV, hVpos, hmax, ⟨ε, hε, hlocal⟩, hE, hdE⟩ :=
    weighted_error_rescaling C η tStar m M scale error hm hmM hη htStar hC hscale hsmall
  obtain ⟨hparam, hlimit, hP, hD, _⟩ := variable_power_c1 m M ν v hm hmM hv
  let J : Set ℝ := Icc m M
  let V : Set ℝ := Ioo (m / 2) (2 * M)
  let E : ℝ → ℝ → ℝ := fun σ x ↦ error σ (scale σ * x)
  have hJpos : J ⊆ Ioi 0 := fun x hx ↦ lt_of_lt_of_le hm hx.1
  have hf : ContDiffOn ℝ 1 (fun x ↦ a + c * Real.rpow x ν) V :=
    contDiffOn_const.add (contDiffOn_const.mul (hlimit.1.mono hVpos))
  refine ⟨hmax, ⟨ε, hε, V, hVo, hJV, hVpos, hf, ?_⟩, ?_, ?_⟩
  · intro σ hσ
    obtain ⟨hmap, hreg, _, hbounds⟩ := hlocal σ hσ
    refine ⟨hmap, hreg, ?_, ?_⟩
    · exact contDiffOn_const.add ((contDiffOn_const.mul ((hparam σ).1.mono hVpos)).mul
        (contDiffOn_const.add hreg))
    · intro x hx
      obtain ⟨he, heM, hd, hdM⟩ := hbounds x hx
      exact ⟨he.trans heM, hd.trans hdM⟩
  · have hbU := hb.tendstoUniformlyOn_const J
    have h1 : TendstoUniformlyOn (fun _ : ℝ ↦ fun _ : ℝ ↦ (1 : ℝ))
        (fun _ ↦ (1 : ℝ)) (𝓝[>] (0 : ℝ)) J :=
      tendsto_const_nhds.tendstoUniformlyOn_const J
    have h1E : TendstoUniformlyOn (fun σ x ↦ 1 + E σ x) (fun _ ↦ (1 : ℝ))
        (𝓝[>] (0 : ℝ)) J := by
      simpa only [Pi.add_def, add_zero] using h1.add hE
    have hPc : ContinuousOn (fun x ↦ Real.rpow x ν) J :=
      hlimit.1.continuousOn.mono hJpos
    have hBP := hbU.tendstoLocallyUniformlyOn.mul₀ hP.tendstoLocallyUniformlyOn
      continuousOn_const hPc
    have hprod := hBP.mul₀ h1E.tendstoLocallyUniformlyOn
      (continuousOn_const.mul hPc) continuousOn_const
    have hprodU :=
      (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact isCompact_Icc).mp hprod
    have haU : TendstoUniformlyOn (fun _ : ℝ ↦ fun _ : ℝ ↦ a) (fun _ ↦ a)
        (𝓝[>] (0 : ℝ)) J := tendsto_const_nhds.tendstoUniformlyOn_const J
    simpa only [Pi.add_def, Pi.mul_def, mul_one, E] using haU.add hprodU
  · have hPc : ContinuousOn (fun x ↦ Real.rpow x ν) J :=
      hlimit.1.continuousOn.mono hJpos
    have hDc : ContinuousOn (fun x ↦ ν * Real.rpow x (ν - 1)) J := by
      apply continuousOn_const.mul
      exact continuousOn_id.rpow_const (fun x hx ↦ Or.inl (ne_of_gt (hJpos hx)))
    have h1 : TendstoUniformlyOn (fun _ : ℝ ↦ fun _ : ℝ ↦ (1 : ℝ))
        (fun _ ↦ (1 : ℝ)) (𝓝[>] (0 : ℝ)) J :=
      tendsto_const_nhds.tendstoUniformlyOn_const J
    have h1E : TendstoUniformlyOn (fun σ x ↦ 1 + E σ x) (fun _ ↦ (1 : ℝ))
        (𝓝[>] (0 : ℝ)) J := by
      simpa only [Pi.add_def, add_zero] using h1.add hE
    have hD1E := hD.tendstoLocallyUniformlyOn.mul₀ h1E.tendstoLocallyUniformlyOn
      hDc continuousOn_const
    have hPEd := hP.tendstoLocallyUniformlyOn.mul₀ hdE.tendstoLocallyUniformlyOn
      hPc continuousOn_const
    have hsum := hD1E.add hPEd
    have hbc := (hb.tendstoUniformlyOn_const J).tendstoLocallyUniformlyOn
    have hprod := hbc.mul₀ hsum continuousOn_const
      ((hDc.mul continuousOn_const).add (hPc.mul continuousOn_const))
    have hprodU :=
      (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact isCompact_Icc).mp hprod
    have hformula : TendstoUniformlyOn
        (fun σ x ↦ b σ * (v σ * Real.rpow x (v σ - 1) * (1 + E σ x) +
          Real.rpow x (v σ) * deriv (E σ) x))
        (fun x ↦ c * (ν * Real.rpow x (ν - 1))) (𝓝[>] (0 : ℝ)) J := by
      simpa only [Pi.add_def, Pi.mul_def, mul_one, mul_zero, add_zero] using hprodU
    have hdf : EqOn (fun x ↦ c * (ν * Real.rpow x (ν - 1)))
        (deriv (fun x ↦ a + c * Real.rpow x ν)) J := by
      intro x hx
      exact (((hlimit.2 x (hJpos hx)).const_mul c).const_add a).deriv.symm
    apply (hformula.congr_right hdf).congr
    have hevent : ∀ᶠ σ in 𝓝[>] (0 : ℝ), σ ∈ Ioo 0 ε :=
      Ioo_mem_nhdsGT hε
    filter_upwards [hevent] with σ hσ
    intro x hx
    have hEp : HasDerivAt (E σ) (deriv (E σ) x) x :=
      (((hlocal σ hσ).2.1.contDiffAt (hVo.mem_nhds (hJV hx))).differentiableAt
        one_ne_zero).hasDerivAt
    have hd := ((((hparam σ).2 x (hJpos hx)).const_mul (b σ)).mul
      (hEp.const_add 1)).const_add a
    have hid := hd.deriv
    simp only [Pi.mul_apply, E] at hid
    rw [hid]
    ring

end Hilbert16
