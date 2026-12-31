/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import LeanPool.Hilbert16.Proof.Analysis.SmoothFixedIntervalIntegral
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Smooth division by the two state coordinates

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.4, proof of
Lemma 2.3, lines 265–267; `coord/PROOF_ROUTE.md`, Section 2, item 4.
DAG node: `G09A4_SmoothAxisDivision`.

Once a smooth planar field has invariant coordinate axes, each component factors by
its transverse coordinate. The factors below are proper integrals of scalar partial
derivatives, including on the axes. Their joint smoothness holds on the same open
signed rectangle. The optional diagonal state derivative identifies their origin values
and yields smooth nonlinear remainders vanishing there.

Smoothness of the fixed-interval integrals gives the smooth extension using
the stated cancellations on the axes.
-/

@[expose] public section

noncomputable section

open Set
open scoped ContDiff

namespace Hilbert16.SmoothAxisDivision

/-- The first component divided smoothly by the first state coordinate.
Source: G09A4 proof steps 1–3. The integral of the ordinary first-coordinate partial
also specifies its value at the axis; it is not totalized division by `z.1`. -/
def firstFactor {E : Type*} (Z : E → (ℝ × ℝ) → ℝ × ℝ) (p : E) (z : ℝ × ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..1, deriv (fun u ↦ (Z p (u, z.2)).1) (θ * z.1)

/-- The second component divided smoothly by the second state coordinate.
Source: G09A4 proof steps 1–3. The integration segment stays in the signed coordinate
interval, even for negative inputs. This formula also specifies the second-axis value. -/
def secondFactor {E : Type*} (Z : E → (ℝ × ℝ) → ℝ × ℝ) (p : E) (z : ℝ × ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..1, deriv (fun v ↦ (Z p (z.1, v)).2) (θ * z.2)

/-- The nonlinear remainder after separating the first linear rate `-μ`.
Source: G09A4 proof step 5 and the source normal form `u * (-μ + f)`. -/
def normalizedFirstFactor {E : Type*} (Z : E → (ℝ × ℝ) → ℝ × ℝ) (mu : E → ℝ)
    (p : E) (z : ℝ × ℝ) : ℝ :=
  firstFactor Z p z + mu p

/-- The nonlinear remainder after separating the second linear rate `λ`.
Source: G09A4 proof step 5 and the source normal form `v * (λ + g)`. -/
def normalizedSecondFactor {E : Type*} (Z : E → (ℝ × ℝ) → ℝ × ℝ) (lam : E → ℝ)
    (p : E) (z : ℝ × ℝ) : ℝ :=
  secondFactor Z p z - lam p

private theorem mul_mem_symmetric_interval {r x t : ℝ} (hx : x ∈ Ioo (-r) r)
    (ht : t ∈ Icc (0 : ℝ) 1) : t * x ∈ Ioo (-r) r := by
  rw [mem_Ioo, ← abs_lt] at hx ⊢
  calc
    |t * x| = t * |x| := by rw [abs_mul, abs_of_nonneg ht.1]
    _ ≤ |x| := mul_le_of_le_one_left (abs_nonneg x) ht.2
    _ < r := hx

private theorem axis_factorization_of_derivatives
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (U : Set E) (r : ℝ) (Z : E → (ℝ × ℝ) → ℝ × ℝ)
    (haxes : ∀ p ∈ U, ∀ x ∈ Ioo (-r) r, (Z p (0, x)).1 = 0 ∧ (Z p (x, 0)).2 = 0)
    (hA1 : ContDiffOn ℝ ∞ (fun q : E × (ℝ × ℝ) ↦ deriv (fun t ↦ (Z q.1 (t, q.2.2)).1) q.2.1)
      (U ×ˢ (Ioo (-r) r ×ˢ Ioo (-r) r)))
    (hA2 : ContDiffOn ℝ ∞ (fun q : E × (ℝ × ℝ) ↦ deriv (fun t ↦ (Z q.1 (q.2.1, t)).2) q.2.2)
      (U ×ˢ (Ioo (-r) r ×ˢ Ioo (-r) r)))
    (hd1 : ∀ p z, (p, z) ∈ U ×ˢ (Ioo (-r) r ×ˢ Ioo (-r) r) →
      DifferentiableAt ℝ (fun t ↦ (Z p (t, z.2)).1) z.1)
    (hd2 : ∀ p z, (p, z) ∈ U ×ˢ (Ioo (-r) r ×ˢ Ioo (-r) r) →
      DifferentiableAt ℝ (fun t ↦ (Z p (z.1, t)).2) z.2) :
    ∀ p ∈ U, ∀ z ∈ Ioo (-r) r ×ˢ Ioo (-r) r,
      Z p z = (z.1 * firstFactor Z p z, z.2 * secondFactor Z p z) := by
  let S : Set (E × (ℝ × ℝ)) := U ×ˢ (Ioo (-r) r ×ˢ Ioo (-r) r)
  let A1 := fun q : E × (ℝ × ℝ) ↦ deriv (fun t ↦ (Z q.1 (t, q.2.2)).1) q.2.1
  let A2 := fun q : E × (ℝ × ℝ) ↦ deriv (fun t ↦ (Z q.1 (q.2.1, t)).2) q.2.2
  intro p hp z hz
  have ht1 : ∀ t ∈ Icc (0 : ℝ) 1, (p, (t * z.1, z.2)) ∈ S := by
    intro t ht
    exact ⟨hp, mul_mem_symmetric_interval hz.1 ht, hz.2⟩
  have hc1 : ContinuousOn (fun t : ℝ ↦ A1 (p, (t * z.1, z.2))) (Icc 0 1) :=
    hA1.continuousOn.comp (by fun_prop) ht1
  have hdcurve1 : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun t ↦ (Z p (t * z.1, z.2)).1)
        (z.1 * A1 (p, (t * z.1, z.2))) t := by
    intro t ht
    have hd := (hd1 p (t * z.1, z.2) (ht1 t ht)).hasDerivAt
    simpa [A1, smul_eq_mul, Function.comp_def] using
      hd.scomp t ((hasDerivAt_id t).mul_const z.1)
  have heq1 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (by norm_num : (0 : ℝ) ≤ 1)
    (fun t ht ↦ (hdcurve1 t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ hdcurve1 t ⟨ht.1.le, ht.2.le⟩)
    ((hc1.const_mul z.1).intervalIntegrable_of_Icc (by norm_num))
  have he1 : z.1 * firstFactor Z p z = (Z p z).1 := by
    simpa [A1, firstFactor, intervalIntegral.integral_const_mul, (haxes p hp z.2 hz.2).1]
      using heq1
  have ht2 : ∀ t ∈ Icc (0 : ℝ) 1, (p, (z.1, t * z.2)) ∈ S := by
    intro t ht
    exact ⟨hp, hz.1, mul_mem_symmetric_interval hz.2 ht⟩
  have hc2 : ContinuousOn (fun t : ℝ ↦ A2 (p, (z.1, t * z.2))) (Icc 0 1) :=
    hA2.continuousOn.comp (by fun_prop) ht2
  have hdcurve2 : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun t ↦ (Z p (z.1, t * z.2)).2)
        (z.2 * A2 (p, (z.1, t * z.2))) t := by
    intro t ht
    have hd := (hd2 p (z.1, t * z.2) (ht2 t ht)).hasDerivAt
    simpa [A2, smul_eq_mul, Function.comp_def] using
      hd.scomp t ((hasDerivAt_id t).mul_const z.2)
  have heq2 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (by norm_num : (0 : ℝ) ≤ 1)
    (fun t ht ↦ (hdcurve2 t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ hdcurve2 t ⟨ht.1.le, ht.2.le⟩)
    ((hc2.const_mul z.2).intervalIntegrable_of_Icc (by norm_num))
  have he2 : z.2 * secondFactor Z p z = (Z p z).2 := by
    simpa [A2, secondFactor, intervalIntegral.integral_const_mul, (haxes p hp z.1 hz.1).2]
      using heq2
  exact Prod.ext he1.symm he2.symm

/-- Smooth axis factors, their optional spectral normalization, and uniform finite-order bounds.

Source: the first sentence of the proof of Lemma 2.3 in
`literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.4, lines 265–267, expanded
along `coord/PROOF_ROUTE.md`, Section 2, item 4. DAG node: `G09A4_SmoothAxisDivision`.

The first conclusions use only smoothness and the two axis cancellations. In particular
the logarithmic-coordinate and mixed-axis-factor nodes can use them without specifying
spectral data. The last conclusion is conditional on the diagonal derivative identity
for every parameter in U. Neither positivity nor independent smoothness of μ, λ is a
hypothesis. Bounds are uniform for all orders up to an arbitrary fixed N on an inner
compact rectangle, with constants allowed to depend on N and that rectangle.

Proof:
1. Put Ω=U×(-r,r)². The scalar components of Z are smooth by composition with the
   coordinate projections. On Ω, define A₁(q)=D Z₁(q)[(0,1,0)] and
   A₂(q)=D Z₂(q)[(0,0,1)]. By ContDiffOn.fderiv_of_isOpen at infinite order and
   ContDiffOn.clm_apply at the fixed direction vectors, A₁ and A₂ are jointly smooth.
   The curve chain rule applied to u↦(p,u,v) or v↦(p,u,v) identifies them with the
   ordinary scalar partials appearing in firstFactor and secondFactor. Openness of Ω
   gives actual derivatives at every point, regardless of the total extension outside Ω.
2. With external variable q=(p,u,v), set B₁(q,θ)=A₁(p,θ*u,v) and
   B₂(q,θ)=A₂(p,u,θ*v). The respective domains
   O₁={(q,θ):q∈Ω, (p,θ*u,v)∈Ω} and O₂={(q,θ):q∈Ω, (p,u,θ*v)∈Ω}
   are open and contain Ω×[0,1], since |θ*u|≤|u|<r and |θ*v|≤|v|<r there.
   The integrands are smooth by composition with polynomial maps. Apply
   G09B_SmoothFixedIntervalIntegral with external space E×(ℝ×ℝ) and real codomain
   to get joint smoothness of their proper integrals a and b on exactly Ω. This uses
   the helper's finite-order induction, not just first differentiation under an integral.
3. For fixed (p,u,v)∈Ω, the curves c₁(θ)=Z₁(p,θ*u,v) and c₂(θ)=Z₂(p,u,θ*v)
   have derivatives u*A₁(p,θ*u,v) and v*A₂(p,u,θ*v). They are continuous on [0,1],
   as are these derivatives. ContinuousOn.intervalIntegrable_of_Icc supplies their
   integrability. Apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le and
   integral_const_mul to get u*a=Z₁(p,u,v)-Z₁(p,0,v) and
   v*b=Z₂(p,u,v)-Z₂(p,u,0). The axis hypotheses remove the last terms. This proves
   the factorization also for zero and negative coordinates without division.
4. At u=0 the first integrand is constant, giving a(p,0,v)=∂u Z₁(p,0,v) by
   intervalIntegral.integral_const on [0,1]. Likewise b(p,u,0)=∂v Z₂(p,u,0).
   Under the diagonal state-derivative identity, evaluate that linear map on (1,0)
   and (0,1). The coordinate curve chain rule identifies the matching components
   with the partials just computed, yielding a(p,0,0)=-μ(p) and b(p,0,0)=λ(p).
5. These identities express μ=-a(p,0,0) and λ=b(p,0,0). Composing the smooth factors
   with the zero-state slice proves that μ and λ are smooth on U. Pull them back by
   parameter projection and take sums/differences to obtain jointly smooth
   f=a+μ and g=b-λ. Their origin values are zero, and substitution in step 3 gives
   the displayed normalized field. No spectral sign or nonresonance condition is used.
6. For compact P⊆U and 0<ρ<r, the set K=P×[-ρ,ρ]² is compact and lies in Ω.
   ContinuousOn.continuousOn_iteratedFDeriv gives continuity on Ω of every finite
   iterated derivative of each of the smooth maps. Restrict to K and apply
   IsCompact.exists_bound_of_continuousOn in the corresponding multilinear-map
   space. Replace each bound by its maximum with zero and maximize over the finitely
   many orders k≤N and the two or four maps to get one C≥0. This proves the two
   bound clauses. Bounds for mixed coordinate partials follow by evaluating these
   multilinear maps at fixed direction vectors. If P is empty, choose C=0.

Edge cases: empty U, empty P, and a zero-dimensional parameter space are allowed.
For a diagonal linear field a=-μ and b=λ, so both normalized factors vanish identically.
Nonzero axis values of a and b are retained; they are not assigned zero by division.
The assumed C∞ regularity is not inferred from the manuscript's C² straightening sentence.
-/
theorem smooth_axis_division
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (U : Set E) (hU : IsOpen U) (r : ℝ) (hr : 0 < r)
    (Z : E → (ℝ × ℝ) → ℝ × ℝ)
    (hZ : ContDiffOn ℝ ∞ (fun q : E × (ℝ × ℝ) ↦ Z q.1 q.2)
      (U ×ˢ (Ioo (-r) r ×ˢ Ioo (-r) r)))
    (haxes : ∀ p ∈ U, ∀ x ∈ Ioo (-r) r, (Z p (0, x)).1 = 0 ∧ (Z p (x, 0)).2 = 0) :
    ContDiffOn ℝ ∞ (fun q : E × (ℝ × ℝ) ↦ firstFactor Z q.1 q.2)
      (U ×ˢ (Ioo (-r) r ×ˢ Ioo (-r) r)) ∧
    ContDiffOn ℝ ∞ (fun q : E × (ℝ × ℝ) ↦ secondFactor Z q.1 q.2)
      (U ×ˢ (Ioo (-r) r ×ˢ Ioo (-r) r)) ∧
    (∀ p ∈ U, ∀ z ∈ Ioo (-r) r ×ˢ Ioo (-r) r,
      Z p z = (z.1 * firstFactor Z p z, z.2 * secondFactor Z p z)) ∧
    (∀ p ∈ U, ∀ x ∈ Ioo (-r) r,
      firstFactor Z p (0, x) = deriv (fun u ↦ (Z p (u, x)).1) 0 ∧
      secondFactor Z p (x, 0) = deriv (fun v ↦ (Z p (x, v)).2) 0) ∧
    (∀ P : Set E, IsCompact P → P ⊆ U → ∀ ρ : ℝ, 0 < ρ → ρ < r →
      ∀ N : ℕ, ∃ C : ℝ, 0 ≤ C ∧
        ∀ F : E → (ℝ × ℝ) → ℝ, (F = firstFactor Z ∨ F = secondFactor Z) →
          ∀ k : ℕ, k ≤ N → ∀ q ∈ P ×ˢ (Icc (-ρ) ρ ×ˢ Icc (-ρ) ρ),
            ‖iteratedFDeriv ℝ k (fun q : E × (ℝ × ℝ) ↦ F q.1 q.2) q‖ ≤ C) ∧
    (∀ mu lam : E → ℝ,
      (∀ p ∈ U, ∀ z : ℝ × ℝ,
        fderiv ℝ (Z p) (0, 0) z = (-mu p * z.1, lam p * z.2)) →
      ContDiffOn ℝ ∞ mu U ∧ ContDiffOn ℝ ∞ lam U ∧
      (∀ p ∈ U, firstFactor Z p (0, 0) = -mu p ∧ secondFactor Z p (0, 0) = lam p) ∧
      ContDiffOn ℝ ∞ (fun q : E × (ℝ × ℝ) ↦ normalizedFirstFactor Z mu q.1 q.2)
        (U ×ˢ (Ioo (-r) r ×ˢ Ioo (-r) r)) ∧
      ContDiffOn ℝ ∞ (fun q : E × (ℝ × ℝ) ↦ normalizedSecondFactor Z lam q.1 q.2)
        (U ×ˢ (Ioo (-r) r ×ˢ Ioo (-r) r)) ∧
      (∀ p ∈ U, normalizedFirstFactor Z mu p (0, 0) = 0 ∧
        normalizedSecondFactor Z lam p (0, 0) = 0) ∧
      (∀ p ∈ U, ∀ z ∈ Ioo (-r) r ×ˢ Ioo (-r) r,
        Z p z = (z.1 * (-mu p + normalizedFirstFactor Z mu p z),
          z.2 * (lam p + normalizedSecondFactor Z lam p z))) ∧
      (∀ P : Set E, IsCompact P → P ⊆ U → ∀ ρ : ℝ, 0 < ρ → ρ < r →
        ∀ N : ℕ, ∃ C : ℝ, 0 ≤ C ∧
          ∀ F : E → (ℝ × ℝ) → ℝ,
            (F = firstFactor Z ∨ F = secondFactor Z ∨
              F = normalizedFirstFactor Z mu ∨ F = normalizedSecondFactor Z lam) →
            ∀ k : ℕ, k ≤ N → ∀ q ∈ P ×ˢ (Icc (-ρ) ρ ×ˢ Icc (-ρ) ρ),
              ‖iteratedFDeriv ℝ k (fun q : E × (ℝ × ℝ) ↦ F q.1 q.2) q‖ ≤ C)) := by
  let S : Set (E × (ℝ × ℝ)) := U ×ˢ (Ioo (-r) r ×ˢ Ioo (-r) r)
  have hS : IsOpen S := hU.prod (isOpen_Ioo.prod isOpen_Ioo)
  have hzero : (0 : ℝ) ∈ Ioo (-r) r := ⟨by linarith, hr⟩
  let A1 := fun q : E × (ℝ × ℝ) ↦ deriv (fun t ↦ (Z q.1 (t, q.2.2)).1) q.2.1
  have hd1 : ∀ p z, (p, z) ∈ S →
      HasDerivAt (fun t ↦ (Z p (t, z.2)).1)
        ((fderiv ℝ (fun q : E × (ℝ × ℝ) ↦ (Z q.1 q.2).1) (p, z))
          (0, (1, 0))) z.1 := by
    intro p z hz
    have hf := (hZ.fst.differentiableOn (by simp)).differentiableAt (hS.mem_nhds hz)
    have hc : HasDerivAt (fun t : ℝ ↦ (p, (t, z.2))) (0, (1, 0)) z.1 := by
      convert (hasDerivAt_const z.1 p).prodMk
        ((hasDerivAt_id z.1).prodMk (hasDerivAt_const z.1 z.2)) using 1
      simp
    exact hf.hasFDerivAt.comp_hasDerivAt z.1 hc
  have hA1 : ContDiffOn ℝ ∞ A1 S := by
    have h := ((hZ.fst).fderiv_of_isOpen (m := ∞) hS (by simp)).clm_apply
      (contDiffOn_const (c := (0, (1, 0))))
    apply h.congr
    intro q hq
    exact (hd1 q.1 q.2 hq).deriv
  let A2 := fun q : E × (ℝ × ℝ) ↦ deriv (fun t ↦ (Z q.1 (q.2.1, t)).2) q.2.2
  have hd2 : ∀ p z, (p, z) ∈ S →
      HasDerivAt (fun t ↦ (Z p (z.1, t)).2)
        ((fderiv ℝ (fun q : E × (ℝ × ℝ) ↦ (Z q.1 q.2).2) (p, z))
          (0, (0, 1))) z.2 := by
    intro p z hz
    have hf := (hZ.snd.differentiableOn (by simp)).differentiableAt (hS.mem_nhds hz)
    have hc : HasDerivAt (fun t : ℝ ↦ (p, (z.1, t))) (0, (0, 1)) z.2 := by
      convert (hasDerivAt_const z.2 p).prodMk
        ((hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id z.2)) using 1
      simp
    exact hf.hasFDerivAt.comp_hasDerivAt z.2 hc
  have hA2 : ContDiffOn ℝ ∞ A2 S := by
    have h := ((hZ.snd).fderiv_of_isOpen (m := ∞) hS (by simp)).clm_apply
      (contDiffOn_const (c := (0, (0, 1))))
    apply h.congr
    intro q hq
    exact (hd2 q.1 q.2 hq).deriv
  let T1 : (E × (ℝ × ℝ)) × ℝ → E × (ℝ × ℝ) :=
    fun q ↦ (q.1.1, (q.2 * q.1.2.1, q.1.2.2))
  have hT1 : ContDiff ℝ ∞ T1 := by dsimp [T1]; fun_prop
  have hF1 : ContDiffOn ℝ ∞
      (fun q : E × (ℝ × ℝ) ↦ firstFactor Z q.1 q.2) S := by
    have hopen : IsOpen (T1 ⁻¹' S) := hS.preimage hT1.continuous
    have hsub : S ×ˢ Icc (0 : ℝ) 1 ⊆ T1 ⁻¹' S := by
      intro q hq
      exact ⟨hq.1.1, mul_mem_symmetric_interval hq.1.2.1 hq.2, hq.1.2.2⟩
    exact (SmoothFixedIntervalIntegral.smooth_fixed_interval_integral
      S (T1 ⁻¹' S) hS hopen hsub (A1 ∘ T1)).2.1
        (hA1.comp hT1.contDiffOn (fun _ hx ↦ hx))
  let T2 : (E × (ℝ × ℝ)) × ℝ → E × (ℝ × ℝ) :=
    fun q ↦ (q.1.1, (q.1.2.1, q.2 * q.1.2.2))
  have hT2 : ContDiff ℝ ∞ T2 := by dsimp [T2]; fun_prop
  have hF2 : ContDiffOn ℝ ∞
      (fun q : E × (ℝ × ℝ) ↦ secondFactor Z q.1 q.2) S := by
    have hopen : IsOpen (T2 ⁻¹' S) := hS.preimage hT2.continuous
    have hsub : S ×ˢ Icc (0 : ℝ) 1 ⊆ T2 ⁻¹' S := by
      intro q hq
      exact ⟨hq.1.1, hq.1.2.1, mul_mem_symmetric_interval hq.1.2.2 hq.2⟩
    exact (SmoothFixedIntervalIntegral.smooth_fixed_interval_integral
      S (T2 ⁻¹' S) hS hopen hsub (A2 ∘ T2)).2.1
        (hA2.comp hT2.contDiffOn (fun _ hx ↦ hx))
  have hfactor := axis_factorization_of_derivatives U r Z haxes hA1 hA2
    (fun p z hz ↦ (hd1 p z hz).differentiableAt) (fun p z hz ↦ (hd2 p z hz).differentiableAt)
  have haxis : ∀ p ∈ U, ∀ x ∈ Ioo (-r) r,
      firstFactor Z p (0, x) = deriv (fun u ↦ (Z p (u, x)).1) 0 ∧
      secondFactor Z p (x, 0) = deriv (fun v ↦ (Z p (x, v)).2) 0 := by
    intro p hp x hx
    simp [firstFactor, secondFactor]
  classical
  have hbound : ∀ fs : Finset (E → (ℝ × ℝ) → ℝ),
      (∀ F ∈ fs, ContDiffOn ℝ ∞ (fun q : E × (ℝ × ℝ) ↦ F q.1 q.2) S) →
      ∀ P : Set E, IsCompact P → P ⊆ U → ∀ ρ : ℝ, 0 < ρ → ρ < r →
      ∀ N : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ F ∈ fs, ∀ k : ℕ, k ≤ N →
        ∀ q ∈ P ×ˢ (Icc (-ρ) ρ ×ˢ Icc (-ρ) ρ),
          ‖iteratedFDeriv ℝ k (fun q : E × (ℝ × ℝ) ↦ F q.1 q.2) q‖ ≤ C := by
    intro fs hfs P hP hPU ρ hρ hρr N
    let K := P ×ˢ (Icc (-ρ) ρ ×ˢ Icc (-ρ) ρ)
    have hK : IsCompact K := hP.prod (isCompact_Icc.prod isCompact_Icc)
    have hKS : K ⊆ S := by
      rintro ⟨p, x, y⟩ ⟨hp, hx, hy⟩
      exact ⟨hPU hp, ⟨by linarith [hx.1], by linarith [hx.2]⟩,
        ⟨by linarith [hy.1], by linarith [hy.2]⟩⟩
    have hb : ∀ F : {F // F ∈ fs}, ∀ k : Fin (N + 1), ∃ C : ℝ,
        ∀ q ∈ K, ‖iteratedFDeriv ℝ (k : ℕ)
          (fun q : E × (ℝ × ℝ) ↦ F.val q.1 q.2) q‖ ≤ C := by
      intro F k
      exact hK.exists_bound_of_continuousOn
        ((ContinuousOn.continuousOn_iteratedFDeriv (hfs F F.property) hS
          (by simp)).mono hKS)
    choose C hC using hb
    refine ⟨∑ F, ∑ k, max 0 (C F k), ?_, ?_⟩
    · exact Finset.sum_nonneg fun F _ ↦ Finset.sum_nonneg fun k _ ↦ le_max_left _ _
    · intro F hF k hk q hq
      let F' : {F // F ∈ fs} := ⟨F, hF⟩
      let k' : Fin (N + 1) := ⟨k, by omega⟩
      calc
        _ ≤ C F' k' := hC F' k' q hq
        _ ≤ max 0 (C F' k') := le_max_right _ _
        _ ≤ ∑ j, max 0 (C F' j) :=
          Finset.single_le_sum (fun j _ ↦ le_max_left _ _) (Finset.mem_univ k')
        _ ≤ ∑ G, ∑ j, max 0 (C G j) :=
          Finset.single_le_sum
            (fun G _ ↦ Finset.sum_nonneg fun j _ ↦ le_max_left _ _) (Finset.mem_univ F')
  refine ⟨hF1, hF2, hfactor, haxis, ?_, ?_⟩
  · intro P hP hPU ρ hρ hρr N
    obtain ⟨C, hC, hb⟩ := hbound {firstFactor Z, secondFactor Z}
      (by intro F hF; simp only [Finset.mem_insert, Finset.mem_singleton] at hF
          rcases hF with rfl | rfl <;> assumption) P hP hPU ρ hρ hρr N
    exact ⟨C, hC, fun F hF ↦ hb F (by simpa using hF)⟩
  · intro mu lam hdiag
    have horigin : ∀ p ∈ U,
        firstFactor Z p (0, 0) = -mu p ∧ secondFactor Z p (0, 0) = lam p := by
      intro p hp
      have hf : DifferentiableAt ℝ (Z p) (0, 0) := by
        have hc : ContDiffAt ℝ ∞ (Z p) (0, 0) :=
          (hZ.contDiffAt (hS.mem_nhds ⟨hp, hzero, hzero⟩)).comp (0, 0)
            (contDiff_const.prodMk contDiff_id).contDiffAt
        exact hc.differentiableAt (by simp)
      have hd1 := (hf.hasFDerivAt.comp_hasDerivAt (f := fun t : ℝ ↦ (t, 0)) 0
        ((hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const 0 (0 : ℝ)))).hasFDerivAt.fst.hasDerivAt
      have hd2 := (hf.hasFDerivAt.comp_hasDerivAt (f := fun t : ℝ ↦ (0, t)) 0
        ((hasDerivAt_const 0 (0 : ℝ)).prodMk (hasDerivAt_id (0 : ℝ)))).hasFDerivAt.snd.hasDerivAt
      have ha := haxis p hp 0 hzero
      rw [ha.1, ha.2]
      constructor
      · simpa [hdiag p hp] using hd1.deriv
      · simpa [hdiag p hp] using hd2.deriv
    have hslice : MapsTo (fun p : E ↦ (p, (0, 0))) U S :=
      fun p hp ↦ ⟨hp, hzero, hzero⟩
    have hmu : ContDiffOn ℝ ∞ mu U := by
      have h := (hF1.comp (contDiff_id.prodMk contDiff_const).contDiffOn hslice).neg
      exact h.congr (fun p hp ↦ by simp [(horigin p hp).1])
    have hlam : ContDiffOn ℝ ∞ lam U := by
      exact (hF2.comp (contDiff_id.prodMk contDiff_const).contDiffOn hslice).congr
        (fun p hp ↦ (horigin p hp).2.symm)
    have hn1 : ContDiffOn ℝ ∞
        (fun q : E × (ℝ × ℝ) ↦ normalizedFirstFactor Z mu q.1 q.2) S :=
      hF1.add (hmu.comp contDiffOn_fst (fun _ hq ↦ hq.1))
    have hn2 : ContDiffOn ℝ ∞
        (fun q : E × (ℝ × ℝ) ↦ normalizedSecondFactor Z lam q.1 q.2) S :=
      hF2.sub (hlam.comp contDiffOn_fst (fun _ hq ↦ hq.1))
    refine ⟨hmu, hlam, horigin, hn1, hn2, ?_, ?_, ?_⟩
    · intro p hp
      simp [normalizedFirstFactor, normalizedSecondFactor,
        (horigin p hp).1, (horigin p hp).2]
    · intro p hp z hz
      simpa [normalizedFirstFactor, normalizedSecondFactor] using hfactor p hp z hz
    · intro P hP hPU ρ hρ hρr N
      obtain ⟨C, hC, hb⟩ := hbound
        {firstFactor Z, secondFactor Z, normalizedFirstFactor Z mu, normalizedSecondFactor Z lam}
        (by intro F hF
            simp only [Finset.mem_insert, Finset.mem_singleton] at hF
            rcases hF with rfl | rfl | rfl | rfl <;> assumption) P hP hPU ρ hρ hρr N
      exact ⟨C, hC, fun F hF ↦ hb F (by simpa using hF)⟩

end Hilbert16.SmoothAxisDivision
