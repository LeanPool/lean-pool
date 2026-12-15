/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import LeanPool.Hilbert16.Target
public import LeanPool.Hilbert16.Proof.Analysis.PlanarInverseFieldNeighborhood
public import LeanPool.Hilbert16.Proof.Geometry.PeriodicStripEmbedding
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Topology.Instances.AddCircle.Defs

/-!
# A periodic annular chart aligned to a prescribed transverse section

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.4, final sentence
of `thm:host`, line 280; `coord/PROOF_ROUTE.md`, Section 2, item 5.
DAG node: `G14C_AlignedPeriodicTube`.

This geometric chart supplies the neighborhood needed to capture nearby periodic orbits.
It uses the frozen coordinate plane, the given smooth field, and the original nonlinear
section. The uniform inverse-field estimate and the quotient-cylinder embedding are
separate proof obligations, `G14C_PlanarInverseFieldNeighborhood` and
`G14C_PeriodicStripEmbedding`.
-/

@[expose] public section

noncomputable section

open Set
open scoped ContDiff

namespace Hilbert16

/-- A smooth regular periodic orbit with a simple core admits an annular chart whose
phase-zero cut is exactly the given transverse section and whose inverse field has
first coordinate strictly between `3 / 4` and `5 / 4` throughout the chart.

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.4, line 280;
`coord/PROOF_ROUTE.md`, Section 2, item 5. DAG node: `G14C_AlignedPeriodicTube`.
The proof expands the local geometric argument omitted in the source's isolation step.

The field `f` and reference curve `γ` are smooth on their whole spaces. The section `ι`
is a total function smooth only on the open set `I`, which need not be an interval.
Only its derivative at `a` is required to be transverse. No global section embedding
or properness premise is imposed. Simplicity of the core means injectivity on `[0,T)`,
while periodicity identifies the endpoints of `[0,T]`.

The total map `H` is smooth on the open strip `ℝ × (-ε,ε)` and periodic in its first
variable everywhere. Its differential is a genuine continuous linear equivalence from
`ℝ × ℝ` to the frozen `Plane`. The first coordinate of its inverse applied to `f` is
the phase speed. This speed need not equal one away from the core. Each smaller positive
radius `δ ≤ ε`, including `δ = ε`, yields a homeomorphism to the actual image `U`.
Its explicit forward identity uses the quotient coercion `ℝ → AddCircle T` and the
radial interval subtype. The circle is never treated as a normed vector space.

Proof:

1. Write the transverse section tangent in a rotating frame. Let R(v)(0)=-v(1), R(v)(1)=v(0),
   v0=f(gamma(0)) and w=deriv iota a. Set Q0=v0(0)^2+v0(1)^2. Nonvanishing of v0 implies Q0>0,
   because a sum of two real squares vanishes only if both coordinates vanish. Let
   alpha=(v0(0)*w(0)+v0(1)*w(1))/Q0 and b=det(v0,w)/Q0. The transverse determinant hypothesis
   gives b≠0. Two coordinate expansions give alpha*v0+b*R(v0)=w. Define v(t)=f(gamma(t)) and
   n(t)=alpha*v(t)+b*R(v(t)). Smoothness and periodicity of gamma and smoothness of f give the
   same properties for v and n, with n(0)=w. For all t, det(v(t),n(t))=b*(v(t)(0)^2+v(t)(1)^2)≠0.
   This uses coordinate sums of squares, not an identity for the frozen Plane norm.

2. Construct the total section-aligned map and choose its smooth strip. Openness of I and a∈I give
   rho>0 with a+(-rho,rho)⊆I. Define the total functions q(r)=iota(a+r)-gamma(0)-r*w and
   H(t,r)=gamma(t)+r*n(t)+q(r). Composition and the elementary smooth sum/product rules give
   ContDiffOn Real infinity H on S_rho. The given gamma(0)=iota(a) and differentiability of iota
   at a imply q(0)=0 and HasDerivAt q 0 0. Thus H(t,0)=gamma(t). Since n(0)=w, H(0,r)=iota(a+r),
   in fact for every real r as an algebraic identity. Periodicity of gamma and n gives
   H(t+T,r)=H(t,r) globally, regardless of the behavior of iota outside I.

3. Compute the core differential as an actual equivalence. At (t,0), differentiate H in both
   variables. The derivative of gamma is v(t); the term r*n(t) contributes k*n(t) since its time-
   derivative factor r vanishes; and q contributes zero. Hence HasFDerivAt H L_t (t,0), where
   L_t(h,k)=h*v(t)+k*n(t). Its determinant Delta_t=det(v(t),n(t)) is nonzero by step 1. The
   inverse linear map is y↦(det(y,n(t))/Delta_t, det(v(t),y)/Delta_t); verify both inverse
   identities by expanding the two coordinates. M_G11A_LinearEquivContinuous upgrades this linear
   equivalence to A_t:(Real×Real)≃L[Real]Plane without changing its forward map. Therefore
   HasFDerivAt H A_t (t,0) and A_t(1,0)=v(t)=f(H(t,0)).

4. Obtain one broad strip with controlled inverse phase speed. Apply
   G14C_PlanarInverseFieldNeighborhood to T,rho,H and f. The period is positive; H is C1 on S_rho
   by restriction of its smoothness; f is continuous by its global smoothness; and step 3 supplies
   the core derivative equivalences and their first-column normalization. Obtain r0 with 0<r0≤rho
   such that every z∈S_r0 has a continuous linear equivalence derivative A_z and
   3/4<(A_z.symm(f(H(z)))).1<5/4. This analytic child uses compactness of [0,T] and derivative
   periodicity, not global injectivity.

5. Shrink to an embedded periodic strip. Apply G14C_PeriodicStripEmbedding with E=Plane and
   initial width r0. H is C1 on S_r0, is globally T-periodic in its first variable, and has an
   equivalence derivative at every point by step 4. The core is t↦H(t,0)=gamma(t), so its
   injectivity on [0,T) is exactly the given hypothesis. Obtain epsilon with 0<epsilon≤r0, the
   collision characterization modulo integer T, and for every 0<delta≤epsilon an open image
   U_delta and a homeomorphism from (AddCircle T)×(-delta,delta) with the required forward
   formula. This child performs the compact-injectivity argument on the quotient circle core, not
   on the noninjective closed period interval.

6. Assemble all properties without changing the radius again. Use the same total H and the epsilon
   from step 5. Since epsilon≤r0≤rho, the section patch a+(-epsilon,epsilon) lies in I and H
   remains smooth on S_epsilon. The exact core, cut and periodicity identities are from step 2.
   Restrict the differential witnesses and quantitative phase bounds from step 4 to S_epsilon.
   Step 5 gives exactly the equality criterion and every smaller-radius homeomorphism. For every
   delta>0 the points (t,0) belong to S_delta, so the open U_delta contains range gamma. The map H
   is only a geometric chart away from r=0; the conclusion requires no ODE equation for its time
   slices and no invariant image.

Edge cases: either sign of the transverse determinant is allowed. The nonlinear
correction aligns the entire short section, not only its tangent. The norm of the
frozen plane is unchanged; coordinate sums of squares in the proof do not assert an
identity for that norm. No closed-strip boundary, invariant annulus, or trajectory
equation for `H` away from radial coordinate zero is asserted.
-/
theorem alignedPeriodicTube
    (f : Hilbert16Target.Plane → Hilbert16Target.Plane) (hf : ContDiff ℝ ∞ f)
    (γ : ℝ → Hilbert16Target.Plane) (hγ_smooth : ContDiff ℝ ∞ γ)
    (T : ℝ) (hT : 0 < T) (hγ_periodic : Function.Periodic γ T)
    (hγ_ode : ∀ t, HasDerivAt γ (f (γ t)) t)
    (hγ_regular : ∀ t, f (γ t) ≠ 0)
    (hγ_injective : Set.InjOn γ (Set.Ico 0 T))
    (I : Set ℝ) (hI_open : IsOpen I) (a : ℝ) (ha : a ∈ I)
    (ι : ℝ → Hilbert16Target.Plane) (hι_smooth : ContDiffOn ℝ ∞ ι I)
    (hγ_start : γ 0 = ι a)
    (htransverse : f (γ 0) 0 * deriv ι a 1 - f (γ 0) 1 * deriv ι a 0 ≠ 0) :
    ∃ (ε : ℝ) (H : ℝ × ℝ → Hilbert16Target.Plane), 0 < ε ∧
      (∀ r ∈ Set.Ioo (-ε) ε, a + r ∈ I) ∧
      ContDiffOn ℝ ∞ H ((Set.univ : Set ℝ) ×ˢ Set.Ioo (-ε) ε) ∧
      (∀ t r : ℝ, H (t + T, r) = H (t, r)) ∧
      (∀ t : ℝ, H (t, 0) = γ t) ∧
      (∀ r : ℝ, |r| < ε → H (0, r) = ι (a + r)) ∧
      (∀ t u r q : ℝ, |r| < ε → |q| < ε →
        (H (t, r) = H (u, q) ↔ r = q ∧ ∃ n : ℤ, t - u = (n : ℝ) * T)) ∧
      (∀ z ∈ ((Set.univ : Set ℝ) ×ˢ Set.Ioo (-ε) ε),
        ∃ A : (ℝ × ℝ) ≃L[ℝ] Hilbert16Target.Plane,
          HasFDerivAt H (A : (ℝ × ℝ) →L[ℝ] Hilbert16Target.Plane) z ∧
          (3 / 4 : ℝ) < (A.symm (f (H z))).1 ∧
          (A.symm (f (H z))).1 < (5 / 4 : ℝ)) ∧
      (∀ δ : ℝ, 0 < δ → δ ≤ ε →
        let U : Set Hilbert16Target.Plane := H '' ((Set.univ : Set ℝ) ×ˢ Set.Ioo (-δ) δ)
        IsOpen U ∧ Set.range γ ⊆ U ∧
          ∃ e : (AddCircle T × Set.Ioo (-δ) δ) ≃ₜ U,
            ∀ (t : ℝ) (r : Set.Ioo (-δ) δ),
              (e ((t : AddCircle T), r) : Hilbert16Target.Plane) = H (t, r)) := by
  let v : ℝ → Hilbert16Target.Plane := fun t ↦ f (γ t)
  let w := deriv ι a
  let Q : ℝ → ℝ := fun t ↦ (v t 0) ^ 2 + (v t 1) ^ 2
  have hQ (t : ℝ) : Q t ≠ 0 := by
    intro h
    have hv0 := sq_add_sq_eq_zero.mp h
    apply hγ_regular t
    ext i
    fin_cases i
    · exact hv0.1
    · exact hv0.2
  let α : ℝ := (v 0 0 * w 0 + v 0 1 * w 1) / Q 0
  let b : ℝ := (v 0 0 * w 1 - v 0 1 * w 0) / Q 0
  have hb : b ≠ 0 := div_ne_zero htransverse (hQ 0)
  let n : ℝ → Hilbert16Target.Plane := fun t ↦
    ![α * v t 0 - b * v t 1, α * v t 1 + b * v t 0]
  have hn0 : n 0 = w := by
    ext i
    fin_cases i <;> dsimp [n, α, b]
    · field_simp [hQ 0]
      simp only [Q]
      ring
    · field_simp [hQ 0]
      simp only [Q]
      ring
  have hdet (t : ℝ) : v t 0 * n t 1 - v t 1 * n t 0 ≠ 0 := by
    have heq : v t 0 * n t 1 - v t 1 * n t 0 = b * Q t := by
      dsimp [n, Q]
      ring
    rw [heq]
    exact mul_ne_zero hb (hQ t)
  have hv_smooth : ContDiff ℝ ∞ v := hf.comp hγ_smooth
  have hn_smooth : ContDiff ℝ ∞ n := by
    apply contDiff_pi.mpr
    intro i
    fin_cases i <;> dsimp [n] <;> fun_prop
  have hn_periodic (t : ℝ) : n (t + T) = n t := by
    simp only [n, v, hγ_periodic t]
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.mp (hI_open.mem_nhds ha)
  have hρI : ∀ r ∈ Ioo (-ρ) ρ, a + r ∈ I := by
    intro r hr
    apply hball
    simpa [Metric.mem_ball, Real.dist_eq] using abs_lt.mpr hr
  let q : ℝ → Hilbert16Target.Plane := fun r ↦ ι (a + r) - γ 0 - r • w
  have hq0 : q 0 = 0 := by simp [q, hγ_start]
  have hi : HasDerivAt ι w a :=
    ((hι_smooth.differentiableOn (by simp)) a ha).differentiableAt
      (hI_open.mem_nhds ha) |>.hasDerivAt
  have hq_deriv : HasDerivAt q 0 0 := by
    have hi' : HasDerivAt ι w (a + id (0 : ℝ)) := by simpa using hi
    have h := ((hi'.scomp 0 ((hasDerivAt_id (0 : ℝ)).const_add a)).sub_const (γ 0)).sub
      ((hasDerivAt_id (0 : ℝ)).smul_const w)
    convert h using 1 <;> first | rfl | simp
  have hq_smooth : ContDiffOn ℝ ∞ q (Ioo (-ρ) ρ) := by
    exact ((hι_smooth.comp (contDiff_const.add contDiff_id).contDiffOn hρI).sub
      contDiffOn_const).sub (contDiffOn_id.smul contDiffOn_const)
  let H : ℝ × ℝ → Hilbert16Target.Plane := fun z ↦ γ z.1 + z.2 • n z.1 + q z.2
  have hH : ContDiffOn ℝ ∞ H ((univ : Set ℝ) ×ˢ Ioo (-ρ) ρ) := by
    exact ((hγ_smooth.comp contDiff_fst).contDiffOn.add
      (contDiff_snd.smul (hn_smooth.comp contDiff_fst)).contDiffOn).add
      (hq_smooth.comp contDiff_snd.contDiffOn (fun z hz ↦ hz.2))
  have hHcore (t : ℝ) : H (t, 0) = γ t := by simp [H, hq0]
  have hHcut (r : ℝ) : H (0, r) = ι (a + r) := by
    simp only [H, hn0, q]
    abel
  have hHperiodic (t r : ℝ) : H (t + T, r) = H (t, r) := by
    simp only [H, hγ_periodic t, hn_periodic t]
  have hcore : ∀ t : ℝ, ∃ A : (ℝ × ℝ) ≃L[ℝ] Hilbert16Target.Plane,
      HasFDerivAt H (A : (ℝ × ℝ) →L[ℝ] Hilbert16Target.Plane) (t, 0) ∧
      A (1, 0) = f (H (t, 0)) := by
    intro t
    let D := fderiv ℝ H (t, 0)
    have hd : HasFDerivAt H D (t, 0) :=
      ((hH.differentiableOn (by simp)) (t, 0) ⟨mem_univ _, neg_lt_zero.mpr hρ, hρ⟩
        |>.differentiableAt ((isOpen_univ.prod isOpen_Ioo).mem_nhds
          ⟨mem_univ _, neg_lt_zero.mpr hρ, hρ⟩)).hasFDerivAt
    have hd1 : D (1, 0) = v t := by
      have h := hd.comp_hasDerivAt t
        (HasDerivAt.prodMk (hasDerivAt_id t) (hasDerivAt_const t (0 : ℝ)))
      have h' : HasDerivAt γ (D (1, 0)) t := by
        simpa only [Function.comp_def, id_eq, hHcore] using h
      exact h'.unique (hγ_ode t)
    have hd2 : D (0, 1) = n t := by
      have h := hd.comp_hasDerivAt 0
        (HasDerivAt.prodMk (hasDerivAt_const (0 : ℝ) t) (hasDerivAt_id (0 : ℝ)))
      have h' : HasDerivAt (fun r ↦ H (t, r)) (n t) 0 := by
        convert (((hasDerivAt_id (0 : ℝ)).smul_const (n t)).const_add (γ t)).add
          hq_deriv using 1 <;> first | rfl | simp
      exact h.unique h'
    have hd_apply (p : ℝ × ℝ) : D p = p.1 • v t + p.2 • n t := by
      have hp : p = p.1 • (1, 0) + p.2 • (0, 1) := by ext <;> simp
      conv_lhs => rw [hp]
      rw [map_add, map_smul, map_smul, hd1, hd2]
    let Δ := v t 0 * n t 1 - v t 1 * n t 0
    have hΔ : Δ ≠ 0 := hdet t
    let J : Hilbert16Target.Plane → ℝ × ℝ := fun y ↦
      ((y 0 * n t 1 - y 1 * n t 0) / Δ, (v t 0 * y 1 - v t 1 * y 0) / Δ)
    have hleft : Function.LeftInverse J D := by
      intro p
      rw [hd_apply]
      ext <;> dsimp [J] <;> field_simp [hΔ] <;> dsimp [Δ] <;> ring
    have hright : Function.RightInverse J D := by
      intro y
      rw [hd_apply]
      ext i
      fin_cases i <;> dsimp [J] <;> field_simp [hΔ] <;> dsimp [Δ] <;> ring
    let A := (LinearEquiv.ofBijective D.toLinearMap
      ⟨hleft.injective, hright.surjective⟩).toContinuousLinearEquiv
    refine ⟨A, ?_, ?_⟩
    · exact hd
    · change D (1, 0) = f (H (t, 0))
      rw [hd1, hHcore]
  obtain ⟨r₀, hr₀, hr₀ρ, hphase⟩ := planarInverseFieldNeighborhood T ρ hT hρ H
    (hH.of_le (by simp)) hHperiodic f hf.continuous hcore
  have hsub {r s : ℝ} (hrs : r ≤ s) :
      (univ : Set ℝ) ×ˢ Ioo (-r) r ⊆ (univ : Set ℝ) ×ˢ Ioo (-s) s := by
    intro z hz
    exact ⟨hz.1, lt_of_le_of_lt (neg_le_neg hrs) hz.2.1, lt_of_lt_of_le hz.2.2 hrs⟩
  obtain ⟨ε, hε, hεr₀, hcollision, hhomeo⟩ := periodicStripEmbedding T r₀ hT hr₀ H
    ((hH.mono (hsub hr₀ρ)).of_le (by simp)) hHperiodic
    (by simpa only [hHcore] using hγ_injective)
    (fun z hz ↦ by obtain ⟨A, hA, _⟩ := hphase z hz; exact ⟨A, hA⟩)
  have hερ : ε ≤ ρ := hεr₀.trans hr₀ρ
  refine ⟨ε, H, hε, ?_, hH.mono (hsub hερ), hHperiodic, hHcore,
    (fun r _ ↦ hHcut r), hcollision, ?_, ?_⟩
  · intro r hr
    exact hρI r ⟨lt_of_le_of_lt (neg_le_neg hερ) hr.1, lt_of_lt_of_le hr.2 hερ⟩
  · intro z hz
    exact hphase z (hsub hεr₀ hz)
  · intro δ hδ hδε
    simpa only [hHcore] using hhomeo δ hδ hδε

end Hilbert16
