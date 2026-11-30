/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Target
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Uniform inverse-field control near a periodic planar core

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.4, final sentence
of `thm:host`, line 280; `coord/PROOF_ROUTE.md`, Section 2, item 5.
DAG node: `G14C_PlanarInverseFieldNeighborhood`.

This analytic neighborhood estimate supplies the phase-speed bound for the geometric
annular chart in `G14C_AlignedPeriodicTube`. The proof expands an argument omitted in
the source's passage from return-map fixed points to isolated periodic orbits.
-/

@[expose] public section

namespace Hilbert16

/-- A periodic planar map whose core differential is invertible and normalized by a
continuous field has a uniform open strip where the inverse field's first coordinate
lies strictly between `3 / 4` and `5 / 4`.

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.4, line 280;
`coord/PROOF_ROUTE.md`, Section 2, item 5. DAG node: `G14C_PlanarInverseFieldNeighborhood`.
This is an agent expansion of the local analytic estimate omitted in the source.

The map `H` is a total function on `ℝ × ℝ`, with `C¹` regularity only on the given
open strip and periodicity in the first coordinate everywhere. The derivative witness
is a continuous linear equivalence from the product to the frozen coordinate plane.
Normalization is required only at radial coordinate zero. Neither core injectivity
nor an ODE identity away from the core is needed.

Proof:

1. Obtain a continuous differential and its two columns. Let S=univ × Ioo(-rho,rho), an open
   subset of Real×Real. Put D(z)=fderiv Real H z, u(z)=D(z)(1,0), v(z)=D(z)(0,1), and
   det(x,y)=x(0)*y(1)-x(1)*y(0) on the frozen Plane=Fin 2→Real. ContDiffOn Real 1 H S gives
   differentiability within S; since S is a neighborhood of each of its points, this gives
   HasFDerivAt H (D(z)) z for z∈S. M_G01Q_ContinuousFDerivOn gives ContinuousOn D S. Evaluation of
   a continuous linear map at a fixed vector is continuous (ContinuousOn.clm_apply), and the two
   coordinate projections of Plane are continuous, so all four column coordinates are continuous
   on S. Let Delta(z)=det(u(z),v(z)), N(z)=det(f(H(z)),v(z)) and B(z)=N(z)/Delta(z) as total local
   formulas. H is continuous on S, and f is continuous, so Delta and N are continuous on S. For
   every (s,r) in the vector space Real×Real, linearity yields D(z)(s,r)=s*u(z)+r*v(z).

2. Prove nonvanishing and normalization on the entire core. Fix t. Since rho>0, (t,0)∈S. Choose
   the given derivative equivalence A at (t,0). Uniqueness of the Frechet derivative identifies
   its forward continuous linear map with D(t,0), hence u(t,0)=f(H(t,0)). To verify Delta(t,0)≠0
   without an unproved matrix-invertibility claim, let e0,e1 in Plane have coordinates
   (1,0),(0,1), and set p=A.symm(e0), q=A.symm(e1). Expanding the determinant using step 1 gives
   det(D(t,0)p,D(t,0)q)=(p.1*q.2-p.2*q.1)*Delta(t,0). The left side is det(e0,e1)=1 by the inverse
   identities of A. Thus Delta(t,0)=0 would imply 1=0. As u(t,0)=f(H(t,0)), we have
   N(t,0)=Delta(t,0) and consequently B(t,0)=1. This argument uses only the existence of A
   separately at each core point, never continuity of a selected family of A.

3. Construct an ambient open good set. Define V={z∈S | Delta(z)≠0}. It is open in Real×Real: S is
   open and Delta is continuous on S, so at every point of V its nonzero value stays nonzero on a
   smaller neighborhood inside S. On V, continuity of N and Delta and nonvanishing of the
   denominator give continuity of B. Therefore G={z∈V | 3/4<B(z) and B(z)<5/4} is open in the
   ambient product. Step 2 gives (t,0)∈G for every real t. The total definition B=N/Delta is not
   asserted continuous at any zero of Delta, nor is any regularity of H outside S used.

4. Prove full differential periodicity by translation. Let sigma(z)=z+(T,0). It preserves S and
   has derivative id at every z, by the derivative of the identity plus a constant. The assumed
   identity H(t+T,r)=H(t,r) for all t,r means H∘sigma=H as total functions. For z∈S, both z and
   sigma(z) lie in S. Apply M_G09D_FrechetChainRule to the derivative D(sigma(z)) of H and the
   identity derivative of sigma, obtaining HasFDerivAt (H∘sigma) (D(sigma(z))) z. Comparing with
   HasFDerivAt H (D(z)) z and using uniqueness yields D(sigma(z))=D(z). Thus u,v,Delta are
   T-periodic in their first variable on S. Periodicity of H makes f(H(z)), N and B periodic there
   as well. Since S membership is unchanged by a phase translation, (t+T,r)∈G iff (t,r)∈G whenever
   |r|<rho. Replacing t by t-T gives backward invariance too; induction gives invariance under
   every integer multiple of T. In particular the radial derivative column is periodic; this was
   not inferred merely by differentiating a time slice.

5. Extract a uniform radial neighborhood over a compact period. Put K=Icc 0 T, which is compact,
   and Gswap={(r,t) | (t,r)∈G}. The coordinate swap is a homeomorphism, so Gswap is open. For each
   t∈K, step 2 gives (0,t)∈Gswap; hence Gswap∈nhds(0,t)=(nhds 0)×(nhds t). Apply
   C08_CompactProductNeighborhood with X=Real the radial coordinate, Y=Real the phase coordinate,
   l=nhds 0 and this K. It gives Gswap∈(nhds 0)×nhdsSet K. By Filter.mem_prod_iff choose U∈nhds 0
   and W∈nhdsSet K with U×W⊆Gswap. A set in nhdsSet K contains K, so U×K⊆Gswap. The real
   neighborhood U contains Ioo(-eta,eta) for some eta>0. Let epsilon=min(rho,eta/2). Then
   0<epsilon≤rho, and every t∈K and |r|<epsilon satisfy r∈U, hence (t,r)∈G. This supplies a width
   uniform over the closed fundamental interval, with no selection of a continuous quotient
   representative.

6. Extend the same estimate to every real phase. Fix z=(t,r)∈S_epsilon. Since epsilon≤rho, all
   translates (t+n*T,r) lie in S. Let n=floor(t/T)∈Int and t0=t-n*T. The floor inequalities
   n≤t/T<n+1 and T>0 give 0≤t0<T; in particular t0∈K, and t=t0+n*T. Step 5 gives (t0,r)∈G. The
   integer-translation invariance from step 4, valid also for negative n, yields (t,r)∈G. Thus
   throughout S_epsilon, Delta is nonzero and 3/4<B<5/4. No least-period assumption on T and no
   core injectivity enter this argument.

7. Construct the derivative equivalence and evaluate its inverse. Fix z∈S_epsilon. Abbreviate
   u=u(z), v=v(z), Delta=det(u,v)≠0. Define I(y)=(det(y,v)/Delta,det(u,y)/Delta). Each component
   is linear in y, so I is a real linear map. For p=(s,r), bilinearity and alternation of the
   two-coordinate determinant give det(D(z)p,v)=s*Delta and det(u,D(z)p)=r*Delta; dividing by
   Delta proves I(D(z)p)=p. Conversely, expanding the two coordinates gives
   u*det(y,v)+v*det(u,y)=Delta*y. Dividing by Delta and using D(z)(s,r)=s*u+r*v proves
   D(z)(I(y))=y. These are polynomial coordinate identities followed by cancellation of the
   nonzero scalar Delta. Package D(z).toLinearMap and I with these identities as a linear
   equivalence, then apply M_G11A_LinearEquivContinuous to obtain A:(Real×Real)≃L[Real]Plane. The
   domain is a finite-dimensional real normed space, and Plane has its existing Hausdorff real
   normed-space structure, so the leaf applies and leaves the forward map unchanged. Equality of
   continuous linear maps follows by extensionality, giving HasFDerivAt H A z from step 1. The
   inverse function is I, hence (A.symm(f(H(z)))).1=det(f(H(z)),v)/Delta=B(z). Step 6 gives
   exactly the strict lower and upper bounds required.

Edge cases: both signs of the coordinate determinant are allowed. Negative phases and
exact integer multiples of the period use the same floor representative. The core may
self-intersect, and `T` need not be a least period. The conclusion concerns an open strip;
no estimate at its radial boundary is asserted. The norm on `Hilbert16Target.Plane` is
unchanged. No continuous choice of the core derivative equivalences is assumed.
-/
theorem planarInverseFieldNeighborhood
    (T ρ : ℝ) (hT : 0 < T) (hρ : 0 < ρ)
    (H : ℝ × ℝ → Hilbert16Target.Plane)
    (hH_smooth : ContDiffOn ℝ 1 H ((Set.univ : Set ℝ) ×ˢ Set.Ioo (-ρ) ρ))
    (hH_periodic : ∀ t r : ℝ, H (t + T, r) = H (t, r))
    (f : Hilbert16Target.Plane → Hilbert16Target.Plane) (hf : Continuous f)
    (hcore : ∀ t : ℝ, ∃ A : (ℝ × ℝ) ≃L[ℝ] Hilbert16Target.Plane,
      HasFDerivAt H (A : (ℝ × ℝ) →L[ℝ] Hilbert16Target.Plane) (t, 0) ∧
      A (1, 0) = f (H (t, 0))) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ ρ ∧
      ∀ z ∈ ((Set.univ : Set ℝ) ×ˢ Set.Ioo (-ε) ε),
        ∃ A : (ℝ × ℝ) ≃L[ℝ] Hilbert16Target.Plane,
          HasFDerivAt H (A : (ℝ × ℝ) →L[ℝ] Hilbert16Target.Plane) z ∧
          (3 : ℝ) / 4 < (A.symm (f (H z))).1 ∧
          (A.symm (f (H z))).1 < (5 : ℝ) / 4 := by
  classical
  let S : Set (ℝ × ℝ) := (Set.univ : Set ℝ) ×ˢ Set.Ioo (-ρ) ρ
  have hS : IsOpen S := isOpen_univ.prod isOpen_Ioo
  let D := fderiv ℝ H
  let u : ℝ × ℝ → Hilbert16Target.Plane := fun z ↦ D z (1, 0)
  let v : ℝ × ℝ → Hilbert16Target.Plane := fun z ↦ D z (0, 1)
  let det : Hilbert16Target.Plane → Hilbert16Target.Plane → ℝ :=
    fun x y ↦ x 0 * y 1 - x 1 * y 0
  let Δ : ℝ × ℝ → ℝ := fun z ↦ det (u z) (v z)
  let N : ℝ × ℝ → ℝ := fun z ↦ det (f (H z)) (v z)
  let B : ℝ × ℝ → ℝ := fun z ↦ N z / Δ z
  have hd (z : ℝ × ℝ) (hz : z ∈ S) : HasFDerivAt H (D z) z :=
    ((hH_smooth.differentiableOn_one z hz).differentiableAt (hS.mem_nhds hz)).hasFDerivAt
  have hDc : ContinuousOn D S := hH_smooth.continuousOn_fderiv_of_isOpen hS (by rfl)
  have huc : ContinuousOn u S := hDc.clm_apply continuousOn_const
  have hvc : ContinuousOn v S := hDc.clm_apply continuousOn_const
  have hfc : ContinuousOn (fun z ↦ f (H z)) S :=
    hf.comp_continuousOn hH_smooth.continuousOn
  have hΔc : ContinuousOn Δ S := by
    exact ((continuous_apply 0).comp_continuousOn huc |>.mul
      ((continuous_apply 1).comp_continuousOn hvc)).sub
      (((continuous_apply 1).comp_continuousOn huc).mul
        ((continuous_apply 0).comp_continuousOn hvc))
  have hNc : ContinuousOn N S := by
    exact (((continuous_apply 0).comp_continuousOn hfc).mul
      ((continuous_apply 1).comp_continuousOn hvc)).sub
      (((continuous_apply 1).comp_continuousOn hfc).mul
        ((continuous_apply 0).comp_continuousOn hvc))
  have hDapply (z p : ℝ × ℝ) : D z p = p.1 • u z + p.2 • v z := by
    have hp : p = p.1 • (1, 0) + p.2 • (0, 1) := by ext <;> simp
    conv_lhs => rw [hp]
    rw [map_add, map_smul, map_smul]
  have hdetmap (z p q : ℝ × ℝ) :
      det (D z p) (D z q) = (p.1 * q.2 - p.2 * q.1) * Δ z := by
    rw [hDapply, hDapply]
    dsimp [det, Δ]
    ring
  have hgoodcore (t : ℝ) : Δ (t, 0) ≠ 0 ∧ B (t, 0) = 1 := by
    obtain ⟨A, hA, hnorm⟩ := hcore t
    have hDA : D (t, 0) = (A : (ℝ × ℝ) →L[ℝ] Hilbert16Target.Plane) := hA.fderiv
    have hΔ : Δ (t, 0) ≠ 0 := by
      intro hzero
      have he := hdetmap (t, 0) (A.symm ![1, 0]) (A.symm ![0, 1])
      rw [hzero, mul_zero, hDA] at he
      norm_num [det] at he
    refine ⟨hΔ, ?_⟩
    have hu : u (t, 0) = f (H (t, 0)) := by
      change D (t, 0) (1, 0) = _
      rw [hDA]
      exact hnorm
    change det (f (H (t, 0))) (v (t, 0)) / Δ (t, 0) = 1
    rw [← hu]
    exact div_self hΔ
  let V := S ∩ Δ ⁻¹' ({0} : Set ℝ)ᶜ
  have hV : IsOpen V := hΔc.isOpen_inter_preimage hS isClosed_singleton.isOpen_compl
  have hBc : ContinuousOn B V :=
    (hNc.mono Set.inter_subset_left).div (hΔc.mono Set.inter_subset_left) (fun z hz ↦ hz.2)
  let G := V ∩ B ⁻¹' Set.Ioo ((3 : ℝ) / 4) ((5 : ℝ) / 4)
  have hG : IsOpen G := hBc.isOpen_inter_preimage hV isOpen_Ioo
  have hGcore (t : ℝ) : (t, 0) ∈ G := by
    refine ⟨⟨⟨Set.mem_univ _, neg_lt_zero.mpr hρ, hρ⟩, (hgoodcore t).1⟩, ?_⟩
    change (3 : ℝ) / 4 < B (t, 0) ∧ B (t, 0) < (5 : ℝ) / 4
    rw [(hgoodcore t).2]
    norm_num
  have hDperiod (r : ℝ) (hr : r ∈ Set.Ioo (-ρ) ρ) :
      Function.Periodic (fun t ↦ D (t, r)) T := by
    intro t
    have htrans := (hasFDerivAt_id (𝕜 := ℝ) (t, r)).add_const (T, (0 : ℝ))
    have hshift : HasFDerivAt H (D (t + T, r)) (id (t, r) + (T, 0)) := by
      simpa using hd (t + T, r) ⟨Set.mem_univ _, hr⟩
    have h := hshift.comp (t, r) htrans
    have heq : H ∘ (fun z : ℝ × ℝ ↦ id z + (T, 0)) = H := by
      funext z
      change H (z.1 + T, z.2 + 0) = H z
      simpa only [add_zero] using hH_periodic z.1 z.2
    rw [heq] at h
    simpa using h.unique (hd (t, r) ⟨Set.mem_univ _, hr⟩)
  have hswap : IsOpen (Prod.swap ⁻¹' G) := hG.preimage continuous_swap
  have hcompact : Prod.swap ⁻¹' G ∈
      (nhds (0 : ℝ)) ×ˢ (nhdsSet (Set.Icc (0 : ℝ) T)) := by
    apply isCompact_Icc.mem_prod_nhdsSet_of_forall
    intro t _
    rw [← nhds_prod_eq]
    exact hswap.mem_nhds (hGcore t)
  obtain ⟨U, hU, W, hW, hUW⟩ := Filter.mem_prod_iff.mp hcompact
  have hKW : Set.Icc (0 : ℝ) T ⊆ W := subset_of_mem_nhdsSet hW
  obtain ⟨η, hη, hηU⟩ := Metric.mem_nhds_iff.mp hU
  let ε := min ρ η
  have hε : 0 < ε := lt_min hρ hη
  have hερ : ε ≤ ρ := min_le_left _ _
  have hεη : ε ≤ η := min_le_right _ _
  have hfund (t r : ℝ) (ht : t ∈ Set.Icc 0 T) (hr : r ∈ Set.Ioo (-ε) ε) :
      (t, r) ∈ G := by
    apply hUW (a := (r, t))
    refine ⟨hηU ?_, hKW ht⟩
    simpa [Metric.mem_ball, Real.dist_eq] using lt_of_lt_of_le (abs_lt.mpr hr) hεη
  have hgood (z : ℝ × ℝ) (hz : z ∈ (Set.univ : Set ℝ) ×ˢ Set.Ioo (-ε) ε) :
      z ∈ G := by
    have hr : z.2 ∈ Set.Ioo (-ρ) ρ :=
      ⟨lt_of_le_of_lt (neg_le_neg hερ) hz.2.1, lt_of_lt_of_le hz.2.2 hερ⟩
    let k : ℤ := ⌊z.1 / T⌋
    let t₀ := z.1 - (k : ℝ) * T
    have ht₀ : t₀ ∈ Set.Icc 0 T :=
      ⟨Int.sub_floor_div_mul_nonneg z.1 hT, (Int.sub_floor_div_mul_lt z.1 hT).le⟩
    have hDsame : D (t₀, z.2) = D z := (hDperiod z.2 hr).sub_int_mul_eq k
    have hHp : Function.Periodic (fun t ↦ H (t, z.2)) T := fun t ↦ hH_periodic t z.2
    have hHsame : H (t₀, z.2) = H z := hHp.sub_int_mul_eq k
    have hΔsame : Δ (t₀, z.2) = Δ z := by simp only [Δ, u, v, hDsame]
    have hBsame : B (t₀, z.2) = B z := by
      simp only [B, N, v, hHsame, hDsame, hΔsame]
    have hg := hfund t₀ z.2 ht₀ hz.2
    refine ⟨⟨⟨Set.mem_univ _, hr⟩, ?_⟩, ?_⟩
    · change Δ z ≠ 0
      rw [← hΔsame]
      exact hg.1.2
    · change (3 : ℝ) / 4 < B z ∧ B z < (5 : ℝ) / 4
      rw [← hBsame]
      exact hg.2
  refine ⟨ε, hε, hερ, ?_⟩
  intro z hz
  have hg := hgood z hz
  have hΔ : Δ z ≠ 0 := hg.1.2
  let J : Hilbert16Target.Plane → ℝ × ℝ := fun y ↦
    (det y (v z) / Δ z, det (u z) y / Δ z)
  have hleft : Function.LeftInverse J (D z) := by
    intro p
    rw [hDapply]
    ext <;> dsimp [J, det] <;> field_simp [hΔ] <;> dsimp [Δ, det] <;> ring
  have hright : Function.RightInverse J (D z) := by
    intro y
    rw [hDapply]
    ext i
    fin_cases i <;> dsimp [J, det] <;> field_simp [hΔ] <;> dsimp [Δ, det] <;> ring
  let A := (LinearEquiv.ofBijective (D z).toLinearMap
    ⟨hleft.injective, hright.surjective⟩).toContinuousLinearEquiv
  have hAinv (y : Hilbert16Target.Plane) : A.symm y = J y := by
    apply A.injective
    exact (A.apply_symm_apply y).trans (hright y).symm
  refine ⟨A, hd z hg.1.1, ?_, ?_⟩
  · rw [hAinv]
    exact hg.2.1
  · rw [hAinv]
    exact hg.2.2

end Hilbert16
