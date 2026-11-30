/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Analysis.SmoothPlanarSaddleFrame
public import LeanPool.Hilbert16.Proof.Analysis.UniformStateJetSmallness
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# A smooth local eigenframe for a planar saddle family

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.4, proof of
`lem:dulac`, lines 265–267; `coord/PROOF_ROUTE.md`, Section 2, item 4.
DAG node: `G09A1_SmoothSaddleEigenframe`.

This is the affine preparation for the source's invocation of stable and unstable
manifolds. It constructs a smooth eigenframe from a saddle at one parameter. The
coordinate axes are not yet asserted to be nonlinear invariant manifolds.
The real continuous linear equivalences represent invertible real two-by-two matrices
in the fixed standard coordinates on `ℝ × ℝ`. Smoothness is stated for the associated
continuous linear maps, including the inverse family, on an open parameter set.

The spectral-algebra and uniform-state-jet children remain separate proof obligations.
The square-root import also provides the open-domain derivative and reciprocal
smoothness APIs used by the proof. No downstream saddle-chart module is imported.
-/

@[expose] public section

noncomputable section

open Set
open scoped ContDiff

namespace Hilbert16

/-- A jointly smooth planar field with a smooth equilibrium family and a saddle at
one parameter admits a local smooth eigenframe, a smooth affine pullback with zero
nonlinear state jet, and a uniform small-derivative estimate on a compact parameter ball.

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.4, proof of
`lem:dulac`, lines 265–267; `coord/PROOF_ROUTE.md`, Section 2, item 4.
DAG node: `G09A1_SmoothSaddleEigenframe`.

Proof (agent expansion of the source's omitted parameter preparation):

1. Put `A(p) = D_z X(p,e(p))`. On the open field domain, joint smoothness of `X`
   gives joint smoothness of its Frechet derivative by
   `M_C11_ContDiffFrechetDerivative`. Compose this derivative with the fixed state
   injection `h ↦ (0,h)`, then evaluate on the smooth equilibrium graph. The chain
   rule identifies the result with `A`, whose four standard matrix entries are smooth.

2. The columns of the supplied base equivalence are nonzero eigenvectors for the
   distinct eigenvalues `-mu₀` and `lam₀`. The converse clause of
   `G09A1A_PlanarSaddleSpectralAlgebra` gives `det A(p₀) = -mu₀ * lam₀ < 0`.
   The two-by-two determinant is polynomial in the entries (`M_G14B1_DetTwo`).
   Continuity therefore gives an open neighborhood on which `det A < 0`.

3. Set `T = tr A`, `d = T² - 4 det A`, `mu = (sqrt d - T)/2` and
   `lam = (sqrt d + T)/2`. The spectral-algebra child gives `d > 0`, both rates
   positive, and `(A + mu I)(A - lam I) = 0`. The smooth-square-root leaf
   `M_G09A1_SmoothSqrt` makes the rates smooth. Since `mu + lam > 0`, the
   reciprocal leaf `M_G09A1_SmoothReciprocal` gives smooth projectors
   `Ps = (lam I - A)/(mu + lam)` and `Pu = (A + mu I)/(mu + lam)`.

4. Fix the two base eigenvectors `s₀,u₀` and use the columns `Ps(p)s₀, Pu(p)u₀`
   to define a smooth matrix `L(p)`. The spectral-algebra child shows that at the
   base point these columns equal `s₀,u₀`, and that everywhere they satisfy the
   required negative and positive eigenvector identities. The base columns are
   independent, so `det L(p₀) ≠ 0`. Restrict to the open set where `det L ≠ 0`.

5. Define the inverse by the explicit adjugate formula: for entries `a,b,c,d`,
   it is `(ad-bc)⁻¹ [[d,-b],[-c,a]]`. Direct multiplication gives both inverse
   identities. The reciprocal leaf and entrywise smooth operations give smoothness
   of this inverse. Thus the matrices yield continuous linear equivalences, with
   both associated operator-valued families smooth on the chosen open set. Outside
   this set extend the equivalence family by the identity; only local smoothness
   is asserted. No global trivialization of an eigenvector bundle is required.

6. The affine map `H(p,w) = e(p) + L(p)w` is jointly smooth. The preimage of the
   open field domain under `(p,w) ↦ (p,H(p,w))` is open and contains `(p₀,0)`.
   Choose a smaller open parameter neighborhood `V` and `a > 0` whose product
   with `ball 0 a` lies in this preimage. Define the actual pullback
   `Y(p,w) = L(p)⁻¹ X(p,H(p,w))`, and subtract the diagonal linear part to get
   `N`. Composition and evaluation prove the joint smoothness of `H`, `Y` and `N`.

7. The equilibrium equation gives `Y(p,0) = 0`. Differentiating in the state
   variable, with the parameter fixed, gives
   `D_w Y(p,0) = L(p)⁻¹ A(p)L(p) = diag(-mu(p),lam(p))`.
   Subtraction proves `N(p,0) = 0` and `D_w N(p,0) = 0`. This is a first-state-jet
   identity and does not assert nonlinear linearization of the field.

8. For `ε > 0`, choose `r > 0` with `closedBall p₀ (2*r) ⊆ V` and put
   `P = closedBall p₀ r`. The compact-ball leaf `M_G09_CompactParameterBall`
   makes `P` compact, and it contains `p₀`. Apply
   `G09A2A2_UniformStateJetSmallness` to `N` on the open product, with this compact
   parameter set and the vanishing state jet. It supplies `δ > 0` with derivative
   norm less than `ε` on a neighborhood of `P` times `closedBall 0 δ`.
   Taking `ρ = min δ (a/2)` gives `0 < ρ < a` and the displayed weak bound.
   This pointwise uniform bound is equivalent to the supremum bound in the node:
   the set of norms is nonempty and bounded above by `ε`.

9. At each parameter, the characteristic polynomial factors as
   `(t + mu(p))(t - lam(p))`. Applying it to a nonzero eigenvector shows that a
   negative eigenvalue must be `-mu(p)` and a positive one must be `lam(p)`.
   This is the uniqueness clause of `G09A1A_PlanarSaddleSpectralAlgebra`, and
   identifies any already named rates without assuming their smoothness.

Edge cases: zero-dimensional parameter spaces are allowed; their positive-radius
closed balls are still nonempty. For a diagonal linear field, the identity frame
works and `N = 0`. Nonnormal matrices are permitted; no orthogonality is assumed.
Equal positive magnitudes and all positive resonant ratios are allowed because the
signed eigenvalues remain distinct. The strict assumptions `ε > 0`, positive base
rates, and nonzero vectors in the uniqueness clause are essential. All smoothness
and derivative assertions are on open neighborhoods before any compact restriction.
-/
theorem smooth_saddle_eigenframe {m : ℕ}
    (U : Set (Fin m → ℝ)) (hU : IsOpen U) (p₀ : Fin m → ℝ) (hp₀ : p₀ ∈ U)
    (Ω : Set ((Fin m → ℝ) × (ℝ × ℝ))) (hΩ : IsOpen Ω)
    (X : (Fin m → ℝ) → (ℝ × ℝ) → (ℝ × ℝ))
    (hX : ContDiffOn ℝ ∞ (fun q ↦ X q.1 q.2) Ω)
    (e : (Fin m → ℝ) → (ℝ × ℝ)) (he : ContDiffOn ℝ ∞ e U)
    (heΩ : ∀ p ∈ U, (p, e p) ∈ Ω) (hXe : ∀ p ∈ U, X p (e p) = 0)
    (hsaddle : ∃ mu₀ lam₀ : ℝ, 0 < mu₀ ∧ 0 < lam₀ ∧
      ∃ L₀ : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ), ∀ w : ℝ × ℝ,
        fderiv ℝ (X p₀) (e p₀) (L₀ w) = L₀ (-mu₀ * w.1, lam₀ * w.2)) :
    ∃ (V : Set (Fin m → ℝ)) (a : ℝ) (mu lam : (Fin m → ℝ) → ℝ)
      (L : (Fin m → ℝ) → (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ)),
      let H := fun (p : Fin m → ℝ) (w : ℝ × ℝ) ↦ e p + L p w
      let Y := fun (p : Fin m → ℝ) (w : ℝ × ℝ) ↦ (L p).symm (X p (H p w))
      let N := fun (p : Fin m → ℝ) (w : ℝ × ℝ) ↦
        Y p w - (-mu p * w.1, lam p * w.2)
      IsOpen V ∧ p₀ ∈ V ∧ V ⊆ U ∧ 0 < a ∧
      ContDiffOn ℝ ∞ mu V ∧ ContDiffOn ℝ ∞ lam V ∧
      (∀ p ∈ V, 0 < mu p ∧ 0 < lam p) ∧
      ContDiffOn ℝ ∞ (fun p ↦ (L p : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ))) V ∧
      ContDiffOn ℝ ∞ (fun p ↦ ((L p).symm : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ))) V ∧
      (∀ p ∈ V, ∀ w : ℝ × ℝ,
        fderiv ℝ (X p) (e p) (L p w) = L p (-mu p * w.1, lam p * w.2)) ∧
      (∀ p ∈ V, ∀ w ∈ Metric.ball (0 : ℝ × ℝ) a, (p, H p w) ∈ Ω) ∧
      ContDiffOn ℝ ∞ (fun q ↦ H q.1 q.2) (V ×ˢ Metric.ball (0 : ℝ × ℝ) a) ∧
      ContDiffOn ℝ ∞ (fun q ↦ Y q.1 q.2) (V ×ˢ Metric.ball (0 : ℝ × ℝ) a) ∧
      ContDiffOn ℝ ∞ (fun q ↦ N q.1 q.2) (V ×ˢ Metric.ball (0 : ℝ × ℝ) a) ∧
      (∀ p ∈ V, N p 0 = 0 ∧ fderiv ℝ (N p) 0 = 0) ∧
      (∀ ε : ℝ, 0 < ε → ∃ r ρ : ℝ,
        let P := Metric.closedBall p₀ r
        0 < r ∧ 0 < ρ ∧ ρ < a ∧ IsCompact P ∧ P ⊆ V ∧
          ∀ p ∈ P, ∀ w ∈ Metric.closedBall (0 : ℝ × ℝ) ρ,
            ‖fderiv ℝ (N p) w‖ ≤ ε) ∧
      (∀ p ∈ V, ∀ mu' lam' : ℝ, 0 < mu' → 0 < lam' →
        ∀ s u : ℝ × ℝ, s ≠ 0 → u ≠ 0 →
          fderiv ℝ (X p) (e p) s = (-mu') • s →
          fderiv ℝ (X p) (e p) u = lam' • u →
            mu' = mu p ∧ lam' = lam p) := by
  classical
  let A := fun p ↦ fderiv ℝ (X p) (e p)
  have hstate (p : Fin m → ℝ) (hp : p ∈ U) :
      HasFDerivAt (X p)
        ((fderiv ℝ (fun q : (Fin m → ℝ) × (ℝ × ℝ) ↦ X q.1 q.2) (p, e p)).comp
          (ContinuousLinearMap.inr ℝ (Fin m → ℝ) (ℝ × ℝ))) (e p) := by
    exact ((hX.contDiffAt (hΩ.mem_nhds (heΩ p hp))).differentiableAt
      (by simp)).hasFDerivAt.comp (e p) (hasFDerivAt_prodMk_right p (e p))
  have hA : ContDiffOn ℝ ∞ A U := by
    have hd := hX.fderiv_of_isOpen hΩ (m := ∞) (by simp)
    have hc := (hd.comp (contDiffOn_id.prodMk he) (fun p hp ↦ heΩ p hp)).clm_comp
      (contDiffOn_const (c := ContinuousLinearMap.inr ℝ (Fin m → ℝ) (ℝ × ℝ)))
    exact hc.congr (fun p hp ↦ (hstate p hp).fderiv)
  obtain ⟨V₀, mu, lam, L, hV₀, hpV₀, hVU, hmu, hlam, hpos, hL, hLi, hdiag, huniq⟩ :=
    smoothPlanarSaddleFrame U hU p₀ hp₀ A hA hsaddle
  let H := fun (p : Fin m → ℝ) (w : ℝ × ℝ) ↦ e p + L p w
  have hH : ContDiffOn ℝ ∞ (fun q : (Fin m → ℝ) × (ℝ × ℝ) ↦ H q.1 q.2)
      (V₀ ×ˢ univ) := by
    exact ((he.mono hVU).comp (s := V₀ ×ˢ univ) contDiff_fst.contDiffOn (fun q hq ↦ hq.1)).add
      ((hL.comp (s := V₀ ×ˢ univ) contDiff_fst.contDiffOn (fun q hq ↦ hq.1)).clm_apply
        contDiff_snd.contDiffOn)
  let O := (V₀ ×ˢ (univ : Set (ℝ × ℝ))) ∩
    (fun q : (Fin m → ℝ) × (ℝ × ℝ) ↦ (q.1, H q.1 q.2)) ⁻¹' Ω
  have hO : IsOpen O :=
    (contDiff_fst.contDiffOn.prodMk hH).continuousOn.isOpen_inter_preimage
      (hV₀.prod isOpen_univ) hΩ
  have hpO : (p₀, (0 : ℝ × ℝ)) ∈ O := by
    exact ⟨⟨hpV₀, mem_univ _⟩, by simpa [H] using heΩ p₀ hp₀⟩
  obtain ⟨V₁, S, hV₁, hS, hpV₁, h0S, hVS⟩ :=
    generalized_tube_lemma (isCompact_singleton (x := p₀))
      (isCompact_singleton (x := (0 : ℝ × ℝ))) hO (by
        rintro ⟨p, w⟩ ⟨hp, hw⟩
        simp only [mem_singleton_iff] at hp hw
        subst p
        subst w
        exact hpO)
  obtain ⟨a, ha, hball⟩ := Metric.isOpen_iff.mp hS 0 (h0S (mem_singleton _))
  let V := V₀ ∩ V₁
  have hV : IsOpen V := hV₀.inter hV₁
  have hpV : p₀ ∈ V := ⟨hpV₀, hpV₁ (mem_singleton _)⟩
  have hVsub : V ⊆ V₀ := inter_subset_left
  have hdomain : ∀ p ∈ V, ∀ w ∈ Metric.ball (0 : ℝ × ℝ) a, (p, H p w) ∈ Ω := by
    intro p hp w hw
    have hwS : w ∈ S := hball hw
    exact (hVS (show (p, w) ∈ V₁ ×ˢ S from ⟨hp.2, hwS⟩)).2
  let B := V ×ˢ Metric.ball (0 : ℝ × ℝ) a
  have hB : IsOpen B := hV.prod Metric.isOpen_ball
  have hHB : ContDiffOn ℝ ∞ (fun q : (Fin m → ℝ) × (ℝ × ℝ) ↦ H q.1 q.2) B :=
    hH.mono (fun q hq ↦ ⟨hq.1.1, mem_univ _⟩)
  let Y := fun (p : Fin m → ℝ) (w : ℝ × ℝ) ↦ (L p).symm (X p (H p w))
  let N := fun (p : Fin m → ℝ) (w : ℝ × ℝ) ↦
    Y p w - (-mu p * w.1, lam p * w.2)
  have hY : ContDiffOn ℝ ∞ (fun q : (Fin m → ℝ) × (ℝ × ℝ) ↦ Y q.1 q.2) B := by
    exact ((hLi.mono hVsub).comp (s := B) contDiff_fst.contDiffOn
      (fun _ hq ↦ hq.1)).clm_apply
      (hX.comp (contDiff_fst.contDiffOn.prodMk hHB) (fun q hq ↦
        hdomain q.1 hq.1 q.2 hq.2))
  have hN : ContDiffOn ℝ ∞ (fun q : (Fin m → ℝ) × (ℝ × ℝ) ↦ N q.1 q.2) B := by
    refine hY.sub ?_
    exact (((hmu.mono hVsub).comp (s := B) contDiff_fst.contDiffOn
      (fun _ hq ↦ hq.1)).neg.mul
      contDiff_snd.fst.contDiffOn).prodMk
      (((hlam.mono hVsub).comp (s := B) contDiff_fst.contDiffOn
      (fun _ hq ↦ hq.1)).mul
        contDiff_snd.snd.contDiffOn)
  have hzero : ∀ p ∈ V, N p 0 = 0 ∧ fderiv ℝ (N p) 0 = 0 := by
    intro p hp
    have hXp : DifferentiableAt ℝ (X p) (e p) := (hstate p (hVU hp.1)).differentiableAt
    have hHder : HasFDerivAt (H p) (L p : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) 0 := by
      simpa [H] using (L p).hasFDerivAt.const_add (e p)
    let D : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
      ((-mu p) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        (lam p • ContinuousLinearMap.snd ℝ ℝ ℝ)
    have hXH : HasFDerivAt (X p) (A p) (H p 0) := by
      simpa [H, A] using hXp.hasFDerivAt
    have hYder : HasFDerivAt (Y p)
        (((L p).symm : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)).comp
          ((A p).comp (L p : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)))) 0 :=
      (L p).symm.hasFDerivAt.comp 0 (hXH.comp 0 hHder)
    have hlinear : ((L p).symm : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)).comp
        ((A p).comp (L p : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ))) = D := by
      apply ContinuousLinearMap.ext
      intro w
      change (L p).symm (A p (L p w)) = (-mu p * w.1, lam p * w.2)
      rw [hdiag p hp.1 w, (L p).symm_apply_apply]
    rw [hlinear] at hYder
    have hNd : HasFDerivAt (N p) (0 : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) 0 := by
      change HasFDerivAt (Y p - (D : (ℝ × ℝ) → (ℝ × ℝ)))
        (0 : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) 0
      simpa only [sub_self] using hYder.sub D.hasFDerivAt
    exact ⟨by simp [N, Y, H, hXe p (hVU hp.1)], hNd.fderiv⟩
  refine ⟨V, a, mu, lam, L, hV, hpV, hVsub.trans hVU, ha,
    hmu.mono hVsub, hlam.mono hVsub, fun p hp ↦ hpos p hp.1,
    hL.mono hVsub, hLi.mono hVsub, fun p hp ↦ hdiag p hp.1,
    hdomain, hHB, hY, hN, hzero, ?_, fun p hp ↦ huniq p hp.1⟩
  intro ε hε
  obtain ⟨r₀, hr₀, hrball⟩ := Metric.isOpen_iff.mp hV p₀ hpV
  let r := r₀ / 2
  have hr : 0 < r := half_pos hr₀
  have hPV : Metric.closedBall p₀ r ⊆ V := by
    intro p hp
    apply hrball
    exact lt_of_le_of_lt (Metric.mem_closedBall.mp hp) (half_lt_self hr₀)
  have hPc : IsCompact (Metric.closedBall p₀ r) := isCompact_closedBall _ _
  obtain ⟨W, δ, hW, hPW, hδ, hdomδ, hderδ, hvalδ⟩ :=
    uniformStateJetSmallness (Metric.closedBall p₀ r) hPc B hB
      (fun p hp ↦ ⟨hPV hp, Metric.mem_ball_self ha⟩) N
      (hN.of_le (by simp)) (fun p hp ↦ (hzero p (hPV hp)).1)
      (fun p hp ↦ (hzero p (hPV hp)).2) ε hε
  refine ⟨r, min δ (a / 2), hr, lt_min hδ (half_pos ha),
    lt_of_le_of_lt (min_le_right _ _) (half_lt_self ha), hPc, hPV, ?_⟩
  intro p hp w hw
  exact (hderδ p (hPW hp) w
    (le_trans (mem_closedBall_zero_iff.mp hw) (min_le_left _ _))).le

end Hilbert16
