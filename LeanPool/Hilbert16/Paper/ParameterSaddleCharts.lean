/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Analysis.FactorizedSaddleChartConstruction
public import LeanPool.Hilbert16.Proof.Analysis.SaddleChartCompactBounds
public import LeanPool.Hilbert16.Proof.Analysis.FactorizedSaddleDynamics
public import LeanPool.Hilbert16.Proof.Analysis.SaddleChartSections
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Topology.OpenPartialHomeomorph.Defs

/-!
# Smooth parameter families of saddle charts

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.4, proof of Lemma 2.3,
lines 265–267; `coord/PROOF_ROUTE.md`, Section 2, item 4. This module states DAG node
`G09A_ParameterSaddleCharts`, supplying the local geometry for the corrected forward Dulac map.

The theorem uses raw functions and Mathlib notions. In particular, it does not import the
Dulac theorem that will use it, or assume that stable charts have already been constructed.
The five analytic proof obligations are G09A1 through G09A5. They are currently unstated.
-/

@[expose] public section

noncomputable section

open Set Filter
open scoped Topology ContDiff

namespace Hilbert16

/-- A smooth family with a planar saddle at the base parameter admits uniform local
stable/unstable charts and smoothly varying transverse separatrix intersections.

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.4, lines 265–267,
with the parameter regularity required by `coord/PROOF_ROUTE.md`, Section 2, item 4.
DAG node: `G09A_ParameterSaddleCharts`.

The conclusion is ordered as follows: a common open parameter neighborhood `V`, a compact
parameter ball `P`, an open coordinate square `B` and smaller closed square `C`; smooth
rates, charts and inverse charts; the factorized field and exact conjugacy; identification
of the eigenvalues; separate bounds for every finite derivative order; actual stable and
unstable trajectories; characterization by confinement in the chart; and the local
intersection theorem for any finite list of transverse sections. In the final clause,
`stable i = true` chooses the stable axis, and `false` chooses the unstable axis.

Proof: G09A1 first translates the smooth equilibrium family and constructs a smooth local
eigenframe. More explicitly, for A=D_zX at the equilibrium, det A<0 near the base point.
With T=tr A and d=T²-4 det A>0, the two positive rates are
μ=(sqrt d-T)/2 and λ=(sqrt d+T)/2. The spectral projectors are
Ps=(λI-A)/(μ+λ), Pu=(A+μI)/(μ+λ). Applying these projectors to fixed nonzero eigenvectors
at the base point gives a smooth invertible frame L(p) after restriction. Its inverse is
smooth by the adjugate formula. In these coordinates Y=L⁻¹X(e+Lz) has the form
(-μu,λv)+N, with N(p,0)=0 and D_zN(p,0)=0. Positive rate lower bounds and a uniformly
small state derivative of N hold on a common small parameter-and-state neighborhood.

G09A2 constructs jointly smooth stable and unstable graphs hs(p,u), hu(p,v), both zero
to first order at zero. Its proof uses a fixed smooth state cutoff and the Lyapunov–Perron
operator on paths with norm sup(exp(βt)*‖w(t)‖), where 0<β<min(μ_*,λ_*). For the stable
path the two integral components are
exp(-μt)*a + ∫₀ᵗ exp(-μ(t-s))*N₁(w(s)) ds and
-∫ₜ^∞ exp(λ(t-s))*N₂(w(s)) ds.
With a sufficiently small cutoff radius, the Lipschitz constant ℓ satisfies
max(ℓ/(μ_*-β),ℓ/(λ_*+β))<1/2. The unique fixed point has norm at most |a|/(1-q).
The operator is smooth in the parameters, a and the path: parameter derivatives of its
kernels introduce polynomial factors controlled by the strict exponential gaps, and pure
parameter derivatives of N vanish at state zero. The derivative of the fixed-point
residual in the path is I-DT, invertible by its Neumann series. The Banach implicit-function
theorem gives joint smoothness, with local choices glued by fixed-point uniqueness.
For a small enough initial coordinate the whole path remains in the cutoff-one region,
so it solves the original Y. Evaluation at time zero gives hs, with hs(p,0)=hs_u(p,0)=0.
Time shifts and uniqueness give graph invariance and its tangency identity. Apply the
same argument to reversed time with exchanged coordinates to construct hu. This infinite
time smoothness is a proof obligation; finite-time flow smoothness alone is insufficient.

By G09A3, K_p(u,v)=(u+hu(p,v),v+hs(p,u)) is jointly smooth and D_zK_p(0)=I.
Apply the inverse-function theorem to (p,z)↦(p,K_p(z)) to obtain a joint inverse and a
common product neighborhood. Its first component preserves p. The pullback
Z=(D_zK)⁻¹Y(K) is smooth. Graph tangency makes Z₁(p,0,v)=0 and Z₂(p,u,0)=0.
Because Y(p,0)=0, differentiating the inverse matrix contributes zero to D_zZ(p,0),
so this derivative remains diag(-μ,λ).

G09A4 factors the two components without dividing by a coordinate:
a(p,u,v)=∫₀¹ ∂u Z₁(p,θu,v) dθ and b(p,u,v)=∫₀¹ ∂v Z₂(p,u,θv) dθ.
The fundamental theorem of calculus gives Z₁=u*a and Z₂=v*b, even on the axes.
Differentiation under this compact integral at each finite order gives smooth factors.
Their origin values are -μ and λ, so set f=a+μ and g=b-λ. Finally put H=e+LK.
The chain rule gives the exact conjugacy, smooth inverse, and the linearization relation
with frame D_zH(p,0). The negative and positive eigenvalues are unique, so any other
positive pair of rates in a diagonalizing frame agrees with μ and λ.

Shrink to an open product where μ-f and λ+g are bounded below by a single c>0.
Select a positive-radius closed parameter ball P inside V and the closed coordinate
square C of half the open radius. Continuity of each finite derivative on P×C gives a
bound for H,f,g; apply the same argument on its compact image for the joint inverse.
Take a finite maximum for these four bounds at each order. No common bound for all
orders is asserted, and all derivatives are evaluated inside open smoothness domains.

On the stable axis solve u'=u*(-μ+f(p,u,0)). The positive speed bound makes |u|
decrease and gives |u(t)|≤|u(0)| exp(-ct) for t≥0. A trajectory starting strictly
inside B stays in a compact subinterval there, so the local ODE extends for all positive
times. Map it through H and use conjugacy to obtain the original-field solution and
its limit e(p). On the unstable axis the reversed argument gives
|v(t)|≤|v(0)| exp(ct) for t≤0. At the origin both are constant trajectories.
These scalar solutions extend slightly across time zero, so ordinary HasDerivAt can be
used at the half-line endpoint. Conversely, a forward original-field solution confined
to H_p(B) pulls back to Z; any nonzero unstable coordinate grows at least as exp(ct),
contradicting confinement. Thus its initial unstable coordinate is zero. Reversing time
gives the analogous characterization of the unstable branch.

For each of the finitely many sections σ_i, restrict its open smoothness domain about
the specified nonzero branch point. Along H_p(a,0), the field is the branch derivative
multiplied by a*(-μ+f); along H_p(0,a) the multiplier is a*(λ+g). These factors are
nonzero at the reference points. Thus Dσ_i[X]≠0 implies that the derivative in a of
σ_i(p,branch_i(p,a)) is nonzero. G09A5 applies the scalar parameter implicit-function
theorem, giving a smooth root and a local equivalence between the section equation and
that root. Choose its coordinate interval inside (-radius,radius), and shrink the
parameter neighborhood to keep the whole interval in the section domain. Intersect the
finitely many parameter neighborhoods. This gives exactly the final local uniqueness,
not a claim about distant intersections of a global section.

Edge cases: diagonal linear saddles have identity chart, f=g=0 and exponential axis
trajectories. The parameter dimension and the number of sections can be zero. Resonances
and ratios μ/λ below one are allowed. All section points are nonzero and transverse;
transversality at the equilibrium would fail because X=0. No global eigenframe or
smooth linearization of the nonlinear field is claimed.
-/
theorem parameter_saddle_charts {m : ℕ}
    (U : Set (Fin m → ℝ)) (hU : IsOpen U) (p₀ : Fin m → ℝ) (hp₀ : p₀ ∈ U)
    (Ω : Set ((Fin m → ℝ) × (ℝ × ℝ))) (hΩ : IsOpen Ω)
    (X : (Fin m → ℝ) → (ℝ × ℝ) → (ℝ × ℝ))
    (hX : ContDiffOn ℝ ∞ (fun q ↦ X q.1 q.2) Ω)
    (e : (Fin m → ℝ) → (ℝ × ℝ)) (he : ContDiffOn ℝ ∞ e U)
    (heΩ : ∀ p ∈ U, (p, e p) ∈ Ω) (hXe : ∀ p ∈ U, X p (e p) = 0)
    (hsaddle : ∃ mu₀ lam₀ : ℝ, 0 < mu₀ ∧ 0 < lam₀ ∧
      ∃ L : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ), ∀ z : ℝ × ℝ,
        fderiv ℝ (X p₀) (e p₀) (L z) = L (-mu₀ * z.1, lam₀ * z.2)) :
    ∃ (V : Set (Fin m → ℝ)) (r radius c : ℝ) (mu lam : (Fin m → ℝ) → ℝ)
      (H : (Fin m → ℝ) → OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ))
      (f g : (Fin m → ℝ) → (ℝ × ℝ) → ℝ),
      let P := Metric.closedBall p₀ r
      let B := Ioo (-radius) radius ×ˢ Ioo (-radius) radius
      let C := Icc (-radius / 2) (radius / 2) ×ˢ Icc (-radius / 2) (radius / 2)
      IsOpen V ∧ p₀ ∈ V ∧ V ⊆ U ∧ 0 < r ∧ P ⊆ V ∧ 0 < radius ∧ 0 < c ∧
      ContDiffOn ℝ ∞ mu V ∧ ContDiffOn ℝ ∞ lam V ∧
      (∀ p ∈ V, 0 < mu p ∧ 0 < lam p) ∧
      (∀ p ∈ V, B ⊆ (H p).source ∧ H p 0 = e p) ∧
      (∀ p ∈ V, ∀ z ∈ B, (p, H p z) ∈ Ω) ∧
      ContDiffOn ℝ ∞ (fun q ↦ H q.1 q.2) (V ×ˢ B) ∧
      ContDiffOn ℝ ∞ (fun q : (Fin m → ℝ) × (ℝ × ℝ) ↦ (H q.1).symm q.2)
        {q | q.1 ∈ V ∧ q.2 ∈ H q.1 '' B} ∧
      ContDiffOn ℝ ∞ (fun q ↦ f q.1 q.2) (V ×ˢ B) ∧
      ContDiffOn ℝ ∞ (fun q ↦ g q.1 q.2) (V ×ˢ B) ∧
      (∀ p ∈ V, f p 0 = 0 ∧ g p 0 = 0) ∧
      (∀ p ∈ V, ∀ z ∈ B, c ≤ mu p - f p z ∧ c ≤ lam p + g p z) ∧
      (∀ p ∈ V, ∀ z ∈ B,
        fderiv ℝ (H p) z (z.1 * (-mu p + f p z), z.2 * (lam p + g p z)) =
          X p (H p z)) ∧
      (∀ p ∈ V, ∃ L : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ),
        fderiv ℝ (H p) 0 = (L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) ∧
        ∀ z : ℝ × ℝ, fderiv ℝ (X p) (e p) (L z) = L (-mu p * z.1, lam p * z.2)) ∧
      (∀ p ∈ V, ∀ mu' lam' : ℝ, 0 < mu' → 0 < lam' →
        ∀ L : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ),
        (∀ z : ℝ × ℝ, fderiv ℝ (X p) (e p) (L z) = L (-mu' * z.1, lam' * z.2)) →
          mu' = mu p ∧ lam' = lam p) ∧
      (∀ n : ℕ, ∃ M : ℝ, 0 ≤ M ∧
        (∀ q ∈ P ×ˢ C,
          ‖iteratedFDeriv ℝ n (fun q : (Fin m → ℝ) × (ℝ × ℝ) ↦ H q.1 q.2) q‖ ≤ M ∧
          ‖iteratedFDeriv ℝ n (fun q : (Fin m → ℝ) × (ℝ × ℝ) ↦ f q.1 q.2) q‖ ≤ M ∧
          ‖iteratedFDeriv ℝ n (fun q : (Fin m → ℝ) × (ℝ × ℝ) ↦ g q.1 q.2) q‖ ≤ M) ∧
        (∀ p ∈ P, ∀ z ∈ C,
          ‖iteratedFDeriv ℝ n (fun q : (Fin m → ℝ) × (ℝ × ℝ) ↦ (H q.1).symm q.2)
            (p, H p z)‖ ≤ M)) ∧
      (∀ p ∈ V, ∀ a ∈ Ioo (-radius) radius, ∃ u : ℝ → ℝ, u 0 = a ∧
        (∀ t ∈ Ici 0, u t ∈ Ioo (-radius) radius ∧
          HasDerivAt u (u t * (-mu p + f p (u t, 0))) t ∧
          HasDerivAt (fun s ↦ H p (u s, 0)) (X p (H p (u t, 0))) t ∧
          |u t| ≤ |a| * Real.exp (-c * t)) ∧
        Tendsto (fun t ↦ H p (u t, 0)) atTop (𝓝 (e p))) ∧
      (∀ p ∈ V, ∀ a ∈ Ioo (-radius) radius, ∃ v : ℝ → ℝ, v 0 = a ∧
        (∀ t ∈ Iic 0, v t ∈ Ioo (-radius) radius ∧
          HasDerivAt v (v t * (lam p + g p (0, v t))) t ∧
          HasDerivAt (fun s ↦ H p (0, v s)) (X p (H p (0, v t))) t ∧
          |v t| ≤ |a| * Real.exp (c * t)) ∧
        Tendsto (fun t ↦ H p (0, v t)) atBot (𝓝 (e p))) ∧
      (∀ p ∈ V, ∀ path : ℝ → ℝ × ℝ,
        (∀ t ∈ Ici 0, path t ∈ H p '' B ∧ HasDerivAt path (X p (path t)) t) →
          ((H p).symm (path 0)).2 = 0) ∧
      (∀ p ∈ V, ∀ path : ℝ → ℝ × ℝ,
        (∀ t ∈ Iic 0, path t ∈ H p '' B ∧ HasDerivAt path (X p (path t)) t) →
          ((H p).symm (path 0)).1 = 0) ∧
      (∀ (n : ℕ) (stable : Fin n → Bool) (a₀ : Fin n → ℝ)
        (σ : Fin n → (Fin m → ℝ) → (ℝ × ℝ) → ℝ)
        (W : Fin n → Set ((Fin m → ℝ) × (ℝ × ℝ))),
        let branch := fun i p a ↦ H p (if stable i then (a, 0) else (0, a))
        (∀ i, a₀ i ∈ Ioo (-radius) radius ∧ a₀ i ≠ 0) →
        (∀ i, IsOpen (W i) ∧ (p₀, branch i p₀ (a₀ i)) ∈ W i ∧
          ContDiffOn ℝ ∞ (fun q ↦ σ i q.1 q.2) (W i)) →
        (∀ i, σ i p₀ (branch i p₀ (a₀ i)) = 0 ∧
          fderiv ℝ (σ i p₀) (branch i p₀ (a₀ i)) (X p₀ (branch i p₀ (a₀ i))) ≠ 0) →
        ∃ (V' : Set (Fin m → ℝ)) (a : Fin n → (Fin m → ℝ) → ℝ),
          IsOpen V' ∧ p₀ ∈ V' ∧ V' ⊆ V ∧
          ∀ i, ContDiffOn ℝ ∞ (a i) V' ∧ a i p₀ = a₀ i ∧
            ContDiffOn ℝ ∞ (fun p ↦ branch i p (a i p)) V' ∧
            ∃ ε : ℝ, 0 < ε ∧
              Ioo (a₀ i - ε) (a₀ i + ε) ⊆ Ioo (-radius) radius ∧
              ∀ p ∈ V', a i p ∈ Ioo (a₀ i - ε) (a₀ i + ε) ∧
                ∀ b ∈ Ioo (a₀ i - ε) (a₀ i + ε), (p, branch i p b) ∈ W i ∧
                  (σ i p (branch i p b) = 0 ↔ b = a i p)) := by
  obtain ⟨V, r, radius, c, mu, lam, H, f, g,
    hV, hpV, hVU, hr, hPV, hrad, hc, hmu, hlam, hrates, hsource, himage,
    hH, hInv, hf, hg, hzero, hspeed, hconj, hlin, huniq, hT⟩ :=
    factorizedSaddleChartConstruction U hU p₀ hp₀ Ω hΩ X hX e he heΩ hXe hsaddle
  have hbounds := saddleChartCompactBounds V (Metric.closedBall p₀ r) hV
    (isCompact_closedBall p₀ r) hPV radius hrad H f g hH hT hInv hf hg
  obtain ⟨hstable, hunstable, hforward, hbackward⟩ :=
    factorizedSaddleDynamics V hV radius c hrad hc H X e mu lam f g
      hsource hH hInv hf hg hspeed hconj
  have hsections := saddleChartSections V hV p₀ hpV radius hrad H X mu lam f g hH hconj
  exact ⟨V, r, radius, c, mu, lam, H, f, g,
    hV, hpV, hVU, hr, hPV, hrad, hc, hmu, hlam, hrates, hsource, himage,
    hH, hInv, hf, hg, hzero, hspeed, hconj, hlin, huniq,
    hbounds, hstable, hunstable, hforward, hbackward, hsections⟩

end Hilbert16
