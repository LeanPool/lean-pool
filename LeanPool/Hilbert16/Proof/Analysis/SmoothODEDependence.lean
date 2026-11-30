/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import LeanPool.Hilbert16.Proof.Analysis.SmoothNonautonomousFlow
public import LeanPool.Hilbert16.Proof.Analysis.SmoothSolutionVariations
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Order.Interval.Set.OrdConnected

/-!
# Smooth dependence for finite-dimensional nonautonomous ODEs

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.4,
lines 265–267 (the variational equation) and 269–274 (regular transitions);
`coord/PROOF_ROUTE.md`, Section 2, item 4. This is the generic analytic
ingredient recorded by DAG node `G09D_SmoothODEDependence`.

The data of `Φ` are `(p, s, ξ)` and its second argument is the observation
time `t`. All smoothness and uniqueness assertions are restricted to a
common open solution domain around a compact reference trajectory.
-/

@[expose] public section

open Set
open scoped ContDiff

namespace Hilbert16

/-- Smooth parameter, initial-state, and initial-time dependence on a
neighborhood of a compact reference solution.

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.4,
lines 265–267 and 269–274; `coord/PROOF_ROUTE.md`, Section 2, item 4.

The reference path is only required to be continuous on `[a,b]` and to
solve the ODE on its interior. Thus `a = b` is allowed. The function `Φ`
is total, but its asserted properties concern only `W ×ˢ J`. In the
moving-initial-data clause, `Ψ p s t = Φ (p,s,init s p) t`. Derivatives
with respect to `s` keep `t` fixed; the separate diagonal derivative of
`s ↦ Ψ p s s` is also recorded to avoid confusing these two operations.

Proof (the seven steps of DAG node `G09D_SmoothODEDependence`):

1. The child `G09D_LocalC1Dependence` constructs a genuine jointly C1
local autonomous flow and its initial-state differential. Picard's
integral equation, a uniform Frechet remainder estimate, and a linear
Volterra contraction give this differentiability and uniqueness. No
regularity of an arbitrary solution selector is assumed.

2. `G09D_SmoothFlowBootstrap` applies the prolonged vector field
`(X, DX * J)` and finite-order induction. Compact gluing yields each
finite order on the same original open flow domain, hence smoothness.
One does not intersect infinitely many shrinking existence intervals.

3. On the given open set `Ω`, adjoin the parameters and physical time
to form the autonomous field `(p,r,x) ↦ (0,1,F p r x)`. Its first two
solution coordinates are `p` and `s + u` at elapsed time `u`.
The augmented reference trajectory is `(p₀,t,γ t)`.

4. Apply `G09D_CompactFlowGluing` at order infinity along elapsed times
`[a-t₀,b-t₀]`. Substitute `u = t-s` and project to the state coordinate.
Shrink the initial-data neighborhood and choose `ε > 0` so that every
`t ∈ (a-ε,b+ε)` and every data point in `W` stay in this common flow
domain. This gives the initial identity, the ODE, and the reference
equality, including the endpoints and singleton case. Local uniqueness
propagates on the intersection with any connected comparison interval;
continuity extends equality to any included endpoints.

5. Mixed derivatives commute on the open smooth domain. Differentiating
the ODE in `ξ` gives `Jx' = DxF ∘ Jx`, and differentiating its initial
identity gives `Jx(s) = id`. For `Ψ`, differentiation in a parameter
direction `v` gives `Z' = DxF[Z] + DpF[v]`; differentiating the initial
identity gives `Z(s) = Dp(init s)[v]`.

6. Differentiating `Ψ p s s = init s p` gives the diagonal identity
`partial_s Ψ + partial_t Ψ = partial_s init`. Substitution of the ODE
therefore gives the initial-time partial derivative `partial_s init - F`.
As functions of observation time, both `partial_s Ψ` and
`Jx(t)[partial_s init - F]` solve the same homogeneous variational
equation with this initial value. The local comparison argument of
`G09D_LocalC1Dependence`, propagated along the time interval, identifies
them. This also gives the stated partial derivative at `t = s`, whereas
the total derivative along the diagonal is just `partial_s init`.

7. Each joint iterated Frechet derivative is continuous on the open
solution domain. On a compact subset, use
`IsCompact.exists_bound_of_continuousOn` (`M_G10_CompactContinuousBound`)
for each order at most `N`, then take the maximum of these finitely many
bounds and zero. No estimate is asserted at blow-up, at an excluded
singular time, or uniformly over all derivative orders.
-/
theorem smoothODEDependence
    {Q E : Type*}
    [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (Ω : Set (Q × ℝ × E)) (F : Q → ℝ → E → E)
    (hΩ : IsOpen Ω)
    (hF : ContDiffOn ℝ ∞ (fun z : Q × ℝ × E ↦ F z.1 z.2.1 z.2.2) Ω)
    (a b t₀ : ℝ) (p₀ : Q) (γ : ℝ → E)
    (hab : a ≤ b) (ht₀ : t₀ ∈ Icc a b)
    (hγ : ContinuousOn γ (Icc a b))
    (hγode : ∀ t ∈ Ioo a b, HasDerivAt γ (F p₀ t (γ t)) t)
    (hγΩ : ∀ t ∈ Icc a b, (p₀, t, γ t) ∈ Ω) :
    ∃ (ε : ℝ) (W : Set (Q × ℝ × E)) (Φ : (Q × ℝ × E) → ℝ → E),
      let J : Set ℝ := Ioo (a - ε) (b + ε)
      0 < ε ∧ IsOpen W ∧ (p₀, t₀, γ t₀) ∈ W ∧
      (∀ d ∈ W, d.2.1 ∈ J) ∧
      ContDiffOn ℝ ∞ (fun z : (Q × ℝ × E) × ℝ ↦ Φ z.1 z.2) (W ×ˢ J) ∧
      (∀ d ∈ W, Φ d d.2.1 = d.2.2) ∧
      (∀ d ∈ W, ∀ t ∈ J, (d.1, t, Φ d t) ∈ Ω) ∧
      (∀ d ∈ W, ∀ t ∈ J, HasDerivAt (Φ d) (F d.1 t (Φ d t)) t) ∧
      (∀ t ∈ Icc a b, Φ (p₀, t₀, γ t₀) t = γ t) ∧
      (∀ d ∈ W, ∀ I : Set ℝ, OrdConnected I → d.2.1 ∈ I →
        ∀ y : ℝ → E, ContinuousOn y I →
          (∀ t ∈ interior I, HasDerivAt y (F d.1 t (y t)) t) →
          (∀ t ∈ I, (d.1, t, y t) ∈ Ω) →
          y d.2.1 = d.2.2 → ∀ t ∈ I ∩ J, y t = Φ d t) ∧
      (∀ d ∈ W,
        let Jx : ℝ → (E →L[ℝ] E) :=
          fun t ↦ fderiv ℝ (fun x ↦ Φ (d.1, d.2.1, x) t) d.2.2
        Jx d.2.1 = ContinuousLinearMap.id ℝ E ∧
          ∀ t ∈ J, HasDerivAt Jx
            ((fderiv ℝ (F d.1 t) (Φ d t)).comp (Jx t)) t) ∧
      (∀ (V : Set (Q × ℝ)) (init : ℝ → Q → E), IsOpen V →
        ContDiffOn ℝ ∞ (fun ps : Q × ℝ ↦ init ps.2 ps.1) V →
        (∀ ps ∈ V, (ps.1, ps.2, init ps.2 ps.1) ∈ W) →
        let Ψ : Q → ℝ → ℝ → E := fun p s t ↦ Φ (p, s, init s p) t
        ContDiffOn ℝ ∞
          (fun z : (Q × ℝ) × ℝ ↦ Ψ z.1.1 z.1.2 z.2) (V ×ˢ J) ∧
        ∀ ps ∈ V,
          (∀ v : Q,
            let Z : ℝ → E :=
              fun t ↦ (fderiv ℝ (fun p ↦ Ψ p ps.2 t) ps.1) v
            Z ps.2 = (fderiv ℝ (init ps.2) ps.1) v ∧
              ∀ t ∈ J, HasDerivAt Z
                ((fderiv ℝ (F ps.1 t) (Ψ ps.1 ps.2 t)) (Z t) +
                  (fderiv ℝ (fun p ↦ F p t (Ψ ps.1 ps.2 t)) ps.1) v) t) ∧
          (∀ t ∈ J, HasDerivAt (fun s ↦ Ψ ps.1 s t)
            ((fderiv ℝ (fun x ↦ Φ (ps.1, ps.2, x) t) (init ps.2 ps.1))
              (deriv (fun s ↦ init s ps.1) ps.2 -
                F ps.1 ps.2 (init ps.2 ps.1))) ps.2) ∧
          HasDerivAt (fun s ↦ Ψ ps.1 s ps.2)
            (deriv (fun s ↦ init s ps.1) ps.2 -
              F ps.1 ps.2 (init ps.2 ps.1)) ps.2 ∧
          HasDerivAt (fun s ↦ Ψ ps.1 s s)
            (deriv (fun s ↦ init s ps.1) ps.2) ps.2) ∧
      (∀ K : Set ((Q × ℝ × E) × ℝ), IsCompact K → K ⊆ W ×ˢ J →
        ∀ N : ℕ, ∃ M : ℝ, 0 ≤ M ∧ ∀ n : ℕ, n ≤ N → ∀ z ∈ K,
          ‖iteratedFDeriv ℝ n (fun z : (Q × ℝ × E) × ℝ ↦ Φ z.1 z.2) z‖ ≤ M) := by
  classical
  obtain ⟨ε, W, Φ, hε, hW, hbase, htime, hΦ, hinit, hmaps, hode, href, huniq⟩ :=
    smoothNonautonomousFlow Ω F hΩ hF a b t₀ p₀ γ hab ht₀ hγ hγode hγΩ
  let J : Set ℝ := Ioo (a - ε) (b + ε)
  have hvar := smoothSolutionVariations Ω F hΩ hF W J Φ hW isOpen_Ioo inferInstance
    htime hΦ hinit hmaps hode
  refine ⟨ε, W, Φ, hε, hW, hbase, htime, hΦ, hinit, hmaps, hode, href, huniq,
    hvar.1, hvar.2, ?_⟩
  intro K hK hKW N
  -- Each derivative is continuous on the open common solution domain.
  have hbound (n : ℕ) : ∃ M : ℝ, ∀ z ∈ K,
      ‖iteratedFDeriv ℝ n (fun z : (Q × ℝ × E) × ℝ ↦ Φ z.1 z.2) z‖ ≤ M := by
    apply hK.exists_bound_of_continuousOn
    exact (ContinuousOn.continuousOn_iteratedFDeriv hΦ (hW.prod isOpen_Ioo)
      (by simp)).mono hKW
  -- A finite induction takes a common nonnegative bound without requiring nonempty K.
  induction N with
  | zero =>
    obtain ⟨M, hM⟩ := hbound 0
    refine ⟨max M 0, le_max_right _ _, ?_⟩
    intro n hn z hz
    have hn0 : n = 0 := Nat.eq_zero_of_le_zero hn
    subst n
    exact (hM z hz).trans (le_max_left _ _)
  | succ N ih =>
    obtain ⟨M, hMpos, hM⟩ := ih
    obtain ⟨B, hB⟩ := hbound (N + 1)
    refine ⟨max M B, hMpos.trans (le_max_left _ _), ?_⟩
    intro n hn z hz
    rcases Nat.eq_or_lt_of_le hn with rfl | hn
    · exact (hB z hz).trans (le_max_right _ _)
    · exact (hM n (Nat.le_of_lt_succ hn) z hz).trans (le_max_left _ _)

end Hilbert16
