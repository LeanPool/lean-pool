/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import LeanPool.Hilbert16.Proof.Analysis.ContinuousEndpointUniqueness
public import LeanPool.Hilbert16.Proof.Analysis.LocalC1Dependence
public import LeanPool.Hilbert16.Proof.Analysis.ProlongedFlowRegularity

/-!
# Smoothness of an existing C¹ local solution map

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.4,
lines 265–274 (variational equations and regular transitions);
`coord/PROOF_ROUTE.md`, Section 2, item 4. DAG node: `G09D_SmoothFlowBootstrap`.

The first conclusion upgrades every supplied C¹ solution map on its existing open
product. The second constructs a smooth local solution map near each state point,
without requiring a supplied map. All maps are total functions, and their asserted
properties concern only the indicated domains. No new flow predicate is introduced.
-/

@[expose] public section

open Set
open scoped ContDiff

namespace Hilbert16

/-- A smooth finite-dimensional autonomous vector field upgrades any jointly C¹
solution map to joint C∞ regularity on the same domain, and admits such maps locally.

Source: §2.4, lines 265–274, of `literature/source/Hilbert16_PowerLowerBound_Proof.tex`;
`coord/PROOF_ROUTE.md`, Section 2, item 4; the seven proof steps of
`G09D_SmoothFlowBootstrap`.

The first conjunct quantifies over every given `Φ` on `I ×ˢ U`, where `I = (-h,h)`.
Its conclusions use exactly that `I` and `U`. The operator `J t x` is the ordinary
Frechet derivative `fderiv ℝ (Φ t) x`, not a separately supplied variational solution.
The slice and full `HasFDerivAt` clauses identify its derivative meaning. The time
equation for `J` is the first variational equation with initial value the identity.

The composition identity requires `u`, `t`, and `t + u` in `I`, and `Φ u x ∈ U`.
These conditions put both comparison paths on the connected interval
`{s | s ∈ I ∧ u + s ∈ I}`, containing zero and `t`. They do not assert invariance
of `U`, global completeness, or any identity outside a common solution domain.

The second conjunct supplies a local smooth map at each `x₀ ∈ Ω` independently of
the first conjunct's input map. Its variational and composition properties follow
by applying the first conjunct, lowering its smoothness to C¹. The order `∞` here
is ordinary smoothness, not the analytic order `ω`.

Proof (to be formalized in stage 3):

1. Apply `G09D_C1FlowVariationalIdentity` to the given map. To establish that result
   at only C¹ regularity, fix `(t*,x*)` and restart trajectories using the C¹ local
   flow `θ(s,z)` from `G09D_LocalC1Dependence` at `z*=Φ(t*,x*)`. On a full open
   product about `(0,x*)`, uniqueness gives
   `Φ(t*+s,x)=θ(s,Φ(t*,x))`. Differentiate once in the initial state to get
   `J(t*+s,x)=D_z θ(s,Φ(t*,x)) ∘ J(t*,x)`. The time derivative of `D_z θ` is already
   provided by the local C¹ theorem. Differentiation in `s` at zero, followed by
   fixed operator precomposition, gives `∂t J=DX(Φ) ∘ J`. Continuity of the full
   derivative of the C¹ map gives joint continuity of `J`. The identity at time
   zero gives `J(0,x)=Id`, while linearity of the full derivative gives
   `DΦ(t,x)[τ,v]=τ • X(Φ(t,x))+J(t,x)v`. No mixed second derivative is assumed.

2. For each integer `n ≥ 1`, let `P(n)` assert that every jointly C¹ solution map
   of every smooth vector field on every finite-dimensional real normed state
   space is Cⁿ on its original open product. The quantifiers include the state
   space, since the induction step changes it. `P(1)` is the given C¹ property.

3. Assume `P(n)` and fix arbitrary data for `P(n+1)`. On `Ω × End(E)` define
   `G(z,A)=(X(z),DX(z) ∘ A)`. The operator space is finite-dimensional by
   `ContinuousLinearMap.finiteDimensional`, hence so is the product state space.
   Since `Ω` is open, `ContDiffOn.fderiv_of_isOpen` makes `DX` smooth there.
   Smooth projection, operator composition, and pairing make `G` smooth on its
   open state domain. At each point, `G09D_LocalC1Dependence` constructs a C¹ local
   G-flow. Apply the universal hypothesis `P(n)` to each of these maps to obtain
   Cⁿ local G-flows, on their existing domains.

4. Apply `G09D_ProlongedFlowRegularity` using these local maps. Its argument fixes
   `(t*,x*)` and uses the actual lifted trajectory `(Φ(t,x*),J(t,x*)) on the
   compact interval between zero and `t*`. Step 1 proves that it solves `G` and
   starts at `(x*,Id)`. `G09D_CompactFlowGluing` at order `n` gives a Cⁿ flow near
   this compact trajectory. Restrict its initial data to `(x,Id)` and compare
   with `(Φ(t,x),J(t,x))` by uniqueness for every nearby `x`. They agree on an
   open product about `(t*,x*)`. Local smoothness and germ congruence therefore
   show `(Φ,J)` is Cⁿ on the entire original product.

   In particular `X ∘ Φ` and `J` are Cⁿ there. The fixed operator assembly map
   `B(v,A)[τ,w]=τ • v+A w` is bounded linear: with product maximum norms,
   `‖B(v,A)[τ,w]‖ ≤ 2 max(‖v‖,‖A‖) max(|τ|,‖w‖)`. Its derivative is constant,
   so it is smooth. Composing it with `(X ∘ Φ,J)` gives a Cⁿ operator map.
   The full-differential identity from step 1 identifies it with `fderiv ℝ Φ`.

5. The map is differentiable on its open product by its original C¹ assumption.
   Apply `contDiffOn_succ_iff_fderiv_of_isOpen` at the finite order `n` to the Cⁿ
   full derivative from step 4. Its analytic-order side condition is vacuous.
   Thus the given map is Cⁿ⁺¹ on the same product. This proves `P(n+1)` and hence
   every positive finite order. Order zero follows by lowering C¹ regularity.

6. Apply `contDiffOn_infty` on that fixed product. No intersection of neighborhoods
   chosen for different points or different orders is taken. For the second
   conjunct, `G09D_LocalC1Dependence` supplies a C¹ map near each `x₀ ∈ Ω`, and
   the universal regularity assertion just proved upgrades this same map to C∞.
   Its positive time radius, open initial domain, range, initial identity and ODE
   are retained. The first variational equation was already obtained in step 1.

7. For the composition law, on `H={s | s ∈ I ∧ u+s ∈ I}` compare the two paths
   `s ↦ Φ(u+s,x)` and `s ↦ Φ(s,Φ(u,x))`. The displayed domain hypotheses ensure
   they are actual Ω-valued X-solutions on an open interval containing zero and
   `t`. Both take the value `Φ(u,x)` at zero. Apply
   `G09D_ContinuousEndpointUniqueness` on `H` and evaluate at `t`. This yields the
   displayed identity after commuting `u+t`. In particular a negative-time inverse
   follows when its input stays in `U`, without assuming an invariant neighborhood.

Empty `U`, equilibria, and zero-dimensional state spaces are permitted. The compact
gluing step includes `t*=0` and negative `t*`; it asserts nothing at `±h` or beyond.
-/
theorem smoothFlowBootstrap
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (Ω : Set E) (X : E → E) (hΩ : IsOpen Ω) (hX : ContDiffOn ℝ ∞ X Ω) :
    (∀ (h : ℝ) (U : Set E) (Φ : ℝ → E → E),
      let I : Set ℝ := Ioo (-h) h
      0 < h → IsOpen U →
      ContDiffOn ℝ 1 (fun z : ℝ × E ↦ Φ z.1 z.2) (I ×ˢ U) →
      (∀ x ∈ U, Φ 0 x = x) →
      (∀ t ∈ I, ∀ x ∈ U, Φ t x ∈ Ω) →
      (∀ t ∈ I, ∀ x ∈ U, HasDerivAt (fun s ↦ Φ s x) (X (Φ t x)) t) →
      let J : ℝ → E → (E →L[ℝ] E) := fun t x ↦ fderiv ℝ (Φ t) x
      ContDiffOn ℝ ∞ (fun z : ℝ × E ↦ Φ z.1 z.2) (I ×ˢ U) ∧
      (∀ t ∈ I, ∀ x ∈ U, HasFDerivAt (Φ t) (J t x) x) ∧
      ContinuousOn (fun z : ℝ × E ↦ J z.1 z.2) (I ×ˢ U) ∧
      (∀ x ∈ U, J 0 x = ContinuousLinearMap.id ℝ E ∧
        ∀ t ∈ I, HasDerivAt (fun s ↦ J s x)
          ((fderiv ℝ X (Φ t x)).comp (J t x)) t) ∧
      (∀ t ∈ I, ∀ x ∈ U,
        HasFDerivAt (fun z : ℝ × E ↦ Φ z.1 z.2)
          ((ContinuousLinearMap.fst ℝ ℝ E).smulRight (X (Φ t x)) +
            (J t x).comp (ContinuousLinearMap.snd ℝ ℝ E)) (t, x)) ∧
      (∀ x ∈ U, ∀ u ∈ I, Φ u x ∈ U → ∀ t ∈ I, t + u ∈ I →
        Φ (t + u) x = Φ t (Φ u x))) ∧
    (∀ x₀ ∈ Ω, ∃ (h : ℝ) (U : Set E) (Φ : ℝ → E → E),
      let I : Set ℝ := Ioo (-h) h
      0 < h ∧ IsOpen U ∧ x₀ ∈ U ∧ U ⊆ Ω ∧
      ContDiffOn ℝ ∞ (fun z : ℝ × E ↦ Φ z.1 z.2) (I ×ˢ U) ∧
      (∀ x ∈ U, Φ 0 x = x) ∧
      (∀ t ∈ I, ∀ x ∈ U, Φ t x ∈ Ω) ∧
      (∀ t ∈ I, ∀ x ∈ U, HasDerivAt (fun s ↦ Φ s x) (X (Φ t x)) t)) := by
  -- The induction quantifies over the state space, since prolongation changes it.
  have hfinite : ∀ n : ℕ, ∀ (F : Type _) [NormedAddCommGroup F] [NormedSpace ℝ F]
      [FiniteDimensional ℝ F], ∀ (O : Set F) (Y : F → F),
      IsOpen O → ContDiffOn ℝ ∞ Y O →
      ∀ (r : ℝ) (V : Set F) (ψ : ℝ → F → F), 0 < r → IsOpen V →
      ContDiffOn ℝ 1 (fun p : ℝ × F ↦ ψ p.1 p.2) (Ioo (-r) r ×ˢ V) →
      (∀ x ∈ V, ψ 0 x = x) →
      (∀ t ∈ Ioo (-r) r, ∀ x ∈ V, ψ t x ∈ O) →
      (∀ t ∈ Ioo (-r) r, ∀ x ∈ V,
        HasDerivAt (fun s ↦ ψ s x) (Y (ψ t x)) t) →
      ContDiffOn ℝ (n + 1 : ℕ) (fun p : ℝ × F ↦ ψ p.1 p.2) (Ioo (-r) r ×ˢ V) := by
    intro n
    induction n with
    | zero =>
      intro F _ _ _ O Y hO hY r V ψ hr hV hψ hinit hrange hode
      simpa using hψ
    | succ n ih =>
      intro F _ _ _ O Y hO hY r V ψ hr hV hψ hinit hrange hode
      let A := F × (F →L[ℝ] F)
      let O' : Set A := O ×ˢ univ
      let G : A → A := fun p ↦ (Y p.1, (fderiv ℝ Y p.1).comp p.2)
      have hO' : IsOpen O' := hO.prod isOpen_univ
      have hDY : ContDiffOn ℝ ∞ (fderiv ℝ Y) O :=
        hY.fderiv_of_isOpen hO (by simp)
      have hG : ContDiffOn ℝ ∞ G O' :=
        (hY.comp (s := O') contDiffOn_fst (fun _ hp ↦ hp.1)).prodMk
          ((hDY.comp (s := O') contDiffOn_fst (fun _ hp ↦ hp.1)).clm_comp contDiffOn_snd)
      have hlift := prolongedFlowRegularity O Y hO hY r V ψ hr hV hψ hinit hrange hode
        (n + 1) (Nat.succ_le_succ (Nat.zero_le n)) (by
          dsimp only
          intro ξ hξ
          obtain ⟨d, W, θ, hd, hW, hξW, hWO, hθ, hθinit, hθrange, hθode, _⟩ :=
            localC1Dependence O' G ξ hO' (hG.of_le (by simp)) hξ
          exact ⟨d, W, θ, hd, hW, hξW, hWO,
            ih A O' G hO' hG d W θ hd hW hθ hθinit hθrange hθode,
            hθinit, hθrange, hθode⟩)
      have htime : ContDiffOn ℝ (n + 1 : ℕ)
          (fun p : ℝ × F ↦ Y (ψ p.1 p.2)) (Ioo (-r) r ×ˢ V) :=
        (hY.of_le (by simp)).comp hlift.fst (fun p hp ↦ hrange p.1 hp.1 p.2 hp.2)
      have hassembly : ContDiffOn ℝ (n + 1 : ℕ)
          (fun p : ℝ × F ↦
            (ContinuousLinearMap.fst ℝ ℝ F).smulRight (Y (ψ p.1 p.2)) +
            (fderiv ℝ (ψ p.1) p.2).comp (ContinuousLinearMap.snd ℝ ℝ F))
          (Ioo (-r) r ×ˢ V) :=
        (contDiffOn_const.smulRight htime).add (hlift.snd.clm_comp contDiffOn_const)
      obtain ⟨_, _, _, hfull⟩ :=
        c1FlowVariationalIdentity O Y hO (hY.of_le (by simp)) r V ψ hr hV hψ
          hinit hrange hode
      have hder : ContDiffOn ℝ (n + 1 : ℕ)
          (fderiv ℝ (fun p : ℝ × F ↦ ψ p.1 p.2)) (Ioo (-r) r ×ˢ V) :=
        hassembly.congr (fun p hp ↦ (hfull p.1 hp.1 p.2 hp.2).fderiv)
      have hup := (contDiffOn_succ_iff_fderiv_of_isOpen (isOpen_Ioo.prod hV)).2
        ⟨hψ.differentiableOn one_ne_zero, (by simp), hder⟩
      simpa only [Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_one] using hup
  have hsmooth (h : ℝ) (U : Set E) (Φ : ℝ → E → E) (hh : 0 < h) (hU : IsOpen U)
      (hΦ : ContDiffOn ℝ 1 (fun p : ℝ × E ↦ Φ p.1 p.2) (Ioo (-h) h ×ˢ U))
      (hinit : ∀ x ∈ U, Φ 0 x = x)
      (hrange : ∀ t ∈ Ioo (-h) h, ∀ x ∈ U, Φ t x ∈ Ω)
      (hode : ∀ t ∈ Ioo (-h) h, ∀ x ∈ U,
        HasDerivAt (fun s ↦ Φ s x) (X (Φ t x)) t) :
      ContDiffOn ℝ ∞ (fun p : ℝ × E ↦ Φ p.1 p.2) (Ioo (-h) h ×ˢ U) := by
    rw [contDiffOn_infty]
    intro n
    cases n with
    | zero => exact hΦ.of_le (by simp)
    | succ n => exact hfinite n E Ω X hΩ hX h U Φ hh hU hΦ hinit hrange hode
  constructor
  · intro h U Φ I hh hU hΦ hinit hrange hode
    dsimp only
    obtain ⟨hslice, hJ, hvar, hfull⟩ :=
      c1FlowVariationalIdentity Ω X hΩ (hX.of_le (by simp)) h U Φ hh hU hΦ
        hinit hrange hode
    refine ⟨hsmooth h U Φ hh hU hΦ hinit hrange hode, hslice, hJ, hvar, hfull, ?_⟩
    intro x hx u hu hux t ht htu
    let H : Set ℝ := I ∩ (fun s : ℝ ↦ u + s) ⁻¹' I
    have hH : OrdConnected H :=
      ordConnected_Ioo.inter (ordConnected_Ioo.preimage_mono (monotone_const.add monotone_id))
    have h0 : (0 : ℝ) ∈ H := by
      change 0 ∈ I ∧ u + 0 ∈ I
      exact ⟨⟨by linarith, hh⟩, by simpa using hu⟩
    have htH : t ∈ H := ⟨ht, by simpa [add_comm] using htu⟩
    have hp (s : ℝ) (hs : s ∈ H) :
        HasDerivAt (fun v ↦ Φ (u + v) x) (X (Φ (u + s) x)) s := by
      simpa only [sub_neg_eq_add, add_comm] using
        HasDerivAt.comp_sub_const s (-u) (by
          simpa only [sub_neg_eq_add, add_comm] using hode (u + s) hs.2 x hx)
    have hq (s : ℝ) (hs : s ∈ H) :
        HasDerivAt (fun v ↦ Φ v (Φ u x)) (X (Φ s (Φ u x))) s :=
      hode s hs.1 (Φ u x) hux
    have heq := continuousEndpointUniqueness Ω X hΩ (hX.of_le (by simp)) H hH 0 h0
      (fun s ↦ Φ (u + s) x) (fun s ↦ Φ s (Φ u x))
      (fun s hs ↦ (hp s hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hq s hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ hrange (u + s) hs.2 x hx)
      (fun s hs ↦ hrange s hs.1 (Φ u x) hux)
      (fun s hs ↦ hp s (interior_subset hs))
      (fun s hs ↦ hq s (interior_subset hs)) (by simpa using (hinit (Φ u x) hux).symm)
    simpa only [add_comm] using heq htH
  · intro x₀ hx₀
    obtain ⟨h, U, Φ, hh, hU, hxU, hUΩ, hΦ, hinit, hrange, hode, _⟩ :=
      localC1Dependence Ω X x₀ hΩ (hX.of_le (by simp)) hx₀
    exact ⟨h, U, Φ, hh, hU, hxU, hUΩ,
      hsmooth h U Φ hh hU hΦ hinit hrange hode, hinit, hrange, hode⟩

end Hilbert16
