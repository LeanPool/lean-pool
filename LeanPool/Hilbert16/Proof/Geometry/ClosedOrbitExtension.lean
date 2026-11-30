/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Target
public import LeanPool.Hilbert16.Proof.Geometry.ClosedReturnImages
public import LeanPool.Hilbert16.Proof.Geometry.PolynomialJacobian
public import LeanPool.Hilbert16.Proof.Analysis.SmoothPeriodicGluing
public import Mathlib.Algebra.Field.Periodic
public import Mathlib.Algebra.Order.ToIntervalMod
public import Mathlib.Analysis.ODE.ExistUnique

/-!
# Periodic extension of a closed solution segment

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.4, the final sentence
of `thm:host` (line 280); `coord/PROOF_ROUTE.md`, Section 2, item 5.
DAG node: `G14A_ClosedOrbitExtension`.

The source's closed first-return trajectories must yield global nonconstant solutions
in the precise sense of `Hilbert16Target.PeriodicSolution`. The statement below retains
the actual physical-time ODE, constructs the extension by the existing real residue
operation, and puts the first-return conclusions on the same extension. Smooth gluing
at every seam follows from uniqueness of the autonomous ODE, rather than an extra
endpoint-germ assumption on the source construction.
-/

@[expose] public section

noncomputable section

open scoped ContDiff

namespace Hilbert16

/-- A regular closed solution segment of a planar polynomial field extends periodically
to a global smooth nonconstant solution. If the segment has no earlier hit of an
injective section, this same extension is injective on one half-open period, has least
positive period `T`, and meets the entire section at its starting point only.

Source: §2.4, line 280 of `literature/source/Hilbert16_PowerLowerBound_Proof.tex`;
`coord/PROOF_ROUTE.md`, Section 2, item 5; DAG node `G14A_ClosedOrbitExtension`.
This expands the source's closed-orbit implication without changing its host field.

The total function `η` is only constrained on the open interval `J`, which contains
both endpoints and all of `[0, T]`. The ODE uses full derivatives there. The local
let-expression `γ₀` specifies the extension without introducing a new orbit definition.
The optional section hypotheses are quantified after the single witness `γ`; they
are not required for the basic periodic extension or for its nonvanishing velocity.

Proof:

1. Put `f = Hilbert16Target.fieldValue X`. The polynomial Jacobian obligation
   `G14D_PolynomialJacobian` gives smoothness and a Lipschitz constant on every closed
   ball. To compare two solution curves on a bounded open time interval, choose a
   slightly larger closed interval within their domains. Their continuous images are
   compact, so both lie in one closed ball. Its Lipschitz constant, the two image
   memberships and their ODE derivatives supply all hypotheses of
   `ODE_solution_unique_of_mem_Ioo` (`M_G14A_ODEUniquenessOnInterval`). Thus agreement
   at one interior time implies agreement on the comparison interval. No global
   Lipschitz estimate or global flow is needed.

2. Choose `ε > 0` with `[-2ε, 2ε]` and `[T - 2ε, T + 2ε]` in `J`. Compare
   `s ↦ η s` and `s ↦ η (T + s)` on `(-ε, ε)`. They solve the same autonomous ODE
   by the translation chain rule, and agree at zero by `hclosed`. Their images over
   `[-ε, ε]` supply the compact bound from step 1. Uniqueness proves
   `η (T + s) = η s` for `|s| < ε`, including domain membership of both times.
   This proves the endpoint-germ compatibility needed below from the stated inputs.

3. Apply `G14A_SmoothPeriodicGluing` with `U = J`. Set
   `γ t = η (toIcoMod hT 0 t)`, so `γ = γ₀`. The residue lies in `[0, T)` and is
   unchanged by adding `T`; on `[0, T)` it is the original time. At `T`, the closed
   endpoint equation gives agreement too. The gluing lemma gives smoothness and,
   near every real `t`, an integer `k` such that `γ u = η (u - k*T)` with
   `u - k*T ∈ J`. At a seam `t = k*T`, the representatives on its two sides differ
   by `T`, and step 2 identifies their values on a neighborhood. This handles
   negative times and exact seam times without differentiating the residue map.

4. At each `t`, the local translation from step 3 has derivative one. Composing the
   ODE for `η` with it and transferring the derivative through local equality gives
   `HasDerivAt γ (f (γ t)) t`. At zero this derivative is nonzero by `hregular`
   and agreement with `η`. If every pair of values of `γ` were equal, it would be
   constant and derivative uniqueness would force this derivative to be zero.
   Hence there are two unequal values. Together with positivity and periodicity,
   these are exactly the conjuncts of the frozen `PeriodicSolution X γ T`.

5. `Function.Periodic.image_Icc` (`M_G12_PeriodicRange`), at basepoint zero,
   identifies `range γ` with `γ '' [0, T]`; agreement identifies this with
   `η '' [0, T]`. If `f (γ t*) = 0`, the constant curve with value `γ t*` is also
   a solution. Choose `R > max (|t*|) 1` and compare it with `γ` on `(-R, R)`
   using compact images on `[-R, R]`. Step 1, with initial time `t*`, gives
   `γ 0 = γ t*`, contradicting `hregular`. Thus the field is nonzero at every
   point of this extension.

6. Now fix the optional section data. Agreement on `[0, T]` transfers both closed
   endpoint equations and avoidance of the entire section `ι '' I` to `γ`.
   Apply `closedReturnImages` (`G12_ClosedReturnImages`) with index type `Fin 1`,
   constant coordinate `a`, return time `T`, and path `γ`. The coordinate map on
   a singleton is injective. This gives `(γ '' [0, T]) ∩ (ι '' I) = {ι a}`;
   step 5 gives the required formula for the full range.

7. Suppose `0 ≤ s < t < T` and `γ s = γ t`. Compare the translated global
   solutions `u ↦ γ (u + s)` and `u ↦ γ (u + t)` on `(-R, R)` for
   `R > |s| + 1`. Their compact images give step 1's hypotheses, and they agree
   at zero. Evaluating their equality at `u = -s` gives `γ 0 = γ (t - s)`.
   But `0 < t - s < T`, so this is a forbidden intermediate section hit.
   Exchanging `s` and `t` treats the other strict order, proving injectivity on
   `[0, T)`. This uses uniqueness, not an assumed global flow.

8. `T` is a positive period. Any positive period `p < T` would give
   `γ p = γ 0 = ι a` by periodicity at zero, another forbidden intermediate
   section hit. Thus `T ≤ p` for every positive period, which is exactly the
   displayed `IsLeast` statement about real-time periods.

Edge cases: positivity excludes `T = 0`, and `hregular` excludes equilibrium
segments. A multiple of a least period is allowed in the basic conclusion; it cannot
satisfy first-return avoidance. In particular a rotation traversed twice has an
intermediate section hit. Endpoint equality alone would not make arbitrary curves
smooth at seams, but the actual autonomous ODE supplies the full germ equality.
The section need not be smooth or transverse for these optional conclusions.
-/
theorem closedOrbitExtension
    (X : Hilbert16Target.PolynomialVectorField) (T : ℝ) (hT : 0 < T)
    (J : Set ℝ) (hJ_open : IsOpen J) (_hJ_interval : Set.OrdConnected J)
    (hsegment : Set.Icc 0 T ⊆ J)
    (η : ℝ → Hilbert16Target.Plane) (hη_smooth : ContDiffOn ℝ ∞ η J)
    (hη_ode : ∀ t ∈ J, HasDerivAt η (Hilbert16Target.fieldValue X (η t)) t)
    (hclosed : η T = η 0) (hregular : Hilbert16Target.fieldValue X (η 0) ≠ 0) :
    let γ₀ : ℝ → Hilbert16Target.Plane := fun t ↦ η (toIcoMod hT 0 t)
    ∃ γ : ℝ → Hilbert16Target.Plane,
      γ = γ₀ ∧
      ContDiff ℝ ∞ γ ∧
      Set.EqOn γ η (Set.Icc 0 T) ∧
      Hilbert16Target.PeriodicSolution X γ T ∧
      Set.range γ = η '' Set.Icc 0 T ∧
      (∀ t, Hilbert16Target.fieldValue X (γ t) ≠ 0) ∧
      (∀ (I : Set ℝ) (ι : ℝ → Hilbert16Target.Plane) (a : ℝ),
        Set.OrdConnected I → Set.InjOn ι I → a ∈ I → η 0 = ι a →
        (∀ t ∈ Set.Ioo 0 T, η t ∉ ι '' I) →
          Set.InjOn γ (Set.Ico 0 T) ∧
          IsLeast {p : ℝ | 0 < p ∧ Function.Periodic γ p} T ∧
          Set.range γ ∩ (ι '' I) = {ι a}) := by
  classical
  let f := Hilbert16Target.fieldValue X
  have hzeroJ : (0 : ℝ) ∈ J := hsegment ⟨le_rfl, hT.le⟩
  have hTJ : T ∈ J := hsegment ⟨hT.le, le_rfl⟩
  have hshift : ∀ s, T + s ∈ J →
      HasDerivAt (fun u ↦ η (T + u)) (f (η (T + s))) s := by
    intro s hs
    simpa only [Function.comp_def, id_eq, one_smul, f] using
      (hη_ode (T + s) hs).scomp s ((hasDerivAt_id s).const_add T)
  -- Local uniqueness only needs one state ball near the common endpoint.
  have hgerm : ∃ ε : ℝ, 0 < ε ∧ ∀ s : ℝ, |s| < ε →
      s ∈ J ∧ T + s ∈ J ∧ η (T + s) = η s := by
    obtain ⟨K, hK⟩ := (polynomialJacobian X).2.2.2.2 (η 0) 1
    have hJ0 : ∀ᶠ s in nhds (0 : ℝ), s ∈ J := hJ_open.mem_nhds hzeroJ
    have hJT : ∀ᶠ s in nhds (0 : ℝ), T + s ∈ J := by
      have hc : ContinuousAt (fun s : ℝ ↦ T + s) 0 :=
        continuous_const.continuousAt.add continuous_id.continuousAt
      exact hc.eventually (hJ_open.mem_nhds (by simpa only [add_zero] using hTJ))
    have hηball : ∀ᶠ s in nhds (0 : ℝ), η s ∈ Metric.closedBall (η 0) 1 :=
      (hη_ode 0 hzeroJ).continuousAt.eventually (Metric.closedBall_mem_nhds _ zero_lt_one)
    have hβball : ∀ᶠ s in nhds (0 : ℝ), η (T + s) ∈ Metric.closedBall (η 0) 1 := by
      have hc := (hshift 0 (by simpa using hTJ)).continuousAt
      have hb : Metric.closedBall (η 0) 1 ∈ nhds (η (T + 0)) := by
        simpa only [add_zero, hclosed] using
          (Metric.closedBall_mem_nhds (η 0) (show (0 : ℝ) < 1 by norm_num))
      exact hc.eventually hb
    have he : η =ᶠ[nhds (0 : ℝ)] (fun s ↦ η (T + s)) :=
      ODE_solution_unique_of_eventually (v := fun _ z ↦ f z)
        (s := fun _ ↦ Metric.closedBall (η 0) 1)
        (Filter.Eventually.of_forall fun _ ↦ hK)
        ((hJ0.and hηball).mono fun s hs ↦ ⟨hη_ode s hs.1, hs.2⟩)
        ((hJT.and hβball).mono fun s hs ↦ ⟨hshift s hs.1, hs.2⟩)
        (by simpa using hclosed.symm)
    obtain ⟨ε, hε, hεspec⟩ := Metric.eventually_nhds_iff.mp (hJ0.and (hJT.and he))
    refine ⟨ε, hε, fun s hs ↦ ?_⟩
    have hh := hεspec (show dist s 0 < ε by simpa [Real.dist_eq] using hs)
    exact ⟨hh.1, hh.2.1, hh.2.2.symm⟩
  let γ : ℝ → Hilbert16Target.Plane := fun t ↦ η (toIcoMod hT 0 t)
  obtain ⟨hsm, hper, heq, hlocal⟩ :=
    smoothPeriodicGluing T hT J hJ_open hsegment η hη_smooth hgerm
  change ContDiff ℝ ∞ γ at hsm
  change Function.Periodic γ T at hper
  change Set.EqOn γ η (Set.Icc 0 T) at heq
  have hode : ∀ t, HasDerivAt γ (f (γ t)) t := by
    intro t
    obtain ⟨k, δ, hδ, hh⟩ := hlocal t
    have ht := hh t (by simpa using hδ)
    have he : γ =ᶠ[nhds t] (fun u ↦ η (u - (k : ℝ) * T)) := by
      apply Metric.eventually_nhds_iff.mpr
      refine ⟨δ, hδ, fun u hu ↦ ?_⟩
      exact (hh u (by simpa [Real.dist_eq] using hu)).2
    have hd : HasDerivAt (fun u ↦ η (u - (k : ℝ) * T))
        (f (η (t - (k : ℝ) * T))) t := by
      simpa only [Function.comp_def, id_eq, one_smul, f] using
        (hη_ode _ ht.1).scomp t ((hasDerivAt_id t).sub_const ((k : ℝ) * T))
    have hvalue : γ t = η (t - (k : ℝ) * T) := ht.2
    rw [hvalue]
    exact hd.congr_of_eventuallyEq he
  have hγ0 : γ 0 = η 0 := heq ⟨le_rfl, hT.le⟩
  have hreg0 : f (γ 0) ≠ 0 := by simpa only [hγ0] using hregular
  have hnonconst : ∃ s t, γ s ≠ γ t := by
    by_contra hn
    push Not at hn
    have hc : γ = fun _ ↦ γ 0 := funext fun t ↦ hn t 0
    have hd : HasDerivAt γ 0 0 := by
      rw [hc]
      exact hasDerivAt_const _ _
    exact hreg0 ((hode 0).unique hd)
  have himage : γ '' Set.Icc 0 T = Set.range γ := by
    simpa only [zero_add] using hper.image_Icc hT 0
  have hrange : Set.range γ = η '' Set.Icc 0 T := by
    rw [← himage]
    exact heq.image_eq
  -- Periodicity bounds this one trajectory and all its translates in a common ball.
  -- The uniqueness theorem below does not require a globally Lipschitz polynomial field.
  have hcompact : IsCompact (Set.range γ) := by
    rw [← himage]
    exact isCompact_Icc.image hsm.continuous
  obtain ⟨R, hR⟩ := hcompact.isBounded.subset_closedBall (0 : Hilbert16Target.Plane)
  obtain ⟨K, hK⟩ := (polynomialJacobian X).2.2.2.2 0 R
  have hball : ∀ t, γ t ∈ Metric.closedBall (0 : Hilbert16Target.Plane) R :=
    fun t ↦ hR ⟨t, rfl⟩
  have hregular_all : ∀ t, f (γ t) ≠ 0 := by
    intro t ht
    have he : γ = (fun _ : ℝ ↦ γ t) :=
      ODE_solution_unique_univ (v := fun _ z ↦ f z)
        (s := fun _ ↦ Metric.closedBall (0 : Hilbert16Target.Plane) R)
        (t₀ := t) (fun _ ↦ hK) (fun u ↦ ⟨hode u, hball u⟩)
        (fun u ↦ ⟨by simpa only [ht] using hasDerivAt_const u (γ t), hball t⟩) rfl
    apply hreg0
    rw [congrFun he 0]
    exact ht
  refine ⟨γ, rfl, hsm, heq, ⟨hT, hper, hode, hnonconst⟩, hrange,
    hregular_all, ?_⟩
  intro I ι a hI hι ha hstart havoid
  have hstartγ : γ 0 = ι a := hγ0.trans hstart
  have hendγ : γ T = ι a := (heq ⟨hT.le, le_rfl⟩).trans (hclosed.trans hstart)
  have havoidγ : ∀ t ∈ Set.Ioo 0 T, γ t ∉ ι '' I := by
    intro t ht
    rw [heq ⟨ht.1.le, ht.2.le⟩]
    exact havoid t ht
  have hno : ∀ s ∈ Set.Ico 0 T, ∀ t ∈ Set.Ico 0 T, s < t → γ s ≠ γ t := by
    intro s hs t ht hst heqst
    have hds : ∀ u, HasDerivAt (fun v ↦ γ (v + s)) (f (γ (u + s))) u := by
      intro u
      simpa only [Function.comp_def, id_eq, one_smul] using
        (hode (u + s)).scomp u ((hasDerivAt_id u).add_const s)
    have hdt : ∀ u, HasDerivAt (fun v ↦ γ (v + t)) (f (γ (u + t))) u := by
      intro u
      simpa only [Function.comp_def, id_eq, one_smul] using
        (hode (u + t)).scomp u ((hasDerivAt_id u).add_const t)
    have he : (fun u ↦ γ (u + s)) = (fun u ↦ γ (u + t)) :=
      ODE_solution_unique_univ (v := fun _ z ↦ f z)
        (s := fun _ ↦ Metric.closedBall (0 : Hilbert16Target.Plane) R)
        (t₀ := 0) (fun _ ↦ hK)
        (fun u ↦ ⟨hds u, hball (u + s)⟩) (fun u ↦ ⟨hdt u, hball (u + t)⟩)
        (by simpa using heqst)
    have hh : γ 0 = γ (t - s) := by
      simpa only [neg_add_cancel, sub_eq_add_neg, add_comm, add_neg_cancel] using congrFun he (-s)
    apply havoidγ (t - s) ⟨by linarith, by linarith [hs.1, ht.2]⟩
    exact ⟨a, ha, hstartγ.symm.trans hh⟩
  have hinj : Set.InjOn γ (Set.Ico 0 T) := by
    intro s hs t ht he
    by_contra hn
    rcases lt_or_gt_of_ne hn with hlt | hlt
    · exact hno s hs t ht hlt he
    · exact hno t ht s hs hlt he.symm
  have hleast : IsLeast {p : ℝ | 0 < p ∧ Function.Periodic γ p} T := by
    refine ⟨⟨hT, hper⟩, ?_⟩
    intro p hp
    by_contra hn
    have hpT : p < T := lt_of_not_ge hn
    apply havoidγ p ⟨hp.1, hpT⟩
    refine ⟨a, ha, ?_⟩
    exact hstartγ.symm.trans (by simpa using (hp.2 0).symm)
  have hsection := (closedReturnImages I ι hι (fun _ : Fin 1 ↦ a)
    (fun _ _ _ ↦ Subsingleton.elim _ _) (fun _ ↦ ha)
    (fun _ ↦ T) (fun _ ↦ hT) (fun _ ↦ γ)
    (fun _ ↦ hstartγ) (fun _ ↦ hendγ) (fun _ ↦ havoidγ)).1 0
  refine ⟨hinj, hleast, ?_⟩
  simpa only [himage] using hsection

end Hilbert16
