/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# Smooth intersections of parameterized curves with moving sections

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.4, proof of
Lemma 2.3, lines 265–267; `coord/PROOF_ROUTE.md`, Section 2, item 4.
DAG node: `G09A5_TransverseSeparatrixSections`.

This module states the local implicit-intersection step used after the invariant branches
have been constructed. It uses raw curves and section defining functions, so it does not
depend on the saddle-chart theorem that consumes it. The plane is `ℝ × ℝ` and the parameter
space may be any real Banach space. A finite index type includes a single curve (`Unit`)
and the empty family. Each curve retains its own scalar interval.

The elementary flow-transversality clause and the finite-family intersection clause below
are the two parts of the same DAG node. No new stable-manifold or flow existence is asserted.
-/

@[expose] public section

open Set
open scoped ContDiff

namespace Hilbert16

/-- Flow transversality implies curve transversality when the field is a scalar multiple
of the curve tangent.

Source: §2.4, lines 265–267, and step 5 of `G09A5_TransverseSeparatrixSections`.
For the stable chart branch `γ(a)=H(a,0)`, conjugacy supplies the multiplier
`c=a*(-μ+f(a,0))`; for the unstable branch `γ(a)=H(0,a)` it supplies
`c=a*(λ+g(0,a))`. The caller supplies this identity, without importing the saddle-chart
construction here. At an equilibrium the flow transversality premise is impossible.

Proof: if the defining function's derivative killed the curve tangent, its linearity
would make it kill every scalar multiple, in particular the field vector `v`. This
contradicts flow transversality. No division by `c` or additional nonzero premise is needed.
-/
theorem curve_transverse_of_flow_transverse
    (γ : ℝ → ℝ × ℝ) (σ : (ℝ × ℝ) → ℝ) (a c : ℝ) (v : ℝ × ℝ)
    (hfactor : v = c • deriv γ a)
    (hflow : fderiv ℝ σ (γ a) v ≠ 0) :
    fderiv ℝ σ (γ a) (deriv γ a) ≠ 0 := by
  intro hzero
  apply hflow
  rw [hfactor, map_smul, hzero, smul_zero]

/-- Finitely many transverse curve/section intersections have unique smooth scalar roots
and smooth physical intersection points on one common open parameter neighborhood.

Source: §2.4, lines 265–267, supplemented by `coord/PROOF_ROUTE.md`, Section 2, item 4;
the six-step proof in `G09A5_TransverseSeparatrixSections` expands the omitted local argument.

The curve domains `D i` and the defining-function domains `W i` are arbitrary open sets.
The conclusion keeps the entire selected product patch inside both relevant domains,
not only the graph of the root. Equality with the root characterizes every section zero
in that patch. The values of the total function `a i` outside `V` are unconstrained.
Smoothness is `ContDiffOn` on this actual open set, not merely `ContDiffAt` at `p₀`.
The nonzero scalar derivative implies immersion locally, so a separate immersion premise
is redundant. For ordinary flow transversality, first use
`curve_transverse_of_flow_transverse` with the supplied branch tangency identity.

Proof:

1. For a fixed index i, set F(p,b)=σ_i(p,γ_i(p,b)). Continuity of the graph map gives
an open neighborhood O of (p₀,a₀ i) lying in D i and mapping into W i. F is smooth
there. The chain rule in the scalar direction, holding p fixed, identifies
DF(p,b)[(0,1)] with D_z σ_i(p,γ_i(p,b))[deriv (γ_i p) b]. At the basepoint this
number is nonzero. Continuity of DF allows O to be shrunk so it stays nonzero on O.
The partial map h↦DF(p,b)[(0,h)] is multiplication by this number and has inverse
division by it, supplying the exact `IsInvertible` hypothesis of the Mathlib IFT.

2. Apply `ContDiffAt.implicitFunction` at the basepoint, using order infinity.
`implicitFunction_apply_self` gives its value a₀ i; `contDiffAt_implicitFunction`
gives continuity at p₀. `eventually_apply_eq_iff_implicitFunction` gives a joint
neighborhood on which F(p,b)=F(p₀,a₀ i)=0 iff the implicit function equals b.
Extract an open product V_i × J_i inside this neighborhood and O, with J_i a
symmetric interval of positive radius about a₀ i. Restrict V_i inside U and use
basepoint continuity to keep the implicit function in J_i. Substitution yields
the root equation, and the equivalence gives uniqueness among all roots in J_i.

3. For each p in this fixed V_i, reapply the same three IFT results at (p,a_i(p)).
The new local function ψ has ψ(p)=a_i(p), is smooth at p, and solves F=0 locally.
Its continuity at p keeps its graph in V_i × J_i and in its own equation neighborhood.
The already established uniqueness on V_i × J_i therefore identifies ψ with a_i
near p. Transfer `ContDiffAt` by this eventual equality. Since this holds at every
p in the open V_i, a_i is smooth on V_i. One cannot infer such a common C-infinity
neighborhood just from `ContDiffAt` infinity at the original point, and this argument
does not assume a_i is continuous at the other points before proving it.

4. Compose p↦(p,a_i(p)) with γ_i to obtain smooth physical hits. The fixed-product
equivalence also proves uniqueness among arbitrary root functions with values in J_i,
without a smoothness assumption on those functions. It says nothing about distant roots.

5. The preceding theorem proves the flow-to-curve transversality implication by
linearity. For the source stable and unstable axes its factorization premise is exactly
the supplied saddle-chart conjugacy; it is not an additional existence assumption.

6. Choose these data for each index and intersect the finitely many open V_i, also
retaining U. Restrict the root functions to this common open V. All interval, domain,
smoothness and uniqueness conclusions persist. For an empty index type use V=U.
The zero-dimensional parameter space, moving sections and either sign of the nonzero
axis coordinate cause no change. A tangency is excluded: the scalar equation b²-p
at (0,0), for example, need not have either existence or uniqueness on a parameter
neighborhood. No global completeness of the vector field is used.
-/
theorem transverseSeparatrixSections
    {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [CompleteSpace Q]
    {ι : Type*} [Finite ι]
    (U : Set Q) (p₀ : Q) (hU : IsOpen U) (hp₀ : p₀ ∈ U)
    (γ : ι → Q → ℝ → ℝ × ℝ) (σ : ι → Q → (ℝ × ℝ) → ℝ)
    (a₀ : ι → ℝ) (D : ι → Set (Q × ℝ)) (W : ι → Set (Q × (ℝ × ℝ)))
    (hD : ∀ i, IsOpen (D i)) (hW : ∀ i, IsOpen (W i))
    (hγ : ∀ i, ContDiffOn ℝ ∞ (fun z : Q × ℝ ↦ γ i z.1 z.2) (D i))
    (hσ : ∀ i, ContDiffOn ℝ ∞ (fun z : Q × (ℝ × ℝ) ↦ σ i z.1 z.2) (W i))
    (hbaseD : ∀ i, (p₀, a₀ i) ∈ D i)
    (hbaseW : ∀ i, (p₀, γ i p₀ (a₀ i)) ∈ W i)
    (hzero : ∀ i, σ i p₀ (γ i p₀ (a₀ i)) = 0)
    (htransverse : ∀ i,
      fderiv ℝ (σ i p₀) (γ i p₀ (a₀ i)) (deriv (γ i p₀) (a₀ i)) ≠ 0) :
    ∃ (V : Set Q) (ε : ι → ℝ) (a : ι → Q → ℝ),
      IsOpen V ∧ p₀ ∈ V ∧ V ⊆ U ∧
      ∀ i, 0 < ε i ∧ a i p₀ = a₀ i ∧
        ContDiffOn ℝ ∞ (a i) V ∧
        ContDiffOn ℝ ∞ (fun p ↦ γ i p (a i p)) V ∧
        (∀ p ∈ V, a i p ∈ Ioo (a₀ i - ε i) (a₀ i + ε i)) ∧
        (∀ p ∈ V, ∀ b ∈ Ioo (a₀ i - ε i) (a₀ i + ε i),
          (p, b) ∈ D i ∧ (p, γ i p b) ∈ W i ∧
          (σ i p (γ i p b) = 0 ↔ b = a i p)) := by
  classical
  have hone : ∀ i, ∃ (V : Set Q) (ε : ℝ) (a : Q → ℝ),
      IsOpen V ∧ p₀ ∈ V ∧ V ⊆ U ∧ 0 < ε ∧ a p₀ = a₀ i ∧
      ContDiffOn ℝ ∞ a V ∧ ContDiffOn ℝ ∞ (fun p ↦ γ i p (a p)) V ∧
      (∀ p ∈ V, a p ∈ Ioo (a₀ i - ε) (a₀ i + ε)) ∧
      (∀ p ∈ V, ∀ b ∈ Ioo (a₀ i - ε) (a₀ i + ε),
        (p, b) ∈ D i ∧ (p, γ i p b) ∈ W i ∧
        (σ i p (γ i p b) = 0 ↔ b = a p)) := by
    intro i
    let G : Q × ℝ → Q × (ℝ × ℝ) := fun z ↦ (z.1, γ i z.1 z.2)
    let O : Set (Q × ℝ) := D i ∩ G ⁻¹' W i
    let F : Q × ℝ → ℝ := fun z ↦ σ i z.1 (γ i z.1 z.2)
    have hG : ContDiffOn ℝ ∞ G (D i) := contDiffOn_fst.prodMk (hγ i)
    have hO : IsOpen O := hG.continuousOn.isOpen_inter_preimage (hD i) (hW i)
    have huO : (p₀, a₀ i) ∈ O := ⟨hbaseD i, hbaseW i⟩
    have hF : ContDiffOn ℝ ∞ F O :=
      (hσ i).comp (hG.mono inter_subset_left) (fun _ hz ↦ hz.2)
    let c : Q × ℝ → ℝ := fun z ↦ fderiv ℝ F z (0, 1)
    have hc : ContinuousOn c O :=
      (hF.continuousOn_fderiv_of_isOpen hO (by simp)).clm_apply continuousOn_const
    have hF₀ := hF.contDiffAt (hO.mem_nhds huO)
    have hγ₀ : ContDiffAt ℝ ∞ (γ i p₀) (a₀ i) :=
      ((hγ i).contDiffAt ((hD i).mem_nhds (hbaseD i))).comp (a₀ i)
        (contDiffAt_const.prodMk contDiffAt_id)
    have hσ₀ : ContDiffAt ℝ ∞ (σ i p₀) (γ i p₀ (a₀ i)) :=
      ((hσ i).contDiffAt ((hW i).mem_nhds (hbaseW i))).comp _
        (contDiffAt_const.prodMk contDiffAt_id)
    have hc₀ : c (p₀, a₀ i) ≠ 0 := by
      have hd₁ := ((hF₀.differentiableAt (by simp)).hasFDerivAt.comp (a₀ i)
        (hasFDerivAt_prodMk_right p₀ (a₀ i))).hasDerivAt
      have hd₂ := (hσ₀.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt (a₀ i)
        (hγ₀.differentiableAt (by simp)).hasDerivAt
      have heq := hd₁.unique hd₂
      change c (p₀, a₀ i) = _ at heq
      rw [heq]
      exact htransverse i
    have hinv (z : Q × ℝ) (hz : c z ≠ 0) :
        (fderiv ℝ F z ∘L ContinuousLinearMap.inr ℝ Q ℝ).IsInvertible := by
      refine ⟨ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 (c z) hz), ?_⟩
      apply ContinuousLinearMap.ext
      intro x
      change x * c z = fderiv ℝ F z (0, x)
      have hx : ((0 : Q), x) = x • ((0 : Q), (1 : ℝ)) := by simp
      rw [hx, map_smul]
      rfl
    let T : Set (Q × ℝ) := O ∩ c ⁻¹' {0}ᶜ
    have hT : IsOpen T := hc.isOpen_inter_preimage hO isClosed_singleton.isOpen_compl
    have huT : (p₀, a₀ i) ∈ T := ⟨huO, hc₀⟩
    let φ := hF₀.implicitFunction (by simp) (hinv _ hc₀)
    have hφ₀ : φ p₀ = a₀ i := hF₀.implicitFunction_apply_self (by simp) (hinv _ hc₀)
    have hφsmooth : ContDiffAt ℝ ∞ φ p₀ := hF₀.contDiffAt_implicitFunction (by simp) (hinv _ hc₀)
    have heq := hF₀.eventually_apply_eq_iff_implicitFunction (by simp) (hinv _ hc₀)
    have hgood : {z | z ∈ T ∧ (F z = 0 ↔ φ z.1 = z.2)} ∈ nhds (p₀, a₀ i) := by
      filter_upwards [hT.mem_nhds huT, heq] with z hz he
      exact ⟨hz, by simpa only [F, hzero i] using he⟩
    obtain ⟨V₀, K, hV₀, hpV₀, hK, haK, hprod⟩ := mem_nhds_prod_iff'.mp hgood
    obtain ⟨ε, hε, hεK⟩ := Metric.mem_nhds_iff.mp (hK.mem_nhds haK)
    rw [Real.ball_eq_Ioo] at hεK
    let J := Ioo (a₀ i - ε) (a₀ i + ε)
    have haJ : a₀ i ∈ J := ⟨sub_lt_self _ hε, lt_add_of_pos_right _ hε⟩
    have hφJ : φ ⁻¹' J ∈ nhds p₀ :=
      hφsmooth.continuousAt.preimage_mem_nhds (by simpa only [hφ₀] using
        (isOpen_Ioo.mem_nhds haJ))
    obtain ⟨V, hVsub, hV, hpV⟩ := mem_nhds_iff.mp
      (Filter.inter_mem (Filter.inter_mem (hV₀.mem_nhds hpV₀) (hU.mem_nhds hp₀)) hφJ)
    have hmem (p : Q) (hp : p ∈ V) : φ p ∈ J := (hVsub hp).2
    have hpatch (p : Q) (hp : p ∈ V) (b : ℝ) (hb : b ∈ J) :
        (p, b) ∈ T ∧ (F (p, b) = 0 ↔ φ p = b) :=
      hprod ⟨(hVsub hp).1.1, hεK hb⟩
    have hroot (p : Q) (hp : p ∈ V) : F (p, φ p) = 0 :=
      (hpatch p hp _ (hmem p hp)).2.mpr rfl
    have hφ : ContDiffOn ℝ ∞ φ V := hV.contDiffOn_iff.mpr fun p hp ↦ by
      have hup := (hpatch p hp _ (hmem p hp)).1
      have hs := hF.contDiffAt (hO.mem_nhds hup.1)
      have hi := hinv (p, φ p) hup.2
      let ψ := hs.implicitFunction (by simp) hi
      have hψ₀ : ψ p = φ p := hs.implicitFunction_apply_self (by simp) hi
      have hψ : ContDiffAt ℝ ∞ ψ p := hs.contDiffAt_implicitFunction (by simp) hi
      have ht : Filter.Tendsto (fun q ↦ (q, ψ q)) (nhds p) (nhds (p, φ p)) := by
        simpa only [ContinuousAt, id_eq, hψ₀] using
          (continuousAt_id.prodMk hψ.continuousAt)
      have hψeq := ht.eventually
        (hs.eventually_apply_eq_iff_implicitFunction (by simp) hi)
      have hψmem : ∀ᶠ q in nhds p, ψ q ∈ J :=
        hψ.continuousAt.preimage_mem_nhds (by simpa only [hψ₀] using
          (isOpen_Ioo.mem_nhds (hmem p hp)))
      apply hψ.congr_of_eventuallyEq
      filter_upwards [hV.mem_nhds hp, hψmem, hψeq] with q hq hqJ he
      exact (hpatch q hq _ hqJ).2.mp (by
        rw [← hroot p hp]
        exact he.mpr rfl)
    refine ⟨V, ε, φ, hV, hpV, (fun p hp ↦ (hVsub hp).1.2), hε, hφ₀, hφ, ?_,
      hmem, ?_⟩
    · exact (hγ i).comp (contDiffOn_id.prodMk hφ)
        (fun p hp ↦ (hpatch p hp _ (hmem p hp)).1.1.1)
    · intro p hp b hb
      obtain ⟨ht, he⟩ := hpatch p hp b hb
      exact ⟨ht.1.1, ht.1.2, he.trans eq_comm⟩
  choose V ε a hV hpV hVU hε ha₀ ha hγa hmem hpatch using hone
  refine ⟨U ∩ ⋂ i, V i, ε, a, hU.inter (isOpen_iInter_of_finite hV),
    ⟨hp₀, mem_iInter.mpr hpV⟩, inter_subset_left, ?_⟩
  intro i
  have hsub : U ∩ ⋂ j, V j ⊆ V i := fun p hp ↦ mem_iInter.mp hp.2 i
  exact ⟨hε i, ha₀ i, (ha i).mono hsub, (hγa i).mono hsub,
    (fun p hp ↦ hmem i p (hsub hp)), (fun p hp ↦ hpatch i p (hsub hp))⟩

end Hilbert16
