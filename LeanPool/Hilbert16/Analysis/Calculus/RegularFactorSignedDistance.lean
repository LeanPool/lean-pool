/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import LeanPool.Hilbert16.Proof.Geometry.SignedDistanceSides

/-!
# Regular factors and the sign of distance to a domain

Source: agent expansion of the regular-edge geometry in
`literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §§2.1–2.3, lines 179–250,
and the regular section transitions at lines 269–274; `coord/PROOF_ROUTE.md`,
Section 2, items 1–4. DAG node: `G08_RegularFactorSignedDistance`.

This generic auxiliary statement supplies the local sign identification used by
`G08_SourceSectionNormalProgress`. The source application takes the three defining
polynomials transported to the existing normed plane. Neither Euclidean geometry
nor differentiability of the signed distance is required.

The metric proof dependency `G08_SignedDistanceSides` has no Lean declaration yet.
Its three-case argument is included below, and its DAG dependency is retained.
-/

@[expose] public section

namespace Hilbert16

/-- Near a regular zero of one factor, with the other two factors strictly negative,
the active factor has the same sign as distance to the closed domain minus distance
to its complement.

Source: agent-written detail for the source geometry and regular sections,
`literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §§2.1–2.3, lines 179–250,
and lines 269–274. DAG node: `G08_RegularFactorSignedDistance`.

Proof:
1. Set L = fderiv Real (f a) p. Since L is nonzero, choose u with L u nonzero,
   and set w = -(L u) • u. Then L w = -(L u)^2 < 0. C1 regularity gives continuity
   of z ↦ fderiv Real (f a) z by `ContDiffOn.fderiv_of_isOpen` on the whole space,
   with orders 1 and 0. Evaluating at w and using continuity of the inactive
   factors gives an open neighborhood N of p on which d(f a)(z)(w) < 0 and all
   inactive factors are negative.
2. For any z in N with f a z = 0, consider phi(h) = f a (z + h • w).
   `HasFDerivAt.comp_hasDerivAt` gives phi'(0) = d(f a)(z)(w) < 0.
   `HasDerivAt.tendsto_slope` implies phi(h)/h < 0 for sufficiently small h > 0.
   The points z + h • w remain in N for small h, so all their factors are
   negative. They belong to Omega and tend to z. Thus z belongs to closure Omega,
   but not to Omega itself. Applying this at p proves Omega is nonempty;
   f a p = 0 shows that its complement is nonempty as well.
3. Omega is open, since it is a finite intersection of open negative sublevel
   sets. By continuity of f a, closure Omega is contained in {z | f a z ≤ 0}.
   On N, negative active values give membership in Omega; zero active values
   give membership in closure Omega minus Omega by step 2; positive active
   values give nonmembership in closure Omega.
4. Apply the metric sign characterization `G08_SignedDistanceSides`, whose
   nonemptiness premises were proved in step 2. Explicitly, both closure Omega
   and the complement of Omega are nonempty closed sets. Inside Omega the first
   distance is zero and the second strictly positive. On closure Omega minus
   Omega both distances vanish. Outside closure Omega the first distance is
   strictly positive and the second zero. Because Omega is open, the middle
   case is exactly its frontier. These exhaustive cases and real trichotomy
   give all three sign biconditionals on N.
5. Choose r > 0 with ball p r contained in N, and take R = r/2. Its closed ball,
   including its sphere, lies in N, so all three biconditionals hold there.

The nonzero differential excludes a constant or critical active factor. Strict
negativity of the inactive factors excludes corners. Nonemptiness of the domain
and of its complement is derived, not assumed; this matters because real infDist
to the empty set is zero. No global factor-zero/frontier identification is used.
-/
theorem regularFactorSignedDistance {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Fin 3 → E → ℝ) (hf : ∀ i, ContDiff ℝ 1 (f i)) (a : Fin 3) (p : E)
    (hzero : f a p = 0) (hinactive : ∀ i, i ≠ a → f i p < 0)
    (hregular : fderiv ℝ (f a) p ≠ 0) :
    let Ω : Set E := {z | ∀ i, f i z < 0}
    let b : E → ℝ := fun z ↦ Metric.infDist z (closure Ω) - Metric.infDist z Ωᶜ
    ∃ R : ℝ, 0 < R ∧ ∀ z ∈ Metric.closedBall p R,
      (f a z < 0 ↔ b z < 0) ∧ (f a z = 0 ↔ b z = 0) ∧ (0 < f a z ↔ 0 < b z) := by
  classical
  let Ω : Set E := {z | ∀ i, f i z < 0}
  let b : E → ℝ := fun z ↦ Metric.infDist z (closure Ω) - Metric.infDist z Ωᶜ
  have hΩ : IsOpen Ω := by
    simpa only [Ω, Set.ofPred_forall] using
      isOpen_iInter_of_finite (fun i ↦ isOpen_lt (hf i).continuous continuous_const)
  have hd : Continuous (fderiv ℝ (f a)) := by
    exact continuousOn_univ.mp
      ((hf a).contDiffOn.continuousOn_fderiv_of_isOpen isOpen_univ (by simp))
  let N : Set E := {z | fderiv ℝ (f a) z ≠ 0 ∧ ∀ i, i ≠ a → f i z < 0}
  have hN : IsOpen N := by
    change IsOpen ((fderiv ℝ (f a)) ⁻¹' {L | L ≠ 0} ∩ {z | ∀ i, i ≠ a → f i z < 0})
    refine ((isOpen_ne : IsOpen {L : E →L[ℝ] ℝ | L ≠ 0}).preimage hd).inter ?_
    have hi : ∀ i : Fin 3, IsOpen {z | i ≠ a → f i z < 0} := by
      intro i
      by_cases hia : i = a
      · simp [hia]
      · have hi0 : IsOpen {z : E | f i z < 0} :=
          isOpen_lt (hf i).continuous continuous_const
        convert hi0 using 1
        ext z
        simp [hia]
    have hEq : {z : E | ∀ i, i ≠ a → f i z < 0} =
        ⋂ i : Fin 3, {z : E | i ≠ a → f i z < 0} := by
      ext z
      simp only [Set.mem_iInter, Set.mem_ofPred_eq]
    change IsOpen {z : E | ∀ i, i ≠ a → f i z < 0}
    rw [hEq]
    exact isOpen_iInter_of_finite hi
  have hpN : p ∈ N := ⟨hregular, hinactive⟩
  have hzero_closure : ∀ z ∈ N, f a z = 0 → z ∈ closure Ω := by
    intro z hz hz0
    by_contra hzcl
    -- Fermat gives the same inward-point conclusion as the affine-curve argument.
    have hmin : IsLocalMin (f a) z := by
      change ∀ᶠ y in nhds z, f a z ≤ f a y
      filter_upwards [hN.mem_nhds hz, isClosed_closure.isOpen_compl.mem_nhds hzcl]
        with y hy hycl
      rw [hz0]
      by_contra hyneg
      have hya : f a y < 0 := lt_of_not_ge hyneg
      apply hycl
      apply subset_closure
      change ∀ i, f i y < 0
      intro i
      by_cases hia : i = a
      · simpa only [hia] using hya
      · exact hy.2 i hia
    exact hz.1 hmin.fderiv_eq_zero
  have hne : Ω.Nonempty := Set.Nonempty.of_closure ⟨p, hzero_closure p hpN hzero⟩
  have hpnot : p ∉ Ω := by
    intro hp
    have := hp a
    rw [hzero] at this
    exact lt_irrefl _ this
  have hcomp : (Ωᶜ).Nonempty := ⟨p, hpnot⟩
  have hsign := (signedDistanceSides Ω hΩ hne hcomp).2
  have hclosed : closure Ω ⊆ {z | f a z ≤ 0} := by
    apply closure_minimal
    · intro z hz
      exact (hz a).le
    · exact isClosed_le (hf a).continuous continuous_const
  have hnegative : ∀ z ∈ N, f a z < 0 ↔ z ∈ Ω := by
    intro z hz
    constructor
    · intro hza i
      by_cases hia : i = a
      · simpa only [hia] using hza
      · exact hz.2 i hia
    · intro hzΩ
      exact hzΩ a
  have hboundary : ∀ z ∈ N, f a z = 0 ↔ z ∈ frontier Ω := by
    intro z hz
    rw [hΩ.frontier_eq]
    constructor
    · intro hz0
      refine ⟨hzero_closure z hz hz0, ?_⟩
      intro hzΩ
      have := hzΩ a
      rw [hz0] at this
      exact lt_irrefl _ this
    · rintro ⟨hzcl, hznot⟩
      apply le_antisymm (hclosed hzcl)
      exact le_of_not_gt (fun hlt ↦ hznot ((hnegative z hz).mp hlt))
  have hpositive : ∀ z ∈ N, 0 < f a z ↔ z ∉ closure Ω := by
    intro z hz
    constructor
    · intro hpos hzcl
      exact (not_lt_of_ge (hclosed hzcl)) hpos
    · intro hzcl
      by_contra hpos
      have hle : f a z ≤ 0 := le_of_not_gt hpos
      rcases lt_or_eq_of_le hle with hlt | heq
      · exact hzcl (subset_closure ((hnegative z hz).mp hlt))
      · exact hzcl (hzero_closure z hz heq)
  obtain ⟨R, hR, hRN⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hN.mem_nhds hpN)
  refine ⟨R, hR, ?_⟩
  intro z hz
  have hzN := hRN hz
  exact ⟨(hnegative z hzN).trans (hsign z).1.symm,
    (hboundary z hzN).trans (hsign z).2.1.symm,
    (hpositive z hzN).trans (hsign z).2.2.symm⟩

end Hilbert16
