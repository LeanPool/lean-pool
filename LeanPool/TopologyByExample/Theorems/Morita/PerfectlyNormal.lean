/-
Copyright (c) 2026 Lucas Wiman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lucas Wiman
-/
module

public import LeanPool.TopologyByExample.Theorems.Morita.Compact

/-!
# A space satisfying the hypothesis of Morita's conjecture M(b) is perfectly normal

Let `X` be a `T₁` space and `A ⊆ X` a closed set that is not a countable intersection of open
sets. We show that `X × BingH (Aᶜ)` is not normal, where `BingH (Aᶜ)` is Bing's Example H over
the label set `X \ A`. Since Bing's Example H is a test space for Morita's conjecture M(b) (it is
normal and `T₁`, and its products with metrizable spaces are normal), every normal `T₁` space
satisfying the hypothesis `MoritaBHyp` of M(b) has all its closed sets `G_δ`, so it is perfectly
normal. The same then holds for its square.

The proof shows that the disjoint closed sets `C = {(p, point p) | p ∉ A}` and
`D = A × {point p | p ∉ A}` cannot be separated. Let `O ⊇ C` be open, and for each label `p`
choose a neighbourhood `G p` of `p` and a spike `spike (point p) (r p) (n p)` with
`G p × spike (point p) (r p) (n p) ⊆ O`. Splitting the labels according to the size `i` of the
finite coordinate set `r p` gives countably many pieces. If no piece had a closure point in `A`,
`A` would be the intersection of the complements of the closures of the pieces, hence `G_δ`; so
some piece `P i` accumulates at a point `x₀ ∈ A`. Take an ultrafilter `u` on the labels that
contains `P i` and the traces of all neighbourhoods of `x₀`. The coordinates `q` with
`q ∈ r p` for `u`-almost all `p` form a root of at most `i` elements; fixing the pattern of
membership of the labels in the members of the root on a set in `u`, and avoiding the remaining
coordinates of a given basic neighbourhood of `(x₀, point p*)`, the intersection property of
Bing's Example H yields a point of `O` in that neighbourhood. Hence `(x₀, point p*) ∈ D` lies in
the closure of `O`.

## Main results

* `TopologyByExample.Morita.not_normalSpace_prod_bingH_of_not_isGδ`: the non-normality theorem.
* `TopologyByExample.Morita.perfectlyNormalSpace_of_moritaB_hyp`.
* `TopologyByExample.Morita.perfectlyNormalSpace_prod_self_of_moritaB_hyp`.

## References

* R. H. Bing, *Metrization of topological spaces*, Canad. J. Math. 3 (1951), Example H.
* K. Chiba's 1985 thesis, read; it proves the non-normality statement for Fréchet spaces by a
  subsequence and Δ-system argument, and attributes the general statement to K. Chiba (1976).
* K. Chiba, T. C. Przymusiński and M. E. Rudin, *Normality of product spaces and Morita's
  conjectures*, Topology Appl. 22 (1986), 19–32, Theorem 2: normality of `X × H(κ)` for a
  Bing-type space `H(κ)` with `κ ≥ |X|` implies perfect paracompactness. Our statement uses
  Example H over the label set `X \ A`, and the proof is our own.

The ultrafilter argument and the general statement in this form are our reconstruction of that
ZFC theorem, not claimed to be new. This file is used in the proof of Morita's conjecture M(b)
(catalogue problem TBE-OP-0042) in `TopologyByExample.OpenProblems.Solutions.Morita.ConjecturesBC`.

This file was written by Claude (Anthropic's AI model) working under the direction of
Lucas Wiman (lucaswiman).
-/

@[expose] public section

noncomputable section

open Set Filter Topology TopologicalSpace

namespace TopologyByExample.Morita

/-- **Bing–Chiba.** If `A` is a closed set of a `T₁` space `X` that is not `G_δ`, then the
product of `X` with Bing's Example H over the label set `X \ A` is not normal. -/
theorem not_normalSpace_prod_bingH_of_not_isGδ {X : Type} [TopologicalSpace X] [T1Space X]
    {A : Set X} (hA : IsClosed A) (hnot : ¬ IsGδ A) : ¬ NormalSpace (X × BingH ↥(Aᶜ)) := by
  classical
  intro hN
  let C : Set (X × BingH ↥(Aᶜ)) := range fun p : ↥(Aᶜ) ↦ ((p : X), BingH.point p)
  let D : Set (X × BingH ↥(Aᶜ)) := A ×ˢ range BingH.point
  have hD : IsClosed D := hA.prod BingH.isClosed_principals
  have hC : IsClosed C := by
    refine isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun ⟨z1, z2⟩ hz ↦ ?_)
    by_cases hzp : z2 ∈ range BingH.point
    · obtain ⟨p, rfl⟩ := hzp
      have hzp : z1 ≠ p := fun he ↦ hz ⟨p, by rw [he]⟩
      refine mem_of_superset (prod_mem_nhds (isOpen_compl_singleton.mem_nhds hzp)
        ((BingH.isOpen_spike p ∅ 0).mem_nhds (mem_union_left _ rfl))) ?_
      rintro w ⟨hw1, hw2⟩ ⟨p', hp'⟩
      rw [← hp'] at hw1 hw2
      rw [BingH.point_mem_spike_iff] at hw2
      exact hw1 (show (p' : X) = p from congrArg Subtype.val (BingH.point_injective hw2))
    · refine mem_of_superset (prod_mem_nhds univ_mem
        ((BingH.isOpen_singleton_of_not_principal hzp).mem_nhds rfl)) ?_
      rintro w ⟨-, hw2⟩ ⟨p', hp'⟩
      rw [← hp'] at hw2
      exact hzp ⟨p', hw2⟩
  have hCD : Disjoint C D := by
    refine disjoint_left.2 ?_
    rintro _ ⟨p, rfl⟩ ⟨hp, -⟩
    exact p.property hp
  obtain ⟨O, V, hO, hV, hCO, hDV, hOV⟩ := normal_separation hC hD hCD
  -- boxes inside `O` around the points of `C`
  have key : ∀ p : ↥(Aᶜ), ∃ G ∈ 𝓝 (p : X), ∃ a : Finset (Set ↥(Aᶜ)) × ℕ,
      G ×ˢ BingH.spike (BingH.point p) a.1 a.2 ⊆ O := by
    intro p
    have hmem : O ∈ 𝓝 ((p : X), BingH.point p) := hO.mem_nhds (hCO ⟨p, rfl⟩)
    obtain ⟨⟨G, a⟩, ⟨hG0, -⟩, hsub⟩ :=
      ((𝓝 (p : X)).basis_sets.prod_nhds (BingH.nhds_point p)).mem_iff.1 hmem
    exact ⟨G, hG0, a, hsub⟩
  choose G hGp a hsub using key
  -- some piece of the partition by the size of the coordinate set accumulates in `A`
  let Pc : ℕ → Set ↥(Aᶜ) := fun i ↦ {p | (a p).1.card = i}
  obtain ⟨i, x₀, hx₀A, hx₀⟩ : ∃ i, ∃ x₀ ∈ A, x₀ ∈ closure (((↑) : ↥(Aᶜ) → X) '' Pc i) := by
    by_contra hcon
    push Not at hcon
    refine hnot ?_
    have he : A = ⋂ i, (closure (((↑) : ↥(Aᶜ) → X) '' Pc i))ᶜ := by
      ext x
      refine ⟨fun hx ↦ mem_iInter.2 fun i ↦ hcon i x hx, fun hx ↦ ?_⟩
      by_contra hxA
      exact mem_iInter.1 hx (a ⟨x, hxA⟩).1.card
        (subset_closure ⟨⟨x, hxA⟩, rfl, rfl⟩)
    rw [he]
    exact IsGδ.iInter_of_isOpen fun i ↦ isClosed_closure.isOpen_compl
  -- an ultrafilter on the piece, finer than the traces of the neighbourhoods of `x₀`
  let F : Filter ↥(Aᶜ) := comap ((↑) : ↥(Aᶜ) → X) (𝓝 x₀) ⊓ 𝓟 (Pc i)
  have hF : F.NeBot := by
    refine inf_principal_neBot_iff.2 fun W hW ↦ ?_
    obtain ⟨t, ht, htW⟩ := mem_comap.1 hW
    obtain ⟨_, hxt, ⟨p, hp, rfl⟩⟩ := mem_closure_iff_nhds.1 hx₀ t ht
    exact ⟨p, htW hxt, hp⟩
  let u : Ultrafilter ↥(Aᶜ) := Ultrafilter.of F
  have huF : (u : Filter ↥(Aᶜ)) ≤ F := Ultrafilter.of_le F
  have hPu : Pc i ∈ u := huF (mem_inf_of_right (mem_principal_self _))
  have hUu : ∀ U ∈ 𝓝 x₀, ((↑) : ↥(Aᶜ) → X) ⁻¹' U ∈ u := fun U hU ↦
    huF (mem_inf_of_left (preimage_mem_comap hU))
  -- the root: coordinates used by `u`-almost all labels
  let R : Set (Set ↥(Aᶜ)) := {q | {p | q ∈ (a p).1} ∈ u}
  have hR : R.Finite := by
    by_contra hinf
    obtain ⟨t, htR, htc⟩ := Set.Infinite.exists_subset_card_eq hinf (i + 1)
    have hmem : (⋂ q ∈ (t : Set (Set ↥(Aᶜ))), {p | q ∈ (a p).1}) ∩ Pc i ∈ u :=
      inter_mem ((biInter_mem t.finite_toSet).2 fun q hq ↦ htR hq) hPu
    obtain ⟨p, hpt, hpi⟩ := Ultrafilter.nonempty_of_mem hmem
    have hsub : t ⊆ (a p).1 := fun q hq ↦ mem_iInter₂.1 hpt q hq
    have := Finset.card_le_card hsub
    change (a p).1.card = i at hpi
    omega
  -- fix the membership pattern of the labels on the root
  let τ : Set ↥(Aᶜ) → Prop := fun q ↦ q ∈ u
  let Pstar : Set ↥(Aᶜ) := ⋂ q ∈ R, {p | p ∈ q ↔ τ q}
  have hPstar : Pstar ∈ u := by
    refine (biInter_mem hR).2 fun q _ ↦ ?_
    by_cases hq : τ q
    · exact mem_of_superset hq fun p hp ↦ iff_of_true hp hq
    · exact mem_of_superset (Ultrafilter.compl_mem_iff_notMem.2 hq)
        fun p hp ↦ iff_of_false hp hq
  obtain ⟨pstar, hpstar⟩ := Ultrafilter.nonempty_of_mem hPstar
  -- `(x₀, point pstar) ∈ D` lies in the closure of `O`
  have hcl : (x₀, BingH.point pstar) ∈ closure O := by
    refine (mem_closure_iff_nhds_basis
      ((𝓝 x₀).basis_sets.prod_nhds (BingH.nhds_point pstar))).2 ?_
    rintro ⟨U, b⟩ ⟨hU, -⟩
    let S : Set ↥(Aᶜ) :=
      Pstar ∩ ((↑) ⁻¹' U ∩ ⋂ q ∈ (b.1 : Set (Set ↥(Aᶜ))), {p | q ∈ R ∨ q ∉ (a p).1})
    have hS : S ∈ u := by
      refine inter_mem hPstar (inter_mem (hUu U hU) ?_)
      refine (biInter_mem b.1.finite_toSet).2 fun q _ ↦ ?_
      by_cases hq : q ∈ R
      · exact mem_of_superset univ_mem fun p _ ↦ Or.inl hq
      · exact mem_of_superset (Ultrafilter.compl_mem_iff_notMem.2 hq) fun p hp ↦ Or.inr hp
    obtain ⟨p, hpP, hpU, hpb⟩ := Ultrafilter.nonempty_of_mem hS
    have hagree : ∀ q ∈ b.1, q ∈ (a p).1 → (pstar ∈ q ↔ p ∈ q) := by
      intro q hq hqp
      have hqR : q ∈ R := (mem_iInter₂.1 hpb q hq).resolve_right (not_not.2 hqp)
      exact (mem_iInter₂.1 hpstar q hqR).trans (mem_iInter₂.1 hpP q hqR).symm
    obtain ⟨z, hz1, hz2⟩ := BingH.tail_inter_tail_nonempty b.2 (a p).2 hagree
    exact ⟨((p : X), z), hsub p ⟨mem_of_mem_nhds (hGp p), Or.inr hz2⟩, hpU, Or.inr hz1⟩
  obtain ⟨w, hwV, hwO⟩ :=
    mem_closure_iff.1 hcl V hV (hDV ⟨hx₀A, mem_range_self pstar⟩)
  exact disjoint_left.1 hOV hwO hwV

/-- **A space satisfying the hypothesis of M(b) is perfectly normal.** Every closed set of a
normal `T₁` space satisfying `MoritaBHyp` is `G_δ`, since its product with Bing's Example H over
the complement is normal. -/
theorem perfectlyNormalSpace_of_moritaB_hyp {X : Type} [TopologicalSpace X] [NormalSpace X]
    [T1Space X] (hX : MoritaBHyp X) : PerfectlyNormalSpace X where
  closed_gdelta := fun A hA ↦ by
    by_contra hnot
    exact not_normalSpace_prod_bingH_of_not_isGδ hA hnot
      (hX (BingH ↥(Aᶜ)) inferInstance inferInstance fun M _ _ ↦
        BingH.normalSpace_prod_metrizable M)

/-- A normal `T₁` space satisfying `MoritaBHyp` is itself a test space, so its square is
normal. -/
theorem normalSpace_prod_self_of_moritaB_hyp {X : Type} [TopologicalSpace X] [NormalSpace X]
    [T1Space X] (hX : MoritaBHyp X) : NormalSpace (X × X) :=
  hX X inferInstance inferInstance fun M _ _ ↦
    hX M inferInstance inferInstance fun _ _ _ ↦ inferInstance

/-- **The square of a space satisfying the hypothesis of M(b) is perfectly normal.** -/
theorem perfectlyNormalSpace_prod_self_of_moritaB_hyp {X : Type} [TopologicalSpace X]
    [NormalSpace X] [T1Space X] (hX : MoritaBHyp X) : PerfectlyNormalSpace (X × X) :=
  have := normalSpace_prod_self_of_moritaB_hyp hX
  perfectlyNormalSpace_of_moritaB_hyp hX.prod_self

end TopologyByExample.Morita
