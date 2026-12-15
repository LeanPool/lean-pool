/-
Copyright (c) 2026 Lucas Wiman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lucas Wiman
-/
module

public import LeanPool.TopologyByExample.Theorems.Morita.Balogh.Lemma32

/-!
# Balogh's spaces: homogeneity of the chosen column (Proposition 4.1, Main Lemma 4.2)

This file completes the non-refinement argument of §§3–4 of Z. Balogh, *Nonshrinking open covers
and K. Morita's duality conjectures*, Topology Appl. 115 (2001) 333–341. Suppose that closed sets
`Z γ ⊆ W_{μ_γ}` (`γ < κ`) cover the space, and that `ξs γ` is the stage serving the binary open
cover `(W_{μ_γ}, X \ Z γ)`. Given a system of complete neighbourhoods with properties (N-1) and
(N-2), choose the closure sets of `Balogh.Models` and the control triple of Proposition 3.1, and
a column `β` above all columns of `N` at which this triple is listed.

* `homog_of_R` (**Main Lemma 4.2**): `β` is homogeneous (the whole column lies in one piece) at
  every stage of `R`. The proof is the paper's: at the least stage `θ` of `R` where homogeneity
  fails, the column has no side containing it, so some initial segment `{β} × [0, μ]` lies in no
  member of the cover at `θ`; (N-2) and Lemma 3.2 give a point `x` of `A` at height `μ` whose
  complete neighbourhood uses `θ`, and an induction over the stages below `θ` (Cases 1.1, 1.2,
  2.1 and 2.2 of the paper, using Subcases 1.1.a, 1.2.a and 2.1 of the construction) shows that
  the segment lies in the truncated neighbourhood of `x` at `θ`, hence in a member of the cover
  at `θ`, a contradiction.
* `mainLemma` (**Proposition 4.1** and the conclusion): `β` is not homogeneous at the stage
  serving a cover `(W_{μ_γ}, X \ Z γ)` with `Z γ` meeting the column `β`, so the sets `Z γ`
  cannot cover the space.

Elementary submodels are replaced by explicit closure sets (our device; see `Balogh.Models`).
Nothing here is claimed as new.

## References

* Z. Balogh, Nonshrinking open covers and K. Morita's duality conjectures, Topology Appl. 115
  (2001) 333–341, Proposition 4.1 and Lemma 4.2.

This file was written by Claude (Anthropic's AI model) working under the direction of
Lucas Wiman (lucaswiman).
-/

@[expose] public section

noncomputable section

open Set Topology
open scoped Cardinal

namespace TopologyByExample.Morita.Balogh

namespace MainArg

variable {κ : Cardinal.{0}} {ξs : Kap κ → Stage κ} {S : NbhdSystem κ ξs}

/-- The column `β` is homogeneous at the stage `ξ`: all its points have the same side. -/
def Homog (β : Col κ) (ξ : Stage κ) : Prop := ∃ i, ∀ μ, sideAt ξ (β, μ) = i

variable (Mo : Models S)

/-- Points of the column `β` lie in a truncated neighbourhood of `x` once they have the side of
`x` at the stages of `t¹` below `ξ`, lie in the sets of `t²`, and avoid the removed points. -/
theorem mem_nbhd_trunc {γ : Kap κ} {x : Pt κ} {β : Col κ} {ξ : Stage κ} {ν : Omega1}
    (h1 : ∀ η ∈ (S.d γ x).t1, η < ξ → sideAt η (β, ν) = sideAt η x)
    (h2 : ∀ q ∈ (S.d γ x).t2, (β, ν) ∈ reqGset q.1 q.2) (hν : ν ≤ x.2)
    (hK : (β, ν) ∉ (S.d γ x).K) : (β, ν) ∈ nbhd x ((S.d γ x).trunc ξ) := by
  refine ⟨fun η hη ↦ ?_, fun q hq ↦ ?_, hν, hK⟩
  · obtain ⟨hη, hlt⟩ := Finset.mem_filter.1 hη
    exact h1 η hη hlt
  · exact h2 q (Finset.mem_filter.1 hq).1

/-- **Main Lemma 4.2** (Balogh): if the control triple of Proposition 3.1 is listed at a column
`β` above all columns of `N`, then `β` is homogeneous at every stage of `R`. -/
theorem homog_of_R (hκ : ℵ₁ ≤ κ) {β : Col κ} (hβ : ctrl κ β = ctrlT Mo hκ)
    (hlt : ∀ α ∈ Mo.NC, α < β) : ∀ θ ∈ R Mo, Homog β θ := by
  have hβNC : β ∉ Mo.NC := fun h ↦ lt_irrefl _ (hlt β h)
  have hvalid : (ctrl κ β).Valid := hβ ▸ valid_ctrlT Mo hκ
  have hA0 : (ctrl κ β).A0 = Mo.NC := by rw [hβ]; rfl
  have hDe : (ctrl κ β).D = Dset Mo := by rw [hβ]; rfl
  have hu : (ctrl κ β).u = uFun Mo hκ := by rw [hβ]; rfl
  intro θ
  induction θ using WellFoundedLT.induction with
  | ind θ ihθ =>
  intro hθR
  by_contra hnot
  obtain ⟨c, hc, hcov, -⟩ := (served_iff θ).1 (served_of_R Mo hθR)
  have hD : traceCover (ctrl κ β).A0 c ∈ (ctrl κ β).D := by
    rw [hA0, hDe]
    exact ⟨θ, hθR, by
      change traceCover Mo.NC (reqCover θ) = _
      rw [reqCover_of_req hc]⟩
  -- no member of the cover at `θ` contains the column
  have hno : ∀ b, ∃ ν, (β, ν) ∉ coverPart c b := by
    by_contra h
    obtain ⟨b, hb⟩ := not_forall.1 h
    have hb' : ∀ μ, (β, μ) ∈ coverPart c b := fun μ ↦ by
      by_contra h'
      exact hb ⟨μ, h'⟩
    obtain ⟨i, hi⟩ := side_const_of_mem_D hD ⟨b, hb'⟩
    exact hnot ⟨i, fun μ ↦ by rw [sideAt_of_req hc]; exact hi μ⟩
  set μ := max (hno false).choose (hno true).choose
  have hnotsub : ∀ b, ¬ Iic μ ⊆ sec (coverPart c b) β := by
    intro b hb
    cases b
    · exact (hno false).choose_spec (hb (mem_Iic.2 (le_max_left _ _)))
    · exact (hno true).choose_spec (hb (mem_Iic.2 (le_max_right _ _)))
  -- `θ` is used at some point of the column `β` at height `μ`
  obtain ⟨hθM, x', hx'A, γ', hγ'⟩ := hθR
  obtain ⟨γ, hγ⟩ := S.n2 β hvalid (fun α h ↦ hlt α (hA0 ▸ h)) x'
    (by rw [hA0]; exact hx'A.1) γ' θ hγ' μ
  obtain ⟨x, hx2, hx1, ha, hb, hc2, hd⟩ := lemma32 Mo hκ hβNC γ μ
  have hθx : θ ∈ (S.d γ x).t1 := ha θ hγ hθM
  have hxA : x ∈ cyl Mo.NC := ⟨hx1, mem_univ _⟩
  -- the removed points lie over columns of `N`
  have hK : ∀ ν, (β, ν) ∉ (S.d γ x).K := by
    intro ν hν
    have := Mo.no1K x.1 hx1 γ x.2 (β, ν) (by rwa [Prod.mk.eta])
    exact hβNC this
  -- Cases 2.1 and 2.2
  have hQ : ∀ q ∈ (S.d γ x).t2, ∀ ν, (β, ν) ∈ reqGset q.1 q.2 := by
    intro q hq ν
    obtain ⟨Y, hY, -⟩ := (S.valid γ x).t2_mem q hq
    rw [reqGset_of_req hY]
    refine ⟨?_, mem_univ _⟩
    by_cases hM : q.1 ∈ Mo.MI
    · -- Case 2.1
      obtain ⟨Y', hY', hmem⟩ := (S.valid γ (β, μ)).t2_mem q (hc2 q hq hM)
      rw [hY] at hY'
      cases hY'
      exact hmem.1
    · -- Case 2.2
      have hit : Sum.inr (Y ∩ (ctrl κ β).A0, q.2) ∈ (ctrl κ β).u x := by
        rw [hA0, hu, hd]
        exact mem_items_t2 hq hM hY
      exact mem_gdelta_of_mem_u hvalid hit
  -- Cases 1.1 and 1.2, by induction on the stages below `θ`
  have hP : ∀ ξ, ξ < θ → ξ ∈ (S.d γ x).t1 → ∀ ν ≤ μ, sideAt ξ (β, ν) = sideAt ξ x := by
    intro ξ
    induction ξ using WellFoundedLT.induction with
    | ind ξ ihξ =>
    intro hξθ hξt ν hν
    by_cases hM : ξ ∈ Mo.MI
    · -- Case 1.1
      obtain ⟨i, hi⟩ := ihθ ξ hξθ ⟨hM, x, hxA, γ, hξt⟩
      rw [hi ν, hb ξ hξt hM, hi μ]
    · -- Case 1.2
      obtain ⟨c', hc', hcov', -⟩ := (served_iff ξ).1 ((S.valid γ x).t1_served ξ hξt)
      have hit : Sum.inl (traceCover (ctrl κ β).A0 c') ∈ (ctrl κ β).u x := by
        rw [hA0, hu, hd]
        exact mem_items_t1 hξt hM hc'
      have hker : Sum.inr (traceCover (ctrl κ β).A0 c') ∈ (ctrl κ β).u0 x := ⟨_, hit, rfl⟩
      have hnD : traceCover (ctrl κ β).A0 c' ∉ (ctrl κ β).D := fun h ↦
        disjoint_left.1 (hvalid.u0_disjoint_D x) hker ⟨_, h, rfl⟩
      have huniq : ∀ y, Sum.inl (traceCover (ctrl κ β).A0 c') ∈ (ctrl κ β).u y → y = x := by
        intro y hy
        by_contra hne
        exact disjoint_left.1 (hvalid.u0_disjoint y x hne) ⟨_, hy, rfl⟩ hker
      have hsub : Iic x.2 ⊆ sec (coverPart c' (side c' x)) β := by
        intro ν' hν'
        have hmem : (β, ν') ∈ nbhd x ((S.d γ x).trunc ξ) :=
          mem_nbhd_trunc (fun η hη hηξ ↦ ihξ η hηξ (hηξ.trans hξθ) hη ν' (hx2 ▸ hν'))
            (fun q hq ↦ hQ q hq ν') hν' (hK ν')
        have := S.complete γ x ξ hξt hmem
        rwa [reqPart_of_req hc', sideAt_of_req hc'] at this
      rw [sideAt_of_req hc', sideAt_of_req hc']
      exact side_ext hnD hit huniq (hlt x.1 hx1) hsub ν (hx2 ▸ hν)
  -- Claim (*) and the contradiction
  apply hnotsub (sideAt θ x)
  intro ν hν
  have hmem : (β, ν) ∈ nbhd x ((S.d γ x).trunc θ) :=
    mem_nbhd_trunc (fun η hη hηθ ↦ hP η hηθ hη ν hν) (fun q hq ↦ hQ q hq ν) (hx2 ▸ hν) (hK ν)
  have := S.complete γ x θ hθx hmem
  rw [reqPart_of_req hc] at this
  exact this

end MainArg

open MainArg

variable {κ : Cardinal.{0}}

/-- **Balogh's non-refinement argument** (Proposition 4.1 with Main Lemma 4.2): if `ξs γ` serves
the binary open cover `(W_{μ_γ}, X \ Z γ)` for every `γ < κ`, and a system of complete
neighbourhoods with (N-1) and (N-2) exists for these stages, then the sets `Z γ` do not cover
the space. -/
theorem mainLemma (hκ : ℵ₁ ≤ κ) :
    ∀ (ξs : Kap κ → Stage κ), (∀ γ, Served (ξs γ)) → NbhdSystem κ ξs →
      ∀ (Z : Kap κ → Set (Pt κ)) (μs : Kap κ → Omega1),
        (∀ γ, IsClosed[baloghTop κ] (Z γ)) → (∀ γ, Z γ ⊆ Wset (μs γ)) →
        (∀ γ, req κ (ξs γ) = .inr (Wset (μs γ), (Z γ)ᶜ)) → ⋃ γ, Z γ ≠ univ := by
  intro ξs hser S Z μs _ _ hreq hcov
  have hκ0 : ℵ₀ ≤ κ := aleph0_le_of_aleph_one_le hκ
  obtain ⟨Mo⟩ := exists_models S hκ
  obtain ⟨a, ha⟩ := exists_col_above_set hκ0 Mo.card_NC.le
  obtain ⟨β, haβ, hβ⟩ := ctrl_recurrent hκ a (ctrlT Mo hκ) (valid_ctrlT Mo hκ)
  have hlt : ∀ α ∈ Mo.NC, α < β := fun α h ↦ (ha α h).trans haβ
  have hNC : Mo.NC.Nonempty := by
    rw [← Set.nonempty_coe_sort, ← Cardinal.mk_ne_zero_iff, Mo.card_NC]
    exact (Cardinal.aleph0_pos.trans_le hκ0).ne'
  obtain ⟨α₀, hα₀⟩ := hNC
  -- Proposition 4.1: some `Z γ` meets the column `β`
  obtain ⟨μ₀⟩ := (inferInstance : Nonempty Omega1)
  obtain ⟨γ, hγ⟩ := mem_iUnion.1 (hcov.symm ▸ mem_univ (β, μ₀) : (β, μ₀) ∈ ⋃ γ, Z γ)
  have hR : ξs γ ∈ R Mo := ⟨Mo.xi_mem γ, (α₀, μ₀), ⟨hα₀, mem_univ _⟩, γ, S.n1 γ _⟩
  obtain ⟨i, hi⟩ := homog_of_R Mo hκ hβ hlt (ξs γ) hR
  obtain ⟨c, hc, hcov', -⟩ := (served_iff (ξs γ)).1 (hser γ)
  rw [hreq γ] at hc
  cases hc
  cases i
  · have h := piece_subset hcov' false (show (β, μs γ) ∈ piece _ false from by
      rw [piece, mem_ofPred_eq, ← sideAt_of_req (hreq γ)]; exact hi _)
    have h' : (β, μs γ) ∈ Wset (μs γ) := h
    exact lt_irrefl (μs γ) h'
  · have h := piece_subset hcov' true (show (β, μ₀) ∈ piece _ true from by
      rw [piece, mem_ofPred_eq, ← sideAt_of_req (hreq γ)]; exact hi _)
    exact (h : (β, μ₀) ∈ (Z γ)ᶜ) hγ

end TopologyByExample.Morita.Balogh
