/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import Mathlib.Data.Set.Card.Arithmetic
public import LeanPool.MandelbrotLocalConnectivity.FlJ
public import LeanPool.MandelbrotLocalConnectivity.FlO

/-!
# The Wave Lemma, part I: the preimage of a tree in the tower

`A ⊆ U 0` is a full continuum that contains the critical values of all `𝐟^t`. Then the preimage
`Pre t` of `A` in `U t` is a full continuum, and `𝐟^t` is a covering off it, of degree at most `2
^ t`.

* `pre_conn`, `pre_full`, `pre_cov`, `ft_two`.
-/

@[expose] public section

open Set Filter Topology Metric Complex Function
open scoped Real ENNReal

namespace MLC.Wy
open MLC.Funnel MLC.Tw MLC.Fl

/-- the preimage of `A` under `𝐟^t` -/
def Pre (U : ℕ → Set ℂ) (fs : ℕ → ℂ → ℂ) (A : Set ℂ) (t : ℕ) : Set ℂ := U t ∩ ft fs 0 t ⁻¹' A

section
variable {p : ℕ} [NeZero p] {U : ℕ → Set ℂ} {C : ℕ → ZMod p → Set ℂ} {fs is : ℕ → ℂ → ℂ} {A : Set ℂ}

lemma pre_succ (T : Tower p U C fs is) (t : ℕ) :
    Pre U fs A (t + 1) = U (t + 1) ∩ fs t ⁻¹' Pre U fs A t :=
  by
  ext z
  have h1 : ft fs 0 (t + 1) z = ft fs 0 t (fs t z) := by rw [ft_succ, zero_add]
  simp only [Pre, mem_inter_iff, mem_preimage, h1]
  exact ⟨fun h => ⟨h.1, T.f_maps t h.1, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩

lemma pre_cpt (T : Tower p U C fs is) (hA : IsCompact A) (hAU : A ⊆ U 0) (t : ℕ) :
    IsCompact (Pre U fs A t) := by have := tw_proper_t T 0 t hA hAU; rwa [zero_add] at this

lemma pre_img (T : Tower p U C fs is) (hAU : A ⊆ U 0) (t : ℕ) : ft fs 0 t '' Pre U fs A t = A := by
  have h := tw_onto_t T 0 t
  rw [zero_add] at h
  refine Subset.antisymm (by rintro _ ⟨z, hz, rfl⟩; exact hz.2) fun w hw => ?_
  obtain ⟨z, hz, rfl⟩ := h ▸ hAU hw
  exact ⟨z, ⟨hz, hw⟩, rfl⟩

lemma pre_conn (T : Tower p U C fs is) (hA : IsCompact A) (hAc : IsPreconnected A)
    (hAU : A ⊆ U 0) (hcr : ∀ t, ∃ x ∈ U (t + 1), deriv (fs t) x = 0)
    (hcv : ∀ t, ∀ x ∈ U (t + 1), deriv (fs t) x = 0 → ft fs 0 (t + 1) x ∈ A) (t : ℕ) :
    IsPreconnected (Pre U fs A t) := by
  induction t with
  | zero => rwa [show Pre U fs A 0 = A from inter_eq_right.2 hAU]
  | succ t ih =>
    obtain ⟨x, hx, hd⟩ := hcr t
    have h1 :=
      conn_pre (F := fs t) (V := U (t + 1)) (A := Pre U fs A (t + 1)) (B := Pre U fs A t)
        (O := U (t + 1)) (T.opn _) (tw_open T t) (T.f_holo t).continuousOn
        (pre_cpt T hA hAU _) inter_subset_left (T.opn _) inter_subset_left
        (by rw [pre_succ T]) Subset.rfl (pre_cpt T hA hAU t).isClosed ih
        ⟨fs t x, ⟨T.f_maps t hx, by have := hcv t x hx hd; rwa [ft_succ, zero_add] at this⟩,
          fun z hz z' hz' h h' =>
          (crit_only T hx hd z hz.1 h).trans (crit_only T hx hd z' hz'.1 h').symm⟩
    rwa [inter_eq_left.2 (by rw [pre_succ T]; exact inter_subset_right)] at h1

/-- the preimage is full: a map of a hole would cover the complement of `A` -/
lemma pre_full (T : Tower p U C fs is) (hA : IsCompact A)
    (hAf : IsPreconnected Aᶜ) (hAU : A ⊆ U 0) (t : ℕ) :
    IsPreconnected (Pre U fs A t)ᶜ :=
  by
  have hK := pre_cpt T hA hAU t
  have hKU : Pre U fs A t ⊆ U t := inter_subset_left
  refine PlaneArcs.conn_of_unbounded hK fun x hx hb => hx ?_
  set Ω := connectedComponentIn (Pre U fs A t)ᶜ x
  have hxΩ : x ∈ Ω := mem_connectedComponentIn hx
  have hΩU : Ω ⊆ U t := unif_hull (T.holes t).unif hK hKU hb
  have hΩo : IsOpen Ω := hK.isClosed.isOpen_compl.connectedComponentIn
  have hfr : frontier Ω ⊆ Pre U fs A t := frontier_comp_subset hK.isClosed x
  have hcl : closure Ω ⊆ Ω ∪ Pre U fs A t := by
    rw [closure_eq_self_union_frontier]; exact union_subset_union_right _ hfr
  have hclU : closure Ω ⊆ U t := hcl.trans (union_subset hΩU hKU)
  have hcc : IsCompact (ft fs 0 t '' closure Ω) :=
    hb.isCompact_closure.image_of_continuousOn ((ft_cont T t).mono hclU)
  have hop : IsOpen (ft fs 0 t '' Ω) :=
    tw_open_t T 0 t Ω (by rwa [zero_add]) hΩo
  refine ⟨hΩU hxΩ, ?_⟩
  by_contra hcon
  have h2 : Aᶜ ⊆ ft fs 0 t '' Ω :=
    by
    refine
      hAf.subset_left_of_subset_union hop hcc.isClosed.isOpen_compl
        (disjoint_left.2 ?_) (fun y hy => ?_) ⟨_, hcon, x, hxΩ, rfl⟩
    · rintro _ ⟨y, hy, rfl⟩ h; exact h ⟨y, subset_closure hy, rfl⟩
    · by_cases h : y ∈ ft fs 0 t '' closure Ω
      · obtain ⟨u, hu, rfl⟩ := h
        exact .inl ⟨u, (hcl hu).resolve_right fun h => hy h.2, rfl⟩
      · exact .inr h
  have h3 : (univ : Set ℂ) = A ∪ ft fs 0 t '' closure Ω :=
    by
    refine (eq_univ_of_forall fun y => ?_).symm
    by_cases h : y ∈ A
    exacts [.inl h, .inr (image_mono subset_closure (h2 h))]
  exact noncompact_univ ℂ (h3 ▸ hA.union hcc)

lemma pre_ntr (T : Tower p U C fs is) (hAU : A ⊆ U 0) (hAn : A.Nontrivial) (t : ℕ) :
    (Pre U fs A t).Nontrivial := by
  by_contra h; rw [not_nontrivial_iff] at h
  rw [← pre_img T hAU t] at hAn; exact not_subsingleton_iff.2 hAn (h.image _)

lemma ft_diff (T : Tower p U C fs is) (t : ℕ) : DifferentiableOn ℂ (ft fs 0 t) (U t) := by
  have := T.ft_holo 0 t; rwa [zero_add] at this
lemma ft_map (T : Tower p U C fs is) (t : ℕ) : MapsTo (ft fs 0 t) (U t) (U 0) := by
  have := T.ft_maps 0 t; rwa [zero_add] at this

/-- `𝐟^t` is at most `2 ^ t` to one -/
lemma ft_two (T : Tower p U C fs is) (t : ℕ) :
    ∀ w, {z ∈ U t | ft fs 0 t z = w}.encard ≤ ((2 ^ t : ℕ) : ℕ∞) := by
  induction t with
  | zero =>
    intro w
    refine
      (encard_le_encard
            (show {z ∈ U 0 | ft fs 0 0 z = w} ⊆ ({ w } : Set ℂ) from fun z hz =>
              hz.2)).trans
        (by simp)
  | succ t ih =>
    intro w
    have hf : {z ∈ U t | ft fs 0 t z = w}.Finite := finite_of_encard_le_coe (ih w)
    have h1 :
      {z ∈ U (t + 1) | ft fs 0 (t + 1) z = w} ⊆
        ⋃ y ∈ hf.toFinset, {z ∈ U (t + 1) | fs t z = y} :=
      fun z hz => by
      simp only [mem_iUnion, Finite.mem_toFinset]
      exact
        ⟨fs t z, ⟨T.f_maps t hz.1, by have := hz.2; rwa [ft_succ, zero_add] at this⟩, hz.1,
          rfl⟩
    refine
      (encard_le_encard h1).trans
        ((hf.toFinset.set_encard_biUnion_le _).trans
          ((Finset.sum_le_sum fun y _ => T.f_two t y).trans ?_))
    rw [Finset.sum_const, nsmul_eq_mul, pow_succ]
    push_cast
    have h2 := ih w
    rw [hf.encard_eq_coe_toFinset_card] at h2
    gcongr
    exact_mod_cast h2

lemma ft_deriv (T : Tower p U C fs is)
    (hcv : ∀ t, ∀ x ∈ U (t + 1), deriv (fs t) x = 0 → ft fs 0 (t + 1) x ∈ A) (t : ℕ) :
    ∀ z ∈ U t \ Pre U fs A t, deriv (ft fs 0 t) z ≠ 0 := by
  induction t with
  | zero => intro z _; simp only [show ft fs 0 0 = id from rfl, deriv_id]; exact one_ne_zero
  | succ t ih =>
    intro z hz
    have h1 := ((T.f_holo t).differentiableAt ((T.opn _).mem_nhds hz.1)).hasDerivAt
    have h2 : fs t z ∈ U t := T.f_maps t hz.1
    have h3 : fs t z ∉ Pre U fs A t := fun h => hz.2 (by rw [pre_succ T]; exact ⟨hz.1, h⟩)
    have h4 := ((ft_diff T t).differentiableAt ((T.opn t).mem_nhds h2)).hasDerivAt
    have h5 : ft fs 0 (t + 1) = ft fs 0 t ∘ fs t := by funext z; rw [ft_succ, zero_add]; rfl
    rw [h5, (h4.comp z h1).deriv]
    exact mul_ne_zero (ih _ ⟨h2, h3⟩) fun h => hz.2 ⟨hz.1, hcv t z hz.1 h⟩

theorem pre_cov (T : Tower p U C fs is) (hA : IsCompact A) (hAU : A ⊆ U 0)
    (hcv : ∀ t, ∀ x ∈ U (t + 1), deriv (fs t) x = 0 → ft fs 0 (t + 1) x ∈ A) (t : ℕ) :
    ∃ hm : MapsTo (ft fs 0 t) (U t \ Pre U fs A t) (U 0 \ A), IsCoveringMap hm.restrict :=
  by
  have hd := ft_diff T t
  have hm := ft_map T t
  refine
    cov_of_proper ((T.opn t).sdiff (pre_cpt T hA hAU t).isClosed)
      ((T.opn 0).sdiff hA.isClosed) (hd.mono sdiff_subset)
      (fun z hz => ⟨hm hz.1, fun h => hz.2 ⟨hz.1, h⟩⟩) (ft_deriv T hcv t) fun M hM hMs => ?_
  have h1 := tw_proper_t T 0 t hM (hMs.trans sdiff_subset)
  rw [zero_add] at h1
  convert h1 using 1
  ext z; exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, fun h' => (hMs h.2).2 h'.2⟩, h.2⟩⟩

end

end MLC.Wy
