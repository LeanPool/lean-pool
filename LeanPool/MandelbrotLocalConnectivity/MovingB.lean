/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Topology.Homotopy.Lifting
public import LeanPool.MandelbrotLocalConnectivity.Koebe

/-! ## 2. Based disks and lifts -/

@[expose] public section

open Set Filter Topology Metric Complex
open scoped ComplexConjugate

namespace MLC.Moving

/--
[Jas26b, 6.1]: `π` is a holomorphic universal covering of `Y` by the unit disk with `π 0 = α`, the
*based disk* at `α`.
-/
structure Based (Y : Set ℂ) (α : ℂ) (π : ℂ → ℂ) : Prop where
  diff : DifferentiableOn ℂ π (ball 0 1)
  cov : IsCoveringMapOn ((ball (0 : ℂ) 1).domRestrict π) Y
  maps : ∀ u ∈ ball (0 : ℂ) 1, π u ∈ Y
  zero : π 0 = α

lemma mem_D {u : ℂ} : u ∈ ball (0 : ℂ) 1 ↔ ‖u‖ < 1 := mem_ball_zero_iff

lemma zero_D : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos

/--
Two continuous functions with the same image under a locally injective map agree if they agree at
a point.
-/
lemma uniq {X : Type*} [TopologicalSpace X] {S : Set X} (hS : IsPreconnected S)
    {F G : X → ℂ} {q : ℂ → ℂ} (hF : ContinuousOn F S) (hG : ContinuousOn G S)
    (hq : ∀ x ∈ S, F x = G x → ∃ U ∈ 𝓝 (F x), InjOn q U) (h : ∀ x ∈ S, q (F x) = q (G x))
    {x₀ : X} (h₀ : x₀ ∈ S) (h1 : F x₀ = G x₀) : EqOn F G S :=
  by
  have hne : ∀ x ∈ S, F x ≠ G x → ∀ᶠ y in 𝓝[S] x, F y ≠ G y := fun x hx hxy =>
    by
    have h2 := (hF x hx).sub (hG x hx)
    have h3 := h2.eventually_ne (sub_ne_zero.2 hxy)
    exact h3.mono fun y hy => sub_ne_zero.1 hy
  have heq : ∀ x ∈ S, F x = G x → ∀ᶠ y in 𝓝[S] x, F y = G y := fun x hx hxy =>
    by
    obtain ⟨U, hU, hi⟩ := hq x hx hxy
    filter_upwards [(hF x hx).eventually hU, (hG x hx).eventually (hxy ▸ hU),
      self_mem_nhdsWithin] with y a b c
    exact hi a b (h y c)
  by_contra hcon
  simp only [EqOn, not_forall] at hcon
  obtain ⟨x₁, hx₁, hne₁⟩ := hcon
  have : PreconnectedSpace S := isPreconnected_iff_preconnectedSpace.1 hS
  have hcl : IsClopen {x : S | F x = G x} :=
    by
    constructor
    · rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
      intro x hx
      have := hne x x.property hx
      rw [nhdsWithin_eq_map_subtypeVal x.property] at this
      exact this
    · rw [isOpen_iff_mem_nhds]
      intro x hx
      have := heq x x.property hx
      rw [nhdsWithin_eq_map_subtypeVal x.property] at this
      exact this
  rcases isClopen_iff.1 hcl with h2 | h2
  · have : (⟨x₀, h₀⟩ : S) ∈ {x : S | F x = G x} := h1
    rw [h2] at this; exact this
  · have : (⟨x₁, hx₁⟩ : S) ∈ {x : S | F x = G x} := by rw [h2]; trivial
    exact hne₁ this

namespace Based
variable {Y : Set ℂ} {α : ℂ} {π : ℂ → ℂ} (H : Based Y α π)
include H

lemma locInj {u : ℂ} (hu : u ∈ ball (0 : ℂ) 1) : ∃ U ∈ 𝓝 u, InjOn π U := by
  obtain ⟨e, he, heq⟩ := H.cov.isLocalHomeomorphOn ⟨u, hu⟩ (H.maps u hu)
  refine ⟨(↑) '' e.source, isOpen_ball.isOpenEmbedding_subtypeVal.isOpenMap.image_mem_nhds
    (e.open_source.mem_nhds he), ?_⟩
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hxy
  have : e x = e y := by rw [← heq]; exact hxy
  rw [e.injOn hx hy this]

lemma deriv_ne {u : ℂ} (hu : u ∈ ball (0 : ℂ) 1) : deriv π u ≠ 0 :=
  by
  obtain ⟨U, hU, hi⟩ := H.locInj hu
  obtain ⟨O, hO1, hO2, hO3⟩ :=
    _root_.mem_nhds_iff.1 (inter_mem hU (isOpen_ball.mem_nhds hu))
  exact
    MLC.Koebe.deriv_ne_zero_of_injOn hO2 (H.diff.mono fun x hx => (hO1 hx).2)
      (hi.mono fun x hx => (hO1 hx).1) hO3

lemma hasDerivAt {u : ℂ} (hu : u ∈ ball (0 : ℂ) 1) : HasDerivAt π (deriv π u) u :=
  (H.diff.differentiableAt (isOpen_ball.mem_nhds hu)).hasDerivAt

/-- existence of lifts of continuous maps of convex open sets -/
lemma lift {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {S : Set V} (hS : IsOpen S)
    (hc : Convex ℝ S) {g : V → ℂ} (hg : ContinuousOn g S) (hgY : ∀ x ∈ S, g x ∈ Y) {a : V}
    {b : ℂ} (ha : a ∈ S) (hb : b ∈ ball (0 : ℂ) 1) (hab : π b = g a) :
    ∃ F : V → ℂ,
      ContinuousOn F S ∧
        (∀ x ∈ S, F x ∈ ball (0 : ℂ) 1) ∧ (∀ x ∈ S, π (F x) = g x) ∧ F a = b :=
  by
  classical
  have : ContractibleSpace S := hc.contractibleSpace ⟨a, ha⟩
  have : LocallyPathConnectedSpace S := hS.locallyPathConnectedSpace
  obtain ⟨F, ⟨h1, h2⟩, -⟩ :=
    H.cov.existsUnique_continuousMap_lifts (⟨S.domRestrict g, hg.domRestrict⟩ : C(S, ℂ))
      (a₀ := ⟨a, ha⟩) (e₀ := ⟨b, hb⟩) hab fun x => hgY x x.property
  let G : V → ℂ := fun y => if h : y ∈ S then ((F ⟨y, h⟩ : ball (0 : ℂ) 1) : ℂ) else 0
  have hG : ∀ y (h : y ∈ S), G y = (F ⟨y, h⟩ : ball (0 : ℂ) 1) := fun y h => dite_eq_left h
  refine ⟨G, ?_, fun x hx => ?_, fun x hx => ?_, ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    refine (continuous_subtypeVal.comp F.continuous).congr fun y => ?_
    rw [domRestrict_apply, hG _ y.property]; rfl
  · rw [hG x hx]; exact (F ⟨x, hx⟩).property
  · rw [hG x hx]; exact congrFun h2 ⟨x, hx⟩
  · rw [hG a ha, h1]

lemma lift_uniq {X : Type*} [TopologicalSpace X] {S : Set X} (hS : IsPreconnected S) {F G : X → ℂ}
    (hF : ContinuousOn F S) (hG : ContinuousOn G S) (hFm : ∀ x ∈ S, F x ∈ ball (0 : ℂ) 1)
    (h : ∀ x ∈ S, π (F x) = π (G x)) {x₀ : X} (h₀ : x₀ ∈ S) (h1 : F x₀ = G x₀) : EqOn F G S :=
  uniq hS hF hG (fun x hx _ => H.locInj (hFm x hx)) h h₀ h1

end Based

/-- A continuous solution of `q ∘ F = g` is holomorphic where `q' ≠ 0`. -/
lemma hol_of_comp {S : Set ℂ} (hS : IsOpen S) {F q g : ℂ → ℂ} (hF : ContinuousOn F S)
    (hg : DifferentiableOn ℂ g S) (hq : ∀ x ∈ S, ∃ d ≠ 0, HasDerivAt q d (F x))
    (h : ∀ x ∈ S, q (F x) = g x) : DifferentiableOn ℂ F S := fun x hx =>
  by
  obtain ⟨d, hd, hq⟩ := hq x hx
  refine
    (HasDerivAt.of_comp_left (hF.continuousAt (hS.mem_nhds hx)) hq
        (hg.differentiableAt (hS.mem_nhds hx)).hasDerivAt hd
        ?_).differentiableAt.differentiableWithinAt
  filter_upwards [hS.mem_nhds hx] with y hy using h y hy

/--
`h` is the lift of `H` to the based disks `π` and `π'`, [Jas26b, 7.2]; it is unique, and a
homeomorphism if `H` is one.
-/
structure IsLift (π π' : ℂ → ℂ) (H : ℂ → ℂ) (h : ℂ → ℂ) : Prop where
  cont : ContinuousOn h (ball 0 1)
  maps : ∀ u ∈ ball (0 : ℂ) 1, h u ∈ ball (0 : ℂ) 1
  zero : h 0 = 0
  eq : ∀ u ∈ ball (0 : ℂ) 1, π' (h u) = H (π u)

section
variable {Y Y' : Set ℂ} {α α' : ℂ} {π π' : ℂ → ℂ}

lemma preconn_D : IsPreconnected (ball (0 : ℂ) 1) := (convex_ball _ _).isPreconnected

lemma IsLift.uniq (B' : Based Y' α' π') {H h h' : ℂ → ℂ} (h1 : IsLift π π' H h)
    (h2 : IsLift π π' H h') : EqOn h h' (ball 0 1) :=
  B'.lift_uniq preconn_D h1.cont h2.cont h1.maps
    (fun u hu => by rw [h1.eq u hu, h2.eq u hu]) zero_D (by rw [h1.zero, h2.zero])

lemma exists_isLift (B : Based Y α π) (B' : Based Y' α' π') (H : ℂ ≃ₜ ℂ)
    (hH : ∀ z ∈ Y, H z ∈ Y') (hα : H α = α') : ∃ h, IsLift π π' H h :=
  by
  obtain ⟨F, h1, h2, h3, h4⟩ :=
    B'.lift isOpen_ball (convex_ball (0 : ℂ) 1) (g := fun u => H (π u))
      (H.continuous.comp_continuousOn B.diff.continuousOn) (fun u hu => hH _ (B.maps u hu))
      zero_D zero_D (by rw [B'.zero, B.zero, hα])
  exact ⟨F, h1, h2, h4, h3⟩

/-- the lift is a homeomorphism; its inverse is the lift of the inverse -/
lemma IsLift.inverse (B : Based Y α π) (B' : Based Y' α' π') {H : ℂ ≃ₜ ℂ}
    (hH : ∀ z, H z ∈ Y' ↔ z ∈ Y) (hα : H α = α') {h : ℂ → ℂ} (L : IsLift π π' H h) :
    ∃ k,
      IsLift π' π H.symm k ∧
        (∀ u ∈ ball (0 : ℂ) 1, k (h u) = u) ∧ ∀ u ∈ ball (0 : ℂ) 1, h (k u) = u :=
  by
  obtain ⟨k, hk⟩ :=
    exists_isLift B' B H.symm (fun z hz => by rw [← hH]; simpa using hz)
      (by rw [← hα]; simp)
  refine ⟨k, hk, ?_, ?_⟩
  · refine
      B.lift_uniq preconn_D (hk.cont.comp L.cont L.maps) continuousOn_id
        (fun u hu => hk.maps _ (L.maps u hu)) (fun u hu => ?_) zero_D
        (by simp [L.zero, hk.zero])
    rw [hk.eq _ (L.maps u hu), L.eq u hu]; simp
  · refine
      B'.lift_uniq preconn_D (L.cont.comp hk.cont hk.maps) continuousOn_id
        (fun u hu => L.maps _ (hk.maps u hu)) (fun u hu => ?_) zero_D
        (by simp [L.zero, hk.zero])
    rw [L.eq _ (hk.maps u hu), hk.eq u hu]; simp

end

end MLC.Moving
