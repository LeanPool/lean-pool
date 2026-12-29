/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import Mathlib.Topology.Baire.BaireMeasurable
public import Mathlib.Topology.Baire.LocallyCompactRegular
public import LeanPool.GeneralizedRiemannHypothesis.Lib.Shimura.Uniformisation.HolomorphicFamily

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).
-- `IsSeparatingFamily.hom_ext` adapts `AlgebraicGeometry.ext_of_fromSpecResidueField_eq`,
-- `AlgebraicGeometry.ext_of_isDominant_of_isSeparated` from
-- `Mathlib/AlgebraicGeometry/Morphisms/Separated.lean`.

/-! General lemmas of algebraic geometry (textbook or folklore).

This file: Very general point of a holomorphic family by Baire; countable residue fields.
Schematically dense complex points determine functions, morphisms and maps to projective space. -/

@[expose] public section

namespace GRH

open CategoryTheory AlgebraicGeometry IsLocalRing PointFn Algebra Spec Limits Set Over LineBundle
  equalizer
variable {P} [FinComplexSpace P] {U : Set P} {X R} (s :
  X ⟶ Spec R) [Countable R] [LocallyOfFiniteType s]
include s

lemma countable_sections {W} (h : IsAffineOpen W) : Countable Γ(X, W) :=
  (HasRingHomProperty.Spec_iff.1 (map_preimage (h.fromSpec ≫ s) ▸ locallyOfFiniteType_comp ..) |>
  (@FiniteType.iff_quotient_mvPolynomial _ _ _ _ (_)).1).choose_spec.choose_spec.comp
  AddMonoidAlgebra.coeffEquiv.left_inv.surjective |>.countable

/-- Let X be locally of finite type over a countable ring R. Every field-valued point t of X
factors through the residue field of some point z of X, and this residue field is countable. -/
lemma exists_countable_residue_point {K} [Field K] t : ∃ z, ∃ (φ : X.residueField z →+* K), specMap
  φ ≫ X.fromSpecResidueField z = t ∧ Countable (X.residueField z) := ⟨_, _, (X.SpecToEquivOfField
  _).left_inv t, (exists_isAffineOpen_landsIn t).elim fun _ ⟨W, h⟩ ↦ have := countable_sections s W
  (residue_surjective.comp (W.isLocalization_stalk (id ⟨_, h ⟨⟩⟩)).mk'_surjective).countable⟩

/-- Let X be locally of finite type over a countable ring R. A family φ of complex points of X,
holomorphic on a nonempty connected open U, has a member φ(b), b ∈ U, whose Zariski closure
contains every φ(c), c ∈ U. -/
lemma exists_generic_member {φ : P → (_ ⟶ X)} (u : IsOpen U) (n : IsConnected U) (h : ∀ b ∈ U,
  HolomorphicAt φ b) : ∃ b ∈ U, ∀ c ∈ U,
  φ b (closedPoint ℂ) ⤳ φ c (closedPoint ℂ) := by
  have nearby {V : Set P} (hV : IsOpen V) (c : P) (hcV : c ∈ closure V) (hcU : c ∈ U) :
      ∃ b ∈ V, ∀ᶠ e in nhds c, φ b (closedPoint ℂ) ⤳ φ e (closedPoint ℂ) := by
    obtain ⟨W, hW, hcW⟩ := exists_isAffineOpen_landsIn (φ c)
    have : Countable Γ(X, W) := countable_sections s hW
    let value (f : Γ(X, W)) (e : P) : ℂ := PointFn.ofSection f _ (φ e)
    obtain ⟨N, ⟨hN_open, hcN, hN_conn⟩, hN⟩ : ∃ N : Set P,
        (IsOpen N ∧ c ∈ N ∧ _root_.IsConnected N) ∧ ∀ e ∈ N, e ∈ U ∧ LandsIn (φ e) W :=
      (LocallyConnectedSpace.open_connected_basis c).mem_iff.1
        ((u.eventually_mem hcU).and (h c hcU (isRegularOn_ofSection 0) hcW).1)
    have analytic (f : Γ(X, W)) : AnalyticOnNhd ℂ (value f) N :=
      fun e he ↦ (h e (hN e he).1 (isRegularOn_ofSection f) (hN e he).2).2
    let nonvanishing (f : Γ(X, W)) : Set P := N ∩ value f ⁻¹' {x | x ≠ 0}
    have residual (f : Γ(X, W)) : closure (nonvanishing f) =ᶠ[residual P] nonvanishing f :=
      closure_residualEq
        ((analytic f).continuousOn.isOpen_inter_preimage hN_open isOpen_ne).isLocallyClosed
    have dense : Dense {e : P | ∀ f, (e ∈ closure (nonvanishing f)) = (e ∈ nonvanishing f)} :=
      dense_of_mem_residual (eventually_countable_forall.2 fun f ↦
        (residual f).mono fun _ hx ↦ propext hx)
    obtain ⟨b, genericB, hbN, hbV⟩ :=
      dense.exists_mem_open (hN_open.inter hV) (mem_closure_iff.1 hcV N hN_open hcN)
    refine ⟨b, hbV, (hN_open.eventually_mem hcN).mono fun e he ↦
      specializes_iff_forall_open.2 fun O hO heO ↦ ?_⟩
    obtain ⟨f, basicLe, hef⟩ := hW.exists_basicOpen_le (V := ⟨O, hO⟩) ⟨_, heO⟩
      (landsIn_iff_mem.1 (hN e he).2)
    have nonzero : value f e ≠ 0 :=
      ((landsIn_basicOpen (hN e he).2 f).1 (landsIn_iff_mem.2 hef)).ne_zero
    have frequentlyNonzero : ∃ᶠ x in nhds b, value f x ≠ 0 := Filter.not_eventually.1 fun vanishes ↦
      nonzero ((analytic f).eqOn_zero_of_preconnected_of_eventuallyEq_zero
        hN_conn.isPreconnected hbN vanishes he)
    have nonzeroB : value f b ≠ 0 :=
      ((genericB f).mp (hN_open.inter_closure ⟨hbN, frequentlyNonzero.mem_closure⟩)).2
    exact basicLe (landsIn_iff_mem.1 ((landsIn_basicOpen (hN b hbN).2 f).2 nonzeroB.isUnit))
  obtain ⟨c, hc⟩ := n.nonempty
  obtain ⟨b, hb, hbc⟩ := nearby u c (subset_closure hc) hc
  let G : Set P := {x | ∀ᶠ e in nhds x, φ b (closedPoint ℂ) ⤳ φ e (closedPoint ℂ)}
  have openG : IsOpen G := isOpen_setOfPred_eventually_nhds
  have containsU : U ⊆ G := by
    refine n.isPreconnected.subset_of_closure_inter_subset openG ⟨c, hc, hbc⟩ fun x hx ↦ ?_
    obtain ⟨d, hd, hdx⟩ := nearby openG x hx.1 hx.2
    exact hdx.mono fun _ hde ↦ hd.self_of_nhds.trans hde
  exact ⟨b, hb, fun e he ↦ (containsU he).self_of_nhds⟩

omit s
variable {Z ι} {X Y S : Scheme} {ξ : Z → (_ ⟶ X)} {η : Z → (Spec _ ⟶ S)} [Finite ι] {v : Z → ι → ℂ}

lemma IsDenseFamily.surjective (h : IsDenseFamily ξ) f [@UniversallyClosed Y X f] (y : Z → _) (H :
  ∀ z, y z ≫ f = ξ z) :
  Surjective f := ⟨isClosed_property h f.isClosedMap.isClosed_range (⟨_, congr($(H ·) _)⟩)⟩

namespace IsSeparatingFamily

/-- Let the complex points ξ_z of X be separating (`IsSeparatingFamily`). Two functions regular on
an open U that agree at all ξ_z lying in U agree at every ring-valued point of U. -/
lemma pointFn_ext (hξ : IsSeparatingFamily ξ) {U f g} (hf : IsRegularOn f U) (hg : IsRegularOn g U)
  (h : ∀ z, LandsIn (ξ z) U → f _ (ξ z) = g _ (ξ z)) A t : LandsIn t U → f A t = g A t :=
  by_contra fun _ ↦ have ⟨_, x⟩ := hξ.2.exists_mem_open (X.basicOpen (hf.exists_ofSection.choose -
    hg.exists_ofSection.choose)).is_open' (by simp [← ne_empty_iff_nonempty, hξ.1]; grind)
  by grind [landsIn_iff_mem.2 x, landsIn_basicOpen, ofSection_eq, LandsIn.mono, X.basicOpen_le,
    isUnit_iff_ne_zero]

variable {X G : Over S} {e : ∀ z, mk (η z) ⟶ X} (he : IsSeparatingFamily (e · |>.left)) {p : ∀ z,
  mk (η z) ⟶ G}
include he

lemma hom_ext [IsSeparated G.hom] {f g : X ⟶ G} (h : ∀ z, e z ≫ f = e z ≫ g) : f = g := have := he.1
  have := he.2.surjective _ _ (congr($(lift_ι _ <| h ·).left))
  by ext; exact ext_of_isDominant_of_isSeparated G.hom (by simp) _ congr($(condition f g).left)

/-- Let e_z, p_z be complex points of S-schemes X, G over the same η_z, with X reduced and the e_z
dense. If a linear system W on X and a projective embedding M of G give e_z, p_z the same
homogeneous coordinates, then some S-morphism d : X → G has d∘e_z = p_z and d^*M = W. -/
lemma exists_map_of_coords {W M} (hW : IsLinearSystem W) (hM : IsProjEmbedding M G.hom) (h : ∀ z,
  W.IsHomogCoords (e z).left (v z)) (k : ∀
  z, M.IsHomogCoords (p z).left (v z)) : ∃ d, (∀ z, e z ≫ d = p z) ∧ M.pull d.left = W := by
  obtain ⟨⟨f, b, rfl⟩, ⟨_, D⟩, j, _, a, rfl⟩ := hW.exists_hom_projSpace X.hom,
    he, hM.exists_isClosedImmersion
  have E z : _ ≫ j = _ ≫ f := isProjEmbedding_projSpace.eq_of_isHomogCoords (by aesop) (k z) (h z)
  obtain ⟨d, rfl⟩ :=
    exists_lift_of_dense_preimage j f (D.mono (forall_mem_range.2 (⟨_, congr($(E ·) _)⟩)))
  exact ⟨homMk d, by simp_all [OverMorphism.ext_iff, ← cancel_mono j]⟩

end IsSeparatingFamily

end GRH
