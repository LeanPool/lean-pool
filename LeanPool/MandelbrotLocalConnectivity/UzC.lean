/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.UzB
public import TauCeti.Topology.Covering.Factorization
public import TauCeti.Topology.Covering.Homeomorph
public import TauCeti.Topology.IsLocalHomeomorph.Basic
public import Mathlib.Analysis.Complex.CoveringMap
public import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
public import Mathlib.Tactic.TypeStar

/-!
# Coverings by the plane, in the sense of topology

* `cov_comp`: a composition of coverings is a covering, if the base is locally simply connected;
* `cov_plane`: every nonempty open subset of `ℂ` has a covering by `ℂ` (onto a component), through
  each of its points;
* `PlaneCov X`: `X` is a covering of an open subset of the plane;
* **`exists_univ`**: a path connected open subset `Y` of such a space `X` has a covering `ℂ → Y`.
Only Mathlib and Tau Ceti are used, and no hypotheses.
-/

@[expose] public section

open Set Filter Topology Metric Complex Function

namespace MLC.Uz

/-- each point has an open simply connected neighborhood that is locally path connected -/
def LSC (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ x : X,
    ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ SimplyConnectedSpace U ∧ LocallyPathConnectedSpace U

/-- a lift over a simply connected open set -/
lemma lift_on {E X A : Type*} [TopologicalSpace E] [TopologicalSpace X] [TopologicalSpace A]
    {p : E → X} (hp : IsCoveringMap p) {U : Set A} [SimplyConnectedSpace U]
    [LocallyPathConnectedSpace U] {f : A → X} (hf : ContinuousOn f U) {a : A} (ha : a ∈ U)
    {e : E} (he : p e = f a) :
    ∃ s : A → E, ContinuousOn s U ∧ (∀ x ∈ U, p (s x) = f x) ∧ s a = e :=
  by
  obtain ⟨L, ⟨h1, h2⟩, -⟩ :=
    hp.existsUnique_continuousMap_lifts
      (⟨U.domRestrict f, continuousOn_iff_continuous_domRestrict.1 hf⟩ : C(U, X)) ⟨a, ha⟩ e
      he
  classical
  have hs : ∀ x (hx : x ∈ U), (if h : x ∈ U then L ⟨x, h⟩ else e) = L ⟨x, hx⟩ := fun x hx =>
    dite_eq_left hx
  refine ⟨fun x => if h : x ∈ U then L ⟨x, h⟩ else e, ?_, fun x hx => ?_, ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    exact L.continuous.congr fun x => (hs x x.property).symm
  · beta_reduce; rw [hs x hx]; exact congrFun h2 ⟨x, hx⟩
  · beta_reduce; rw [hs a ha, h1]

/-- **A composition of coverings is a covering**, if the base is locally simply connected.
-/
theorem cov_comp {E F X : Type*} [TopologicalSpace E] [T2Space E] [TopologicalSpace F]
    [TopologicalSpace X] [LocallyConnectedSpace X] (hX : LSC X) {p : E → F} {q : F → X}
    (hp : IsCoveringMap p) (hq : IsCoveringMap q) : IsCoveringMap (q ∘ p) :=
  by
  refine
    IsCoveringMap.of_isLocallyInjective_of_forall_exists_section
      (hq.continuous.comp hp.continuous)
      (hq.isLocalHomeomorph.comp hp.isLocalHomeomorph).isLocallyInjective
      (T2Space.isSeparatedMap _) fun x => ?_
  obtain ⟨U, hU, hx, _, _⟩ := hX x
  refine ⟨U, hU.mem_nhds hx, fun e he => ?_⟩
  obtain ⟨s, s1, s2, s3⟩ := lift_on hq (f := id) continuousOn_id he (e := p e) rfl
  obtain ⟨t, t1, t2, t3⟩ := lift_on hp s1 he (e := e) s3.symm
  exact ⟨t, t1, fun y hy => by rw [comp_apply, t2 y hy, s2 y hy]; rfl, t3⟩

lemma lsc_ball {c : ℂ} {r : ℝ} (hr : 0 < r) :
    SimplyConnectedSpace (ball c r) ∧ LocallyPathConnectedSpace (ball c r) :=
  by
  have : ContractibleSpace (ball c r) :=
    (convex_ball c r).contractibleSpace ⟨c, mem_ball_self hr⟩
  exact ⟨inferInstance, isOpen_ball.locallyPathConnectedSpace⟩

/-- a space with a local homeomorphism to the plane -/
lemma lsc_of_loc {X : Type*} [TopologicalSpace X] {π : X → ℂ} (hπ : IsLocalHomeomorph π) :
    LSC X := fun x => by
  obtain ⟨e, hx, -⟩ := hπ x
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.1 e.open_target _ (e.map_source hx)
  have ho : IsOpen (e.symm '' ball (e x) r) :=
    e.symm.isOpen_image_of_subset_source isOpen_ball hb
  let h : ball (e x) r ≃ₜ e.symm '' ball (e x) r :=
    e.symm.homeomorphOfImageSubsetSource hb rfl
  obtain ⟨_, _⟩ := lsc_ball (c := e x) hr
  have : ContractibleSpace (ball (e x) r) :=
    (convex_ball _ r).contractibleSpace ⟨_, mem_ball_self hr⟩
  have : ContractibleSpace (e.symm '' ball (e x) r) := h.symm.contractibleSpace
  exact
    ⟨_, ho, ⟨_, mem_ball_self hr, e.left_inv hx⟩, inferInstance,
      h.locallyPathConnectedSpace⟩

/-- **An open subset of the plane has a covering by the plane, through each of its points.**
-/
theorem cov_plane {D : Set ℂ} (hD : IsOpen D) (d : D) :
    ∃ c : ℂ → D, IsCoveringMap c ∧ ∃ z, c z = d :=
  by
  by_cases h : Dᶜ.Nontrivial
  · obtain ⟨P, hP, hc⟩ := exists_dcov hD h d.property
    refine
      ⟨hc.maps.restrict ∘ (Homeomorph.unitBall : ℂ ≃ₜ ball (0 : ℂ) 1),
        (hc.isCov isOpen_ball hD).comp_homeomorph _,
        Homeomorph.unitBall.symm ⟨0, mem_ball_self one_pos⟩, ?_⟩
    rw [comp_apply, Homeomorph.apply_symm_apply]; exact Subtype.ext hP
  rw [not_nontrivial_iff] at h
  rcases h.eq_empty_or_singleton with h | ⟨a, h⟩
  · have hu : ∀ z, z ∈ D := fun z => by
      by_contra hz
      exact (h ▸ (show z ∈ Dᶜ from hz) : z ∈ (∅ : Set ℂ))
    let e : ℂ ≃ₜ D :=
      { toFun := fun z => ⟨z, hu z⟩, invFun := Subtype.val, left_inv := fun _ => rfl,
        right_inv := fun _ => rfl, continuous_toFun := by fun_prop,
        continuous_invFun := by fun_prop }
    exact ⟨e, e.isCoveringMap, d, rfl⟩
  · have hu : ∀ z, z ∈ D ↔ z - a ≠ 0 := fun z => by
      rw [sub_ne_zero, ← not_iff_not, not_not, ← mem_compl_iff, h, mem_singleton_iff]
    let e : { z : ℂ // z ≠ 0 } ≃ₜ D :=
      { toFun := fun z => ⟨z + a, (hu _).2 (by rw [add_sub_cancel_right]; exact z.property)⟩
        invFun := fun z => ⟨z - a, (hu _).1 z.property⟩
        left_inv := fun z => Subtype.ext (add_sub_cancel_right _ _)
        right_inv := fun z => Subtype.ext (sub_add_cancel _ _)
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop }
    refine
      ⟨_, Complex.isCoveringMap_exp.homeomorph_comp e, Complex.log (d - a), Subtype.ext ?_⟩
    change Complex.exp (Complex.log (d - a)) + a = d
    rw [Complex.exp_log ((hu _).1 d.property), sub_add_cancel]

/-- `X` is a covering of an open subset of the plane -/
def PlaneCov (X : Type*) [TopologicalSpace X] : Prop :=
  ∃ (D : Set ℂ) (π : X → D), IsOpen D ∧ IsCoveringMap π

/-- a map to the plane that is a covering over an open set which contains all its values -/
lemma PlaneCov.of_on {X : Type*} [TopologicalSpace X] {D : Set ℂ} (hD : IsOpen D)
    {π : X → ℂ} (h : IsCoveringMapOn π D) (hm : ∀ x, π x ∈ D) : PlaneCov X :=
  by
  let e : X ≃ₜ π ⁻¹' D :=
    { toFun := fun x => ⟨x, hm x⟩, invFun := Subtype.val, left_inv := fun _ => rfl,
      right_inv := fun _ => rfl, continuous_toFun := by fun_prop,
      continuous_invFun := by fun_prop }
  exact ⟨D, _, hD, (h.isCoveringMap_restrictPreimage).comp_homeomorph e⟩

lemma PlaneCov.loc {X : Type*} [TopologicalSpace X] (h : PlaneCov X) :
    ∃ π : X → ℂ, IsLocalHomeomorph π :=
  by
  obtain ⟨D, π, hD, hπ⟩ := h
  exact ⟨_, hD.isOpenEmbedding_subtypeVal.isLocalHomeomorph.comp hπ.isLocalHomeomorph⟩

/-- **The universal covering of a part of a covering of a plane domain.** -/
theorem exists_univ {X : Type*} [TopologicalSpace X] (hX : PlaneCov X) {Y : Set X} (hY : IsOpen Y)
    [PathConnectedSpace Y] : ∃ p : ℂ → Y, IsCoveringMap p ∧ Surjective p := by
  obtain ⟨ψ, hψ⟩ := hX.loc
  obtain ⟨D, π, hD, hπ⟩ := hX
  obtain ⟨y⟩ : Nonempty Y := inferInstance
  have : LocallyPathConnectedSpace X := hψ.locallyPathConnectedSpace
  have : LocallyPathConnectedSpace Y := hY.locallyPathConnectedSpace
  -- a covering of `X`
  obtain ⟨c, hc, z, hz⟩ := cov_plane hD (π y)
  obtain ⟨r, ⟨r1, r2⟩, -⟩ := hπ.existsUnique_continuousMap_lifts (⟨c, hc.continuous⟩ : C(ℂ, D))
      z (y : X) hz.symm
  have hr : IsCoveringMap r := hc.of_comp_eq hπ r.continuous r2
  -- the preimage of `Y`
  have hO : IsOpen (r ⁻¹' Y) := hY.preimage r.continuous
  obtain ⟨p, hp, -⟩ := cov_plane hO ⟨z, by rw [mem_preimage, r1]; exact y.property⟩
  have hq := cov_comp (lsc_of_loc (hψ.comp hY.isOpenEmbedding_subtypeVal.isLocalHomeomorph))
      hp (hr.restrictPreimage Y)
  refine ⟨_, hq, fun y' => ?_⟩
  let γ := PathConnectedSpace.somePath ((Y.restrictPreimage r ∘ p) 0) y'
  refine ⟨hq.liftPath γ.toContinuousMap 0 γ.source 1, ?_⟩
  exact (congrFun (hq.liftPath_lifts γ.toContinuousMap 0 γ.source) 1).trans γ.target

end MLC.Uz
