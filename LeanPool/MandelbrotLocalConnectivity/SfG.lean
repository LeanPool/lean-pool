/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.SfD
public import LeanPool.MandelbrotLocalConnectivity.SfF

/-!
# Surfaces with a bounded local homeomorphism to the plane

`Hyp T`: there is a local homeomorphism `ψ : T → ℂ` such that through every point of `T` there is
a covering `P : 𝔻 → T` (onto a component) for which `ψ ∘ P` is a bounded holomorphic function.
In other words: for the complex structure given by `ψ`, all components of `T` are hyperbolic, and
`ψ` is bounded.

* `Hyp.cover`, `Hyp.sub`, `Hyp.emb`: the class contains the coverings and the open subsets of its
  members;
* `Hyp.of_plane`: it contains the coverings of open subsets of the plane;
* **`Hyp.simply`**: let `T` be in the class, path connected with finitely generated `H₁(T)`. If
  there is no nonzero homomorphism `π₁(T) → ℚ`, then `T` is simply connected.
-/

@[expose] public section

open Set Filter Topology Metric Complex Function

namespace MLC.Sf
open MLC.Uz

/-- see the head of the file -/
def Hyp (T : Type) [TopologicalSpace T] : Prop :=
  ∃ ψ : T → ℂ,
    IsLocalHomeomorph ψ ∧
      ∀ t,
        ∃ (P : ball (0 : ℂ) 1 → T) (f : ℂ → ℂ),
          IsCoveringMap P ∧
            t ∈ range P ∧
              DifferentiableOn ℂ f (ball 0 1) ∧
                (∀ z ∈ ball (0 : ℂ) 1, ‖f z‖ ≤ 1) ∧ ∀ z, ψ (P z) = f z

namespace Hyp
variable {T : Type} [TopologicalSpace T]

lemma loc (h : Hyp T) : ∃ ψ : T → ℂ, IsLocalHomeomorph ψ := let ⟨ψ, h, _⟩ := h; ⟨ψ, h⟩

/-- lifts of a covering by the disk to a covering space -/
lemma lift_disk {X Z : Type} [TopologicalSpace X] [TopologicalSpace Z]
    [LocallyConnectedSpace Z] {P : ball (0 : ℂ) 1 → X} (hP : IsCoveringMap P) {p : Z → X}
    (hp : IsCoveringMap p) {z : Z} (h : p z ∈ range P) :
    ∃ r : ball (0 : ℂ) 1 → Z, IsCoveringMap r ∧ z ∈ range r ∧ ∀ w, p (r w) = P w :=
  by
  obtain ⟨_, _⟩ := lsc_ball (c := 0) one_pos
  obtain ⟨w, hw⟩ := h
  obtain ⟨r, ⟨r1, r2⟩, -⟩ :=
    hp.existsUnique_continuousMap_lifts (⟨P, hP.continuous⟩ : C(ball (0 : ℂ) 1, X)) w z
      hw.symm
  exact ⟨r, hP.of_comp_eq hp r.continuous r2, ⟨w, r1⟩, congrFun r2⟩

/-- **Coverings.** -/
theorem cover (h : Hyp T) {Z : Type} [TopologicalSpace Z] {p : Z → T}
    (hp : IsCoveringMap p) : Hyp Z :=
  by
  obtain ⟨ψ, hψ, h⟩ := h
  have : LocallyPathConnectedSpace Z :=
    (hψ.comp hp.isLocalHomeomorph).locallyPathConnectedSpace
  refine ⟨ψ ∘ p, hψ.comp hp.isLocalHomeomorph, fun z => ?_⟩
  obtain ⟨P, f, h1, h2, h3, h4, h5⟩ := h (p z)
  obtain ⟨r, r1, r2, r3⟩ := lift_disk h1 hp h2
  exact ⟨r, f, r1, r2, h3, h4, fun w => by rw [comp_apply, r3, h5]⟩

/-- a subset of the disk is not the plane without a point -/
lemma nontriv {O : Set ℂ} (h : ∀ z ∈ O, ‖z‖ ≤ 1) : Oᶜ.Nontrivial := by
  refine ⟨2, fun h' => ?_, 3, fun h' => ?_, by norm_num⟩ <;> (have := h _ h'; norm_num at this)

/-- **Open subsets.** -/
theorem sub (h : Hyp T) {U : Set T} (hU : IsOpen U) : Hyp U :=
  by
  obtain ⟨ψ, hψ, h⟩ := h
  have hψU : IsLocalHomeomorph fun u : U => ψ u :=
    hψ.comp hU.isOpenEmbedding_subtypeVal.isLocalHomeomorph
  refine ⟨_, hψU, fun y => ?_⟩
  obtain ⟨r, f, hr, ⟨w, hw⟩, h3, h4, h5⟩ := h y
  let O : Set ℂ := Subtype.val '' (r ⁻¹' U)
  have hO : IsOpen O := isOpen_ball.isOpenMap_subtypeVal _ (hU.preimage hr.continuous)
  have hOD : O ⊆ ball 0 1 := by rintro _ ⟨z, -, rfl⟩; exact z.property
  have hwO : (w : ℂ) ∈ O := ⟨w, by rw [mem_preimage, hw]; exact y.property, rfl⟩
  obtain ⟨q, hq0, hq⟩ :=
    exists_dcov hO (nontriv fun z hz => (mem_ball_zero_iff.1 (hOD hz)).le) hwO
  let e : r ⁻¹' U ≃ₜ O := IsEmbedding.subtypeVal.homeomorphImage _
  have hqc : IsCoveringMap (e.symm ∘ hq.maps.restrict) :=
    (hq.isCov isOpen_ball hO).homeomorph_comp e.symm
  have : LocallyPathConnectedSpace T := hψ.locallyPathConnectedSpace
  have : LocallyPathConnectedSpace U := hU.locallyPathConnectedSpace
  have hP := cov_comp (lsc_of_loc hψU) hqc (hr.restrictPreimage U)
  have hev : ∀ x : O, ((e.symm x : ball (0 : ℂ) 1) : ℂ) = x := fun x =>
    congrArg Subtype.val (e.apply_symm_apply x)
  have hqD : MapsTo q (ball 0 1) (ball 0 1) := fun z hz => hOD (hq.maps hz)
  refine
    ⟨_, f ∘ q, hP, ⟨⟨0, mem_ball_self one_pos⟩, Subtype.ext ?_⟩, h3.comp hq.diff hqD,
      fun z hz => h4 _ (hqD hz), fun z => ?_⟩
  · change r (e.symm ⟨q 0, _⟩) = y
    rw [← hw]; congr 1; exact Subtype.ext ((hev _).trans hq0)
  · change ψ (r (e.symm ⟨q z, _⟩)) = f (q z)
    rw [h5, hev]

/-- **Open embeddings.** -/
theorem emb (h : Hyp T) {Z : Type} [TopologicalSpace Z] {j : Z → T}
    (hj : IsOpenEmbedding j) : Hyp Z :=
  (h.sub hj.isOpen_range).cover hj.isEmbedding.toHomeomorph.isCoveringMap

/-- the plane, by the homeomorphism with the disk -/
theorem plane : Hyp ℂ :=
  by
  have h1 : Hyp (ball (0 : ℂ) 1) :=
    ⟨Subtype.val, isOpen_ball.isOpenEmbedding_subtypeVal.isLocalHomeomorph, fun t =>
      ⟨id, id, (Homeomorph.refl _).isCoveringMap, ⟨t, rfl⟩, differentiableOn_id, fun z hz =>
        (mem_ball_zero_iff.1 hz).le, fun _ => rfl⟩⟩
  exact h1.cover (Homeomorph.unitBall : ℂ ≃ₜ ball (0 : ℂ) 1).isCoveringMap

/-- **Coverings of plane domains.** -/
theorem of_plane (hT : PlaneCov T) : Hyp T := let ⟨_, _, hD, hπ⟩ := hT; (plane.sub hD).cover hπ

/-- a covering by the disk that is onto -/
theorem surj (h : Hyp T) [PathConnectedSpace T] :
    ∃ (P : ball (0 : ℂ) 1 → T) (f : ℂ → ℂ),
      IsCoveringMap P ∧
        Surjective P ∧
          DifferentiableOn ℂ f (ball 0 1) ∧
            (∀ z ∈ ball (0 : ℂ) 1, deriv f z ≠ 0) ∧
              (∀ z ∈ ball (0 : ℂ) 1, ‖f z‖ ≤ 1) ∧ ∀ z w, P z = P w → f z = f w :=
  by
  obtain ⟨ψ, hψ, h⟩ := h
  obtain ⟨t⟩ : Nonempty T := inferInstance
  obtain ⟨P, f, h1, ⟨w, rfl⟩, h3, h4, h5⟩ := h t
  refine ⟨P, f, h1, fun y => ?_, h3, fun z hz => ?_, h4, fun z w e => by rw [← h5, ← h5, e]⟩
  · let γ := PathConnectedSpace.somePath (P w) y
    exact
      ⟨h1.liftPath γ.toContinuousMap w γ.source 1,
        (congrFun (h1.liftPath_lifts γ.toContinuousMap w γ.source) 1).trans γ.target⟩
  · obtain ⟨e, he, hee⟩ := (hψ.comp h1.isLocalHomeomorph) ⟨z, hz⟩
    have k1 : IsOpen (Subtype.val '' e.source) :=
      isOpen_ball.isOpenMap_subtypeVal _ e.open_source
    refine
      TauCeti.deriv_ne_zero_of_injOn (h3.mono (by rintro _ ⟨x, -, rfl⟩; exact x.property)) k1 ?_
        ⟨⟨z, hz⟩, he, rfl⟩
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hxy
    exact
      congrArg Subtype.val
        (e.injOn hx hy (by rw [← hee, comp_apply, comp_apply, h5, h5]; exact hxy))

theorem simply [T2Space T] (h : Hyp T) {r : ℕ} (hG : HGen r T)
    (hN : ∀ (y : T) (φ : FundamentalGroup T y →* Multiplicative ℚ), φ = 1) :
    SimplyConnectedSpace T := by
  have := hG.1
  obtain ⟨P, f, h1, h2, h3, h4, h5, h6⟩ := h.surj
  exact Sf.simply h1 h2 h3 h4 h5 h6 hG hN

/-- the universal covering -/
theorem univ_cov (h : Hyp T) [PathConnectedSpace T] :
    ∃ P : ℂ → T, IsCoveringMap P ∧ Surjective P :=
  by
  obtain ⟨P, -, h1, h2, -⟩ := h.surj
  exact
    ⟨_, h1.comp_homeomorph (Homeomorph.unitBall : ℂ ≃ₜ ball (0 : ℂ) 1),
      h2.comp (Homeomorph.surjective _)⟩

end Hyp

/-- **Faces without homomorphisms to `ℚ` are simply connected.** -/
theorem Strips.face_simply {T : Type} [TopologicalSpace T] [T2Space T] {N : ℕ}
    (X : Strips T N) (hT : Hyp T) {r : ℕ} (h : HGen r T) (v : X.Face) (hv : ¬v.NT) :
    SimplyConnectedSpace v.val := by
  obtain ⟨ψ, hψ⟩ := hT.loc
  have : LocallyPathConnectedSpace T := hψ.locallyPathConnectedSpace
  exact
    (hT.sub v.isOpen).simply (X.hgen_face h v) fun y φ => by
      by_contra hφ
      exact hv ⟨y, φ, hφ⟩

end MLC.Sf
