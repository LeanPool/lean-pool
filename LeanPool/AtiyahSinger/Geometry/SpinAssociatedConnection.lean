/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Geometry.AtlasConnectionDescent
public import LeanPool.AtiyahSinger.Geometry.AssociatedSpinSectionCoordinates
public import LeanPool.AtiyahSinger.Geometry.SmoothSpinorBundle

/-!
# Descent of connection forms in the original associated spin coordinates

Public module ID: M1443.

Forms in the original representation model descend through its actual principal
transitions and every chart of the selected associated atlas. Only the selected
principal charts need be associated charts; no converse is assumed. The local
formula retains the original representative fiber equivalence and its native
manifold derivative. No separation or global extension assumption is used.

Source: the associated connection construction, Spin Geometry II.4.
-/

@[expose] public noncomputable section

namespace AtiyahSinger

open Bundle
open scoped BigOperators Manifold ContDiff

attribute [local instance] spinGroupTopology spinGroup_isTopologicalGroup
  associatedVectorFiberAddCommGroup associatedVectorFiberModule associatedVectorTotalTopology


variable {n m : ℕ} {M P : Type*} [TopologicalSpace M] [TopologicalSpace P]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ M]
  [MulAction (spinGroup (realSpinorQuadraticForm m))ᵐᵒᵖ P]
  [ContinuousSMul (spinGroup (realSpinorQuadraticForm m))ᵐᵒᵖ P]
  {projection : P → M}
  (hP : IsPrincipalBundle (spinGroup (realSpinorQuadraticForm m)) projection)
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  (ρ : ContRepresentation ℂ (spinGroup (realSpinorQuadraticForm m)) W)
  (A : SmoothSpinPrincipalAtlas m 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) projection)
  (H : SmoothComplexBundleAtlas (n := n) (AssociatedVectorFiber hP ρ))

local notation "I" => 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
local notation "V" => EuclideanSpace ℝ (Fin n)

omit [IsManifold I ∞ M] in
private theorem mvfderiv_comp_continuousLinearMap {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (T : E →L[ℝ] F) {f : M → E} {x : M}
    (hf : MDifferentiableAt I 𝓘(ℝ, E) f x) (X : TangentSpace I x) :
    mvfderiv I (fun y ↦ T (f y)) x X = T (mvfderiv I f x X) := by
  have h := mvfderiv_comp («I» := 𝓘(ℝ, E)) (I' := I) x
    T.differentiableAt.mdifferentiableAt hf
  rw [mvfderiv_eq_fderiv, ContinuousLinearMap.fderiv] at h
  exact congrArg (fun L ↦ L X) h

omit [IsManifold I ∞ M] in
private theorem mvfderiv_eq_of_eventuallyEq {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : M → E} {x : M}
    (h : f =ᶠ[nhds x] g) :
    mvfderiv I f x = mvfderiv I g x := by
  unfold mvfderiv
  rw [h.mfderiv_eq]
  rfl

private theorem fderiv_in_inverse_chart {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (t : E →L[ℝ] F) (q : M → E) {x : M} (hq : MDifferentiableAt I 𝓘(ℝ, E) q x)
    (d : OpenPartialHomeomorph M V) (hd : d ∈ atlas V M) (hx : x ∈ d.source)
    (X : TangentSpace I x) :
    fderiv ℝ (fun z ↦ t (q (d.symm z))) (d x) (mfderiv I I d x X) =
      t (mvfderiv I q x X) := by
  have hdif := mdifferentiable_of_mem_atlas («I» := I) hd
  have hdi := hdif.mdifferentiableAt_symm (d.map_source hx)
  have hq' : MDifferentiableAt I 𝓘(ℝ, E) q (d.symm (d x)) := by
    simpa only [d.left_inv hx] using hq
  have hchain := mvfderiv_comp («I» := I) (I' := I) (d x) hq' hdi
  rw [mvfderiv_eq_fderiv, d.left_inv hx] at hchain
  have hdt := t.hasFDerivAt.comp (d x)
    (mdifferentiableAt_iff_differentiableAt.mp (hq'.comp (d x) hdi)).hasFDerivAt
  have hDX : fderiv ℝ (q ∘ d.symm) (d x) (mfderiv I I d x X) = mvfderiv I q x X := by
    have h := congrArg (fun L ↦ L (mfderiv I I d x X)) hchain
    change fderiv ℝ (q ∘ d.symm) (d x) (mfderiv I I d x X) =
      mvfderiv I q x (((mfderiv I I d.symm (d x)).comp (mfderiv I I d x)) X) at h
    rw [hdif.symm_comp_deriv hx] at h
    exact h
  exact (congrArg (fun L : V →L[ℝ] F ↦ L (mfderiv I I d x X)) hdt.fderiv).trans
    (congrArg t hDX)

private theorem conjugated_connection_form_in_chart {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    (c : E ≃L[ℂ] F) (Ω : ∀ x : M, TangentSpace I x →L[ℝ] (E →L[ℂ] E))
    (d : OpenPartialHomeomorph M V) (hd : d ∈ atlas V M)
    (x : M) (hx : x ∈ d.source) (X : TangentSpace I x) (w : F) :
    (c.arrowCongr c) (Ω (d.symm (d x))
      (mfderiv I I d.symm (d x) (mfderiv I I d x X))) w = c (Ω x X (c.symm w)) := by
  have hi := (mdifferentiable_of_mem_atlas («I» := I) hd).symm_comp_deriv hx
  have hv : (mfderiv I I d.symm (d x) (mfderiv I I d x X) : V) = X :=
    congrArg (fun L ↦ L X) hi
  have hp : (⟨d.symm (d x), mfderiv I I d.symm (d x) (mfderiv I I d x X)⟩ :
      TangentBundle I M) = ⟨x, X⟩ := TotalSpace.ext (d.left_inv hx) (heq_of_eq hv)
  have hΩ := congrArg (fun p : TangentBundle I M ↦ Ω p.proj p.snd) hp
  exact congrArg (fun a : E →L[ℂ] E ↦ c (a (c.symm w))) hΩ

omit [IsManifold I ∞ M] in
private theorem mvfderiv_comp_continuousLinearMap_of_eqOn {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E →L[ℝ] F) (R : M → E) (T : M → F) {x : M}
    {S : Set M} (hS : IsOpen S) (hx : x ∈ S) (hT : Set.EqOn T (fun y ↦ L (R y)) S)
    (hR : MDifferentiableAt I 𝓘(ℝ, E) R x) (X : TangentSpace I x) :
    mvfderiv I T x X = L (mvfderiv I R x X) := by
  have heq : T =ᶠ[nhds x] fun y ↦ L (R y) := by
    filter_upwards [hS.mem_nhds hx] with y hy
    exact hT hy
  exact (congrArg (fun a ↦ a X) (mvfderiv_eq_of_eventuallyEq heq)).trans
    (mvfderiv_comp_continuousLinearMap L hR X)

-- The associated-frame descent includes all coordinate transports and derivative comparisons.
/-- Gauge-compatible forms give the original derivative-plus-form formula in associated fibers. -/
theorem exists_associatedSpinConnection
    (hH : A.IsAssociatedVectorAtlas hP ρ H)
    (Ω : ∀ (_b x : M), TangentSpace I x →L[ℝ] (W →L[ℂ] W))
    (hsmooth : ∀ (c : OpenPartialHomeomorph M V), c ∈ atlas V M → ∀ b : M,
      ContDiffOn ℝ ∞ (fun z ↦ (Ω b (c.symm z)).comp (mfderiv I I c.symm z))
        (c.target ∩ c.symm ⁻¹' (A.trivialization b).baseSet))
    (hRdiff : ∀ (a b x : M), x ∈ (A.trivialization a).baseSet →
      x ∈ (A.trivialization b).baseSet →
      MDifferentiableAt I 𝓘(ℝ, W →L[ℂ] W)
        (fun y ↦ ρ ((A.trivialization b)
          ((A.trivialization a).toPartialEquiv.symm (y, 1))).2) x)
    (hgauge : ∀ (a b x : M), x ∈ (A.trivialization a).baseSet →
      x ∈ (A.trivialization b).baseSet → ∀ (X : TangentSpace I x) (w : W),
      let R := fun y ↦ ρ ((A.trivialization b)
        ((A.trivialization a).toPartialEquiv.symm (y, 1))).2
      Ω b x X (R x w) + mvfderiv I R x X w = R x (Ω a x X w)) :
    ∃ cov : AtlasComplexConnection H,
      ∀ (b x : M) (hx : x ∈ (A.trivialization b).baseSet)
        (u : H.smoothSections) (X : TangentSpace I x),
        let E := fun y (hy : y ∈ (A.trivialization b).baseSet) ↦
          associatedVectorFiberMkLinearEquiv hP ρ
            ((A.trivialization b).toPartialEquiv.symm (y, 1))
            ((A.trivialization b).proj_symm_apply' hy)
        let q := associatedSpinSectionCoordinates hP ρ A b u.val
        (E x hx).symm (cov.covariantDerivative u x X) =
          mvfderiv I q x X + Ω b x X (q x) := by
  classical
  have hassociated := hH
  choose good c hbase hchart using hH
  let F (b : M) := EuclideanSpace ℂ (Fin (H.rank (good b)))
  let C (b : M) : W ≃L[ℂ] F b :=
    (c b).toContinuousLinearEquiv.trans (EuclideanSpace.equiv (Fin (H.rank (good b))) ℂ).symm
  let E (b x : M) (hx : x ∈ (A.trivialization b).baseSet) :
      W ≃ₗ[ℂ] AssociatedVectorFiber hP ρ x :=
    associatedVectorFiberMkLinearEquiv hP ρ
      ((A.trivialization b).toPartialEquiv.symm (x, 1))
      ((A.trivialization b).proj_symm_apply' hx)
  have hframe (b x : M) (hx : x ∈ (A.trivialization b).baseSet) (w : W) :
      H.frameLinearEquiv (good b) x ((hbase b).symm ▸ hx) (E b x hx w) = c b w := by
    have h := hchart b ((A.trivialization b).toPartialEquiv.symm (x, 1)) x
      ((A.trivialization b).proj_symm_apply' hx) hx w
    have hunit : (A.trivialization b) ((A.trivialization b).toPartialEquiv.symm (x, 1)) =
        (x, 1) := (A.trivialization b).apply_symm_apply' hx
    rw [hunit] at h
    change (H.chart (good b) ⟨x, associatedVectorFiberMk hP ρ
      ((A.trivialization b).toPartialEquiv.symm (x, 1))
      ((A.trivialization b).proj_symm_apply' hx) w⟩).2 = _
    simpa only [map_one, one_apply_eq_self] using h
  let R (a b : M) (y : M) : W →L[ℂ] W :=
    ρ ((A.trivialization b) ((A.trivialization a).toPartialEquiv.symm (y, 1))).2
  let T (a b : M) : (W →L[ℂ] W) →L[ℝ] (F a →L[ℂ] F b) :=
    ((C a).arrowCongr (C b)).toContinuousLinearMap.restrictScalars ℝ
  have htransition (a b x : M) (ha : x ∈ (A.trivialization a).baseSet)
      (hb : x ∈ (A.trivialization b).baseSet) :
      H.coordChangeL (good a) (good b) x = T a b (R a b x) := by
    apply ContinuousLinearMap.ext
    intro v
    have h := H.coordChangeL_apply (good a) (good b) x
      ⟨(hbase a).symm ▸ ha, (hbase b).symm ▸ hb⟩
      (E a x ha ((C a).symm v))
    change (EuclideanSpace.equiv (Fin (H.rank (good b))) ℂ).symm
        (H.frameLinearEquiv (good b) x ((hbase b).symm ▸ hb)
          (E a x ha ((C a).symm v))) =
      H.coordChangeL (good a) (good b) x
        ((EuclideanSpace.equiv (Fin (H.rank (good a))) ℂ).symm
          (H.frameLinearEquiv (good a) x ((hbase a).symm ▸ ha)
            (E a x ha ((C a).symm v)))) at h
    rw [hframe a x ha] at h
    have hsource : (EuclideanSpace.equiv (Fin (H.rank (good a))) ℂ).symm
        (c a ((C a).symm v)) = v := (C a).apply_symm_apply v
    have htarget : H.frameLinearEquiv (good b) x ((hbase b).symm ▸ hb)
        (E a x ha ((C a).symm v)) = c b (R a b x ((C a).symm v)) :=
      hchart b ((A.trivialization a).toPartialEquiv.symm (x, 1)) x
        ((A.trivialization a).proj_symm_apply' ha) hb _
    rw [hsource, htarget] at h
    exact h.symm
  let Γ (d : OpenPartialHomeomorph M V) (b : M) (z : V) :
      V →L[ℝ] (F b →L[ℂ] F b) :=
    (T b b).comp ((Ω b (d.symm z)).comp (mfderiv I I d.symm z))
  have hΓ (d : OpenPartialHomeomorph M V) (hd : d ∈ atlas V M)
      (b x : M) (hx : x ∈ d.source) (X : TangentSpace I x) (w : F b) :
      Γ d b (d x) (mfderiv I I d x X) w = C b (Ω b x X ((C b).symm w)) := by
    exact conjugated_connection_form_in_chart (C b) (Ω b) d hd x hx X w
  have hΓsmooth (d : OpenPartialHomeomorph M V) (hd : d ∈ atlas V M) (b : M) :
      ContDiffOn ℝ ∞ (Γ d b) (d.target ∩ d.symm ⁻¹' (H.chart (good b)).baseSet) := by
    rw [hbase b]
    exact contDiffOn_const.clm_comp (hsmooth d hd b)
  have hTderivative (a b x : M) (ha : x ∈ (A.trivialization a).baseSet)
      (hb : x ∈ (A.trivialization b).baseSet) (X : TangentSpace I x) :
      mvfderiv I (H.coordChangeL (good a) (good b)) x X =
        T a b (mvfderiv I (R a b) x X) := by
    exact mvfderiv_comp_continuousLinearMap_of_eqOn (T a b) (R a b)
      (H.coordChangeL (good a) (good b))
      ((A.trivialization a).open_baseSet.inter (A.trivialization b).open_baseSet) ⟨ha, hb⟩
      (fun _ hy ↦ htransition a b _ hy.1 hy.2) (hRdiff a b x ha hb) X
  have hΓgauge (d e : OpenPartialHomeomorph M V) (hd : d ∈ atlas V M)
      (he : e ∈ atlas V M) (a b x : M)
      (hx : x ∈ d.source ∩ (H.chart (good a)).baseSet)
      (hy : x ∈ e.source ∩ (H.chart (good b)).baseSet)
      (X : TangentSpace I x) (v : F a) :
      Γ e b (e x) (mfderiv I I e x X) (H.coordChangeL (good a) (good b) x v) +
        (mvfderiv I (H.coordChangeL (good a) (good b)) x X) v =
          H.coordChangeL (good a) (good b) x (Γ d a (d x) (mfderiv I I d x X) v) := by
    have ha : x ∈ (A.trivialization a).baseSet := hbase a ▸ hx.2
    have hb : x ∈ (A.trivialization b).baseSet := hbase b ▸ hy.2
    let P := H.coordChangeL (good a) (good b) x
    let w := (C a).symm v
    have hP (z : F a) : P z = C b (R a b x ((C a).symm z)) :=
      congrArg (fun L : F a →L[ℂ] F b ↦ L z) (htransition a b x ha hb)
    have hPv : (C b).symm (P v) = R a b x w :=
      (congrArg (fun z : F b ↦ (C b).symm z) (hP v)).trans ((C b).symm_apply_apply _)
    have hder : mvfderiv I (H.coordChangeL (good a) (good b)) x X v =
        C b (mvfderiv I (R a b) x X w) :=
      congrArg (fun L : F a →L[ℂ] F b ↦ L v) (hTderivative a b x ha hb X)
    have hsource : P (Γ d a (d x) (mfderiv I I d x X) v) = C b (R a b x (Ω a x X w)) := by
      rw [hP, hΓ d hd a x hx.1, ContinuousLinearEquiv.symm_apply_apply]
    change Γ e b (e x) (mfderiv I I e x X) (P v) + _ = P _
    calc
      _ = C b (Ω b x X (R a b x w)) + C b (mvfderiv I (R a b) x X w) :=
        congrArg₂ (· + ·)
          ((hΓ e he b x hy.1 X (P v)).trans (congrArg (fun u ↦ C b (Ω b x X u)) hPv)) hder
      _ = C b (R a b x (Ω a x X w)) := by rw [← map_add, hgauge a b x ha hb X w]
      _ = _ := hsource.symm
  obtain ⟨cov, hcov⟩ := exists_atlasComplexConnection_of_cover_forms H good
    (fun x ↦ ⟨x, (hbase x).symm ▸ A.mem_baseSet x⟩) Γ hΓsmooth hΓgauge
  refine ⟨cov, ?_⟩
  intro b x hx u X
  let q := associatedSpinSectionCoordinates hP ρ A b u.val
  have hq (y : M) (hy : y ∈ (A.trivialization b).baseSet) :
      c b (q y) = (H.chart (good b) ⟨y, u.val y⟩).2 := by
    have hf := hframe b y hy ((E b y hy).symm (u.val y))
    rw [LinearEquiv.apply_symm_apply] at hf
    simp only [q, associatedSpinSectionCoordinates, dite_eq_left hy]
    exact hf.symm
  have hqd : MDifferentiableAt I 𝓘(ℝ, W) q x :=
    ((contMDiffOn_associatedSpinSectionCoordinates hP ρ A H hassociated b u).contMDiffAt
      ((A.trivialization b).open_baseSet.mem_nhds hx)).mdifferentiableAt (by simp)
  let d := chartAt V x
  have hd : d ∈ atlas V M := chart_mem_atlas V x
  have hdx : x ∈ d.source := mem_chart_source V x
  have hdi := (mdifferentiable_of_mem_atlas («I» := I) hd).mdifferentiableAt_symm
    (d.map_source hdx)
  have hlocal : atlasSectionInChart H d (good b) u.val =ᶠ[nhds (d x)]
      (fun z ↦ C b (q (d.symm z))) := by
    have hnear := hdi.continuousAt.preimage_mem_nhds (by
      rw [d.left_inv hdx]
      exact (A.trivialization b).open_baseSet.mem_nhds hx)
    filter_upwards [hnear] with z hz
    change (EuclideanSpace.equiv (Fin (H.rank (good b))) ℂ).symm
      (H.chart (good b) ⟨d.symm z, u.val (d.symm z)⟩).2 = _
    rw [← hq (d.symm z) hz]
    rfl
  have hderivative : fderiv ℝ (atlasSectionInChart H d (good b) u.val) (d x)
      (mfderiv I I d x X) = C b (mvfderiv I q x X) := by
    have heq := congrArg (fun L : V →L[ℝ] F b ↦ L (mfderiv I I d x X)) hlocal.fderiv_eq
    exact heq.trans (fderiv_in_inverse_chart ((C b).toContinuousLinearMap.restrictScalars ℝ)
      q hqd d hd hdx X)
  have hvalue := hcov d hd b u x ⟨hdx, (hbase b).symm ▸ hx⟩ X
  apply (c b).injective
  have hleft := congrArg (H.frameLinearEquiv (good b) x ((hbase b).symm ▸ hx)) hvalue
  have hE := hframe b x hx ((E b x hx).symm (cov.covariantDerivative u x X))
  rw [LinearEquiv.apply_symm_apply] at hE
  rw [hE] at hleft
  unfold atlasConnectionExpression at hleft
  rw [LinearEquiv.apply_symm_apply] at hleft
  have hcoordinate : atlasSectionInChart H d (good b) u.val (d x) = C b (q x) := by
    exact hlocal.self_of_nhds.trans (congrArg (fun y ↦ C b (q y)) (d.left_inv hdx))
  have hcorrection :
      Γ d b (d x) (mfderiv I I d x X) (atlasSectionInChart H d (good b) u.val (d x)) =
        C b (Ω b x X (q x)) :=
    (congrArg (Γ d b (d x) (mfderiv I I d x X)) hcoordinate).trans
      ((hΓ d hd b x hdx X (C b (q x))).trans
        (congrArg (fun z ↦ C b (Ω b x X z)) ((C b).symm_apply_apply (q x))))
  have hsum := (congrArg₂ (· + ·) hderivative hcorrection).trans
    (map_add (C b) _ _).symm
  exact hleft.trans (congrArg (EuclideanSpace.equiv (Fin (H.rank (good b))) ℂ) hsum)

end AtiyahSinger
