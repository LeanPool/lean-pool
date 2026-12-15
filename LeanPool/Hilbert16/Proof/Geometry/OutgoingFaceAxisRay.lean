/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Geometry.PositiveRayNeighborhood
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import LeanPool.Hilbert16.Proof.Geometry.NominalOutgoingFaceAxisArc

/-! # Outgoing Face Axis Ray -/

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace Hilbert16.HostCyclicPassage
open HostSourceFamily HostSectionGaps
open Hilbert16Target (Plane)

/-- The supplied positive outgoing axis tangent has the prescribed ray near zero parameters.
Source: manuscript §§2.3–2.4, lines 232–280; corrected forward draft Lemma 2.3 (published as
Lemma 7.1).
Proof: the smooth inverse chart makes its derivative invertible. Differentiating the
field identity at the equilibrium conjugates the linearization to diag(-A,B).
The positive eigenvalue of the supplied ray forces its inverse image to be vertical,
so the vertical tangent is a nonzero scalar multiple of the ray. At nominal
parameters the closed-axis identification with the embedded edge gives a positive
scalar, by applying a linear functional to the two endpoint derivatives. Joint
smoothness and continuity of the prescribed ray preserve this sign near zero. -/
theorem outgoingFaceAxisRay {s : ℕ} {d : HostSourceFamily.Data s} {T : ℝ}
    (hT : 0 < T) (D : HostSectionGaps.Data d T) (k : Edge s)
    (H : Parameters s → OpenPartialHomeomorph (ℝ × ℝ) Plane)
    (u v speed : ℝ) (A B : Parameters s → (ℝ × ℝ) → ℝ)
    (hu : 0 < u) (hv : 0 < v) (hspeed : 0 < speed)
    (hsource : ∀ p ∈ D.parameters,
      (Ioo (-3 * u) (3 * u) ×ˢ Ioo (-3 * v) (3 * v)) ⊆ (H p).source ∧
      H p 0 = vertexPoint d k)
    (hH : ContDiffOn ℝ ∞ (fun z : Parameters s × (ℝ × ℝ) ↦ H z.1 z.2)
      (D.parameters ×ˢ (Ioo (-3 * u) (3 * u) ×ˢ Ioo (-3 * v) (3 * v))))
    (hHi : ContDiffOn ℝ ∞ (fun z : Parameters s × Plane ↦ (H z.1).symm z.2)
      {z | z.1 ∈ D.parameters ∧
        z.2 ∈ H z.1 '' (Ioo (-3 * u) (3 * u) ×ˢ Ioo (-3 * v) (3 * v))})
    (hA : ContDiffOn ℝ ∞ (fun z : Parameters s × (ℝ × ℝ) ↦ A z.1 z.2)
      (D.parameters ×ˢ (Ioo (-3 * u) (3 * u) ×ˢ Ioo (-3 * v) (3 * v))))
    (hB : ContDiffOn ℝ ∞ (fun z : Parameters s × (ℝ × ℝ) ↦ B z.1 z.2)
      (D.parameters ×ˢ (Ioo (-3 * u) (3 * u) ×ˢ Ioo (-3 * v) (3 * v))))
    (hfield : ∀ p ∈ D.parameters,
      ∀ z ∈ (Ioo (-3 * u) (3 * u) ×ˢ Ioo (-3 * v) (3 * v)),
        speed ≤ A p z ∧ speed ≤ B p z ∧
        fderiv ℝ (H p) z (-z.1 * A p z, z.2 * B p z) =
          parameterField d T p (H p z))
    (hcut : H 0 (0, v) = edgePoint d k (D.outgoingCut k)) :
    ∃ W : Set (Parameters s), IsOpen W ∧ (0 : Parameters s) ∈ W ∧
      W ⊆ D.parameters ∧ ∀ p ∈ W, ∃ b : ℝ, 0 < b ∧
      HasDerivAt (fun x : ℝ ↦ H p (0, x))
        (b • (D.localData k).outgoing.ray p) 0 := by
  classical
  have hopenP := (D.localData k).parameters_open
  have hzeroP := (D.localData k).zero_mem
  let box := Ioo (-3 * u) (3 * u) ×ˢ Ioo (-3 * v) (3 * v)
  have hopen : IsOpen box := isOpen_Ioo.prod isOpen_Ioo
  have hz : (0 : ℝ × ℝ) ∈ box := by
    change (-3 * u < 0 ∧ 0 < 3 * u) ∧ (-3 * v < 0 ∧ 0 < 3 * v)
    constructor <;> constructor <;> linarith
  let tangent := fun p ↦ fderiv ℝ (H p) 0 (0, 1)
  let ray := (D.localData k).outgoing.ray
  have hHs (p) (hp : p ∈ D.parameters) : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (H p) 0 :=
    (hH.contDiffAt ((hopenP.prod hopen).mem_nhds ⟨hp, hz⟩)).comp 0
      (contDiffAt_const.prodMk contDiffAt_id)
  have hder (p) (hp : p ∈ D.parameters) :
      HasDerivAt (fun x : ℝ ↦ H p (0, x)) (tangent p) 0 := by
    have ht := (hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk (hasDerivAt_id (0 : ℝ))
    simpa only [Function.comp_def, id_eq, tangent] using
      ((hHs p hp).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0 ht rfl
  -- Pull the supplied ray back by the derivative of the existing inverse chart.
  -- Its stable coordinate vanishes by the signs of the two rates.
  have hcol (p) (hp : p ∈ D.parameters) : ∃ b : ℝ, b ≠ 0 ∧ tangent p = b • ray p := by
    let J := H p
    let L := fderiv ℝ J 0
    let M := fderiv ℝ J.symm (J 0)
    have hdH := ((hHs p hp).differentiableAt (by simp)).hasFDerivAt
    have hsrc : box ⊆ J.source := (hsource p hp).1
    have hdHi : HasFDerivAt J.symm M (J 0) := by
      have hi : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) J.symm (J '' box) :=
        hHi.comp (contDiff_const.prodMk contDiff_id).contDiffOn
          (fun _ hw ↦ ⟨hp, hw⟩)
      exact ((hi.contDiffAt ((J.isOpen_image_of_subset_source hopen hsrc).mem_nhds
        ⟨0, hz, rfl⟩)).differentiableAt (by simp)).hasFDerivAt
    have hleft : M.comp L = ContinuousLinearMap.id ℝ (ℝ × ℝ) := by
      have he : (fun z ↦ J.symm (J z)) =ᶠ[nhds 0] id :=
        J.eventually_left_inverse (hsrc hz)
      exact ((hdHi.comp 0 hdH).congr_of_eventuallyEq he.symm).unique (hasFDerivAt_id 0)
    have hright : L.comp M = ContinuousLinearMap.id ℝ Hilbert16Target.Plane := by
      have hdH' : HasFDerivAt J L (J.symm (J 0)) := by
        simpa only [J.left_inv (hsrc hz)] using hdH
      have he : (fun z ↦ J (J.symm z)) =ᶠ[nhds (J 0)] id :=
        J.eventually_right_inverse (J.map_source (hsrc hz))
      exact ((hdH'.comp (J 0) hdHi).congr_of_eventuallyEq he.symm).unique
        (hasFDerivAt_id (J 0))
    have hML (z : ℝ × ℝ) : M (L z) = z :=
      congrArg (fun C : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) ↦ C z) hleft
    have hLM (z : Hilbert16Target.Plane) : L (M z) = z :=
      congrArg (fun C : Hilbert16Target.Plane →L[ℝ] Hilbert16Target.Plane ↦ C z) hright
    have hLin : Function.Injective L := fun x y h ↦ by
      simpa only [hML] using congrArg M h
    have hdiag (z : ℝ × ℝ) :
        fderiv ℝ (parameterField d T p) (J 0) (L z) =
          L (-A p 0 * z.1, B p 0 * z.2) := by
      have ht : HasDerivAt (fun t : ℝ ↦ t • z) z 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).smul_const z
      have hAc : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (A p) 0 := (hA.contDiffAt
        ((hopenP.prod hopen).mem_nhds ⟨hp, hz⟩)).comp 0
          (contDiffAt_const.prodMk contDiffAt_id)
      have hBc : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (B p) 0 := (hB.contDiffAt
        ((hopenP.prod hopen).mem_nhds ⟨hp, hz⟩)).comp 0
          (contDiffAt_const.prodMk contDiffAt_id)
      have hdA := (hAc.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0 ht (by simp)
      have hdB := (hBc.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0 ht (by simp)
      have ht1 : HasDerivAt (fun t : ℝ ↦ (t • z).1) z.1 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).mul_const z.1
      have ht2 : HasDerivAt (fun t : ℝ ↦ (t • z).2) z.2 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).mul_const z.2
      have hvec := (ht1.neg.mul hdA).prodMk (ht2.mul hdB)
      have hDL := ((hHs p hp).fderiv_right (m := 1) (by simp)).differentiableAt
        (by simp) |>.hasFDerivAt.comp_hasDerivAt_of_eq 0 ht (by simp)
      have hdleft := hDL.clm_apply hvec
      have hdX : HasFDerivAt (parameterField d T p)
          (fderiv ℝ (parameterField d T p) (J 0)) (J 0) :=
        (((parameterField_contDiff d T).comp (contDiff_const.prodMk contDiff_id)).differentiable
          (by simp) _).hasFDerivAt
      have hdright := hdX.comp_hasDerivAt_of_eq 0
        (hdH.comp_hasDerivAt_of_eq 0 ht (by simp)) (by simp [J])
      have heq : (fun t : ℝ ↦ fderiv ℝ J (t • z)
          (-(t • z).1 * A p (t • z), (t • z).2 * B p (t • z)))
          =ᶠ[nhds 0] (fun t ↦ parameterField d T p (J (t • z))) := by
        filter_upwards [ht.continuousAt.eventually (hopen.mem_nhds (by simpa using hz))] with t ht'
        exact (hfield p hp (t • z) ht').2.2
      have he := (hdleft.congr_of_eventuallyEq heq.symm).unique hdright
      simpa [Function.comp_def, L, J, mul_comm,
        show ((0 : ℝ), (0 : ℝ)) = (0 : ℝ × ℝ) from rfl] using he.symm
    let R := (D.localData k).outgoing
    have hrate := (D.localData k).outgoing_rate_pos p hp
    have hEigen : fderiv ℝ (parameterField d T p) (J 0) (ray p) =
        R.rate p • ray p := by
      have he := R.eigenvector p hp
      rw [D.outgoing_endpoint _ p hp] at he
      simpa only [J, (hsource p hp).2] using he
    let z := M (ray p)
    have hzray : L z = ray p := hLM _
    have heq : R.rate p • z = (-A p 0 * z.1, B p 0 * z.2) := by
      apply hLin
      rw [map_smul, hzray, ← hEigen, ← hzray, hdiag]
    have hz1 : z.1 = 0 := by
      have he := congrArg Prod.fst heq
      change R.rate p * z.1 = -A p 0 * z.1 at he
      have hpos := hspeed.trans_le ((hfield p hp 0 hz).1)
      nlinarith
    have hrepr : ray p = z.2 • tangent p := by
      rw [← hzray]
      have he : z = z.2 • ((0, 1) : ℝ × ℝ) := by ext <;> simp [hz1]
      conv_lhs => rw [he, map_smul]
    have hz2 : z.2 ≠ 0 := by
      intro he
      have hunit : ‖ray p‖ = 1 := R.ray_unit p hp
      rw [hrepr, he, zero_smul, norm_zero] at hunit
      norm_num at hunit
    refine ⟨z.2⁻¹, inv_ne_zero hz2, ?_⟩
    rw [hrepr, smul_smul, inv_mul_cancel₀ hz2, one_smul]
  have hray0 : ray 0 ≠ 0 := by
    intro he
    have hh := (D.localData k).outgoing.ray_unit 0 hzeroP
    change ‖ray 0‖ = 1 at hh
    simp [he] at hh
  obtain ⟨π, hπ⟩ := exists_normalized_projection (ray 0) hray0
  -- A scalar projection detects orientation; compactness of the embedded closed
  -- edge identifies its endpoint parameter as the positive chart coordinate tends to zero.
  have hpositive : 0 < π (tangent 0) := by
    let e := k
    let c := HostSectionGaps.edgePoint d e
    let C := (ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm
    have hc (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) c t :=
      C.contDiff.contDiffAt.comp t (d.labeling.geometry.edge_smooth e t ht)
    have hc0 := ((hc 0 (by norm_num)).differentiableAt (by simp)).hasDerivAt
    have hfinish : c 0 = H 0 0 := by
      rw [(hsource 0 hzeroP).2]
      simp only [c, HostSectionGaps.edgePoint, HostSectionGaps.vertexPoint,
        d.labeling.geometry.edge_start, e]
    have hcutone : D.outgoingCut e < 1 :=
      (D.outgoingCut_mem e).2.trans (D.sectionPosition_mem e).2
    have hex (x : ℝ) : ∃ r : Icc (0 : ℝ) 1,
        x ∈ Icc (0 : ℝ) v → H 0 (0, x) = c r := by
      by_cases hx : x ∈ Icc (0 : ℝ) v
      · obtain ⟨r, hr, he⟩ := nominalOutgoingFaceAxisArc hT D k H u v speed A B hu hv hspeed
          hsource hH hB hfield hcut x hx
        exact ⟨⟨r, hr.1, hr.2.trans hcutone.le⟩, fun _ ↦ he⟩
      · exact ⟨⟨0, by norm_num⟩, fun h ↦ (hx h).elim⟩
    choose r hr using hex
    have hevent : ∀ᶠ x in nhdsWithin (0 : ℝ) (Ioi 0), x ∈ Icc (0 : ℝ) v := by
      filter_upwards [self_mem_nhdsWithin,
        (eventually_lt_nhds hv).filter_mono nhdsWithin_le_nhds] with x hx hxu
      exact ⟨le_of_lt hx, hxu.le⟩
    have hccont : Continuous (fun t : Icc (0 : ℝ) 1 ↦ c t) :=
      continuousOn_iff_continuous_domRestrict.mp
        (fun t ht ↦ (hc t ht).continuousAt.continuousWithinAt)
    have hcinj : Function.Injective (fun t : Icc (0 : ℝ) 1 ↦ c t) := by
      intro a b hab
      apply Subtype.ext
      exact d.labeling.geometry.edge_injective e a.property b.property (C.injective hab)
    have hrsub : Tendsto r (nhdsWithin (0 : ℝ) (Ioi 0))
        (nhds (⟨0, by norm_num⟩ : Icc (0 : ℝ) 1)) := by
      apply (hccont.isClosedEmbedding hcinj).tendsto_nhds_iff.mpr
      have hh : Tendsto (fun x : ℝ ↦ H 0 (0, x)) (nhdsWithin 0 (Ioi 0)) (nhds (H 0 0)) :=
        (hder 0 hzeroP).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      rw [← hfinish] at hh
      apply hh.congr'
      filter_upwards [hevent] with x hx
      exact hr x hx
    have hrlim : Tendsto (fun x ↦ (r x : ℝ)) (nhdsWithin (0 : ℝ) (Ioi 0)) (nhds 0) :=
      continuous_subtype_val.continuousAt.tendsto.comp hrsub
    obtain ⟨a, ha, haray⟩ := D.outgoing_direction e 0 hzeroP
    have hcpos : 0 < π (deriv c 0) := by
      have he := congrArg π haray
      change π (ray 0) = π (a • deriv c 0) at he
      rw [hπ, map_smul, smul_eq_mul] at he
      nlinarith
    have hcπ := π.hasFDerivAt.comp_hasDerivAt 0 hc0
    have hsl := hcπ.tendsto_slope.eventually (Ioi_mem_nhds hcpos)
    rw [eventually_nhdsWithin_iff] at hsl
    have hnonneg : ∀ᶠ x in nhdsWithin (0 : ℝ) (Ioi 0),
        0 ≤ π (H 0 (0, x)) - π (H 0 0) := by
      filter_upwards [hrlim.eventually hsl, hevent] with x hx hxu
      rw [hr x hxu, ← hfinish]
      by_cases he : (r x : ℝ) = 0
      · simp [he]
      · have hq := hx (show (r x : ℝ) ∈ ({0} : Set ℝ)ᶜ from he)
        simp only [slope_def_field, Function.comp_def] at hq
        have hlt : 0 < (r x : ℝ) - 0 := by
          simpa using lt_of_le_of_ne (r x).property.1 (Ne.symm he)
        have hh := (lt_div_iff₀ hlt).mp hq
        simpa only [zero_mul] using hh.le
    have hvπ := π.hasFDerivAt.comp_hasDerivAt 0 (hder 0 hzeroP)
    have hge : 0 ≤ π (tangent 0) :=
      derivative_nonneg_of_right_displacement hvπ hnonneg
    obtain ⟨b, hb, he⟩ := hcol 0 hzeroP
    have hvb : π (tangent 0) = b := by rw [he, map_smul, hπ, smul_eq_mul, mul_one]
    exact lt_of_le_of_ne hge (by rw [hvb]; exact Ne.symm hb)
  have hvcont : ContinuousOn tangent D.parameters := by
    intro p hp
    have hh : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
        (fun z : Parameters s × (ℝ × ℝ) ↦ H z.1 z.2) (p, 0) :=
      hH.contDiffAt ((hopenP.prod hopen).mem_nhds ⟨hp, hz⟩)
    have hd : ContinuousAt (fun p ↦ fderiv ℝ (H p) 0) p :=
      (hh.fderiv (m := 0) contDiffAt_const (by simp)).continuousAt
    exact (hd.clm_apply continuousAt_const).continuousWithinAt
  have hrcont : ContinuousOn ray D.parameters :=
    (D.localData k).outgoing.ray_continuous
  exact exists_positive_ray_neighborhood D.parameters hopenP 0 hzeroP
    (fun p x ↦ H p (0, x)) tangent ray π hvcont hrcont hpositive (by rw [hπ]; norm_num)
    hcol (fun p hp ↦ hder p hp)

end Hilbert16.HostCyclicPassage
