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
public import LeanPool.Hilbert16.Proof.Geometry.OpenIncoming.NominalIncomingAxisArc

/-! # Orientation of the positive incoming chart tangent

Source: §2.3, lines 232–250 and corrected §2.4, lines 265–280.
-/

@[expose] public section

noncomputable section
open Set
namespace Hilbert16.HostCyclicPassage.OpenIncoming
open HostSourceFamily

private theorem inverse_derivatives {H : OpenPartialHomeomorph (ℝ × ℝ) Hilbert16Target.Plane}
    {L : (ℝ × ℝ) →L[ℝ] Hilbert16Target.Plane} {M : Hilbert16Target.Plane →L[ℝ] (ℝ × ℝ)}
    (hz : (0 : ℝ × ℝ) ∈ H.source) (hdH : HasFDerivAt H L 0)
    (hdHi : HasFDerivAt H.symm M (H 0)) :
    (∀ z, M (L z) = z) ∧ ∀ z, L (M z) = z := by
  have hleft : M.comp L = ContinuousLinearMap.id ℝ (ℝ × ℝ) := by
    have he : (fun z ↦ H.symm (H z)) =ᶠ[nhds 0] id := H.eventually_left_inverse hz
    exact ((hdHi.comp 0 hdH).congr_of_eventuallyEq he.symm).unique (hasFDerivAt_id 0)
  have hright : L.comp M = ContinuousLinearMap.id ℝ Hilbert16Target.Plane := by
    have hdH' : HasFDerivAt H L (H.symm (H 0)) := by
      simpa only [H.left_inv hz] using hdH
    have he : (fun z ↦ H (H.symm z)) =ᶠ[nhds (H 0)] id :=
      H.eventually_right_inverse (H.map_source hz)
    exact ((hdH'.comp (H 0) hdHi).congr_of_eventuallyEq he.symm).unique
      (hasFDerivAt_id (H 0))
  exact ⟨fun z ↦ congrArg (fun C : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) ↦ C z) hleft,
    fun z ↦ congrArg (fun C : Hilbert16Target.Plane →L[ℝ] Hilbert16Target.Plane ↦ C z) hright⟩

/-- The positive chart tangent is a positive multiple of the supplied incoming ray.

Source: §2.3 lines 232–250 and corrected §2.4 lines 265–280, expanding the
orientation step for the straightened stable branch.

Proof: let v(p)=DH(k,p,0)(1,0). The smooth local inverse of H makes DH invertible,
so v(p) is nonzero. Differentiate the field conjugacy at zero. The chart field
vanishes there and its stable derivative is (-A(k,p,0),0); the term involving
the second derivative of H therefore vanishes. Thus v(p) is an eigenvector of
DX at the fixed vertex, with negative eigenvalue -A(k,p,0). The supplied incoming
unit ray has negative eigenvalue by LocalData.incoming_rate_neg, and BranchRoute
supplies an eigenvector with positive eigenvalue. These two eigenvectors form a
basis of the plane. Expand v in that basis: the coefficient of the positive
eigenvector is zero because its eigenvalue differs from the negative chart rate.
Consequently v is a nonzero scalar multiple of the incoming unit ray.

At parameter zero nominalIncomingAxisArc places H(k,0,(x,0)) on the terminal
reference arc for x>0. As x tends to zero, its arc parameter tends to 1: the
closed edge is compact and injective, and its only preimage of the vertex is 1.
The regular edge endpoint derivative is nonzero. Its normalized displacement
as r approaches 1 from below is the normalization of -edgePoint'(1), which is
the supplied incoming ray by incoming_direction and ray_unit. The chart's
normalized displacement along x>0 tends to the normalization of v(0). Equality
of these limits makes the scalar multiple positive at zero. Both normalized
tangents and supplied rays are continuous in p. Restrict to the open neighborhood
where their distance is less than 1; opposite unit vectors have distance 2, so
the sign remains positive. Intersect with G.D.parameters. The scalar derivative
of x ↦ H(k,p,(x,0)) is v(p), giving the asserted positive multiple. -/
theorem incomingAxisRay {s : ℕ} {d : HostSourceFamily.Data s} {T : ℝ}
    (hT : 0 < T) {D₀ : HostSectionGaps.Data d T} (G : Geometry D₀)
    (k : Edge s) :
    ∃ W : Set (Parameters s), IsOpen W ∧ (0 : Parameters s) ∈ W ∧
      W ⊆ G.D.parameters ∧ ∀ p ∈ W, ∃ b : ℝ, 0 < b ∧
      HasDerivAt (fun x : ℝ ↦ G.H k p (x, 0))
        (b • (G.D.localData (previous k)).incoming.ray p) 0 :=
  open Filter in by
  classical
  obtain ⟨hu, hv, hs, hbox, hH, hHi, hA, hB, hfield, hin, hout, hquad⟩ := G.charts k
  let box := Ioo (-3 * G.u k) (3 * G.u k) ×ˢ Ioo (-3 * G.v k) (3 * G.v k)
  have hopen : IsOpen box := isOpen_Ioo.prod isOpen_Ioo
  have hz : (0 : ℝ × ℝ) ∈ box := by
    change (-3 * G.u k < 0 ∧ 0 < 3 * G.u k) ∧ (-3 * G.v k < 0 ∧ 0 < 3 * G.v k)
    constructor <;> constructor <;> linarith
  let v := fun p ↦ fderiv ℝ (G.H k p) 0 (1, 0)
  let ray := (G.D.localData (previous k)).incoming.ray
  have hHs (p) (hp : p ∈ G.D.parameters) : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (G.H k p) 0 :=
    (hH.contDiffAt ((G.parameters_open.prod hopen).mem_nhds ⟨hp, hz⟩)).comp 0
      (contDiffAt_const.prodMk contDiffAt_id)
  have hder (p) (hp : p ∈ G.D.parameters) :
      HasDerivAt (fun x : ℝ ↦ G.H k p (x, 0)) (v p) 0 := by
    have ht := (hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) (0 : ℝ))
    simpa only [Function.comp_def, id_eq, v] using
      ((hHs p hp).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0 ht rfl
  -- Pull the supplied ray back by the derivative of the existing inverse chart.
  -- Its unstable coordinate vanishes by the signs of the two rates.
  have hcol (p) (hp : p ∈ G.D.parameters) : ∃ b : ℝ, b ≠ 0 ∧ v p = b • ray p := by
    let H := G.H k p
    let L := fderiv ℝ H 0
    let M := fderiv ℝ H.symm (H 0)
    have hdH := ((hHs p hp).differentiableAt (by simp)).hasFDerivAt
    have hsrc : box ⊆ H.source := (hbox p hp).1
    have hdHi : HasFDerivAt H.symm M (H 0) := by
      have hi : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) H.symm (H '' box) :=
        hHi.comp (contDiff_const.prodMk contDiff_id).contDiffOn
          (fun _ hw ↦ ⟨hp, hw⟩)
      exact ((hi.contDiffAt ((H.isOpen_image_of_subset_source hopen hsrc).mem_nhds
        ⟨0, hz, rfl⟩)).differentiableAt (by simp)).hasFDerivAt
    obtain ⟨hML, hLM⟩ : (∀ z, M (L z) = z) ∧ ∀ z, L (M z) = z :=
      inverse_derivatives (hsrc hz) hdH hdHi
    have hLin : Function.Injective L := fun x y h ↦ by
      simpa only [hML] using congrArg M h
    have hdiag (z : ℝ × ℝ) :
        fderiv ℝ (parameterField d T p) (H 0) (L z) =
          L (-G.A k p 0 * z.1, G.B k p 0 * z.2) := by
      have ht : HasDerivAt (fun t : ℝ ↦ t • z) z 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).smul_const z
      have hAc : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (G.A k p) 0 := (hA.contDiffAt
        ((G.parameters_open.prod hopen).mem_nhds ⟨hp, hz⟩)).comp 0
          (contDiffAt_const.prodMk contDiffAt_id)
      have hBc : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (G.B k p) 0 := (hB.contDiffAt
        ((G.parameters_open.prod hopen).mem_nhds ⟨hp, hz⟩)).comp 0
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
          (fderiv ℝ (parameterField d T p) (H 0)) (H 0) :=
        (((parameterField_contDiff d T).comp (contDiff_const.prodMk contDiff_id)).differentiable
          (by simp) _).hasFDerivAt
      have hdright := hdX.comp_hasDerivAt_of_eq 0
        (hdH.comp_hasDerivAt_of_eq 0 ht (by simp)) (by simp [H])
      have heq : (fun t : ℝ ↦ fderiv ℝ H (t • z)
          (-(t • z).1 * G.A k p (t • z), (t • z).2 * G.B k p (t • z)))
          =ᶠ[nhds 0] (fun t ↦ parameterField d T p (H (t • z))) := by
        filter_upwards [ht.continuousAt.eventually (hopen.mem_nhds (by simpa using hz))] with t ht'
        exact ((hfield p hp).2 (t • z) ht').2.2
      have he := (hdleft.congr_of_eventuallyEq heq.symm).unique hdright
      simpa [Function.comp_def, L, H, mul_comm,
        show ((0 : ℝ), (0 : ℝ)) = (0 : ℝ × ℝ) from rfl] using he.symm
    let B := (G.D.localData (previous k)).incoming
    have hrate := (G.D.localData (previous k)).incoming_rate_neg p hp
    have hEigen : fderiv ℝ (parameterField d T p) (H 0) (ray p) =
        B.rate p • ray p := by
      have he := B.eigenvector p hp
      rw [G.D.incoming_endpoint _ p hp, next_previous] at he
      simpa only [H, (hbox p hp).2.1] using he
    let z := M (ray p)
    have hzray : L z = ray p := hLM _
    have heq : B.rate p • z = (-G.A k p 0 * z.1, G.B k p 0 * z.2) := by
      apply hLin
      rw [map_smul, hzray, ← hEigen, ← hzray, hdiag]
    have hz2 : z.2 = 0 := by
      have he := congrArg Prod.snd heq
      change B.rate p * z.2 = G.B k p 0 * z.2 at he
      have hpos := hs.trans_le (((hfield p hp).2 0 hz).2.1)
      nlinarith
    have hrepr : ray p = z.1 • v p := by
      rw [← hzray]
      have he : z = z.1 • ((1, 0) : ℝ × ℝ) := by ext <;> simp [hz2]
      conv_lhs => rw [he, map_smul]
    have hz1 : z.1 ≠ 0 := by
      intro he
      have hunit : ‖ray p‖ = 1 := B.ray_unit p hp
      rw [hrepr, he, zero_smul, norm_zero] at hunit
      norm_num at hunit
    refine ⟨z.1⁻¹, inv_ne_zero hz1, ?_⟩
    rw [hrepr, smul_smul, inv_mul_cancel₀ hz1, one_smul]
  have hray0 : ray 0 ≠ 0 := by
    intro he
    have hh := (G.D.localData (previous k)).incoming.ray_unit 0 G.zero_mem
    change ‖ray 0‖ = 1 at hh
    simp [he] at hh
  obtain ⟨π, hπ⟩ := exists_normalized_projection (ray 0) hray0
  -- A scalar projection detects orientation; compactness of the embedded closed
  -- edge identifies its endpoint parameter as the positive chart coordinate tends to zero.
  have hpositive : 0 < π (v 0) := by
    let e := previous k
    let c := HostSectionGaps.edgePoint d e
    let C := (ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm
    have hc (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) c t :=
      C.contDiff.contDiffAt.comp t (d.labeling.geometry.edge_smooth e t ht)
    have hc1 := ((hc 1 (by norm_num)).differentiableAt (by simp)).hasDerivAt
    have hfinish : c 1 = G.H k 0 0 := by
      rw [(hbox 0 G.zero_mem).2.1]
      simp only [c, HostSectionGaps.edgePoint, HostSectionGaps.vertexPoint,
        d.labeling.geometry.edge_finish, e, next_previous]
    have hcut : 0 < G.D.incomingCut e :=
      (G.D.sectionPosition_mem e).1.trans (G.D.incomingCut_mem e).1
    have hex (x : ℝ) : ∃ r : Icc (0 : ℝ) 1,
        x ∈ Icc (0 : ℝ) (G.u k) → G.H k 0 (x, 0) = c r := by
      by_cases hx : x ∈ Icc (0 : ℝ) (G.u k)
      · obtain ⟨r, hr, he⟩ := nominalIncomingAxisArc hT G k x hx
        exact ⟨⟨r, hcut.le.trans hr.1, hr.2⟩, fun _ ↦ he⟩
      · exact ⟨⟨1, by norm_num⟩, fun h ↦ (hx h).elim⟩
    choose r hr using hex
    have hevent : ∀ᶠ x in nhdsWithin (0 : ℝ) (Ioi 0), x ∈ Icc (0 : ℝ) (G.u k) := by
      filter_upwards [self_mem_nhdsWithin,
        (eventually_lt_nhds hu).filter_mono nhdsWithin_le_nhds] with x hx hxu
      exact ⟨le_of_lt hx, hxu.le⟩
    have hccont : Continuous (fun t : Icc (0 : ℝ) 1 ↦ c t) :=
      continuousOn_iff_continuous_domRestrict.mp
        (fun t ht ↦ (hc t ht).continuousAt.continuousWithinAt)
    have hcinj : Function.Injective (fun t : Icc (0 : ℝ) 1 ↦ c t) := by
      intro a b hab
      apply Subtype.ext
      exact d.labeling.geometry.edge_injective e a.property b.property (C.injective hab)
    have hrsub : Tendsto r (nhdsWithin (0 : ℝ) (Ioi 0))
      (nhds (⟨1, by norm_num⟩ : Icc (0 : ℝ) 1)) := by
      apply (hccont.isClosedEmbedding hcinj).tendsto_nhds_iff.mpr
      have hh : Tendsto (fun x : ℝ ↦ G.H k 0 (x, 0)) (nhdsWithin 0 (Ioi 0)) (nhds (G.H k 0 0)) :=
        (hder 0 G.zero_mem).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      rw [← hfinish] at hh
      apply hh.congr'
      filter_upwards [hevent] with x hx
      exact hr x hx
    have hrlim : Tendsto (fun x ↦ (r x : ℝ)) (nhdsWithin (0 : ℝ) (Ioi 0)) (nhds 1) :=
      continuous_subtypeVal.continuousAt.tendsto.comp hrsub
    obtain ⟨a, ha, haray⟩ := G.D.incoming_direction e 0 G.zero_mem
    have hcneg : π (deriv c 1) < 0 := by
      have he := congrArg π haray
      change π (ray 0) = π (a • (-deriv c 1)) at he
      rw [hπ, map_smul, map_neg, smul_eq_mul] at he
      nlinarith
    have hcπ := π.hasFDerivAt.comp_hasDerivAt 1 hc1
    have hsl := hcπ.tendsto_slope.eventually (Iio_mem_nhds hcneg)
    rw [eventually_nhdsWithin_iff] at hsl
    have hnonneg : ∀ᶠ x in nhdsWithin (0 : ℝ) (Ioi 0),
        0 ≤ π (G.H k 0 (x, 0)) - π (G.H k 0 0) := by
      filter_upwards [hrlim.eventually hsl, hevent] with x hx hxu
      rw [hr x hxu, ← hfinish]
      by_cases he : (r x : ℝ) = 1
      · simp [he]
      · have hq := hx (show (r x : ℝ) ∈ ({1} : Set ℝ)ᶜ from he)
        simp only [slope_def_field, Function.comp_def] at hq
        have hlt : (r x : ℝ) - 1 < 0 := sub_neg.mpr (lt_of_le_of_ne (r x).property.2 he)
        have hh := (div_lt_iff_of_neg hlt).mp hq
        simpa only [zero_mul] using hh.le
    have hvπ := π.hasFDerivAt.comp_hasDerivAt 0 (hder 0 G.zero_mem)
    have hge : 0 ≤ π (v 0) :=
      derivative_nonneg_of_right_displacement hvπ hnonneg
    obtain ⟨b, hb, he⟩ := hcol 0 G.zero_mem
    have hvb : π (v 0) = b := by rw [he, map_smul, hπ, smul_eq_mul, mul_one]
    exact lt_of_le_of_ne hge (by rw [hvb]; exact Ne.symm hb)
  have hvcont : ContinuousOn v G.D.parameters := by
    intro p hp
    have hh : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
        (fun z : Parameters s × (ℝ × ℝ) ↦ G.H k z.1 z.2) (p, 0) :=
      hH.contDiffAt ((G.parameters_open.prod hopen).mem_nhds ⟨hp, hz⟩)
    have hd : ContinuousAt (fun p ↦ fderiv ℝ (G.H k p) 0) p :=
      (hh.fderiv (m := 0) contDiffAt_const (by simp)).continuousAt
    exact (hd.clm_apply continuousAt_const).continuousWithinAt
  have hrcont : ContinuousOn ray G.D.parameters :=
    (G.D.localData (previous k)).incoming.ray_continuous
  exact exists_positive_ray_neighborhood G.D.parameters G.parameters_open 0 G.zero_mem
    (fun p x ↦ G.H k p (x, 0)) v ray π hvcont hrcont hpositive (by rw [hπ]; norm_num) hcol
    (fun p hp ↦ hder p hp)

end Hilbert16.HostCyclicPassage.OpenIncoming
