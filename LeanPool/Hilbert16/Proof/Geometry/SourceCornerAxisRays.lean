/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import LeanPool.Hilbert16.Proof.Geometry.HostNominalSaddleChartData
public import LeanPool.Hilbert16.Proof.Geometry.HostSourceSmoothness
public import LeanPool.Hilbert16.Proof.Geometry.HostCornerOrientation

/-! # Positive eigenrays of a supplied exact source corner chart
Source: manuscript §§2.3–2.4, lines 232–274; PROOF_ROUTE Section 2 items 4–5.
-/

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace Hilbert16
open HostSourceFamily HostSectionGaps HostCyclicPassage

private theorem saddle_axis_derivative_coordinates {s : ℕ}
    (d : HostSourceFamily.Data s) (T : ℝ) {D₀ : HostSectionGaps.Data d T} {k : Edge s}
    (C : HostNominalSaddleChartData D₀ k) (p : Parameters s) (hp : p ∈ C.W)
    (hHs : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (C.H p) 0) :
    let H := C.H p
    let L := fderiv ℝ H 0
    let M := fderiv ℝ H.symm (H 0)
    (∀ z, M (L z) = z) ∧ (∀ z, L (M z) = z) ∧
    (∀ z : ℝ × ℝ, fderiv ℝ (parameterField d T p) (H 0) (L z) =
      L (-C.A p 0 * z.1, C.B p 0 * z.2)) := by
  obtain ⟨hW, _, _, hradius, _, hbox, _, hHi, hA, hB, hfield, _⟩ := C.valid
  let box := Ioo (-C.radius) C.radius ×ˢ Ioo (-C.radius) C.radius
  have hopen : IsOpen box := isOpen_Ioo.prod isOpen_Ioo
  have hz : (0 : ℝ × ℝ) ∈ box := by
    change (-C.radius < 0 ∧ 0 < C.radius) ∧ (-C.radius < 0 ∧ 0 < C.radius)
    constructor <;> constructor <;> linarith
  let H := C.H p
  let L := fderiv ℝ H 0
  let M := fderiv ℝ H.symm (H 0)
  have hdH := (hHs.differentiableAt (by simp)).hasFDerivAt
  have hsrc : box ⊆ H.source := (hbox p hp).1
  have hdHi : HasFDerivAt H.symm M (H 0) := by
    have hi : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) H.symm (H '' box) :=
      hHi.comp (contDiff_const.prodMk contDiff_id).contDiffOn
        (fun _ hw ↦ ⟨hp, hw⟩)
    exact ((hi.contDiffAt ((H.isOpen_image_of_subset_source hopen hsrc).mem_nhds
      ⟨0, hz, rfl⟩)).differentiableAt (by simp)).hasFDerivAt
  have hleft : M.comp L = ContinuousLinearMap.id ℝ (ℝ × ℝ) := by
    have he : (fun z ↦ H.symm (H z)) =ᶠ[nhds 0] id :=
      H.eventually_left_inverse (hsrc hz)
    exact ((hdHi.comp 0 hdH).congr_of_eventuallyEq he.symm).unique (hasFDerivAt_id 0)
  have hright : L.comp M = ContinuousLinearMap.id ℝ Hilbert16Target.Plane := by
    have hdH' : HasFDerivAt H L (H.symm (H 0)) := by
      simpa only [H.left_inv (hsrc hz)] using hdH
    have he : (fun z ↦ H (H.symm z)) =ᶠ[nhds (H 0)] id :=
      H.eventually_right_inverse (H.map_source (hsrc hz))
    exact ((hdH'.comp (H 0) hdHi).congr_of_eventuallyEq he.symm).unique
      (hasFDerivAt_id (H 0))
  have hML (z : ℝ × ℝ) : M (L z) = z :=
    congrArg (fun C : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) ↦ C z) hleft
  have hLM (z : Hilbert16Target.Plane) : L (M z) = z :=
    congrArg (fun C : Hilbert16Target.Plane →L[ℝ] Hilbert16Target.Plane ↦ C z) hright
  have hdiag (z : ℝ × ℝ) :
      fderiv ℝ (parameterField d T p) (H 0) (L z) =
        L (-C.A p 0 * z.1, C.B p 0 * z.2) := by
    have ht : HasDerivAt (fun t : ℝ ↦ t • z) z 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const z
    have hAc : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (C.A p) 0 := (hA.contDiffAt
      ((hW.prod hopen).mem_nhds ⟨hp, hz⟩)).comp 0
        (contDiffAt_const.prodMk contDiffAt_id)
    have hBc : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (C.B p) 0 := (hB.contDiffAt
      ((hW.prod hopen).mem_nhds ⟨hp, hz⟩)).comp 0
        (contDiffAt_const.prodMk contDiffAt_id)
    have hdA := (hAc.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0 ht (by simp)
    have hdB := (hBc.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0 ht (by simp)
    have ht1 : HasDerivAt (fun t : ℝ ↦ (t • z).1) z.1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).mul_const z.1
    have ht2 : HasDerivAt (fun t : ℝ ↦ (t • z).2) z.2 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).mul_const z.2
    have hvec := (ht1.neg.mul hdA).prodMk (ht2.mul hdB)
    have hDL := (hHs.fderiv_right (m := 1) (by simp)).differentiableAt
      (by simp) |>.hasFDerivAt.comp_hasDerivAt_of_eq 0 ht (by simp)
    have hdleft := hDL.clm_apply hvec
    have hdX : HasFDerivAt (parameterField d T p)
        (fderiv ℝ (parameterField d T p) (H 0)) (H 0) :=
      (((parameterField_contDiff d T).comp (contDiff_const.prodMk contDiff_id)).differentiable
        (by simp) _).hasFDerivAt
    have hdright := hdX.comp_hasDerivAt_of_eq 0
      (hdH.comp_hasDerivAt_of_eq 0 ht (by simp)) (by simp [H])
    have heq : (fun t : ℝ ↦ fderiv ℝ H (t • z)
        (-(t • z).1 * C.A p (t • z), (t • z).2 * C.B p (t • z)))
        =ᶠ[nhds 0] (fun t ↦ parameterField d T p (H (t • z))) := by
      filter_upwards [ht.continuousAt.eventually (hopen.mem_nhds (by simpa using hz))] with t ht'
      exact ((hfield p hp).2 (t • z) ht').2.2
    have he := (hdleft.congr_of_eventuallyEq heq.symm).unique hdright
    simpa [Function.comp_def, L, H, mul_comm,
      show ((0 : ℝ), (0 : ℝ)) = (0 : ℝ × ℝ) from rfl] using he.symm
  exact ⟨hML, hLM, hdiag⟩

private theorem incoming_axis_positive_ray {s : ℕ} (d : HostSourceFamily.Data s)
    (T : ℝ) (D₀ : HostSectionGaps.Data d T) (k : Edge s)
    (C : HostNominalSaddleChartData D₀ k)
    (hin : ∀ a ∈ Ioo 0 C.radius, C.H 0 (a, 0) ∈
      edgePoint d (previous k) '' Ioo (D₀.incomingCut (previous k)) 1) :
    ∀ᶠ p in 𝓝 (0 : Parameters s),
      ∃ b : ℝ, 0 < b ∧ HasDerivAt (fun x : ℝ ↦ C.H p (x, 0))
        (b • (D₀.localData (previous k)).incoming.ray p) 0 := by
  classical
  obtain ⟨hW, h0, hWD, hradius, hs, hbox, hH, _, _, _, hfield, _⟩ := C.valid
  let box := Ioo (-C.radius) C.radius ×ˢ Ioo (-C.radius) C.radius
  have hopen : IsOpen box := isOpen_Ioo.prod isOpen_Ioo
  have hz : (0 : ℝ × ℝ) ∈ box := by
    change (-C.radius < 0 ∧ 0 < C.radius) ∧ (-C.radius < 0 ∧ 0 < C.radius)
    constructor <;> constructor <;> linarith
  let v := fun p ↦ fderiv ℝ (C.H p) 0 (1, 0)
  let ray := (D₀.localData (previous k)).incoming.ray
  have hHs (p) (hp : p ∈ C.W) : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (C.H p) 0 :=
    (hH.contDiffAt ((hW.prod hopen).mem_nhds ⟨hp, hz⟩)).comp 0
      (contDiffAt_const.prodMk contDiffAt_id)
  have hder (p) (hp : p ∈ C.W) :
      HasDerivAt (fun x : ℝ ↦ C.H p (x, 0)) (v p) 0 := by
    have ht := (hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) (0 : ℝ))
    simpa only [Function.comp_def, id_eq, v] using
      ((hHs p hp).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0 ht rfl
  -- Pull the supplied ray back by the derivative of the existing inverse chart.
  -- Its unstable coordinate vanishes by the signs of the two rates.
  have hcol (p) (hp : p ∈ C.W) : ∃ b : ℝ, b ≠ 0 ∧ v p = b • ray p := by
    let H := C.H p
    let L := fderiv ℝ H 0
    let M := fderiv ℝ H.symm (H 0)
    obtain ⟨hML, hLM, hdiag⟩ := saddle_axis_derivative_coordinates d T C p hp (hHs p hp)
    have hLin : Function.Injective L := fun x y h ↦ by
      exact (hML x).symm.trans ((congrArg M h).trans (hML y))
    let B := (D₀.localData (previous k)).incoming
    have hrate := (D₀.localData (previous k)).incoming_rate_neg p (hWD hp)
    have hEigen : fderiv ℝ (parameterField d T p) (H 0) (ray p) =
        B.rate p • ray p := by
      have he := B.eigenvector p (hWD hp)
      rw [D₀.incoming_endpoint _ p (hWD hp), next_previous] at he
      simpa only [H, (hbox p hp).2] using he
    let z := M (ray p)
    have hzray : L z = ray p := hLM _
    have heq : B.rate p • z = (-C.A p 0 * z.1, C.B p 0 * z.2) := by
      apply hLin
      rw [map_smul, hzray, ← hEigen, ← hzray, hdiag]
    have hz2 : z.2 = 0 := by
      have he := congrArg Prod.snd heq
      change B.rate p * z.2 = C.B p 0 * z.2 at he
      have hpos := hs.trans_le (((hfield p hp).2 0 hz).2.1)
      nlinarith
    have hrepr : ray p = z.1 • v p := by
      rw [← hzray]
      have he : z = z.1 • ((1, 0) : ℝ × ℝ) := by ext <;> simp [hz2]
      conv_lhs => rw [he, map_smul]
    have hz1 : z.1 ≠ 0 := by
      intro he
      have hunit : ‖ray p‖ = 1 := B.ray_unit p (hWD hp)
      rw [hrepr, he, zero_smul, norm_zero] at hunit
      norm_num at hunit
    refine ⟨z.1⁻¹, inv_ne_zero hz1, ?_⟩
    rw [hrepr, smul_smul, inv_mul_cancel₀ hz1, one_smul]
  have hray0 : ray 0 ≠ 0 := by
    intro he
    have hh := (D₀.localData (previous k)).incoming.ray_unit 0 (hWD h0)
    change ‖ray 0‖ = 1 at hh
    simp [he] at hh
  obtain ⟨i, hi⟩ : ∃ i : Fin 2, ray 0 i ≠ 0 := by
    by_contra! he
    exact hray0 (funext he)
  let π : Hilbert16Target.Plane →L[ℝ] ℝ :=
    (ray 0 i)⁻¹ • ContinuousLinearMap.proj i
  have hπ : π (ray 0) = 1 := by simp [π, hi]
  -- A scalar projection detects orientation; compactness of the embedded closed
  -- edge identifies its endpoint parameter as the positive chart coordinate tends to zero.
  have hpositive : 0 < π (v 0) := by
    let e := previous k
    let c := HostSectionGaps.edgePoint d e
    let E := (ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm
    have hc (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) c t :=
      E.contDiff.contDiffAt.comp t (d.labeling.geometry.edge_smooth e t ht)
    have hc1 := ((hc 1 (by norm_num)).differentiableAt (by simp)).hasDerivAt
    have hfinish : c 1 = C.H 0 0 := by
      rw [(hbox 0 h0).2]
      simp only [c, HostSectionGaps.edgePoint, HostSectionGaps.vertexPoint,
        d.labeling.geometry.edge_finish, e, next_previous]
    have hcut : 0 < D₀.incomingCut e :=
      (D₀.sectionPosition_mem e).1.trans (D₀.incomingCut_mem e).1
    have hex (x : ℝ) : ∃ r : Icc (0 : ℝ) 1,
        x ∈ Ioo (0 : ℝ) C.radius → C.H 0 (x, 0) = c r := by
      by_cases hx : x ∈ Ioo (0 : ℝ) C.radius
      · obtain ⟨r, hr, he⟩ := hin x hx
        exact ⟨⟨r, hcut.le.trans hr.1.le, hr.2.le⟩, fun _ ↦ he.symm⟩
      · exact ⟨⟨1, by norm_num⟩, fun h ↦ (hx h).elim⟩
    choose r hr using hex
    have hevent : ∀ᶠ x in nhdsWithin (0 : ℝ) (Ioi 0), x ∈ Ioo (0 : ℝ) C.radius := by
      filter_upwards [self_mem_nhdsWithin,
        (eventually_lt_nhds hradius).filter_mono nhdsWithin_le_nhds] with x hx hxu
      exact ⟨hx, hxu⟩
    have hccont : Continuous (fun t : Icc (0 : ℝ) 1 ↦ c t) :=
      continuousOn_iff_continuous_domRestrict.mp
        (fun t ht ↦ (hc t ht).continuousAt.continuousWithinAt)
    have hcinj : Function.Injective (fun t : Icc (0 : ℝ) 1 ↦ c t) := by
      intro a b hab
      apply Subtype.ext
      exact d.labeling.geometry.edge_injective e a.property b.property (E.injective hab)
    have hrsub : Tendsto r (nhdsWithin (0 : ℝ) (Ioi 0)) (nhds (⟨1, by norm_num⟩ : Icc (0 : ℝ)
      1)) := by
      apply (hccont.isClosedEmbedding hcinj).tendsto_nhds_iff.mpr
      have hh : Tendsto (fun x : ℝ ↦ C.H 0 (x, 0)) (nhdsWithin 0 (Ioi 0)) (nhds (C.H 0 0)) :=
        (hder 0 h0).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      rw [← hfinish] at hh
      apply hh.congr'
      filter_upwards [hevent] with x hx
      exact hr x hx
    have hrlim : Tendsto (fun x ↦ (r x : ℝ)) (nhdsWithin (0 : ℝ) (Ioi 0)) (nhds 1) :=
      continuous_subtype_val.continuousAt.tendsto.comp hrsub
    obtain ⟨a, ha, haray⟩ := D₀.incoming_direction e 0 (hWD h0)
    have hcneg : π (deriv c 1) < 0 := by
      have he := congrArg π haray
      change π (ray 0) = π (a • (-deriv c 1)) at he
      rw [hπ, map_smul, map_neg, smul_eq_mul] at he
      nlinarith
    have hcπ := π.hasFDerivAt.comp_hasDerivAt 1 hc1
    have hsl := hcπ.tendsto_slope.eventually (Iio_mem_nhds hcneg)
    rw [eventually_nhdsWithin_iff] at hsl
    have hnonneg : ∀ᶠ x in nhdsWithin (0 : ℝ) (Ioi 0),
        0 ≤ π (C.H 0 (x, 0)) - π (C.H 0 0) := by
      filter_upwards [hrlim.eventually hsl, hevent] with x hx hxu
      rw [hr x hxu, ← hfinish]
      by_cases he : (r x : ℝ) = 1
      · simp [he]
      · have hq := hx (show (r x : ℝ) ∈ ({1} : Set ℝ)ᶜ from he)
        simp only [slope_def_field, Function.comp_def] at hq
        have hlt : (r x : ℝ) - 1 < 0 := sub_neg.mpr (lt_of_le_of_ne (r x).property.2 he)
        have hh := (div_lt_iff_of_neg hlt).mp hq
        simpa only [zero_mul] using hh.le
    have hvπ := π.hasFDerivAt.comp_hasDerivAt 0 (hder 0 h0)
    have hge : 0 ≤ π (v 0) := by
      apply ge_of_tendsto hvπ.tendsto_slope_zero_right
      filter_upwards [hnonneg, self_mem_nhdsWithin] with x hx hxp
      simp only [zero_add, smul_eq_mul, Function.comp_def]
      exact mul_nonneg (inv_nonneg.mpr (le_of_lt hxp)) hx
    obtain ⟨b, hb, he⟩ := hcol 0 h0
    have hvb : π (v 0) = b := by rw [he, map_smul, hπ, smul_eq_mul, mul_one]
    exact lt_of_le_of_ne hge (by rw [hvb]; exact Ne.symm hb)
  have hvcont : ContinuousOn v C.W := by
    intro p hp
    have hh : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
        (fun z : Parameters s × (ℝ × ℝ) ↦ C.H z.1 z.2) (p, 0) :=
      hH.contDiffAt ((hW.prod hopen).mem_nhds ⟨hp, hz⟩)
    have hd : ContinuousAt (fun p ↦ fderiv ℝ (C.H p) 0) p :=
      (hh.fderiv (m := 0) contDiffAt_const (by simp)).continuousAt
    exact (hd.clm_apply continuousAt_const).continuousWithinAt
  have hrcont : ContinuousOn ray C.W :=
    (D₀.localData (previous k)).incoming.ray_continuous.mono hWD
  have hev : ∀ᶠ p in 𝓝 (0 : Parameters s),
      p ∈ C.W ∧ 0 < π (v p) ∧ 0 < π (ray p) := by
    have hv0 := (π.continuous.comp_continuousOn hvcont).continuousAt (hW.mem_nhds h0)
    have hr0 := (π.continuous.comp_continuousOn hrcont).continuousAt (hW.mem_nhds h0)
    filter_upwards [hW.mem_nhds h0, hv0.eventually (Ioi_mem_nhds hpositive),
      hr0.eventually (Ioi_mem_nhds (show 0 < π (ray 0) by rw [hπ]; norm_num))]
      with p hp hv hr
    exact ⟨hp, hv, hr⟩
  filter_upwards [hev] with p hp
  obtain ⟨b, _, hb⟩ := hcol p hp.1
  refine ⟨b, ?_, by rw [← hb]; exact hder p hp.1⟩
  have he := hp.2.1
  rw [hb, map_smul, smul_eq_mul] at he
  exact pos_of_mul_pos_left he (le_of_lt hp.2.2)

private theorem outgoing_axis_positive_ray {s : ℕ} (d : HostSourceFamily.Data s)
    (T : ℝ) (D₀ : HostSectionGaps.Data d T) (k : Edge s)
    (C : HostNominalSaddleChartData D₀ k)
    (hout : ∀ a ∈ Ioo 0 C.radius, C.H 0 (0, a) ∈
      edgePoint d k '' Ioo 0 (D₀.outgoingCut k)) :
    ∀ᶠ p in 𝓝 (0 : Parameters s),
      ∃ b : ℝ, 0 < b ∧ HasDerivAt (fun x : ℝ ↦ C.H p (0, x))
        (b • (D₀.localData k).outgoing.ray p) 0 := by
  classical
  obtain ⟨hW, h0, hWD, hradius, hs, hbox, hH, _, _, _, hfield, _⟩ := C.valid
  let box := Ioo (-C.radius) C.radius ×ˢ Ioo (-C.radius) C.radius
  have hopen : IsOpen box := isOpen_Ioo.prod isOpen_Ioo
  have hz : (0 : ℝ × ℝ) ∈ box := by
    change (-C.radius < 0 ∧ 0 < C.radius) ∧ (-C.radius < 0 ∧ 0 < C.radius)
    constructor <;> constructor <;> linarith
  let v := fun p ↦ fderiv ℝ (C.H p) 0 (0, 1)
  let ray := (D₀.localData k).outgoing.ray
  have hHs (p) (hp : p ∈ C.W) : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (C.H p) 0 :=
    (hH.contDiffAt ((hW.prod hopen).mem_nhds ⟨hp, hz⟩)).comp 0
      (contDiffAt_const.prodMk contDiffAt_id)
  have hder (p) (hp : p ∈ C.W) :
      HasDerivAt (fun x : ℝ ↦ C.H p (0, x)) (v p) 0 := by
    have ht := (hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk (hasDerivAt_id (0 : ℝ))
    simpa only [Function.comp_def, id_eq, v] using
      ((hHs p hp).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0 ht rfl
  -- Pull the supplied ray back by the derivative of the existing inverse chart.
  -- Its stable coordinate vanishes by the signs of the two rates.
  have hcol (p) (hp : p ∈ C.W) : ∃ b : ℝ, b ≠ 0 ∧ v p = b • ray p := by
    let H := C.H p
    let L := fderiv ℝ H 0
    let M := fderiv ℝ H.symm (H 0)
    obtain ⟨hML, hLM, hdiag⟩ := saddle_axis_derivative_coordinates d T C p hp (hHs p hp)
    have hLin : Function.Injective L := fun x y h ↦ by
      exact (hML x).symm.trans ((congrArg M h).trans (hML y))
    let B := (D₀.localData k).outgoing
    have hrate := (D₀.localData k).outgoing_rate_pos p (hWD hp)
    have hEigen : fderiv ℝ (parameterField d T p) (H 0) (ray p) =
        B.rate p • ray p := by
      have he := B.eigenvector p (hWD hp)
      rw [D₀.outgoing_endpoint _ p (hWD hp)] at he
      simpa only [H, (hbox p hp).2] using he
    let z := M (ray p)
    have hzray : L z = ray p := hLM _
    have heq : B.rate p • z = (-C.A p 0 * z.1, C.B p 0 * z.2) := by
      apply hLin
      rw [map_smul, hzray, ← hEigen, ← hzray, hdiag]
    have hz1 : z.1 = 0 := by
      have he := congrArg Prod.fst heq
      change B.rate p * z.1 = -C.A p 0 * z.1 at he
      have hpos := hs.trans_le (((hfield p hp).2 0 hz).1)
      nlinarith
    have hrepr : ray p = z.2 • v p := by
      rw [← hzray]
      have he : z = z.2 • ((0, 1) : ℝ × ℝ) := by ext <;> simp [hz1]
      conv_lhs => rw [he, map_smul]
    have hz2 : z.2 ≠ 0 := by
      intro he
      have hunit : ‖ray p‖ = 1 := B.ray_unit p (hWD hp)
      rw [hrepr, he, zero_smul, norm_zero] at hunit
      norm_num at hunit
    refine ⟨z.2⁻¹, inv_ne_zero hz2, ?_⟩
    rw [hrepr, smul_smul, inv_mul_cancel₀ hz2, one_smul]
  have hray0 : ray 0 ≠ 0 := by
    intro he
    have hh := (D₀.localData k).outgoing.ray_unit 0 (hWD h0)
    change ‖ray 0‖ = 1 at hh
    simp [he] at hh
  obtain ⟨i, hi⟩ : ∃ i : Fin 2, ray 0 i ≠ 0 := by
    by_contra! he
    exact hray0 (funext he)
  let π : Hilbert16Target.Plane →L[ℝ] ℝ :=
    (ray 0 i)⁻¹ • ContinuousLinearMap.proj i
  have hπ : π (ray 0) = 1 := by simp [π, hi]
  -- A scalar projection detects orientation; compactness of the embedded closed
  -- edge identifies its endpoint parameter as the positive chart coordinate tends to zero.
  have hpositive : 0 < π (v 0) := by
    let e := k
    let c := HostSectionGaps.edgePoint d e
    let E := (ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm
    have hc (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) c t :=
      E.contDiff.contDiffAt.comp t (d.labeling.geometry.edge_smooth e t ht)
    have hc0 := ((hc 0 (by norm_num)).differentiableAt (by simp)).hasDerivAt
    have hstart : c 0 = C.H 0 0 := by
      rw [(hbox 0 h0).2]
      simp only [c, HostSectionGaps.edgePoint, HostSectionGaps.vertexPoint,
        d.labeling.geometry.edge_start, e]
    have hcut : D₀.outgoingCut e < 1 :=
      (D₀.outgoingCut_mem e).2.trans (D₀.sectionPosition_mem e).2
    have hex (x : ℝ) : ∃ r : Icc (0 : ℝ) 1,
        x ∈ Ioo (0 : ℝ) C.radius → C.H 0 (0, x) = c r := by
      by_cases hx : x ∈ Ioo (0 : ℝ) C.radius
      · obtain ⟨r, hr, he⟩ := hout x hx
        exact ⟨⟨r, hr.1.le, hr.2.le.trans hcut.le⟩, fun _ ↦ he.symm⟩
      · exact ⟨⟨0, by norm_num⟩, fun h ↦ (hx h).elim⟩
    choose r hr using hex
    have hevent : ∀ᶠ x in nhdsWithin (0 : ℝ) (Ioi 0), x ∈ Ioo (0 : ℝ) C.radius := by
      filter_upwards [self_mem_nhdsWithin,
        (eventually_lt_nhds hradius).filter_mono nhdsWithin_le_nhds] with x hx hxu
      exact ⟨hx, hxu⟩
    have hccont : Continuous (fun t : Icc (0 : ℝ) 1 ↦ c t) :=
      continuousOn_iff_continuous_domRestrict.mp
        (fun t ht ↦ (hc t ht).continuousAt.continuousWithinAt)
    have hcinj : Function.Injective (fun t : Icc (0 : ℝ) 1 ↦ c t) := by
      intro a b hab
      apply Subtype.ext
      exact d.labeling.geometry.edge_injective e a.property b.property (E.injective hab)
    have hrsub : Tendsto r (nhdsWithin (0 : ℝ) (Ioi 0)) (nhds (⟨0, by norm_num⟩ : Icc (0 : ℝ)
      1)) := by
      apply (hccont.isClosedEmbedding hcinj).tendsto_nhds_iff.mpr
      have hh : Tendsto (fun x : ℝ ↦ C.H 0 (0, x)) (nhdsWithin 0 (Ioi 0)) (nhds (C.H 0 0)) :=
        (hder 0 h0).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      rw [← hstart] at hh
      apply hh.congr'
      filter_upwards [hevent] with x hx
      exact hr x hx
    have hrlim : Tendsto (fun x ↦ (r x : ℝ)) (nhdsWithin (0 : ℝ) (Ioi 0)) (nhds 0) :=
      continuous_subtype_val.continuousAt.tendsto.comp hrsub
    obtain ⟨a, ha, haray⟩ := D₀.outgoing_direction e 0 (hWD h0)
    have hcpos : 0 < π (deriv c 0) := by
      have he := congrArg π haray
      change π (ray 0) = π (a • deriv c 0) at he
      rw [hπ, map_smul, smul_eq_mul] at he
      nlinarith
    have hcπ := π.hasFDerivAt.comp_hasDerivAt 0 hc0
    have hsl := hcπ.tendsto_slope.eventually (Ioi_mem_nhds hcpos)
    rw [eventually_nhdsWithin_iff] at hsl
    have hnonneg : ∀ᶠ x in nhdsWithin (0 : ℝ) (Ioi 0),
        0 ≤ π (C.H 0 (0, x)) - π (C.H 0 0) := by
      filter_upwards [hrlim.eventually hsl, hevent] with x hx hxu
      rw [hr x hxu, ← hstart]
      by_cases he : (r x : ℝ) = 0
      · simp [he]
      · have hq := hx (show (r x : ℝ) ∈ ({0} : Set ℝ)ᶜ from he)
        simp only [slope_def_field, Function.comp_def] at hq
        have hlt : 0 < (r x : ℝ) - 0 := by
          simpa using lt_of_le_of_ne (r x).property.1 (Ne.symm he)
        have hh := (lt_div_iff₀ hlt).mp hq
        simpa only [zero_mul] using hh.le
    have hvπ := π.hasFDerivAt.comp_hasDerivAt 0 (hder 0 h0)
    have hge : 0 ≤ π (v 0) := by
      apply ge_of_tendsto hvπ.tendsto_slope_zero_right
      filter_upwards [hnonneg, self_mem_nhdsWithin] with x hx hxp
      simp only [zero_add, smul_eq_mul, Function.comp_def]
      exact mul_nonneg (inv_nonneg.mpr (le_of_lt hxp)) hx
    obtain ⟨b, hb, he⟩ := hcol 0 h0
    have hvb : π (v 0) = b := by rw [he, map_smul, hπ, smul_eq_mul, mul_one]
    exact lt_of_le_of_ne hge (by rw [hvb]; exact Ne.symm hb)
  have hvcont : ContinuousOn v C.W := by
    intro p hp
    have hh : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
        (fun z : Parameters s × (ℝ × ℝ) ↦ C.H z.1 z.2) (p, 0) :=
      hH.contDiffAt ((hW.prod hopen).mem_nhds ⟨hp, hz⟩)
    have hd : ContinuousAt (fun p ↦ fderiv ℝ (C.H p) 0) p :=
      (hh.fderiv (m := 0) contDiffAt_const (by simp)).continuousAt
    exact (hd.clm_apply continuousAt_const).continuousWithinAt
  have hrcont : ContinuousOn ray C.W :=
    (D₀.localData k).outgoing.ray_continuous.mono hWD
  have hev : ∀ᶠ p in 𝓝 (0 : Parameters s),
      p ∈ C.W ∧ 0 < π (v p) ∧ 0 < π (ray p) := by
    have hv0 := (π.continuous.comp_continuousOn hvcont).continuousAt (hW.mem_nhds h0)
    have hr0 := (π.continuous.comp_continuousOn hrcont).continuousAt (hW.mem_nhds h0)
    filter_upwards [hW.mem_nhds h0, hv0.eventually (Ioi_mem_nhds hpositive),
      hr0.eventually (Ioi_mem_nhds (show 0 < π (ray 0) by rw [hπ]; norm_num))]
      with p hp hv hr
    exact ⟨hp, hv, hr⟩
  filter_upwards [hev] with p hp
  obtain ⟨b, _, hb⟩ := hcol p hp.1
  refine ⟨b, ?_, by rw [← hb]; exact hder p hp.1⟩
  have he := hp.2.1
  rw [hb, map_smul, smul_eq_mul] at he
  exact pos_of_mul_pos_left he (le_of_lt hp.2.2)

/-- Both positive chart tangents point along the supplied incident unit rays near zero.

Source: manuscript §§2.3–2.4, lines 232–274; PROOF_ROUTE Section 2 items 4–5.
DAG: G11_SourceCornerAxisRays.

Proof: differentiate the smooth local inverse identities to obtain mutually inverse
linear maps L=DH(p,0) and M=DH(p)⁻¹(H(p,0)). Differentiate the exact field conjugacy
along t*z at zero; since the chart field vanishes there, this gives
DX(H(p,0))(Lz)=L(-A(p,0)z₁,B(p,0)z₂). Pull each supplied unit eigenray back by M.
The negative incoming eigenvalue and B>0 force the second coordinate to vanish;
the positive outgoing eigenvalue and A>0 force the first to vanish. The remaining
coordinate is nonzero, because the ray has norm one, so each tangent is a nonzero
multiple of the corresponding ray.

Choose a coordinate projection taking value one on each nominal ray. The hypotheses
hin and hout place small positive axis coordinates on the specified open incident
edge arcs. The closed edge parametrization is a continuous injection from a compact
interval and hence an embedding. Its inverse implies that the corresponding edge
parameters tend to 1 for the incoming axis and 0 for the outgoing axis. The supplied
edge-direction identities give a negative projected incoming endpoint derivative
and a positive projected outgoing endpoint derivative. Their difference quotients
therefore give nonnegative projected chart displacement. The right derivative of
the chart axis has nonnegative projection too, and its nonzero collinearity coefficient
makes that projection strictly positive. Joint smoothness of H and continuity of
the supplied rays keep both projections positive near zero. Collinearity then forces
both multipliers to remain positive. -/
theorem sourceCornerAxisRays {s : ℕ} (d : HostSourceFamily.Data s)
    (T : ℝ) (D₀ : HostSectionGaps.Data d T) (k : Edge s)
    (C : HostNominalSaddleChartData D₀ k)
    (hin : ∀ a ∈ Ioo 0 C.radius, C.H 0 (a, 0) ∈
      edgePoint d (previous k) '' Ioo (D₀.incomingCut (previous k)) 1)
    (hout : ∀ a ∈ Ioo 0 C.radius, C.H 0 (0, a) ∈
      edgePoint d k '' Ioo 0 (D₀.outgoingCut k)) :
    ∀ᶠ p in 𝓝 (0 : Parameters s),
      (∃ b : ℝ, 0 < b ∧ HasDerivAt (fun x : ℝ ↦ C.H p (x, 0))
        (b • (D₀.localData (previous k)).incoming.ray p) 0) ∧
      (∃ b : ℝ, 0 < b ∧ HasDerivAt (fun x : ℝ ↦ C.H p (0, x))
        (b • (D₀.localData k).outgoing.ray p) 0) := by
  exact (incoming_axis_positive_ray d T D₀ k C hin).and
    (outgoing_axis_positive_ray d T D₀ k C hout)

end Hilbert16
