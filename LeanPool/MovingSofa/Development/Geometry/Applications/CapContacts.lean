/-
Copyright (c) 2026 Dean Cureton and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dean Cureton, The Moving Sofa contributors
-/
module

public import LeanPool.MovingSofa.Development.Geometry.Foundations.Development007

/-!
# Gerver cap contacts and cap boundary identities
-/

public section

noncomputable section

namespace MovingSofa.CapContacts

section

/-- The inner corner traverses the closed cone between the two distinguished tail support lines
`X = w - k y` and `X = z + k y` on the middle interval, with its two endpoints on the two lines.
Here `k = tan φ` is encoded by `hk`, and `w`, `z` by the two intercept equations. -/
theorem capInnerCorner_mem_cone (K : SpecialCapSpace) {k w z : ℝ}
    (hk : k * Real.cos paperGerverConstants.2.1 = Real.sin paperGerverConstants.2.1)
    (hw : supportValue (K.val.val : Set Point) (paperGerverConstants.2.1 : Real.Angle) - 1 =
      w * Real.cos paperGerverConstants.2.1)
    (hz : supportValue (K.val.val : Set Point)
        ((paperGerverConstants.2.2 + Real.pi / 2 : ℝ) : Real.Angle) - 1 =
      -(z * Real.cos paperGerverConstants.2.1)) :
    capInnerCorner K.val paperGerverConstants.2.1 0 +
        k * capInnerCorner K.val paperGerverConstants.2.1 1 = w ∧
      capInnerCorner K.val paperGerverConstants.2.2 0 -
        k * capInnerCorner K.val paperGerverConstants.2.2 1 = z ∧
      (∀ t ∈ Set.Icc paperGerverConstants.2.1 paperGerverConstants.2.2,
        capInnerCorner K.val t 0 + k * capInnerCorner K.val t 1 ≤ w) ∧
      (∀ t ∈ Set.Icc paperGerverConstants.2.1 paperGerverConstants.2.2,
        z ≤ capInnerCorner K.val t 0 - k * capInnerCorner K.val t 1) := by
  obtain ⟨hrIoo, hlIoo, hsum⟩ := paperGerverConstants_snd_mem_Ioo
  set r : ℝ := paperGerverConstants.2.1 with hrdef
  set l : ℝ := paperGerverConstants.2.2 with hldef
  set xc : ℝ → Point := capInnerCorner K.val with hxcdef
  have hcosr : 0 < Real.cos r :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith only [Real.pi_pos, hrIoo.1], hrIoo.2⟩
  have hsinl : Real.sin l = Real.cos r := by
    rw [show l = Real.pi / 2 - r by linarith only [hsum], Real.sin_pi_div_two_sub]
  have hcosl : Real.cos l = Real.sin r := by
    rw [show l = Real.pi / 2 - r by linarith only [hsum], Real.cos_pi_div_two_sub]
  have hcosladd : Real.cos (l + Real.pi / 2) = -Real.cos r := by
    rw [Real.cos_add, Real.cos_pi_div_two, Real.sin_pi_div_two, hsinl]
    ring
  have hsinladd : Real.sin (l + Real.pi / 2) = Real.sin r := by
    rw [Real.sin_add, Real.cos_pi_div_two, Real.sin_pi_div_two, hcosl]
    ring
  -- the right endpoint is on the right line, the left endpoint on the left line
  have hXR : xc r 0 + k * xc r 1 = w := by
    have h := inner_capInnerCorner_normalVector K.val r
    rw [inner_normalVector_real, hw] at h
    refine mul_right_cancel₀ (ne_of_gt hcosr) ?_
    linear_combination h + xc r 1 * hk
  have hXL : xc l 0 - k * xc l 1 = z := by
    have h := inner_capInnerCorner_tangentVector K.val l
    rw [inner_tangentVector_real, hsinl, hcosl, hz] at h
    refine mul_right_cancel₀ (ne_of_gt hcosr) ?_
    linear_combination -h - xc l 1 * hk
  -- strictly inside the cone away from the two endpoints, by the monotonicity intervals
  obtain ⟨hmonoR, hmonoL, -, -⟩ := cap_tail_monotonicity_intervals K
  have hnotR : ∀ t ∈ Set.Ioc r (Real.pi / 2), xc t 0 + k * xc t 1 < w := by
    intro t ht
    have h : ¬ (supportValue (K.val.val : Set Point) (r : Real.Angle) - 1 ≤
        inner ℝ (xc t) (normalVector (r : Real.Angle))) :=
      fun hc ↦ (hmonoR t ht).1 hc
    rw [not_le, inner_normalVector_real, hw] at h
    refine lt_of_mul_lt_mul_right ?_ hcosr.le
    have he : (xc t 0 + k * xc t 1) * Real.cos r =
        xc t 0 * Real.cos r + xc t 1 * Real.sin r := by
      linear_combination xc t 1 * hk
    rw [he]
    exact h
  have hnotL : ∀ t ∈ Set.Ico (0 : ℝ) l, z < xc t 0 - k * xc t 1 := by
    intro t ht
    have h : ¬ (supportValue (K.val.val : Set Point) ((l + Real.pi / 2 : ℝ) : Real.Angle) - 1 ≤
        inner ℝ (xc t) (normalVector ((l + Real.pi / 2 : ℝ) : Real.Angle))) :=
      fun hc ↦ (hmonoL t ht).1 hc
    rw [not_le, inner_normalVector_real, hcosladd, hsinladd, hz] at h
    refine lt_of_mul_lt_mul_right ?_ hcosr.le
    have he2 : (xc t 0 - k * xc t 1) * Real.cos r =
        xc t 0 * Real.cos r - xc t 1 * Real.sin r := by
      linear_combination -(xc t 1) * hk
    rw [he2]
    linarith only [h]
  refine ⟨hXR, hXL, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · rcases eq_or_lt_of_le ht.1 with heq | hlt
    · rw [← heq, hXR]
    · exact (hnotR t ⟨hlt, le_trans ht.2 hlIoo.2.le⟩).le
  · rcases eq_or_lt_of_le ht.2 with heq | hlt
    · rw [heq, hXL]
    · exact (hnotL t ⟨le_trans hrIoo.1.le ht.1, hlt⟩).le

/-- The terminal positive cap contact lies on the lower fan ray. -/
theorem capVertices_angle_fst_eq {Θ : AngleSet} (K : PolygonCapSpace Θ) :
    (capVertices K.val Θ.angle).2.1 =
      supportValue K.val.val ((Θ.angle + Real.pi / 2 : ℝ) : Real.Angle) •
        tangentVector (Θ.angle : Real.Angle) := by
  let L := supportValue K.val.val
    ((Θ.angle + Real.pi / 2 : ℝ) : Real.Angle)
  let C := L • tangentVector (Θ.angle : Real.Angle)
  have hCK : C ∈ (K.val.val : Set Point) := by
    by_cases hω : Θ.angle = Real.pi / 2
    · have hmem := supportValue_pi_smul_normalVector_mem_of_eq K.val hω
      simpa [C, L, hω, tangentVector, normalVector, frame, PiLp.inner_apply] using hmem
    · exact supportValue_add_pi_div_two_smul_tangentVector_mem_of_lt K.val
        (Θ.angle_le.lt_of_ne hω)
  have hCedge : C ∈ exposedEdge K.val.val
      ((Θ.angle + Real.pi / 2 : ℝ) : Real.Angle) := by
    refine ⟨hCK, ?_⟩
    change inner ℝ C
      (normalVector ((Θ.angle + Real.pi / 2 : ℝ) : Real.Angle)) = L
    rw [show ((Θ.angle + Real.pi / 2 : ℝ) : Real.Angle) =
        (Θ.angle : Real.Angle) + ((Real.pi / 2 : ℝ) : Real.Angle) by rfl,
      normalVector_add_pi_div_two, real_inner_smul_left,
      inner_tangentVector_self]
    ring
  change (edgeVertices K.val.val
    ((Θ.angle + Real.pi / 2 : ℝ) : Real.Angle)).1 = C
  apply edgeVertices_fst_eq_of_tangent_isGreatest K.val.val _ hCedge
  intro q hq
  have hqFan := K.val.subset_capFan hq.1
  have hqu : 0 ≤ inner ℝ q (normalVector (Θ.angle : Real.Angle)) := hqFan.1
  rw [tangentVector_add_pi_div_two]
  simp only [inner_neg_right]
  have hCzero : inner ℝ C (normalVector (Θ.angle : Real.Angle)) = 0 := by
    dsimp [C]
    rw [real_inner_smul_left, real_inner_comm,
      inner_normalVector_tangentVector]
    simp
  rw [hCzero]
  simpa using neg_nonpos.mpr hqu

theorem gerver_cap_fiber_has_sofa_point
    (hKcomp : IsCompact gerverOuterCap) :
    ∀ q ∈ gerverOuterCap,
     ∃ p ∈ gerverLiteralSofa, p 0 = q 0 ∧ q 1 ≤ p 1 := by
  intro q hq
  have hFcomp : IsCompact (gerverOuterCap ∩ {z : Point |
      inner ℝ z (normalVector ((0 : ℝ) : Real.Angle)) =
        inner ℝ q (normalVector ((0 : ℝ) : Real.Angle))}) :=
    hKcomp.inter_right (isClosed_eq (continuous_id.inner continuous_const) continuous_const)
  obtain ⟨p, hpF, hpmax⟩ := hFcomp.exists_isMaxOn ⟨q, hq, rfl⟩
    (f := fun z : Point => inner ℝ z (normalVector ((Real.pi / 2 : ℝ) : Real.Angle)))
    (continuous_id.inner continuous_const).continuousOn
  have hpx : p 0 = q 0 := by
    have h : inner ℝ p (normalVector ((0 : ℝ) : Real.Angle)) =
      inner ℝ q (normalVector ((0 : ℝ) : Real.Angle)) := hpF.2
    rwa [inner_normalVector_zero, inner_normalVector_zero] at h
  have hpy : q 1 ≤ p 1 := by
    have h : inner ℝ q (normalVector ((Real.pi / 2 : ℝ) : Real.Angle)) ≤
      inner ℝ p (normalVector ((Real.pi / 2 : ℝ) : Real.Angle)) := hpmax ⟨hq, rfl⟩
    rwa [inner_normalVector_pi_div_two, inner_normalVector_pi_div_two] at h
  have hnofill : ∀ (f : ℝ → Point) (I : Set ℝ), (∀ t ∈ I, f t ∈ gerverOuterCap) →
      p ∉ strictVerticalFill f I := by
    rintro f I hf ⟨t, ht, h0, -, h2⟩
    have hmem : f t ∈ gerverOuterCap ∩ {z : Point |
        inner ℝ z (normalVector ((0 : ℝ) : Real.Angle)) =
          inner ℝ q (normalVector ((0 : ℝ) : Real.Angle))} := by
      refine ⟨hf t ht, ?_⟩
      change inner ℝ (f t) (normalVector ((0 : ℝ) : Real.Angle)) =
        inner ℝ q (normalVector ((0 : ℝ) : Real.Angle))
      rw [inner_normalVector_zero, inner_normalVector_zero, ← h0, hpx]
    have hle : inner ℝ (f t) (normalVector ((Real.pi / 2 : ℝ) : Real.Angle)) ≤
      inner ℝ p (normalVector ((Real.pi / 2 : ℝ) : Real.Angle)) := hpmax hmem
    rw [inner_normalVector_pi_div_two, inner_normalVector_pi_div_two] at hle
    linarith only [h2, hle]
  obtain ⟨hroofD, hroofx, hroofB⟩ := gerver_niche_roof_membership
  refine ⟨p, ⟨hpF.1, ?_⟩, hpx, hpy⟩
  rw [gerver_niche_vertical_fills]
  rintro ((h | h) | h)
  · exact hnofill _ _ hroofD h
  · exact hnofill _ _ hroofx h
  · exact hnofill _ _ hroofB h

theorem gerver_cap_contact_faces (Kb : ConvexBody Point)
    (hKset : (Kb : Set Point) = gerverOuterCap)
    (hKcap : IsCap (Real.pi / 2) Kb)
    (hC1 : ContDiff ℝ 1 (GerverSofa.Romik.path GerverSofa.PartB.params))
    (hAn : ∀ t : ℝ, inner ℝ (paperGerverContacts t 0) (normalVector (t : Real.Angle)) =
     inner ℝ (paperGerverPath t) (normalVector (t : Real.Angle)) + 1)
    (hAt : ∀ t : ℝ, inner ℝ (paperGerverContacts t 0) (tangentVector (t : Real.Angle)) =
     inner ℝ (paperGerverPath t) (tangentVector (t : Real.Angle)) +
       (paperGerverVelocityComponents t).1)
    (hCn : ∀ t : ℝ, inner ℝ (paperGerverContacts t 2) (normalVector (t : Real.Angle)) =
     inner ℝ (paperGerverPath t) (normalVector (t : Real.Angle)) -
       (paperGerverVelocityComponents t).2)
    (hCt : ∀ t : ℝ, inner ℝ (paperGerverContacts t 2) (tangentVector (t : Real.Angle)) =
     inner ℝ (paperGerverPath t) (tangentVector (t : Real.Angle)) + 1)
    (hsupK : ∀ t ∈ Set.Icc (0 : ℝ) (Real.pi / 2),
     supportValue gerverOuterCap (t : Real.Angle) =
       inner ℝ (paperGerverPath t) (normalVector (t : Real.Angle)) + 1 ∧
     supportValue gerverOuterCap ((Real.pi / 2 + t : ℝ) : Real.Angle) =
       inner ℝ (paperGerverPath t) (tangentVector (t : Real.Angle)) + 1)
    (hTpos : (0 : ℝ) < Real.pi / 2) :
    ∃ K : CapSpace (Real.pi / 2), (K.val : Set Point) = gerverOuterCap ∧
     (∀ t ∈ Set.Ioo (0 : ℝ) (Real.pi / 2),
       exposedEdge K.val (t : Real.Angle) = {paperGerverContacts t 0} ∧
       exposedEdge K.val ((t + Real.pi / 2 : ℝ) : Real.Angle) = {paperGerverContacts t 2}) ∧
     paperGerverContacts 0 0 = (edgeVertices K.val (0 : Real.Angle)).1 ∧
     paperGerverContacts (Real.pi / 2) 0 =
       (edgeVertices K.val ((Real.pi / 2 : ℝ) : Real.Angle)).2 ∧
     paperGerverContacts 0 2 = (edgeVertices K.val ((Real.pi / 2 : ℝ) : Real.Angle)).1 ∧
     paperGerverContacts (Real.pi / 2) 2 = (edgeVertices K.val (Real.pi : Real.Angle)).2 := by
  -- a plane point is determined by its two frame coordinates
  have hpteq : ∀ (a : Real.Angle) (p q : Point),
      inner ℝ p (normalVector a) = inner ℝ q (normalVector a) →
      inner ℝ p (tangentVector a) = inner ℝ q (tangentVector a) → p = q := by
    intro a p q h1 h2
    rw [← inner_normalVector_smul_add_inner_tangentVector_smul p a,
      ← inner_normalVector_smul_add_inner_tangentVector_smul q a, h1, h2]
  have hdx : ∀ t : ℝ, HasDerivAt paperGerverPath (deriv paperGerverPath t) t := fun t => by
    rw [deriv_paperGerverPath hC1 t]
    exact hasDerivAt_paperGerverPath hC1 t
  -- exposed faces of the certified body, read in the cap's own description
  have hexp : ∀ (a : Real.Angle) (z : Point), z ∈ exposedEdge Kb a ↔
      (z ∈ gerverOuterCap ∧
        inner ℝ z (normalVector a) = supportValue gerverOuterCap a) := by
    intro a z
    constructor
    · intro h
      refine ⟨hKset ▸ h.1, ?_⟩
      have h2 : inner ℝ z (normalVector a) = supportValue (Kb : Set Point) a := h.2
      rwa [hKset] at h2
    · intro h
      refine ⟨hKset ▸ h.1, ?_⟩
      change inner ℝ z (normalVector a) = supportValue (Kb : Set Point) a
      rw [hKset]
      exact h.2
  have hsingleV : ∀ (a : Real.Angle) (p : Point), exposedEdge Kb a = {p} →
      (edgeVertices Kb a).1 = p ∧ (edgeVertices Kb a).2 = p := fun a p h =>
    ⟨Set.mem_singleton_iff.1 (h ▸ edgeVertices_fst_mem Kb a),
      Set.mem_singleton_iff.1 (h ▸ edgeVertices_snd_mem Kb a)⟩
  -- interior uniqueness in the normal family
  have hnormaledge : ∀ t ∈ Set.Ioo (0 : ℝ) (Real.pi / 2), ∀ z ∈ gerverOuterCap,
      inner ℝ z (normalVector (t : Real.Angle)) =
        inner ℝ (paperGerverPath t) (normalVector (t : Real.Angle)) + 1 →
      z = paperGerverContacts t 0 := by
    intro t ht z hz heq
    have hgd : HasDerivAt (fun s : ℝ =>
        (inner ℝ (paperGerverPath s) (normalVector (s : Real.Angle)) + 1) -
          inner ℝ z (normalVector (s : Real.Angle)))
        ((inner ℝ (paperGerverPath t) (tangentVector (t : Real.Angle)) +
          (paperGerverVelocityComponents t).1) -
          inner ℝ z (tangentVector (t : Real.Angle))) t :=
      (((hdx t).inner ℝ (hasDerivAt_normalVector t)).add_const 1).sub
        (hasDerivAt_inner_normalVector z t)
    have hgmin : IsLocalMin (fun s : ℝ =>
        (inner ℝ (paperGerverPath s) (normalVector (s : Real.Angle)) + 1) -
          inner ℝ z (normalVector (s : Real.Angle))) t := by
      refine IsMinOn.isLocalMin ?_ (Icc_mem_nhds ht.1 ht.2)
      intro s hs
      have h := (hz.2 s hs).1
      change (inner ℝ (paperGerverPath t) (normalVector (t : Real.Angle)) + 1) -
          inner ℝ z (normalVector (t : Real.Angle)) ≤
        (inner ℝ (paperGerverPath s) (normalVector (s : Real.Angle)) + 1) -
          inner ℝ z (normalVector (s : Real.Angle))
      linarith only [heq, h]
    have hzero := hgmin.hasDerivAt_eq_zero hgd
    refine hpteq (t : Real.Angle) z (paperGerverContacts t 0) ?_ ?_
    · rw [hAn t]; exact heq
    · rw [hAt t]; linarith only [hzero]
  -- interior uniqueness in the tangent family
  have htangentedge : ∀ t ∈ Set.Ioo (0 : ℝ) (Real.pi / 2), ∀ z ∈ gerverOuterCap,
      inner ℝ z (tangentVector (t : Real.Angle)) =
        inner ℝ (paperGerverPath t) (tangentVector (t : Real.Angle)) + 1 →
      z = paperGerverContacts t 2 := by
    intro t ht z hz heq
    have hzt : HasDerivAt (fun s : ℝ => inner ℝ z (tangentVector (s : Real.Angle)))
        (-inner ℝ z (normalVector (t : Real.Angle))) t := by
      simpa using (hasDerivAt_const t z).inner ℝ (hasDerivAt_tangentVector t)
    have hgd : HasDerivAt (fun s : ℝ =>
        (inner ℝ (paperGerverPath s) (tangentVector (s : Real.Angle)) + 1) -
          inner ℝ z (tangentVector (s : Real.Angle)))
        ((inner ℝ (paperGerverPath t) (-normalVector (t : Real.Angle)) +
          (paperGerverVelocityComponents t).2) -
          -inner ℝ z (normalVector (t : Real.Angle))) t :=
      (((hdx t).inner ℝ (hasDerivAt_tangentVector t)).add_const 1).sub hzt
    have hgmin : IsLocalMin (fun s : ℝ =>
        (inner ℝ (paperGerverPath s) (tangentVector (s : Real.Angle)) + 1) -
          inner ℝ z (tangentVector (s : Real.Angle))) t := by
      refine IsMinOn.isLocalMin ?_ (Icc_mem_nhds ht.1 ht.2)
      intro s hs
      have h := (hz.2 s hs).2
      change (inner ℝ (paperGerverPath t) (tangentVector (t : Real.Angle)) + 1) -
          inner ℝ z (tangentVector (t : Real.Angle)) ≤
        (inner ℝ (paperGerverPath s) (tangentVector (s : Real.Angle)) + 1) -
          inner ℝ z (tangentVector (s : Real.Angle))
      linarith only [heq, h]
    have hzero := hgmin.hasDerivAt_eq_zero hgd
    rw [inner_neg_right] at hzero
    refine hpteq (t : Real.Angle) z (paperGerverContacts t 2) ?_ ?_
    · rw [hCn t]; linarith only [hzero]
    · rw [hCt t]; exact heq
  -- the interior exposed faces are the two contact singletons
  have hedgeA : ∀ t ∈ Set.Ioo (0 : ℝ) (Real.pi / 2),
      exposedEdge Kb (t : Real.Angle) = {paperGerverContacts t 0} := by
    intro t ht
    have htI : t ∈ Set.Icc (0 : ℝ) (Real.pi / 2) := Set.Ioo_subset_Icc_self ht
    refine Set.eq_singleton_iff_unique_mem.2
      ⟨(hexp _ _).2 ⟨gerver_outer_contact_A t htI, ?_⟩, fun z hz => ?_⟩
    · rw [hAn t, (hsupK t htI).1]
    · rw [hexp] at hz
      exact hnormaledge t ht z hz.1 (by rw [hz.2, (hsupK t htI).1])
  have hedgeC : ∀ t ∈ Set.Ioo (0 : ℝ) (Real.pi / 2),
      exposedEdge Kb ((t + Real.pi / 2 : ℝ) : Real.Angle) = {paperGerverContacts t 2} := by
    intro t ht
    have htI : t ∈ Set.Icc (0 : ℝ) (Real.pi / 2) := Set.Ioo_subset_Icc_self ht
    have hang : ((t + Real.pi / 2 : ℝ) : Real.Angle) =
        ((Real.pi / 2 + t : ℝ) : Real.Angle) := by rw [add_comm]
    have hsv : supportValue gerverOuterCap ((t + Real.pi / 2 : ℝ) : Real.Angle) =
        inner ℝ (paperGerverPath t) (tangentVector (t : Real.Angle)) + 1 := by
      rw [hang]; exact (hsupK t htI).2
    refine Set.eq_singleton_iff_unique_mem.2
      ⟨(hexp _ _).2 ⟨gerver_outer_contact_C t htI, ?_⟩, fun z hz => ?_⟩
    · rw [normalVector_add_pi_div_two_real, hCt t, hsv]
    · rw [hexp] at hz
      refine htangentedge t ht z hz.1 ?_
      have h := hz.2
      rwa [normalVector_add_pi_div_two_real, hsv] at h
  -- the four contact curves are continuous
  have hcontacts : Continuous paperGerverContacts := paperGerverContactData_properties.2.1
  have hcontA : Continuous fun s : ℝ => paperGerverContacts s 0 :=
    (continuous_apply 0).comp hcontacts
  have hcontC : Continuous fun s : ℝ => paperGerverContacts s 2 :=
    (continuous_apply 2).comp hcontacts
  -- vertex limits at the four endpoints
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have heventA : ∀ᶠ s : ℝ in nhdsWithin 0 (Set.Ioi 0),
      paperGerverContacts s 0 = (edgeVertices Kb (s : Real.Angle)).1 := by
    filter_upwards [Ioo_mem_nhdsGT hTpos] with s hs
    exact ((hsingleV _ _ (hedgeA s hs)).1).symm
  have heventA' : ∀ᶠ s : ℝ in nhdsWithin (Real.pi / 2) (Set.Iio (Real.pi / 2)),
      paperGerverContacts s 0 = (edgeVertices Kb (s : Real.Angle)).1 := by
    filter_upwards [Ioo_mem_nhdsLT hTpos] with s hs
    exact ((hsingleV _ _ (hedgeA s hs)).1).symm
  have hCshift : ∀ s : ℝ, s ∈ Set.Ioo (Real.pi / 2) Real.pi →
      paperGerverContacts (s - Real.pi / 2) 2 = (edgeVertices Kb (s : Real.Angle)).1 := by
    intro s hs
    have hs' : s - Real.pi / 2 ∈ Set.Ioo (0 : ℝ) (Real.pi / 2) :=
      ⟨by linarith only [hs.1], by linarith only [hs.2]⟩
    have hang : ((s : ℝ) : Real.Angle) =
        ((s - Real.pi / 2 + Real.pi / 2 : ℝ) : Real.Angle) := by rw [sub_add_cancel]
    rw [hang]
    exact ((hsingleV _ _ (hedgeC (s - Real.pi / 2) hs')).1).symm
  have heventC : ∀ᶠ s : ℝ in nhdsWithin (Real.pi / 2) (Set.Ioi (Real.pi / 2)),
      paperGerverContacts (s - Real.pi / 2) 2 = (edgeVertices Kb (s : Real.Angle)).1 := by
    filter_upwards [Ioo_mem_nhdsGT (show Real.pi / 2 < Real.pi by linarith only [hTpos])] with s hs
    exact hCshift s hs
  have heventC' : ∀ᶠ s : ℝ in nhdsWithin Real.pi (Set.Iio Real.pi),
      paperGerverContacts (s - Real.pi / 2) 2 = (edgeVertices Kb (s : Real.Angle)).1 := by
    filter_upwards [Ioo_mem_nhdsLT (show Real.pi / 2 < Real.pi by linarith only [hTpos])] with s hs
    exact hCshift s hs
  have hcontCshift : Continuous fun s : ℝ => paperGerverContacts (s - Real.pi / 2) 2 :=
    hcontC.comp (continuous_id.sub continuous_const)
  refine ⟨⟨Kb, hKcap⟩, hKset, fun t ht => ⟨hedgeA t ht, hedgeC t ht⟩, ?_, ?_, ?_, ?_⟩
  · rw [← Real.Angle.coe_zero]
    refine tendsto_nhds_unique ?_ (contact_oneSided_limits Kb 0).1
    exact Filter.Tendsto.congr' heventA ((hcontA.tendsto 0).mono_left nhdsWithin_le_nhds)
  · refine tendsto_nhds_unique ?_ (contact_oneSided_limits Kb (Real.pi / 2)).2.2.2.1
    exact Filter.Tendsto.congr' heventA'
      ((hcontA.tendsto (Real.pi / 2)).mono_left nhdsWithin_le_nhds)
  · refine tendsto_nhds_unique ?_ (contact_oneSided_limits Kb (Real.pi / 2)).1
    have h : Filter.Tendsto (fun s : ℝ => paperGerverContacts (s - Real.pi / 2) 2)
        (nhdsWithin (Real.pi / 2) (Set.Ioi (Real.pi / 2)))
        (nhds (paperGerverContacts 0 2)) := by
      have := (hcontCshift.tendsto (Real.pi / 2)).mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi (Real.pi / 2)))
      rwa [sub_self] at this
    exact Filter.Tendsto.congr' heventC h
  · refine tendsto_nhds_unique ?_ (contact_oneSided_limits Kb Real.pi).2.2.2.1
    have h : Filter.Tendsto (fun s : ℝ => paperGerverContacts (s - Real.pi / 2) 2)
        (nhdsWithin Real.pi (Set.Iio Real.pi))
        (nhds (paperGerverContacts (Real.pi / 2) 2)) := by
      have := (hcontCshift.tendsto Real.pi).mono_left
        (nhdsWithin_le_nhds (s := Set.Iio Real.pi))
      rwa [show Real.pi - Real.pi / 2 = Real.pi / 2 by ring] at this
    exact Filter.Tendsto.congr' heventC' h

theorem gerver_literal_cap_eq
    (hsupG : ∀ t ∈ Set.Icc (0 : ℝ) (Real.pi / 2),
      supportValue gerverLiteralSofa (t : Real.Angle) =
        inner ℝ (paperGerverPath t) (normalVector (t : Real.Angle)) + 1 ∧
      supportValue gerverLiteralSofa ((Real.pi / 2 + t : ℝ) : Real.Angle) =
        inner ℝ (paperGerverPath t) (tangentVector (t : Real.Angle)) + 1)
    (hcapy1 : ∀ q ∈ gerverOuterCap, q 1 ≤ 1) :
    capOfSofa gerverLiteralSofa (Real.pi / 2) = gerverOuterCap := by
  have hangsum : ∀ t : ℝ, (t : Real.Angle) + ((Real.pi / 2 : ℝ) : Real.Angle) =
      ((Real.pi / 2 + t : ℝ) : Real.Angle) := fun t => by
    rw [← Real.Angle.coe_add, add_comm]
  have houter : ∀ t : ℝ,
      (rotatingHallwayParts gerverLiteralSofa (t : Real.Angle)).outerQuadrant =
        normalHalfPlane (t : Real.Angle)
            (supportValue gerverLiteralSofa (t : Real.Angle)) false false ∩
          normalHalfPlane ((t : Real.Angle) + ((Real.pi / 2 : ℝ) : Real.Angle))
            (supportValue gerverLiteralSofa
              ((t : Real.Angle) + ((Real.pi / 2 : ℝ) : Real.Angle))) false false :=
    fun t => (rotatingHallwayParts_formulas gerverLiteralSofa
      (t : Real.Angle)).2.2.2.2.2.2.2.1
  ext z
  constructor
  · rintro ⟨hstrip, hint⟩
    rw [mem_stripParallelogram_iff] at hstrip
    refine ⟨hstrip.1.1, fun t ht => ?_⟩
    have hq : z ∈ (rotatingHallwayParts gerverLiteralSofa (t : Real.Angle)).outerQuadrant :=
      Set.mem_iInter₂.1 hint t ht
    rw [houter t] at hq
    have h1 : inner ℝ z (normalVector (t : Real.Angle)) ≤
      supportValue gerverLiteralSofa (t : Real.Angle) := hq.1
    have h2 : inner ℝ z
        (normalVector ((t : Real.Angle) + ((Real.pi / 2 : ℝ) : Real.Angle))) ≤
      supportValue gerverLiteralSofa
        ((t : Real.Angle) + ((Real.pi / 2 : ℝ) : Real.Angle)) := hq.2
    rw [normalVector_add_pi_div_two, hangsum t, (hsupG t ht).2] at h2
    rw [(hsupG t ht).1] at h1
    exact ⟨h1, h2⟩
  · intro hz
    refine ⟨?_, Set.mem_iInter₂.2 fun t ht => ?_⟩
    · rw [mem_stripParallelogram_iff, inner_normalVector_pi_div_two]
      exact ⟨⟨hz.1, hcapy1 z hz⟩, hz.1, hcapy1 z hz⟩
    · rw [houter t]
      refine ⟨?_, ?_⟩
      · change inner ℝ z (normalVector (t : Real.Angle)) ≤
          supportValue gerverLiteralSofa (t : Real.Angle)
        rw [(hsupG t ht).1]
        exact (hz.2 t ht).1
      · change inner ℝ z
            (normalVector ((t : Real.Angle) + ((Real.pi / 2 : ℝ) : Real.Angle))) ≤
          supportValue gerverLiteralSofa
            ((t : Real.Angle) + ((Real.pi / 2 : ℝ) : Real.Angle))
        rw [normalVector_add_pi_div_two, hangsum t, (hsupG t ht).2]
        exact (hz.2 t ht).2

theorem gerver_strict_velocity (t : ℝ) (ht : t ∈ Set.Ioo (0 : ℝ) (Real.pi / 2)) :
    (paperGerverVelocityComponents t).1 < 0 ∧ 0 < (paperGerverVelocityComponents t).2 ∧
    inner ℝ (deriv paperGerverPath t) (normalVector (t : Real.Angle)) < 0 ∧
    0 < inner ℝ (deriv paperGerverPath t) (tangentVector (t : Real.Angle)) := by
  open GerverSofa.Romik in
  -- The certified direct parameter vector, its box enclosures and its equations.
  obtain ⟨p, hp⟩ : ∃ p : Params, GerverSofa.PartB.params = p := ⟨_, rfl⟩
  have hmem : p ∈ gerverDirectBox := hp ▸ GerverSofa.PartB.params_mem
  have heqs : gerverDirectEquations p := hp ▸ GerverSofa.PartB.params_equations
  obtain ⟨-, hphieq, hthetaeq, hphipos, -, -, -⟩ :=
    gerver_parameter_identification.1 p hmem heqs
  have hphi' : p.phi = GerversSofa.φ := hphieq.trans selected_phi
  have htheta' : p.theta = GerversSofa.θ := hthetaeq.trans selected_theta
  have hphi0 : (0 : ℝ) < p.phi := by rw [hphieq]; exact hphipos
  have ha2 : p.a2 = -(1 / 4 : ℝ) := a2_eq_neg_quarter_of_equations heqs
  have he1 : p.e1 = p.a1 := e1_eq_a1_of_equations heqs
  have he2 : p.e2 = -p.a2 := e2_eq_neg_a2_of_equations heqs
  have hbox : p ∈ GerverSofa.Romik.box := hmem
  dsimp only [GerverSofa.Romik.box, GerverSofa.qR, Set.mem_ofPred_eq] at hbox
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
      ha1lo, -, -, -, hb1lo, hb1hi, hb2lo, -, hc1lo, -, hc2lo, -, hd1lo, -, hd2lo, -,
      -, -, -, -, -, hphihi, -, hthetahi⟩ := hbox
  have ha1 : (6 : ℝ) / 5 ≤ p.a1 := le_trans (by norm_num) ha1lo
  have hb1u : p.b1 ≤ -(1 / 2 : ℝ) := le_trans hb1hi (by norm_num)
  have hb1l : -(53 / 100 : ℝ) ≤ p.b1 := le_trans (by norm_num) hb1lo
  have hb2 : (9 : ℝ) / 10 ≤ p.b2 := le_trans (by norm_num) hb2lo
  have hc1 : (3 : ℝ) / 5 ≤ p.c1 := le_trans (by norm_num) hc1lo
  have hc2 : (-1 : ℝ) ≤ p.c2 := le_trans (by norm_num) hc2lo
  have hd1 : (13 : ℝ) / 10 ≤ p.d1 := le_trans (by norm_num) hd1lo
  have hd2 : -(53 / 100 : ℝ) ≤ p.d2 := le_trans (by norm_num) hd2lo
  have hphiu : p.phi ≤ (1 : ℝ) / 20 := le_trans hphihi (by norm_num)
  have hthetau : p.theta ≤ (7 : ℝ) / 10 := le_trans hthetahi (by norm_num)
  have hpilo : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hpihi : Real.pi < (63 : ℝ) / 20 := by linarith only [Real.pi_lt_d2]
  -- The two strict first-phase estimates, also used on the reflected fifth phase.
  have hkeyA : ∀ s : ℝ, 0 ≤ s → s ≤ (1 : ℝ) / 20 →
      (alphaBeta1 p s).1 ≤ -(2 * s) := by
    intro s hs0 hs20
    have hspi : s ≤ Real.pi := by linarith only [hs20, hpilo]
    have hsin0 : 0 ≤ Real.sin s := Real.sin_nonneg_of_nonneg_of_le_pi hs0 hspi
    have hsinlo : s - s ^ 3 / 6 ≤ Real.sin s := Real.sin_ge_sub_cube hs0
    have hcoslo : 1 - s ^ 2 / 2 ≤ Real.cos s := Real.one_sub_sq_div_two_le_cos
    have hmul : (12 / 5 : ℝ) * Real.sin s ≤ 2 * p.a1 * Real.sin s := by
      nlinarith only [ha1, hsin0]
    have hquad : 0 ≤ s * ((1 / 20 : ℝ) - s) := mul_nonneg hs0 (by linarith only [hs20])
    have hcube : 0 ≤ s ^ 2 * ((1 / 20 : ℝ) - s) :=
      mul_nonneg (sq_nonneg s) (by linarith only [hs20])
    dsimp [alphaBeta1]
    rw [ha2]
    linarith only [hmul, hsinlo, hcoslo, hquad, hcube, hs0]
  have hkeyB : ∀ s : ℝ, 0 ≤ s → s ≤ (1 : ℝ) / 20 →
      (343 : ℝ) / 250 ≤ (alphaBeta1 p s).2 := by
    intro s hs0 hs20
    have hspi : s ≤ Real.pi := by linarith only [hs20, hpilo]
    have hsinhi : Real.sin s ≤ s := Real.sin_le hs0
    have hcoslo : 1 - s ^ 2 / 2 ≤ Real.cos s := Real.one_sub_sq_div_two_le_cos
    have hcos0 : 0 ≤ Real.cos s :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith only [hs0, hpilo], by linarith only [hs20, hpilo]⟩
    have hmul : (12 / 5 : ℝ) * Real.cos s ≤ 2 * p.a1 * Real.cos s := by
      nlinarith only [ha1, hcos0]
    have hquad : 0 ≤ s * ((1 / 20 : ℝ) - s) := mul_nonneg hs0 (by linarith only [hs20])
    dsimp [alphaBeta1]
    rw [ha2]
    linarith only [hmul, hsinhi, hcoslo, hquad, hs0, hs20]
  -- The fifth phase is the reflection of the first one through the angle `π/4`.
  have hrefl : ∀ s : ℝ, alphaBeta5 p (Real.pi / 2 - s) =
      (-(alphaBeta1 p s).2, -(alphaBeta1 p s).1) := by
    intro s
    dsimp [alphaBeta5, alphaBeta1]
    rw [Real.sin_pi_div_two_sub, Real.cos_pi_div_two_sub, he1, he2]
    simp only [Prod.mk.injEq]
    constructor <;> ring
  -- The five closed stage intervals in terms of the direct switching angles.
  have hI0 : gerverStageIntervals 0 = Set.Icc 0 p.phi := by
    simp [gerverStageIntervals, gerverStageTimes, hphi']
  have hI1 : gerverStageIntervals 1 = Set.Icc p.phi p.theta := by
    simp [gerverStageIntervals, gerverStageTimes, hphi', htheta']
  have hI2 : gerverStageIntervals 2 = Set.Icc p.theta (Real.pi / 2 - p.theta) := by
    simp [gerverStageIntervals, gerverStageTimes, htheta']
  have hI3 : gerverStageIntervals 3 =
      Set.Icc (Real.pi / 2 - p.theta) (Real.pi / 2 - p.phi) := by
    simp [gerverStageIntervals, gerverStageTimes, hphi', htheta']
  have hI4 : gerverStageIntervals 4 = Set.Icc (Real.pi / 2 - p.phi) (Real.pi / 2) := by
    simp [gerverStageIntervals, gerverStageTimes, hphi']
  have hval := paperGerverContactData_properties.2.2.2
  have hmain : (paperGerverVelocityComponents t).1 < 0 ∧
      0 < (paperGerverVelocityComponents t).2 := by
    rcases le_or_gt t p.phi with hs1 | hs1
    · -- Phase 1: `α ≤ -2t < 0` and `β ≥ 343/250 > 0`.
      have hv : paperGerverVelocityComponents t = alphaBeta1 p t := by
        rw [hval 0 t (by rw [hI0]; exact ⟨ht.1.le, hs1⟩)]
        simp [gerverBranchVelocityComponents, hp]
      have htu : t ≤ (1 : ℝ) / 20 := le_trans hs1 hphiu
      rw [hv]
      exact ⟨by linarith only [hkeyA t ht.1.le htu, ht.1],
        by linarith only [hkeyB t ht.1.le htu]⟩
    rcases le_or_gt t p.theta with hs2 | hs2
    · -- Phase 2: `α ≤ -t < 0` and `β ≥ 1813/2000 > 0`.
      have hv : paperGerverVelocityComponents t = alphaBeta2 p t := by
        rw [hval 1 t (by rw [hI1]; exact ⟨hs1.le, hs2⟩)]
        simp [gerverBranchVelocityComponents, hp]
      have htu : t ≤ (7 : ℝ) / 10 := le_trans hs2 hthetau
      have hbt : 0 ≤ (p.b1 + 53 / 100) * t := mul_nonneg (by linarith only [hb1l]) ht.1.le
      have hst : 0 ≤ ((7 : ℝ) / 10 - t) * t := mul_nonneg (by linarith only [htu]) ht.1.le
      rw [hv]
      dsimp [alphaBeta2]
      exact ⟨by linarith only [hb1u, ht.1], by linarith only [hb2, hbt, hst, htu]⟩
    rcases le_or_gt t (Real.pi / 2 - p.theta) with hs3 | hs3
    · -- Phase 3: `α ≤ -t < 0` and `β ≥ 8/5 - t > 0`.
      have hv : paperGerverVelocityComponents t = alphaBeta3 p t := by
        rw [hval 2 t (by rw [hI2]; exact ⟨hs2.le, hs3⟩)]
        simp [gerverBranchVelocityComponents, hp]
      rw [hv]
      dsimp [alphaBeta3]
      exact ⟨by linarith only [hc2, ht.1], by linarith only [hc1, ht.2, hpihi]⟩
    rcases le_or_gt t (Real.pi / 2 - p.phi) with hs4 | hs4
    · -- Phase 4: `-α > 69/100 > 0` and `β ≥ 8/5 - t > 0`.
      have hv : paperGerverVelocityComponents t = alphaBeta4 p t := by
        rw [hval 3 t (by rw [hI3]; exact ⟨hs3.le, hs4⟩)]
        simp [gerverBranchVelocityComponents, hp]
      have htlo : (4 : ℝ) / 5 < t := by linarith only [hs3, hthetau, hpilo]
      have hthi : t < (8 : ℝ) / 5 := by linarith only [ht.2, hpihi]
      have hcoef : (9 : ℝ) / 10 ≤ p.d1 - t / 4 := by linarith only [hd1, hthi]
      have hprod : (18 : ℝ) / 25 < t * (p.d1 - t / 4) := by nlinarith only [htlo, hcoef]
      rw [hv]
      dsimp [alphaBeta4]
      exact ⟨by linarith only [hprod, hd2], by linarith only [hd1, hthi]⟩
    · -- Phase 5: the reflected first-phase estimates at `s = π/2 - t ∈ (0, φ]`.
      have hv : paperGerverVelocityComponents t = alphaBeta5 p t := by
        rw [hval 4 t (by rw [hI4]; exact ⟨hs4.le, ht.2.le⟩)]
        simp [gerverBranchVelocityComponents, hp]
      have hs0 : 0 < Real.pi / 2 - t := by linarith only [ht.2]
      have hsu : Real.pi / 2 - t ≤ (1 : ℝ) / 20 := by linarith only [hs4, hphiu]
      have hA := hkeyA (Real.pi / 2 - t) hs0.le hsu
      have hB := hkeyB (Real.pi / 2 - t) hs0.le hsu
      have h5 := hrefl (Real.pi / 2 - t)
      rw [show Real.pi / 2 - (Real.pi / 2 - t) = t by ring] at h5
      have hfst : (alphaBeta5 p t).1 = -(alphaBeta1 p (Real.pi / 2 - t)).2 := by rw [h5]
      have hsnd : (alphaBeta5 p t).2 = -(alphaBeta1 p (Real.pi / 2 - t)).1 := by rw [h5]
      rw [hv, hfst, hsnd]
      exact ⟨by linarith only [hB], by linarith only [hA, hs0]⟩
  exact ⟨hmain.1, hmain.2, hmain.1, hmain.2⟩

end

section

open MeasureTheory

theorem exposedEdge_left_eq_segment_zero_left {Θ : AngleSet}
    (K : PolygonCapSpace Θ) (hω : Θ.angle < Real.pi / 2) :
    exposedEdge K.val.val ((Θ.angle + Real.pi : ℝ) : Real.Angle) =
      segment ℝ 0 (capVertices K.val Θ.angle).2.1 := by
  let C := (capVertices K.val Θ.angle).2.1
  let L := supportValue K.val.val ((Θ.angle + Real.pi / 2 : ℝ) : Real.Angle)
  have hCeq := capVertices_angle_fst_eq K
  change C = L • tangentVector (Θ.angle : Real.Angle) at hCeq
  have hnormal : normalVector ((Θ.angle + Real.pi : ℝ) : Real.Angle) =
      -normalVector (Θ.angle : Real.Angle) := normalVector_add_pi Θ.angle
  have htangent : tangentVector ((Θ.angle + Real.pi : ℝ) : Real.Angle) =
      -tangentVector (Θ.angle : Real.Angle) := by
    ext i
    fin_cases i <;>
      simp [tangentVector, frame, Real.sin_add, Real.cos_add, -Real.Angle.coe_add]
  have hCK : C ∈ (K.val.val : Set Point) := by
    rw [hCeq]
    exact supportValue_add_pi_div_two_smul_tangentVector_mem_of_lt K.val hω
  have hCedge : C ∈ exposedEdge K.val.val
      ((Θ.angle + Real.pi : ℝ) : Real.Angle) := by
    refine ⟨hCK, ?_⟩
    change inner ℝ C (normalVector ((Θ.angle + Real.pi : ℝ) : Real.Angle)) =
      supportValue K.val.val ((Θ.angle + Real.pi : ℝ) : Real.Angle)
    rw [K.val.property.2.2.2.2.1, hnormal, hCeq, inner_neg_right,
      real_inner_smul_left, real_inner_comm, inner_normalVector_tangentVector]
    simp
  have h0edge : (0 : Point) ∈
      exposedEdge K.val.val ((Θ.angle + Real.pi : ℝ) : Real.Angle) := by
    refine ⟨zero_mem_cap_of_lt K.val hω, ?_⟩
    change inner ℝ (0 : Point) (normalVector ((Θ.angle + Real.pi : ℝ) : Real.Angle)) =
      supportValue K.val.val ((Θ.angle + Real.pi : ℝ) : Real.Angle)
    rw [K.val.property.2.2.2.2.1]
    simp
  have hfst : (edgeVertices K.val.val
      ((Θ.angle + Real.pi : ℝ) : Real.Angle)).1 = 0 := by
    apply edgeVertices_fst_eq_of_tangent_isGreatest K.val.val _ h0edge
    intro q hq
    have hfan := K.val.subset_capFan hq.1
    have hqn : inner ℝ q (normalVector (Θ.angle : Real.Angle)) = 0 := by
      have h := hq.2
      change inner ℝ q (normalVector ((Θ.angle + Real.pi : ℝ) : Real.Angle)) =
        supportValue K.val.val ((Θ.angle + Real.pi : ℝ) : Real.Angle) at h
      rw [K.val.property.2.2.2.2.1, hnormal, inner_neg_right] at h
      linarith only [h]
    let μ := inner ℝ q (tangentVector (Θ.angle : Real.Angle))
    have hqeq : μ • tangentVector (Θ.angle : Real.Angle) = q := by
      have hframe := inner_normalVector_smul_add_inner_tangentVector_smul
        q (Θ.angle : Real.Angle)
      rw [hqn, zero_smul, zero_add] at hframe
      exact hframe
    have hμ : 0 ≤ μ := by
      have hqy := hfan.2
      change 0 ≤ inner ℝ q (normalVector ((Real.pi / 2 : ℝ) : Real.Angle)) at hqy
      have hcoord := congrArg (fun p : Point ↦ p 1) hqeq
      change μ * Real.cos Θ.angle = q 1 at hcoord
      have hqy' : 0 ≤ q 1 := by
        simpa [normalVector, frame, PiLp.inner_apply] using hqy
      rw [← hcoord] at hqy'
      exact nonneg_of_mul_nonneg_left hqy' (Real.cos_pos_of_mem_Ioo
        ⟨by linarith only [Θ.angle_pos, Real.pi_pos], hω⟩)
    rw [htangent, inner_neg_right]
    simpa using neg_nonpos.mpr hμ
  have hsnd : (edgeVertices K.val.val
      ((Θ.angle + Real.pi : ℝ) : Real.Angle)).2 = C := by
    apply edgeVertices_snd_eq_of_tangent_isLeast K.val.val _ hCedge
    intro q hq
    have hqL := inner_le_supportValue K.val.val hq.1
      ((Θ.angle + Real.pi / 2 : ℝ) : Real.Angle)
    rw [show ((Θ.angle + Real.pi / 2 : ℝ) : Real.Angle) =
      (Θ.angle : Real.Angle) + ((Real.pi / 2 : ℝ) : Real.Angle) by rfl,
      normalVector_add_pi_div_two] at hqL
    change inner ℝ q (tangentVector (Θ.angle : Real.Angle)) ≤ L at hqL
    rw [htangent, hCeq, inner_neg_right, inner_neg_right, real_inner_smul_left,
      inner_tangentVector_self]
    linarith only [hqL]
  rw [exposedEdge_eq_segment_edgeVertices, hfst, hsnd, segment_symm]

theorem mem_segment_of_fst_mem_Icc_of_mem_normalLine
    {a b q : Point} {t c : ℝ} (hab : a 0 < b 0)
    (ht : t ∈ Set.Ioo 0 Real.pi)
    (ha : a ∈ normalLine (t : Real.Angle) c)
    (hb : b ∈ normalLine (t : Real.Angle) c)
    (hq : q ∈ normalLine (t : Real.Angle) c)
    (hx : q 0 ∈ Set.Icc (a 0) (b 0)) : q ∈ segment ℝ a b := by
  let r := (q 0 - a 0) / (b 0 - a 0)
  have hden : 0 < b 0 - a 0 := sub_pos.mpr hab
  have hr : r ∈ Set.Icc (0 : ℝ) 1 := by
    constructor
    · exact div_nonneg (sub_nonneg.mpr hx.1) hden.le
    · exact (div_le_one hden).2 (by linarith only [hx.2])
  rw [segment_eq_image']
  refine ⟨r, hr, ?_⟩
  change a + r • (b - a) = q
  have hxcoord : (a + r • (b - a)) 0 = q 0 := by
    dsimp [r]
    field_simp
    ring
  have hline : a + r • (b - a) ∈ normalLine (t : Real.Angle) c := by
    change inner ℝ (a + r • (b - a)) (normalVector (t : Real.Angle)) = c
    change inner ℝ a (normalVector (t : Real.Angle)) = c at ha
    change inner ℝ b (normalVector (t : Real.Angle)) = c at hb
    rw [inner_add_left, real_inner_smul_left, inner_sub_left, ha, hb, sub_self,
      mul_zero, add_zero]
  ext i
  fin_cases i
  · exact hxcoord
  · change (a + r • (b - a)) 1 = q 1
    change inner ℝ (a + r • (b - a)) (normalVector (t : Real.Angle)) = c at hline
    change inner ℝ q (normalVector (t : Real.Angle)) = c at hq
    simp [normalVector, frame, PiLp.inner_apply, Fin.sum_univ_two] at hline hq
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul] at hxcoord ⊢
    apply mul_left_cancel₀ (Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2).ne'
    linear_combination hline - hq - Real.cos t * hxcoord

theorem mem_segment_of_inner_tangent_mem_Icc_of_mem_normalLine
    {a b q : Point} {t : Real.Angle} {c : ℝ}
    (hab : inner ℝ a (tangentVector t) < inner ℝ b (tangentVector t))
    (ha : a ∈ normalLine t c) (hb : b ∈ normalLine t c)
    (hq : q ∈ normalLine t c)
    (hx : inner ℝ q (tangentVector t) ∈
      Set.Icc (inner ℝ a (tangentVector t)) (inner ℝ b (tangentVector t))) :
    q ∈ segment ℝ a b := by
  let r := (inner ℝ q (tangentVector t) - inner ℝ a (tangentVector t)) /
    (inner ℝ b (tangentVector t) - inner ℝ a (tangentVector t))
  have hden : 0 < inner ℝ b (tangentVector t) - inner ℝ a (tangentVector t) :=
    sub_pos.mpr hab
  have hr : r ∈ Set.Icc (0 : ℝ) 1 := by
    constructor
    · exact div_nonneg (sub_nonneg.mpr hx.1) hden.le
    · exact (div_le_one hden).2 (by linarith only [hx.2])
  rw [segment_eq_image']
  refine ⟨r, hr, ?_⟩
  change a + r • (b - a) = q
  have hn : inner ℝ (a + r • (b - a)) (normalVector t) =
      inner ℝ q (normalVector t)
      := by
    change inner ℝ a (normalVector t) = c at ha
    change inner ℝ b (normalVector t) = c at hb
    change inner ℝ q (normalVector t) = c at hq
    rw [inner_add_left, real_inner_smul_left, inner_sub_left, ha, hb, sub_self,
      mul_zero, add_zero, hq]
  have htangent : inner ℝ (a + r • (b - a)) (tangentVector t) =
      inner ℝ q (tangentVector t)
      := by
    rw [inner_add_left, real_inner_smul_left, inner_sub_left]
    dsimp [r]
    field_simp
    ring
  rw [← inner_normalVector_smul_add_inner_tangentVector_smul
      (a + r • (b - a)) t,
    ← inner_normalVector_smul_add_inner_tangentVector_smul q t, hn, htangent]

end

end MovingSofa.CapContacts
