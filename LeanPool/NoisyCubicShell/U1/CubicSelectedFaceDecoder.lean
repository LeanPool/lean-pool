/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.NoisyCubicShell.U1.CubicSelectedPhysicalContest
public import LeanPool.NoisyCubicShell.U1.FaceErrorLimit
public import LeanPool.NoisyCubicShell.U1.TriangleContestScore

/-! # Cubic Selected Face Decoder -/

@[expose] public section

namespace U1.Chi
open Finset U1.OpenFace
noncomputable section
attribute [local instance] Classical.propDecidable

/-- The single original additive detector bit (true marks a flip). -/
def detectorBit (e : Bool) : Bit :=
  if e then 1 else 0

theorem bitSign_detectorBit (e : Bool) : bitSign (detectorBit e) = sign e := by
  cases e <;> simp [detectorBit, bitSign, sign]

theorem bitSign_bad (a : Bit) : bitSign a = sign (decide (a ≠ 0)) := by
  by_cases h : a = 0 <;> simp [h, bitSign, sign]

/-- The actual shell output, with the original clean labels, thermal parity and
independent detector flip added on their shared coordinates. -/
def selectedShellOutput {R : ℕ} (g : RF →+ Bit) (v : CubeOutput R) (e : ↥(sites R) → Bool) :
    CubeOutput R := fun p => g (siteM p.val) + v p + detectorBit (e p)

/-- The original physical shell coordinate used by one placed triangle vertex. -/
def selectedFaceSite {R : ℕ} (A : FaceLayout R) (q : FaceParts R) (p : ↥(triangleGrid A.N)) :
    ↥(sites R) :=
  let ⟨hi, hj⟩ := center_index_bounds (R - R / 100) R (Nat.sub_le _ _) q
  ⟨placedTriangleSite R (R / 100) (centerI q) (centerJ q) p.val,
    placedTriangleSite_mem R (R / 100) A.N (centerI q) (centerJ q) p.val
      (by have := A.large; omega) rfl A.modest ⟨by positivity, by exact_mod_cast hi⟩
      ⟨by positivity, by exact_mod_cast hj⟩ p.property⟩

theorem selectedFaceSite_injective {R : ℕ} (A : FaceLayout R) (q : FaceParts R) :
    Function.Injective (selectedFaceSite A q) :=
  by
  intro a b h
  apply Subtype.ext
  have h' := congrArg Subtype.val h
  have hx := congrArg (fun p : Site => p.1) h'
  have hz := congrArg (fun p : Site => p.2.2) h'
  change
    centerI q - (R / 100 : ℕ) + (a.val.1 : ℤ) =
      centerI q - (R / 100 : ℕ) + (b.val.1 : ℤ) at hx
  change
    centerJ q - (R / 100 : ℕ) + (a.val.2 : ℤ) =
      centerJ q - (R / 100 : ℕ) + (b.val.2 : ℤ) at hz
  exact Prod.ext (by omega) (by omega)

theorem selectedFaceSite_plane {R : ℕ} (A : FaceLayout R) (q : FaceParts R)
    (p : ↥(triangleGrid A.N)) : axisCoordinate .y (selectedFaceSite A q p).val = -(R : ℤ) :=
  rfl

theorem selectedFaceSite_read {R : ℕ} (A : FaceLayout R) (q : FaceParts R) (y : CubeOutput R)
    (p : ↥(triangleGrid A.N)) : observeFaceTriangle A q y p = y (selectedFaceSite A q p) :=
  rfl

/-- Original observed shell law conditional only on the clean field (heat is
averaged over the selected thermal joint, not revealed to the decoder). -/
def selectedShellMass {Z : Type*} [Fintype Z] {R : ℕ} (Q : Z → Site) (a : ↥(sites R) → Z)
    (u : ℝ) (hu : 0 ≤ u) (hs : 629856 * u < 1) (δ : ℝ) (g : RF →+ Bit) : CubeOutput R → ℝ :=
  pushFiniteMass
    (fun p : (Z → Bit) × (↥(sites R) → Bool) =>
      selectedThermalAtom u hu hs Q p.1 * physicalDetectorMass δ p.2)
    (fun p => selectedShellOutput g (p.1 ∘ a) p.2)

/-- Lifting the triangle Hamming difference gives the exact physical shell score
on the distinct planar disagreement sites, with true clean labels canceled. -/
theorem selectedFace_contest_score {Z : Type*} {R : ℕ} (A : FaceLayout R) (q : FaceParts R)
    (g : RF →+ Bit) (v : Child A.N) (a : ↥(sites R) → Z) (h : Z → Bit)
    (e : ↥(sites R) → Bool) :
    let u := cleanFaceWord A g q
    let S := (contestSites u v).image (selectedFaceSite A q)
    let y := observeFaceTriangle A q (selectedShellOutput g (h ∘ a) e)
    triangleHamming y v ≤ triangleHamming y u ↔ selectedContestScore a S h e ≤ 0 :=
  by
  dsimp only
  rw [triangleContest_event]
  have hsum :
    (∑ p ∈ contestSites (cleanFaceWord A g q) v,
        bitSign
          (observeFaceTriangle A q (selectedShellOutput g (h ∘ a) e) p -
            triangleReadout (cleanFaceWord A g q) p)) =
      selectedContestScore a
        ((contestSites (cleanFaceWord A g q) v).image (selectedFaceSite A q)) h e :=
    by
    unfold selectedContestScore
    rw [sum_image (selectedFaceSite_injective A q).injOn]
    apply sum_congr rfl
    intro p _
    rw [selectedFaceSite_read]
    have hc := congrFun (observeFaceTriangle_clean A q g) p
    rw [selectedFaceSite_read] at hc
    change
      g (siteM (selectedFaceSite A q p).val) = triangleReadout (cleanFaceWord A g q) p at hc
    rw [← hc]
    change
      bitSign
          ((g (siteM (selectedFaceSite A q p).val) + h (a (selectedFaceSite A q p)) +
              detectorBit (e (selectedFaceSite A q p))) -
            g (siteM (selectedFaceSite A q p).val)) =
        _
    rw [show
        (g (siteM (selectedFaceSite A q p).val) + h (a (selectedFaceSite A q p)) +
              detectorBit (e (selectedFaceSite A q p))) -
            g (siteM (selectedFaceSite A q p).val) =
          h (a (selectedFaceSite A q p)) + detectorBit (e (selectedFaceSite A q p))
        by ring]
    rw [bitSign_add, bitSign_detectorBit, bitSign_bad]
  rw [hsum]

/-- Actual selected colored-heat/detector mixture gives the physical contest
for the native triangle, without distributing or approximating its heat. -/
theorem selectedFace_contest {Z : Type*} [Fintype Z] {R : ℕ} (hDet : NativeDetectorContest)
    (A : FaceLayout R) (q : FaceParts R) (g : RF →+ Bit) (v : Child A.N)
    (hv : v ∈ oppositeWords (R / 100) (cleanFaceWord A g q)) (Q : Z → Site)
    (a : ↥(sites R) → Z) (hQ : ∀ p, Q (a p) = p.val) (u B δ : ℝ) (hu : 0 ≤ u)
    (hs : 629856 * u < 1) (hB : 0 ≤ B) (hAct : 157464 * (u * Real.exp (8 * 3 * B)) ≤ 1 / 9)
    (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1) :
    triangleContest (cleanFaceWord A g q) v
        (localTriangleMass A q (selectedShellMass Q a u hu hs δ g)) ≤
      Real.exp (-δ ^ 2 * (codeWeight (cleanFaceWord A g q - v) : ℝ) / 8) +
        Real.exp (-B * Real.sqrt (codeWeight (cleanFaceWord A g q - v) : ℝ)) :=
  by
  let S := (contestSites (cleanFaceWord A g q) v).image (selectedFaceSite A q)
  have hC : S.card = codeWeight (cleanFaceWord A g q - v) :=
    by
    change ((contestSites _ _).image _).card = _
    rw [card_image_of_injective _ (selectedFaceSite_injective A q), contestSites_card]
  have hUV : cleanFaceWord A g q - v ≠ 0 :=
    by
    apply sub_ne_zero.mpr
    intro he
    exact (mem_filter.mp hv).2 (by rw [he])
  have hS : S.Nonempty := card_pos.mp (hC.symm ▸ codeWeight_pos_of_nonzero _ hUV)
  have hi : Set.InjOn (Q ∘ a) (↑S : Set ↥(sites R)) :=
    by
    intro x _ y _ he
    apply Subtype.ext
    change Q (a x) = Q (a y) at he
    simpa only [hQ] using he
  have hPlane : ∀ w ∈ S, axisCoordinate .y (Q (a w)) = -(R : ℤ) :=
    by
    intro w hw
    obtain ⟨p, _, rfl⟩ := mem_image.mp hw
    rw [hQ, selectedFaceSite_plane]
  have ht :=
    selected_physical_planar_contest hDet Q a S hS hi .y (-(R : ℤ)) hPlane u B δ hu hs hB hAct
      hδ₀ hδ₁
  rw [hC] at ht
  unfold triangleContest localTriangleMass selectedShellMass
  rw [finiteEventMass_push, finiteEventMass_push]
  refine
    (show
          _ =
            (∑ h,
              selectedThermalAtom u hu hs Q h *
                finiteEventMass (physicalDetectorMass δ)
                  (fun e => selectedContestScore a S h e ≤ 0))
          from ?_).le.trans
      ht
  unfold finiteEventMass
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro h _
  rw [mul_sum]
  apply sum_congr rfl
  intro e _
  have he := selectedFace_contest_score A q g v a h e
  dsimp only [Prod.fst, Prod.snd]
  by_cases hx : selectedContestScore a S h e ≤ 0
  · rw [ite_eq_left (he.mpr hx), ite_eq_left hx]
  · rw [ite_eq_right (fun h => hx (he.mp h)), ite_eq_right hx, mul_zero]

/-- Exact selected clean-center negative-face bound at the inverse-radius
operating scale; the independent ground instance can be averaged afterward. -/
theorem selectedFace_clean_error {Z : Type*} [Fintype Z] {R : ℕ}
    (hDet : NativeDetectorContest) (A : FaceLayout R) (g : RF →+ Bit) (Q : Z → Site)
    (a : ↥(sites R) → Z) (hQ : ∀ p, Q (a p) = p.val) (u B δ : ℝ) (hu : 0 ≤ u)
    (hs : 629856 * u < 1) (hAct : 157464 * (u * Real.exp (8 * 3 * B)) ≤ 1 / 9)
    (hB : 131072 ≤ B) (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1) (hScale : 52428800 ≤ δ ^ 2 * (R : ℝ)) :
    finiteEventMass (selectedShellMass Q a u hu hs δ g)
        (fun y => faceCenterDecode A y ≠ g 1) ≤
      faceErrorEnvelope R (δ ^ 2) B :=
  by
  obtain ⟨hα, hβ⟩ := scaled_triangle_thresholds A (δ ^ 2) B (sq_nonneg _) hScale hB
  refine faceCenterDecode_bound A g _ ?_ (δ ^ 2) B (sq_nonneg _) (by linarith) hα hβ ?_
  · intro y
    apply pushFiniteMass_nonneg
    intro p
    exact
      mul_nonneg (selectedThermalAtom_nonneg u hu hs Q p.1)
        (physicalDetectorMass_nonneg δ hδ₀ hδ₁ p.2)
  · exact fun q v hv =>
      selectedFace_contest hDet A q g v hv Q a hQ u B δ hu hs (by linarith) hAct hδ₀ hδ₁

end
end U1.Chi
