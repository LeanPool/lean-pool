/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Library.Common.WeakGradient
public import LeanPool.SolaUnique.Library.Positive.Weak.Defs

/-!
# Structural bounds, reflections, and transformations of supersolutions
-/

public section

open MeasureTheory Filter Topology Metric PLaplace.Positive

namespace PLaplace

/-- A weak supersolution restricts to a smaller open set. -/
theorem isSupersolution_mono {n : ℕ} {Q V : TopologicalSpace.Opens (Fin n → ℝ)} {p : ℝ}
    {b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)} {u : (Fin n → ℝ) → ℝ}
    {G : (Fin n → ℝ) → (Fin n → ℝ)} (h : IsSupersolution Q p b u G)
    (hV : (V : Set (Fin n → ℝ)) ⊆ Q) : IsSupersolution V p b u G := by
  obtain ⟨hp, ⟨hu, hG, hW⟩, htest⟩ := h
  refine ⟨hp, ⟨fun W hc hW' => hu W hc (hW'.trans hV), fun W hc hW' => hG W hc (hW'.trans hV),
    PLaplace.hasWeakGradient_mono hW hV⟩, fun φ hφ hφc hφV hφ0 => ?_⟩
  obtain ⟨h1, h2⟩ := htest φ hφ hφc (hφV.trans hV) hφ0
  have z : ∀ x ∈ (Q : Set (Fin n → ℝ)) \ V,
      dot (b x (G x)) (fun i => fderiv ℝ φ x (Pi.single i 1)) = 0 := by
    intro x hx
    have hx' : x ∉ tsupport (fderiv ℝ φ) := fun h' => hx.2 (hφV (tsupport_fderiv_subset ℝ h'))
    rw [image_eq_zero_of_notMem_tsupport hx']
    simp [dot]
  refine ⟨h1.mono_measure (Measure.restrict_mono hV le_rfl), ?_⟩
  rw [← setIntegral_eq_of_subset_of_forall_sdiff_eq_zero Q.isOpen.measurableSet hV z]
  exact h2

/-- Adding a constant to a weak supersolution preserves its supersolution property. -/
theorem isSupersolution_add_const {n : ℕ} {Q : TopologicalSpace.Opens (Fin n → ℝ)} {p : ℝ}
    {b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)} {u : (Fin n → ℝ) → ℝ}
    {G : (Fin n → ℝ) → (Fin n → ℝ)} (h : IsSupersolution Q p b u G) (c : ℝ) :
    IsSupersolution Q p b (fun y => u y + c) G := by
  obtain ⟨hp, ⟨hu, hG, hW⟩, htest⟩ := h
  refine ⟨hp, ⟨fun V hc hV => ?_, hG, ?_⟩, htest⟩
  · have : IsFiniteMeasure (volume.restrict (V : Set (Fin n → ℝ))) :=
      isFiniteMeasure_restrict.2 ((measure_mono subset_closure).trans_lt hc.measure_lt_top).ne
    exact (hu V hc hV).add (memLp_const c)
  · intro i φ hφ hφc hφQ
    obtain ⟨h1, h2, h3⟩ := hW i φ hφ hφc hφQ
    have hd : Integrable (fun x => fderiv ℝ φ x (Pi.single i 1))
        (volume.restrict (Q : Set (Fin n → ℝ))) :=
      (PLaplace.integrable_fderiv hφ hφc (Pi.single i 1)).restrict
    have hd0 : ∫ x in (Q : Set (Fin n → ℝ)), fderiv ℝ φ x (Pi.single i 1) = 0 := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => ?_)]
      · exact PLaplace.integral_fderiv_eq_zero hφ hφc (Pi.single i 1)
      · have hx' : x ∉ tsupport (fderiv ℝ φ) := fun h' => hx (hφQ (tsupport_fderiv_subset ℝ h'))
        rw [image_eq_zero_of_notMem_tsupport hx']
        simp
    have e : (fun x => (u x + c) * fderiv ℝ φ x (Pi.single i 1)) =
        fun x => u x * fderiv ℝ φ x (Pi.single i 1) + c * fderiv ℝ φ x (Pi.single i 1) := by
      funext x; ring
    refine ⟨?_, h2, ?_⟩
    · rw [e]
      exact h1.add (hd.const_mul c)
    · rw [e, integral_add h1 (hd.const_mul c), integral_const_mul, hd0, mul_zero, add_zero]
      exact h3

/-- Almost-everywhere equality of the value and gradient preserves weak supersolutions. -/
theorem isSupersolution_congr {n : ℕ} {Q : TopologicalSpace.Opens (Fin n → ℝ)} {p : ℝ}
    {b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)} {v : (Fin n → ℝ) → ℝ}
    {G H : (Fin n → ℝ) → (Fin n → ℝ)} (h : IsSupersolution Q p b v G)
    (hGH : G =ᵐ[volume.restrict (Q : Set (Fin n → ℝ))] H) : IsSupersolution Q p b v H := by
  obtain ⟨hp, hS, htest⟩ := h
  refine ⟨hp, PLaplace.memSobolevLoc_congr hS (fun _ _ => rfl) hGH, fun φ hφ hφc hφQ hφ0 => ?_⟩
  obtain ⟨h1, h2⟩ := htest φ hφ hφc hφQ hφ0
  have e : (fun x => dot (b x (G x)) (fun i => fderiv ℝ φ x (Pi.single i 1)))
      =ᵐ[volume.restrict (Q : Set (Fin n → ℝ))]
      fun x => dot (b x (H x)) (fun i => fderiv ℝ φ x (Pi.single i 1)) := by
    filter_upwards [hGH] with x hx
    rw [hx]
  exact ⟨h1.congr e, (integral_congr_ae e) ▸ h2⟩

/-- The structural field conditions restrict to any smaller open set. -/
theorem structureOn_mono {n : ℕ} {Q D : TopologicalSpace.Opens (Fin n → ℝ)} {p ν Λ : ℝ}
    {b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)} (hb : StructureOn Q p ν Λ b)
    (hDQ : (D : Set (Fin n → ℝ)) ⊆ Q) : StructureOn D p ν Λ b := by
  obtain ⟨hp, ⟨hb1, hb2⟩, hb3⟩ := hb
  have hμ : volume.restrict (D : Set (Fin n → ℝ)) ≤ volume.restrict (Q : Set (Fin n → ℝ)) :=
    Measure.restrict_mono hDQ le_rfl
  exact ⟨hp, ⟨fun z => (hb1 z).mono_measure hμ, ae_mono hμ hb2⟩, ae_mono hμ hb3⟩

/-- Increasing the growth constant preserves the structural conditions. -/
theorem structureOn_mono_growth {n : ℕ} {Q : TopologicalSpace.Opens (Fin n → ℝ)} {p ν Λ Λ' : ℝ}
    {b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)} (hb : Positive.StructureOn Q p ν Λ b)
    (hΛ : Λ ≤ Λ') : Positive.StructureOn Q p ν Λ' b := by
  obtain ⟨hp, hc, hs⟩ := hb
  refine ⟨hp, hc, ?_⟩
  filter_upwards [hs] with x hx ξ
  exact ⟨(hx ξ).1, (hx ξ).2.trans
    (mul_le_mul_of_nonneg_right hΛ (Real.rpow_nonneg (PLaplace.len_nonneg ξ) _))⟩

/-- The reflected flux field obeys the original structural bounds. -/
theorem structureOn_reflect {n : ℕ} {Q : TopologicalSpace.Opens (Fin n → ℝ)} {p ν Λ : ℝ}
    {b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)} (hb : StructureOn Q p ν Λ b) :
    StructureOn Q p ν Λ (fun x ξ => -b x (-ξ)) := by
  obtain ⟨hp, ⟨hbm, hbc⟩, hbs⟩ := hb
  refine ⟨hp, ⟨fun z => (hbm (-z)).neg, ?_⟩, ?_⟩
  · filter_upwards [hbc] with x hx
    exact (hx.comp continuous_neg).neg
  · filter_upwards [hbs] with x hx ξ
    obtain ⟨h1, h2⟩ := hx (-ξ)
    have hd : dot (-b x (-ξ)) ξ = dot (b x (-ξ)) (-ξ) := by simp [dot]
    rw [PLaplace.len_neg] at h1 h2
    refine ⟨?_, ?_⟩
    · rw [hd]
      exact h1
    · rw [PLaplace.len_neg]
      exact h2

/-- Negating a subsolution gives a supersolution for the reflected field. -/
theorem isSupersolution_reflect {n : ℕ} {Q : TopologicalSpace.Opens (Fin n → ℝ)} {p : ℝ}
    {b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)} {h : (Fin n → ℝ) → ℝ}
    {H : (Fin n → ℝ) → (Fin n → ℝ)} (hsub : IsSubsolution Q p b h H) :
    IsSupersolution Q p (fun x ξ => -b x (-ξ)) (fun x => -h x) (fun x => -H x) := by
  obtain ⟨hp, hjet, htest⟩ := hsub
  refine ⟨hp, PLaplace.memSobolevLoc_neg hjet, fun φ hφ hc hs h0 => ?_⟩
  obtain ⟨i1, i2⟩ := htest φ hφ hc hs h0
  simp only [neg_neg, PLaplace.dot_neg_left]
  refine ⟨i1.neg, ?_⟩
  rw [integral_neg]
  linarith

/-- Negating a supersolution gives a subsolution for the reflected field. -/
theorem isSubsolution_reflect {n : ℕ} {Q : TopologicalSpace.Opens (Fin n → ℝ)} {p : ℝ}
    {b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)} {h : (Fin n → ℝ) → ℝ}
    {H : (Fin n → ℝ) → (Fin n → ℝ)} (hsup : IsSupersolution Q p b h H) :
    IsSubsolution Q p (fun x ξ => -b x (-ξ)) (fun x => -h x) (fun x => -H x) := by
  obtain ⟨hp, hjet, htest⟩ := hsup
  refine ⟨hp, PLaplace.memSobolevLoc_neg hjet, fun φ hφ hc hs h0 => ?_⟩
  obtain ⟨i1, i2⟩ := htest φ hφ hc hs h0
  simp only [neg_neg, PLaplace.dot_neg_left]
  refine ⟨i1.neg, ?_⟩
  rw [integral_neg]
  linarith

/-- The growth bound forces the flux to vanish at the zero vector almost everywhere. -/
theorem flux_at_zero {n : ℕ} {Q : TopologicalSpace.Opens (Fin n → ℝ)} {p ν Λ : ℝ}
    {b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)} (hb : StructureOn Q p ν Λ b) :
    ∀ᵐ x ∂(volume.restrict (Q : Set (Fin n → ℝ))), b x 0 = 0 := by
  obtain ⟨hp, -, hbs⟩ := hb
  filter_upwards [hbs] with x hx
  have h1 := (hx 0).2
  rw [PLaplace.len_zero, Real.zero_rpow (by linarith), mul_zero] at h1
  exact norm_le_zero_iff.1 ((PLaplace.norm_le_len _).trans h1)

/-- If the integrated monotonicity defect of the truncated gradient difference is nonpositive, that
difference vanishes almost everywhere. -/
theorem truncated_grad_eq_zero_of_monoDefect {n : ℕ} {μ : Measure (Fin n → ℝ)}
    {b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)} {A₁ A₂ G : (Fin n → ℝ) → (Fin n → ℝ)}
    {f : (Fin n → ℝ) → ℝ}
    (hm : ∀ᵐ x ∂μ, ∀ ξ η : Fin n → ℝ, ξ ≠ η → 0 < dot (b x ξ - b x η) (ξ - η))
    (hG : ∀ᵐ x ∂μ, G x = if 0 < f x then A₁ x - A₂ x else 0)
    (i₁ : Integrable (fun x => dot (b x (A₁ x)) (G x)) μ)
    (i₂ : Integrable (fun x => dot (b x (A₂ x)) (G x)) μ)
    (hI : ∫ x, dot (b x (A₁ x)) (G x) ∂μ ≤ ∫ x, dot (b x (A₂ x)) (G x) ∂μ) :
    ∀ᵐ x ∂μ, G x = 0 := by
  have hJnn : 0 ≤ᵐ[μ] fun x => dot (b x (A₁ x)) (G x) - dot (b x (A₂ x)) (G x) := by
    filter_upwards [hG, hm] with x h1 h2
    change (0 : ℝ) ≤ _
    rw [← PLaplace.dot_sub_left, h1]
    by_cases hS : 0 < f x
    · rw [ite_eq_left hS]
      by_cases he : A₁ x = A₂ x
      · exact le_of_eq (by rw [he, sub_self, sub_self, PLaplace.dot_zero])
      · exact (h2 _ _ he).le
    · simp only [ite_eq_right hS, PLaplace.dot_zero, le_refl]
  have hJ0 : ∫ x, (dot (b x (A₁ x)) (G x) - dot (b x (A₂ x)) (G x)) ∂μ = 0 :=
    le_antisymm (by rw [integral_sub i₁ i₂]; linarith) (integral_nonneg_of_ae hJnn)
  have hJae := (integral_eq_zero_iff_of_nonneg_ae hJnn (i₁.sub i₂)).1 hJ0
  filter_upwards [hJae, hG, hm] with x h0 h1 h2
  rw [h1]
  by_cases hS : 0 < f x
  · rw [ite_eq_left hS, sub_eq_zero]
    by_contra he
    have h3 := h2 _ _ he
    have h0' : dot (b x (A₁ x)) (G x) - dot (b x (A₂ x)) (G x) = 0 := h0
    rw [← PLaplace.dot_sub_left, h1, ite_eq_left hS] at h0'
    linarith
  · rw [ite_eq_right hS]

/-- A constant plus a weak supersolution is a supersolution with the same gradient. -/
theorem isSupersolution_const_add {n : ℕ} {Q : TopologicalSpace.Opens (Fin n → ℝ)} {p : ℝ}
    {b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)} {u : (Fin n → ℝ) → ℝ}
    {G : (Fin n → ℝ) → (Fin n → ℝ)} (h : IsSupersolution Q p b u G) (M : ℝ) :
    IsSupersolution Q p b (fun x => M + u x) G := by
  simpa only [add_comm M] using isSupersolution_add_const h M

/-- The structural field conditions restrict along the order on open sets. -/
theorem structureOn_mono_opens {n : ℕ} {Q V : TopologicalSpace.Opens (Fin n → ℝ)} {p ν Λ : ℝ}
    {b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)} (hVQ : V ≤ Q)
    (hb : Positive.StructureOn Q p ν Λ b) : Positive.StructureOn V p ν Λ b :=
  structureOn_mono hb (SetLike.coe_subset_coe.2 hVQ)

end PLaplace
