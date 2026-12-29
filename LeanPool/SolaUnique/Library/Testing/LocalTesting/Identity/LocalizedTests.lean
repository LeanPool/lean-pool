/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Library.Testing.LocalTesting.Identity.FiniteEnergyTesting

/-!
# Localization and bounded Borel tests

Shift and restrict superharmonic functions and their Riesz measures.
Extend the smooth-test estimates to bounded Borel tests by approximation.
-/

public section

open MeasureTheory Filter Topology
open scoped ContDiff NNReal

namespace PLaplace.Testing

section

open Metric

/-! ### Shifting and restricting a superharmonic function and its Riesz measure -/

theorem KT3_lt_sub_iff (a v : EReal) (c : ℝ) : a < v - c ↔ a + c < v := by
  rw [← not_le, ← not_le,
    EReal.sub_le_iff_le_add (Or.inl (EReal.coe_ne_bot c)) (Or.inl (EReal.coe_ne_top c))]

theorem KT3_le_sub_iff (a v : EReal) (c : ℝ) : a ≤ v - c ↔ a + c ≤ v :=
  EReal.le_sub_iff_add_le (Or.inl (EReal.coe_ne_bot c)) (Or.inl (EReal.coe_ne_top c))

theorem KT3_sub_ne_bot {v : EReal} (hv : v ≠ ⊥) (c : ℝ) : v - c ≠ ⊥ := by
  induction v using EReal.rec with
  | bot => exact absurd rfl hv
  | coe a => exact EReal.coe_ne_bot (a - c)
  | top => rw [EReal.top_sub_coe]; exact top_ne_bot

theorem KT3_sub_ne_top {v : EReal} (hv : v ≠ ⊤) (c : ℝ) : v - c ≠ ⊤ := by
  induction v using EReal.rec with
  | bot => rw [EReal.bot_sub]; exact bot_ne_top
  | coe a => exact EReal.coe_ne_top (a - c)
  | top => exact absurd rfl hv

theorem KT3_toReal_sub {v : EReal} (hb : v ≠ ⊥) (ht : v ≠ ⊤) (c : ℝ) :
    (v - c).toReal = v.toReal - c := by
  rw [← EReal.coe_toReal ht hb, ← EReal.coe_sub, EReal.toReal_coe, EReal.toReal_coe]

/-- Adding a constant keeps a weak gradient. -/
theorem KT3_hasWeakGradient_add_const {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    {f : (Fin n → ℝ) → ℝ} {G : (Fin n → ℝ) → (Fin n → ℝ)} (h : HasWeakGradient Ω f G) (c : ℝ) :
    HasWeakGradient Ω (fun x => f x + c) G := by
  intro i φ hφ hc hs
  obtain ⟨h1, h2, h3⟩ := h i φ hφ hc hs
  have hφ' : Continuous fun x => fderiv ℝ φ x (Pi.single i 1) :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hd : Integrable (fun x => fderiv ℝ φ x (Pi.single i 1)) :=
    hφ'.integrable_of_hasCompactSupport (hc.fderiv_apply ℝ (Pi.single i 1))
  have hs' : tsupport (fun x => fderiv ℝ φ x (Pi.single i 1)) ⊆ (Ω : Set (Fin n → ℝ)) :=
    (tsupport_fderiv_apply_subset ℝ _).trans hs
  refine ⟨(h1.add (hd.restrict.const_mul c)).congr
    (Eventually.of_forall fun x => by simp only [Pi.add_apply]; ring), h2, ?_⟩
  have e : ∫ x in (Ω : Set (Fin n → ℝ)), fderiv ℝ φ x (Pi.single i 1) = 0 := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx =>
      image_eq_zero_of_notMem_tsupport (fun h => hx (hs' h))]
    exact PLaplace.integral_fderiv_single_eq_zero hφ hc i
  have e2 : ∫ x in (Ω : Set (Fin n → ℝ)), (f x + c) * fderiv ℝ φ x (Pi.single i 1) =
      (∫ x in (Ω : Set (Fin n → ℝ)), f x * fderiv ℝ φ x (Pi.single i 1)) +
        c * ∫ x in (Ω : Set (Fin n → ℝ)), fderiv ℝ φ x (Pi.single i 1) := by
    rw [← integral_const_mul, ← integral_add h1 (hd.restrict.const_mul c)]
    exact integral_congr_ae (Eventually.of_forall fun x => by ring)
  rw [e2, e, mul_zero, add_zero]
  exact h3

/-- A local jet keeps its gradient under an a.e. change of the function. -/
theorem KT3_memSobolevLoc_congr_fun {n : ℕ} {Q : TopologicalSpace.Opens (Fin n → ℝ)} {r : ℝ}
    {hr : 1 ≤ r} {f g : (Fin n → ℝ) → ℝ} {H : (Fin n → ℝ) → (Fin n → ℝ)}
    (h : MemSobolevLoc Q r hr f H) (hfg : f =ᵐ[volume.restrict (Q : Set (Fin n → ℝ))] g) :
    MemSobolevLoc Q r hr g H :=
  ⟨fun V hVc hVQ => (h.1 V hVc hVQ).ae_eq
    (ae_restrict_of_ae_restrict_of_subset (subset_closure.trans hVQ) hfg),
    h.2.1, PLaplace.hasWeakGradient_congr_ae h.2.2 hfg (EventuallyEq.refl _ _)⟩

/-- Adding a constant keeps a local jet. -/
theorem KT3_memSobolevLoc_add_const {n : ℕ} {Q : TopologicalSpace.Opens (Fin n → ℝ)} {r : ℝ}
    {hr : 1 ≤ r} {f : (Fin n → ℝ) → ℝ} {H : (Fin n → ℝ) → (Fin n → ℝ)}
    (h : MemSobolevLoc Q r hr f H) (c : ℝ) : MemSobolevLoc Q r hr (fun x => f x + c) H := by
  refine ⟨fun V hVc hVQ => ?_, h.2.1, KT3_hasWeakGradient_add_const h.2.2 c⟩
  have : IsFiniteMeasure (volume.restrict (V : Set (Fin n → ℝ))) :=
    isFiniteMeasure_restrict.2 ((measure_mono subset_closure).trans_lt hVc.measure_lt_top).ne
  exact (h.1 V hVc hVQ).add (memLp_const c)

/-- A local jet on `Q` is a local jet on every open `V ⊆ Q`. -/
theorem KT3_memSobolevLoc_mono {n : ℕ} {Q V : TopologicalSpace.Opens (Fin n → ℝ)} {r : ℝ}
    {hr : 1 ≤ r} {f : (Fin n → ℝ) → ℝ} {H : (Fin n → ℝ) → (Fin n → ℝ)}
    (h : MemSobolevLoc Q r hr f H) (hVQ : (V : Set (Fin n → ℝ)) ⊆ (Q : Set (Fin n → ℝ))) :
    MemSobolevLoc V r hr f H :=
  ⟨fun W hWc hWV => h.1 W hWc (hWV.trans hVQ), fun W hWc hWV => h.2.1 W hWc (hWV.trans hVQ),
    KT3_hasWeakGradient_mono hVQ h.2.2⟩

/-- A shift of a superharmonic function by a constant, restricted to an open `V ⊆ Q` in whose
components it is finite somewhere, is superharmonic on `V`. -/
theorem KT3_isSuperharmonic_sub {n : ℕ} {Q V : TopologicalSpace.Opens (Fin n → ℝ)} {p : ℝ}
    {b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)} {u : (Fin n → ℝ) → EReal}
    (hu : Positive.IsSuperharmonic Q p b u)
    (hVQ : (V : Set (Fin n → ℝ)) ⊆ (Q : Set (Fin n → ℝ)))
    (hcomp : ∀ x ∈ (V : Set (Fin n → ℝ)),
      ∃ y ∈ connectedComponentIn (V : Set (Fin n → ℝ)) x, u y ≠ ⊥ ∧ u y ≠ ⊤) (c : ℝ) :
    Positive.IsSuperharmonic V p b (fun y => u y - (c : EReal)) := by
  obtain ⟨⟨ν₀, Λ₀, hν₀, hΛ₀, hb₀, hm₀⟩, hp1, hbot, hlsc, -, hcmp⟩ := hu
  refine ⟨⟨ν₀, Λ₀, hν₀, hΛ₀, PLaplace.structureOn_mono hb₀ hVQ,
    ae_restrict_of_ae_restrict_of_subset hVQ hm₀⟩, hp1, fun x hx => KT3_sub_ne_bot (hbot x (hVQ
        hx)) c,
    ?_, ?_, ?_⟩
  · intro x hx y hy
    have h := (hlsc.mono hVQ) x hx (y + c) ((KT3_lt_sub_iff _ _ c).1 hy)
    filter_upwards [h] with x' hx'
    exact (KT3_lt_sub_iff _ _ c).2 hx'
  · intro x hx
    obtain ⟨y, hy, h1, h2⟩ := hcomp x hx
    exact ⟨y, hy, KT3_sub_ne_bot h1 c, KT3_sub_ne_top h2 c⟩
  · intro D hDc hDV h hcont ⟨H, hsub, hsup⟩ hfr y hy
    have hshift : ∀ {g : (Fin n → ℝ) → ℝ}, MemSobolevLoc D p hp1.le g H →
        MemSobolevLoc D p hp1.le (fun x => g x + c) H := fun hg => KT3_memSobolevLoc_add_const hg c
    obtain ⟨hp₁, hS₁, ht₁⟩ := hsub
    obtain ⟨hp₂, hS₂, ht₂⟩ := hsup
    have key := hcmp D hDc (hDV.trans hVQ) (fun x => h x + c) (hcont.add continuousOn_const)
      ⟨H, ⟨hp₁, KT3_memSobolevLoc_add_const hS₁ c, ht₁⟩,
        ⟨hp₂, KT3_memSobolevLoc_add_const hS₂ c, ht₂⟩⟩
      (fun z hz => by
        have := (KT3_le_sub_iff _ _ c).1 (hfr z hz)
        exact_mod_cast this) y hy
    refine (KT3_le_sub_iff _ _ c).2 ?_
    exact_mod_cast key

/-- The Riesz measure of a superharmonic function, transferred to an open `V ⋐ Q`, is the Riesz
measure on `V` of every constant shift of the function. -/
theorem KT3_isRieszMeasure_sub {n : ℕ} {Q V : TopologicalSpace.Opens (Fin n → ℝ)}
    {b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)} {u : (Fin n → ℝ) → EReal} {μ : Measure Q}
    (hμ : Positive.IsRieszMeasure Q b u μ) (hVc : IsCompact (closure (V : Set (Fin n → ℝ))))
    (hVQ : closure (V : Set (Fin n → ℝ)) ⊆ (Q : Set (Fin n → ℝ))) (c : ℝ) :
    Positive.IsRieszMeasure V b (fun y => u y - (c : EReal))
      (Measure.comap (Subtype.val : V → Fin n → ℝ) (μ.map (Subtype.val : Q → Fin n → ℝ))) := by
  obtain ⟨hfin, -, hlf, G, hGS, hGF, hid⟩ := hμ
  have hV' : (V : Set (Fin n → ℝ)) ⊆ (Q : Set (Fin n → ℝ)) := subset_closure.trans hVQ
  have : IsLocallyFiniteMeasure μ := hlf
  have := KT3_isFiniteMeasure_transfer μ hVc hVQ
  have : LocallyCompactSpace V := V.isOpen.locallyCompactSpace
  have hfinV := ae_restrict_of_ae_restrict_of_subset hV' hfin
  refine ⟨?_, inferInstance, inferInstance, G, ?_, fun W hWc hWV => hGF W hWc (hWV.trans hV'),
    fun φ hφ hφc hφV => ?_⟩
  · filter_upwards [hfinV] with x hx
    exact ⟨KT3_sub_ne_bot hx.1 c, KT3_sub_ne_top hx.2 c⟩
  · refine KT3_memSobolevLoc_congr_fun (KT3_memSobolevLoc_add_const
      (KT3_memSobolevLoc_mono hGS hV') (-c)) ?_
    filter_upwards [hfinV] with x hx
    rw [KT3_toReal_sub hx.1 hx.2, sub_eq_add_neg]
  · have e2 : ∫ x in (Q : Set (Fin n → ℝ)),
        dot (b x (G x)) (fun i => fderiv ℝ φ x (Pi.single i 1)) =
        ∫ x in (V : Set (Fin n → ℝ)),
          dot (b x (G x)) (fun i => fderiv ℝ φ x (Pi.single i 1)) := by
      refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero Q.isOpen.measurableSet hV'
        fun x hx => ?_
      have hx' : x ∉ tsupport (fderiv ℝ φ) := fun h => hx.2 (hφV (tsupport_fderiv_subset ℝ h))
      rw [image_eq_zero_of_notMem_tsupport hx']
      simp [dot]
    rw [← e2, hid φ hφ hφc (hφV.trans hV')]
    exact (KT3_integral_transfer μ φ fun x hx => image_eq_zero_of_notMem_tsupport
      fun h => hx (hφV h)).symm

/-- The transfer of a measure on `↥Q` to an open `V ⊆ Q` has the same mass on subsets of `V`. -/
theorem KT3_map_transfer_apply {n : ℕ} {Q V : TopologicalSpace.Opens (Fin n → ℝ)}
    (μ : Measure Q) {S : Set (Fin n → ℝ)} (hS : MeasurableSet S)
    (hSV : S ⊆ (V : Set (Fin n → ℝ))) :
    (Measure.comap (Subtype.val : V → Fin n → ℝ) (μ.map (Subtype.val : Q → Fin n → ℝ))).map
      Subtype.val S = μ.map Subtype.val S := by
  have hemb : MeasurableEmbedding (Subtype.val : V → Fin n → ℝ) :=
    MeasurableEmbedding.subtypeVal V.isOpen.measurableSet
  rw [Measure.map_apply measurable_subtypeVal hS, hemb.comap_apply,
    Set.image_preimage_eq_of_subset (by rw [Subtype.range_coe]; exact hSV)]

/-- The Wolff potential at `x` and radius `R` only sees the measure on `B(x, R)`. -/
theorem KT3_wolff_transfer {n : ℕ} {Q V : TopologicalSpace.Opens (Fin n → ℝ)} (p : ℝ)
    (hp : 1 < p) (μ : Measure Q) (x : Fin n → ℝ) (R : ℝ)
    (hBV : ∀ y, len (y - x) < R → y ∈ (V : Set (Fin n → ℝ))) :
    PLaplace.wolff p hp ((Measure.comap (Subtype.val : V → Fin n → ℝ)
      (μ.map (Subtype.val : Q → Fin n → ℝ))).map Subtype.val) x R =
      PLaplace.wolff p hp (μ.map Subtype.val) x R := by
  unfold PLaplace.wolff
  refine setLIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
  have hm : MeasurableSet {y : Fin n → ℝ | len (y - x) < t} :=
    (isOpen_lt (PLaplace.continuous_len.comp (continuous_id.sub continuous_const))
      continuous_const).measurableSet
  rw [KT3_map_transfer_apply μ hm fun y hy => hBV y (lt_of_lt_of_le hy ht.2.le)]

end

/-! ### Bounded Borel tests from smooth tests -/

section

open Metric Set Function ContinuousLinearMap
open scoped Convolution Pointwise

open Classical in
/-- The zero extension to `ℝⁿ` of a continuous compactly supported function on an open `O` is
continuous and vanishes off a compact subset of `O`. -/
theorem KT3_zeroExt {n : ℕ} {O : TopologicalSpace.Opens (Fin n → ℝ)} {g : O → ℝ}
    (hg : Continuous g) (hgc : HasCompactSupport g) :
    ∃ K : Set (Fin n → ℝ), IsCompact K ∧ K ⊆ (O : Set (Fin n → ℝ)) ∧
      Continuous (fun y => if h : y ∈ (O : Set (Fin n → ℝ)) then g ⟨y, h⟩ else 0) ∧
      ∀ y, y ∉ K → (if h : y ∈ (O : Set (Fin n → ℝ)) then g ⟨y, h⟩ else 0) = 0 := by
  classical
  set K₀ : Set (Fin n → ℝ) := Subtype.val '' tsupport g with hK₀_def
  have hK₀ : IsCompact K₀ := hgc.isCompact.image continuous_subtypeVal
  have hK₀O : K₀ ⊆ (O : Set (Fin n → ℝ)) := by
    rintro _ ⟨x, -, rfl⟩
    exact x.property
  set ge : (Fin n → ℝ) → ℝ := fun y => if h : y ∈ (O : Set (Fin n → ℝ)) then g ⟨y, h⟩ else 0
  have hgf : ∀ x : O, ge x = g x := fun x => dite_eq_left x.property
  have hgK : ∀ y, y ∉ K₀ → ge y = 0 := by
    intro y hy
    simp only [ge]
    split_ifs with h
    · exact image_eq_zero_of_notMem_tsupport fun h' => hy ⟨_, h', rfl⟩
    · rfl
  refine ⟨K₀, hK₀, hK₀O, ?_, hgK⟩
  rw [continuous_iff_continuousAt]
  intro y
  by_cases hy : y ∈ (O : Set (Fin n → ℝ))
  · have hon : ContinuousOn ge (O : Set (Fin n → ℝ)) := by
      rw [continuousOn_iff_continuous_domRestrict]
      have : (O : Set (Fin n → ℝ)).domRestrict ge = fun x => g x := funext hgf
      rw [this]
      exact hg
    exact hon.continuousAt (O.isOpen.mem_nhds hy)
  · have hyK : y ∈ K₀ᶜ := fun h => hy (hK₀O h)
    have : ge =ᶠ[𝓝 y] fun _ => 0 := by
      filter_upwards [hK₀.isClosed.isOpen_compl.mem_nhds hyK] with z hz using hgK z hz
    exact continuousAt_const.congr this.symm

/-- Clamping to `[-B, B]` moves a point of `[-B, B]` closer. -/
theorem KT3_abs_clamp_sub_le {a b B : ℝ} (ha : |a| ≤ B) :
    |a - max (-B) (min B b)| ≤ |a - b| := by
  have h := abs_le.1 ha
  rcases le_total b B with h1 | h1
  · rw [min_eq_right h1]
    rcases le_total (-B) b with h2 | h2
    · rw [max_eq_right h2]
    · rw [max_eq_left h2, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      linarith
  · rw [min_eq_left h1, max_eq_right (by linarith), abs_of_nonpos (by linarith),
      abs_of_nonpos (by linarith)]
    linarith

/-- Total variation from smooth tests: if `|∫ ψ q dσ - ∫ ψ dμ| ≤ c` for every smooth `ψ` with
compact support in an open `O ⋐ Q` and `|ψ| ≤ 1`, where `0 ≤ q ≤ 1` is Borel, then
`|∫ F q dσ - ∫ F dμ| ≤ B c` for every Borel `F` with `|F| ≤ B` vanishing off `O` (approximation in
`L¹(σ + μ)` on `O` by continuous compactly supported functions, clamping, mollification). -/
theorem KT3_abs_sub_le_of_smooth {n : ℕ} {Q O : TopologicalSpace.Opens (Fin n → ℝ)}
    (hOc : IsCompact (closure (O : Set (Fin n → ℝ))))
    (hOQ : closure (O : Set (Fin n → ℝ)) ⊆ (Q : Set (Fin n → ℝ)))
    (σ μ : Measure Q) [IsLocallyFiniteMeasure σ] [IsLocallyFiniteMeasure μ]
    {q : (Fin n → ℝ) → ℝ} (hq : Measurable fun y : O => q y) (hq0 : ∀ x, 0 ≤ q x)
    (hq1 : ∀ x, q x ≤ 1)
    {c : ℝ} (hc : ∀ ψ : (Fin n → ℝ) → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ (O : Set (Fin n → ℝ)) → (∀ x, |ψ x| ≤ 1) →
      |(∫ y : Q, ψ y * q y ∂σ) - ∫ y : Q, ψ y ∂μ| ≤ c)
    {F : (Fin n → ℝ) → ℝ} (hF : Measurable F) {B : ℝ} (hFB : ∀ x, |F x| ≤ B)
    (hFO : ∀ x, x ∉ (O : Set (Fin n → ℝ)) → F x = 0) :
    |(∫ y : Q, F y * q y ∂σ) - ∫ y : Q, F y ∂μ| ≤ B * c := by
  classical
  have hc0 : 0 ≤ c := by
    have h0 := hc (fun _ => 0) contDiff_const (by simp [HasCompactSupport, tsupport])
      (by simp [tsupport]) (by simp)
    simpa using h0
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hFB 0)
  -- the scaled hypothesis
  have hcs : ∀ ψ : (Fin n → ℝ) → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ (O : Set (Fin n → ℝ)) → ∀ t : ℝ, 0 < t → (∀ x, |ψ x| ≤ t) →
      |(∫ y : Q, ψ y * q y ∂σ) - ∫ y : Q, ψ y ∂μ| ≤ t * c := by
    intro ψ hψ hψc hψO t ht hψt
    have h := hc (fun x => t⁻¹ * ψ x) (contDiff_const.mul hψ) hψc.mul_left
      (tsupport_mul_subset_right.trans hψO) (fun x => by
        rw [abs_mul, abs_inv, abs_of_pos ht]
        exact (inv_mul_le_iff₀ ht).2 (by rw [mul_one]; exact hψt x))
    have e1 : ∫ y : Q, (t⁻¹ * ψ y) * q y ∂σ = t⁻¹ * ∫ y : Q, ψ y * q y ∂σ := by
      rw [← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall fun y => by ring)
    have e2 : ∫ y : Q, t⁻¹ * ψ y ∂μ = t⁻¹ * ∫ y : Q, ψ y ∂μ := integral_const_mul _ _
    rw [e1, e2, ← mul_sub, abs_mul, abs_inv, abs_of_pos ht] at h
    calc |(∫ y : Q, ψ y * q y ∂σ) - ∫ y : Q, ψ y ∂μ|
        = t * (t⁻¹ * |(∫ y : Q, ψ y * q y ∂σ) - ∫ y : Q, ψ y ∂μ|) := by field_simp
      _ ≤ t * c := mul_le_mul_of_nonneg_left h ht.le
  -- the transfers to `O`
  set σO : Measure O :=
    Measure.comap (Subtype.val : O → Fin n → ℝ) (σ.map (Subtype.val : Q → Fin n → ℝ)) with hσO
  set μO : Measure O :=
    Measure.comap (Subtype.val : O → Fin n → ℝ) (μ.map (Subtype.val : Q → Fin n → ℝ)) with hμO
  have : IsFiniteMeasure σO := KT3_isFiniteMeasure_transfer σ hOc hOQ
  have : IsFiniteMeasure μO := KT3_isFiniteMeasure_transfer μ hOc hOQ
  have : LocallyCompactSpace O := O.isOpen.locallyCompactSpace
  have hTσ : ∀ f : (Fin n → ℝ) → ℝ, (∀ x, x ∉ (O : Set (Fin n → ℝ)) → f x = 0) →
      ∫ y : Q, f y ∂σ = ∫ y : O, f y ∂σO := fun f hf => (KT3_integral_transfer σ f hf).symm
  have hTμ : ∀ f : (Fin n → ℝ) → ℝ, (∀ x, x ∉ (O : Set (Fin n → ℝ)) → f x = 0) →
      ∫ y : Q, f y ∂μ = ∫ y : O, f y ∂μO := fun f hf => (KT3_integral_transfer μ f hf).symm
  have hint : ∀ (m : Measure O) [IsFiniteMeasure m] (f : O → ℝ), Measurable f →
      ∀ C : ℝ, (∀ y, |f y| ≤ C) → Integrable f m := fun m _ f hf C hC =>
    Integrable.of_bound hf.aestronglyMeasurable C
      (Eventually.of_forall fun y => by rw [Real.norm_eq_abs]; exact hC y)
  have hFm : Measurable fun y : O => F y := hF.comp measurable_subtypeVal
  have hqm : Measurable fun y : O => q y := hq
  have hqa : ∀ x, |q x| ≤ 1 := fun x => abs_le.2 ⟨by linarith [hq0 x], hq1 x⟩
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set C₀ : ℝ := 1 + σO.real Set.univ + μO.real Set.univ + c with hC₀
  have hC₀0 : 0 < C₀ := by positivity
  set δ : ℝ := ε / C₀ with hδ_def
  have hδ : 0 < δ := div_pos hε hC₀0
  -- an `L¹(σO + μO)` approximation by a continuous compactly supported function
  obtain ⟨g, hgc, hgint, hgcont, hgI⟩ :=
    (hint (σO + μO) (fun y : O => F y) hFm B fun y => hFB
        y).exists_hasCompactSupport_integral_sub_le
      hδ
  set g' : O → ℝ := fun y => max (-B) (min B (g y)) with hg'
  have hg'c : Continuous g' := continuous_const.max (continuous_const.min hgcont)
  have hg'cs : HasCompactSupport g' :=
    hgc.comp_left (g := fun t => max (-B) (min B t)) (by
      rw [min_eq_right hB0, max_eq_right (by linarith)])
  have hFg' : ∀ y : O, |F y - g' y| ≤ ‖F y - g y‖ := fun y => by
    rw [Real.norm_eq_abs]
    exact KT3_abs_clamp_sub_le (hFB y)
  obtain ⟨K, hK, hKO, hgec, hge0⟩ := KT3_zeroExt hg'c hg'cs
  set ge : (Fin n → ℝ) → ℝ := fun y => if h : y ∈ (O : Set (Fin n → ℝ)) then g' ⟨y, h⟩ else 0
    with hge
  have hgeO : ∀ y : O, ge y = g' y := fun y => dite_eq_left y.property
  obtain ⟨φ, hφ, hφc, hφO, hφg⟩ := PLaplace.M1_exists_smooth_approx O.isOpen hK hKO hgec hge0 hδ
  have hφB : ∀ x, |φ x| ≤ B + δ := by
    intro x
    have h1 : |ge x| ≤ B := by
      simp only [ge]
      split_ifs with h
      · exact abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
      · simpa using hB0
    have h2 : |φ x - ge x| ≤ δ := by rw [← Real.dist_eq]; exact hφg x
    calc |φ x| = |(φ x - ge x) + ge x| := by ring_nf
      _ ≤ |φ x - ge x| + |ge x| := abs_add_le _ _
      _ ≤ B + δ := by linarith
  have key := hcs φ hφ hφc hφO (B + δ) (by linarith) hφB
  have hφ0 : ∀ x, x ∉ (O : Set (Fin n → ℝ)) → φ x = 0 :=
    fun x hx => image_eq_zero_of_notMem_tsupport fun h => hx (hφO h)
  have hφm : Measurable fun y : O => φ y := hφ.continuous.measurable.comp measurable_subtypeVal
  -- everything on `O`
  rw [hTσ (fun x => F x * q x) (fun x hx => by rw [hFO x hx, zero_mul]),
    hTμ F hFO]
  rw [hTσ (fun x => φ x * q x) (fun x hx => by rw [hφ0 x hx, zero_mul]), hTμ φ hφ0] at key
  have i1 := hint σO (fun y : O => F y * q y) (hFm.mul hqm) B fun y => by
    rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _) (hqa y)).trans (hFB y)
  have i2 := hint σO (fun y : O => φ y * q y) (hφm.mul hqm) (B + δ) fun y => by
    rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _) (hqa y)).trans (hφB y)
  have i3 := hint μO (fun y : O => F y) hFm B fun y => hFB y
  have i4 := hint μO (fun y : O => φ y) hφm (B + δ) fun y => hφB y
  have hsplit : (∫ y : O, F y * q y ∂σO) - ∫ y : O, F y ∂μO =
      ((∫ y : O, (F y - φ y) * q y ∂σO) - ∫ y : O, (F y - φ y) ∂μO) +
        ((∫ y : O, φ y * q y ∂σO) - ∫ y : O, φ y ∂μO) := by
    have e1 : ∫ y : O, (F y - φ y) * q y ∂σO =
        (∫ y : O, F y * q y ∂σO) - ∫ y : O, φ y * q y ∂σO := by
      rw [← integral_sub i1 i2]
      exact integral_congr_ae (Eventually.of_forall fun y => by ring)
    have e2 : ∫ y : O, (F y - φ y) ∂μO = (∫ y : O, F y ∂μO) - ∫ y : O, φ y ∂μO :=
      integral_sub i3 i4
    rw [e1, e2]
    ring
  -- the pointwise error
  have hpt : ∀ y : O, |F y - φ y| ≤ ‖F y - g y‖ + δ := by
    intro y
    have h2 : |φ y - ge y| ≤ δ := by rw [← Real.dist_eq]; exact hφg y
    rw [hgeO y] at h2
    calc |F y - φ y| = |(F y - g' y) - (φ y - g' y)| := by ring_nf
      _ ≤ |F y - g' y| + |φ y - g' y| := abs_sub _ _
      _ ≤ ‖F y - g y‖ + δ := add_le_add (hFg' y) h2
  have hgi : Integrable (fun y : O => ‖F y - g y‖) (σO + μO) :=
    ((hint (σO + μO) (fun y : O => F y) hFm B fun y => hFB y).sub hgI).norm
  have hgiσ : Integrable (fun y : O => ‖F y - g y‖) σO :=
    hgi.mono_measure (Measure.le_add_right le_rfl)
  have hgiμ : Integrable (fun y : O => ‖F y - g y‖) μO :=
    hgi.mono_measure (Measure.le_add_left le_rfl)
  have hE1 : |∫ y : O, (F y - φ y) * q y ∂σO| ≤
      (∫ y : O, ‖F y - g y‖ ∂σO) + δ * σO.real Set.univ := by
    have hle : ∫ y : O, |(F y - φ y) * q y| ∂σO ≤ ∫ y : O, (‖F y - g y‖ + δ) ∂σO :=
      integral_mono_of_nonneg (Eventually.of_forall fun y => abs_nonneg _)
        (hgiσ.add (integrable_const δ)) (Eventually.of_forall fun y => by
          change |(F y - φ y) * q y| ≤ ‖F y - g y‖ + δ
          rw [abs_mul]
          exact (mul_le_of_le_one_right (abs_nonneg _) (hqa y)).trans (hpt y))
    rw [integral_add hgiσ (integrable_const δ), integral_const, smul_eq_mul, mul_comm] at hle
    exact abs_integral_le_integral_abs.trans hle
  have hE2 : |∫ y : O, (F y - φ y) ∂μO| ≤
      (∫ y : O, ‖F y - g y‖ ∂μO) + δ * μO.real Set.univ := by
    have hle : ∫ y : O, |F y - φ y| ∂μO ≤ ∫ y : O, (‖F y - g y‖ + δ) ∂μO :=
      integral_mono_of_nonneg (Eventually.of_forall fun y => abs_nonneg _)
        (hgiμ.add (integrable_const δ)) (Eventually.of_forall fun y => hpt y)
    rw [integral_add hgiμ (integrable_const δ), integral_const, smul_eq_mul, mul_comm] at hle
    exact abs_integral_le_integral_abs.trans hle
  have hsum : (∫ y : O, ‖F y - g y‖ ∂σO) + ∫ y : O, ‖F y - g y‖ ∂μO ≤ δ := by
    rw [← integral_add_measure hgiσ hgiμ]
    exact hgint
  rw [hsplit]
  calc |((∫ y : O, (F y - φ y) * q y ∂σO) - ∫ y : O, (F y - φ y) ∂μO) +
        ((∫ y : O, φ y * q y ∂σO) - ∫ y : O, φ y ∂μO)|
      ≤ |∫ y : O, (F y - φ y) * q y ∂σO| + |∫ y : O, (F y - φ y) ∂μO| + (B + δ) * c := by
        refine (abs_add_le _ _).trans (add_le_add (abs_sub _ _) key)
    _ ≤ δ + δ * σO.real Set.univ + δ * μO.real Set.univ + (B + δ) * c := by linarith
    _ = B * c + δ * C₀ := by rw [hC₀]; ring
    _ = B * c + ε := by rw [hδ_def, div_mul_cancel₀ _ hC₀0.ne']

end

end PLaplace.Testing
