/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Library.Testing.LocalTesting.Identity.RieszCapMeasures
public import LeanPool.SolaUnique.Library.Testing.LocalTesting.Identity.LocalizedTests

/-!
# Linear energy and residual mass for caps

Local testing bounds the linear energy of the caps. Height cutoffs control
the residual mass and identify the flux on patches.
-/

public section

open MeasureTheory Filter Topology
open scoped ContDiff NNReal

namespace PLaplace.Testing

/-! ### Linear energy of the caps -/

/-- `b(x, 0) = 0` for a.e. `x ∈ Q` (growth at zero). -/
theorem KT3_b_zero {n : ℕ} {Q : TopologicalSpace.Opens (Fin n → ℝ)} {p ν Λ : ℝ}
    {b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)} (hp : 1 < p)
    (hb : Positive.StructureOn Q p ν Λ b) :
    ∀ᵐ x ∂(volume.restrict (Q : Set (Fin n → ℝ))), b x 0 = 0 := by
  filter_upwards [hb.2.2] with x hx
  have h := (hx 0).2
  have h0 : len (0 : Fin n → ℝ) = 0 := by simp [len, dot]
  rw [h0, Real.zero_rpow (by linarith), mul_zero] at h
  exact norm_le_zero_iff.1 ((PLaplace.norm_le_len _).trans h)

/-- `len (b x ξ_s) ≤ len (b x ξ)` for the cut field `ξ_s ∈ {ξ, 0}`, a.e. -/
theorem KT3_len_cut_le {n : ℕ} {Q : TopologicalSpace.Opens (Fin n → ℝ)} {p ν Λ : ℝ}
    {b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)} (hp : 1 < p)
    (hb : Positive.StructureOn Q p ν Λ b) (P : (Fin n → ℝ) → Prop) [DecidablePred P]
    (G : (Fin n → ℝ) → (Fin n → ℝ)) :
    ∀ᵐ x ∂(volume.restrict (Q : Set (Fin n → ℝ))),
      len (b x (if P x then G x else 0)) ≤ len (b x (G x)) := by
  filter_upwards [KT3_b_zero hp hb] with x hx
  by_cases hP : P x
  · simp only [hP, ↓reduceIte, le_refl]
  · simp only [hP, ↓reduceIte, hx]
    rw [show len (0 : Fin n → ℝ) = 0 by simp [len, dot]]
    exact PLaplace.len_nonneg _

/-- `len (b(x, G)) · |Dη|` is integrable on `Q` for an `L¹_loc` flux and a smooth `η` with compact
support in `Q`. -/
theorem KT3_integrable_len_flux {n : ℕ} {Q : TopologicalSpace.Opens (Fin n → ℝ)}
    {A : (Fin n → ℝ) → (Fin n → ℝ)} (hA : MemLpLoc Q 1 le_rfl A) {η : (Fin n → ℝ) → ℝ}
    (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
    (hηQ : tsupport η ⊆ (Q : Set (Fin n → ℝ))) :
    Integrable (fun x => len (A x) * len (fun i => fderiv ℝ η x (Pi.single i 1)))
      (volume.restrict (Q : Set (Fin n → ℝ))) := by
  obtain ⟨V, hLV, hVc, hVQ⟩ := PLaplace.exists_open_between_compact_and_open (Q := Q) hηc hηQ
  have hDηc : Continuous (fun x i => fderiv ℝ η x (Pi.single i 1) : (Fin n → ℝ) → Fin n → ℝ) :=
    continuous_pi fun i => (hη.continuous_fderiv (by simp)).clm_apply continuous_const
  have hDηs : HasCompactSupport
      (fun x i => fderiv ℝ η x (Pi.single i 1) : (Fin n → ℝ) → Fin n → ℝ) :=
    (hηc.fderiv ℝ).comp_left (g := fun L : (Fin n → ℝ) →L[ℝ] ℝ => fun i => L (Pi.single i 1))
      (by funext i; simp)
  obtain ⟨CL, hCL⟩ := (PLaplace.continuous_len.comp hDηc).bounded_above_of_compact_support
    (hDηs.comp_left (g := len) (by simp [len, dot]))
  have hCLB : ∀ x, len (fun i => fderiv ℝ η x (Pi.single i 1)) ≤ CL := fun x =>
    (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hCL x)
  have : IsFiniteMeasure (volume.restrict (V : Set (Fin n → ℝ))) :=
    isFiniteMeasure_restrict.2 ((measure_mono subset_closure).trans_lt hVc.measure_lt_top).ne
  have hL1 : Integrable (fun x => len (A x)) (volume.restrict (V : Set (Fin n → ℝ))) := by
    have h := PLaplace.memLp_len (hA V hVc hVQ)
    rw [ENNReal.ofReal_one] at h
    exact h.integrable le_rfl
  have hIV : IntegrableOn (fun x => len (A x) * len (fun i => fderiv ℝ η x (Pi.single i 1)))
      (V : Set (Fin n → ℝ)) := by
    refine (hL1.mul_const CL).mono'
      (hL1.aestronglyMeasurable.mul (PLaplace.continuous_len.comp hDηc).aestronglyMeasurable)
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (PLaplace.len_nonneg _) (PLaplace.len_nonneg
        _))]
    exact mul_le_mul_of_nonneg_left (hCLB x) (PLaplace.len_nonneg _)
  refine hIV.of_forall_sdiff_eq_zero Q.isOpen.measurableSet fun x hx => ?_
  have hx' : x ∉ tsupport (fderiv ℝ η) := fun h => hx.2 (hLV (tsupport_fderiv_subset ℝ h))
  rw [image_eq_zero_of_notMem_tsupport hx']
  simp [len, dot]

/-- Linear energy of the caps: for a nonnegative smooth `η` with compact support in `Q`, a level
`s > 0` and `m < s` below `u` on the support of `η`,
`ν ∫ η |G_s|^p ≤ (s - m) ∫ |b(x, G)| |Dη|` with `G_s = 1_{u<s} G` (finite-energy testing of the
cap measure at the level `s` with the profile `t ↦ s - max(min(t, s), m)`). -/
theorem KT3_linear_energy {n : ℕ} (Q : TopologicalSpace.Opens (Fin n → ℝ))
    (p ν Λ : ℝ) [Fact (1 ≤ p)] (b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (u : (Fin n → ℝ) → EReal) (G : (Fin n → ℝ) → (Fin n → ℝ)) (μ : Measure Q)
    (hp : 2 < p) (hpn : p < (n : ℝ)) (hν : 0 < ν) (hΛ : 0 < Λ)
    (hb : Positive.StructureOn Q p ν Λ b)
    (hm : ∀ᵐ x ∂(volume.restrict (Q : Set (Fin n → ℝ))), ∀ ξ η : Fin n → ℝ, ξ ≠ η →
      0 < dot (b x ξ - b x η) (ξ - η))
    (hu : Positive.IsSuperharmonic Q p b u)
    (hμ : Positive.IsRieszMeasure Q b u μ ∧
      MemSobolevLoc Q 1 le_rfl (fun x => (u x).toReal) G)
    {η : (Fin n → ℝ) → ℝ} (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
    (hηQ : tsupport η ⊆ (Q : Set (Fin n → ℝ))) (hη0 : ∀ x, 0 ≤ η x) {s m : ℝ} (hs : 0 < s)
    (hms : m < s) (hum : ∀ x ∈ tsupport η, (m : EReal) < u x) :
    ν * ∫ x in (Q : Set (Fin n → ℝ)), η x * len (if u x < (s : EReal) then G x else 0) ^ p ≤
      (s - m) * ∫ x in (Q : Set (Fin n → ℝ)),
        len (b x (G x)) * len (fun i => fderiv ℝ η x (Pi.single i 1)) := by
  have hp1 : 1 < p := by linarith
  have hn : 0 < n := by
    have : (0 : ℝ) < n := by linarith
    exact_mod_cast this
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hs1 : (1 : ℝ) < (n : ℝ) * (p - 1) / ((n : ℝ) - 1) := by
    rw [lt_div_iff₀ hn1]
    nlinarith
  obtain ⟨G₃, hG₃s, hG₃cap, -, -⟩ := Positive.exists_weakGradient_upperCaps (Q := Q)
    ⟨hp, hpn⟩ ⟨hν, le_max_left ν Λ⟩ (PLaplace.structureOn_mono_growth hb (le_max_right ν Λ)) hm hu
  have hGG₃ : G =ᵐ[volume.restrict (Q : Set (Fin n → ℝ))] G₃ :=
    PLaplace.weakGradient_ae_eq_of_memLpLoc hμ.2 (hG₃s 1 le_rfl hs1)
  set Gs : (Fin n → ℝ) → (Fin n → ℝ) := fun x => if u x < (s : EReal) then G x else 0 with hGs
  have hcap : MemSobolevLoc Q p hp1.le (fun x => (min (u x) (s : EReal)).toReal) Gs :=
    KT3_memSobolevLoc_congr (hG₃cap s) (by
      filter_upwards [hGG₃] with x hx
      rw [hGs]
      simp only [hx])
  obtain ⟨σ, hσlf, hσ⟩ := KT3_exists_capMeasure hp hpn hν hΛ hb hm hu hμ.2 s
  have : IsLocallyFiniteMeasure σ := hσlf
  obtain ⟨z, -, hzae, -, hzqc, hzqe⟩ :=
    (truncationRep_of_superharmonic Q p ν Λ b u hp hpn hν hΛ hb hm hu).1.2.2.2 s hs
  have hzw : QuasiEverywhereOn p (Q : Set (Fin n → ℝ))
      (fun x => z x = (min (u x) (s : EReal)).toReal) := by
    have hle : capacity p {x | x ∈ (Q : Set (Fin n → ℝ)) ∧
          ¬ z x = (min (u x) (s : EReal)).toReal} ≤
        capacity p {x | x ∈ (Q : Set (Fin n → ℝ)) ∧ ¬ min (u x) (s : EReal) = (z x : EReal)} :=
      Capacity.wholeCap_mono hp1 (by
        rintro x ⟨hxQ, hx⟩
        refine ⟨hxQ, fun he => hx ?_⟩
        rw [he, EReal.toReal_coe])
    have h0 : capacity p {x | x ∈ (Q : Set (Fin n → ℝ)) ∧
        ¬ min (u x) (s : EReal) = (z x : EReal)} = 0 := hzqe
    exact le_antisymm (hle.trans h0.le) bot_le
  -- the profile `g(t) = s - max(min(t, s), m)`
  set g : ℝ → ℝ := fun t => s - max (min t s) m with hg_def
  have hgL : LipschitzWith 1 g := by
    have h1 : LipschitzWith 1 (fun t : ℝ => max (min t s) m) :=
      (LipschitzWith.id.min_const s).max_const m
    exact LipschitzWith.of_dist_le_mul fun x y => by
      rw [hg_def, dist_sub_left]
      exact h1.dist_le_mul x y
  have hg0 : ∀ t, 0 ≤ g t := fun t => by
    simp only [hg_def]
    linarith [max_le (min_le_right t s) hms.le]
  have hgB : ∀ t, |g t| ≤ s - m := fun t => by
    rw [abs_of_nonneg (hg0 t)]
    simp only [hg_def]
    linarith [le_max_right (min t s) m]
  have key := KT3_finite_energy_test hn hp1 hb hΛ.le hcap hzae hzqc σ hσ hη hηc hηQ hgL hgB hzw
  -- the derivative term is `-∫ η b(x, G_s) · G_s`
  have hderiv : ∀ x, deriv g ((min (u x) (s : EReal)).toReal) * η x *
      dot (b x (Gs x)) (Gs x) = -(η x * dot (b x (Gs x)) (Gs x)) := by
    intro x
    by_cases hηx : η x = 0
    · rw [hηx]; ring
    have hxs : x ∈ tsupport η := subset_tsupport _ hηx
    by_cases hlt : u x < (s : EReal)
    · have hmu := hum x hxs
      have hbot : u x ≠ ⊥ := ne_bot_of_gt hmu
      have htop : u x ≠ ⊤ := ne_top_of_lt hlt
      have hv : (min (u x) (s : EReal)).toReal = (u x).toReal := by rw [min_eq_left hlt.le]
      have h1 : m < (u x).toReal := by
        rw [← EReal.coe_lt_coe_iff, EReal.coe_toReal htop hbot]; exact hmu
      have h2 : (u x).toReal < s := by
        rw [← EReal.coe_lt_coe_iff, EReal.coe_toReal htop hbot]; exact hlt
      have hd : deriv g (u x).toReal = -1 := by
        have e : g =ᶠ[𝓝 (u x).toReal] fun t => s - t := by
          filter_upwards [Ioo_mem_nhds h1 h2] with t ht
          simp only [hg_def, min_eq_left ht.2.le, max_eq_left ht.1.le]
        rw [e.deriv_eq]
        simp
      rw [hv, hd]
      ring
    · have hG0 : Gs x = 0 := by simp only [hGs, hlt, ↓reduceIte]
      rw [hG0]
      simp [dot]
  have eD : ∫ x in (Q : Set (Fin n → ℝ)), deriv g ((min (u x) (s : EReal)).toReal) * η x *
      dot (b x (Gs x)) (Gs x) = -∫ x in (Q : Set (Fin n → ℝ)), η x * dot (b x (Gs x)) (Gs x) := by
    rw [← integral_neg]
    exact integral_congr_ae (Eventually.of_forall hderiv)
  -- the right side is nonnegative
  have hR : 0 ≤ ∫ y : Q, g ((min (u y) (s : EReal)).toReal) * η y ∂σ :=
    integral_nonneg fun y => mul_nonneg (hg0 _) (hη0 _)
  -- the flux term
  obtain ⟨⟨-, -, -, G', hG'S, hG'F, -⟩, hGS⟩ := hμ
  have hGG' : G =ᵐ[volume.restrict (Q : Set (Fin n → ℝ))] G' :=
      PLaplace.weakGradient_ae_eq_of_memLpLoc hGS hG'S
  have hAloc : MemLpLoc Q 1 le_rfl (fun x => b x (G x)) := fun V hVc hVQ =>
    (hG'F V hVc hVQ).ae_eq (ae_restrict_of_ae_restrict_of_subset (subset_closure.trans hVQ) (by
      filter_upwards [hGG'] with x hx
      rw [hx]))
  have hZ := KT3_integrable_len_flux hAloc hη hηc hηQ
  have hY : ∫ x in (Q : Set (Fin n → ℝ)), g ((min (u x) (s : EReal)).toReal) *
      dot (b x (Gs x)) (fun i => fderiv ℝ η x (Pi.single i 1)) ≤
      (s - m) * ∫ x in (Q : Set (Fin n → ℝ)),
        len (b x (G x)) * len (fun i => fderiv ℝ η x (Pi.single i 1)) := by
    rw [← integral_const_mul]
    refine (le_abs_self _).trans (abs_integral_le_integral_abs.trans
      (integral_mono_of_nonneg (Eventually.of_forall fun x => abs_nonneg _) (hZ.const_mul _) ?_))
    filter_upwards [KT3_len_cut_le hp1 hb (fun x => u x < (s : EReal)) G] with x hx
    rw [abs_mul]
    refine mul_le_mul (hgB _) ((KT3_abs_dot_le_len _ _).trans
      (mul_le_mul_of_nonneg_right hx (PLaplace.len_nonneg _))) (abs_nonneg _) (by linarith)
  -- the energy term
  have hX : ν * ∫ x in (Q : Set (Fin n → ℝ)), η x * len (Gs x) ^ p ≤
      ∫ x in (Q : Set (Fin n → ℝ)), η x * dot (b x (Gs x)) (Gs x) := by
    rw [← integral_const_mul]
    by_cases hint : Integrable (fun x => η x * dot (b x (Gs x)) (Gs x))
      (volume.restrict (Q : Set (Fin n → ℝ)))
    · refine integral_mono_of_nonneg (Eventually.of_forall fun x => mul_nonneg hν.le
        (mul_nonneg (hη0 x) (Real.rpow_nonneg (PLaplace.len_nonneg _) _))) hint ?_
      filter_upwards [hb.2.2] with x hx
      rw [← mul_assoc, mul_comm ν, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hx (Gs x)).1 (hη0 x)
    · -- the energy integrand is integrable: `|b(x, G_s) · G_s| ≤ Λ |G_s|^p`
      exfalso
      refine hint ?_
      obtain ⟨V, hLV, hVc, hVQ⟩ := PLaplace.exists_open_between_compact_and_open (Q := Q) hηc hηQ
      have hVQ' : (V : Set (Fin n → ℝ)) ⊆ (Q : Set (Fin n → ℝ)) := subset_closure.trans hVQ
      obtain ⟨Cη, hCη⟩ := hη.continuous.bounded_above_of_compact_support hηc
      have hGsV : MemLp Gs (ENNReal.ofReal p) (volume.restrict (V : Set (Fin n → ℝ))) :=
        hcap.2.1 V hVc hVQ
      have hlen : Integrable (fun x => len (Gs x) ^ p) (volume.restrict (V : Set (Fin n → ℝ))) := by
        have h := (PLaplace.memLp_len hGsV).integrable_norm_rpow
          (by rw [Ne, ENNReal.ofReal_eq_zero, not_le]; linarith) ENNReal.ofReal_ne_top
        rw [ENNReal.toReal_ofReal (by linarith)] at h
        refine h.congr (Eventually.of_forall fun x => ?_)
        change ‖len (Gs x)‖ ^ p = len (Gs x) ^ p
        rw [Real.norm_of_nonneg (PLaplace.len_nonneg _)]
      have hbV := PLaplace.structureOn_mono hb hVQ'
      have hIV : IntegrableOn (fun x => η x * dot (b x (Gs x)) (Gs x)) (V : Set (Fin n → ℝ)) := by
        refine ((hlen.const_mul Λ).const_mul Cη).mono'
          (hη.continuous.aestronglyMeasurable.mul
            (KT3_aesm_dot (PLaplace.aestronglyMeasurable_flux hbV.2.1 hGsV.aestronglyMeasurable)
              hGsV.aestronglyMeasurable)) ?_
        filter_upwards [hbV.2.2] with x hx
        rw [Real.norm_eq_abs, abs_mul]
        refine mul_le_mul (by simpa [Real.norm_eq_abs] using hCη x) ?_ (abs_nonneg _)
          ((norm_nonneg _).trans (hCη x))
        calc |dot (b x (Gs x)) (Gs x)| ≤ len (b x (Gs x)) * len (Gs x) := KT3_abs_dot_le_len _ _
          _ ≤ Λ * len (Gs x) ^ (p - 1) * len (Gs x) :=
            mul_le_mul_of_nonneg_right (hx (Gs x)).2 (PLaplace.len_nonneg _)
          _ = Λ * len (Gs x) ^ p := by
            rw [mul_assoc, KT3_rpow_sub_one_mul (PLaplace.len_nonneg _) (by linarith)]
      refine hIV.of_forall_sdiff_eq_zero Q.isOpen.measurableSet fun x hx => ?_
      rw [image_eq_zero_of_notMem_tsupport (fun h' => hx.2 (hLV h')), zero_mul]
  rw [eD] at key
  linarith

/-- `η |H|^p` is integrable on `Q` for `H ∈ Lᵖ_loc(Q)` and a smooth `η` with compact support in
`Q`. -/
theorem KT3_integrable_eta_lenp {n : ℕ} {Q : TopologicalSpace.Opens (Fin n → ℝ)} {p : ℝ}
    (hp : 1 < p) {H : (Fin n → ℝ) → (Fin n → ℝ)} (hH : MemLpLoc Q p hp.le H)
    {η : (Fin n → ℝ) → ℝ} (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
    (hηQ : tsupport η ⊆ (Q : Set (Fin n → ℝ))) :
    Integrable (fun x => η x * len (H x) ^ p) (volume.restrict (Q : Set (Fin n → ℝ))) := by
  obtain ⟨V, hLV, hVc, hVQ⟩ := PLaplace.exists_open_between_compact_and_open (Q := Q) hηc hηQ
  obtain ⟨Cη, hCη⟩ := hη.continuous.bounded_above_of_compact_support hηc
  have hHV := hH V hVc hVQ
  have hlen : Integrable (fun x => len (H x) ^ p) (volume.restrict (V : Set (Fin n → ℝ))) := by
    have h := (PLaplace.memLp_len hHV).integrable_norm_rpow
      (by rw [Ne, ENNReal.ofReal_eq_zero, not_le]; linarith) ENNReal.ofReal_ne_top
    rw [ENNReal.toReal_ofReal (by linarith)] at h
    refine h.congr (Eventually.of_forall fun x => ?_)
    change ‖len (H x)‖ ^ p = len (H x) ^ p
    rw [Real.norm_of_nonneg (PLaplace.len_nonneg _)]
  have hIV : IntegrableOn (fun x => η x * len (H x) ^ p) (V : Set (Fin n → ℝ)) := by
    refine (hlen.const_mul Cη).mono' (hη.continuous.aestronglyMeasurable.mul
      hlen.aestronglyMeasurable) (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (PLaplace.len_nonneg _) _)]
    exact mul_le_mul_of_nonneg_right (by simpa [Real.norm_eq_abs] using hCη x)
      (Real.rpow_nonneg (PLaplace.len_nonneg _) _)
  refine hIV.of_forall_sdiff_eq_zero Q.isOpen.measurableSet fun x hx => ?_
  rw [image_eq_zero_of_notMem_tsupport (fun h' => hx.2 (hLV h')), zero_mul]

/-! ### The height cutoff of the witness -/

/-- The cutoff profile `t ↦ min 1 (max 0 ((4 t - 5 λ) / (2 λ)))`: zero below `5λ/4`, one above
`7λ/4`, with slope `2/λ` in between. -/
noncomputable def kt3Cut (lam t : ℝ) : ℝ := min 1 (max 0 ((4 * t - 5 * lam) / (2 * lam)))

theorem KT3_cut_nonneg (lam t : ℝ) : 0 ≤ kt3Cut lam t :=
  le_min zero_le_one (le_max_left _ _)

theorem KT3_cut_le_one (lam t : ℝ) : kt3Cut lam t ≤ 1 := min_le_left _ _

theorem KT3_cut_eq_zero {lam t : ℝ} (hlam : 0 < lam) (ht : t ≤ 5 * lam / 4) :
    kt3Cut lam t = 0 := by
  unfold kt3Cut
  rw [max_eq_left (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)),
    min_eq_right zero_le_one]

theorem KT3_cut_eq_one {lam t : ℝ} (hlam : 0 < lam) (ht : 7 * lam / 4 ≤ t) :
    kt3Cut lam t = 1 := by
  unfold kt3Cut
  have h1 : 1 ≤ (4 * t - 5 * lam) / (2 * lam) := by
    rw [le_div_iff₀ (by linarith)]
    linarith
  rw [max_eq_right (by linarith), min_eq_left h1]

theorem KT3_cut_lipschitz {lam : ℝ} (hlam : 0 < lam) :
    LipschitzWith (Real.toNNReal (2 / lam)) (kt3Cut lam) := by
  have hlin : LipschitzWith (Real.toNNReal (2 / lam)) (fun t : ℝ => (4 * t - 5 * lam) / (2 *
      lam)) :=
    LipschitzWith.of_dist_le_mul fun x y => by
      rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (by positivity)]
      have e : (4 * x - 5 * lam) / (2 * lam) - (4 * y - 5 * lam) / (2 * lam) =
          2 / lam * (x - y) := by field_simp; ring
      rw [e, abs_mul, abs_of_pos (by positivity)]
  have h1 := (hlin.const_max 0).const_min 1
  exact h1

theorem KT3_abs_deriv_cut_le {lam : ℝ} (hlam : 0 < lam) (t : ℝ) :
    |deriv (kt3Cut lam) t| ≤ 2 / lam := by
  have h := norm_deriv_le_of_lipschitz (x₀ := t) (KT3_cut_lipschitz hlam)
  rw [Real.norm_eq_abs, Real.coe_toNNReal _ (by positivity)] at h
  exact h

theorem KT3_deriv_cut_eq_zero {lam t : ℝ} (hlam : 0 < lam)
    (ht : t < 5 * lam / 4 ∨ 7 * lam / 4 < t) : deriv (kt3Cut lam) t = 0 := by
  rcases ht with ht | ht
  · have e : kt3Cut lam =ᶠ[𝓝 t] fun _ => 0 := by
      filter_upwards [Iio_mem_nhds ht] with s hs using KT3_cut_eq_zero hlam (le_of_lt hs)
    rw [e.deriv_eq]
    exact deriv_const t 0
  · have e : kt3Cut lam =ᶠ[𝓝 t] fun _ => 1 := by
      filter_upwards [Ioi_mem_nhds ht] with s hs using KT3_cut_eq_one hlam (le_of_lt hs)
    rw [e.deriv_eq]
    exact deriv_const t 1

/-! ### The residual mass of the cap measures -/

/-- A measure representing a flux on tests in `Q` represents it, after transfer, on tests in an
open `D ⋐ Q`. -/
theorem KT3_represents_transfer {n : ℕ} {Q D : TopologicalSpace.Opens (Fin n → ℝ)}
    (hDQ : (D : Set (Fin n → ℝ)) ⊆ (Q : Set (Fin n → ℝ))) {σ : Measure Q}
    {A : (Fin n → ℝ) → (Fin n → ℝ)}
    (hσ : ∀ ψ : (Fin n → ℝ) → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ (Q : Set (Fin n → ℝ)) →
      ∫ x in (Q : Set (Fin n → ℝ)), dot (A x) (fun i => fderiv ℝ ψ x (Pi.single i 1)) =
        ∫ y : Q, ψ y ∂σ) :
    ∀ ψ : (Fin n → ℝ) → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ (D : Set (Fin n → ℝ)) →
      ∫ x in (D : Set (Fin n → ℝ)), dot (A x) (fun i => fderiv ℝ ψ x (Pi.single i 1)) =
        ∫ y : D, ψ y ∂(Measure.comap (Subtype.val : D → Fin n → ℝ)
          (σ.map (Subtype.val : Q → Fin n → ℝ))) := by
  intro ψ hψ hψc hψD
  have e2 : ∫ x in (Q : Set (Fin n → ℝ)), dot (A x) (fun i => fderiv ℝ ψ x (Pi.single i 1)) =
      ∫ x in (D : Set (Fin n → ℝ)), dot (A x) (fun i => fderiv ℝ ψ x (Pi.single i 1)) := by
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero Q.isOpen.measurableSet hDQ
      fun x hx => ?_
    have hx' : x ∉ tsupport (fderiv ℝ ψ) := fun h => hx.2 (hψD (tsupport_fderiv_subset ℝ h))
    rw [image_eq_zero_of_notMem_tsupport hx']
    simp [dot]
  rw [← e2, hσ ψ hψ hψc (hψD.trans hDQ)]
  exact (KT3_integral_transfer σ ψ fun x hx => image_eq_zero_of_notMem_tsupport
    fun h => hx (hψD h)).symm

/-- The residual mass: for a cap measure `σ` at the level `s`, a cutoff `0 ≤ ψ ≤ 1` in
`W^{1,p}_loc(D)` (`D ⋐ Q`) with a quasi continuous version, and a smooth `0 ≤ ζ ≤ 1` with compact
support in `D` such that `u < ℓ ≤ s` wherever `ζ ≠ 0` and `Dψ ≠ 0`,
`∫ ψ ζ dσ ≤ Λ (∫_D |G_ℓ|^p)^{(p-1)/p} (∫_D |Dψ|^p)^{1/p} + ∫_D ψ |b(x, G)| |Dζ|`
(finite-energy testing on `D`, then Hölder). -/
theorem KT3_residual {n : ℕ} (hn : 0 < n) {Q D : TopologicalSpace.Opens (Fin n → ℝ)}
    {p ν Λ : ℝ} [Fact (1 ≤ p)] (hp : 1 < p) {b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    (hb : Positive.StructureOn Q p ν Λ b) (hΛ : 0 ≤ Λ)
    (hDc : IsCompact (closure (D : Set (Fin n → ℝ))))
    (hDQ : closure (D : Set (Fin n → ℝ)) ⊆ (Q : Set (Fin n → ℝ)))
    {u : (Fin n → ℝ) → EReal} {G : (Fin n → ℝ) → (Fin n → ℝ)}
    (hA : MemLpLoc Q 1 le_rfl (fun x => b x (G x))) {s ℓ : ℝ} (hℓs : ℓ ≤ s)
    (hcap : MemSobolevLoc Q p hp.le (fun x => (min (u x) (s : EReal)).toReal)
      (fun x => if u x < (s : EReal) then G x else 0))
    (hGℓ : MemLp (fun x => if u x < (ℓ : EReal) then G x else 0) (ENNReal.ofReal p)
      (volume.restrict (D : Set (Fin n → ℝ))))
    (σ : Measure Q) [IsLocallyFiniteMeasure σ]
    (hσ : ∀ ψ : (Fin n → ℝ) → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ (Q : Set (Fin n → ℝ)) →
      ∫ x in (Q : Set (Fin n → ℝ)), dot (b x (if u x < (s : EReal) then G x else 0))
        (fun i => fderiv ℝ ψ x (Pi.single i 1)) = ∫ y : Q, ψ y ∂σ)
    {ψ zψ : (Fin n → ℝ) → ℝ} {Hψ : (Fin n → ℝ) → (Fin n → ℝ)}
    (hψ : MemSobolevLoc D p hp.le ψ Hψ)
    (hψm : AEStronglyMeasurable ψ (volume.restrict (D : Set (Fin n → ℝ))))
    (hψ0 : ∀ x, 0 ≤ ψ x) (hψ1 : ∀ x, ψ x ≤ 1)
    (hHψ : MemLp Hψ (ENNReal.ofReal p) (volume.restrict (D : Set (Fin n → ℝ))))
    (hzψ : zψ =ᵐ[volume.restrict (D : Set (Fin n → ℝ))] ψ)
    (hzqc : ∀ D' : TopologicalSpace.Opens (Fin n → ℝ),
      IsCompact (closure (D' : Set (Fin n → ℝ))) →
      closure (D' : Set (Fin n → ℝ)) ⊆ (D : Set (Fin n → ℝ)) →
      IsQuasiContinuousOn p (D' : Set (Fin n → ℝ)) zψ)
    (hzw : QuasiEverywhereOn p (D : Set (Fin n → ℝ)) (fun x => zψ x = ψ x))
    {ζ : (Fin n → ℝ) → ℝ} (hζ : ContDiff ℝ ∞ ζ) (hζc : HasCompactSupport ζ)
    (hζD : tsupport ζ ⊆ (D : Set (Fin n → ℝ))) (hζ0 : ∀ x, 0 ≤ ζ x) (hζ1 : ∀ x, ζ x ≤ 1)
    (hloc : ∀ᵐ x ∂(volume.restrict (D : Set (Fin n → ℝ))), ζ x ≠ 0 → Hψ x ≠ 0 →
      u x < (ℓ : EReal)) :
    ∫ y : Q, ψ y * ζ y ∂σ ≤
      Λ * (∫ x in (D : Set (Fin n → ℝ)), len (if u x < (ℓ : EReal) then G x else 0) ^ p) ^
          ((p - 1) / p) * (∫ x in (D : Set (Fin n → ℝ)), len (Hψ x) ^ p) ^ (1 / p) +
        ∫ x in (D : Set (Fin n → ℝ)), ψ x *
          (len (b x (G x)) * len (fun i => fderiv ℝ ζ x (Pi.single i 1))) := by
  have hD' : (D : Set (Fin n → ℝ)) ⊆ (Q : Set (Fin n → ℝ)) := subset_closure.trans hDQ
  have hbD := PLaplace.structureOn_mono hb hD'
  have := KT3_isFiniteMeasure_transfer σ hDc hDQ
  set σD : Measure D :=
    Measure.comap (Subtype.val : D → Fin n → ℝ) (σ.map (Subtype.val : Q → Fin n → ℝ)) with hσD
  have hrep := KT3_represents_transfer hD' hσ
  have key := KT3_flux_test hn hp hbD hΛ (KT3_memSobolevLoc_mono hcap hD') σD hrep hψ (B := 1)
    (fun x => abs_le.2 ⟨by linarith [hψ0 x], hψ1 x⟩) hzψ hzqc hζ hζc hζD hzw
  rw [show ∫ y : D, ψ y * ζ y ∂σD = ∫ y : Q, ψ y * ζ y ∂σ from KT3_integral_transfer σ
    (fun x => ψ x * ζ x) fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hζD h)), mul_zero]] at key
  rw [← key]
  have : IsFiniteMeasure (volume.restrict (D : Set (Fin n → ℝ))) :=
    isFiniteMeasure_restrict.2 ((measure_mono subset_closure).trans_lt hDc.measure_lt_top).ne
  -- the first term: `|ζ b(x, G_s) · Dψ| ≤ Λ |G_ℓ|^{p-1} |Dψ|`, then Hölder
  set Gℓ : (Fin n → ℝ) → (Fin n → ℝ) := fun x => if u x < (ℓ : EReal) then G x else 0 with hGℓd
  have hpq : (p / (p - 1)).HolderConjugate p := (Real.HolderConjugate.conjExponent hp).symm
  have hf : MemLp (fun x => len (Gℓ x) ^ (p - 1)) (ENNReal.ofReal (p / (p - 1)))
      (volume.restrict (D : Set (Fin n → ℝ))) := by
    have hp1 : 0 < p - 1 := by linarith
    have h := (PLaplace.memLp_len hGℓ).norm_rpow_div (q := ENNReal.ofReal (p - 1))
      (.inr (ENNReal.ofReal_pos.2 (by linarith)).ne') ENNReal.ofReal_ne_top
    rw [ENNReal.toReal_ofReal hp1.le, ← ENNReal.ofReal_div_of_pos hp1] at h
    refine h.congr_norm ?_ ?_
    · exact (PLaplace.continuous_len.comp_aestronglyMeasurable
        hGℓ.aestronglyMeasurable).aemeasurable.pow_const _ |>.aestronglyMeasurable
    · exact Eventually.of_forall fun x => by
        rw [Real.norm_of_nonneg (PLaplace.len_nonneg _), Real.norm_of_nonneg
          (Real.rpow_nonneg (PLaplace.len_nonneg _) _)]
  have hg : MemLp (fun x => len (Hψ x)) (ENNReal.ofReal p)
      (volume.restrict (D : Set (Fin n → ℝ))) := PLaplace.memLp_len hHψ
  have hHold := integral_mul_le_Lp_mul_Lq_of_nonneg hpq
    (Eventually.of_forall fun x => Real.rpow_nonneg (PLaplace.len_nonneg (Gℓ x)) _)
    (Eventually.of_forall fun x => PLaplace.len_nonneg (Hψ x)) hf hg
  have e1 : ∫ x in (D : Set (Fin n → ℝ)), (len (Gℓ x) ^ (p - 1)) ^ (p / (p - 1)) =
      ∫ x in (D : Set (Fin n → ℝ)), len (Gℓ x) ^ p := by
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    change (len (Gℓ x) ^ (p - 1)) ^ (p / (p - 1)) = len (Gℓ x) ^ p
    rw [← Real.rpow_mul (PLaplace.len_nonneg _)]
    congr 1
    field_simp [show p - 1 ≠ 0 by linarith]
  rw [e1, show 1 / (p / (p - 1)) = (p - 1) / p by field_simp] at hHold
  have hT1 : |∫ x in (D : Set (Fin n → ℝ)), ζ x * dot (b x (if u x < (s : EReal) then G x else 0))
      (Hψ x)| ≤ Λ * ((∫ x in (D : Set (Fin n → ℝ)), len (Gℓ x) ^ p) ^ ((p - 1) / p) *
        (∫ x in (D : Set (Fin n → ℝ)), len (Hψ x) ^ p) ^ (1 / p)) := by
    have : (ENNReal.ofReal (p / (p - 1))).HolderConjugate (ENNReal.ofReal p) :=
      hpq.ennrealOfReal
    have hfg : Integrable (fun x => len (Gℓ x) ^ (p - 1) * len (Hψ x))
        (volume.restrict (D : Set (Fin n → ℝ))) := hf.integrable_mul hg
    refine abs_integral_le_integral_abs.trans ?_
    calc ∫ x in (D : Set (Fin n → ℝ)),
          |ζ x * dot (b x (if u x < (s : EReal) then G x else 0)) (Hψ x)|
        ≤ ∫ x in (D : Set (Fin n → ℝ)), Λ * (len (Gℓ x) ^ (p - 1) * len (Hψ x)) := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun x => abs_nonneg _)
            (hfg.const_mul Λ) ?_
          filter_upwards [hloc, hbD.2.2] with x hl hsx
          have hR0 : 0 ≤ Λ * (len (Gℓ x) ^ (p - 1) * len (Hψ x)) :=
            mul_nonneg hΛ (mul_nonneg (Real.rpow_nonneg (PLaplace.len_nonneg _) _)
                (PLaplace.len_nonneg _))
          by_cases hζx : ζ x = 0
          · rw [hζx, zero_mul, abs_zero]; exact hR0
          by_cases hH : Hψ x = 0
          · have h0 : dot (b x (if u x < (s : EReal) then G x else 0)) (Hψ x) = 0 := by
              rw [hH]; simp [dot]
            rw [h0, mul_zero, abs_zero]
            exact hR0
          have hlt := hl hζx hH
          have hGx : (if u x < (s : EReal) then G x else 0) = Gℓ x := by
            have hs' : u x < (s : EReal) := lt_of_lt_of_le hlt (EReal.coe_le_coe_iff.2 hℓs)
            simp only [hGℓd, hlt, hs', ↓reduceIte]
          rw [hGx, abs_mul, abs_of_nonneg (hζ0 x)]
          calc ζ x * |dot (b x (Gℓ x)) (Hψ x)| ≤ 1 * (len (b x (Gℓ x)) * len (Hψ x)) :=
                mul_le_mul (hζ1 x) (KT3_abs_dot_le_len _ _) (abs_nonneg _) zero_le_one
            _ ≤ Λ * (len (Gℓ x) ^ (p - 1) * len (Hψ x)) := by
                rw [one_mul, ← mul_assoc]
                exact mul_le_mul_of_nonneg_right (hsx (Gℓ x)).2 (PLaplace.len_nonneg _)
      _ = Λ * ∫ x in (D : Set (Fin n → ℝ)), len (Gℓ x) ^ (p - 1) * len (Hψ x) :=
          integral_const_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left hHold hΛ
  -- the second term
  have hI := (KT3_integrable_len_flux hA hζ hζc (hζD.trans hD')).mono_measure
    (Measure.restrict_mono hD' le_rfl)
  have hψI : Integrable (fun x => ψ x *
      (len (b x (G x)) * len (fun i => fderiv ℝ ζ x (Pi.single i 1))))
      (volume.restrict (D : Set (Fin n → ℝ))) := by
    refine hI.mono' (hψm.mul hI.aestronglyMeasurable) (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hψ0 x)]
    exact mul_le_of_le_one_left (abs_nonneg _) (hψ1 x) |>.trans
      (le_of_eq (abs_of_nonneg (mul_nonneg (PLaplace.len_nonneg _) (PLaplace.len_nonneg _))))
  have hT2 : |∫ x in (D : Set (Fin n → ℝ)), ψ x *
      dot (b x (if u x < (s : EReal) then G x else 0)) (fun i => fderiv ℝ ζ x (Pi.single i 1))| ≤
      ∫ x in (D : Set (Fin n → ℝ)), ψ x *
        (len (b x (G x)) * len (fun i => fderiv ℝ ζ x (Pi.single i 1))) := by
    refine abs_integral_le_integral_abs.trans (integral_mono_of_nonneg
      (Eventually.of_forall fun x => abs_nonneg _) hψI ?_)
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hD'
      (KT3_len_cut_le hp hb (fun x => u x < (s : EReal)) G)] with x hx
    rw [abs_mul, abs_of_nonneg (hψ0 x)]
    exact mul_le_mul_of_nonneg_left ((KT3_abs_dot_le_len _ _).trans
      (mul_le_mul_of_nonneg_right hx (PLaplace.len_nonneg _))) (hψ0 x)
  have h1 := le_abs_self (∫ x in (D : Set (Fin n → ℝ)), ζ x *
    dot (b x (if u x < (s : EReal) then G x else 0)) (Hψ x))
  have h2 := le_abs_self (∫ x in (D : Set (Fin n → ℝ)), ψ x *
      dot (b x (if u x < (s : EReal) then G x else 0)) (fun i => fderiv ℝ ζ x (Pi.single i 1)))
  linarith

/-- Two cap measures at levels `ℓ ≤ s` give the same value to a bounded Sobolev test `F φ` on a
patch `D ⋐ Q` when `u < ℓ` wherever the test or its gradient pairs with the flux: both values are
the finite-energy flux expression, and the cap fluxes agree below the level `ℓ`. -/
theorem KT3_cap_eq_of_local {n : ℕ} (hn : 0 < n) {Q D : TopologicalSpace.Opens (Fin n → ℝ)}
    {p ν Λ : ℝ} [Fact (1 ≤ p)] (hp : 1 < p) {b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    (hb : Positive.StructureOn Q p ν Λ b) (hΛ : 0 ≤ Λ)
    (hDc : IsCompact (closure (D : Set (Fin n → ℝ))))
    (hDQ : closure (D : Set (Fin n → ℝ)) ⊆ (Q : Set (Fin n → ℝ)))
    {u : (Fin n → ℝ) → EReal} {G : (Fin n → ℝ) → (Fin n → ℝ)} {ℓ s : ℝ} (hℓs : ℓ ≤ s)
    (hcapℓ : MemSobolevLoc Q p hp.le (fun x => (min (u x) (ℓ : EReal)).toReal)
      (fun x => if u x < (ℓ : EReal) then G x else 0))
    (hcaps : MemSobolevLoc Q p hp.le (fun x => (min (u x) (s : EReal)).toReal)
      (fun x => if u x < (s : EReal) then G x else 0))
    (σℓ σs : Measure Q) [IsLocallyFiniteMeasure σℓ] [IsLocallyFiniteMeasure σs]
    (hσℓ : ∀ ψ : (Fin n → ℝ) → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ (Q : Set (Fin n → ℝ)) →
      ∫ x in (Q : Set (Fin n → ℝ)), dot (b x (if u x < (ℓ : EReal) then G x else 0))
        (fun i => fderiv ℝ ψ x (Pi.single i 1)) = ∫ y : Q, ψ y ∂σℓ)
    (hσs : ∀ ψ : (Fin n → ℝ) → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ (Q : Set (Fin n → ℝ)) →
      ∫ x in (Q : Set (Fin n → ℝ)), dot (b x (if u x < (s : EReal) then G x else 0))
        (fun i => fderiv ℝ ψ x (Pi.single i 1)) = ∫ y : Q, ψ y ∂σs)
    {F zF : (Fin n → ℝ) → ℝ} {HF : (Fin n → ℝ) → (Fin n → ℝ)}
    (hF : MemSobolevLoc D p hp.le F HF) {B : ℝ} (hFB : ∀ x, |F x| ≤ B)
    (hzF : zF =ᵐ[volume.restrict (D : Set (Fin n → ℝ))] F)
    (hzqc : ∀ D' : TopologicalSpace.Opens (Fin n → ℝ),
      IsCompact (closure (D' : Set (Fin n → ℝ))) →
      closure (D' : Set (Fin n → ℝ)) ⊆ (D : Set (Fin n → ℝ)) →
      IsQuasiContinuousOn p (D' : Set (Fin n → ℝ)) zF)
    (hzw : QuasiEverywhereOn p (D : Set (Fin n → ℝ)) (fun x => zF x = F x))
    {φ : (Fin n → ℝ) → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (hφD : tsupport φ ⊆ (D : Set (Fin n → ℝ)))
    (hloc : ∀ᵐ x ∂(volume.restrict (D : Set (Fin n → ℝ))),
      ((φ x ≠ 0 ∧ HF x ≠ 0) ∨ (F x ≠ 0 ∧ (fun i => fderiv ℝ φ x (Pi.single i 1)) ≠ 0)) →
        u x < (ℓ : EReal)) :
    ∫ y : Q, F y * φ y ∂σs = ∫ y : Q, F y * φ y ∂σℓ := by
  have hD' : (D : Set (Fin n → ℝ)) ⊆ (Q : Set (Fin n → ℝ)) := subset_closure.trans hDQ
  have hbD := PLaplace.structureOn_mono hb hD'
  have := KT3_isFiniteMeasure_transfer σℓ hDc hDQ
  have := KT3_isFiniteMeasure_transfer σs hDc hDQ
  have hT : ∀ σ : Measure Q, ∫ y : D, F y * φ y ∂(Measure.comap (Subtype.val : D → Fin n → ℝ)
      (σ.map (Subtype.val : Q → Fin n → ℝ))) = ∫ y : Q, F y * φ y ∂σ := fun σ =>
    KT3_integral_transfer σ (fun x => F x * φ x) fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hφD h)), mul_zero]
  have kℓ := KT3_flux_test hn hp hbD hΛ (KT3_memSobolevLoc_mono hcapℓ hD') _
    (KT3_represents_transfer hD' hσℓ) hF hFB hzF hzqc hφ hφc hφD hzw
  have ks := KT3_flux_test hn hp hbD hΛ (KT3_memSobolevLoc_mono hcaps hD') _
    (KT3_represents_transfer hD' hσs) hF hFB hzF hzqc hφ hφc hφD hzw
  rw [hT] at kℓ ks
  rw [← kℓ, ← ks]
  congr 1
  · refine integral_congr_ae ?_
    filter_upwards [hloc] with x hx
    by_cases h1 : φ x ≠ 0 ∧ HF x ≠ 0
    · have hlt := hx (Or.inl h1)
      have hs' : u x < (s : EReal) := lt_of_lt_of_le hlt (EReal.coe_le_coe_iff.2 hℓs)
      simp only [hlt, hs', ↓reduceIte]
    · rcases not_and_or.1 h1 with h | h
      · rw [not_not.1 h, zero_mul, zero_mul]
      · rw [not_not.1 h]; simp [dot]
  · refine integral_congr_ae ?_
    filter_upwards [hloc] with x hx
    by_cases h1 : F x ≠ 0 ∧ (fun i => fderiv ℝ φ x (Pi.single i 1)) ≠ 0
    · have hlt := hx (Or.inr h1)
      have hs' : u x < (s : EReal) := lt_of_lt_of_le hlt (EReal.coe_le_coe_iff.2 hℓs)
      simp only [hlt, hs', ↓reduceIte]
    · rcases not_and_or.1 h1 with h | h
      · rw [not_not.1 h, zero_mul, zero_mul]
      · rw [not_not.1 h]; simp [dot]

theorem KT3_mul_le_one {a b : ℝ} (ha : a ≤ 1) (hb0 : 0 ≤ b) (hb : b ≤ 1) : a * b ≤ 1 :=
  (mul_le_mul_of_nonneg_right ha hb0).trans (by rw [one_mul]; exact hb)

/-- The cap jets with the given gradient `G`:`min(u, k) ∈ W^{1,p}_loc(Q)` with gradient
`1_{u<k} G` (the common gradient of the caps and the uniqueness of weak gradients). -/
theorem KT3_capJet {n : ℕ} (Q : TopologicalSpace.Opens (Fin n → ℝ))
    (p ν Λ : ℝ) [Fact (1 ≤ p)] (b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (u : (Fin n → ℝ) → EReal) (G : (Fin n → ℝ) → (Fin n → ℝ))
    (hp : 2 < p) (hpn : p < (n : ℝ)) (hν : 0 < ν)
    (hb : Positive.StructureOn Q p ν Λ b)
    (hm : ∀ᵐ x ∂(volume.restrict (Q : Set (Fin n → ℝ))), ∀ ξ η : Fin n → ℝ, ξ ≠ η →
      0 < dot (b x ξ - b x η) (ξ - η))
    (hu : Positive.IsSuperharmonic Q p b u)
    (hG : MemSobolevLoc Q 1 le_rfl (fun x => (u x).toReal) G) (k : ℝ) :
    MemSobolevLoc Q p Fact.out (fun x => (min (u x) (k : EReal)).toReal)
      (fun x => if u x < (k : EReal) then G x else 0) := by
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hs1 : (1 : ℝ) < (n : ℝ) * (p - 1) / ((n : ℝ) - 1) := by
    rw [lt_div_iff₀ hn1]
    nlinarith
  obtain ⟨G₃, hG₃s, hG₃cap, -, -⟩ := Positive.exists_weakGradient_upperCaps (Q := Q)
    ⟨hp, hpn⟩ ⟨hν, le_max_left ν Λ⟩ (PLaplace.structureOn_mono_growth hb (le_max_right ν Λ)) hm hu
  have hGG₃ : G =ᵐ[volume.restrict (Q : Set (Fin n → ℝ))] G₃ :=
    PLaplace.weakGradient_ae_eq_of_memLpLoc hG (hG₃s 1 le_rfl hs1)
  exact KT3_memSobolevLoc_congr (hG₃cap k) (by
    filter_upwards [hGG₃] with x hx
    simp only [hx])

/-- The flux `b(x, G)` of the Riesz gradient is in `L¹_loc(Q)`. -/
theorem KT3_fluxLoc {n : ℕ} {Q : TopologicalSpace.Opens (Fin n → ℝ)}
    {b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)} {u : (Fin n → ℝ) → EReal}
    {G : (Fin n → ℝ) → (Fin n → ℝ)} {μ : Measure Q}
    (hμ : Positive.IsRieszMeasure Q b u μ ∧
      MemSobolevLoc Q 1 le_rfl (fun x => (u x).toReal) G) :
    MemLpLoc Q 1 le_rfl (fun x => b x (G x)) := by
  obtain ⟨⟨-, -, -, G', hG'S, hG'F, -⟩, hGS⟩ := hμ
  have hGG' : G =ᵐ[volume.restrict (Q : Set (Fin n → ℝ))] G' :=
      PLaplace.weakGradient_ae_eq_of_memLpLoc hGS hG'S
  exact fun V hVc hVQ => (hG'F V hVc hVQ).ae_eq
    (ae_restrict_of_ae_restrict_of_subset (subset_closure.trans hVQ) (by
      filter_upwards [hGG'] with x hx
      rw [hx]))

/-- The linear energy on a patch: if `η = 1` on `D ⊆ Q`, then
`∫_D |G_s|^p ≤ (s - m) / ν · ∫ |b(x, G)| |Dη|`. -/
theorem KT3_linear_energy_patch {n : ℕ} (Q : TopologicalSpace.Opens (Fin n → ℝ))
    (p ν Λ : ℝ) [Fact (1 ≤ p)] (b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (u : (Fin n → ℝ) → EReal) (G : (Fin n → ℝ) → (Fin n → ℝ)) (μ : Measure Q)
    (hp : 2 < p) (hpn : p < (n : ℝ)) (hν : 0 < ν) (hΛ : 0 < Λ)
    (hb : Positive.StructureOn Q p ν Λ b)
    (hm : ∀ᵐ x ∂(volume.restrict (Q : Set (Fin n → ℝ))), ∀ ξ η : Fin n → ℝ, ξ ≠ η →
      0 < dot (b x ξ - b x η) (ξ - η))
    (hu : Positive.IsSuperharmonic Q p b u)
    (hμ : Positive.IsRieszMeasure Q b u μ ∧
      MemSobolevLoc Q 1 le_rfl (fun x => (u x).toReal) G)
    {η : (Fin n → ℝ) → ℝ} (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
    (hηQ : tsupport η ⊆ (Q : Set (Fin n → ℝ))) (hη0 : ∀ x, 0 ≤ η x) {D : Set (Fin n → ℝ)}
    (hDm : MeasurableSet D) (hDQ : D ⊆ (Q : Set (Fin n → ℝ))) (hηD : ∀ x ∈ D, η x = 1)
    {s m : ℝ} (hs : 0 < s) (hms : m < s) (hum : ∀ x ∈ tsupport η, (m : EReal) < u x) :
    ∫ x in D, len (if u x < (s : EReal) then G x else 0) ^ p ≤
      (s - m) / ν * ∫ x in (Q : Set (Fin n → ℝ)),
        len (b x (G x)) * len (fun i => fderiv ℝ η x (Pi.single i 1)) := by
  have hp1 : 1 < p := by linarith
  have hE := KT3_linear_energy Q p ν Λ b u G μ hp hpn hν hΛ hb hm hu hμ hη hηc hηQ hη0 hs hms hum
  have hI := KT3_integrable_eta_lenp hp1
    (KT3_capJet Q p ν Λ b u G hp hpn hν hb hm hu hμ.2 s).2.1 hη hηc hηQ
  have h1 : ∫ x in D, len (if u x < (s : EReal) then G x else 0) ^ p =
      ∫ x in D, η x * len (if u x < (s : EReal) then G x else 0) ^ p := by
    refine setIntegral_congr_fun hDm fun x hx => ?_
    simp only [hηD x hx, one_mul]
  have h2 : ∫ x in D, η x * len (if u x < (s : EReal) then G x else 0) ^ p ≤
      ∫ x in (Q : Set (Fin n → ℝ)), η x * len (if u x < (s : EReal) then G x else 0) ^ p :=
    setIntegral_mono_set hI (Eventually.of_forall fun x =>
      mul_nonneg (hη0 x) (Real.rpow_nonneg (PLaplace.len_nonneg _) _)) (Eventually.of_forall hDQ)
  rw [h1]
  refine h2.trans ?_
  rw [div_mul_eq_mul_div, le_div_iff₀ hν]
  linarith [hE]

/-- The transfer step at one cutoff: let`0 ≤ Ψ ≤ 1` be a Borel cutoff in `W^{1,p}_loc(D)`
(`D ⋐ Q`) with a quasi continuous version, `0 ≤ ζ ≤ 1` smooth with compact support in `D` and
`ζ = 1` on an open `O ⊆ D`, and `ℓ > 0` a level with `u < ℓ` wherever `ζ DΨ ≠ 0`, and on `O`
wherever `Ψ < 1`. Then for every cap measure `σ` at the level `ℓ` and every Borel `F`, `|F| ≤ B`,
vanishing off `O`, `|∫ F (1 - Ψ) dσ - ∫ F dμ| ≤ B · Res` with the residual bound
`Res = Λ (∫_D |G_ℓ|^p)^{(p-1)/p} (∫_D |DΨ|^p)^{1/p} + ∫_D Ψ |b(x, G)| |Dζ|`. -/
theorem KT3_transfer_step {n : ℕ} (Q : TopologicalSpace.Opens (Fin n → ℝ))
    (p ν Λ : ℝ) [Fact (1 ≤ p)] (b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (u : (Fin n → ℝ) → EReal) (G : (Fin n → ℝ) → (Fin n → ℝ)) (μ : Measure Q)
    (hp : 2 < p) (hpn : p < (n : ℝ)) (hν : 0 < ν) (hΛ : 0 < Λ)
    (hb : Positive.StructureOn Q p ν Λ b)
    (hm : ∀ᵐ x ∂(volume.restrict (Q : Set (Fin n → ℝ))), ∀ ξ η : Fin n → ℝ, ξ ≠ η →
      0 < dot (b x ξ - b x η) (ξ - η))
    (hu : Positive.IsSuperharmonic Q p b u)
    (hμ : Positive.IsRieszMeasure Q b u μ ∧
      MemSobolevLoc Q 1 le_rfl (fun x => (u x).toReal) G)
    {O D : TopologicalSpace.Opens (Fin n → ℝ)} (hOD : (O : Set (Fin n → ℝ)) ⊆ D)
    (hDc : IsCompact (closure (D : Set (Fin n → ℝ))))
    (hDQ : closure (D : Set (Fin n → ℝ)) ⊆ (Q : Set (Fin n → ℝ))) {ℓ : ℝ}
    {Ψ zΨ : (Fin n → ℝ) → ℝ} {HΨ : (Fin n → ℝ) → (Fin n → ℝ)}
    (hΨ : MemSobolevLoc D p Fact.out Ψ HΨ) (hΨm : Measurable Ψ)
    (hΨ0 : ∀ x, 0 ≤ Ψ x) (hΨ1 : ∀ x, Ψ x ≤ 1)
    (hHΨ : MemLp HΨ (ENNReal.ofReal p) (volume.restrict (D : Set (Fin n → ℝ))))
    (hzΨ : zΨ =ᵐ[volume.restrict (D : Set (Fin n → ℝ))] Ψ)
    (hzqc : ∀ D' : TopologicalSpace.Opens (Fin n → ℝ),
      IsCompact (closure (D' : Set (Fin n → ℝ))) →
      closure (D' : Set (Fin n → ℝ)) ⊆ (D : Set (Fin n → ℝ)) →
      IsQuasiContinuousOn p (D' : Set (Fin n → ℝ)) zΨ)
    (hzw : QuasiEverywhereOn p (D : Set (Fin n → ℝ)) (fun x => zΨ x = Ψ x))
    {ζ : (Fin n → ℝ) → ℝ} (hζ : ContDiff ℝ ∞ ζ) (hζc : HasCompactSupport ζ)
    (hζD : tsupport ζ ⊆ (D : Set (Fin n → ℝ))) (hζ0 : ∀ x, 0 ≤ ζ x) (hζ1 : ∀ x, ζ x ≤ 1)
    (hζO : ∀ x ∈ (O : Set (Fin n → ℝ)), ζ x = 1)
    (hL1 : ∀ᵐ x ∂(volume.restrict (D : Set (Fin n → ℝ))), ζ x ≠ 0 → HΨ x ≠ 0 →
      u x < (ℓ : EReal))
    (hL2 : ∀ᵐ x ∂(volume.restrict (D : Set (Fin n → ℝ))), x ∈ (O : Set (Fin n → ℝ)) →
      Ψ x < 1 → u x < (ℓ : EReal))
    (σ : Measure Q) [IsLocallyFiniteMeasure σ]
    (hσ : ∀ ψ : (Fin n → ℝ) → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ (Q : Set (Fin n → ℝ)) →
      ∫ x in (Q : Set (Fin n → ℝ)), dot (b x (if u x < (ℓ : EReal) then G x else 0))
        (fun i => fderiv ℝ ψ x (Pi.single i 1)) = ∫ y : Q, ψ y ∂σ)
    {F : (Fin n → ℝ) → ℝ} (hF : Measurable F) {B : ℝ} (hFB : ∀ x, |F x| ≤ B)
    (hFO : ∀ x, x ∉ (O : Set (Fin n → ℝ)) → F x = 0) :
    |(∫ y : Q, F y * (1 - Ψ y) ∂σ) - ∫ y : Q, F y ∂μ| ≤
      B * (Λ * (∫ x in (D : Set (Fin n → ℝ)), len (if u x < (ℓ : EReal) then G x else 0) ^ p) ^
          ((p - 1) / p) * (∫ x in (D : Set (Fin n → ℝ)), len (HΨ x) ^ p) ^ (1 / p) +
        ∫ x in (D : Set (Fin n → ℝ)), Ψ x *
          (len (b x (G x)) * len (fun i => fderiv ℝ ζ x (Pi.single i 1)))) := by
  have hp1 : 1 < p := by linarith
  have hn : 0 < n := by
    have : (0 : ℝ) < n := by linarith
    exact_mod_cast this
  have hD' : (D : Set (Fin n → ℝ)) ⊆ (Q : Set (Fin n → ℝ)) := subset_closure.trans hDQ
  have hOc : IsCompact (closure (O : Set (Fin n → ℝ))) :=
    hDc.of_isClosed_subset isClosed_closure (closure_mono hOD)
  have hOQ : closure (O : Set (Fin n → ℝ)) ⊆ (Q : Set (Fin n → ℝ)) := (closure_mono hOD).trans hDQ
  have : IsLocallyFiniteMeasure μ := hμ.1.2.2.1
  have hum : Measurable (fun y : Q => u y) :=
    (truncationRep_of_superharmonic Q p ν Λ b u hp hpn hν hΛ hb hm hu).1.2.2.1
  have hA := KT3_fluxLoc hμ
  have hcap := KT3_capJet Q p ν Λ b u G hp hpn hν hb hm hu hμ.2
  refine KT3_abs_sub_le_of_smooth hOc hOQ σ μ (q := fun x => 1 - Ψ x)
    ((measurable_const.sub hΨm).comp measurable_subtypeVal)
    (fun x => by linarith [hΨ1 x]) (fun x => by linarith [hΨ0 x]) ?_ hF hFB hFO
  intro ψ hψ hψc hψO hψ1
  have hψQ : tsupport ψ ⊆ (Q : Set (Fin n → ℝ)) := hψO.trans (hOD.trans hD')
  -- the cap measures at the levels `ℓ + j`
  have hex : ∀ j : ℕ, ∃ σj : Measure Q, IsLocallyFiniteMeasure σj ∧
      ∀ ψ : (Fin n → ℝ) → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
        tsupport ψ ⊆ (Q : Set (Fin n → ℝ)) →
        ∫ x in (Q : Set (Fin n → ℝ)), dot (b x (if u x < ((ℓ + j : ℝ) : EReal) then G x else 0))
          (fun i => fderiv ℝ ψ x (Pi.single i 1)) = ∫ y : Q, ψ y ∂σj := fun j =>
    KT3_exists_capMeasure hp hpn hν hΛ hb hm hu hμ.2 (ℓ + j)
  choose σj hσjlf hσj using hex
  have hconv := KT3_tendsto_capMeasure hp1 hb hum hμ (l := fun j : ℕ => ℓ + j)
    (tendsto_const_nhds.add_atTop tendsto_natCast_atTop_atTop) σj hσj hψ hψc hψQ
  -- the residual bound, uniformly in `j`
  set Res : ℝ := Λ * (∫ x in (D : Set (Fin n → ℝ)), len (if u x < (ℓ : EReal) then G x else 0) ^
      p) ^
          ((p - 1) / p) * (∫ x in (D : Set (Fin n → ℝ)), len (HΨ x) ^ p) ^ (1 / p) +
        ∫ x in (D : Set (Fin n → ℝ)), Ψ x *
          (len (b x (G x)) * len (fun i => fderiv ℝ ζ x (Pi.single i 1))) with hRes
  have hψ0' : ∀ x, x ∉ tsupport ψ → ψ x = 0 := fun x hx => image_eq_zero_of_notMem_tsupport hx
  have hψζ : ∀ x, |ψ x| ≤ ζ x := by
    intro x
    by_cases hx : ψ x = 0
    · rw [hx, abs_zero]; exact hζ0 x
    · rw [hζO x (hψO (subset_tsupport _ hx))]; exact hψ1 x
  have hint : ∀ (m : Measure Q) [IsLocallyFiniteMeasure m] (f : (Fin n → ℝ) → ℝ),
      Measurable f → (∀ x, |f x| ≤ 1) →
      Integrable (fun y : Q => ψ y * f y) m := fun m _ f hf hf1 =>
    KT3_integrable_of_bdd m (KT3_measure_tsupport_lt_top m hψc hψQ)
      ((hψ.continuous.measurable.mul hf).comp measurable_subtypeVal) (B := 1)
      (fun y => by rw [abs_mul]; exact KT3_mul_le_one (hψ1 y) (abs_nonneg _) (hf1 y))
      (fun y hy => by rw [hψ0' y hy, zero_mul])
  have hbound : ∀ j : ℕ, |(∫ y : Q, ψ y * (1 - Ψ y) ∂σ) - ∫ y : Q, ψ y ∂(σj j)| ≤ Res := by
    intro j
    have : IsLocallyFiniteMeasure (σj j) := hσjlf j
    have hℓj : ℓ ≤ ℓ + j := by have : (0 : ℝ) ≤ j := Nat.cast_nonneg j; linarith
    -- (i) the weighted test does not see the level
    have hFj : MemSobolevLoc D p hp1.le ((fun t : ℝ => 1 - t) ∘ Ψ)
        (fun x => deriv (fun t : ℝ => 1 - t) (Ψ x) • HΨ x) :=
      lipschitz_comp_locJet hp1.le hΨ (K := 1)
        (LipschitzWith.of_dist_le_mul fun x y => by
          rw [dist_sub_left, NNReal.coe_one, one_mul])
    have hd : ∀ y : ℝ, deriv (fun t : ℝ => 1 - t) y = -1 := fun y => by simp
    have e1 := KT3_cap_eq_of_local hn hp1 hb hΛ.le hDc hDQ hℓj (hcap ℓ) (hcap (ℓ + j))
      σ (σj j) hσ (hσj j) hFj (B := 1) (zF := fun x => 1 - zΨ x)
      (fun x => abs_le.2 ⟨by simp only [Function.comp]; linarith [hΨ1 x],
        by simp only [Function.comp]; linarith [hΨ0 x]⟩)
      (by filter_upwards [hzΨ] with x hx; simp only [Function.comp, hx])
      (fun D' hD'c hD'D ε hε => by
        obtain ⟨Gε, hGo, hGc, hcont⟩ := hzqc D' hD'c hD'D ε hε
        exact ⟨Gε, hGo, hGc, continuousOn_const.sub hcont⟩)
      (by
        change IsPolar p {x | x ∈ (D : Set (Fin n → ℝ)) ∧
          ¬ (1 - zΨ x = ((fun t : ℝ => 1 - t) ∘ Ψ) x)}
        refine KT3_isPolar_mono hp1 ?_ hzw
        rintro x ⟨hxD, hx⟩
        exact ⟨hxD, fun h => hx (by simp only [Function.comp]; rw [h])⟩)
      hψ hψc (hψO.trans hOD) (by
        filter_upwards [hL1, hL2] with x h1 h2
        rintro (⟨hψx, hH⟩ | ⟨hF1, hDψ⟩)
        · have hxO : x ∈ (O : Set (Fin n → ℝ)) := hψO (subset_tsupport _ hψx)
          refine h1 (by rw [hζO x hxO]; exact one_ne_zero) fun h0 => hH ?_
          simp only [hd, h0, smul_zero]
        · have hxO : x ∈ (O : Set (Fin n → ℝ)) := by
            by_contra hx
            refine hDψ ?_
            have hx' : x ∉ tsupport (fderiv ℝ ψ) :=
              fun h => hx (hψO (tsupport_fderiv_subset ℝ h))
            funext i
            rw [image_eq_zero_of_notMem_tsupport hx']
            rfl
          refine h2 hxO (lt_of_le_of_ne (hΨ1 x) fun h => hF1 ?_)
          simp only [Function.comp, h, sub_self])
    simp only [Function.comp] at e1
    -- (ii) split and (iii) the residual
    have hres := KT3_residual hn hp1 hb hΛ.le hDc hDQ hA hℓj (hcap (ℓ + j))
      ((hcap ℓ).2.1 D hDc hDQ) (σj j) (hσj j) hΨ hΨm.aestronglyMeasurable hΨ0 hΨ1 hHΨ hzΨ
      hzqc hzw hζ hζc hζD hζ0 hζ1 hL1
    have hI1 := hint (σj j) (fun x => 1 - Ψ x) (measurable_const.sub hΨm)
      (fun x => abs_le.2 ⟨by linarith [hΨ1 x], by linarith [hΨ0 x]⟩)
    have hI2 := hint (σj j) Ψ hΨm (fun x => abs_le.2 ⟨by linarith [hΨ0 x], hΨ1 x⟩)
    have hI3 := hint (σj j) (fun _ => 1) measurable_const (fun x => by simp)
    have hΨζ : Integrable (fun y : Q => Ψ y * ζ y) (σj j) :=
      KT3_integrable_of_bdd (σj j) (KT3_measure_tsupport_lt_top (σj j) hζc (hζD.trans hD'))
        ((hΨm.mul hζ.continuous.measurable).comp measurable_subtypeVal) (B := 1)
        (fun y => by
          rw [abs_mul, abs_of_nonneg (hΨ0 y), abs_of_nonneg (hζ0 y)]
          exact KT3_mul_le_one (hΨ1 y) (hζ0 y) (hζ1 y))
        (fun y hy => by rw [image_eq_zero_of_notMem_tsupport hy, mul_zero])
    have e2 : ∫ y : Q, ψ y * (1 - Ψ y) ∂σ = ∫ y : Q, ψ y ∂(σj j) - ∫ y : Q, ψ y * Ψ y ∂(σj j) := by
      have e3 : ∫ y : Q, ψ y * (1 - Ψ y) ∂σ = ∫ y : Q, ψ y * (1 - Ψ y) ∂(σj j) := by
        rw [show (fun y : Q => ψ y * (1 - Ψ y)) = fun y : Q => (1 - Ψ y) * ψ y from
          funext fun y => mul_comm _ _]
        exact e1.symm
      rw [e3, ← integral_sub (by simpa using hI3) hI2]
      exact integral_congr_ae (Eventually.of_forall fun y => by ring)
    rw [e2, sub_sub_cancel_left, abs_neg]
    refine (abs_integral_le_integral_abs.trans (integral_mono_of_nonneg
      (Eventually.of_forall fun y => abs_nonneg _) hΨζ (Eventually.of_forall fun y => ?_))).trans
      hres
    change |ψ y * Ψ y| ≤ Ψ y * ζ y
    rw [abs_mul, abs_of_nonneg (hΨ0 y), mul_comm]
    exact mul_le_mul_of_nonneg_left (hψζ y) (hΨ0 y)
  -- the limit `j → ∞`
  have hlim : Tendsto (fun j : ℕ => Res + |∫ y : Q, ψ y ∂(σj j) - ∫ y : Q, ψ y ∂μ|) atTop
      (𝓝 Res) := by
    have h0 : Tendsto (fun j : ℕ => |∫ y : Q, ψ y ∂(σj j) - ∫ y : Q, ψ y ∂μ|) atTop (𝓝 0) := by
      have := (hconv.sub_const (∫ y : Q, ψ y ∂μ)).abs
      simpa using this
    simpa using h0.const_add Res
  refine ge_of_tendsto' hlim fun j => ?_
  · calc |(∫ y : Q, ψ y * (1 - Ψ y) ∂σ) - ∫ y : Q, ψ y ∂μ|
        ≤ |(∫ y : Q, ψ y * (1 - Ψ y) ∂σ) - ∫ y : Q, ψ y ∂(σj j)| +
            |∫ y : Q, ψ y ∂(σj j) - ∫ y : Q, ψ y ∂μ| := abs_sub_le _ _ _
      _ ≤ Res + |∫ y : Q, ψ y ∂(σj j) - ∫ y : Q, ψ y ∂μ| := by linarith [hbound j]

end PLaplace.Testing
