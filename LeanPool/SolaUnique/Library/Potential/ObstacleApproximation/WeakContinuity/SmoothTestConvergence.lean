/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Library.Potential.ObstacleApproximation.WeakContinuity.LocalGradientBounds
public import LeanPool.SolaUnique.Library.Potential.ObstacleApproximation.WeakContinuity.GradientAndFluxConvergence
public import LeanPool.SolaUnique.Library.Positive.RieszMeasure.Gradient
public import LeanPool.SolaUnique.Library.Positive.UpperTruncation.Defs

/-!
# Convergence against smooth tests

Uniform local gradient and flux bounds give convergence of the smooth
test pairings for an increasing sequence of superharmonic functions.
-/

public section

open MeasureTheory Filter Topology
open scoped ContDiff

namespace PLaplace

open Metric _root_.PLaplace.Positive
open scoped Convolution ENNReal NNReal Manifold

/-! ### Integrability and uniform bounds of the flux pairings -/

/-- The flux of an `Lᵖ(V)` gradient has an integrable length on the finite-volume open `V`. -/
theorem OA3_lenflux_int {n : ℕ} {V : TopologicalSpace.Opens (Fin n → ℝ)} {p Λ : ℝ}
    (hp1 : 1 < p) (hVfin : volume (V : Set (Fin n → ℝ)) ≠ ⊤)
    {b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)} (hcar : IsCaratheodory V b)
    (hgrowth : ∀ᵐ x ∂(volume.restrict (V : Set (Fin n → ℝ))), ∀ ξ : Fin n → ℝ,
      len (b x ξ) ≤ Λ * len ξ ^ (p - 1))
    {H : (Fin n → ℝ) → (Fin n → ℝ)}
    (hH : MemLp H (ENNReal.ofReal p) (volume.restrict (V : Set (Fin n → ℝ)))) :
    Integrable (fun x => len (b x (H x))) (volume.restrict (V : Set (Fin n → ℝ))) := by
  have : IsFiniteMeasure (volume.restrict (V : Set (Fin n → ℝ))) := isFiniteMeasure_restrict.2 hVfin
  have hpm : 0 < p - 1 := by linarith
  have hH' : MemLp H (ENNReal.ofReal (p - 1)) (volume.restrict (V : Set (Fin n → ℝ))) :=
    hH.mono_exponent (ENNReal.ofReal_le_ofReal (by linarith))
  have hlen : Integrable (fun x => len (H x) ^ (p - 1)) (volume.restrict (V : Set (Fin n → ℝ)))
      := by
    have h := (PLaplace.memLp_len hH').integrable_norm_rpow
      (by rw [Ne, ENNReal.ofReal_eq_zero, not_le]; exact hpm) ENNReal.ofReal_ne_top
    rw [ENNReal.toReal_ofReal hpm.le] at h
    refine h.congr (Eventually.of_forall fun x => ?_)
    change ‖len (H x)‖ ^ (p - 1) = len (H x) ^ (p - 1)
    rw [Real.norm_of_nonneg (PLaplace.len_nonneg _)]
  refine (hlen.const_mul Λ).mono'
    (PLaplace.continuous_len.comp_aestronglyMeasurable (PLaplace.aestronglyMeasurable_flux hcar
        hH.aestronglyMeasurable)) ?_
  filter_upwards [hgrowth] with x hx
  rw [Real.norm_of_nonneg (PLaplace.len_nonneg _)]
  exact hx (H x)

theorem OA3_rpow_le_one_add {t a s : ℝ} (ht : 0 ≤ t) (ha : 0 ≤ a) (has : a ≤ s) :
    t ^ a ≤ 1 + t ^ s := by
  rcases le_total t 1 with h | h
  · linarith [Real.rpow_le_one ht h ha, Real.rpow_nonneg ht s]
  · linarith [Real.rpow_le_rpow_of_exponent_le h has]

/-- The uniform bound of the pairing term of `OA3_key` by `Lˢ⁰(D₂)` norms of the uncapped
gradients, when `∇η` vanishes off `D₂ ⊆ V`. -/
theorem OA3_Zbound {n : ℕ} {V D₂ : Set (Fin n → ℝ)} (hD₂ : MeasurableSet D₂) (hD₂V : D₂ ⊆ V)
    {p Λ s0 : ℝ} (hp1 : 1 < p) (hΛ : 0 ≤ Λ) (hs0 : p - 1 ≤ s0)
    {b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    (hgrowth : ∀ᵐ x ∂(volume.restrict V), ∀ ξ : Fin n → ℝ, len (b x ξ) ≤ Λ * len ξ ^ (p - 1))
    {η : (Fin n → ℝ) → ℝ} {C1 : ℝ} (hC1 : ∀ x, len (fun i => fderiv ℝ η x (Pi.single i 1)) ≤ C1)
    (hηD₂ : ∀ x, x ∉ D₂ → len (fun i => fderiv ℝ η x (Pi.single i 1)) = 0)
    {H1 H2 G1 G2 : (Fin n → ℝ) → (Fin n → ℝ)} (hH1 : ∀ x, ‖H1 x‖ ≤ ‖G1 x‖)
    (hH2 : ∀ x, ‖H2 x‖ ≤ ‖G2 x‖)
    (hG1m : AEMeasurable (fun x => ‖G1 x‖ₑ ^ s0) (volume.restrict D₂)) :
    ∫⁻ x in V, ENNReal.ofReal ((len (b x (H1 x)) + len (b x (H2 x))) *
        len (fun i => fderiv ℝ η x (Pi.single i 1))) ≤
      ENNReal.ofReal (C1 * Λ) * (2 * volume D₂ + ENNReal.ofReal ((n : ℝ) ^ s0) *
        ((∫⁻ x in D₂, ‖G1 x‖ₑ ^ s0) + ∫⁻ x in D₂, ‖G2 x‖ₑ ^ s0)) := by
  have hs00 : 0 ≤ s0 := by linarith
  have hC10 : 0 ≤ C1 := (PLaplace.len_nonneg _).trans (hC1 0)
  have hpt : ∀ᵐ x ∂(volume.restrict V), ENNReal.ofReal ((len (b x (H1 x)) + len (b x (H2 x))) *
      len (fun i => fderiv ℝ η x (Pi.single i 1))) ≤ D₂.indicator (fun x =>
        ENNReal.ofReal (C1 * Λ) * (2 + ENNReal.ofReal ((n : ℝ) ^ s0) *
          (‖G1 x‖ₑ ^ s0 + ‖G2 x‖ₑ ^ s0))) x := by
    filter_upwards [hgrowth] with x hx
    by_cases hxD : x ∈ D₂
    · rw [Set.indicator_of_mem hxD]
      have hb1 : len (b x (H1 x)) ≤ Λ * (1 + (n : ℝ) ^ s0 * ‖G1 x‖ ^ s0) := by
        refine (hx _).trans (mul_le_mul_of_nonneg_left ?_ hΛ)
        refine (OA3_rpow_le_one_add (PLaplace.len_nonneg _) (by linarith) hs0).trans ?_
        have : len (H1 x) ^ s0 ≤ ((n : ℝ) * ‖G1 x‖) ^ s0 :=
          Real.rpow_le_rpow (PLaplace.len_nonneg _) ((PLaplace.len_le _).trans
            (mul_le_mul_of_nonneg_left (hH1 x) (Nat.cast_nonneg n))) hs00
        rw [Real.mul_rpow (Nat.cast_nonneg n) (norm_nonneg _)] at this
        linarith
      have hb2 : len (b x (H2 x)) ≤ Λ * (1 + (n : ℝ) ^ s0 * ‖G2 x‖ ^ s0) := by
        refine (hx _).trans (mul_le_mul_of_nonneg_left ?_ hΛ)
        refine (OA3_rpow_le_one_add (PLaplace.len_nonneg _) (by linarith) hs0).trans ?_
        have : len (H2 x) ^ s0 ≤ ((n : ℝ) * ‖G2 x‖) ^ s0 :=
          Real.rpow_le_rpow (PLaplace.len_nonneg _) ((PLaplace.len_le _).trans
            (mul_le_mul_of_nonneg_left (hH2 x) (Nat.cast_nonneg n))) hs00
        rw [Real.mul_rpow (Nat.cast_nonneg n) (norm_nonneg _)] at this
        linarith
      have hreal : (len (b x (H1 x)) + len (b x (H2 x))) *
          len (fun i => fderiv ℝ η x (Pi.single i 1)) ≤
          C1 * Λ * (2 + (n : ℝ) ^ s0 * (‖G1 x‖ ^ s0 + ‖G2 x‖ ^ s0)) := by
        have h0 : 0 ≤ len (b x (H1 x)) + len (b x (H2 x)) :=
          add_nonneg (PLaplace.len_nonneg _) (PLaplace.len_nonneg _)
        calc (len (b x (H1 x)) + len (b x (H2 x))) * len (fun i => fderiv ℝ η x (Pi.single i 1))
            ≤ (len (b x (H1 x)) + len (b x (H2 x))) * C1 := mul_le_mul_of_nonneg_left (hC1 x) h0
          _ ≤ (Λ * (1 + (n : ℝ) ^ s0 * ‖G1 x‖ ^ s0) + Λ * (1 + (n : ℝ) ^ s0 * ‖G2 x‖ ^ s0)) * C1 :=
              mul_le_mul_of_nonneg_right (add_le_add hb1 hb2) hC10
          _ = C1 * Λ * (2 + (n : ℝ) ^ s0 * (‖G1 x‖ ^ s0 + ‖G2 x‖ ^ s0)) := by ring
      refine (ENNReal.ofReal_le_ofReal hreal).trans (le_of_eq ?_)
      rw [ENNReal.ofReal_mul (p := C1 * Λ) (by positivity),
        ENNReal.ofReal_add (p := 2) (by norm_num) (by positivity),
        ENNReal.ofReal_mul (p := (n : ℝ) ^ s0) (by positivity),
        ENNReal.ofReal_add (p := ‖G1 x‖ ^ s0) (by positivity) (by positivity),
        ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hs00,
        ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hs00, ofReal_norm, ofReal_norm,
        ENNReal.ofReal_ofNat]
    · rw [hηD₂ x hxD, mul_zero, ENNReal.ofReal_zero]
      exact zero_le
  refine (lintegral_mono_ae hpt).trans (le_of_eq ?_)
  rw [lintegral_indicator hD₂, Measure.restrict_restrict hD₂, Set.inter_eq_left.2 hD₂V,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_add_left' aemeasurable_const, lintegral_const,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left' hG1m,
    Measure.restrict_apply_univ]

/-! ### The data of a superharmonic function -/

theorem OA3_capData {n : ℕ} {Q : TopologicalSpace.Opens (Fin n → ℝ)} {p ν Λ : ℝ}
    {b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    (hp : 2 < p ∧ p < (n : ℝ)) (hνΛ : 0 < ν ∧ ν ≤ Λ) (hb : StructureOn Q p ν Λ b)
    (hm : ∀ᵐ x ∂(volume.restrict (Q : Set (Fin n → ℝ))), ∀ ξ η : Fin n → ℝ, ξ ≠ η →
      0 < dot (b x ξ - b x η) (ξ - η))
    {g : (Fin n → ℝ) → EReal} (hg : IsSuperharmonic Q p b g) :
    ∃ G : (Fin n → ℝ) → (Fin n → ℝ),
      (∀ (s : ℝ) (hs : 1 ≤ s), s < (n : ℝ) * (p - 1) / ((n : ℝ) - 1) →
        MemSobolevLoc Q s hs (fun x => (g x).toReal) G) ∧
      ∀ k : ℝ, IsSupersolution Q p b (fun x => (min (g x) (k : EReal)).toReal)
        (fun x => if g x < (k : EReal) then G x else 0) := by
  obtain ⟨G, hGs, hGcap, -, -⟩ := exists_weakGradient_upperCaps hp hνΛ hb hm hg
  refine ⟨G, hGs, fun k => ?_⟩
  obtain ⟨Gc, hGc⟩ := super_upperCap_of_bSuper hp hνΛ hb hm hg k
  exact PLaplace.isSupersolution_congr hGc (PLaplace.weakGradient_ae_eq_of_memLpLoc hGc.2.1
      (hGcap k))

theorem OA3_lowerBound {n : ℕ} {Q : TopologicalSpace.Opens (Fin n → ℝ)}
    {g : (Fin n → ℝ) → EReal} (hg : ∀ x ∈ (Q : Set (Fin n → ℝ)), g x ≠ ⊥)
    (hlsc : LowerSemicontinuousOn g (Q : Set (Fin n → ℝ))) {L : Set (Fin n → ℝ)}
    (hL : IsCompact L) (hLQ : L ⊆ (Q : Set (Fin n → ℝ))) :
    ∃ m : ℝ, ∀ y ∈ L, (m : EReal) ≤ g y := by
  rcases L.eq_empty_or_nonempty with h | h
  · exact ⟨0, by simp [h]⟩
  obtain ⟨z, hz, hzmin⟩ := (hlsc.mono hLQ).exists_isMinOn h hL
  obtain ⟨m, -, hmz⟩ := EReal.lt_iff_exists_real_btwn.1 (bot_lt_iff_ne_bot.2 (hg z (hLQ hz)))
  exact ⟨m, fun y hy => hmz.le.trans (isMinOn_iff.1 hzmin y hy)⟩

theorem OA3_cap_ne_bot {a : EReal} {m k : ℝ} (ha : (m : EReal) ≤ a) :
    min a (k : EReal) ≠ ⊥ :=
  (lt_of_lt_of_le (EReal.bot_lt_coe (min m k)) (le_min
    ((EReal.coe_le_coe_iff.2 (min_le_left m k)).trans ha)
    (EReal.coe_le_coe_iff.2 (min_le_right m k)))).ne'

theorem OA3_cap_ne_top {a : EReal} {k : ℝ} : min a (k : EReal) ≠ ⊤ :=
  (lt_of_le_of_lt (min_le_right _ _) (EReal.coe_lt_top k)).ne

theorem OA3_norm_ite_le {n : ℕ} (c : Prop) [Decidable c] (z : Fin n → ℝ) :
    ‖(if c then z else 0)‖ ≤ ‖z‖ := by
  split_ifs <;> simp

/-! ### The flux pairings converge for smooth tests -/

/-- For `h 0 ≤ h j ≤ u` superharmonic with `h j → u` on `Q` and a smooth test `φ` with compact
support in `Q`, the flux pairings `∫_Q b(x, G_j) · ∇φ` converge to `∫_Q b(x, G_u) · ∇φ`, where
`G_j`, `G_u` are the weak gradients whose cut-offs are the gradients of the caps. -/
theorem OA3_smoothConv {n : ℕ} {Q : TopologicalSpace.Opens (Fin n → ℝ)} {p ν Λ : ℝ}
    {b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    (hp : 2 < p ∧ p < (n : ℝ)) (hνΛ : 0 < ν ∧ ν ≤ Λ) (hb : StructureOn Q p ν Λ b)
    (hm : ∀ᵐ x ∂(volume.restrict (Q : Set (Fin n → ℝ))), ∀ ξ η : Fin n → ℝ, ξ ≠ η →
      0 < dot (b x ξ - b x η) (ξ - η))
    {h : ℕ → (Fin n → ℝ) → EReal} {u : (Fin n → ℝ) → EReal}
    (hh0 : IsSuperharmonic Q p b (h 0)) (hu : IsSuperharmonic Q p b u)
    (hlow : ∀ j, ∀ x ∈ (Q : Set (Fin n → ℝ)), h 0 x ≤ h j x)
    (hup : ∀ j, ∀ x ∈ (Q : Set (Fin n → ℝ)), h j x ≤ u x)
    (hlim : ∀ x ∈ (Q : Set (Fin n → ℝ)), Tendsto (fun j => h j x) atTop (𝓝 (u x)))
    {G : ℕ → (Fin n → ℝ) → (Fin n → ℝ)} {Gu : (Fin n → ℝ) → (Fin n → ℝ)}
    (hGs : ∀ j, MemSobolevLoc Q 1 le_rfl (fun x => (h j x).toReal) (G j))
    (hGus : MemSobolevLoc Q 1 le_rfl (fun x => (u x).toReal) Gu)
    (hcapj : ∀ j (k : ℝ), IsSupersolution Q p b (fun x => (min (h j x) (k : EReal)).toReal)
      (fun x => if h j x < (k : EReal) then G j x else 0))
    (hcapu : ∀ k : ℝ, IsSupersolution Q p b (fun x => (min (u x) (k : EReal)).toReal)
      (fun x => if u x < (k : EReal) then Gu x else 0))
    {φ : (Fin n → ℝ) → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (hφQ : tsupport φ ⊆ (Q : Set (Fin n → ℝ))) :
    Tendsto (fun j => ∫ x in (Q : Set (Fin n → ℝ)),
        dot (b x (G j x)) (fun i => fderiv ℝ φ x (Pi.single i 1))) atTop
      (𝓝 (∫ x in (Q : Set (Fin n → ℝ)), dot (b x (Gu x)) (fun i => fderiv ℝ φ x (Pi.single i
          1)))) := by
  have hp1 : 1 < p := by linarith [hp.1]
  have hp2 : 2 ≤ p := hp.1.le
  have hΛ0 : 0 ≤ Λ := hνΛ.1.le.trans hνΛ.2
  have hn1 : 0 < (n : ℝ) - 1 := by linarith [hp.1, hp.2]
  have hpn : 0 < (n : ℝ) - p := by linarith [hp.2]
  obtain ⟨hfinU, hmomU⟩ := finiteAE_locLp_of_bSuper hp hνΛ hb hm hu
  -- geometry: `K = tsupport φ ⊆ D ⊆ D₂ ⊆ V`, all thickenings of `K` inside `Q`
  have hK : IsCompact (tsupport φ) := hφc
  obtain ⟨δ, hδ, hδQ⟩ := hK.exists_thickening_subset_open Q.isOpen hφQ
  have hLQ : cthickening (δ / 2) (tsupport φ) ⊆ (Q : Set (Fin n → ℝ)) :=
    (cthickening_subset_thickening' hδ (half_lt_self hδ) _).trans hδQ
  have hLc : IsCompact (cthickening (δ / 2) (tsupport φ)) := hK.cthickening
  obtain ⟨m, hmL⟩ := OA3_lowerBound hh0.2.2.1 hh0.2.2.2.1 hLc hLQ
  have hpatch : ∀ r, 0 < r → r ≤ δ / 2 →
      (thickening r (tsupport φ) ⊆ cthickening (δ / 2) (tsupport φ)) ∧
      IsCompact (closure (thickening r (tsupport φ))) ∧
      closure (thickening r (tsupport φ)) ⊆ (Q : Set (Fin n → ℝ)) ∧
      volume (thickening r (tsupport φ)) ≠ ⊤ := by
    intro r hr hrδ
    have h1 : closure (thickening r (tsupport φ)) ⊆ cthickening (δ / 2) (tsupport φ) :=
      (closure_thickening_subset_cthickening _ _).trans (cthickening_mono hrδ _)
    have h2 : IsCompact (closure (thickening r (tsupport φ))) :=
      hLc.of_isClosed_subset isClosed_closure h1
    exact ⟨subset_closure.trans h1, h2, h1.trans hLQ,
      ((measure_mono subset_closure).trans_lt h2.measure_lt_top).ne⟩
  let V : TopologicalSpace.Opens (Fin n → ℝ) :=
    ⟨thickening (δ / 2) (tsupport φ), isOpen_thickening⟩
  let D : TopologicalSpace.Opens (Fin n → ℝ) :=
    ⟨thickening (δ / 10) (tsupport φ), isOpen_thickening⟩
  let D₂ : TopologicalSpace.Opens (Fin n → ℝ) :=
    ⟨thickening (δ / 4) (tsupport φ), isOpen_thickening⟩
  obtain ⟨hVL, hVc, hVcQ, hVfin⟩ := hpatch (δ / 2) (by positivity) le_rfl
  obtain ⟨-, hDc, hDcQ, hDfin⟩ := hpatch (δ / 10) (by positivity) (by linarith)
  obtain ⟨-, hD₂c, hD₂cQ, hD₂fin⟩ := hpatch (δ / 4) (by positivity) (by linarith)
  have hVQ : (V : Set (Fin n → ℝ)) ⊆ Q := subset_closure.trans hVcQ
  have hDD₂ : (D : Set (Fin n → ℝ)) ⊆ D₂ := thickening_mono (by linarith) _
  have hD₂V : (D₂ : Set (Fin n → ℝ)) ⊆ V := thickening_mono (by linarith) _
  have hDV : (D : Set (Fin n → ℝ)) ⊆ V := hDD₂.trans hD₂V
  have hDQ : (D : Set (Fin n → ℝ)) ⊆ Q := hDV.trans hVQ
  have hKD : tsupport φ ⊆ (D : Set (Fin n → ℝ)) := self_subset_thickening (by positivity) _
  -- cutoffs
  obtain ⟨η₁, hη₁, hη₁c, hη₁s, hη₁0, -, hη₁K⟩ := OA3_cutoff hK (r := δ / 10) (R := δ / 5)
    (by positivity) (by linarith)
  obtain ⟨η₂, hη₂, hη₂c, hη₂s, hη₂0, hη₂1, hη₂K⟩ := OA3_cutoff hK (r := δ / 4) (R := δ / 3)
    (by positivity) (by linarith)
  have hη₁D₂ : tsupport η₁ ⊆ (D₂ : Set (Fin n → ℝ)) :=
    hη₁s.trans (cthickening_subset_thickening' (by positivity) (by linarith) _)
  have hη₁V : tsupport η₁ ⊆ (V : Set (Fin n → ℝ)) := hη₁D₂.trans hD₂V
  have hη₂V : tsupport η₂ ⊆ (V : Set (Fin n → ℝ)) :=
    hη₂s.trans (cthickening_subset_thickening' (by positivity) (by linarith) _)
  have hη₁D : ∀ x ∈ (D : Set (Fin n → ℝ)), η₁ x = 1 := fun x hx =>
    hη₁K x (thickening_subset_cthickening _ _ hx)
  have hη₂D₂ : ∀ x ∈ (D₂ : Set (Fin n → ℝ)), η₂ x = 1 := fun x hx =>
    hη₂K x (thickening_subset_cthickening _ _ hx)
  -- the exponent `s₀ ∈ (p - 1, n(p-1)/(n-1))`
  set s0 := (p - 1 + (n : ℝ) * (p - 1) / ((n : ℝ) - 1)) / 2 with hs0_def
  have hcrit : p - 1 < (n : ℝ) * (p - 1) / ((n : ℝ) - 1) := by
    rw [lt_div_iff₀ hn1]
    nlinarith
  have hs0lo : p - 1 < s0 := by rw [hs0_def]; linarith
  have hs0hi : s0 < (n : ℝ) * (p - 1) / ((n : ℝ) - 1) := by rw [hs0_def]; linarith
  have hs01 : 1 ≤ s0 := by linarith
  -- the upper function `U` and the uniform gradient bound on `D₂`
  set U : (Fin n → ℝ) → ℝ := fun x => (u x).toReal with hU_def
  have hVfm : IsFiniteMeasure (volume.restrict (V : Set (Fin n → ℝ))) :=
    isFiniteMeasure_restrict.2 hVfin
  have hwmem : ∀ t : ℝ, 0 < t → t < (n : ℝ) * (p - 1) / ((n : ℝ) - p) →
      MemLp (fun x => ‖U x - m‖) (ENNReal.ofReal t) (volume.restrict (V : Set (Fin n → ℝ))) :=
    fun t ht htc => ((hmomU t ht htc V hVc hVcQ).sub (memLp_const m)).norm
  obtain ⟨M, hMtop, hball⟩ := OA3_ball hp hνΛ hb hD₂V hVQ hVfin hD₂c hD₂cQ hη₂ hη₂c hη₂V hη₂0
    hη₂1 hη₂D₂ hwmem hs01 hs0hi
  have hmj : ∀ j, ∀ y ∈ (V : Set (Fin n → ℝ)), (m : EReal) ≤ h j y := fun j y hy =>
    (hmL y (hVL hy)).trans (hlow j y (hVQ hy))
  have hmu : ∀ y ∈ (V : Set (Fin n → ℝ)), (m : EReal) ≤ u y := fun y hy =>
    (hmj 0 y hy).trans (hup 0 y (hVQ hy))
  have hUae : ∀ᵐ y ∂(volume.restrict (Q : Set (Fin n → ℝ))), u y = (U y : EReal) := by
    filter_upwards [hfinU] with y hy
    exact (EReal.coe_toReal hy.2 hy.1).symm
  have hUaeV := ae_restrict_of_ae_restrict_of_subset hVQ hUae
  have hbdj : ∀ j, ∫⁻ x in (D₂ : Set (Fin n → ℝ)), ‖G j x‖ₑ ^ s0 ≤ M := by
    intro j
    refine hball (h j) (G j) (hmj j) ?_ (fun k => hcapj j k)
    filter_upwards [hUaeV, ae_restrict_mem V.isOpen.measurableSet] with y hy hyV
    rw [← hy]
    exact hup j y (hVQ hyV)
  have hbdu : ∫⁻ x in (D₂ : Set (Fin n → ℝ)), ‖Gu x‖ₑ ^ s0 ≤ M :=
    hball u Gu hmu (hUaeV.mono fun y hy => hy.le) (fun k => hcapu k)
  -- structure on `V`
  have hcarV : IsCaratheodory V b :=
    ⟨fun z => (hb.2.1.1 z).mono_measure (Measure.restrict_mono hVQ le_rfl),
      ae_restrict_of_ae_restrict_of_subset hVQ hb.2.1.2⟩
  have hstV := ae_restrict_of_ae_restrict_of_subset hVQ hb.2.2
  have hmV := ae_restrict_of_ae_restrict_of_subset hVQ hm
  have hgrowthV : ∀ᵐ x ∂(volume.restrict (V : Set (Fin n → ℝ))), ∀ ξ : Fin n → ℝ,
      len (b x ξ) ≤ Λ * len ξ ^ (p - 1) := hstV.mono fun x hx ξ => (hx ξ).2
  -- the bound of `∇η₁`
  have hD1c : Continuous fun x => len (fun i => fderiv ℝ η₁ x (Pi.single i 1)) :=
    PLaplace.continuous_len.comp (continuous_pi fun i =>
      (hη₁.continuous_fderiv (by simp)).clm_apply continuous_const)
  have hD1s : HasCompactSupport fun x => len (fun i => fderiv ℝ η₁ x (Pi.single i 1)) := by
    refine (hη₁c.fderiv ℝ).mono fun x hx h0 => hx ?_
    simp [h0, len, dot]
  obtain ⟨C1, hC1⟩ := hD1c.bounded_above_of_compact_support hD1s
  have hC1' : ∀ x, len (fun i => fderiv ℝ η₁ x (Pi.single i 1)) ≤ C1 := fun x =>
    (Real.le_norm_self _).trans (hC1 x)
  have hη₁z : ∀ x, x ∉ (D₂ : Set (Fin n → ℝ)) →
      len (fun i => fderiv ℝ η₁ x (Pi.single i 1)) = 0 := by
    intro x hx
    have h0 : fderiv ℝ η₁ x = 0 :=
      image_eq_zero_of_notMem_tsupport fun h => hx (hη₁D₂ (tsupport_fderiv_subset ℝ h))
    simp [h0, len, dot]
  set Cz : ℝ≥0∞ := ENNReal.ofReal (C1 * Λ) * (2 * volume (D₂ : Set (Fin n → ℝ)) +
    ENNReal.ofReal ((n : ℝ) ^ s0) * (M + M)) with hCz_def
  have hCz : Cz ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.add_ne_top.2
      ⟨ENNReal.mul_ne_top (by norm_num) hD₂fin, ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (ENNReal.add_ne_top.2 ⟨hMtop.ne, hMtop.ne⟩)⟩)
  have hGum : AEMeasurable (fun x => ‖Gu x‖ₑ ^ s0) (volume.restrict (D₂ : Set (Fin n → ℝ))) :=
    (hGus.2.1 D₂ hD₂c hD₂cQ).aestronglyMeasurable.eNorm.pow_const s0
  -- convergence of the cap gradients on `D`, for every integer level
  have hcapconv : ∀ k : ℕ, TendstoInMeasure (volume.restrict (D : Set (Fin n → ℝ)))
      (fun j x => if h j x < ((k : ℝ) : EReal) then G j x else 0) atTop
      (fun x => if u x < ((k : ℝ) : EReal) then Gu x else 0) := by
    intro k
    have hwS := hcapu (k : ℝ)
    have hvS := fun j => hcapj j (k : ℝ)
    refine OA3_capConv hDV hDfin hp2 hνΛ.1 hΛ0 hcarV hstV hmV
      (PLaplace.isSupersolution_mono hwS hVQ) (fun j => PLaplace.isSupersolution_mono (hvS j) hVQ)
      (fun j x hx => EReal.toReal_le_toReal (min_le_min_right _ (hup j x (hVQ hx)))
        (OA3_cap_ne_bot (hmj j x hx)) OA3_cap_ne_top)
      (hwS.2.1.1 V hVc hVcQ).aestronglyMeasurable
      (fun j => ((hvS j).2.1.1 V hVc hVcQ).aestronglyMeasurable)
      (hwS.2.1.2.1 V hVc hVcQ).aestronglyMeasurable
      (fun j => ((hvS j).2.1.2.1 V hVc hVcQ).aestronglyMeasurable)
      (fun x hx => (EReal.tendsto_toReal OA3_cap_ne_top (OA3_cap_ne_bot (hmu x hx))).comp
        ((hlim x (hVQ hx)).min tendsto_const_nhds))
      hη₁ hη₁c hη₁V hη₁0 hη₁D (fun j => ?_) hCz (fun j => ?_)
    · exact Integrable.mul_bdd (c := C1)
        ((OA3_lenflux_int hp1 hVfin hcarV hgrowthV (hwS.2.1.2.1 V hVc hVcQ)).add
          (OA3_lenflux_int hp1 hVfin hcarV hgrowthV ((hvS j).2.1.2.1 V hVc hVcQ)))
        hD1c.aestronglyMeasurable (ae_of_all _ hC1)
    · refine (OA3_Zbound D₂.isOpen.measurableSet hD₂V hp1 hΛ0 hs0lo.le hgrowthV hC1' hη₁z
        (fun x => OA3_norm_ite_le _ _) (fun x => OA3_norm_ite_le _ _) hGum).trans ?_
      rw [hCz_def]
      gcongr
      exact hbdj j
  -- removing the cap
  have h1c : (1 : ℝ) < (n : ℝ) * (p - 1) / ((n : ℝ) - p) := by
    rw [lt_div_iff₀ hpn]
    nlinarith
  have hUD : MemLp U (ENNReal.ofReal 1) (volume.restrict (D : Set (Fin n → ℝ))) :=
    hmomU 1 one_pos h1c D hDc hDcQ
  have hUD1 := hUD
  rw [ENNReal.ofReal_one, memLp_one_iff_integrable] at hUD1
  have hgrad := OA3_gradConv hcapconv (fun j x hx => hup j x (hDQ hx))
    (ae_restrict_of_ae_restrict_of_subset hDQ hUae) hUD.aestronglyMeasurable.aemeasurable
    hUD1.2.ne
  exact OA3_fluxConv hDQ hDfin hp1 hΛ0 hb.2.1 (hb.2.2.mono fun x hx ξ => (hx ξ).2)
    (fun j => ((hGs j).2.1 D hDc hDcQ).aestronglyMeasurable) hgrad hs0lo hMtop.ne
    (fun j => (lintegral_mono_set hDD₂).trans (hbdj j)) hφ hφc hKD

end PLaplace

end
