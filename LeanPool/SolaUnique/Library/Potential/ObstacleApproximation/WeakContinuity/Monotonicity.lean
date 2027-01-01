/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Library.Positive.Weak.Defs
public import Mathlib.Topology.MetricSpace.Sequences
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import LeanPool.SolaUnique.Library.Common.Potential.LevelEnergy

/-!
# Testing ordered supersolutions

Testing with a clipped difference bounds the monotonicity defect.
The defect estimate and smooth cutoffs give the subsequence criterion
for convergence in measure.
-/

public section

open MeasureTheory Filter Topology
open scoped ContDiff

namespace PLaplace

open Metric _root_.PLaplace.Positive
open scoped Convolution ENNReal NNReal Manifold

/-! ### Testing two ordered supersolutions against their clipped difference -/

theorem OA3_dot_lin {n : ℕ} (a u w : Fin n → ℝ) (c e f : ℝ) :
    dot a (c • (e • u) + f • w) = c * e * dot a u + f * dot a w := by
  unfold dot
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem OA3_sub_dot {n : ℕ} (a c w : Fin n → ℝ) : dot a w - dot c w = dot (a - c) w := by
  unfold dot
  rw [← Finset.sum_sub_distrib]
  simp [sub_mul]

theorem OA3_len_sub_le {n : ℕ} (a c : Fin n → ℝ) : len (a - c) ≤ len a + len c := by
  rw [← PLaplace.norm_symm_eq_len, ← PLaplace.norm_symm_eq_len, ← PLaplace.norm_symm_eq_len,
      map_sub]
  exact norm_sub_le _ _

theorem OA3_memSobolevLoc_sub {n : ℕ} {Q : TopologicalSpace.Opens (Fin n → ℝ)} {r : ℝ}
    {hr : 1 ≤ r} {w v : (Fin n → ℝ) → ℝ} {H Hv : (Fin n → ℝ) → (Fin n → ℝ)}
    (h1 : MemSobolevLoc Q r hr w H) (h2 : MemSobolevLoc Q r hr v Hv) :
    MemSobolevLoc Q r hr (fun x => w x - v x) (fun x => H x - Hv x) := by
  refine ⟨fun V hc hV => (h1.1 V hc hV).sub (h2.1 V hc hV),
    fun V hc hV => (h1.2.1 V hc hV).sub (h2.2.1 V hc hV), fun i φ hφ hφc hφQ => ?_⟩
  obtain ⟨a1, a2, a3⟩ := h1.2.2 i φ hφ hφc hφQ
  obtain ⟨b1, b2, b3⟩ := h2.2.2 i φ hφ hφc hφQ
  have e1 : (fun x => (w x - v x) * fderiv ℝ φ x (Pi.single i 1)) =
      fun x => w x * fderiv ℝ φ x (Pi.single i 1) - v x * fderiv ℝ φ x (Pi.single i 1) := by
    funext x; ring
  have e2 : (fun x => (H x - Hv x) i * φ x) = fun x => H x i * φ x - Hv x i * φ x := by
    funext x; simp only [Pi.sub_apply]; ring
  refine ⟨?_, ?_, ?_⟩
  · rw [e1]; exact a1.sub b1
  · rw [e2]; exact a2.sub b2
  · rw [e1, e2, integral_sub a1 b1, integral_sub a2 b2, a3, b3]
    ring

/-- The sign of a supersolution against a nonnegative `W^{1,p}_loc` test vanishing off the compact
support of a smooth cutoff. -/
theorem OA3_sign_jet {n : ℕ} {V : TopologicalSpace.Opens (Fin n → ℝ)} {p Λ : ℝ} (hp1 : 1 < p)
    {b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    (hgrowth : ∀ᵐ x ∂(volume.restrict (V : Set (Fin n → ℝ))), ∀ ξ : Fin n → ℝ,
      len (b x ξ) ≤ Λ * len ξ ^ (p - 1))
    {w : (Fin n → ℝ) → ℝ} {H : (Fin n → ℝ) → (Fin n → ℝ)} (hw : IsSupersolution V p b w H)
    {η : (Fin n → ℝ) → ℝ} (hηc : HasCompactSupport η)
    (hηV : tsupport η ⊆ (V : Set (Fin n → ℝ)))
    {ψ : (Fin n → ℝ) → ℝ} {Ψ : (Fin n → ℝ) → (Fin n → ℝ)}
    (hψ : MemSobolevLoc V p hp1.le ψ Ψ) (hψ0 : ∀ x, 0 ≤ ψ x)
    (hψK : ∀ x, x ∉ tsupport η → ψ x = 0) (hΨK : ∀ x, x ∉ tsupport η → Ψ x = 0) :
    Integrable (fun x => dot (b x (H x)) (Ψ x)) (volume.restrict (V : Set (Fin n → ℝ))) ∧
      0 ≤ ∫ x in (V : Set (Fin n → ℝ)), dot (b x (H x)) (Ψ x) := by
  have hpm : 0 < p - 1 := sub_pos.2 hp1
  obtain ⟨_, hvG, hsignG⟩ := hw
  have hK : IsCompact (tsupport η) := hηc
  obtain ⟨d₀, hd₀, hd₀Q⟩ := hK.exists_thickening_subset_open V.isOpen hηV
  have hd : 0 < d₀ / 2 := half_pos hd₀
  have hVQ : closure (thickening (d₀ / 2) (tsupport η)) ⊆ (V : Set (Fin n → ℝ)) :=
    (closure_thickening_subset_cthickening _ _).trans
      ((cthickening_subset_thickening' hd₀ (half_lt_self hd₀) _).trans hd₀Q)
  have hdQ : thickening (d₀ / 2) (tsupport η) ⊆ (V : Set (Fin n → ℝ)) :=
    subset_closure.trans hVQ
  have hVc : IsCompact (closure (thickening (d₀ / 2) (tsupport η))) :=
    hK.cthickening.of_isClosed_subset isClosed_closure (closure_thickening_subset_cthickening _ _)
  have hVm : MeasurableSet (thickening (d₀ / 2) (tsupport η)) := isOpen_thickening.measurableSet
  have hKT : tsupport η ⊆ thickening (d₀ / 2) (tsupport η) := self_subset_thickening hd _
  let W : TopologicalSpace.Opens (Fin n → ℝ) :=
    ⟨thickening (d₀ / 2) (tsupport η), isOpen_thickening⟩
  have hP1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hp1.le
  have hφm := PLaplace.memLp_of_restrict hVm (hψ.1 W hVc hVQ) fun x hx => hψK x fun h => hx (hKT h)
  have hΦm := PLaplace.memLp_of_restrict hVm (hψ.2.1 W hVc hVQ) fun x hx => hΨK x fun h => hx
      (hKT h)
  have hGV : MemLp H (ENNReal.ofReal p) (volume.restrict (thickening (d₀ / 2) (tsupport η))) :=
    hvG.2.1 W hVc hVQ
  have hlenV : MemLp (fun x => len (H x)) (ENNReal.ofReal p)
      (volume.restrict (thickening (d₀ / 2) (tsupport η))) := PLaplace.memLp_len hGV
  have hgV : MemLp (fun x => Λ * len (H x) ^ (p - 1)) (ENNReal.ofReal (p / (p - 1)))
      (volume.restrict (thickening (d₀ / 2) (tsupport η))) := by
    have h := hlenV.norm_rpow_div (q := ENNReal.ofReal (p - 1))
      (.inr (ENNReal.ofReal_pos.2 (by linarith)).ne') ENNReal.ofReal_ne_top
    have e1 : (fun x => ‖len (H x)‖ ^ (ENNReal.ofReal (p - 1)).toReal) =
        fun x => len (H x) ^ (p - 1) := by
      funext x
      rw [ENNReal.toReal_ofReal hpm.le, Real.norm_of_nonneg (PLaplace.len_nonneg _)]
    rw [e1, ← ENNReal.ofReal_div_of_pos hpm] at h
    exact h.const_mul Λ
  have hg : MemLp ((thickening (d₀ / 2) (tsupport η)).indicator
      fun x => Λ * len (H x) ^ (p - 1)) (ENNReal.ofReal (p / (p - 1))) volume :=
    (memLp_indicator_iff_restrict hVm.nullMeasurableSet).2 hgV
  have hβ : ∀ᵐ x ∂(volume.restrict (V : Set (Fin n → ℝ))),
      x ∈ thickening (d₀ / 2) (tsupport η) → len (b x (H x)) ≤
        (thickening (d₀ / 2) (tsupport η)).indicator
          (fun x => Λ * len (H x) ^ (p - 1)) x := by
    filter_upwards [hgrowth] with x hx hxV
    rw [Set.indicator_of_mem hxV]
    exact hx (H x)
  exact PLaplace.integral_dot_signedPower_nonneg hp1 hK hd hdQ hψ0 hψK hΨK hψ.2.2
      (hφm.locallyIntegrable hP1) hΦm hg hβ hsignG

/-- Two ordered supersolutions `v ≤ w` tested against `η min(w - v, ε)` and `η (ε - min(w - v, ε))`:
the monotonicity integrand on `{w - v < ε}` has integral `O(ε)`. -/
theorem OA3_key {n : ℕ} {V : TopologicalSpace.Opens (Fin n → ℝ)} {p Λ : ℝ} (hp1 : 1 < p)
    {b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    (hgrowth : ∀ᵐ x ∂(volume.restrict (V : Set (Fin n → ℝ))), ∀ ξ : Fin n → ℝ,
      len (b x ξ) ≤ Λ * len ξ ^ (p - 1))
    (hmono : ∀ᵐ x ∂(volume.restrict (V : Set (Fin n → ℝ))), ∀ ξ ζ : Fin n → ℝ,
      0 ≤ dot (b x ξ - b x ζ) (ξ - ζ))
    {w v : (Fin n → ℝ) → ℝ} {H Hv : (Fin n → ℝ) → (Fin n → ℝ)}
    (hw : IsSupersolution V p b w H) (hv : IsSupersolution V p b v Hv)
    (hvw : ∀ x ∈ (V : Set (Fin n → ℝ)), v x ≤ w x)
    {η : (Fin n → ℝ) → ℝ} (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
    (hηV : tsupport η ⊆ (V : Set (Fin n → ℝ))) (hη0 : ∀ x, 0 ≤ η x) {ε : ℝ} (hε : 0 < ε)
    (hI : Integrable (fun x => (len (b x (H x)) + len (b x (Hv x))) *
      len (fun i => fderiv ℝ η x (Pi.single i 1))) (volume.restrict (V : Set (Fin n → ℝ)))) :
    ∫⁻ x in (V : Set (Fin n → ℝ)), ENNReal.ofReal (η x * deriv (fun t : ℝ => min t ε)
        (w x - v x) * dot (b x (H x) - b x (Hv x)) (H x - Hv x)) ≤
      ENNReal.ofReal (2 * ε * ∫ x in (V : Set (Fin n → ℝ)),
        (len (b x (H x)) + len (b x (Hv x))) * len (fun i => fderiv ℝ η x (Pi.single i 1))) := by
  have hw' := hw
  have hv' := hv
  obtain ⟨_, hwS, hwT⟩ := hw'
  obtain ⟨_, hvS, hvT⟩ := hv'
  have hd := OA3_memSobolevLoc_sub (hr := hp1.le) hwS hvS
  set F : ℝ → ℝ := fun t => min t ε with hF_def
  set F₂ : ℝ → ℝ := fun t => ε - min t ε with hF₂_def
  have hF : LipschitzWith 1 F := LipschitzWith.id.min_const ε
  have hF₂ : LipschitzWith (0 + 1) F₂ := (LipschitzWith.const ε).sub hF
  have hFm : Monotone F := fun a c h => min_le_min_right ε h
  have hF₂d : ∀ t, deriv F₂ t = -deriv F t := fun t => deriv_const_sub ε
  have hT := lipschitz_comp_locJet hp1.le hd hF
  have hT₂ := lipschitz_comp_locJet hp1.le hd hF₂
  have hφ₁ := PLaplace.smooth_mul_locJet hT hη hηc
  have hφ₂ := PLaplace.smooth_mul_locJet hT₂ hη hηc
  have hηx : ∀ x, x ∉ tsupport η → η x = 0 := fun x hx => image_eq_zero_of_notMem_tsupport hx
  have hDηx : ∀ x, x ∉ tsupport η → (fun i => fderiv ℝ η x (Pi.single i 1)) = 0 := by
    intro x hx
    have h1 : fderiv ℝ η x = 0 :=
      image_eq_zero_of_notMem_tsupport fun h => hx (tsupport_fderiv_subset ℝ h)
    funext i
    simp [h1]
  have hφ₁0 : ∀ x, 0 ≤ η x * (F ∘ fun x => w x - v x) x := by
    intro x
    by_cases hx : x ∈ tsupport η
    · have := hvw x (hηV hx)
      exact mul_nonneg (hη0 x) (le_min (by linarith) hε.le)
    · rw [hηx x hx, zero_mul]
  have hφ₂0 : ∀ x, 0 ≤ η x * (F₂ ∘ fun x => w x - v x) x := fun x =>
    mul_nonneg (hη0 x) (by
      change 0 ≤ ε - min (w x - v x) ε
      linarith [min_le_right (w x - v x) ε])
  have hK1 : ∀ x, x ∉ tsupport η → η x * (F ∘ fun x => w x - v x) x = 0 := fun x hx => by
    rw [hηx x hx, zero_mul]
  have hK2 : ∀ x, x ∉ tsupport η → η x * (F₂ ∘ fun x => w x - v x) x = 0 := fun x hx => by
    rw [hηx x hx, zero_mul]
  have hK1' : ∀ x, x ∉ tsupport η → (η x • (deriv F (w x - v x) • (H x - Hv x)) +
      (F ∘ fun x => w x - v x) x • fun i => fderiv ℝ η x (Pi.single i 1)) = 0 := fun x hx => by
    rw [hηx x hx, hDηx x hx]
    simp
  have hK2' : ∀ x, x ∉ tsupport η → (η x • (deriv F₂ (w x - v x) • (H x - Hv x)) +
      (F₂ ∘ fun x => w x - v x) x • fun i => fderiv ℝ η x (Pi.single i 1)) = 0 := fun x hx => by
    rw [hηx x hx, hDηx x hx]
    simp
  have s1 := OA3_sign_jet hp1 hgrowth hw hηc hηV hφ₁ hφ₁0 hK1 hK1'
  have s2 := OA3_sign_jet hp1 hgrowth hv hηc hηV hφ₁ hφ₁0 hK1 hK1'
  have s3 := OA3_sign_jet hp1 hgrowth hw hηc hηV hφ₂ hφ₂0 hK2 hK2'
  have t1 := (hwT η hη hηc hηV hη0).1
  -- pointwise identities
  have e2 : ∀ x, dot (b x (H x)) (η x • (deriv F₂ (w x - v x) • (H x - Hv x)) +
      (F₂ ∘ fun x => w x - v x) x • fun i => fderiv ℝ η x (Pi.single i 1)) =
      ε * dot (b x (H x)) (fun i => fderiv ℝ η x (Pi.single i 1)) -
        dot (b x (H x)) (η x • (deriv F (w x - v x) • (H x - Hv x)) +
          (F ∘ fun x => w x - v x) x • fun i => fderiv ℝ η x (Pi.single i 1)) := by
    intro x
    rw [OA3_dot_lin, OA3_dot_lin, hF₂d]
    simp only [Function.comp_apply, hF₂_def, hF_def]
    ring
  have hint2 : ∫ x in (V : Set (Fin n → ℝ)), dot (b x (H x))
      (η x • (deriv F₂ (w x - v x) • (H x - Hv x)) +
        (F₂ ∘ fun x => w x - v x) x • fun i => fderiv ℝ η x (Pi.single i 1)) =
      ε * (∫ x in (V : Set (Fin n → ℝ)), dot (b x (H x)) (fun i => fderiv ℝ η x (Pi.single i 1)))
        - ∫ x in (V : Set (Fin n → ℝ)), dot (b x (H x))
          (η x • (deriv F (w x - v x) • (H x - Hv x)) +
            (F ∘ fun x => w x - v x) x • fun i => fderiv ℝ η x (Pi.single i 1)) := by
    rw [integral_congr_ae (ae_of_all _ e2), integral_sub (t1.const_mul ε) s1.1,
      integral_const_mul]
  have hZ : ∀ᵐ x ∂(volume.restrict (V : Set (Fin n → ℝ))),
      dot (b x (H x)) (fun i => fderiv ℝ η x (Pi.single i 1)) ≤
        (len (b x (H x)) + len (b x (Hv x))) * len (fun i => fderiv ℝ η x (Pi.single i 1)) :=
    ae_of_all _ fun x => (PLaplace.dot_le _ _).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (PLaplace.len_nonneg _)) (PLaplace.len_nonneg _))
  have hDη : (∫ x in (V : Set (Fin n → ℝ)), dot (b x (H x))
      (fun i => fderiv ℝ η x (Pi.single i 1))) ≤ ∫ x in (V : Set (Fin n → ℝ)),
        (len (b x (H x)) + len (b x (Hv x))) * len (fun i => fderiv ℝ η x (Pi.single i 1)) :=
    integral_mono_ae t1 hI hZ
  -- the integrated inequality for `A = (b(H) - b(Hv)) · Φ₁`
  have hA : (∫ x in (V : Set (Fin n → ℝ)), (dot (b x (H x))
      (η x • (deriv F (w x - v x) • (H x - Hv x)) +
        (F ∘ fun x => w x - v x) x • fun i => fderiv ℝ η x (Pi.single i 1)) -
      dot (b x (Hv x)) (η x • (deriv F (w x - v x) • (H x - Hv x)) +
        (F ∘ fun x => w x - v x) x • fun i => fderiv ℝ η x (Pi.single i 1)))) ≤
      ε * ∫ x in (V : Set (Fin n → ℝ)),
        (len (b x (H x)) + len (b x (Hv x))) * len (fun i => fderiv ℝ η x (Pi.single i 1)) := by
    rw [integral_sub s1.1 s2.1]
    have := s3.2
    rw [hint2] at this
    have := mul_le_mul_of_nonneg_left hDη hε.le
    linarith [s2.2]
  -- pointwise comparison
  have hpt : ∀ᵐ x ∂(volume.restrict (V : Set (Fin n → ℝ))),
      0 ≤ η x * deriv F (w x - v x) * dot (b x (H x) - b x (Hv x)) (H x - Hv x) ∧
      η x * deriv F (w x - v x) * dot (b x (H x) - b x (Hv x)) (H x - Hv x) ≤
        (dot (b x (H x)) (η x • (deriv F (w x - v x) • (H x - Hv x)) +
          (F ∘ fun x => w x - v x) x • fun i => fderiv ℝ η x (Pi.single i 1)) -
        dot (b x (Hv x)) (η x • (deriv F (w x - v x) • (H x - Hv x)) +
          (F ∘ fun x => w x - v x) x • fun i => fderiv ℝ η x (Pi.single i 1))) +
        ε * ((len (b x (H x)) + len (b x (Hv x))) *
          len (fun i => fderiv ℝ η x (Pi.single i 1))) := by
    filter_upwards [hmono, ae_restrict_mem V.isOpen.measurableSet] with x hx hxV
    have hE0 : 0 ≤ η x * deriv F (w x - v x) * dot (b x (H x) - b x (Hv x)) (H x - Hv x) :=
      mul_nonneg (mul_nonneg (hη0 x) hFm.deriv_nonneg) (hx _ _)
    refine ⟨hE0, ?_⟩
    rw [OA3_dot_lin, OA3_dot_lin]
    have hT0 : 0 ≤ (F ∘ fun x => w x - v x) x := by
      have := hvw x hxV
      exact le_min (by linarith) hε.le
    have hTε : (F ∘ fun x => w x - v x) x ≤ ε := min_le_right _ _
    have hdd : -dot (b x (H x) - b x (Hv x)) (fun i => fderiv ℝ η x (Pi.single i 1)) ≤
        (len (b x (H x)) + len (b x (Hv x))) * len (fun i => fderiv ℝ η x (Pi.single i 1)) := by
      have h1 := PLaplace.dot_le (b x (Hv x) - b x (H x)) (fun i => fderiv ℝ η x (Pi.single i 1))
      have h2 : dot (b x (Hv x) - b x (H x)) (fun i => fderiv ℝ η x (Pi.single i 1)) =
          -dot (b x (H x) - b x (Hv x)) (fun i => fderiv ℝ η x (Pi.single i 1)) := by
        rw [← OA3_sub_dot, ← OA3_sub_dot]
        ring
      rw [h2] at h1
      refine h1.trans (mul_le_mul_of_nonneg_right ?_ (PLaplace.len_nonneg _))
      linarith [OA3_len_sub_le (b x (Hv x)) (b x (H x))]
    have hX0 : 0 ≤ (len (b x (H x)) + len (b x (Hv x))) *
        len (fun i => fderiv ℝ η x (Pi.single i 1)) :=
      mul_nonneg (add_nonneg (PLaplace.len_nonneg _) (PLaplace.len_nonneg _))
          (PLaplace.len_nonneg _)
    have hsub := OA3_sub_dot (b x (H x)) (b x (Hv x)) (H x - Hv x)
    have hsub2 := OA3_sub_dot (b x (H x)) (b x (Hv x)) (fun i => fderiv ℝ η x (Pi.single i 1))
    have key : -((F ∘ fun x => w x - v x) x *
        dot (b x (H x) - b x (Hv x)) (fun i => fderiv ℝ η x (Pi.single i 1))) ≤
        ε * ((len (b x (H x)) + len (b x (Hv x))) *
          len (fun i => fderiv ℝ η x (Pi.single i 1))) := by
      have := mul_le_mul_of_nonneg_left hdd hT0
      nlinarith
    have eE : η x * deriv F (w x - v x) * dot (b x (H x) - b x (Hv x)) (H x - Hv x) =
        η x * deriv F (w x - v x) * dot (b x (H x)) (H x - Hv x) -
          η x * deriv F (w x - v x) * dot (b x (Hv x)) (H x - Hv x) := by
      rw [← hsub]; ring
    have eT : (F ∘ fun x => w x - v x) x *
        dot (b x (H x) - b x (Hv x)) (fun i => fderiv ℝ η x (Pi.single i 1)) =
        (F ∘ fun x => w x - v x) x * dot (b x (H x)) (fun i => fderiv ℝ η x (Pi.single i 1)) -
        (F ∘ fun x => w x - v x) x * dot (b x (Hv x)) (fun i => fderiv ℝ η x (Pi.single i 1)) := by
      rw [← hsub2]; ring
    linarith [eE, eT, key]
  have hint3 : Integrable (fun x => (dot (b x (H x)) (η x • (deriv F (w x - v x) • (H x - Hv x)) +
        (F ∘ fun x => w x - v x) x • fun i => fderiv ℝ η x (Pi.single i 1)) -
      dot (b x (Hv x)) (η x • (deriv F (w x - v x) • (H x - Hv x)) +
        (F ∘ fun x => w x - v x) x • fun i => fderiv ℝ η x (Pi.single i 1))) +
      ε * ((len (b x (H x)) + len (b x (Hv x))) *
        len (fun i => fderiv ℝ η x (Pi.single i 1)))) (volume.restrict (V : Set (Fin n → ℝ))) :=
    (s1.1.sub s2.1).add (hI.const_mul ε)
  calc ∫⁻ x in (V : Set (Fin n → ℝ)), ENNReal.ofReal (η x * deriv F (w x - v x) *
          dot (b x (H x) - b x (Hv x)) (H x - Hv x))
      ≤ ∫⁻ x in (V : Set (Fin n → ℝ)), ENNReal.ofReal
          ((dot (b x (H x)) (η x • (deriv F (w x - v x) • (H x - Hv x)) +
            (F ∘ fun x => w x - v x) x • fun i => fderiv ℝ η x (Pi.single i 1)) -
          dot (b x (Hv x)) (η x • (deriv F (w x - v x) • (H x - Hv x)) +
            (F ∘ fun x => w x - v x) x • fun i => fderiv ℝ η x (Pi.single i 1))) +
          ε * ((len (b x (H x)) + len (b x (Hv x))) *
            len (fun i => fderiv ℝ η x (Pi.single i 1)))) :=
        lintegral_mono_ae (hpt.mono fun x hx => ENNReal.ofReal_le_ofReal hx.2)
    _ = ENNReal.ofReal (∫ x in (V : Set (Fin n → ℝ)),
          ((dot (b x (H x)) (η x • (deriv F (w x - v x) • (H x - Hv x)) +
            (F ∘ fun x => w x - v x) x • fun i => fderiv ℝ η x (Pi.single i 1)) -
          dot (b x (Hv x)) (η x • (deriv F (w x - v x) • (H x - Hv x)) +
            (F ∘ fun x => w x - v x) x • fun i => fderiv ℝ η x (Pi.single i 1))) +
          ε * ((len (b x (H x)) + len (b x (Hv x))) *
            len (fun i => fderiv ℝ η x (Pi.single i 1))))) :=
        (ofReal_integral_eq_lintegral_ofReal hint3
          (hpt.mono fun x hx => hx.1.trans hx.2)).symm
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        have hsplit := integral_add (s1.1.sub s2.1) (hI.const_mul ε)
        rw [integral_const_mul] at hsplit
        simp only [Pi.sub_apply] at hsplit
        linarith [hsplit, hA]

/-! ### From the monotonicity gap to convergence -/

theorem OA3_dot_sub_sub {n : ℕ} (a c u w : Fin n → ℝ) :
    dot (a - c) (u - w) = dot a u - dot a w - dot c u + dot c w := by
  unfold dot
  simp only [Pi.sub_apply, mul_sub, sub_mul, Finset.sum_sub_distrib]
  ring

/-- For a continuous, coercive, growth-bounded and strictly monotone vector field `B`, vectors
`ξ j` with `(B ζ - B (ξ j)) · (ζ - ξ j) → 0` converge to `ζ`. -/
theorem OA3_tendsto_of_gap {n : ℕ} {p ν Λ : ℝ} (hp : 2 ≤ p) (hν : 0 < ν) (hΛ : 0 ≤ Λ)
    {B : (Fin n → ℝ) → (Fin n → ℝ)} (hBc : Continuous B)
    (hcoer : ∀ ξ, ν * len ξ ^ p ≤ dot (B ξ) ξ) (hgrow : ∀ ξ, len (B ξ) ≤ Λ * len ξ ^ (p - 1))
    (hstrict : ∀ ξ η : Fin n → ℝ, ξ ≠ η → 0 < dot (B ξ - B η) (ξ - η))
    {ζ : Fin n → ℝ} {ξ : ℕ → Fin n → ℝ}
    (he : Tendsto (fun j => dot (B ζ - B (ξ j)) (ζ - ξ j)) atTop (𝓝 0)) :
    Tendsto ξ atTop (𝓝 ζ) := by
  have hcont : Continuous fun y => dot (B ζ - B y) (ζ - y) := by
    unfold dot
    exact continuous_finsetSum _ fun i _ =>
      ((continuous_apply i).comp (continuous_const.sub hBc)).mul
        ((continuous_apply i).comp (continuous_const.sub continuous_id))
  set c1 := len ζ ^ (p - 1) with hc1
  set c2 := len ζ with hc2
  have hc10 : 0 ≤ c1 := Real.rpow_nonneg (PLaplace.len_nonneg _) _
  have hc20 : 0 ≤ c2 := PLaplace.len_nonneg _
  set R := max 1 ((1 + Λ * c1 + Λ * c2) / ν) with hR
  have hbig : ∀ y, R < len y → 1 ≤ dot (B ζ - B y) (ζ - y) := by
    intro y hy
    set t := len y with ht
    have ht1 : 1 ≤ t := (le_max_left _ _).trans hy.le
    have htν : 1 + Λ * c1 + Λ * c2 ≤ ν * t := by
      have := (le_max_right _ _).trans hy.le
      rw [div_le_iff₀ hν] at this
      linarith
    set T := t ^ (p - 1) with hT
    have hT1 : 1 ≤ T := Real.one_le_rpow ht1 (by linarith)
    have htT : t ≤ T := by
      have := Real.rpow_le_rpow_of_exponent_le ht1 (show (1 : ℝ) ≤ p - 1 by linarith)
      rwa [Real.rpow_one] at this
    have htp : t ^ p = T * t := (PLaplace.rpow_sub_one_mul (by linarith) (by linarith)).symm
    rw [OA3_dot_sub_sub]
    have h1 := hcoer ζ
    have h2 : dot (B ζ) y ≤ Λ * c1 * t :=
      (PLaplace.dot_le _ _).trans (mul_le_mul_of_nonneg_right (hgrow ζ) (by linarith))
    have h3 : dot (B y) ζ ≤ Λ * T * c2 :=
      (PLaplace.dot_le _ _).trans (mul_le_mul_of_nonneg_right (hgrow y) hc20)
    have h4 := hcoer y
    rw [← ht, htp] at h4
    have h5 : 0 ≤ ν * len ζ ^ p := mul_nonneg hν.le (Real.rpow_nonneg (PLaplace.len_nonneg _) _)
    have h6 : Λ * c1 * t ≤ Λ * c1 * T := mul_le_mul_of_nonneg_left htT (mul_nonneg hΛ hc10)
    have h7 : T * 1 ≤ T * (ν * t - Λ * c1 - Λ * c2) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    nlinarith
  have hev : ∀ᶠ j in atTop, ξ j ∈ Metric.closedBall (0 : Fin n → ℝ) R := by
    filter_upwards [he.eventually (gt_mem_nhds one_pos)] with j hj
    rw [Metric.mem_closedBall, dist_zero_right]
    refine (PLaplace.norm_le_len _).trans ?_
    by_contra hcon
    exact absurd (hbig _ (lt_of_not_ge hcon)) (not_le.2 hj)
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  obtain ⟨a, -, φ, hφ, hlim⟩ := tendsto_subseq_of_frequently_bounded Metric.isBounded_closedBall
    (hns.eventually hev).frequently
  have h1 : Tendsto (fun k => dot (B ζ - B (ξ (ns (φ k)))) (ζ - ξ (ns (φ k)))) atTop
      (𝓝 (dot (B ζ - B a) (ζ - a))) := (hcont.tendsto a).comp hlim
  have h2 : Tendsto (fun k => dot (B ζ - B (ξ (ns (φ k)))) (ζ - ξ (ns (φ k)))) atTop (𝓝 0) :=
    he.comp (hns.comp hφ.tendsto_atTop)
  have h0 := tendsto_nhds_unique h1 h2
  have haζ : a = ζ := by
    by_contra hne
    have := hstrict ζ a (Ne.symm hne)
    linarith
  subst haζ
  exact ⟨φ, hlim⟩

/-! ### Smooth cutoffs and convergence in measure along subsequences -/

theorem OA3_cutoff {n : ℕ} {K : Set (Fin n → ℝ)} (hK : IsCompact K) {r R : ℝ} (hr : 0 ≤ r)
    (hrR : r < R) :
    ∃ η : (Fin n → ℝ) → ℝ, ContDiff ℝ ∞ η ∧ HasCompactSupport η ∧
      tsupport η ⊆ cthickening R K ∧ (∀ x, 0 ≤ η x) ∧ (∀ x, η x ≤ 1) ∧
      ∀ x ∈ cthickening r K, η x = 1 := by
  have hR : 0 < R := lt_of_le_of_lt hr hrR
  obtain ⟨f, hf0, hf1, hf01⟩ := exists_contMDiffMap_zero_one_of_isClosed
    𝓘(ℝ, Fin n → ℝ) (n := ⊤) isOpen_thickening.isClosed_compl isClosed_cthickening
    (Set.disjoint_compl_left_iff_subset.2 (cthickening_subset_thickening' hR hrR K))
  have hsupp : tsupport f ⊆ cthickening R K := by
    refine closure_minimal (fun x hx => ?_) isClosed_cthickening
    by_contra h
    exact hx (hf0 fun h' => h (thickening_subset_cthickening _ _ h'))
  exact ⟨f, contMDiff_iff_contDiff.1 f.contMDiff,
    hK.cthickening.of_isClosed_subset (isClosed_tsupport _) hsupp, hsupp,
    fun x => (hf01 x).1, fun x => (hf01 x).2, fun x hx => hf1 hx⟩

theorem OA3_inMeasure_of_subseq {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {μ : Measure α} [IsFiniteMeasure μ] {f : ℕ → α → E} {g : α → E}
    (hf : ∀ j, AEStronglyMeasurable (f j) μ)
    (h : ∀ ns : ℕ → ℕ, Tendsto ns atTop atTop → ∃ ms : ℕ → ℕ,
      ∀ᵐ x ∂μ, Tendsto (fun i => f (ns (ms i)) x) atTop (𝓝 (g x))) :
    TendstoInMeasure μ f atTop g := by
  intro δ hδ
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  obtain ⟨ms, hms⟩ := h ns hns
  exact ⟨ms, tendstoInMeasure_of_tendsto_ae (fun i => hf (ns (ms i))) hms δ hδ⟩

end PLaplace

end
