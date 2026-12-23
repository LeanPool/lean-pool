/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Library.Sobolev.BallEmbedding.Defs
public import LeanPool.SolaUnique.Library.Common.Potential.LevelEnergy

/-!
# The logarithmic chain rule

Euclidean ball identities and an approximation argument give the weak
gradient of `log (v + δ)` and the cutoff used in its oscillation bound.
-/

public section

open MeasureTheory
open scoped ContDiff

namespace PLaplace.Positive

open Set Filter Topology Metric
open scoped Convolution ENNReal

/-! ### Euclidean length and balls -/

/-- The Euclidean length is the norm of the corresponding Euclidean vector. -/
theorem Z3_len_eq_norm {n : ℕ} (z : Fin n → ℝ) :
    len z = ‖(EuclideanSpace.equiv (Fin n) ℝ).symm z‖ := by
  rw [EuclideanSpace.norm_eq]
  unfold len dot
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [sq]

/-- Closed Euclidean balls are closed. -/
theorem Z3_isClosed_lenBall {n : ℕ} (z : Fin n → ℝ) (R : ℝ) :
    IsClosed {y : Fin n → ℝ | len (y - z) ≤ R} :=
  isClosed_le (PLaplace.continuous_len.comp (continuous_id.sub continuous_const)) continuous_const

/-- The closure of an open Euclidean ball lies in the closed one. -/
theorem Z3_closure_euclidBall_subset {n : ℕ} (z : Fin n → ℝ) (R : ℝ) :
    closure (euclidBall z R : Set (Fin n → ℝ)) ⊆ {y | len (y - z) ≤ R} :=
  closure_minimal (fun y hy => by
    have h : len (y - z) < R := hy
    change len (y - z) ≤ R
    exact h.le) (Z3_isClosed_lenBall z R)

/-- The closure of an open Euclidean ball is compact. -/
theorem Z3_isCompact_closure_euclidBall {n : ℕ} (z : Fin n → ℝ) (R : ℝ) :
    IsCompact (closure (euclidBall z R : Set (Fin n → ℝ))) :=
  (isCompact_closedBall z R).of_isClosed_subset isClosed_closure
    ((Z3_closure_euclidBall_subset z R).trans fun y hy => by
      rw [mem_closedBall, dist_eq_norm]
      exact (PLaplace.norm_le_len _).trans hy)

theorem Z3_real_volume_ball {n : ℕ} (z : Fin n → ℝ) {s : ℝ} (hs : 0 < s) :
    volume.real (ball z s) = (2 * s) ^ n := by
  rw [measureReal_def, Real.volume_pi_ball z hs, Fintype.card_fin,
    ENNReal.toReal_ofReal (by positivity)]

/-- The open coordinate cube is the supremum-norm ball. -/
theorem Z3_openBox_eq_ball {n : ℕ} (z : Fin n → ℝ) {s : ℝ} (hs : 0 < s) :
    (openBox (fun i => z i - s) (fun i => z i + s) : Set (Fin n → ℝ)) = ball z s := by
  ext y
  simp only [openBox, TopologicalSpace.Opens.coe_mk, Set.mem_pi, Set.mem_univ, true_implies,
    Set.mem_Ioo, mem_ball, dist_pi_lt_iff hs, Real.dist_eq, abs_sub_lt_iff]
  refine ⟨fun h i => ?_, fun h i => ?_⟩
  · obtain ⟨h1, h2⟩ := h i
    constructor <;> linarith
  · obtain ⟨h1, h2⟩ := h i
    constructor <;> linarith

/-- A supremum-norm ball inside another has the smaller radius. -/
theorem Z3_radius_le {n : ℕ} (hn : 1 ≤ n) {z z' : Fin n → ℝ} {s s' : ℝ} (hs : 0 < s)
    (hs' : 0 < s') (h : ball z' s' ⊆ ball z s) : s' ≤ s := by
  by_contra hlt
  rw [not_le] at hlt
  have hmem : ∀ t : ℝ, |t| < s' → (fun i => z' i + t) ∈ ball z s := fun t ht =>
    h (by
      rw [mem_ball, dist_pi_lt_iff hs']
      intro i
      rw [Real.dist_eq]
      simpa using ht)
  have h1 := hmem s (by rw [abs_of_pos hs]; exact hlt)
  have h2 := hmem (-s) (by rw [abs_neg, abs_of_pos hs]; exact hlt)
  rw [mem_ball, dist_pi_lt_iff hs] at h1 h2
  have a1 := h1 ⟨0, hn⟩
  have a2 := h2 ⟨0, hn⟩
  rw [Real.dist_eq, abs_lt] at a1 a2
  linarith [a1.1, a1.2, a2.1, a2.2]

/-! ### Averages -/

/-- The mean oscillation is at most twice the mean deviation from any constant. -/
theorem Z3_osc_le_two {n : ℕ} {s : Set (Fin n → ℝ)} {f : (Fin n → ℝ) → ℝ}
    (hf : IntegrableOn f s) (hs : volume s ≠ ⊤) (hs0 : volume s ≠ 0) (c : ℝ) :
    ⨍ y in s, |f y - ⨍ w in s, f w| ≤ 2 * ⨍ y in s, |f y - c| := by
  have hv : 0 < volume.real s := ENNReal.toReal_pos hs0 hs
  have h1 := PLaplace.abs_average_sub_le hf hs hs0 c
  have hi1 : IntegrableOn (fun y => |f y - ⨍ w in s, f w|) s :=
    (hf.sub (integrableOn_const hs)).abs
  have hi2 : IntegrableOn (fun y => |f y - c|) s := (hf.sub (integrableOn_const hs)).abs
  have hle : ∫ y in s, |f y - ⨍ w in s, f w| ≤
      ∫ y in s, (|f y - c| + |(⨍ w in s, f w) - c|) := by
    refine integral_mono hi1 (hi2.add (integrableOn_const hs)) fun y => ?_
    calc |f y - ⨍ w in s, f w| = |(f y - c) - ((⨍ w in s, f w) - c)| := by ring_nf
      _ ≤ |f y - c| + |(⨍ w in s, f w) - c| := abs_sub _ _
  rw [integral_add hi2 (integrableOn_const hs), setIntegral_const, smul_eq_mul] at hle
  have e2 : ⨍ y in s, |f y - c| = (volume.real s)⁻¹ * ∫ y in s, |f y - c| := by
    rw [setAverage_eq, smul_eq_mul]
  rw [setAverage_eq, smul_eq_mul, e2]
  have h3 : (volume.real s)⁻¹ * ∫ y in s, |f y - ⨍ w in s, f w| ≤
      (volume.real s)⁻¹ * ((∫ y in s, |f y - c|) + volume.real s * |(⨍ w in s, f w) - c|) :=
    mul_le_mul_of_nonneg_left hle (inv_nonneg.2 hv.le)
  rw [mul_add, inv_mul_cancel_left₀ hv.ne'] at h3
  rw [e2] at h1
  linarith

/-- Averages of a nonnegative function over a subset are controlled by the volume ratio. -/
theorem Z3_average_le_of_subset {n : ℕ} {S B : Set (Fin n → ℝ)} {g : (Fin n → ℝ) → ℝ}
    (hSB : S ⊆ B) (hg : IntegrableOn g B) (hg0 : ∀ y, 0 ≤ g y) (hS0 : volume S ≠ 0)
    (hB : volume B ≠ ⊤) :
    ⨍ y in S, g y ≤ (volume.real B / volume.real S) * ⨍ y in B, g y := by
  have hS : volume S ≠ ⊤ := ne_top_of_le_ne_top hB (measure_mono hSB)
  have hVS : 0 < volume.real S := ENNReal.toReal_pos hS0 hS
  have hVB : 0 < volume.real B := lt_of_lt_of_le hVS (measureReal_mono hSB hB)
  rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul]
  have e : volume.real B / volume.real S * ((volume.real B)⁻¹ * ∫ y in B, g y) =
      (volume.real S)⁻¹ * ∫ y in B, g y := by
    field_simp
  rw [e]
  exact mul_le_mul_of_nonneg_left
    (setIntegral_mono_set hg (ae_of_all _ fun y => hg0 y) hSB.eventuallyLE) (inv_nonneg.2 hVS.le)

/-- The overlap estimate in single-ball form: the mean over a subset `S` of `B` lies within
`(|B| / |S|) M` of the mean over `B` when the mean oscillation over `B` is at most `M`. Applied
to the cubes of the cover, all lying in one admissible ball `B*`, it puts every cube mean within
a constant multiple of `M` of the common centre `w_{B*}`. -/
theorem Z3_mean_near_centre {n : ℕ} {S B : Set (Fin n → ℝ)} {f : (Fin n → ℝ) → ℝ}
    (hSB : S ⊆ B) (hf : IntegrableOn f B) (hS0 : volume S ≠ 0) (hB : volume B ≠ ⊤) {K M : ℝ}
    (hK : volume.real B / volume.real S ≤ K) (hM : ⨍ y in B, |f y - ⨍ w in B, f w| ≤ M) :
    |(⨍ y in S, f y) - ⨍ w in B, f w| ≤ K * M := by
  have hS : volume S ≠ ⊤ := ne_top_of_le_ne_top hB (measure_mono hSB)
  have h1 := PLaplace.abs_average_sub_le (hf.mono_set hSB) hS hS0 (⨍ w in B, f w)
  have h2 := Z3_average_le_of_subset (g := fun y => |f y - ⨍ w in B, f w|) hSB
    (hf.sub (integrableOn_const hB)).abs (fun y => abs_nonneg _) hS0 hB
  have h0 : 0 ≤ ⨍ y in B, |f y - ⨍ w in B, f w| := by
    rw [setAverage_eq, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.2 measureReal_nonneg) (integral_nonneg fun y => abs_nonneg _)
  have hK0 : 0 ≤ K := (div_nonneg measureReal_nonneg measureReal_nonneg).trans hK
  calc _ ≤ _ := h1
    _ ≤ _ := h2
    _ ≤ K * M := mul_le_mul hK hM h0 hK0

/-- Averages commute with division by a constant. -/
theorem Z3_average_div {n : ℕ} (s : Set (Fin n → ℝ)) (g : (Fin n → ℝ) → ℝ) (c : ℝ) :
    ⨍ y in s, g y / c = (⨍ y in s, g y) / c := by
  rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul, integral_div, mul_div_assoc]

/-! ### Elementary inequalities -/

theorem Z3_log_sub_le {a b δ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hδ : 0 < δ) :
    |Real.log (a + δ) - Real.log (b + δ)| ≤ |a - b| / δ := by
  wlog hab : b ≤ a generalizing a b
  · rw [abs_sub_comm, abs_sub_comm a b]
    exact this hb ha (not_le.1 hab).le
  have hbδ : 0 < b + δ := by linarith
  have h1 : 0 ≤ Real.log (a + δ) - Real.log (b + δ) :=
    sub_nonneg.2 (Real.log_le_log hbδ (by linarith))
  rw [abs_of_nonneg h1, abs_of_nonneg (sub_nonneg.2 hab), ← Real.log_div (by linarith) hbδ.ne']
  have hne := hbδ.ne'
  calc Real.log ((a + δ) / (b + δ)) ≤ (a + δ) / (b + δ) - 1 :=
        Real.log_le_sub_one_of_pos (by positivity)
    _ = (a - b) / (b + δ) := by field_simp; ring
    _ ≤ (a - b) / δ := div_le_div_of_nonneg_left (sub_nonneg.2 hab) hδ (by linarith)

theorem Z3_abs_log_le {a δ : ℝ} (ha : 0 ≤ a) (hδ : 0 < δ) :
    |Real.log (a + δ)| ≤ |Real.log δ| + δ⁻¹ * a := by
  have h := Z3_log_sub_le ha le_rfl hδ
  rw [zero_add, sub_zero, abs_of_nonneg ha, div_eq_inv_mul] at h
  calc |Real.log (a + δ)| = |Real.log δ + (Real.log (a + δ) - Real.log δ)| := by congr 1; ring
    _ ≤ |Real.log δ| + |Real.log (a + δ) - Real.log δ| := abs_add_le _ _
    _ ≤ |Real.log δ| + δ⁻¹ * a := by linarith

theorem Z3_inv_sub_le {a b δ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hδ : 0 < δ) :
    |(a + δ)⁻¹ - (b + δ)⁻¹| ≤ δ⁻¹ := by
  have h1 : 0 < (a + δ)⁻¹ := inv_pos.2 (by linarith)
  have h2 : 0 < (b + δ)⁻¹ := inv_pos.2 (by linarith)
  have h3 : (a + δ)⁻¹ ≤ δ⁻¹ := inv_anti₀ hδ (by linarith)
  have h4 : (b + δ)⁻¹ ≤ δ⁻¹ := inv_anti₀ hδ (by linarith)
  rw [abs_le]
  constructor <;> linarith

theorem Z3_le_inv_add_rpow {p ρ h : ℝ} (hp : 1 ≤ p) (hρ : 0 < ρ) (hh : 0 ≤ h) :
    h ≤ ρ⁻¹ + ρ ^ (p - 1) * h ^ p := by
  rcases le_or_gt h ρ⁻¹ with h1 | h1
  · have : 0 ≤ ρ ^ (p - 1) * h ^ p := by positivity
    linarith
  · have hpos : 0 < h := lt_trans (inv_pos.2 hρ) h1
    have h2 : 1 ≤ h * ρ := by
      have := mul_lt_mul_of_pos_right h1 hρ
      rw [inv_mul_cancel₀ hρ.ne'] at this
      exact this.le
    have h3 : 1 ≤ (h * ρ) ^ (p - 1) := Real.one_le_rpow h2 (by linarith)
    have h4 : h ≤ h * (h * ρ) ^ (p - 1) := le_mul_of_one_le_right hh h3
    have h0 : 0 ≤ ρ⁻¹ := (inv_pos.2 hρ).le
    calc h ≤ h * (h * ρ) ^ (p - 1) := h4
      _ = (h * h⁻¹) * (h ^ p * ρ ^ (p - 1)) := by
          rw [Real.mul_rpow hpos.le hρ.le, Real.rpow_sub_one hpos.ne', div_eq_mul_inv]
          ring
      _ = ρ ^ (p - 1) * h ^ p := by rw [mul_inv_cancel₀ hpos.ne', one_mul, mul_comm]
      _ ≤ ρ⁻¹ + ρ ^ (p - 1) * h ^ p := le_add_of_nonneg_left h0

/-! ### Weak gradients -/

/-- Weak gradients are insensitive to modification on null sets. -/
theorem Z3_hasWeakGradient_congr {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    {u u' : (Fin n → ℝ) → ℝ} {G G' : (Fin n → ℝ) → (Fin n → ℝ)} (h : HasWeakGradient Ω u G)
    (hu : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), u' x = u x)
    (hG : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), G' x = G x) :
    HasWeakGradient Ω u' G' := by
  intro i φ hφ hφc hφΩ
  have hh := h i φ hφ hφc hφΩ
  have h1 : Integrable (fun x => u x * fderiv ℝ φ x (Pi.single i 1))
      (volume.restrict (Ω : Set (Fin n → ℝ))) := hh.1
  have h2 : Integrable (fun x => G x i * φ x) (volume.restrict (Ω : Set (Fin n → ℝ))) := hh.2.1
  have h3 := hh.2.2
  have e1 : (fun x => u' x * fderiv ℝ φ x (Pi.single i 1))
      =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
      fun x => u x * fderiv ℝ φ x (Pi.single i 1) := by
    filter_upwards [hu] with x hx
    rw [hx]
  have e2 : (fun x => G' x i * φ x) =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
      fun x => G x i * φ x := by
    filter_upwards [hG] with x hx
    rw [hx]
  refine ⟨h1.congr e1.symm, h2.congr e2.symm, ?_⟩
  rw [integral_congr_ae e1, integral_congr_ae e2]
  exact h3

/-- A pair of integrable functions with the weak gradient identity is a Sobolev element. -/
theorem Z3_exists_sobolev {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)} {s : ℝ}
    [Fact (1 ≤ s)] {u : (Fin n → ℝ) → ℝ} {g : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)}
    (hu : MemLp u (ENNReal.ofReal s) (volume.restrict (Ω : Set (Fin n → ℝ))))
    (hg : MemLp g (ENNReal.ofReal s) (volume.restrict (Ω : Set (Fin n → ℝ))))
    (hW : HasWeakGradient Ω u (fun x i => g x i)) :
    ∃ w : SobolevSpace Ω s,
      ⇑w.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] u ∧
      ⇑w.grad =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] g := by
  refine ⟨⟨WithLp.toLp (ENNReal.ofReal s) (hu.toLp u, hg.toLp g), ?_⟩, hu.coeFn_toLp,
    hg.coeFn_toLp⟩
  change HasWeakGradient Ω _ _
  refine Z3_hasWeakGradient_congr hW ?_ ?_
  · filter_upwards [hu.coeFn_toLp] with x hx
    exact hx
  · filter_upwards [hg.coeFn_toLp] with x hx
    funext i
    exact congrArg (fun z : EuclideanSpace ℝ (Fin n) => z i) hx

/-! ### The logarithmic chain rule -/

/-- Chain rule for `log (· + δ)` on a nonnegative function: if `f ≥ 0` and `g` are integrable,
vanish off `V`, and `g` is the weak gradient of `f` on `V`, then `(f + δ)⁻¹ g` is the weak
gradient of `log (f + δ)` on every open `W` whose `d`-neighbourhood lies in `V`. Mollify `f`,
apply the classical chain rule and integration by parts, and pass to the limit in `L¹` (along an
a.e. convergent subsequence for the factor `(f + δ)⁻¹`). -/
theorem Z3_chain {n : ℕ} {V W : TopologicalSpace.Opens (Fin n → ℝ)} {f : (Fin n → ℝ) → ℝ}
    {g : (Fin n → ℝ) → (Fin n → ℝ)} (hf0 : ∀ y, 0 ≤ f y) (hf : Integrable f)
    (hg : Integrable g) (hfV : ∀ y, y ∉ (V : Set (Fin n → ℝ)) → f y = 0)
    (hgV : ∀ y, y ∉ (V : Set (Fin n → ℝ)) → g y = 0) (hW : HasWeakGradient V f g) {d : ℝ}
    (hd : 0 < d) (hWV : ∀ y ∈ (W : Set (Fin n → ℝ)), closedBall y d ⊆ (V : Set (Fin n → ℝ)))
    {δ : ℝ} (hδ : 0 < δ) :
    HasWeakGradient W (fun y => Real.log (f y + δ)) (fun y => (f y + δ)⁻¹ • g y) := by
  intro i φ hφ hφc hφW
  simp only [Pi.smul_apply, smul_eq_mul]
  have hdφc : Continuous fun y => fderiv ℝ φ y (Pi.single i 1) :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdφs : HasCompactSupport fun y => fderiv ℝ φ y (Pi.single i 1) :=
    hφc.fderiv_apply (𝕜 := ℝ) _
  obtain ⟨C1, hC1⟩ := hdφc.bounded_above_of_compact_support hdφs
  obtain ⟨C0, hC0⟩ := hφ.continuous.bounded_above_of_compact_support hφc
  have hC1' : 0 ≤ C1 := (norm_nonneg _).trans (hC1 0)
  have hC0' : 0 ≤ C0 := (norm_nonneg _).trans (hC0 0)
  have hdφb : ∀ y, |fderiv ℝ φ y (Pi.single i 1)| ≤ C1 := fun y => by
    rw [← Real.norm_eq_abs]
    exact hC1 y
  have hφb : ∀ y, |φ y| ≤ C0 := fun y => by
    rw [← Real.norm_eq_abs]
    exact hC0 y
  have hφ0 : ∀ y, y ∉ tsupport φ → φ y = 0 := fun y hy => image_eq_zero_of_notMem_tsupport hy
  have hdφ0 : ∀ y, y ∉ tsupport φ → fderiv ℝ φ y (Pi.single i 1) = 0 := fun y hy => by
    rw [image_eq_zero_of_notMem_tsupport (fun h => hy (tsupport_fderiv_subset ℝ h))]
    simp
  have hpos : ∀ y, 0 < f y + δ := fun y => add_pos_of_nonneg_of_pos (hf0 y) hδ
  have hgi : AEMeasurable (fun y => g y i) volume :=
    (measurable_pi_apply i).comp_aemeasurable hg.aemeasurable
  -- the limit integrands
  have hFint : Integrable fun y => Real.log (f y + δ) * fderiv ℝ φ y (Pi.single i 1) := by
    have hdom : Integrable fun y => |Real.log δ| * |fderiv ℝ φ y (Pi.single i 1)| +
        C1 * δ⁻¹ * f y :=
      ((hdφc.integrable_of_hasCompactSupport hdφs).abs.const_mul _).add (hf.const_mul _)
    refine hdom.mono' ((Real.measurable_log.comp_aemeasurable
      (hf.aemeasurable.add_const δ)).aestronglyMeasurable.mul hdφc.aestronglyMeasurable)
      (ae_of_all _ fun y => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    have h1 := Z3_abs_log_le (hf0 y) hδ
    have h2 := hdφb y
    have h3 : 0 ≤ δ⁻¹ * f y := mul_nonneg (inv_nonneg.2 hδ.le) (hf0 y)
    calc |Real.log (f y + δ)| * |fderiv ℝ φ y (Pi.single i 1)|
        ≤ (|Real.log δ| + δ⁻¹ * f y) * |fderiv ℝ φ y (Pi.single i 1)| :=
          mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
      _ = |Real.log δ| * |fderiv ℝ φ y (Pi.single i 1)| +
            δ⁻¹ * f y * |fderiv ℝ φ y (Pi.single i 1)| := by ring
      _ ≤ |Real.log δ| * |fderiv ℝ φ y (Pi.single i 1)| + δ⁻¹ * f y * C1 := by
          have := mul_le_mul_of_nonneg_left h2 h3
          linarith
      _ = |Real.log δ| * |fderiv ℝ φ y (Pi.single i 1)| + C1 * δ⁻¹ * f y := by ring
  have hHint : Integrable fun y => (f y + δ)⁻¹ * g y i * φ y := by
    refine (hg.norm.const_mul (δ⁻¹ * C0)).mono'
      ((((hf.aemeasurable.add_const δ).inv.mul hgi).mul
        hφ.continuous.measurable.aemeasurable).aestronglyMeasurable)
      (ae_of_all _ fun y => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (inv_pos.2 (hpos y))]
    have h1 : (f y + δ)⁻¹ ≤ δ⁻¹ := inv_anti₀ hδ (by linarith [hf0 y])
    have h2 : |g y i| ≤ ‖g y‖ := by
      rw [← Real.norm_eq_abs]
      exact norm_le_pi_norm (g y) i
    calc (f y + δ)⁻¹ * |g y i| * |φ y| ≤ δ⁻¹ * ‖g y‖ * C0 :=
          mul_le_mul (mul_le_mul h1 h2 (abs_nonneg _) (by positivity)) (hφb y) (abs_nonneg _)
            (by positivity)
      _ = δ⁻¹ * C0 * ‖g y‖ := by ring
  -- the mollifiers
  have hε : ∀ k : ℕ, 0 < d / ((k : ℝ) + 2) := fun k => by positivity
  let ρ : ℕ → ContDiffBump (0 : Fin n → ℝ) := fun k =>
    ⟨d / ((k : ℝ) + 2) / 2, d / ((k : ℝ) + 2), half_pos (hε k), half_lt_self (hε k)⟩
  have hρr : ∀ k, (ρ k).rOut = d / ((k : ℝ) + 2) := fun k => rfl
  have hρd : ∀ k, (ρ k).rOut ≤ d := fun k => by
    rw [hρr]
    exact div_le_self hd.le (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])
  have hρ : Tendsto (fun k => (ρ k).rOut) atTop (𝓝 0) := by
    simp only [hρr]
    exact tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hfloc : LocallyIntegrable f volume := hf.locallyIntegrable
  have hgloc : LocallyIntegrable g volume := hg.locallyIntegrable
  have hu_smooth : ∀ k, ContDiff ℝ ∞
      ((ρ k).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) := fun k =>
    (ρ k).hasCompactSupport_normed.contDiff_convolution_left
      (L := ContinuousLinearMap.lsmul ℝ ℝ) ((ρ k).contDiff_normed (n := ⊤)) hfloc
  have hu0 : ∀ k y, 0 ≤ ((ρ k).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) y :=
    fun k y => by
      rw [convolution_def]
      refine integral_nonneg fun t => ?_
      simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
      exact mul_nonneg ((ρ k).nonneg_normed t) (hf0 _)
  have hupos : ∀ k y,
      0 < ((ρ k).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) y + δ :=
    fun k y => add_pos_of_nonneg_of_pos (hu0 k y) hδ
  have hUc : ∀ k, Continuous ((ρ k).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) :=
    fun k => (ρ k).hasCompactSupport_normed.continuous_convolution_left
      (L := ContinuousLinearMap.lsmul ℝ ℝ) (ρ k).continuous_normed hgloc
  have hdu : ∀ k, ∀ y ∈ tsupport φ,
      fderiv ℝ ((ρ k).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) y
        (Pi.single i 1) =
      ((ρ k).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) y i := fun k y hy =>
    fderiv_mollify hW hfV hgV hfloc hgloc (ρ k) y
      ((closedBall_subset_closedBall (hρd k)).trans (hWV y (hφW hy))) i
  have hlogu : ∀ k, ContDiff ℝ ∞ fun y =>
      Real.log (((ρ k).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) y + δ) :=
    fun k => ContDiff.log ((hu_smooth k).add contDiff_const) fun y => (hupos k y).ne'
  have hderiv : ∀ k y, fderiv ℝ (fun y =>
      Real.log (((ρ k).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) y + δ)) y
        (Pi.single i 1) =
      (((ρ k).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) y + δ)⁻¹ *
        fderiv ℝ ((ρ k).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) y
          (Pi.single i 1) := fun k y => by
    have h0 : HasFDerivAt (fun y =>
        ((ρ k).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) y + δ)
        (fderiv ℝ ((ρ k).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) y) y :=
      ((hu_smooth k).differentiable (by simp) y).hasFDerivAt.add_const δ
    have h1 := HasFDerivAt.log h0 (hupos k y).ne'
    rw [h1.fderiv]
    rfl
  -- integration by parts for each mollification
  have hIBP : ∀ k, ∫ y, Real.log (((ρ k).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
        f) y + δ) * fderiv ℝ φ y (Pi.single i 1) =
      -∫ y, (((ρ k).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) y + δ)⁻¹ *
        ((ρ k).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) y i * φ y := by
    intro k
    have hc1 : Continuous fun y => fderiv ℝ (fun y => Real.log
        (((ρ k).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) y + δ)) y
          (Pi.single i 1) :=
      ((hlogu k).continuous_fderiv (by simp)).clm_apply continuous_const
    have hc0 := (hlogu k).continuous
    have i1 := (hc1.mul hφ.continuous).integrable_of_hasCompactSupport (μ := volume)
      hφc.mul_left
    have i2 := (hc0.mul hdφc).integrable_of_hasCompactSupport (μ := volume) hdφs.mul_left
    have i3 := (hc0.mul hφ.continuous).integrable_of_hasCompactSupport (μ := volume)
      hφc.mul_left
    rw [integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable i1 i2 i3
      (fun y _ => (hlogu k).differentiable (by simp) y)
      (fun y _ => hφ.differentiable (by simp) y)]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    by_cases hy : y ∈ tsupport φ
    · simp only
      rw [hderiv k y, hdu k y hy]
    · simp only
      rw [hφ0 y hy, mul_zero, mul_zero]
  -- convergence of the mollifications
  have huL1 := tendsto_mollify le_rfl ENNReal.one_ne_top hρ (memLp_one_iff_integrable.2 hf)
  have hUL1 := tendsto_mollify le_rfl ENNReal.one_ne_top hρ (memLp_one_iff_integrable.2 hg)
  have hTM : TendstoInMeasure volume
      (fun k => (ρ k).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) atTop f :=
    tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero huL1
  obtain ⟨ns, hns_mono, hns⟩ := hTM.exists_seq_tendsto_ae
  -- the left side
  have hLlim : Tendsto (fun k => ∫ y, Real.log (((ρ k).normed volume ⋆[ContinuousLinearMap.lsmul
        ℝ ℝ, volume] f) y + δ) * fderiv ℝ φ y (Pi.single i 1)) atTop
      (𝓝 (∫ y, Real.log (f y + δ) * fderiv ℝ φ y (Pi.single i 1))) := by
    refine tendsto_integral_of_L1 _ hFint.aestronglyMeasurable
      (Eventually.of_forall fun k =>
        ((hlogu k).continuous.mul hdφc).integrable_of_hasCompactSupport hdφs.mul_left) ?_
    have hb : ∀ k, ∫⁻ y, ‖Real.log (((ρ k).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ,
          volume] f) y + δ) * fderiv ℝ φ y (Pi.single i 1) -
          Real.log (f y + δ) * fderiv ℝ φ y (Pi.single i 1)‖ₑ ≤
        ENNReal.ofReal (C1 / δ) * eLpNorm ((ρ k).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ,
          volume] f - f) 1 volume := by
      intro k
      rw [eLpNorm_one_eq_lintegral_eNorm
          ((hu_smooth k).continuous.aestronglyMeasurable.sub hf.aestronglyMeasurable),
        ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_mono fun y => ?_
      rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [Real.norm_eq_abs, Real.norm_eq_abs, ← sub_mul, abs_mul, Pi.sub_apply]
      have h1 := Z3_log_sub_le (hu0 k y) (hf0 y) hδ
      calc |Real.log (((ρ k).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) y + δ) -
            Real.log (f y + δ)| * |fderiv ℝ φ y (Pi.single i 1)|
          ≤ |((ρ k).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) y - f y| / δ *
              C1 := mul_le_mul h1 (hdφb y) (abs_nonneg _) (by positivity)
        _ = C1 / δ * |((ρ k).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) y -
              f y| := by ring
    have hup := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (C1 / δ)) huL1
      (Or.inr ENNReal.ofReal_ne_top)
    rw [mul_zero] at hup
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup (fun _ => zero_le) hb
  -- the right side, along the subsequence
  have hRlim : Tendsto (fun k => ∫ y, (((ρ (ns k)).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ,
        volume] f) y + δ)⁻¹ * ((ρ (ns k)).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ,
          volume] g) y i * φ y) atTop
      (𝓝 (∫ y, (f y + δ)⁻¹ * g y i * φ y)) := by
    refine tendsto_integral_of_L1 _ hHint.aestronglyMeasurable
      (Eventually.of_forall fun k =>
        (((((hu_smooth (ns k)).continuous.add continuous_const).inv₀
          fun y => (hupos (ns k) y).ne').mul ((continuous_apply i).comp (hUc (ns k)))).mul
            hφ.continuous).integrable_of_hasCompactSupport hφc.mul_left) ?_
    have hgC : Integrable fun y => δ⁻¹ * C0 * ‖g y‖ := hg.norm.const_mul _
    have hT : Tendsto (fun k => ∫⁻ y, ‖((((ρ (ns k)).normed volume ⋆[ContinuousLinearMap.lsmul
        ℝ ℝ, volume] f) y + δ)⁻¹ - (f y + δ)⁻¹) * g y i * φ y‖ₑ) atTop (𝓝 0) := by
      have h := tendsto_lintegral_of_dominated_convergence' (fun y => ‖δ⁻¹ * C0 * ‖g y‖‖ₑ)
        (F := fun k y => ‖((((ρ (ns k)).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ,
          volume] f) y + δ)⁻¹ - (f y + δ)⁻¹) * g y i * φ y‖ₑ) (f := fun _ => 0)
        (fun k => ((((((hu_smooth (ns k)).continuous.measurable.add_const δ).inv.aemeasurable.sub
          (hf.aemeasurable.add_const δ).inv).mul hgi).mul
            hφ.continuous.measurable.aemeasurable)).eNorm)
        (fun k => ae_of_all _ fun y => by
          rw [eNorm_le_iff_norm_le, Real.norm_eq_abs, Real.norm_of_nonneg (by positivity),
            abs_mul, abs_mul]
          have h2 : |g y i| ≤ ‖g y‖ := by
            rw [← Real.norm_eq_abs]
            exact norm_le_pi_norm (g y) i
          calc |(((ρ (ns k)).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) y +
                δ)⁻¹ - (f y + δ)⁻¹| * |g y i| * |φ y| ≤ δ⁻¹ * ‖g y‖ * C0 :=
                mul_le_mul (mul_le_mul (Z3_inv_sub_le (hu0 _ y) (hf0 y) hδ) h2 (abs_nonneg _)
                  (by positivity)) (hφb y) (abs_nonneg _) (by positivity)
            _ = δ⁻¹ * C0 * ‖g y‖ := by ring)
        (ne_of_lt hgC.2)
        (by
          filter_upwards [hns] with y hy
          have h1 : Tendsto (fun k => (((ρ (ns k)).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ,
              volume] f) y + δ)⁻¹) atTop (𝓝 (f y + δ)⁻¹) :=
            (hy.add_const δ).inv₀ (hpos y).ne'
          have h2 := ((h1.sub_const ((f y + δ)⁻¹)).mul_const (g y i)).mul_const (φ y)
          rw [sub_self, zero_mul, zero_mul] at h2
          have h3 := (continuous_eNorm.tendsto (0 : ℝ)).comp h2
          rw [eNorm_zero] at h3
          exact h3)
      simpa only [lintegral_zero] using h
    have hb : ∀ k, ∫⁻ y, ‖(((ρ (ns k)).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
          f) y + δ)⁻¹ * ((ρ (ns k)).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) y i *
          φ y - (f y + δ)⁻¹ * g y i * φ y‖ₑ ≤
        ENNReal.ofReal (δ⁻¹ * C0) * eLpNorm ((ρ (ns k)).normed volume ⋆[ContinuousLinearMap.lsmul
          ℝ ℝ, volume] g - g) 1 volume +
        ∫⁻ y, ‖((((ρ (ns k)).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) y +
          δ)⁻¹ - (f y + δ)⁻¹) * g y i * φ y‖ₑ := by
      intro k
      rw [eLpNorm_one_eq_lintegral_eNorm
          ((hUc (ns k)).aestronglyMeasurable.sub hg.aestronglyMeasurable),
        ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        ← lintegral_add_left' ((((hUc (ns k)).aestronglyMeasurable.sub
          hg.aestronglyMeasurable).eNorm).const_mul _)]
      refine lintegral_mono fun y => ?_
      have hsplit : (((ρ (ns k)).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) y +
            δ)⁻¹ * ((ρ (ns k)).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) y i *
            φ y - (f y + δ)⁻¹ * g y i * φ y =
          (((ρ (ns k)).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) y + δ)⁻¹ *
            (((ρ (ns k)).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) - g) y i *
            φ y +
          ((((ρ (ns k)).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) y + δ)⁻¹ -
            (f y + δ)⁻¹) * g y i * φ y := by
        simp only [Pi.sub_apply]
        ring
      rw [hsplit]
      refine (eNorm_add_le _ _).trans (add_le_add ?_ le_rfl)
      rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (inv_pos.2 (hupos _ y))]
      have h1 : (((ρ (ns k)).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) y +
          δ)⁻¹ ≤ δ⁻¹ := inv_anti₀ hδ (by linarith [hu0 (ns k) y])
      have h2 : |(((ρ (ns k)).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) - g) y i|
          ≤ ‖(((ρ (ns k)).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) - g) y‖ := by
        rw [← Real.norm_eq_abs]
        exact norm_le_pi_norm _ i
      calc (((ρ (ns k)).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) y + δ)⁻¹ *
            |(((ρ (ns k)).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) - g) y i| *
            |φ y|
          ≤ δ⁻¹ * ‖(((ρ (ns k)).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) -
              g) y‖ * C0 :=
            mul_le_mul (mul_le_mul h1 h2 (abs_nonneg _) (by positivity)) (hφb y) (abs_nonneg _)
              (by positivity)
        _ = δ⁻¹ * C0 * ‖(((ρ (ns k)).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) -
              g) y‖ := by ring
    have hup1 := ENNReal.Tendsto.const_mul (hUL1.comp hns_mono.tendsto_atTop)
      (Or.inr (ENNReal.ofReal_ne_top (r := δ⁻¹ * C0)))
    rw [mul_zero] at hup1
    have hup := hup1.add hT
    rw [add_zero] at hup
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup (fun _ => zero_le) hb
  -- identify the limits
  have hLns := hLlim.comp hns_mono.tendsto_atTop
  have hRns : Tendsto (fun k => ∫ y, Real.log (((ρ (ns k)).normed volume ⋆[ContinuousLinearMap.lsmul
        ℝ ℝ, volume] f) y + δ) * fderiv ℝ φ y (Pi.single i 1)) atTop
      (𝓝 (-∫ y, (f y + δ)⁻¹ * g y i * φ y)) :=
    hRlim.neg.congr fun k => (hIBP (ns k)).symm
  have hEq := tendsto_nhds_unique hLns hRns
  have hW1 : ∫ y in (W : Set (Fin n → ℝ)), Real.log (f y + δ) * fderiv ℝ φ y (Pi.single i 1) =
      ∫ y, Real.log (f y + δ) * fderiv ℝ φ y (Pi.single i 1) :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => by
      rw [hdφ0 y (fun h => hy (hφW h)), mul_zero]
  have hW2 : ∫ y in (W : Set (Fin n → ℝ)), (f y + δ)⁻¹ * g y i * φ y =
      ∫ y, (f y + δ)⁻¹ * g y i * φ y :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => by
      rw [hφ0 y (fun h => hy (hφW h)), mul_zero]
  refine ⟨hFint.integrableOn, hHint.integrableOn, ?_⟩
  rw [hW1, hW2]
  exact hEq

/-! ### The cutoff -/

/-- A smooth cutoff equal to one on the Euclidean ball of radius `ρ`, supported in the closed
Euclidean ball of radius `9ρ/8`, with gradient at most `D / ρ`: a fixed bump on the Euclidean
space, rescaled. -/
theorem Z3_cutoff {n : ℕ} :
    ∃ D : ℝ, 0 < D ∧ ∀ (z : Fin n → ℝ) (ρ : ℝ), 0 < ρ →
      ∃ η : (Fin n → ℝ) → ℝ, ContDiff ℝ ∞ η ∧ HasCompactSupport η ∧ (∀ y, 0 ≤ η y) ∧
        (∀ y, η y ≤ 1) ∧ (∀ y, len (y - z) < ρ → η y = 1) ∧
        tsupport η ⊆ {y | len (y - z) ≤ 9 / 8 * ρ} ∧
        ∀ y, len (fun i => fderiv ℝ η y (Pi.single i 1)) ≤ D / ρ := by
  let β : ContDiffBump (0 : EuclideanSpace ℝ (Fin n)) := ⟨1, 9 / 8, one_pos, by norm_num⟩
  have hβs : ContDiff ℝ ∞ β := β.contDiff (n := ⊤)
  have hβd : Continuous (fderiv ℝ β) := hβs.continuous_fderiv (by simp)
  obtain ⟨D0, hD0⟩ := hβd.bounded_above_of_compact_support (β.hasCompactSupport.fderiv ℝ)
  have hD0' : 0 ≤ D0 := (norm_nonneg _).trans (hD0 0)
  have hLn : 0 ≤ ‖((EuclideanSpace.equiv (Fin n) ℝ).symm :
      (Fin n → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin n))‖ := norm_nonneg _
  refine ⟨(n : ℝ) * (D0 * ‖((EuclideanSpace.equiv (Fin n) ℝ).symm :
      (Fin n → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin n))‖) + 1, by positivity, fun z ρ hρ => ?_⟩
  have hρi : 0 < ρ⁻¹ := inv_pos.2 hρ
  have hnorm : ∀ y, ‖ρ⁻¹ • (EuclideanSpace.equiv (Fin n) ℝ).symm (y - z)‖ =
      ρ⁻¹ * len (y - z) := fun y => by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hρi, ← Z3_len_eq_norm]
  have hin : ∀ y, HasFDerivAt (fun y => ρ⁻¹ • (EuclideanSpace.equiv (Fin n) ℝ).symm (y - z))
      (ρ⁻¹ • ((EuclideanSpace.equiv (Fin n) ℝ).symm :
        (Fin n → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin n))) y := fun y => by
    have h1 := ((((EuclideanSpace.equiv (Fin n) ℝ).symm :
      (Fin n → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin n))).hasFDerivAt.comp y
        ((hasFDerivAt_id y).sub_const z)).const_smul ρ⁻¹
    rwa [ContinuousLinearMap.comp_id] at h1
  have hsupp : tsupport (fun y => β (ρ⁻¹ • (EuclideanSpace.equiv (Fin n) ℝ).symm (y - z))) ⊆
      {y | len (y - z) ≤ 9 / 8 * ρ} := by
    refine closure_minimal (fun y hy => ?_) (Z3_isClosed_lenBall z _)
    have h1 : ρ⁻¹ • (EuclideanSpace.equiv (Fin n) ℝ).symm (y - z) ∈
        ball (0 : EuclideanSpace ℝ (Fin n)) β.rOut := by
      rw [← β.support_eq]
      exact hy
    have hr : β.rOut = 9 / 8 := rfl
    rw [hr, mem_ball_zero_iff, hnorm] at h1
    have h2 := mul_lt_mul_of_pos_left h1 hρ
    rw [← mul_assoc, mul_inv_cancel₀ hρ.ne', one_mul] at h2
    change len (y - z) ≤ 9 / 8 * ρ
    linarith
  have hinner : ContDiff ℝ ∞ fun y => ρ⁻¹ • (EuclideanSpace.equiv (Fin n) ℝ).symm (y - z) :=
    ContDiff.const_smul ρ⁻¹ (ContDiff.comp (EuclideanSpace.equiv (Fin n) ℝ).symm.contDiff
      (ContDiff.sub contDiff_id contDiff_const))
  refine ⟨fun y => β (ρ⁻¹ • (EuclideanSpace.equiv (Fin n) ℝ).symm (y - z)),
    hβs.comp hinner, ?_, fun y => β.nonneg, fun y => β.le_one, ?_, hsupp, ?_⟩
  · exact (isCompact_closedBall z (9 / 8 * ρ)).of_isClosed_subset (isClosed_tsupport _)
      (hsupp.trans fun y hy => by
        rw [mem_closedBall, dist_eq_norm]
        exact (PLaplace.norm_le_len _).trans hy)
  · intro y hy
    refine β.one_of_mem_closedBall ?_
    rw [mem_closedBall_zero_iff, hnorm]
    change ρ⁻¹ * len (y - z) ≤ 1
    have h2 := mul_lt_mul_of_pos_left hy hρi
    rw [inv_mul_cancel₀ hρ.ne'] at h2
    exact h2.le
  · intro y
    have hd := (hβs.differentiable (by simp) _).hasFDerivAt.comp y (hin y)
    have hop : ‖fderiv ℝ (fun y => β (ρ⁻¹ • (EuclideanSpace.equiv (Fin n) ℝ).symm (y - z))) y‖ ≤
        D0 * (ρ⁻¹ * ‖((EuclideanSpace.equiv (Fin n) ℝ).symm :
          (Fin n → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin n))‖) := by
      have hfd : fderiv ℝ (fun y => β (ρ⁻¹ • (EuclideanSpace.equiv (Fin n) ℝ).symm (y - z))) y =
          (fderiv ℝ β (ρ⁻¹ • (EuclideanSpace.equiv (Fin n) ℝ).symm (y - z))).comp
            (ρ⁻¹ • ((EuclideanSpace.equiv (Fin n) ℝ).symm :
              (Fin n → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin n))) := hd.fderiv
      rw [hfd]
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul (hD0 _) ?_ (norm_nonneg _) hD0')
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hρi]
    have hsingle : ∀ i : Fin n, ‖(Pi.single i (1 : ℝ) : Fin n → ℝ)‖ ≤ 1 := fun i =>
      (pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => by
        by_cases h : j = i
        · subst h
          simp
        · simp [h]
    have hcoord : ‖(fun i => fderiv ℝ (fun y => β (ρ⁻¹ •
        (EuclideanSpace.equiv (Fin n) ℝ).symm (y - z))) y (Pi.single i 1))‖ ≤
        D0 * (ρ⁻¹ * ‖((EuclideanSpace.equiv (Fin n) ℝ).symm :
          (Fin n → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin n))‖) :=
      (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i =>
        calc _ ≤ ‖fderiv ℝ (fun y => β (ρ⁻¹ • (EuclideanSpace.equiv (Fin n) ℝ).symm (y - z))) y‖ *
              ‖(Pi.single i (1 : ℝ) : Fin n → ℝ)‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ D0 * (ρ⁻¹ * ‖((EuclideanSpace.equiv (Fin n) ℝ).symm :
                (Fin n → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin n))‖) * 1 :=
              mul_le_mul hop (hsingle i) (norm_nonneg _) (by positivity)
          _ = _ := mul_one _
    calc len (fun i => fderiv ℝ (fun y => β (ρ⁻¹ • (EuclideanSpace.equiv (Fin n) ℝ).symm
          (y - z))) y (Pi.single i 1))
        ≤ n * ‖(fun i => fderiv ℝ (fun y => β (ρ⁻¹ •
          (EuclideanSpace.equiv (Fin n) ℝ).symm (y - z))) y (Pi.single i 1))‖ := PLaplace.len_le _
      _ ≤ n * (D0 * (ρ⁻¹ * ‖((EuclideanSpace.equiv (Fin n) ℝ).symm :
            (Fin n → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin n))‖)) :=
          mul_le_mul_of_nonneg_left hcoord (Nat.cast_nonneg n)
      _ = (n * (D0 * ‖((EuclideanSpace.equiv (Fin n) ℝ).symm :
            (Fin n → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin n))‖)) / ρ := by
          rw [div_eq_mul_inv]
          ring
      _ ≤ _ := div_le_div_of_nonneg_right (by linarith) hρ.le

end PLaplace.Positive

end
