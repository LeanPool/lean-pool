/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Identity.Defs.Tests
import LeanPool.FPPFluctuations.Curvature.Profile.Defs.BasicAPI
import LeanPool.FPPFluctuations.Curvature.Profile.Cost.Angular
import LeanPool.FPPFluctuations.Lattice.IntPowerScale.Comparison
import LeanPool.FPPFluctuations.Lattice.Convex.Basic
import LeanPool.FPPFluctuations.Lattice.Scale

/-! Scale and cost changes for arbitrary nearby slopes in l:whole. -/

public section

open Set

namespace FPPCurvature

open CurvatureVariance FPPLattice

/-- Supporting lines make the prescribed slopes monotone throughout the test range. -/
theorem whole_deriv_mono (μ : PtNorm 1)
    (h : ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ w : ℝ, 0 ≤ regTangent μ t (deriv (slopeCost μ) t) w) :
    MonotoneOn (deriv (slopeCost μ)) {t : ℝ | |t| ≤ 5 / 4} := by
  intro t ht b hb htb
  rcases htb.eq_or_lt with rfl | htb
  · exact le_rfl
  have ha := h t ht (b - t)
  have hc := h b hb (t - b)
  unfold regTangent at ha hc
  rw [show t + (b - t) = b by ring] at ha
  rw [show b + (t - b) = t by ring] at hc
  exact le_of_mul_le_mul_right (show deriv (slopeCost μ) t * (b - t) ≤
    deriv (slopeCost μ) b * (b - t) by linarith only [ha, hc]) (sub_pos.mpr htb)

private theorem whole_shifted_secondDiff (μ : PtNorm 1) {c C p A u₀ t b u : ℝ}
    (hc : 0 < c) (hC : 0 < C) (hA : 1 ≤ A)
    (hm : MonotoneOn (deriv (slopeCost μ)) {t : ℝ | |t| ≤ 5 / 4})
    (ht : |t| ≤ 5 / 4) (hb : |b| ≤ 5 / 4) (hu : 0 < u) (hv : A * u ≤ u₀)
    (hclose : |t - b| ≤ (A - 1) * u)
    (hdom : ∀ r ∈ ({t, b} : Set ℝ), ∀ z, |z - r| ≤ A * u → |z| ≤ 5 / 4)
    (hmass : ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ v : ℝ, 0 < v → v ≤ u₀ →
      c * (v * (deriv (slopeCost μ) (t + v) - deriv (slopeCost μ) (t - v))) ≤ secondDiff μ t v ∧
        secondDiff μ t v ≤ C * (v * (deriv (slopeCost μ) (t + v) - deriv (slopeCost μ) (t - v))))
    (hpower : ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ u v : ℝ, 0 < u → u ≤ v → v ≤ u₀ →
      secondDiff μ t v ≤ C * (v / u) ^ p * secondDiff μ t u) :
    secondDiff μ t u ≤ (C * C * A ^ p / c) * secondDiff μ b u := by
  let v := A * u
  let g := deriv (slopeCost μ)
  have huv : u ≤ v := le_mul_of_one_le_left hu.le hA
  have hv₀ := hu.trans_le huv
  have hdom' (r : ℝ) (hr : r ∈ ({t, b} : Set ℝ)) (s : ℝ) (hs : 0 ≤ s) (hsv : s ≤ v) :
      |r + s| ≤ 5 / 4 ∧ |r - s| ≤ 5 / 4 := by
    refine ⟨hdom r hr _ ?_, hdom r hr _ ?_⟩
    · simpa only [add_sub_cancel_left, abs_of_nonneg hs] using hsv
    · simpa only [sub_sub_cancel_left, abs_neg, abs_of_nonneg hs] using hsv
  obtain ⟨hta, htz⟩ := hdom' t (Set.mem_insert ..) u hu.le huv
  obtain ⟨hba, hbz⟩ := hdom' b (Set.mem_insert_of_mem _ (Set.mem_singleton _)) v hv₀.le le_rfl
  have hmassLe : g (t + u) - g (t - u) ≤ g (b + v) - g (b - v) := by
    obtain ⟨hl, hh⟩ := abs_le.mp hclose
    have hvEq : (A - 1) * u = v - u := by dsimp [v]; ring
    rw [hvEq] at hl hh
    exact sub_le_sub (hm hta hba (by linarith only [hh])) (hm hbz htz (by linarith only [hl]))
  have hmassNon : 0 ≤ g (t + u) - g (t - u) :=
    sub_nonneg.mpr (hm htz hta (by linarith only [hu]))
  have hmul := mul_le_mul huv hmassLe hmassNon hv₀.le
  have hex := (hmass t ht u hu (huv.trans hv)).2.trans (mul_le_mul_of_nonneg_left hmul hC.le)
  have hlow : v * (g (b + v) - g (b - v)) ≤ secondDiff μ b v / c := by
    apply (le_div_iff₀ hc).mpr
    rw [mul_comm]
    exact (hmass b hb v hv₀ hv).1
  have hh := hpower b hb u v hu huv hv
  rw [show v / u = A by dsimp [v]; exact mul_div_cancel_right₀ _ hu.ne'] at hh
  calc
    _ ≤ C * (secondDiff μ b v / c) := hex.trans (mul_le_mul_of_nonneg_left hlow hC.le)
    _ ≤ C * ((C * A ^ p * secondDiff μ b u) / c) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hh hc.le) hC.le
    _ = _ := by ring

/-- Comparing second differences at the original slope's transverse scale gives an
upper comparison of the cost scales. -/
theorem whole_scaleR_shift_upper (μ : PtNorm 1) {M s t t' : ℝ}
    (hM : 1 ≤ M) (hs : 0 < s)
    (hD : secondDiff μ t (scaleU μ s t) ≤ M * secondDiff μ t' (scaleU μ s t)) :
    scaleR μ s t' ≤ M * scaleR μ s t := by
  let Q := scaleR μ s t
  let u := scaleU μ s t
  obtain ⟨hQ, he⟩ := FPPLattice.Provider.scaleR_spec μ hs t
  change 0 < Q at hQ
  change s * secondDiff μ t u = Q at he
  have hM₀ := zero_lt_one.trans_le hM
  have hratio : (M * Q) ^ 2 / s / M ^ 2 = u := by
    change (M * Q) ^ 2 / s / M ^ 2 = Q ^ 2 / s
    field_simp [hM₀.ne']
  have hh := secondDiff_div_le μ t' (div_nonneg (sq_nonneg (M * Q)) hs.le) (one_le_pow₀ hM (n := 2))
  rw [hratio] at hh
  apply int_scaleR_le_of_le_mul_secondDiff μ hs t' (mul_pos hM₀ hQ)
  have hm := mul_le_mul_of_nonneg_left hD hs.le
  rw [he] at hm
  have hm' := mul_le_mul_of_nonneg_left hh (show 0 ≤ s * M by positivity)
  have hM₂ : 0 < M ^ 2 := sq_pos_of_pos hM₀
  apply le_of_mul_le_mul_right _ hM₀
  have h := (le_div_iff₀ hM₂).mp (by
    convert hm' using 1
    rw [← mul_div_assoc])
  nlinarith only [h, mul_le_mul_of_nonneg_right hm hM₂.le]

/-- The opposite comparison follows by testing the second difference at a smaller displacement. -/
theorem whole_scaleR_shift_lower (μ : PtNorm 1) {M s t t' : ℝ}
    (hM : 1 ≤ M) (hs : 0 < s)
    (hD : secondDiff μ t' (scaleU μ s t) ≤ M * secondDiff μ t (scaleU μ s t)) :
    scaleR μ s t ≤ M * scaleR μ s t' := by
  let Q := scaleR μ s t
  let u := scaleU μ s t
  obtain ⟨hQ, he⟩ := FPPLattice.Provider.scaleR_spec μ hs t
  change 0 < Q at hQ
  change s * secondDiff μ t u = Q at he
  have hM₀ := zero_lt_one.trans_le hM
  have heq : (Q / M) ^ 2 / s = u / M ^ 2 := by
    change (Q / M) ^ 2 / s = Q ^ 2 / s / M ^ 2
    rw [div_pow, div_right_comm]
  have hu : 0 ≤ u := (scaleU_pos μ hs t).le
  have hD' := (secondDiff_div_le μ t' hu (one_le_pow₀ hM (n := 2))).trans
    (div_le_div_of_nonneg_right hD (sq_nonneg _))
  have htrial : s * secondDiff μ t' ((Q / M) ^ 2 / s) ≤ Q / M := by
    rw [heq]
    calc
      _ ≤ s * (M * secondDiff μ t u / M ^ 2) := mul_le_mul_of_nonneg_left hD' hs.le
      _ = Q / M := by rw [← he]; field_simp
  have hh := int_le_scaleR_of_mul_secondDiff_le μ hs t' (div_pos hQ hM₀) htrial
  exact ((div_le_iff₀ hM₀).mp hh).trans_eq (mul_comm ..)

/-- At sufficiently small transverse scale, every nearby slope has controlled cost scale,
tangent remainder and derivative increment. -/
theorem whole_nearby_units (μ : PtNorm 1) {c C p u₀ C₀ : ℝ}
    (hc : 0 < c) (hC : 0 < C) (hC₀ : 0 < C₀)
    (hmono : MonotoneOn (deriv (slopeCost μ)) {t : ℝ | |t| ≤ 5 / 4})
    (hmass : ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ v : ℝ, 0 < v → v ≤ u₀ →
      c * (v * (deriv (slopeCost μ) (t + v) - deriv (slopeCost μ) (t - v))) ≤ secondDiff μ t v ∧
        secondDiff μ t v ≤ C * (v * (deriv (slopeCost μ) (t + v) - deriv (slopeCost μ) (t - v))))
    (hpower : ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ u v : ℝ, 0 < u → u ≤ v → v ≤ u₀ →
      secondDiff μ t v ≤ C * (v / u) ^ p * secondDiff μ t u)
    (hrem : ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ v : ℝ, 0 < v → v ≤ u₀ →
      regTangent μ t (deriv (slopeCost μ) t) v ≤ C * secondDiff μ t v ∧
        regTangent μ t (deriv (slopeCost μ) t) (-v) ≤ C * secondDiff μ t v)
    (hnon : ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ w : ℝ, 0 ≤ regTangent μ t (deriv (slopeCost μ) t) w) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ s t t' : ℝ, 0 < s → |t| ≤ 1 →
      (C₀ + 1) * scaleU μ s t ≤ min u₀ (1 / 8) → |t' - t| ≤ C₀ * scaleU μ s t →
      |t'| ≤ 5 / 4 ∧
      (scaleR μ s t ≤ M * scaleR μ s t' ∧ scaleR μ s t' ≤ M * scaleR μ s t) ∧
      s * regTangent μ t (deriv (slopeCost μ) t) (t' - t) ≤ M * scaleR μ s t ∧
      |deriv (slopeCost μ) t' - deriv (slopeCost μ) t| ≤ M / scaleR μ s t := by
  let A := C₀ + 1
  let H := C * A ^ p
  let M := 1 + C * H / c + C * H + H / c
  have hA : 1 ≤ A := by dsimp [A]; linarith only [hC₀]
  have hH : 0 < H := by dsimp [H]; positivity
  have h₁ : 0 ≤ C * H / c := by positivity
  have h₂ : 0 ≤ C * H := by positivity
  have h₃ : 0 ≤ H / c := by positivity
  have hM₁ : C * C * A ^ p / c ≤ M := by
    rw [mul_assoc]
    change C * H / c ≤ M
    dsimp only [M]
    linarith only [h₂, h₃]
  have hM₂ : C * H ≤ M := by dsimp only [M]; linarith only [h₁, h₃]
  have hM₃ : H / c ≤ M := by dsimp only [M]; linarith only [h₁, h₂]
  have hM : 1 ≤ M := by dsimp only [M]; linarith only [h₁, h₂, h₃]
  refine ⟨M, hM, ?_⟩
  intro s t t' hs ht hv hclose
  let Q := scaleR μ s t
  let u := scaleU μ s t
  let v := A * u
  let g := deriv (slopeCost μ)
  let f := regTangent μ t (g t)
  have hu : 0 < u := scaleU_pos μ hs t
  have huv : u ≤ v := le_mul_of_one_le_left hu.le hA
  have hv₀ := hu.trans_le huv
  have hv₁ := hv.trans (min_le_right ..)
  have hvu := hv.trans (min_le_left ..)
  have hδv : |t' - t| ≤ v := hclose.trans
    (mul_le_mul_of_nonneg_right (by dsimp [A]; linarith) hu.le)
  have ht' : |t'| ≤ 5 / 4 := by
    calc
      |t'| = |t' - t + t| := by rw [sub_add_cancel]
      _ ≤ |t' - t| + |t| := abs_add_le ..
      _ ≤ 5 / 4 := by linarith only [hδv, ht, hv₁]
  have ht₅ : |t| ≤ 5 / 4 := ht.trans (by norm_num)
  have hdom : ∀ r ∈ ({t, t'} : Set ℝ), ∀ z, |z - r| ≤ v → |z| ≤ 5 / 4 := by
    intro r hr z hz
    have hh : |r| ≤ 1 + v := by
      rcases Set.mem_insert_iff.mp hr with rfl | hr
      · linarith only [ht, hv₀]
      · have he := Set.mem_singleton_iff.mp hr
        subst r
        have h := abs_add_le (t' - t) t
        rw [sub_add_cancel] at h
        linarith only [h, hδv, ht]
    have h := abs_add_le (z - r) r
    rw [sub_add_cancel] at h
    linarith only [h, hh, hz, hv₁]
  have hD := whole_shifted_secondDiff μ hc hC hA hmono ht₅ ht' hu hvu
    (by simpa only [abs_sub_comm t t', A, add_sub_cancel_right] using hclose) hdom hmass hpower
  have hDrev := whole_shifted_secondDiff μ hc hC hA hmono ht' ht₅ hu hvu
    (by simpa only [A, add_sub_cancel_right] using hclose)
    (fun r hr => hdom r (by simpa only [Set.pair_comm] using hr)) hmass hpower
  have hQ : 0 < Q := (FPPLattice.Provider.scaleR_spec μ hs t).1
  have he : s * secondDiff μ t u = Q := (FPPLattice.Provider.scaleR_spec μ hs t).2
  have hGrow := hpower t ht₅ u v hu huv hvu
  rw [show v / u = A by dsimp [v]; exact mul_div_cancel_right₀ _ hu.ne'] at hGrow
  change secondDiff μ t v ≤ H * secondDiff μ t u at hGrow
  have hrem' : f (t' - t) ≤ C * secondDiff μ t v := by
    by_cases hsgn : 0 ≤ t' - t
    · let r := (t' - t) / v
      have hr : 0 ≤ r := div_nonneg hsgn hv₀.le
      have hr' : r ≤ 1 := (div_le_one hv₀).mpr (by rwa [abs_of_nonneg hsgn] at hδv)
      have hh := profileCost_regTangent_contract μ t (g t) v hr hr'
      rw [div_mul_cancel₀ _ hv₀.ne'] at hh
      exact hh.trans ((mul_le_of_le_one_left (hnon t ht₅ v) hr').trans (hrem t ht₅ v hv₀ hvu).1)
    · have hsgn' : t' - t < 0 := lt_of_not_ge hsgn
      let r := -(t' - t) / v
      have hr : 0 ≤ r := div_nonneg (neg_nonneg.mpr hsgn'.le) hv₀.le
      have hr' : r ≤ 1 := (div_le_one hv₀).mpr (by rwa [abs_of_neg hsgn'] at hδv)
      have hh := profileCost_regTangent_contract μ t (g t) (-v) hr hr'
      have hrv : r * (-v) = t' - t := by dsimp [r]; field_simp
      rw [hrv] at hh
      exact hh.trans ((mul_le_of_le_one_left (hnon t ht₅ (-v)) hr').trans (hrem t ht₅ v hv₀ hvu).2)
  have htLo := hdom t (Set.mem_insert ..) (t - v)
    (by rw [sub_sub_cancel_left, abs_neg, abs_of_pos hv₀])
  have htHi := hdom t (Set.mem_insert ..) (t + v)
    (by rw [add_sub_cancel_left, abs_of_pos hv₀])
  have hg₁ := hmono htLo ht' (by linarith only [(abs_le.mp hδv).1])
  have hg₂ := hmono ht' htHi (by linarith only [(abs_le.mp hδv).2])
  have hg₃ := hmono htLo ht₅ (by linarith only [hv₀])
  have hg₄ := hmono ht₅ htHi (by linarith only [hv₀])
  have hdiff : |g t' - g t| ≤ g (t + v) - g (t - v) :=
    abs_le.mpr ⟨by linarith only [hg₁, hg₄], by linarith only [hg₂, hg₃]⟩
  have hQratio : secondDiff μ t u / u = 1 / Q := by
    have h : secondDiff μ t u = Q / s := (eq_div_iff hs.ne').mpr (by rw [mul_comm]; exact he)
    rw [h]
    change Q / s / (Q ^ 2 / s) = 1 / Q
    field_simp
  refine ⟨ht', ⟨whole_scaleR_shift_lower μ hM hs
    (hDrev.trans (mul_le_mul_of_nonneg_right hM₁ (secondDiff_nonneg μ t _))),
    whole_scaleR_shift_upper μ hM hs
    (hD.trans (mul_le_mul_of_nonneg_right hM₁ (secondDiff_nonneg μ t' _)))⟩, ?_, ?_⟩
  · calc
      s * f (t' - t) ≤ s * (C * (H * secondDiff μ t u)) :=
        mul_le_mul_of_nonneg_left (hrem'.trans (mul_le_mul_of_nonneg_left hGrow hC.le)) hs.le
      _ = C * H * Q := by rw [← he]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hM₂ hQ.le
  · have hmul := (hmass t ht₅ v hv₀ hvu).1.trans hGrow
    have hbig : g (t + v) - g (t - v) ≤ (H / c) * (secondDiff μ t u / u) := by
      have hMassNon : 0 ≤ g (t + v) - g (t - v) := by linarith only [hg₃, hg₄]
      rw [← mul_div_assoc]
      apply (le_div_iff₀ hu).mpr
      have hh : c * (u * (g (t + v) - g (t - v))) ≤ H * secondDiff μ t u :=
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right huv hMassNon) hc.le).trans hmul
      have hsmall := (le_div_iff₀ hc).mpr (show
        (g (t + v) - g (t - v)) * u * c ≤ H * secondDiff μ t u by
        convert hh using 1
        ring)
      exact hsmall.trans_eq (by field_simp)
    refine hdiff.trans (hbig.trans ?_)
    rw [hQratio, one_div, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right hM₃ hQ.le

/-- The angular unit decreases with length. -/
theorem whole_scaleU_antitone (μ : PtNorm 1) {s n : ℝ} (hs : 0 < s) (hsn : s ≤ n)
    (t : ℝ) : scaleU μ n t ≤ scaleU μ s t := by
  have hn := hs.trans_le hsn
  have h := pow_le_pow_left₀ (FPPLattice.Provider.scaleR_spec μ hn t).1.le
    (scaleR_le_sqrt_mul μ hs hsn t) 2
  rw [mul_pow, Real.sq_sqrt (div_nonneg hn.le hs.le)] at h
  unfold scaleU
  apply (div_le_iff₀ hn).2
  convert h using 1
  ring

/-- Change from the test slope to the original slope in the two portion estimates. -/
theorem whole_portion_change_units (μ : PtNorm 1) {s t t' H M C₀ : ℝ}
    (hs : 0 < s) (hH : 0 ≤ H) (hM : 1 ≤ M)
    (hδ : |t' - t| ≤ C₀ * scaleU μ s t)
    (hQ' : scaleR μ s t' ≤ M * scaleR μ s t)
    (hrem₀ : 0 ≤ regTangent μ t (deriv (slopeCost μ) t) (t' - t))
    (hrem : s * regTangent μ t (deriv (slopeCost μ) t) (t' - t) ≤ M * scaleR μ s t)
    (hder : |deriv (slopeCost μ) t' - deriv (slopeCost μ) t| ≤ M / scaleR μ s t)
    (ω : Config 1) {x y : Vertex 1} (π : (latticeGraph 1).Walk x y) (i j : ℕ)
    (hl : s = ((π.getVert j).1 - (π.getVert i).1 : ℤ))
    (hW : |lineOffset t' 0 (π.getVert j - π.getVert i)| ≤ H * scaleW μ s t')
    (hcost : |segmentReduced μ t' ω π i j| ≤ H * scaleR μ s t') :
    |lineOffset t 0 (π.getVert j - π.getVert i)| ≤ (H * M ^ 2 + C₀) * scaleW μ s t ∧
    |segmentReduced μ t ω π i j| ≤ (H * (M + M ^ 3) + M) * scaleR μ s t := by
  let w := π.getVert j - π.getVert i
  let Q := scaleR μ s t
  let Q' := scaleR μ s t'
  let W := scaleW μ s t
  have hQ : 0 < Q := (FPPLattice.Provider.scaleR_spec μ hs t).1
  have hQ'₀ : 0 < Q' := (FPPLattice.Provider.scaleR_spec μ hs t').1
  have hM₀ := zero_le_one.trans hM
  have hW' : scaleW μ s t' ≤ M ^ 2 * W := by
    change Q' ^ 2 ≤ M ^ 2 * Q ^ 2
    rw [← mul_pow]
    exact pow_le_pow_left₀ hQ'₀.le hQ' 2
  have hcol : (w.1 : ℝ) = s := hl.symm
  have hoff : lineOffset t 0 w = lineOffset t' 0 w + (t' - t) * s := by
    unfold lineOffset
    rw [hcol]
    ring
  have hwidth := hW.trans (mul_le_mul_of_nonneg_left hW' hH)
  have he : |(t' - t) * s| ≤ C₀ * W := by
    rw [abs_mul, abs_of_pos hs]
    calc
      _ ≤ C₀ * scaleU μ s t * s := mul_le_mul_of_nonneg_right hδ hs.le
      _ = C₀ * W := by rw [mul_assoc]; exact congrArg (C₀ * ·) (div_mul_cancel₀ _ hs.ne')
  constructor
  · rw [hoff]
    exact (abs_add_le ..).trans ((add_le_add hwidth he).trans_eq (by ring))
  · let Δ := deriv (slopeCost μ) t' - deriv (slopeCost μ) t
    let R := regTangent μ t (deriv (slopeCost μ) t) (t' - t)
    have hshift : segmentReduced μ t ω π i j =
        segmentReduced μ t' ω π i j + s * R + Δ * lineOffset t' 0 w := by
      unfold segmentReduced
      change segmentCost ω π i j - tangentLine μ t (deriv (slopeCost μ) t) w =
        segmentCost ω π i j - tangentLine μ t' (deriv (slopeCost μ) t') w +
          s * R + Δ * lineOffset t' 0 w
      dsimp only [R, Δ]
      unfold tangentLine regTangent lineOffset
      rw [hcol, show t + (t' - t) = t' by ring]
      ring
    have hc := hcost.trans (mul_le_mul_of_nonneg_left hQ' hH)
    have hder' : |Δ * lineOffset t' 0 w| ≤ H * M ^ 3 * Q := by
      rw [abs_mul]
      refine (mul_le_mul hder hwidth (abs_nonneg _) (div_nonneg hM₀ hQ.le)).trans_eq ?_
      change M / Q * (H * (M ^ 2 * Q ^ 2)) = H * M ^ 3 * Q
      field_simp
    rw [hshift]
    calc
      _ ≤ |segmentReduced μ t' ω π i j| + |s * R| + |Δ * lineOffset t' 0 w| :=
        (abs_add_le ..).trans (add_le_add_left (abs_add_le ..) _)
      _ ≤ H * (M * Q) + M * Q + H * M ^ 3 * Q := by
        rw [abs_of_nonneg (mul_nonneg hs.le hrem₀)]
        exact add_le_add (add_le_add hc hrem) hder'
      _ = _ := by ring

end FPPCurvature
