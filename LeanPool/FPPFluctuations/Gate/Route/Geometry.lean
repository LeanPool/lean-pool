/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Gate.Defs
import LeanPool.FPPFluctuations.IsotropicVariance.Paper.Proofs.Labels.Geometry
import LeanPool.FPPFluctuations.IsotropicVariance.Infra.Measurability.MinimizerMeasurable
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Geometry of the entering prefix (growth.tex, l.628–645) -/

public section

open IsotropicVariance IsotropicVariance.Paper Set Metric

namespace FPPFluctuations.Gate

open Strip

private theorem route_dist_sq_xi_eta (p : Pt 1) (θ : ℝ) (x y : Pt 1) :
    dist x y ^ 2 = (xi p θ x - xi p θ y) ^ 2 + (eta p θ x - eta p θ y) ^ 2 := by
  rw [Proofs.Labels.dist_sq_eq_lon_tr, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one]
  change (Pt.lon x - Pt.lon y) ^ 2 + (trv x - trv y) ^ 2 = _
  unfold xi eta
  linear_combination
    (-((Pt.lon x - Pt.lon y) ^ 2 + (trv x - trv y) ^ 2)) * Real.sin_sq_add_cos_sq θ

theorem route_abs_xi_sub_le_dist (p : Pt 1) (θ : ℝ) (x y : Pt 1) :
    |xi p θ x - xi p θ y| ≤ dist x y := by
  rw [← pow_le_pow_iff_left₀ (abs_nonneg _) dist_nonneg two_ne_zero, sq_abs,
    route_dist_sq_xi_eta]
  linarith only [sq_nonneg (eta p θ x - eta p θ y)]

private theorem route_abs_eta_sub_le_dist (p : Pt 1) (θ : ℝ) (x y : Pt 1) :
    |eta p θ x - eta p θ y| ≤ dist x y := by
  rw [← pow_le_pow_iff_left₀ (abs_nonneg _) dist_nonneg two_ne_zero, sq_abs,
    route_dist_sq_xi_eta]
  linarith only [sq_nonneg (xi p θ x - xi p θ y)]

private theorem route_continuous_trv : Continuous trv :=
  Infra.Slab.continuous_tr_apply (0 : Fin 1)

private theorem route_continuous_xi (p : Pt 1) (θ : ℝ) : Continuous (xi p θ) :=
  ((Pt.continuous_lon.sub (continuous_const (y := Pt.lon p))).mul
    (continuous_const (y := Real.cos θ))).add
      ((route_continuous_trv.sub (continuous_const (y := trv p))).mul
        (continuous_const (y := Real.sin θ)))

private theorem route_continuous_eta (p : Pt 1) (θ : ℝ) : Continuous (eta p θ) :=
  ((route_continuous_trv.sub (continuous_const (y := trv p))).mul
    (continuous_const (y := Real.cos θ))).sub
      ((Pt.continuous_lon.sub (continuous_const (y := Pt.lon p))).mul
        (continuous_const (y := Real.sin θ)))

private theorem route_dist_le_abs_xi_add_abs_eta (p : Pt 1) (θ : ℝ) (x : Pt 1) :
    dist x p ≤ |xi p θ x| + |eta p θ x| := by
  rw [← pow_le_pow_iff_left₀ dist_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) two_ne_zero,
    route_dist_sq_xi_eta p θ]
  have hx : xi p θ p = 0 := by simp [xi]
  have hy : eta p θ p = 0 := by simp [eta]
  rw [hx, hy, sub_zero, sub_zero]
  nlinarith only [sq_abs (xi p θ x), sq_abs (eta p θ x),
    mul_nonneg (abs_nonneg (xi p θ x)) (abs_nonneg (eta p θ x))]

/-- Longitudinal and transverse bounds on the closed two-neighborhood. -/
theorem route_gateBox_bounds {p x : Pt 1} {θ σ K P ℓ H : ℝ}
    (hx : x ∈ gateBox p θ σ K P ℓ H) (hσ : σ ∈ ({-1, 1} : Finset ℝ))
    (hK : 2 ≤ K) (hP : 20 ≤ P) (hℓ : 2 ≤ ℓ)
    (hw : 2 ≤ Real.sqrt (ℓ * H)) (hKw : 2 * K * Real.sqrt (ℓ * H) ≤ ℓ) :
    P * ℓ - 2 ≤ xi p θ x ∧ xi p θ x ≤ (P + 1) * ℓ + 2 ∧
    |eta p θ x - σ * K * Real.sqrt (ℓ * H)| ≤ Real.sqrt (ℓ * H) + 2 ∧
    |eta p θ x| ≤ 2 * K * Real.sqrt (ℓ * H) ∧ dist x p ≤ (P + 3) * ℓ := by
  let w := Real.sqrt (ℓ * H)
  have hc : IsClosed (gateRect p θ σ K P ℓ H) :=
    ((isClosed_le continuous_const (route_continuous_xi p θ)).inter
      ((isClosed_le (route_continuous_xi p θ) continuous_const).inter
      (isClosed_le ((route_continuous_eta p θ).sub continuous_const).abs continuous_const)))
  change x ∈ cthickening 2 (gateRect p θ σ K P ℓ H) at hx
  rw [hc.cthickening_eq_biUnion_closedBall (by norm_num)] at hx
  simp only [mem_iUnion, mem_closedBall] at hx
  obtain ⟨y, hy, hxy⟩ := hx
  change P * ℓ ≤ xi p θ y ∧ xi p θ y ≤ (P + 1) * ℓ ∧
    |eta p θ y - σ * K * w| ≤ w at hy
  have hxi := abs_le.mp ((route_abs_xi_sub_le_dist p θ x y).trans hxy)
  have hη := (route_abs_eta_sub_le_dist p θ x y).trans hxy
  have hl : P * ℓ - 2 ≤ xi p θ x := by linarith only [hxi.1, hy.1]
  have hu : xi p θ x ≤ (P + 1) * ℓ + 2 := by linarith only [hxi.2, hy.2.1]
  have hshift : |eta p θ x - σ * K * w| ≤ w + 2 := by
    calc
      _ = |(eta p θ x - eta p θ y) + (eta p θ y - σ * K * w)| := by congr 1; ring
      _ ≤ _ := (abs_add_le ..).trans (by linarith only [hη, hy.2.2])
  have hs : |σ| = 1 := by
    rcases (show σ = -1 ∨ σ = 1 by simpa only [Finset.mem_insert, Finset.mem_singleton] using hσ)
      with rfl | rfl
    · norm_num
    · exact abs_one
  have hsKw : |σ * K * w| = K * w := by
    rw [abs_mul, abs_mul, hs, one_mul, abs_of_nonneg (by linarith only [hK]),
      abs_of_nonneg (by linarith only [hw])]
  have htrans : |eta p θ x| ≤ 2 * K * w := by
    have ht := abs_add_le (eta p θ x - σ * K * w) (σ * K * w)
    rw [sub_add_cancel, hsKw] at ht
    nlinarith only [ht, hshift, hw, mul_nonneg (show 0 ≤ K - 2 by linarith only [hK])
      (show 0 ≤ w by linarith only [hw])]
  refine ⟨hl, hu, hshift, htrans, ?_⟩
  have hPx : 2 ≤ P * ℓ := by
    nlinarith only [hℓ, mul_nonneg (show 0 ≤ P - 1 by linarith only [hP])
      (show 0 ≤ ℓ by linarith only [hℓ])]
  have hpos : 0 ≤ xi p θ x := by linarith only [hl, hPx]
  have := route_dist_le_abs_xi_add_abs_eta p θ x
  rw [abs_of_nonneg hpos] at this
  linarith only [this, hu, htrans, hKw, hℓ]

/-- The excess in the longitudinal advance controls the transverse displacement. -/
theorem route_across_of_deviation {C₂ C₃ K Λ ℓ H : ℝ} {p z u : Pt 1} {θ : ℝ}
    (hC₂ : 0 < C₂) (hC₃ : 0 ≤ C₃) (hΛ : 0 < Λ) (hℓ : 0 < ℓ) (hH : 0 < H)
    (hΛ₁ : 40 * C₂ ≤ Λ) (hΛ₂ : 80 * C₂ * K ^ 2 ≤ Λ)
    (hz : |eta p θ z| ≤ 2 * K * Real.sqrt (ℓ * H))
    (hu : dist z u ≤ 5 * ℓ)
    (hdev : dist z u - (xi p θ z - xi p θ u) ≤
      C₃ * H + C₂ * eta p θ u ^ 2 / (Λ * ℓ)) :
    |eta p θ u - eta p θ z| ≤ Real.sqrt (20 * C₃ + 2) * Real.sqrt (ℓ * H) := by
  let X := eta p θ u - eta p θ z
  let w := Real.sqrt (ℓ * H)
  have hw : w ^ 2 = ℓ * H := Real.sq_sqrt (mul_nonneg hℓ.le hH.le)
  have hsum := abs_le.mp (route_abs_xi_sub_le_dist p θ z u)
  have hmult₀ : 0 ≤ dist z u + (xi p θ z - xi p θ u) := by linarith only [hsum.1]
  have hmult₁ : dist z u + (xi p θ z - xi p θ u) ≤ 10 * ℓ :=
    by linarith only [hsum.2, hu]
  have hrhs : 0 ≤ C₃ * H + C₂ * eta p θ u ^ 2 / (Λ * ℓ) := by positivity
  have hdist := route_dist_sq_xi_eta p θ z u
  have hprod := mul_le_mul hdev hmult₁ hmult₀ hrhs
  have hstep : X ^ 2 ≤ 10 * C₃ * w ^ 2 + 10 * C₂ / Λ * eta p θ u ^ 2 := by
    have hid : (C₃ * H + C₂ * eta p θ u ^ 2 / (Λ * ℓ)) * (10 * ℓ) =
        10 * C₃ * w ^ 2 + 10 * C₂ / Λ * eta p θ u ^ 2 := by
      rw [hw]
      field_simp
    rw [hid] at hprod
    dsimp [X]
    nlinarith only [hdist, hprod]
  have hzsq : eta p θ z ^ 2 ≤ (2 * K * w) ^ 2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hz 2
  have husq : eta p θ u ^ 2 ≤ 2 * X ^ 2 + 8 * K ^ 2 * w ^ 2 := by
    dsimp [X]
    nlinarith only [hzsq, sq_nonneg (eta p θ u - 2 * eta p θ z)]
  have hbound : X ^ 2 ≤ (20 * C₃ + 2) * w ^ 2 := by
    have ha : 20 * C₂ / Λ ≤ 1 / 2 := by
      apply (div_le_iff₀ hΛ).2
      linarith only [hΛ₁]
    have hb : 80 * C₂ * K ^ 2 / Λ ≤ 1 := by
      exact (div_le_iff₀ hΛ).2 (by simpa only [one_mul] using hΛ₂)
    have h₁ := mul_le_mul_of_nonneg_left husq
      (show 0 ≤ 10 * C₂ / Λ by positivity)
    have h₂ := mul_le_mul_of_nonneg_right ha (sq_nonneg X)
    have h₃ := mul_le_mul_of_nonneg_right hb (sq_nonneg w)
    linear_combination 2 * hstep + 2 * h₁ + 2 * h₂ + 2 * h₃
  have hs : (Real.sqrt (20 * C₃ + 2)) ^ 2 = 20 * C₃ + 2 :=
    Real.sq_sqrt (by positivity)
  have hpos : 0 ≤ Real.sqrt (20 * C₃ + 2) * w := by positivity
  rw [← pow_le_pow_iff_left₀ (abs_nonneg _) hpos two_ne_zero, sq_abs, mul_pow, hs]
  exact hbound

/-- Cross the offset segment after the last point at distance five lengths from the entry. -/
theorem route_exists_offset {p : Pt 1} {θ σ K P ℓ H C₄ : ℝ}
    (γ : RectifiableCurve (Pt 1)) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hℓ : 2 < ℓ) (hK : 2 * (C₄ + 2) ≤ K) (hw : 2 ≤ Real.sqrt (ℓ * H))
    (hstart : 5 * ℓ < dist (γ.toFun 0) (γ.toFun t))
    (hentry₁ : P * ℓ - 2 ≤ xi p θ (γ.toFun t))
    (hentry₂ : xi p θ (γ.toFun t) ≤ (P + 1) * ℓ + 2)
    (hentry₃ : |eta p θ (γ.toFun t) - σ * K * Real.sqrt (ℓ * H)| ≤ Real.sqrt (ℓ * H) + 2)
    (hacross : ∀ s ∈ Icc (0 : ℝ) t, dist (γ.toFun s) (γ.toFun t) ≤ 5 * ℓ →
      |eta p θ (γ.toFun s) - eta p θ (γ.toFun t)| ≤ C₄ * Real.sqrt (ℓ * H))
    (hback : ∀ s ∈ Icc (0 : ℝ) t, dist (γ.toFun s) (γ.toFun t) = 5 * ℓ →
      xi p θ (γ.toFun s) ≤ xi p θ (γ.toFun t) - 4 * ℓ) :
    ∃ s ∈ Ico (0 : ℝ) t, γ.toFun s ∈ offsetSeg p θ σ K P ℓ H := by
  let f := fun s => dist (γ.clamped s) (γ.toFun t)
  have hc : Continuous f := γ.continuous_clamped.dist continuous_const
  have hf (s : ℝ) (hs : s ∈ Icc (0 : ℝ) t) :
      f s = dist (γ.toFun s) (γ.toFun t) :=
    congrArg (dist · (γ.toFun t)) (γ.clamped_eq (Icc_subset_Icc le_rfl ht.2 hs))
  have hft : f t = 0 := (hf t ⟨ht.1, le_rfl⟩).trans (dist_self _)
  have h5 : 5 * ℓ ∈ Icc (f t) (f 0) :=
    ⟨by linarith only [hℓ, hft], (hf 0 ⟨le_rfl, ht.1⟩).symm ▸ hstart.le⟩
  let S := Icc (0 : ℝ) t ∩ f ⁻¹' ({5 * ℓ} : Set ℝ)
  have hS : IsCompact S :=
    isCompact_Icc.of_isClosed_subset (isClosed_Icc.inter (isClosed_singleton.preimage hc))
      inter_subset_left
  obtain ⟨a, ha, hamax⟩ := hS.exists_isGreatest (intermediate_value_Icc' ht.1 hc.continuousOn h5)
  have haI : a ∈ Icc 0 t := ha.1
  have ha5 : f a = 5 * ℓ := ha.2
  have hnear (s : ℝ) (hs : s ∈ Icc a t) : f s ≤ 5 * ℓ := by
    by_contra! h
    obtain ⟨b, hb, hb5⟩ := intermediate_value_Icc' hs.2
      hc.continuousOn
      (show 5 * ℓ ∈ Icc (f t) (f s) from ⟨h5.1, h.le⟩)
    have hba := hamax (show b ∈ S from ⟨⟨haI.1.trans (hs.1.trans hb.1), hb.2⟩, hb5⟩)
    have hbs : b = s := le_antisymm (hba.trans hs.1) hb.1
    exact h.ne ((congrArg f hbs.symm).trans hb5).symm
  have hxa := hback a haI ((hf a haI).symm.trans ha5)
  have hlo : xi p θ (γ.toFun a) ≤ (P - 2) * ℓ := by
    linarith only [hxa, hentry₂, hℓ]
  have hhi : (P - 2) * ℓ < xi p θ (γ.toFun t) := by
    linarith only [hentry₁, hℓ]
  have hξ : ContinuousOn (fun s => xi p θ (γ.toFun s)) (Icc a t) :=
    (route_continuous_xi p θ).comp_continuousOn
      (γ.continuousOn.mono (Icc_subset_Icc haI.1 ht.2))
  obtain ⟨s, hs, hsξ⟩ := intermediate_value_Icc haI.2 hξ ⟨hlo, hhi.le⟩
  have hsI : s ∈ Icc (0 : ℝ) t := ⟨haI.1.trans hs.1, hs.2⟩
  have hst : s < t := hs.2.lt_of_ne (by
    intro he
    rw [he] at hsξ
    exact hhi.ne hsξ.symm)
  refine ⟨s, ⟨hsI.1, hst⟩, hsξ, ?_⟩
  calc
    _ = |(eta p θ (γ.toFun s) - eta p θ (γ.toFun t)) +
        (eta p θ (γ.toFun t) - σ * K * Real.sqrt (ℓ * H))| := by congr 1; ring
    _ ≤ _ := (abs_add_le ..).trans (by
      have hm := mul_le_mul_of_nonneg_right hK (Real.sqrt_nonneg (ℓ * H))
      linarith only [hacross s hsI ((hf s hsI).symm.le.trans (hnear s hs)), hentry₃, hm, hw])

end FPPFluctuations.Gate
