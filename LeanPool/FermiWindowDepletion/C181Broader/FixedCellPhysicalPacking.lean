/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.FermiWindowDepletion.C181Broader.FixedCellGridPacking
public import LeanPool.FermiWindowDepletion.C181Broader.FixedCellGramGrade
public import LeanPool.FermiWindowDepletion.C181Broader.FixedCellAllGrades
import all LeanPool.FermiWindowDepletion.C181Broader.FixedCellLaurentExteriorFloor
import all LeanPool.FermiWindowDepletion.C181Broader.Eq10BandMaps
import all LeanPool.FermiWindowDepletion.C181Broader.ForwardTransfer
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Fixed Cell Physical Packing -/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Function
open scoped ENNReal Pointwise Topology

namespace C181Broader

/-- Normalized Haar measure on the unit circle for the physical packing estimates. -/
local instance physPackHaar : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

private theorem fixedCell_pack_bandBox {d : ℕ} {F : Set (Fin d → ℝ)}
    (hF : (0 : Fin d → ℝ) ∈ interior F) :
    ∃ ε : ℝ, 0 < ε ∧
      ∀ x : Fin d → ℝ, (∀ i, |x i| ≤ 2 * ε) → x ∈ F := by
  obtain ⟨u, hu, huF⟩ := Metric.isOpen_iff.mp isOpen_interior 0 hF
  refine ⟨u / 4, by positivity, ?_⟩
  intro x hx
  apply interior_subset
  apply huF
  rw [Metric.mem_ball, dist_zero_right]
  have hnx : ‖x‖ ≤ 2 * (u / 4) := (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => by
    simpa only [Real.norm_eq_abs] using hx i
  linarith only [hnx, hu]

private theorem fixedCell_pack_angularBox {d : ℕ} (A : Set (PhysicalSpace d))
    (hA : (0 : PhysicalSpace d) ∈ interior A) {s : ℝ} (hs : 0 < s) :
    ∃ r : ℝ, 0 < r ∧ r < 1 / 2 ∧
      ∀ y : Fin d → ℝ, (∀ i, |y i| < r) →
        (fun i => (y i : UnitAddCircle)) ∈ interior
          ((fun x : PhysicalSpace d => fun i => ((s / (2 * Real.pi) * x.ofLp i : ℝ) :
            UnitAddCircle))
            '' A) := by
  let h := s / (2 * Real.pi)
  have hp : 0 < h := div_pos hs (by positivity)
  let f : PhysicalSpace d → (Fin d → ℝ) := fun x => (h • x).ofLp
  have fOpen : IsOpenMap f :=
    (PiLp.homeomorph 2 (fun _ : Fin d => ℝ)).isOpenMap.comp (isOpenMap_smul₀ hp.ne')
  have fzero : f 0 = 0 := by simp [f]
  have ozero : (0 : Fin d → ℝ) ∈ f '' interior A := ⟨0, hA, fzero⟩
  have openR : IsOpen (f '' interior A) := fOpen (interior A) isOpen_interior
  obtain ⟨u, hu, hball⟩ := Metric.isOpen_iff.mp openR 0 ozero
  let r := min (u / 2) (1 / 4 : ℝ)
  have hr : 0 < r := lt_min (by positivity) (by norm_num)
  have hru : r < u := (min_le_left _ _).trans_lt (by linarith)
  have hrh : r < 1 / 2 := (min_le_right _ _).trans_lt (by norm_num)
  let q : (Fin d → ℝ) → UnitAddTorus (Fin d) := fun y i => (y i : UnitAddCircle)
  have qopen : IsOpenMap q := by
    change IsOpenMap (Pi.map (fun _ : Fin d => ((↑) : ℝ → UnitAddCircle)))
    exact (IsOpenQuotientMap.piMap (fun _ => QuotientAddGroup.isOpenQuotientMap_mk)).isOpenMap
  have qo : IsOpen (q '' (f '' interior A)) := qopen _ openR
  have sub : q '' (f '' interior A) ⊆
      ((fun x : PhysicalSpace d => fun i => ((s / (2 * Real.pi) * x.ofLp i : ℝ) : UnitAddCircle))
        '' A)
        := by
    rintro z ⟨y, ⟨x, hx, rfl⟩, rfl⟩
    refine ⟨x, interior_subset hx, ?_⟩
    funext i
    change (((s / (2 * Real.pi) * x.ofLp i : ℝ) : UnitAddCircle)) =
      (((h • x).ofLp i : ℝ) : UnitAddCircle)
    rw [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
  refine ⟨r, hr, hrh, fun y hy => interior_maximal sub qo ⟨y, ?_, rfl⟩⟩
  apply hball
  rw [Metric.mem_ball, dist_zero_right]
  exact ((pi_norm_lt_iff hr).2 (fun i => by simpa only [Real.norm_eq_abs] using hy i)).trans hru

private theorem fixedCell_pack_cosine_gap (d : ℕ) {r : ℝ} (hr : 0 < r) (hrh : r < 1 / 2) :
    ∃ Q : ℕ, 0 < Q ∧ ∃ κ : ℝ, 0 < κ ∧
      0 < ((Real.cos (Real.pi * ((Q : ℝ)⁻¹ / 2)))^2)^d ∧
      (Real.cos (Real.pi * r))^2 ≤ ((Real.cos (Real.pi * ((Q : ℝ)⁻¹ / 2)))^2)^d * Real.exp (-κ)
        := by
  let ρ := (Real.cos (Real.pi * r))^2
  let σ (Q : ℕ) := ((Real.cos (Real.pi * ((Q : ℝ)⁻¹ / 2)))^2)^d
  have arg0 : 0 < Real.pi * r := mul_pos Real.pi_pos hr
  have arg1 : Real.pi * r < Real.pi / 2 := by
    nlinarith only [mul_lt_mul_of_pos_left hrh Real.pi_pos]
  have cospos : 0 < Real.cos (Real.pi * r) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith only [arg0, Real.pi_pos], arg1⟩
  have ρpos : 0 < ρ := sq_pos_of_pos cospos
  have ρone : ρ < 1 := by
    have hh := Real.cos_lt_cos_of_nonneg_of_le_pi_div_two (x:=0) (y:=Real.pi * r)
      le_rfl arg1.le arg0
    rw [Real.cos_zero] at hh
    exact (pow_lt_pow_left₀ hh cospos.le two_ne_zero).trans_eq (one_pow 2)
  have lim0 : Tendsto (fun Q : ℕ => ((Q : ℝ)⁻¹ / 2)) atTop (𝓝 0) := by
    simpa only [Function.comp, zero_div] using
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).div_const 2
  have cont : Continuous (fun t : ℝ => ((Real.cos (Real.pi * t))^2)^d) :=
    ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).pow 2).pow d
  have lim : Tendsto σ atTop (𝓝 1) := by
    have h := (cont.tendsto 0).comp lim0
    have hzero : ((Real.cos (Real.pi * (0 : ℝ)))^2)^d = 1 := by simp
    have eqf : (fun t : ℝ => ((Real.cos (Real.pi * t))^2)^d) ∘
        (fun Q : ℕ => ((Q : ℝ)⁻¹ / 2)) = σ := by funext Q; rfl
    rw [hzero, eqf] at h
    exact h
  have ev : ∀ᶠ Q : ℕ in atTop, 0 < Q ∧ ρ < σ Q :=
    (eventually_gt_atTop 0).and (lim.eventually (lt_mem_nhds ρone))
  obtain ⟨Q, hQ, hσρ⟩ := ev.exists
  have hσ : 0 < σ Q := ρpos.trans hσρ
  have p : 0 < ρ / σ Q := div_pos ρpos hσ
  have b : ρ / σ Q < 1 := (div_lt_one hσ).2 hσρ
  let κ := -Real.log (ρ / σ Q)
  refine ⟨Q, hQ, κ, neg_pos.mpr (Real.log_neg p b), hσ, ?_⟩
  change ρ ≤ σ Q * Real.exp (-κ)
  rw [show -κ = Real.log (ρ / σ Q) by simp [κ], Real.exp_log p, mul_div_cancel₀ _ hσ.ne']

private def fixedCell_pack_synthesis {d : ℕ} (K : Finset (LaurentModes d)) :
    LaurentCoeffs d →ₗ[ℂ] UnitCellL2 d where
  toFun p := forwardTorusSource K p.coeff
  map_add' p q := by
    simp only
      [forwardTorusSource, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, add_smul,
        Finset.sum_add_distrib]
  map_smul' c p := by
    simp only [forwardTorusSource, RingHom.id_apply, AddMonoidAlgebra.coeff_smul,
      Finsupp.smul_apply, smul_smul, Finset.smul_sum, smul_eq_mul]

private theorem fixedCell_pack_synthesis_coeff {d : ℕ} (K : Finset (LaurentModes d))
    (p : LaurentCoeffs d) (k : LaurentModes d) :
    UnitAddTorus.mFourierCoeff (fixedCell_pack_synthesis K p) k =
      if k ∈ K then p.coeff k else 0 :=
  fixedCell_forwardTorusSource_coeff K p.coeff k

private def fixedCell_pack_lift {d m Q : ℕ} (K : Finset (LaurentModes d)) :
    (fixedCellGridTrialIndex d m Q → ℂ) →ₗ[ℂ] eq10TorusBand K :=
  ((fixedCell_pack_synthesis K).comp (fixedCellGridTrial d m Q)).codRestrict _ (fun a =>
    (eq10TorusBand_iff K _).2 fun k hk => by
      change UnitAddTorus.mFourierCoeff (fixedCell_pack_synthesis K (fixedCellGridTrial d m Q a))
        k = 0
      rw [fixedCell_pack_synthesis_coeff, ite_eq_right hk])

private theorem fixedCell_pack_lift_inj {d m Q : ℕ} (K : Finset (LaurentModes d))
    (sub : ∀ a : fixedCellGridTrialIndex d m Q → ℂ,
      (fixedCellGridTrial d m Q a).coeff.support ⊆ K)
    (inj : Injective (fixedCellGridTrial d m Q)) : Injective (fixedCell_pack_lift (m:=m) (Q:=Q)
      K) := by
  intro a b e
  apply inj
  ext k
  by_cases hk : k ∈ K
  · have h := congrArg (fun v : eq10TorusBand K => UnitAddTorus.mFourierCoeff (v : UnitCellL2 d)
    k) e
    change UnitAddTorus.mFourierCoeff (fixedCell_pack_synthesis K (fixedCellGridTrial d m Q a)) k =
        UnitAddTorus.mFourierCoeff (fixedCell_pack_synthesis K (fixedCellGridTrial d m Q b)) k at h
    simpa only [fixedCell_pack_synthesis_coeff, ite_eq_left hk] using h
  · have hpa : k ∉ (fixedCellGridTrial d m Q a).coeff.support := fun ha => hk (sub a ha)
    have hpb : k ∉ (fixedCellGridTrial d m Q b).coeff.support := fun hb => hk (sub b hb)
    simp only [Finsupp.mem_support_iff, not_not] at hpa hpb
    exact hpa.trans hpb.symm

private theorem fixedCell_pack_lift_energies {d m Q : ℕ} {h : ℝ} (hh : 0 < h)
    (H : Set (PhysicalSpace d)) (hH : IsCompact H) (cH : Convex ℝ H)
    (inside : H ⊆ centralSpatialCell hh) (K : Finset (LaurentModes d))
    (sub : ∀ a : fixedCellGridTrialIndex d m Q → ℂ,
      (fixedCellGridTrial d m Q a).coeff.support ⊆ K)
    (a : fixedCellGridTrialIndex d m Q → ℂ) :
    let p := fixedCellGridTrial d m Q a
    let v := fixedCell_pack_lift (m:=m) (Q:=Q) K a
    let E := (interior (fixedCellAngularWindow hh H))ᶜ
    ‖v‖^2 = (∫ z, ‖fixedCellLaurentAt z p‖^2) ∧
      ‖v‖^2 - ‖eq10TorusInside hh K H inside v‖^2 =
        (∫ z in E, ‖fixedCellLaurentAt z p‖^2) := by
  dsimp only
  let p := fixedCellGridTrial d m Q a
  let v := fixedCell_pack_lift (m:=m) (Q:=Q) K a
  let g := forwardTorusSource p.coeff.support p.coeff
  have eg : (v : UnitCellL2 d) = g := by
    change forwardTorusSource K p.coeff = forwardTorusSource p.coeff.support p.coeff
    unfold forwardTorusSource
    symm
    exact Finset.sum_subset (sub a) (fun k _ hk => by
      simp only [Finsupp.mem_support_iff, not_not] at hk
      rw [hk, zero_smul])
  have rep : ⇑g =ᵐ[volume] (fun z => fixedCellLaurentAt z p) := by
    simpa only [g, fixedCellLaurentAt_readback, Finsupp.sum] using
      forwardTorusSource_rep p.coeff.support p.coeff
  constructor
  · change ‖(v : UnitCellL2 d)‖^2 = _
    rw [eg]
    exact C182TriadOp.normSq_of_rep g rep
  · change ‖(v : UnitCellL2 d)‖^2 - ‖scaledApertureRestriction hh H inside (v : UnitCellL2 d)‖^2
    = _
    rw [eg, fixedCell_closed_exterior_restrict_eq hh H hH cH inside]
    exact fixedCell_laurent_exterior_energy hh H hH.measurableSet inside p

/-- The Laurent packing is an actual dimension-order linear subspace of the
Eq. (10) torus Hilbert band. From the printed interior hypotheses on A and F,
one single set of positive constants applies at every n>0, with the exact
same physical aperture G. The bound is on the full image, not on individual
mode vectors. This lemma ends before the finite min–max and action steps. -/
theorem fixedCell_printed_native_grid_packing {d : ℕ}
    (F : Set (Fin d → ℝ)) (inF : (0 : Fin d → ℝ) ∈ interior F)
    (A : Set (PhysicalSpace d)) (hAc : IsCompact A) (hAv : Convex ℝ A)
    (inA : (0 : PhysicalSpace d) ∈ interior A) {s : ℝ} (hs : 0 < s) :
    ∃ (ε κ : ℝ) (Q : ℕ), 0 < ε ∧ 0 < κ ∧ 0 < Q ∧
      ∀ {n : ℕ} (_hn : 0 < n) (K : Finset (LaurentModes d))
        (_hK : ∀ k, k ∈ K ↔ k ∈ fixedCellLaurentGrade F n)
        (hL : 0 < 2 * Real.pi * (n : ℝ))
        (inside : (s * (n : ℝ)) • A ⊆ centralSpatialCell (inv_pos.mpr hL)),
        let I := fixedCellGridTrialIndex d (fixedCellGridTrialDegree ε n) Q
        let G := eq10TorusInside (inv_pos.mpr hL) K ((s * (n : ℝ)) • A) inside
        ∃ J : (I → ℂ) →ₗ[ℂ] eq10TorusBand K,
          Injective J ∧ ((ε / (Q : ℝ)) * n)^d ≤ (Fintype.card I : ℝ) ∧
          ∀ a : I → ℂ,
            ‖J a‖^2 - ‖G (J a)‖^2 ≤
              ((Q : ℝ)^d * Real.exp (2 * κ)) * Real.exp (-2 * κ * ε * n) * ‖J a‖^2 := by
  obtain ⟨ε, hε, hBox⟩ := fixedCell_pack_bandBox inF
  obtain ⟨r, hr, hrh, cube⟩ := fixedCell_pack_angularBox A inA hs
  obtain ⟨Q, hQ, κ, hκ, hσ, gap⟩ := fixedCell_pack_cosine_gap d hr hrh
  refine ⟨ε, κ, Q, hε, hκ, hQ, ?_⟩
  intro n hn K hK hL inside
  dsimp only
  let m := fixedCellGridTrialDegree ε n
  let I := fixedCellGridTrialIndex d m Q
  let H := (s * (n : ℝ)) • A
  let G := eq10TorusInside (inv_pos.mpr hL) K H inside
  have sub (a : I → ℂ) : (fixedCellGridTrial d m Q a).coeff.support ⊆ K := by
    intro k hk
    exact (hK k).2 (fixedCell_gridTrial_support_grade hn hε.le hBox a k hk)
  let J := fixedCell_pack_lift (m:=m) (Q:=Q) K
  refine ⟨J, fixedCell_pack_lift_inj K sub (fixedCell_gridTrial_injective hQ hσ),
    (fixedCell_gridTrial_count (d:=d) (n:=n) hQ hε.le).2, ?_⟩
  intro a
  change ‖J a‖^2 - ‖G (J a)‖^2 ≤ _
  obtain ⟨norm, defect⟩ := fixedCell_pack_lift_energies (inv_pos.mpr hL) H
    (hAc.smul _) (hAv.smul _) inside K sub a
  have cube' (y : Fin d → ℝ) (hy : ∀ i, |y i| < r) :
      (fun i => (y i : UnitAddCircle)) ∈ interior (fixedCellAngularWindow (inv_pos.mpr hL) H) := by
    rw [fixedCell_printed_same_angular_window hn s A hL inside]
    exact cube y hy
  rw [defect, norm]
  exact fixedCell_gridTrial_exponential_leakage hQ hL H hr.le hκ cube' hσ gap a

end C181Broader
