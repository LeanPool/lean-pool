/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.FermiWindowDepletion.C181Broader.FixedCellPhysicalPacking
public import LeanPool.FermiWindowDepletion.C181Broader.FixedCellHardActionLimit
import all LeanPool.FermiWindowDepletion.C181Broader.FixedCellHardActionLimit
import all LeanPool.FermiWindowDepletion.C181Broader.Eq10FixedBody
import all LeanPool.FermiWindowDepletion.C181Broader.Eq10ActionComparison
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Fixed Cell Positive Roof -/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Function ContinuousLinearMap
open scoped ENNReal Pointwise Topology InnerProductSpace

namespace C181Broader

/-- The hard action of the actual native Eq. (10) aperture, at discount zero,
counts at full multiplicity all defects trapped by the whole trial range. -/
private theorem fixedCell_action_trial_lower {d : ℕ} (hd : 0 < d)
    {L : ℝ} (hL : 0 < L) (K : Finset (LaurentModes d))
    (H : Set (PhysicalSpace d)) (hH : IsCompact H)
    (hSmall : ∀ x ∈ H, ∀ i, |x.ofLp i| ≤ L / 8)
    (inside : H ⊆ centralSpatialCell (inv_pos.mpr hL))
    {U : Type} [Fintype U] (J : (U → ℂ) →ₗ[ℂ] eq10TorusBand K)
    (inj : Injective J) {c a : ℝ}
    (trial : let G := eq10TorusInside (inv_pos.mpr hL) K H inside
      ∀ x, ‖J x‖ ^ 2 - ‖G (J x)‖ ^ 2 ≤ Real.exp (-c) * ‖J x‖ ^ 2)
    (act : IsEq10SpatialAction (eq10TorusInside (inv_pos.mpr hL) K H inside) 0 a) :
    (Fintype.card U : ℝ) * c ≤ a := by
  classical
  let X := eq10TorusBand K
  let G := eq10TorusInside (inv_pos.mpr hL) K H inside
  let Y := Lp ℂ 2 ((volume : Measure (PhysicalSpace d)).restrict H)
  have gap : ‖G‖ < 1 := eq10TorusInside_norm_lt_one hd hL K H hH.measurableSet hSmall inside
  have fH : volume H ≠ ⊤ := hH.measure_lt_top.ne
  obtain ⟨I, b, l, δ, hδ, eig, h0, hfloor, summ, _⟩ := eq10GramFromTrace G gap
    (fun v hv u => eq10TorusInside_traceBudget hL K H fH inside v hv u)
  let T : X →L[ℂ] X := ContinuousLinearMap.id ℂ X - (G.adjoint ∘L G)
  let δs (i : I) := 1 - l i
  have symm : T.IsSymmetric := by
    apply LinearMap.IsSymmetric.id.sub
    intro v w
    change inner ℂ (G.adjoint (G v)) w = inner ℂ v (G.adjoint (G w))
    rw [adjoint_inner_left, adjoint_inner_right]
  have eigT (i : I) : T (b i) = (δs i : ℂ) • b i := by
    change b i - (G.adjoint ∘L G) (b i) = _
    rw [eig i]
    simp only [δs, Complex.ofReal_sub, Complex.ofReal_one]
    simpa only [one_smul] using (sub_smul (1 : ℂ) (l i : ℂ) (b i)).symm
  have energy (v : X) : (inner ℂ v (T v)).re = ‖v‖^2 - ‖G v‖^2 := by
    change (inner ℂ v (v - (G.adjoint ∘L G) v)).re = _
    rw [inner_sub_right, Complex.sub_re]
    change RCLike.re (inner ℂ v v) - RCLike.re (inner ℂ v ((G.adjoint ∘L G) v)) = _
    rw [inner_self_eq_norm_sq, ← G.apply_norm_sq_eq_inner_adjoint_right v]
  let V := LinearMap.range J
  have rangeTrial : ∀ v ∈ V, (inner ℂ v (T v)).re ≤ Real.exp (-c) * ‖v‖^2 := by
    intro v hv
    obtain ⟨x, rfl⟩ := hv
    rw [energy]
    exact trial x
  have dimV : Module.finrank ℂ V = Fintype.card U :=
    ((LinearEquiv.ofInjective J inj).finrank_eq).symm.trans (Module.finrank_fintype_fun_eq_card ℂ)
  obtain ⟨t, tc, small⟩ := C182Rank.minmax_eigenindex_count b T symm δs eigT _ V rangeTrial
  let costs (i : I) := eq10ModeAction 0 (l i)
  have nonneg (i : I) : 0 ≤ costs i := by
    exact eq10ModeAction_nonneg (le_refl 0) (by norm_num) (h0 i) (by linarith only [hδ, hfloor i])
  have scost : Summable costs :=
    eq10ModeAction_summable (by norm_num) (le_refl 0) hδ h0 hfloor summ
  have each (i : I) (hi : i ∈ t) : c ≤ costs i := by
    have p : 0 < δs i := hδ.trans_le (hfloor i)
    have hlog := Real.log_le_log p (small i hi)
    rw [Real.log_exp] at hlog
    have hcost : costs i = -Real.log (δs i) := by simp [costs, δs, eq10ModeAction]
    rw [hcost]
    linarith only [hlog]
  have actionEq : a = ∑' i, costs i := by
    obtain ⟨Z, u, _⟩ := exists_hilbertBasis (𝕜:=ℂ) (E:=Y)
    exact tendsto_nhds_unique (act u) (eq10_spatial_determinant_action G b l eig hδ
      (le_refl 0) (by norm_num) h0 hfloor summ u)
  calc
    (Fintype.card U : ℝ) * c = ∑ _i ∈ t, c := by
      rw [Finset.sum_const, nsmul_eq_mul, tc, dimV]
    _ ≤ ∑ i ∈ t, costs i := Finset.sum_le_sum each
    _ ≤ a := by
      rw [actionEq]
      exact scost.sum_le_tsum t (fun i _ => nonneg i)

/-- Strictly positive integral of the exact fixed-cell directional roof in
Eq. (8), with its actual R=sn spatial action, not a plane or stochastic limit.
The positive lower constant is furnished by all the packed modes at once. -/
theorem fixedCell_printed_positive_hard_roof {d N : ℕ} (hd : 0 < d)
    (F : Set (Fin d → ℝ)) (hF : IsCompact F) (cF : Convex ℝ F)
    (inF : (0 : Fin d → ℝ) ∈ interior F)
    (A : Set (PhysicalSpace d)) (hAc : IsCompact A) (hAv : Convex ℝ A)
    (inA : (0 : PhysicalSpace d) ∈ interior A)
    {s κ M Amax D : ℝ} (hs : 0 < s) (hk : 0 < κ)
    (hM : 1 ≤ M) (hAmax : 0 ≤ Amax) (hD : 0 ≤ D)
    (body : ∀ x ∈ A, ‖x‖ ≤ Amax) (small : s * Amax ≤ Real.pi / 4)
    (Nr : 1 ≤ s * (N : ℝ))
    (Nd : 1 ≤ (κ * s) * (2 * Real.pi * (N : ℝ)) / 64)
    (rate : C182LargeR.shiftRate M Amax + Real.log (8 * ((64 / Real.pi) * (d : ℝ)) ^ 2)
      ≤ (Real.pi * Real.log 4) * κ / 16)
    (B : Set (PhysicalSpace d)) (hB : MeasurableSet B)
    (pad : ∀ u ∈ (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm '' F,
      ∀ x : PhysicalSpace d, (∀ i, |x.ofLp i| ≤ κ * s) → u + x ∈ B)
    (freq : ∀ x ∈ eq10CycleBand B, ‖x‖ ≤ M)
    (box : ∀ u ∈ F, ∀ i, |u i| ≤ D) :
    let E := (interior ((fun x : PhysicalSpace d => fun i =>
      ((s / (2 * Real.pi) * x.ofLp i : ℝ) : UnitAddCircle)) '' A))ᶜ
    ∃ (K : ℕ → Finset (LaurentModes d)) (roof : (Fin d → ℝ) → ℝ)
      (act : ℕ → ℝ) (ε θ : ℝ) (Q : ℕ),
      0 < ε ∧ 0 < θ ∧ 0 < Q ∧
      (∀ n k, k ∈ K n ↔ k ∈ fixedCellLaurentGrade F n) ∧
      Integrable roof volume ∧
      ((ε / (Q : ℝ))^d * (θ * ε)) / 2 ≤ (∫ x, roof x ∂volume) ∧
      0 < (∫ x, roof x ∂volume) ∧
      (∀ x ∉ interior F, roof x = 0) ∧
      (∀ x ∈ interior F, ∀ k : ℕ → LaurentModes d,
        (∀ᶠ n : ℕ in atTop, k n ∈ fixedCellLaurentGrade F n) →
        Tendsto (fun n => fixedCellRaySlope n (k n)) atTop (𝓝 x) →
        Tendsto (fun n => -(fixedCellPrintedT F E n (k n) / (n : ℝ))) atTop (𝓝 (roof x))) ∧
      (∀ (n : ℕ), 0 < n → ∃ (hL : 0 < 2 * Real.pi * (n : ℝ))
          (inside : (s * (n : ℝ)) • A ⊆ centralSpatialCell (inv_pos.mpr hL)),
        IsEq10SpatialAction
          (eq10TorusInside (inv_pos.mpr hL) (K n) ((s * (n : ℝ)) • A) inside) 0 (act n)) ∧
      Tendsto (fun n : ℕ => act n / (s * (n : ℝ))^(d + 1)) atTop
        (𝓝 ((2 : ℝ) * (∫ x, roof x ∂volume) / s^(d + 1))) := by
  classical
  dsimp only
  obtain ⟨K, roof, act, hK, ri, _, ro, rDir, rAct, lim⟩ :=
    fixedCell_printed_hard_spatial_limit hd F hF cF (interior_subset inF) A hAc hAv
      hs hk hM hAmax hD body small Nr Nd rate B hB pad freq box
  obtain ⟨ε, θ, Q, he, hθ, hQ, packing⟩ :=
    fixedCell_printed_native_grid_packing F inF A hAc hAv inA hs
  let α := θ * ε
  let C := ((Q : ℝ)^d * Real.exp (2 * θ))
  let b := (ε / (Q : ℝ))^d * α
  have αpos : 0 < α := mul_pos hθ he
  have Cpos : 0 < C := mul_pos (pow_pos (Nat.cast_pos.mpr hQ) _) (Real.exp_pos _)
  have bpos : 0 < b := mul_pos (pow_pos (div_pos he (Nat.cast_pos.mpr hQ)) _) αpos
  have eventually : ∀ᶠ n : ℕ in atTop, 0 < n ∧ Real.log C ≤ α * (n : ℝ) :=
    (eventually_gt_atTop 0).and
      (((tendsto_natCast_atTop_atTop (R:=ℝ)).const_mul_atTop αpos).eventually_ge_atTop (Real.log
        C))
  have scaledLower : ∀ᶠ n : ℕ in atTop,
      b / s^(d + 1) ≤ act n / (s * (n : ℝ))^(d + 1) := by
    filter_upwards [eventually] with n h
    obtain ⟨hn, large⟩ := h
    obtain ⟨hL, inside, IsAct⟩ := rAct n hn
    obtain ⟨_, hSmall, _⟩ := fixedCell_physical_geometry hn A hs body small hL
    obtain ⟨J, inj, count, joint⟩ := packing hn (K n) (hK n) hL inside
    let H := (s * (n : ℝ)) • A
    let G := eq10TorusInside (inv_pos.mpr hL) (K n) H inside
    have th : C * Real.exp (-2 * θ * ε * n) ≤ Real.exp (-(α * (n : ℝ))) := by
      rw [← Real.exp_log Cpos, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      change Real.log C + -2 * θ * ε * n ≤ -(θ * ε * (n : ℝ))
      change Real.log C ≤ θ * ε * (n : ℝ) at large
      nlinarith only [large]
    have tr (x) : ‖J x‖^2 - ‖G (J x)‖^2 ≤ Real.exp (-(α * (n : ℝ))) * ‖J x‖^2 :=
      (joint x).trans (mul_le_mul_of_nonneg_right th (sq_nonneg _))
    have raw := fixedCell_action_trial_lower hd hL (K n) H (hAc.smul _) hSmall inside J inj tr
      IsAct
    have pn : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
    have hraw : ((ε / (Q : ℝ)) * n)^d * (α * n) ≤ act n :=
      (mul_le_mul_of_nonneg_right count (mul_nonneg αpos.le pn.le)).trans raw
    apply (le_div_iff₀ (pow_pos (mul_pos hs pn) _)).2
    calc
      (b / s^(d + 1)) * (s * (n : ℝ))^(d + 1) = b * (n : ℝ)^(d + 1) := by
        rw [mul_pow, ← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero _ hs.ne')]
      _ = ((ε / (Q : ℝ)) * n)^d * (α * n) := by
        rw [mul_pow, pow_succ]
        dsimp only [b]
        ring
      _ ≤ _ := hraw
  have ext := ge_of_tendsto lim scaledLower
  have lower : b / 2 ≤ ∫ x, roof x ∂volume := by
    have h := mul_le_mul_of_nonneg_right ext ((pow_pos hs (d + 1)).le)
    rw [div_mul_cancel₀ _ (pow_ne_zero _ hs.ne'), div_mul_cancel₀ _ (pow_ne_zero _ hs.ne')] at h
    linarith only [h]
  exact ⟨K, roof, act, ε, θ, Q, he, hθ, hQ, hK, ri, lower,
    (div_pos bpos (by norm_num)).trans_le lower, ro, rDir, rAct, lim⟩

end C181Broader
