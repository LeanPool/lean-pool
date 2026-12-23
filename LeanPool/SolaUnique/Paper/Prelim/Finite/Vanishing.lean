/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Frozen.Capacity.IsQuasiRepOn
public import LeanPool.SolaUnique.Frozen.Sobolev.SobolevSpaceGrad
public import LeanPool.SolaUnique.Frozen.Basic.Trunc
public import Mathlib.Data.EReal.Basic

import LeanPool.SolaUnique.Library.Common.Sobolev.CapacityBasics
import LeanPool.SolaUnique.Library.Common.Sobolev.EnergyNorms
import LeanPool.SolaUnique.Library.Common.Sobolev.NormIntegrals
import LeanPool.SolaUnique.Library.Common.Sobolev.SmoothTests
import LeanPool.SolaUnique.Library.Common.Sobolev.Truncation
import LeanPool.SolaUnique.Paper.Prelim.Qc.ClosureRepresentative
import LeanPool.SolaUnique.Paper.Prelim.Qc.QeSubsequence
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Normalized truncations vanish; `ũ` is finite q.e. (`lem:finite#vanishing`)

From the paper's proof: the second clause of `lem:finite` on
`closure Ω`, taken over from `PLaplace.Paper.lem_finite`. The function `ũ` is the one fixed by the
first clause (`lem_finite.consistent`); it is an argument, with its defining property
`(T_k u)~ = T_k(ũ)` q.e. on `closure Ω` for every `k > 0` as a hypothesis. Under
(eq:linear-growth) with the given `C₁`, `T_k u / k → 0` in `W^{1,p}(Ω)` along real `k → ∞`, for
every choice of the classes of `T_k u`, and `ũ` is finite q.e. on `closure Ω`.
-/

public section

open MeasureTheory Filter Topology

namespace PLaplace.Paper

private theorem tendsto_of_nonnegative_power_bound {α : Type*} {l : Filter α}
    {f b : α → ℝ} {p : ℝ} (hp : 0 < p) (hf : ∀ i, 0 ≤ f i)
    (hfb : ∀ᶠ i in l, f i ^ p ≤ b i) (hb : Tendsto b l (𝓝 0)) :
    Tendsto f l (𝓝 0) := by
  have hr : Tendsto (fun i => f i ^ p) l (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb
      (.of_forall fun i => Real.rpow_nonneg (hf i) p) hfb
  have ht := ((Real.continuous_rpow_const (inv_nonneg.mpr hp.le)).tendsto (0 : ℝ)).comp hr
  rw [Real.zero_rpow (inv_ne_zero hp.ne')] at ht
  exact ht.congr (fun i => Real.rpow_rpow_inv (hf i) hp.ne')

private theorem finite_trunc_energy_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {p k : ℝ} [Fact (1 ≤ p)] (hp : 1 < p) (hk : 0 < k)
    {u : α → ℝ} (hu : Integrable u μ) {w : Lp ℝ (ENNReal.ofReal p) μ}
    (hw : w =ᵐ[μ] fun x => trunc k hk (u x)) :
    ‖k⁻¹ • w‖ ^ p ≤ k⁻¹ * ∫ x, |u x| ∂μ := by
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hk.le),
    Real.mul_rpow (inv_nonneg.mpr hk.le) (norm_nonneg w), ← integral_Lp_norm_rpow]
  have hI : ∫ x, ‖w x‖ ^ p ∂μ ≤ ∫ x, k ^ (p - 1) * |u x| ∂μ := by
    refine integral_mono_ae (integrable_norm_rpow w) (hu.abs.const_mul _) ?_
    filter_upwards [hw] with x hx
    rw [hx, Real.norm_eq_abs]
    nth_rw 1 [show p = (p - 1) + 1 by ring]
    rw [Real.rpow_add_one' (abs_nonneg _) (by linarith)]
    have h1 := Real.rpow_le_rpow (abs_nonneg (trunc k hk (u x)))
      (abs_trunc_le_height k hk (u x)) (sub_nonneg.mpr hp.le)
    exact mul_le_mul h1 (abs_trunc_le k hk (u x)) (abs_nonneg _) (Real.rpow_nonneg hk.le _)
  rw [integral_const_mul] at hI
  calc
    k⁻¹ ^ p * (∫ x, ‖w x‖ ^ p ∂μ) ≤ k⁻¹ ^ p * (k ^ (p - 1) * ∫ x, |u x| ∂μ) :=
      mul_le_mul_of_nonneg_left hI (Real.rpow_nonneg (inv_nonneg.mpr hk.le) _)
    _ = _ := by
      rw [← mul_assoc, ← Real.rpow_neg_eq_inv_rpow, ← Real.rpow_add hk,
        show -p + (p - 1) = -1 by ring, Real.rpow_neg_one]

private theorem finite_quasiRep_smul {n : ℕ} {p : ℝ} [Fact (1 ≤ p)] {c : ℝ} (hc : c ≠ 0)
    {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    {hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ))}
    {hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ))}
    {w : SobolevSpace Ω p} {f : (Fin n → ℝ) → ℝ}
    (hf : IsQuasiRepOn p Problem.neumann Ω hΩb hΩL w f) :
    IsQuasiRepOn p Problem.neumann Ω hΩb hΩL (c • w) (fun x => c * f x) := by
  have qc_smul {S : Set (Fin n → ℝ)} {v : (Fin n → ℝ) → ℝ}
      (hv : IsQuasiContinuousOn p S v) (d : ℝ) :
      IsQuasiContinuousOn p S (fun x => d * v x) := by
    intro ε hε
    obtain ⟨O, ho, hcO, hvO⟩ := hv ε hε
    exact ⟨O, ho, hcO, continuousOn_const.mul hvO⟩
  refine ⟨qc_smul hf.1 c, ?_, ?_⟩
  · rw [sobolev_value_smul]
    filter_upwards [hf.2.1, Lp.coeFn_smul c w.value] with x hx hy
    rw [hx, hy, Pi.smul_apply, smul_eq_mul]
  · intro ŵ F hŵ hF
    have him : (c⁻¹ • ŵ).value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] w.value := by
      rw [sobolev_value_smul]
      rw [sobolev_value_smul] at hŵ
      have hsmul := Lp.coeFn_smul c⁻¹ ŵ.value
      simp only [TopologicalSpace.Opens.coe_top, Measure.restrict_univ] at hsmul
      filter_upwards [ae_restrict_of_ae hsmul, hŵ, Lp.coeFn_smul c w.value] with x h1 h2 h3
      rw [h1, Pi.smul_apply, h2, h3, Pi.smul_apply, smul_eq_mul, smul_eq_mul, ← mul_assoc,
        inv_mul_cancel₀ hc, one_mul]
    have hrep : IsQuasiContinuousRep p (c⁻¹ • ŵ) (fun x => c⁻¹ * F x) := by
      refine ⟨qc_smul hF.1 c⁻¹, ?_⟩
      rw [sobolev_value_smul]
      have hsmul := Lp.coeFn_smul c⁻¹ ŵ.value
      simp only [TopologicalSpace.Opens.coe_top, Measure.restrict_univ] at hsmul
      filter_upwards [hsmul, hF.2] with x h1 h2
      rw [h1, h2, Pi.smul_apply, smul_eq_mul]
    refine isPolar_mono ?_ (hf.2.2 (c⁻¹ • ŵ) _ him hrep)
    rintro x ⟨hx, hne⟩
    refine ⟨hx, fun he => hne ?_⟩
    change f x = c⁻¹ * F x at he
    change c * f x = F x
    rw [he, ← mul_assoc, mul_inv_cancel₀ hc, one_mul]

/-- `lem:finite#vanishing`: under (eq:linear-growth), `T_k u / k → 0` in
`W^{1,p}(Ω)` and the consistent representative `ũ` is finite q.e. on `closure Ω`. -/
theorem lem_finite.vanishing {n : ℕ} (p : ℝ) (hp : 2 < p) (hpn : p < (n : ℝ)) :
    letI : Fact (1 ≤ p) := ⟨le_of_lt (one_lt_two.trans hp)⟩
    ∀ (Ω : TopologicalSpace.Opens (Fin n → ℝ))
        (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
        (_hΩc : IsConnected (Ω : Set (Fin n → ℝ)))
        (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ))),
      ∀ u : (Fin n → ℝ) → ℝ, Integrable u (volume.restrict (Ω : Set (Fin n → ℝ))) →
      (∀ (k : ℝ) (hk : 0 < k), ∃ w : SobolevSpace Ω p,
        w.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] fun x => trunc k hk (u x)) →
      ∀ ut : (Fin n → ℝ) → EReal,
        (∀ (k : ℝ) (hk : 0 < k) (w : SobolevSpace Ω p),
          w.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (fun x => trunc k hk (u x)) →
          IsQuasiRepOn p Problem.neumann Ω hΩb hΩL w
            (fun x => (max ((-k : ℝ) : EReal) (min (k : EReal) (ut x))).toReal)) →
        (∃ C₁ : ℝ, ∀ (k : ℝ) (hk : 0 < k), 1 ≤ k → ∀ w : SobolevSpace Ω p,
            w.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (fun x => trunc k hk (u x)) →
            ∫ x in (Ω : Set (Fin n → ℝ)), ‖w.grad x‖ ^ p ≤ C₁ * (1 + k)) →
          (∀ W : ℝ → SobolevSpace Ω p,
            (∀ (k : ℝ) (hk : 0 < k),
              (W k).value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
                (fun x => trunc k hk (u x))) →
            Tendsto (fun k : ℝ => k⁻¹ • W k) atTop (𝓝 0)) ∧
          QuasiEverywhereOn p (closure (Ω : Set (Fin n → ℝ))) (fun x => ut x ≠ ⊤ ∧ ut x ≠ ⊥) := by
  let : Fact (1 ≤ p) := ⟨le_of_lt (one_lt_two.trans hp)⟩
  intro Ω hΩb hΩc hΩL u hu hT ut hut ⟨C, hC⟩
  have hp₁ : 1 < p := one_lt_two.trans hp
  have hp₀ : 0 < p := zero_lt_one.trans hp₁
  -- Estimate the value and gradient terms separately in the Sobolev norm.
  have hstrong (W : ℝ → SobolevSpace Ω p)
      (hW : ∀ (k : ℝ) (hk : 0 < k),
        (W k).value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] fun x => trunc k hk (u x)) :
      Tendsto (fun k : ℝ => k⁻¹ • W k) atTop (𝓝 0) := by
    have hval : Tendsto (fun k : ℝ => ‖k⁻¹ • (W k).value‖) atTop (𝓝 0) := by
      refine tendsto_of_nonnegative_power_bound (b := fun k : ℝ =>
        k⁻¹ * (∫ x in (Ω : Set (Fin n → ℝ)), |u x|)) hp₀ (fun _ => norm_nonneg _) ?_ ?_
      · filter_upwards [eventually_ge_atTop (1 : ℝ)] with k hk
        exact finite_trunc_energy_le hp₁ (zero_lt_one.trans_le hk) hu (hW k (by linarith))
      · simpa only [zero_mul] using
          (tendsto_inv_atTop_zero (𝕜 := ℝ)).mul_const (∫ x in (Ω : Set (Fin n → ℝ)), |u x|)
    have hgrad : Tendsto (fun k : ℝ => ‖k⁻¹ • (W k).grad‖) atTop (𝓝 0) := by
      refine tendsto_of_nonnegative_power_bound (b := fun k : ℝ =>
        C * (k ^ (-p) + k ^ (-(p - 1)))) hp₀ (fun _ => norm_nonneg _) ?_ ?_
      · filter_upwards [eventually_ge_atTop (1 : ℝ)] with k hk
        have hk₀ := zero_lt_one.trans_le hk
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hk₀.le),
          Real.mul_rpow (inv_nonneg.mpr hk₀.le) (norm_nonneg _), ← integral_Lp_norm_rpow]
        calc
          k⁻¹ ^ p * (∫ x in (Ω : Set (Fin n → ℝ)), ‖(W k).grad x‖ ^ p)
              ≤ k⁻¹ ^ p * (C * (1 + k)) :=
            mul_le_mul_of_nonneg_left (hC k hk₀ hk (W k) (hW k hk₀)) (by positivity)
          _ = C * (k ^ (-p) + k ^ (-(p - 1))) := by
            rw [← Real.rpow_neg_eq_inv_rpow, show -(p - 1) = -p + 1 by ring,
              Real.rpow_add_one hk₀.ne']
            ring
      · have ht := (tendsto_rpow_neg_atTop hp₀).add (tendsto_rpow_neg_atTop (sub_pos.mpr hp₁))
        simpa only [add_zero, mul_zero] using ht.const_mul C
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    have hsum : Tendsto (fun k : ℝ => ‖k⁻¹ • (W k).value‖ + ‖k⁻¹ • (W k).grad‖) atTop (𝓝 0) := by
      simpa only [add_zero] using hval.add hgrad
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
      (fun _ => norm_nonneg _) (fun k => sobolev_norm_le_add (k⁻¹ • W k))
  refine ⟨hstrong, ?_⟩
  classical
  choose v hv using hT
  let W (k : ℝ) : SobolevSpace Ω p := if hk : 0 < k then v k hk else 0
  have hW (k : ℝ) (hk : 0 < k) :
      (W k).value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] fun x => trunc k hk (u x) := by
    simpa only [W, dite_eq_left hk] using hv k hk
  -- Apply the quasi-everywhere subsequence theorem to the positive integer levels.
  let k (j : ℕ) : ℝ := (j : ℝ) + 1
  have hk (j : ℕ) : 0 < k j := Nat.cast_add_one_pos j
  have hNat : Tendsto k atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have huₙ := (hstrong W hW).comp hNat
  obtain ⟨seq, -, hseq⟩ := (lem_qc.qe_subsequence p hp hpn).1 Ω hΩb hΩc hΩL
    0 (fun j => (k j)⁻¹ • W (k j)) huₙ
  have hrep := (lem_qc.closure_representative p hp hpn).1 Ω hΩb hΩc hΩL
  obtain ⟨f, hf, -⟩ := hrep.1 0
  have hf₀ : QuasiEverywhereOn p (closure (Ω : Set (Fin n → ℝ))) (fun x => f x = 0) := by
    apply hrep.2 0 (fun _ => 0) continuous_const.continuousOn _ f hf
    rw [sobolev_value_zero]
    exact (Lp.coeFn_zero _ _ _).symm
  let a (j : ℕ) (x : Fin n → ℝ) :=
    (k j)⁻¹ * (max ((-(k j) : ℝ) : EReal) (min (k j : EReal) (ut x))).toReal
  have ha (j : ℕ) : IsQuasiRepOn p Problem.neumann Ω hΩb hΩL ((k j)⁻¹ • W (k j)) (a j) :=
    finite_quasiRep_smul (inv_ne_zero (hk j).ne') (hut _ (hk j) _ (hW _ (hk j)))
  have ht := hseq f a hf ha
  refine isPolar_mono ?_ (isPolar_union hp₁ hf₀ ht)
  rintro x ⟨hx, hne⟩
  by_cases hfx : f x = 0
  · refine Or.inr ⟨hx, fun hlim => hne ?_⟩
    have habs : Tendsto (fun j => |a (seq j) x|) atTop (𝓝 0) := by
      simpa only [hfx, abs_zero] using hlim.abs
    have hunit : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 0) := by
      refine habs.congr fun j => ?_
      have hj := hk (seq j)
      have hkj : ((-(k (seq j)) : ℝ) : EReal) ≤ (k (seq j) : EReal) :=
        EReal.coe_le_coe_iff.mpr (by linarith)
      have he : ut x = ⊤ ∨ ut x = ⊥ := by simpa only [not_and_or, not_ne_iff] using hne
      rcases he with htop | hbot
      · dsimp only [a]
        rw [htop, min_eq_left le_top, max_eq_right hkj, EReal.toReal_coe,
          inv_mul_cancel₀ hj.ne', abs_one]
      · simp [a, hbot, hj.ne']
    exact (zero_ne_one (tendsto_nhds_unique hunit tendsto_const_nhds)).elim
  · exact Or.inl ⟨hx, hfx⟩

end PLaplace.Paper

end
