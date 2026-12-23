/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Paper.Existence.TruncStab.Step2
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import all LeanPool.SolaUnique.Paper.Existence.TruncStab.Step2Estimates

/-!
# Comparison away from the concentrated part

`lem:trunc-stab#step3`.
-/

public section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace PLaplace.Paper.lem_trunc_stab

variable {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
  {hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ))}
  {hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ))} {p : ℝ} [Fact (1 ≤ p)]

local notation "X" => (Fin n → ℝ)
local notation "E₂" => (EuclideanSpace ℝ (Fin n))
local notation "mΩ" => volume.restrict (Ω : Set X)
local notation "MΩ" => (Subtype (· ∈ Problem.neumann.carrier Ω))
local notation "VΩ" => (Subtype (· ∈ Problem.neumann.testSubmodule Ω p))

open scoped ContDiff

private theorem compare_limsup {f g : ℕ → ℝ} {k : ℝ} (hk : 0 < k)
    (hf : ∀ i, 0 ≤ f i) (hfb : BddAbove (Set.range f)) (hgb : BddAbove (Set.range g))
    (h : ∀ δ : ℝ, 0 < δ → ∀ᶠ i in atTop, f i ≤ k * g i + δ) :
    limsup f atTop ≤ k * limsup g atTop := by
  refine (limsup_le_iff (isCoboundedUnder_le_of_le atTop hf) hfb.isBoundedUnder_of_range).mpr ?_
  intro y hy
  let δ := (y - k * limsup g atTop) / 2
  have hd : 0 < δ := half_pos (sub_pos.mpr hy)
  have he := eventually_lt_of_limsup_lt (lt_add_of_pos_right (limsup g atTop) (div_pos hd hk))
    hgb.isBoundedUnder_of_range
  filter_upwards [he, h δ hd] with i hi hi'
  have hu := mul_lt_mul_of_pos_left hi hk
  rw [mul_add, mul_div_cancel₀ _ hk.ne'] at hu
  unfold δ at *
  linarith only [hu, hi']

private theorem comparison_end {f : ℕ → ℝ} {P M : ℝ → ℕ → ℝ} {k ε : ℝ} (hk : 0 < k)
    (h : ∀ R : ℝ, 0 < R → ∀ δ : ℝ, 0 < δ → ∀ᶠ i in atTop,
      f i ≤ k * (P R i + M R i) + δ)
    (hp : ∀ a : ℝ, ε < a → ∀ᶠ R in atTop, ∀ᶠ i in atTop, P R i ≤ a)
    (hm : ∀ a : ℝ, ε < a → ∀ᶠ R in atTop, ∀ᶠ i in atTop, M R i ≤ a) :
    ∀ δ : ℝ, 0 < δ → ∀ᶠ i in atTop, f i ≤ 2 * k * ε + δ := by
  intro δ hδ
  have ha := lt_add_of_pos_right ε (show 0 < δ / (4 * k) by positivity)
  obtain ⟨R, hR, hP, hM⟩ := ((eventually_gt_atTop 0).and ((hp _ ha).and (hm _ ha))).exists
  filter_upwards [hP, hM, h R hR (δ / 2) (half_pos hδ)] with i hi hj ht
  refine ht.trans ((add_le_add (mul_le_mul_of_nonneg_left (add_le_add hi hj) hk.le)
      le_rfl).trans ?_)
  exact le_of_eq (by field_simp; ring)

omit [Fact (1 ≤ p)] in
private theorem complement_factor {ψp ψm : X → ℝ} (hp : 2 < p)
    (hcp : ContDiff ℝ ∞ ψp) (hcm : ContDiff ℝ ∞ ψm)
    (hd : Disjoint (tsupport ψp) (tsupport ψm))
    (hbp : ∀ x, 0 ≤ ψp x ∧ ψp x ≤ 1) (hbm : ∀ x, 0 ≤ ψm x ∧ ψm x ≤ 1)
    {Kp Km : Set X} (hep : ∃ U : Set X, IsOpen U ∧ Kp ⊆ U ∧ Set.EqOn ψp (fun _ => 1) U)
    (hem : ∃ U : Set X, IsOpen U ∧ Km ⊆ U ∧ Set.EqOn ψm (fun _ => 1) U) :
    let φ := fun x => (1 - ψp x - ψm x) ^ p
    ContDiff ℝ 1 φ ∧ (∀ x, 0 ≤ φ x ∧ φ x ≤ 1 ∧ 1 - φ x ≤ p * (ψp x + ψm x)) ∧
    ∃ U : Set X, IsOpen U ∧ Kp ∪ Km ⊆ U ∧ Set.EqOn φ (fun _ => 0) U := by
  intro φ
  have hl (x : X) : 0 ≤ 1 - ψp x - ψm x := by
    by_cases h : x ∈ tsupport ψp
    · rw [image_eq_zero_of_notMem_tsupport (Set.disjoint_left.mp hd h), sub_zero]
      exact sub_nonneg.mpr (hbp x).2
    rw [image_eq_zero_of_notMem_tsupport h, sub_zero]
    exact sub_nonneg.mpr (hbm x).2
  have hp0 : 0 < p := by linarith
  refine ⟨?_, ?_, ?_⟩
  · have hh : ContDiff ℝ 1 (fun x => 1 - ψp x - ψm x) :=
      ((contDiff_const.sub hcp).sub hcm).of_le (by simp)
    exact hh.rpow_const_of_le (by norm_num; linarith)
  · intro x
    have hu : 1 - ψp x - ψm x ≤ 1 := by linarith [(hbp x).1, (hbm x).1]
    refine ⟨Real.rpow_nonneg (hl x) _, Real.rpow_le_one (hl x) hu hp0.le, ?_⟩
    have h := one_add_mul_self_le_rpow_one_add (s := -(ψp x + ψm x))
      (by linarith [hl x]) (show 1 ≤ p by linarith)
    rw [show 1 + -(ψp x + ψm x) = 1 - ψp x - ψm x by ring] at h
    unfold φ
    linarith only [h]
  obtain ⟨U, hu, hku, heu⟩ := hep
  obtain ⟨V, hv, hkv, hev⟩ := hem
  refine ⟨U ∪ V, hu.union hv, Set.union_subset_union hku hkv, ?_⟩
  intro x hx
  have h0 := hl x
  have hz : 1 - ψp x - ψm x = 0 := by
    rcases hx with hx | hx
    · linarith only [h0, (hbm x).1, show ψp x = 1 from heu hx]
    · linarith only [h0, (hbp x).1, show ψm x = 1 from hev hx]
  unfold φ
  rw [hz, Real.zero_rpow hp0.ne']


private theorem band_control
    (hΩc : IsConnected (Ω : Set X))
    {hp : 2 < p} {hpn : p < n} {ν Λ : ℝ} {b : X → X → X}
    (hb : SatisfiesCenteredStructure Ω p hp hpn ν Λ b)
    {μ d : SignedMeasure MΩ} {a c : FiniteMeasure MΩ}
    (hd : IsCapacitaryDecomposition p .neumann Ω hΩb μ d a c)
    {L : ℕ → VΩ →L[ℝ] ℝ} {v : ℕ → X → ℝ} {D : ℕ → X → X}
    (hs : ∀ i, IsAbsoluteRenormalizedNeumannSolution Ω hΩb hΩL p hp hpn b μ (L i) (v i))
    (hv : ∀ i, MemSobolev Ω 1 le_rfl (v i) (D i))
    {B : ℝ} (hstrip : ∀ i (k : ℝ), 0 < k → ∀ σ : ℝ, σ = 1 ∨ σ = -1 →
      let Y := {y | 0 < σ * v i y ∧ σ * v i y < 0 + k}.indicator (fun y => len (D i y) ^ p)
      Integrable Y mΩ ∧ (∫ x, Y x ∂mΩ) ≤ B * (1 + k))
    {ut : ℕ → X → ℝ}
    (hr : ∀ i (k : ℝ) (hk : 0 < k) (w : SobolevSpace Ω p),
      w.value =ᵐ[mΩ] (fun x => trunc k hk (v i x)) →
      IsQuasiRepOn p .neumann Ω hΩb hΩL w (fun x => trunc k hk (ut i x)))
    {φ : X → ℝ} (hc : IsC1OnClosure Ω φ) (hφ : ∀ x, 0 ≤ φ x ∧ φ x ≤ 1)
    {k R σ : ℝ} (hk : 0 < k) (hR : 0 < R) (hσ : σ = 1 ∨ σ = -1) :
    (∀ i, Integrable (band b (v i) (D i) φ k R σ) mΩ) ∧
    ∀ i, (∫ x, band b (v i) (D i) φ k R σ x ∂mΩ) ≤ Λ * (2 * B * (1 + (k + R))) := by
  have hi := weighted_band hΩc hb hd hs hv hr hc hk.le hR hσ
  refine ⟨hi, fun i => ?_⟩
  have hkR := add_pos hk hR
  obtain ⟨T, hT⟩ := has_trunc (hs i) hkR
  have hA := strip_to_trunc (hv i) hkR hT (hstrip i _ hkR)
  have hΛ := zero_le_one.trans hb.2.2.2.1
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hA hΛ)
  rw [← integral_Lp_norm_rpow, ← integral_const_mul]
  refine integral_mono_ae (hi i) ((integrable_norm_rpow T.grad).const_mul _) ?_
  filter_upwards [trunc_jet (hv i) hkR hT, hb.2.2.2.2] with x hx h
  simp only [band, Set.indicator, Set.mem_ofPred_eq]
  split_ifs with hs'
  · have hl : |v i x| < k + R := by
      rcases hσ with rfl | rfl <;> apply abs_lt.mpr <;> constructor <;>
        linarith only [hs'.1, hs'.2, hk, hR]
    rw [hx, ite_eq_left hl, norm_toLp_eq_len]
    exact (le_abs_self _).trans (by
      rw [abs_mul, abs_of_nonneg (hφ x).1]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hφ x).2).trans (energy_le hp (h _ 0 0).1))
  · positivity

private theorem fixed_comparison
    (hΩc : IsConnected (Ω : Set X))
    {hp : 2 < p} {hpn : p < n} {ν Λ : ℝ} {b : X → X → X}
    (hb : SatisfiesCenteredStructure Ω p hp hpn ν Λ b)
    {μ d : SignedMeasure MΩ} {a c : FiniteMeasure MΩ}
    (hd : IsCapacitaryDecomposition p .neumann Ω hΩb μ d a c)
    {L : ℕ → VΩ →L[ℝ] ℝ} {v : ℕ → X → ℝ} {D : ℕ → X → X}
    (hs : ∀ i, IsAbsoluteRenormalizedNeumannSolution Ω hΩb hΩL p hp hpn b μ (L i) (v i))
    (hv : ∀ i, MemSobolev Ω 1 le_rfl (v i) (D i))
    {K : Set (VΩ →L[ℝ] ℝ)} (hK : IsCompact K) (hL : ∀ i, L i ∈ K)
    {B : ℝ} (hstrip : ∀ i (k : ℝ), 0 < k → ∀ σ : ℝ, σ = 1 ∨ σ = -1 →
      let Y := {y | 0 < σ * v i y ∧ σ * v i y < 0 + k}.indicator (fun y => len (D i y) ^ p)
      Integrable Y mΩ ∧ (∫ x, Y x ∂mΩ) ≤ B * (1 + k))
    {ut : ℕ → X → ℝ}
    (hr : ∀ i (k : ℝ) (hk : 0 < k) (w : SobolevSpace Ω p),
      w.value =ᵐ[mΩ] (fun x => trunc k hk (v i x)) →
      IsQuasiRepOn p .neumann Ω hΩb hΩL w (fun x => trunc k hk (ut i x)))
    {φ : X → ℝ} (hc : IsC1OnClosure Ω φ) (hφ : ∀ x, 0 ≤ φ x ∧ φ x ≤ 1)
    {k : ℝ} (hk : 0 < k) {u : X → ℝ} {θ : ℕ → SobolevSpace Ω p}
    (hθ : ∀ i, (θ i).value =ᵐ[mΩ] fun x => min 1 |v i x - u x|) (hθ0 : Tendsto θ atTop (𝓝 0))
    {R : ℝ} (hR : 0 < R) :
    let ψ := fun i x => min 1 |v i x - u x| * φ x
    ∀ δ : ℝ, 0 < δ → ∀ᶠ i in atTop,
      (∫ x, core b (v i) (D i) (ψ i) k x ∂mΩ) ≤
        k * (R⁻¹ * (∫ x, band b (v i) (D i) φ k R 1 x ∂mΩ) +
          R⁻¹ * (∫ x, band b (v i) (D i) φ k R (-1) x ∂mΩ)) + δ := by
  intro ψ δ hδ
  obtain ⟨⟨M, hM⟩, -⟩ := smooth_factor (p := p) hΩb hc
  have hw : Tendsto (fun i => M (θ i)) atTop (𝓝 0) := by
    simpa only [map_zero, Function.comp_def] using (M.continuous.tendsto 0).comp hθ0
  have hw' (i : ℕ) : (M (θ i)).value =ᵐ[mΩ] ψ i := by
    filter_upwards [hM (θ i), hθ i] with x hx hy
    exact hx.trans (congrArg (· * φ x) hy)
  have hle (i : ℕ) (x : X) : 0 ≤ ψ i x ∧ ψ i x ≤ φ x :=
    ⟨mul_nonneg (le_min zero_le_one (abs_nonneg _)) (hφ x).1,
      mul_le_of_le_one_left (hφ x).1 (min_le_left _ _)⟩
  have hl := comparison_limit hΩc hb hd hs hv hK hL hstrip hk le_rfl hR 0 hw hw'
    (fun i x => by rw [abs_of_nonneg (hle i x).1]; exact (hle i x).2.trans (hφ x).2)
  simp only [sub_zero, add_zero, ← mul_add k] at hl
  filter_upwards [hl.eventually (gt_mem_nhds hδ)] with i hi
  have h (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) :=
    mul_le_mul_of_nonneg_left (band_mono hb (hle i)
      (weighted_band hΩc hb hd hs hv hr hc hk.le hR hσ i)) (inv_nonneg.mpr hR.le)
  exact (sub_le_iff_le_add'.mp hi.le).trans (add_le_add
    (mul_le_mul_of_nonneg_left (add_le_add (h 1 (Or.inl rfl)) (h (-1) (Or.inr rfl))) hk.le) le_rfl)


/-- `lem:trunc-stab#step3`. The complement weight is continuously
differentiable and vanishes near the two cores. The fixed-width comparison holds for every
positive real width, and the final upper limit is at most `2 k ε`. -/
theorem step3
    (hΩc : IsConnected (Ω : Set X))
    {hp : 2 < p} {hpn : p < n} {ν Λ : ℝ} {b : X → X → X}
    (hb : SatisfiesCenteredStructure Ω p hp hpn ν Λ b)
    {μ d : SignedMeasure MΩ} {a c : FiniteMeasure MΩ}
    (hd : IsCapacitaryDecomposition p .neumann Ω hΩb μ d a c)
    {L : ℕ → VΩ →L[ℝ] ℝ} {v : ℕ → X → ℝ} {D : ℕ → X → X}
    (hs : ∀ i, IsAbsoluteRenormalizedNeumannSolution Ω hΩb hΩL p hp hpn b μ (L i) (v i))
    (hv : ∀ i, MemSobolev Ω 1 le_rfl (v i) (D i))
    {K : Set (VΩ →L[ℝ] ℝ)} (hK : IsCompact K) (hL : ∀ i, L i ∈ K)
    {B : ℝ} (hstrip : ∀ i (k : ℝ), 0 < k → ∀ σ : ℝ, σ = 1 ∨ σ = -1 →
      let Y := {y | 0 < σ * v i y ∧ σ * v i y < 0 + k}.indicator (fun y => len (D i y) ^ p)
      Integrable Y mΩ ∧ (∫ x, Y x ∂mΩ) ≤ B * (1 + k))
    {ut : ℕ → X → ℝ}
    (hr : ∀ i (k : ℝ) (hk : 0 < k) (w : SobolevSpace Ω p),
      w.value =ᵐ[mΩ] (fun x => trunc k hk (v i x)) →
      IsQuasiRepOn p .neumann Ω hΩb hΩL w (fun x => trunc k hk (ut i x)))
    {u : X → ℝ} {G : X → X}
    (ha : ∀ᵐ x ∂mΩ, Tendsto (fun i => v i x) atTop (𝓝 (u x)))
    (hf : ∀ i, MemLp (fun x => WithLp.toLp 2 (b x (D i x))) 1 mΩ)
    (hg : MemLp (fun x => WithLp.toLp 2 (b x (G x))) 1 mΩ)
    (ht : Tendsto (fun i => eLpNorm ((fun x => WithLp.toLp 2 (b x (D i x))) -
      (fun x => WithLp.toLp 2 (b x (G x)))) 1 mΩ) atTop (𝓝 0))
    (hdecay : ∀ (i : ℕ → ℕ) (κ ℓ : ℕ → ℝ) (σ : ℝ), (∀ j, 0 ≤ κ j) →
      ∀ hℓ : ∀ j, 0 < ℓ j, Tendsto ℓ atTop atTop → σ = 1 ∨ σ = -1 →
      (∀ w : ℕ → SobolevSpace Ω p,
        (∀ j, (w j).value =ᵐ[mΩ] fun x => ramp (κ j) (ℓ j) (hℓ j) (σ * v (i j) x)) →
        Tendsto w atTop (𝓝 0)) ∧
      Tendsto (fun j => ∫ x : MΩ, ramp (κ j) (ℓ j) (hℓ j) (σ * ut (i j) x)
        ∂d.totalVariation) atTop (𝓝 0))
    {θ : ℕ → SobolevSpace Ω p}
    (hθ : ∀ i, (θ i).value =ᵐ[mΩ] fun x => min 1 |v i x - u x|) (hθ0 : Tendsto θ atTop (𝓝 0))
    (k : ℝ) (hk : 0 < k) (ε : ℝ) (hε : 0 < ε)
    {Kp Km : Set X} (hpK : IsCompact Kp) (hmK : IsCompact Km)
    (hap : (a : Measure MΩ) (Subtype.val ⁻¹' Kp)ᶜ ≤ ENNReal.ofReal ε)
    (hcm' : (c : Measure MΩ) (Subtype.val ⁻¹' Km)ᶜ ≤ ENNReal.ofReal ε)
    {ψp ψm : X → ℝ} (hcp : ContDiff ℝ ∞ ψp) (hcm : ContDiff ℝ ∞ ψm)
    (hdis : Disjoint (tsupport ψp) (tsupport ψm))
    (hbp : ∀ x, 0 ≤ ψp x ∧ ψp x ≤ 1) (hbm : ∀ x, 0 ≤ ψm x ∧ ψm x ≤ 1)
    (hep : ∃ U : Set X, IsOpen U ∧ Kp ⊆ U ∧ Set.EqOn ψp (fun _ => 1) U)
    (hem : ∃ U : Set X, IsOpen U ∧ Km ⊆ U ∧ Set.EqOn ψm (fun _ => 1) U) :
    let φ := fun x => (1 - ψp x - ψm x) ^ p
    let F := fun i => {x | |v i x| < k}.indicator (fun x =>
      min 1 |v i x - u x| * φ x * dot (b x (D i x)) (D i x))
    let Y := fun (R σ : ℝ) i => {x | k < σ * v i x ∧ σ * v i x < k + R}.indicator
      (fun x => φ x * dot (b x (D i x)) (D i x))
    let J := fun i => ∫ x, F i x ∂mΩ
    let S := fun R i => R⁻¹ * (∫ x, Y R 1 i x ∂mΩ) + R⁻¹ * (∫ x, Y R (-1) i x ∂mΩ)
    ContDiff ℝ 1 φ ∧ (∀ x, 0 ≤ φ x ∧ φ x ≤ 1 ∧ 1 - φ x ≤ p * (ψp x + ψm x)) ∧
    (∃ U : Set X, IsOpen U ∧ Kp ∪ Km ⊆ U ∧ Set.EqOn φ (fun _ => 0) U) ∧
    (∀ i, Integrable (F i) mΩ) ∧ BddAbove (Set.range J) ∧
    (∀ R : ℝ, 0 < R →
      (∀ σ : ℝ, σ = 1 ∨ σ = -1 → ∀ i, Integrable (Y R σ i) mΩ) ∧
      BddAbove (Set.range (S R)) ∧ limsup J atTop ≤ k * limsup (S R) atTop) ∧
    limsup J atTop ≤ 2 * k * ε ∧
    ∀ δ : ℝ, 0 < δ → ∀ᶠ i in atTop, J i ≤ 2 * k * ε + δ := by
  intro φ F Y J S
  obtain ⟨hc, hφ, hzero⟩ := complement_factor hp hcp hcm hdis hbp hbm hep hem
  have hc' : IsC1OnClosure Ω φ := ⟨Set.univ, isOpen_univ, Set.subset_univ _, hc.contDiffOn⟩
  have hφ' (x : X) : 0 ≤ φ x ∧ φ x ≤ 1 := ⟨(hφ x).1, (hφ x).2.1⟩
  have hφ1 (x : X) : |φ x| ≤ 1 := by rw [abs_of_nonneg (hφ' x).1]; exact (hφ' x).2
  have hΛ := zero_le_one.trans hb.2.2.2.1
  let ψ := fun i x => min 1 |v i x - u x| * φ x
  have hψ (i : ℕ) (x : X) : 0 ≤ ψ i x ∧ ψ i x ≤ 1 :=
    ⟨mul_nonneg (le_min zero_le_one (abs_nonneg _)) (hφ' x).1,
      (mul_le_of_le_one_left (hφ' x).1 (min_le_left _ _)).trans (hφ' x).2⟩
  have H (i : ℕ) : Integrable (F i) mΩ ∧ J i ≤ Λ * (2 * B * (1 + k)) := by
    obtain ⟨T, hT⟩ := has_trunc (hs i) hk
    have hm : AEStronglyMeasurable (ψ i) mΩ :=
      ((Lp.aestronglyMeasurable _).congr (hθ i)).mul hc.continuous.aestronglyMeasurable
    obtain ⟨hi, h⟩ := local_energy hb (hv i) hk hT (S := {x | |v i x| < k})
      (nullMeasurableSet_lt (continuous_abs.measurable.comp_aemeasurable (hv i).1.aemeasurable)
        aemeasurable_const) (fun _ hx => hx) hm (Eventually.of_forall fun x => by
          rw [abs_of_nonneg (hψ i x).1]; exact (hψ i x).2)
    exact ⟨hi, (le_abs_self _).trans (h.trans (mul_le_mul_of_nonneg_left
      (strip_to_trunc (hv i) hk hT (hstrip i k hk)) hΛ))⟩
  have hJ : BddAbove (Set.range J) := ⟨_, Set.forall_mem_range.mpr (fun i => (H i).2)⟩
  have hJ0 (i : ℕ) : 0 ≤ J i := by
    apply integral_nonneg_of_ae
    filter_upwards [energy_nonneg hb (D i)] with x hx
    simp only [F, Set.indicator]
    split <;> [exact mul_nonneg (hψ i x).1 hx; exact le_rfl]
  have hcomp (R : ℝ) (hR : 0 < R) (δ : ℝ) (hδ : 0 < δ) :
      ∀ᶠ i in atTop, J i ≤ k * S R i + δ :=
    fixed_comparison hΩc hb hd hs hv hK hL hstrip hr hc' hφ' hk hθ hθ0 hR δ hδ
  refine ⟨hc, hφ, hzero, fun i => (H i).1, hJ, ?_, ?_⟩
  · intro R hR
    have H' (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) :=
      band_control hΩc hb hd hs hv hstrip hr hc' hφ' hk hR hσ
    have hS : BddAbove (Set.range (S R)) := by
      let C := R⁻¹ * (Λ * (2 * B * (1 + (k + R))))
      refine ⟨C + C, Set.forall_mem_range.mpr (fun i => add_le_add ?_ ?_)⟩
      · exact mul_le_mul_of_nonneg_left ((H' 1 (Or.inl rfl)).2 i) (inv_nonneg.mpr hR.le)
      · exact mul_le_mul_of_nonneg_left ((H' (-1) (Or.inr rfl)).2 i) (inv_nonneg.mpr hR.le)
    exact ⟨fun σ hσ => (H' σ hσ).1, hS, compare_limsup hk hJ0 hJ hS (hcomp R hR)⟩
  obtain ⟨U, -, hU, hz⟩ := hzero
  have he (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) (r : ℝ) (hrer : ε < r) :
      ∀ᶠ R in atTop, ∀ᶠ i in atTop, R⁻¹ * (∫ x, Y R σ i x ∂mΩ) ≤ r := by
    have hbound :
        (∫ x : MΩ, φ x ∂(if σ = 1 then (a : Measure MΩ) else (c : Measure MΩ))) ≤ ε := by
      rcases hσ with rfl | rfl
      · rw [ite_eq_left rfl]
        exact mass_bound (φ := fun x : MΩ => φ x)
          (hc.continuous.comp continuous_subtype_val).aestronglyMeasurable (fun x => hφ' x)
          (hpK.measurableSet.preimage measurable_subtype_coe).compl
          (fun x hx => hz (hU (Or.inl (not_not.mp hx)))) hap hε
      · rw [ite_eq_right (by norm_num : (-1 : ℝ) ≠ 1)]
        exact mass_bound (φ := fun x : MΩ => φ x)
          (hc.continuous.comp continuous_subtype_val).aestronglyMeasurable (fun x => hφ' x)
          (hmK.measurableSet.preimage measurable_subtype_coe).compl
          (fun x hx => hz (hU (Or.inr (not_not.mp hx)))) hcm' hε
    refine iterated_upper ?_ (hbound.trans_lt hrer)
    intro ℓ hℓ htℓ i hi
    exact scaled_limit hΩc hb hd hs hv hK hL hr ha hf hg ht hdecay hc' hφ1 hi
      (κ := fun _ => k) (fun _ => hk.le) hℓ htℓ hσ
  have hend := comparison_end (f := J) (P := fun R i => R⁻¹ * ∫ x, Y R 1 i x ∂mΩ)
    (M := fun R i => R⁻¹ * ∫ x, Y R (-1) i x ∂mΩ) hk hcomp (he 1 (Or.inl rfl)) (he (-1) (Or.inr
        rfl))
  refine ⟨(limsup_le_iff' (isCoboundedUnder_le_of_le atTop hJ0) hJ.isBoundedUnder_of_range).mpr
    (fun y hy => ?_), hend⟩
  simpa only [add_sub_cancel] using hend (y - 2 * k * ε) (sub_pos.mpr hy)


end PLaplace.Paper.lem_trunc_stab

end
