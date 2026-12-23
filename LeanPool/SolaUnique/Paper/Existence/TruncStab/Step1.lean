/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Paper.Existence.Tail
public import LeanPool.SolaUnique.Paper.Prelim.Fieldlem
public import LeanPool.SolaUnique.Paper.Prelim.Ramps.Spec
public import LeanPool.SolaUnique.Paper.Prelim.Qc
public import LeanPool.SolaUnique.Paper.Prelim.Chain
public import LeanPool.SolaUnique.Paper.Prelim.CapDec.Carriers
public import LeanPool.SolaUnique.Library.Common.Sobolev.SobolevGraph
public import LeanPool.SolaUnique.Library.Common.Sobolev.EnergyNorms
public import LeanPool.SolaUnique.Library.Common.Sobolev.NormIntegrals
public import LeanPool.SolaUnique.Library.Common.Sobolev.CapacityBasics
public import Mathlib.Analysis.Normed.Module.Dual
public import Mathlib.MeasureTheory.VectorMeasure.Variation.SignedMeasure

/-!
# Uniform estimates on strips

`lem:trunc-stab#step1`.
-/

public section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace PLaplace.Paper.lem_trunc_stab

variable {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
  {hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ))}
  {hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ))} {p : ℝ} [Fact (1 ≤ p)]

local notation "X" => (Fin n → ℝ)
local notation "mΩ" => volume.restrict (Ω : Set X)
local notation "MΩ" => (Subtype (· ∈ Problem.neumann.carrier Ω))
local notation "VΩ" => (Subtype (· ∈ Problem.neumann.testSubmodule Ω p))

private theorem ramp_bounds {ℓ : ℝ} (hℓ : 0 < ℓ) (κ s : ℝ) :
    0 ≤ ramp κ ℓ hℓ s ∧ ramp κ ℓ hℓ s ≤ 1 :=
  ⟨le_min zero_le_one (div_nonneg (le_max_right _ _) hℓ.le), min_le_left _ _⟩

private theorem ramp_lip {κ ℓ σ : ℝ} (hℓ : 0 < ℓ) (hσ : σ = 1 ∨ σ = -1) :
    LipschitzWith (Real.toNNReal ℓ⁻¹) (fun t => ramp κ ℓ hℓ (σ * t)) := by
  refine LipschitzWith.const_min (f := fun t => max (σ * t - κ) 0 / ℓ) ?_ 1
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (inv_nonneg.mpr hℓ.le),
    ← sub_div, abs_div, abs_of_pos hℓ, div_eq_inv_mul]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hℓ.le)
  refine (abs_max_sub_max_le_abs _ _ 0).trans ?_
  rw [sub_sub_sub_cancel_right, ← mul_sub, abs_mul]
  rcases hσ with rfl | rfl <;> simp

private theorem ramp_trunc {κ ℓ σ : ℝ} (hκ : 0 ≤ κ) (hℓ : 0 < ℓ) (hσ : σ = 1 ∨ σ = -1)
    (t : ℝ) :
    ramp κ ℓ hℓ (σ * trunc (κ + ℓ) (by linarith) t) = ramp κ ℓ hℓ (σ * t) := by
  obtain ⟨hz, ho, -⟩ := ramp_spec κ ℓ hℓ
  unfold trunc
  rcases le_total t (-(κ + ℓ)) with ht | ht
  · rw [min_eq_left (by linarith : t ≤ κ + ℓ), max_eq_left ht]
    rcases hσ with rfl | rfl
    · rw [hz _ (by linarith), hz _ (by linarith)]
    · rw [ho _ (by linarith), ho _ (by linarith)]
  rcases le_total t (κ + ℓ) with ht' | ht'
  · rw [min_eq_left ht', max_eq_right ht]
  · rw [min_eq_right ht', max_eq_right (by linarith : -(κ + ℓ) ≤ κ + ℓ)]
    rcases hσ with rfl | rfl
    · rw [ho _ (by linarith), ho _ (by linarith)]
    · rw [hz _ (by linarith), hz _ (by linarith)]

private theorem jet_one {v : X → ℝ} {G : X → X} (h : MemSobolev Ω 1 le_rfl v G) :
    MemSobolevLoc Ω 1 le_rfl v G :=
  ⟨fun _ _ hV => h.1.mono_measure (Measure.restrict_mono (subset_closure.trans hV) le_rfl),
    fun _ _ hV => h.2.1.mono_measure (Measure.restrict_mono (subset_closure.trans hV) le_rfl),
    h.2.2⟩

private theorem ramp_gradient (hp : 2 < p) (hpn : p < n) {v : X → ℝ} {G : X → X}
    (hv : MemSobolev Ω 1 le_rfl v G) {κ ℓ σ : ℝ} (hℓ : 0 < ℓ) (hσ : σ = 1 ∨ σ = -1)
    (w : SobolevSpace Ω p) (hw : w.value =ᵐ[mΩ] fun x => ramp κ ℓ hℓ (σ * v x)) :
    ∀ᵐ x ∂mΩ, ℓ * ‖w.grad x‖ =
      if κ < σ * v x ∧ σ * v x < κ + ℓ then len (G x) else 0 := by
  let F : ℝ → ℝ := fun t => ramp κ ℓ hℓ (σ * t)
  have hc := lem_chain Ω p hp hpn
  have hj := (hc.2.1 v G (jet_one hv)).1 _ F (ramp_lip hℓ hσ)
  have hW := memSobolev_of_sobolevSpace w
  have hW' : MemSobolevLoc Ω p Fact.out (F ∘ v) (fun x => WithLp.ofLp (w.grad x)) :=
    ⟨fun _ _ hV => (hW.1.ae_eq hw).mono_measure (Measure.restrict_mono
        (subset_closure.trans hV) le_rfl),
      fun _ _ hV => hW.2.1.mono_measure (Measure.restrict_mono
        (subset_closure.trans hV) le_rfl), hasWeakGradient_congr_ae hW.2.2 hw .rfl⟩
  have he := weakGradient_ae_eq_of_memLpLoc hW' hj
  have hz := hc.1 _ _ hj {0, 1} (((Set.finite_singleton (1 : ℝ)).insert
      0).countable.measure_zero volume)
  filter_upwards [he, hz] with x hx hzero
  rw [norm_ofLp_eq_len, hx]
  split_ifs with h
  · have hd : HasDerivAt F (1 / ℓ * σ) (v x) :=
      ((ramp_spec κ ℓ hℓ).2.2 _ h.1 h.2).comp (v x) (hasDerivAt_id' (v x) |>.const_mul σ
        |>.congr_deriv (mul_one σ))
    rw [hd.deriv, len_smul, abs_mul, abs_of_pos (by positivity : 0 < 1 / ℓ)]
    have hsign : |σ| = 1 := by rcases hσ with rfl | rfl <;> simp
    rw [hsign, mul_one, ← mul_assoc, mul_one_div_cancel hℓ.ne', one_mul]
  · have hval : (F ∘ v) x ∈ ({0, 1} : Set ℝ) := by
      change ramp κ ℓ hℓ (σ * v x) ∈ _
      rcases le_or_gt (σ * v x) κ with h' | h'
      · rw [(ramp_spec _ _ hℓ).1 _ h']; exact Set.mem_insert _ _
      · rw [(ramp_spec _ _ hℓ).2.1 _ (le_of_not_gt fun h'' => h ⟨h', h''⟩)]
        exact Set.mem_insert_of_mem _ rfl
    rw [hzero hval, len_zero, mul_zero]

private theorem strip_power (hp : 2 < p) (hpn : p < n) {v : X → ℝ} {G : X → X}
    (hv : MemSobolev Ω 1 le_rfl v G) {κ ℓ σ : ℝ} (hℓ : 0 < ℓ) (hσ : σ = 1 ∨ σ = -1)
    (w : SobolevSpace Ω p) (hw : w.value =ᵐ[mΩ] fun x => ramp κ ℓ hℓ (σ * v x)) :
    let Y := fun x => {y | κ < σ * v y ∧ σ * v y < κ + ℓ}.indicator (fun y => len (G y) ^ p) x
    Integrable Y mΩ ∧ (∫ x, Y x ∂mΩ) = (ℓ * ‖w.grad‖) ^ p := by
  intro Y
  have he : Y =ᵐ[mΩ] fun x => ℓ ^ p * ‖w.grad x‖ ^ p := by
    filter_upwards [ramp_gradient hp hpn hv hℓ hσ w hw] with x hx
    rw [← Real.mul_rpow hℓ.le (norm_nonneg _), hx]
    simp only [Y, Set.indicator, Set.mem_ofPred_eq]
    split <;> simp [Real.zero_rpow (by linarith : p ≠ 0)]
  refine ⟨((integrable_norm_rpow w.grad).const_mul _).congr he.symm, ?_⟩
  rw [integral_congr_ae he, integral_const_mul, integral_Lp_norm_rpow,
    Real.mul_rpow hℓ.le (norm_nonneg _)]

private theorem value_power {v : X → ℝ} (hv : MemLp v 1 mΩ)
    {κ ℓ σ : ℝ} (hκ : 0 ≤ κ) (hℓ : 0 < ℓ) (hσ : σ = 1 ∨ σ = -1)
    (w : SobolevSpace Ω p) (hw : w.value =ᵐ[mΩ] fun x => ramp κ ℓ hℓ (σ * v x)) :
    ‖w.value‖ ^ p ≤ (eLpNorm v 1 mΩ).toReal / ℓ := by
  have hi : Integrable v mΩ := memLp_one_iff_integrable.mp hv
  have he : (eLpNorm v 1 mΩ).toReal = ∫ x, |v x| ∂mΩ := by
    rw [eLpNorm_one_eq_lintegral_eNorm hi.aestronglyMeasurable,
      ← integral_norm_eq_lintegral_eNorm hi.aestronglyMeasurable]
    rfl
  rw [he, ← integral_div, ← integral_Lp_norm_rpow]
  refine integral_mono_ae (integrable_norm_rpow _) (hi.abs.div_const ℓ) ?_
  filter_upwards [hw] with x hx
  obtain ⟨h0, h1⟩ := ramp_bounds hℓ κ (σ * v x)
  rw [hx, Real.norm_eq_abs, abs_of_nonneg h0]
  refine (Real.rpow_le_self_of_le_one h0 h1 Fact.out).trans ((min_le_right _ _).trans ?_)
  apply div_le_div_of_nonneg_right _ hℓ.le
  refine max_le ?_ (abs_nonneg _)
  exact (sub_le_self _ hκ).trans (by
    rcases hσ with rfl | rfl
    · simpa only [one_mul] using le_abs_self (v x)
    · simpa only [neg_one_mul] using neg_le_abs (v x))

private theorem value_uniform [IsFiniteMeasure mΩ] {v : X → ℝ} {κ ℓ σ : ℝ}
    (hℓ : 0 < ℓ) (w : SobolevSpace Ω p) (hw : w.value =ᵐ[mΩ] fun x => ramp κ ℓ hℓ (σ * v x)) :
    ‖w.value‖ ≤ (volume (Ω : Set X)).toReal ^ p⁻¹ := by
  have h : ‖w.value‖ ^ p ≤ (volume (Ω : Set X)).toReal := by
    rw [← integral_Lp_norm_rpow]
    have hi : ∫ _ : X, (1 : ℝ) ∂mΩ = (volume (Ω : Set X)).toReal := by
      rw [integral_const, Measure.real, Measure.restrict_apply_univ, smul_eq_mul, mul_one]
    rw [← hi]
    refine integral_mono_ae (integrable_norm_rpow _) (integrable_const _) ?_
    filter_upwards [hw] with x hx
    obtain ⟨h0, h1⟩ := ramp_bounds hℓ κ (σ * v x)
    rw [hx, Real.norm_eq_abs, abs_of_nonneg h0]
    exact (Real.rpow_le_self_of_le_one h0 h1 Fact.out).trans h1
  have hp0 : 0 < p := zero_lt_one.trans_le Fact.out
  exact (Real.rpow_rpow_inv (norm_nonneg _) hp0.ne').ge.trans
    (Real.rpow_le_rpow (by positivity) h (by positivity))

private theorem diffuse_bound {α : Type*} [MeasurableSpace α] (d : SignedMeasure α)
    (f : α → ℝ) (hf : ∀ x, |f x| ≤ 1) :
    |∫ᵛ x, f x ∂<•d| ≤ (d.totalVariation Set.univ).toReal := by
  have : IsFiniteMeasure d.variation := by
    rw [← SignedMeasure.totalVariation_eq_variation]
    infer_instance
  have hB : ‖(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).flip‖ ≤ 1 := by
    rw [ContinuousLinearMap.opNorm_flip]
    exact ContinuousLinearMap.opNorm_lsmul_le
  rw [← Real.norm_eq_abs, SignedMeasure.totalVariation_eq_variation]
  calc
    _ ≤ 1 * ‖(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).flip‖ *
        d.variation.real Set.univ :=
      VectorMeasure.norm_integral_le_of_norm_le_const (Eventually.of_forall hf)
    _ ≤ 1 * 1 * d.variation.real Set.univ := by gcongr
    _ = _ := by rw [one_mul, one_mul]; rfl

private theorem parts_le (hΩc : IsConnected (Ω : Set X)) (hL : IsLipschitzDomain (Ω : Set X))
    (hp : 2 < p) (hpn : p < n) {μ d : SignedMeasure MΩ} {a b : FiniteMeasure MΩ}
    (hd : IsCapacitaryDecomposition p .neumann Ω hΩb μ d a b) (σ : ℝ) :
    ((if σ = 1 then (a : Measure MΩ) else (b : Measure MΩ)) Set.univ).toReal +
      (d.totalVariation Set.univ).toReal ≤ (μ.totalVariation Set.univ).toReal := by
  obtain ⟨h₁, h₂, -⟩ := cap_dec.carriers .neumann Ω hΩb hΩc hL p hp hpn μ d a b hd
  rw [← ENNReal.toReal_add (by split <;> exact measure_ne_top _ _) (measure_ne_top _ _)]
  refine ENNReal.toReal_mono (measure_ne_top _ _) ?_
  simp only [SignedMeasure.totalVariation, h₁, h₂, add_apply]
  rw [add_add_add_comm, add_comm _ (d.toJordanDecomposition.posPart _ + _)]
  exact add_le_add le_rfl (by split <;> simp)

omit [Fact (1 ≤ p)] in
private theorem centered_growth {hp : 2 < p} {hpn : p < n} {ν Λ : ℝ} {b : X → X → X}
    (hb : SatisfiesCenteredStructure Ω p hp hpn ν Λ b) :
    SatisfiesGrowth Ω p hp hpn ν (Λ + 1) hb.2.1
      (by linarith only [hb.2.2.1, hb.2.2.2.1]) b := by
  filter_upwards [hb.2.2.2.2] with x hx z a d
  refine ⟨(hx z a d).1.trans ?_, (hx z a d).2⟩
  have hΛ : 0 ≤ Λ := zero_le_one.trans hb.2.2.2.1
  have ht := Real.rpow_nonneg (len_nonneg z) (p - 1)
  exact mul_le_mul (le_add_of_nonneg_right zero_le_one) (le_add_of_nonneg_left zero_le_one)
    ht (by positivity)

private theorem load_abs (L : VΩ →L[ℝ] ℝ) (w : VΩ) :
    |L w| ≤ ‖L‖ * ‖(w : SobolevSpace Ω p)‖ := by
  let ambient : NormedSpace ℝ (SobolevSpace Ω p) := inferInstance
  let test : NormedSpace ℝ VΩ := Submodule.normedSpace (Problem.neumann.testSubmodule Ω p)
  rw [← Real.norm_eq_abs]
  exact @ContinuousLinearMap.le_opNorm ℝ ℝ VΩ ℝ _ _ _ _ test _ _ _ L w

private theorem signed_le {σ a : ℝ} (hσ : σ = 1 ∨ σ = -1) : σ * a ≤ |a| := by
  rcases hσ with rfl | rfl
  · rw [one_mul]; exact le_abs_self _
  · rw [neg_one_mul]; exact neg_le_abs _

private theorem tail_one (hΩc : IsConnected (Ω : Set X))
    {hp : 2 < p} {hpn : p < n} {ν Λ : ℝ} {b : X → X → X}
    (hb : SatisfiesCenteredStructure Ω p hp hpn ν Λ b)
    {μ d : SignedMeasure MΩ} {a c : FiniteMeasure MΩ}
    (hd : IsCapacitaryDecomposition p .neumann Ω hΩb μ d a c)
    {L : VΩ →L[ℝ] ℝ} {v ut : X → ℝ} {G : X → X}
    (hs : IsAbsoluteRenormalizedNeumannSolution Ω hΩb hΩL p hp hpn b μ L v)
    (hv : MemSobolev Ω 1 le_rfl v G)
    (hr : ∀ (k : ℝ) (hk : 0 < k) (w : SobolevSpace Ω p),
      w.value =ᵐ[mΩ] (fun x => trunc k hk (v x)) →
      IsQuasiRepOn p .neumann Ω hΩb hΩL w (fun x => trunc k hk (ut x)))
    {κ ℓ σ : ℝ} (hκ : 0 ≤ κ) (hℓ : 0 < ℓ) (hσ : σ = 1 ∨ σ = -1) :
    let E := {y | κ < σ * v y ∧ σ * v y < κ + ℓ}.indicator (fun y => dot (b y (G y)) (G y))
    Integrable E mΩ ∧
    Integrable (fun x : MΩ => ramp κ ℓ hℓ (σ * ut x)) d.totalVariation ∧
    (∃ w : SobolevSpace Ω p, w.value =ᵐ[mΩ] fun x => ramp κ ℓ hℓ (σ * v x)) ∧
    ∀ w : SobolevSpace Ω p, w.value =ᵐ[mΩ] (fun x => ramp κ ℓ hℓ (σ * v x)) →
      ℓ⁻¹ * (∫ x, E x ∂mΩ) ≤ (μ.totalVariation Set.univ).toReal + ‖L‖ * ‖w‖ := by
  intro E
  have ht := (lem_tail .neumann Ω hΩb hΩc hΩL p hp hpn ν (Λ + 1) hb.2.1 _
    b hb.1 (centered_growth hb) μ L v hs).2.2.1 G hv ut hr d a c hd (fun _ => 1)
    (show IsC1OnClosure Ω (fun _ => 1) from
      ⟨Set.univ, isOpen_univ, Set.subset_univ _, contDiffOn_const⟩)
  obtain ⟨hi, -, hj, ⟨W, hW⟩, he⟩ := ht.2.2 κ ℓ hℓ hκ σ hσ
  simp only [one_mul, mul_one] at hi hj hW he
  refine ⟨hi, ?_, ⟨W, hW⟩, ?_⟩
  · rw [SignedMeasure.totalVariation_eq_variation]
    exact hj
  intro w hw
  let W' : VΩ := ⟨w, Submodule.mem_top⟩
  have eq := he W' hw
  have dz (z : X) : dot z (0 : X) = 0 := by simp [dot]
  have hzero (x : X) : (fun i => fderiv ℝ (fun _ : X => (1 : ℝ)) x (Pi.single i 1)) = 0 := by
    funext i
    simp
  simp only [hzero, dz, mul_zero, integral_zero, sub_zero, integral_const, smul_eq_mul, mul_one,
    Measure.real] at eq
  refine eq.le.trans (add_le_add ((add_le_add le_rfl ((signed_le hσ).trans
    (diffuse_bound d _ ?_))).trans (parts_le hΩc hΩL hp hpn hd σ))
      ((signed_le hσ).trans (load_abs L W')))
  intro x
  exact (abs_of_nonneg (ramp_bounds hℓ κ (σ * ut x)).1).le.trans (ramp_bounds hℓ κ _).2

private theorem strip_absorb {p ν C A : ℝ} (hp : 2 < p) (hν : 0 < ν)
    (hC : 0 ≤ C) (hA : 0 ≤ A) :
    ∃ c : ℝ, 0 < c ∧ ∀ ℓ g : ℝ, 0 < ℓ → 0 ≤ g →
      ℓ⁻¹ * (ν * (ℓ * g) ^ p) ≤ C + C * (A + g) → (ℓ * g) ^ p ≤ c * (1 + ℓ) := by
  have hq : p.HolderConjugate (p / (p - 1)) := Real.HolderConjugate.conjExponent (by linarith)
  obtain ⟨K, hK, hY⟩ := young_mul_le_with_constant hq (by positivity : 0 < ν / 2)
  let B := K * C ^ (p / (p - 1))
  have hB : 0 ≤ B := by unfold B; positivity
  refine ⟨(2 * (1 + B + C + C * A)) / ν, by positivity, ?_⟩
  intro ℓ g hℓ hg h
  have h₁ := hY (ℓ * g) C (by positivity) hC
  change ℓ * g * C ≤ ν / 2 * (ℓ * g) ^ p + B at h₁
  rw [inv_mul_le_iff₀ hℓ] at h
  rw [div_mul_eq_mul_div, le_div_iff₀ hν]
  linarith only [h, h₁, hC, hB, hℓ, mul_nonneg hB hℓ.le, mul_nonneg hC hA]

private theorem ramp_decay {p C c : ℝ} (hp : 2 < p) (hc : 0 < c)
    {ℓ a g : ℕ → ℝ} (hℓ : ∀ j, 0 < ℓ j) (ht : Tendsto ℓ atTop atTop)
    (ha : ∀ j, 0 ≤ a j) (hg : ∀ j, 0 ≤ g j)
    (hv : ∀ j, a j ^ p ≤ C / ℓ j)
    (hb : ∀ j, (ℓ j * g j) ^ p ≤ c * (1 + ℓ j)) :
    Tendsto (fun j => a j + g j) atTop (𝓝 0) := by
  have hp0 : 0 < p := by linarith
  have aux (f : ℕ → ℝ) (hf : ∀ j, 0 ≤ f j) (D : ℝ)
      (h : ∀ᶠ j in atTop, f j ^ p ≤ D / ℓ j) : Tendsto f atTop (𝓝 0) := by
    have hpow : Tendsto (fun j => f j ^ p) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (tendsto_const_nhds.div_atTop ht) (Eventually.of_forall fun j => Real.rpow_nonneg (hf j)
            _) h
    have hx := hpow.rpow_const (p := p⁻¹) (Or.inr (by positivity))
    rw [Real.zero_rpow (by positivity : p⁻¹ ≠ 0)] at hx
    exact hx.congr fun j => Real.rpow_rpow_inv (hf j) hp0.ne'
  have hg0 : Tendsto g atTop (𝓝 0) := by
    apply aux g hg (2 * c)
    filter_upwards [ht.eventually (eventually_ge_atTop 1)] with j hj
    have he := hb j
    rw [Real.mul_rpow (hℓ j).le (hg j)] at he
    have hsq : ℓ j * ℓ j ≤ ℓ j ^ p := by
      rw [← sq, ← Real.rpow_two]
      exact Real.rpow_le_rpow_of_exponent_le hj hp.le
    rw [le_div_iff₀ (hℓ j)]
    apply le_of_mul_le_mul_left _ (hℓ j)
    calc
      _ = ℓ j * ℓ j * g j ^ p := by ring
      _ ≤ ℓ j ^ p * g j ^ p := mul_le_mul_of_nonneg_right hsq (Real.rpow_nonneg (hg j) _)
      _ ≤ c * (1 + ℓ j) := he
      _ ≤ ℓ j * (2 * c) := by linarith only [mul_le_mul_of_nonneg_left hj hc.le]
  simpa only [add_zero] using (aux a ha C (Eventually.of_forall hv)).add hg0

private theorem ae_diffuse {d : SignedMeasure MΩ}
    (hd : ∀ E : Set MΩ, MeasurableSet E → IsPolar p (Subtype.val '' E) → d.totalVariation E = 0)
    {P : X → Prop} (hq : QuasiEverywhereOn p (closure (Ω : Set X)) P) :
    ∀ᵐ (x : MΩ) ∂d.totalVariation, P x := by
  refine ae_of_isPolar_exception hd (isPolar_mono ?_ hq)
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨x.property, hx⟩

private theorem diffuse_limit (hΩb : Bornology.IsBounded (Ω : Set X))
    (hΩc : IsConnected (Ω : Set X)) (hΩL : IsLipschitzDomain (Ω : Set X))
    (hp : 2 < p) (hpn : p < n) {d : SignedMeasure MΩ}
    (hd : ∀ E : Set MΩ, MeasurableSet E → IsPolar p (Subtype.val '' E) → d.totalVariation E = 0)
    {w : ℕ → SobolevSpace Ω p} (hw : Tendsto w atTop (𝓝 0))
    {f : ℕ → MΩ → ℝ} (hi : ∀ i, Integrable (f i) d.totalVariation)
    (hb : ∀ i x, |f i x| ≤ 1) (he : ∀ i (a : X → ℝ),
      IsQuasiRepOn p .neumann Ω hΩb hΩL (w i) a → f i =ᵐ[d.totalVariation] fun x => a x) :
    Tendsto (fun i => ∫ x, f i x ∂d.totalVariation) atTop (𝓝 0) := by
  have hq := lem_qc p hp hpn
  obtain ⟨hreps, hcont⟩ := hq.2.1 Ω hΩb hΩc hΩL
  obtain ⟨z, hz, -⟩ := hreps 0
  have hz0 : ∀ᵐ (x : MΩ) ∂d.totalVariation, z x = 0 := by
    refine ae_diffuse hd (hcont 0 (fun _ => 0) continuousOn_const ?_ z hz)
    exact (Lp.coeFn_zero ℝ (ENNReal.ofReal p) mΩ).symm
  choose a ha _ using fun i => hreps (w i)
  refine Filter.tendsto_of_subseq_tendsto fun σ hσ => ?_
  obtain ⟨τ, -, ht⟩ := hq.2.2.2.1 Ω hΩb hΩc hΩL 0 (w ∘ σ) (hw.comp hσ)
  have heq : ∀ᵐ (x : MΩ) ∂d.totalVariation, ∀ i, f i x = a i x :=
    ae_all_iff.mpr (fun i => he i _ (ha i))
  have hl := ae_diffuse hd (ht z (a ∘ σ) hz (fun i => ha (σ i)))
  refine ⟨τ, ?_⟩
  have hlim : Tendsto (fun j => ∫ x, f (σ (τ j)) x ∂d.totalVariation) atTop
      (𝓝 (∫ _ : MΩ, (0 : ℝ) ∂d.totalVariation)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
      (fun j => (hi _).aestronglyMeasurable) (integrable_const _)
      (fun j => Eventually.of_forall (hb _)) ?_
    filter_upwards [heq, hl, hz0] with x hx h1 h0
    rw [h0] at h1
    exact h1.congr fun j => (hx _).symm
  rw [integral_zero] at hlim
  exact hlim

private theorem ramp_rep (hΩc : IsConnected (Ω : Set X))
    {hp : 2 < p} {hpn : p < n} {ν Λ : ℝ} {b : X → X → X}
    (_hb : SatisfiesCenteredStructure Ω p hp hpn ν Λ b)
    {μ d : SignedMeasure MΩ} {a c : FiniteMeasure MΩ}
    (hd : IsCapacitaryDecomposition p .neumann Ω hΩb μ d a c)
    {L : VΩ →L[ℝ] ℝ} {v ut : X → ℝ} {G : X → X}
    (hs : IsAbsoluteRenormalizedNeumannSolution Ω hΩb hΩL p hp hpn b μ L v)
    (_hv : MemSobolev Ω 1 le_rfl v G)
    (hr : ∀ (k : ℝ) (hk : 0 < k) (w : SobolevSpace Ω p),
      w.value =ᵐ[mΩ] (fun x => trunc k hk (v x)) →
      IsQuasiRepOn p .neumann Ω hΩb hΩL w (fun x => trunc k hk (ut x)))
    {κ ℓ σ : ℝ} (hκ : 0 ≤ κ) (hℓ : 0 < ℓ) (hσ : σ = 1 ∨ σ = -1)
    (w : SobolevSpace Ω p) (hw : w.value =ᵐ[mΩ] fun x => ramp κ ℓ hℓ (σ * v x))
    (r : X → ℝ) (hrw : IsQuasiRepOn p .neumann Ω hΩb hΩL w r) :
    (fun x : MΩ => ramp κ ℓ hℓ (σ * ut x)) =ᵐ[d.totalVariation] fun x => r x := by
  have hk : 0 < κ + ℓ := by linarith
  obtain ⟨-, -, -, -, -, -, -, -, hT, -⟩ := hs
  obtain ⟨T, ht⟩ := hT (κ + ℓ) hk
  have hrt := hr _ hk T ht
  have hq := (lem_qc p hp hpn).2.2.2.2.2.1 Ω hΩb hΩc hΩL T T _ _ hrt hrt
  have he := (hq.2.1 _ _ (ramp_lip (κ := κ) hℓ hσ)).2 w
  have he' : w.value =ᵐ[mΩ] fun x => ramp κ ℓ hℓ (σ * T.value x) := by
    filter_upwards [hw, ht] with x hx hy
    rw [hx, hy, ramp_trunc hκ hℓ hσ]
  have hae := ae_diffuse hd.2.1 (he he' r hrw)
  filter_upwards [hae] with x hx
  simpa only [ramp_trunc hκ hℓ hσ] using hx.symm

private theorem load_nonneg (L : VΩ →L[ℝ] ℝ) : 0 ≤ ‖L‖ := by
  let ambient : NormedSpace ℝ (SobolevSpace Ω p) := inferInstance
  let test : NormedSpace ℝ VΩ := Submodule.normedSpace (Problem.neumann.testSubmodule Ω p)
  exact @ContinuousLinearMap.opNorm_nonneg ℝ ℝ VΩ ℝ _ _ _ _ test _ _ L

private theorem point_bound (hΩc : IsConnected (Ω : Set X))
    {hp : 2 < p} {hpn : p < n} {ν Λ : ℝ} {b : X → X → X}
    (hb : SatisfiesCenteredStructure Ω p hp hpn ν Λ b)
    {μ d : SignedMeasure MΩ} {a c : FiniteMeasure MΩ}
    (hd : IsCapacitaryDecomposition p .neumann Ω hΩb μ d a c)
    {L : VΩ →L[ℝ] ℝ} {v ut : X → ℝ} {G : X → X}
    (hs : IsAbsoluteRenormalizedNeumannSolution Ω hΩb hΩL p hp hpn b μ L v)
    (hv : MemSobolev Ω 1 le_rfl v G)
    (hr : ∀ (k : ℝ) (hk : 0 < k) (w : SobolevSpace Ω p),
      w.value =ᵐ[mΩ] (fun x => trunc k hk (v x)) →
      IsQuasiRepOn p .neumann Ω hΩb hΩL w (fun x => trunc k hk (ut x)))
    {κ ℓ σ : ℝ} (hκ : 0 ≤ κ) (hℓ : 0 < ℓ) (hσ : σ = 1 ∨ σ = -1)
    {C A B : ℝ} (hC : 0 ≤ C) (hvol : (volume (Ω : Set X)).toReal = A)
    (hdata : (μ.totalVariation Set.univ).toReal + (‖L‖ + (eLpNorm v 1 mΩ).toReal) ≤ C)
    (habs : ∀ t g : ℝ, 0 < t → 0 ≤ g →
      t⁻¹ * (ν * (t * g) ^ p) ≤ C + C * (A ^ p⁻¹ + g) → (t * g) ^ p ≤ B * (1 + t)) :
    let Y := {y | κ < σ * v y ∧ σ * v y < κ + ℓ}.indicator (fun y => len (G y) ^ p)
    Integrable Y mΩ ∧ (∫ x, Y x ∂mΩ) ≤ B * (1 + ℓ) ∧
    Integrable (fun x : MΩ => ramp κ ℓ hℓ (σ * ut x)) d.totalVariation ∧
    (∃ w : SobolevSpace Ω p, w.value =ᵐ[mΩ] fun x => ramp κ ℓ hℓ (σ * v x)) ∧
    ∀ w : SobolevSpace Ω p, w.value =ᵐ[mΩ] (fun x => ramp κ ℓ hℓ (σ * v x)) →
      ‖w.value‖ ^ p ≤ C / ℓ ∧ (ℓ * ‖w.grad‖) ^ p ≤ B * (1 + ℓ) := by
  intro Y
  let : IsFiniteMeasure mΩ := isFiniteMeasure_restrict.2 hΩb.measure_lt_top.ne
  obtain ⟨hi, hj, ⟨w, hw⟩, htail⟩ := tail_one hΩc hb hd hs hv hr hκ hℓ hσ
  obtain ⟨hY, heq⟩ := strip_power hp hpn hv hℓ hσ w hw
  have htv : (μ.totalVariation Set.univ).toReal ≤ C :=
    (le_add_of_nonneg_right (add_nonneg (load_nonneg L) ENNReal.toReal_nonneg)).trans hdata
  have hsum : ‖L‖ + (eLpNorm v 1 mΩ).toReal ≤ C :=
    (le_add_of_nonneg_left ENNReal.toReal_nonneg).trans hdata
  have hL : ‖L‖ ≤ C := (le_add_of_nonneg_right ENNReal.toReal_nonneg).trans hsum
  have hu : (eLpNorm v 1 mΩ).toReal ≤ C := (le_add_of_nonneg_left (load_nonneg L)).trans hsum
  have hE : ν * (∫ x, Y x ∂mΩ) ≤ ∫ x, {y | κ < σ * v y ∧ σ * v y < κ + ℓ}.indicator
      (fun y => dot (b y (G y)) (G y)) x ∂mΩ := by
    rw [← integral_const_mul]
    refine integral_mono_ae (hY.const_mul ν) hi ?_
    filter_upwards [(fieldlem Ω p hp hpn ν Λ b hb).1] with x hx
    simp only [Y, Set.indicator, Set.mem_ofPred_eq]
    split
    · exact hx.2 _
    · rw [mul_zero]
  have hgrad (W : SobolevSpace Ω p) (hW : W.value =ᵐ[mΩ] fun x => ramp κ ℓ hℓ (σ * v x)) :
      (ℓ * ‖W.grad‖) ^ p ≤ B * (1 + ℓ) := by
    apply habs ℓ _ hℓ (norm_nonneg _)
    rw [← (strip_power hp hpn hv hℓ hσ W hW).2]
    refine (mul_le_mul_of_nonneg_left hE (inv_nonneg.mpr hℓ.le)).trans
      ((htail W hW).trans (add_le_add htv (mul_le_mul hL ?_ (norm_nonneg _) hC)))
    rw [← hvol]
    exact (sobolev_norm_le_add W).trans (add_le_add (value_uniform hℓ W hW) le_rfl)
  refine ⟨hY, heq.le.trans (hgrad w hw), hj, ⟨w, hw⟩, fun W hW => ⟨?_, hgrad W hW⟩⟩
  have hv1 : MemLp v 1 mΩ := by simpa only [ENNReal.ofReal_one] using hv.1
  exact (value_power hv1 hκ hℓ hσ W hW).trans (div_le_div_of_nonneg_right hu hℓ.le)

/-- `lem:trunc-stab#step1`. The same strip constant works
on every domain of volume `A` with common bound `C` on the data. Uniformity of the two
limits is expressed by allowing the index, threshold and sign to vary arbitrarily along
every sequence of positive widths tending to infinity. -/
theorem step1 (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (ν A C : ℝ) (hν : 0 < ν)
    (hA : 0 ≤ A) (hC : 0 ≤ C) :
    ∃ B : ℝ, 0 < B ∧ ∀ {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ))
      (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ))) (_hΩc : IsConnected (Ω : Set (Fin n → ℝ)))
      (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ))) (hpn : p < n),
    (volume (Ω : Set (Fin n → ℝ))).toReal = A →
    ∀ (Λ : ℝ) (b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)), SatisfiesCenteredStructure Ω p hp
        hpn ν Λ b →
    ∀ (μ d : SignedMeasure ↥(Problem.neumann.carrier Ω)) (a c : FiniteMeasure
        ↥(Problem.neumann.carrier Ω)),
    IsCapacitaryDecomposition p .neumann Ω hΩb μ d a c →
    ∀ (L : ℕ → ↥(Problem.neumann.testSubmodule Ω p) →L[ℝ] ℝ) (v : ℕ → (Fin n → ℝ) → ℝ),
    (∀ i, IsAbsoluteRenormalizedNeumannSolution Ω hΩb hΩL p hp hpn b μ (L i) (v i)) →
    (∀ i, (μ.totalVariation Set.univ).toReal + (‖L i‖ + (eLpNorm (v i) 1 (volume.restrict (Ω :
        Set (Fin n → ℝ)))).toReal) ≤ C) →
    ∀ (G : ℕ → (Fin n → ℝ) → (Fin n → ℝ)) (ut : ℕ → (Fin n → ℝ) → ℝ), (∀ i, MemSobolev Ω 1
        le_rfl (v i) (G i)) →
    (∀ i (k : ℝ) (hk : 0 < k) (w : SobolevSpace Ω p),
      w.value =ᵐ[(volume.restrict (Ω : Set (Fin n → ℝ)))] (fun x => trunc k hk (v i x)) →
      IsQuasiRepOn p .neumann Ω hΩb hΩL w (fun x => trunc k hk (ut i x))) →
    (∀ i (κ ℓ σ : ℝ), 0 ≤ κ → ∀ hℓ : 0 < ℓ, σ = 1 ∨ σ = -1 →
      let Y := {y | κ < σ * v i y ∧ σ * v i y < κ + ℓ}.indicator (fun y => len (G i y) ^ p)
      Integrable Y (volume.restrict (Ω : Set (Fin n → ℝ))) ∧ (∫ x, Y x ∂(volume.restrict (Ω :
          Set (Fin n → ℝ)))) ≤ B * (1 + ℓ) ∧
      (∃ w : SobolevSpace Ω p, w.value =ᵐ[(volume.restrict (Ω : Set (Fin n → ℝ)))] fun x => ramp
          κ ℓ hℓ (σ * v i x)) ∧
      Integrable (fun x : ↥(Problem.neumann.carrier Ω) => ramp κ ℓ hℓ (σ * ut i x))
          d.totalVariation) ∧
    ∀ (i : ℕ → ℕ) (κ ℓ σ : ℕ → ℝ), (∀ j, 0 ≤ κ j) → ∀ hℓ : ∀ j, 0 < ℓ j,
      Tendsto ℓ atTop atTop → (∀ j, σ j = 1 ∨ σ j = -1) →
      (∀ w : ℕ → SobolevSpace Ω p,
        (∀ j, (w j).value =ᵐ[(volume.restrict (Ω : Set (Fin n → ℝ)))] fun x => ramp (κ j) (ℓ j)
            (hℓ j) (σ j * v (i j) x)) →
        Tendsto w atTop (𝓝 0)) ∧
      Tendsto (fun j => ∫ x : ↥(Problem.neumann.carrier Ω), ramp (κ j) (ℓ j) (hℓ j) (σ j * ut (i
          j) x)
        ∂d.totalVariation) atTop (𝓝 0) := by
  obtain ⟨B, hB, habs⟩ := strip_absorb hp hν hC (Real.rpow_nonneg hA (p⁻¹))
  refine ⟨B, hB, ?_⟩
  intro n Ω hΩb hΩc hΩL hpn hvol Λ b hb μ d a c hd L v hs hdata G ut hv hr
  have H (i : ℕ) {κ ℓ σ : ℝ} (hκ : 0 ≤ κ) (hℓ : 0 < ℓ) (hσ : σ = 1 ∨ σ = -1) :=
    point_bound hΩc hb hd (hs i) (hv i) (hr i) hκ hℓ hσ hC hvol (hdata i) habs
  constructor
  · intro i κ ℓ σ hκ hℓ hσ
    obtain ⟨hi, hy, hj, hw, -⟩ := H i hκ hℓ hσ
    exact ⟨hi, hy, hw, hj⟩
  intro i κ ℓ σ hκ hℓ ht hσ
  have H' (j : ℕ) := H (i j) (hκ j) (hℓ j) (hσ j)
  have hw0 (w : ℕ → SobolevSpace Ω p)
      (hw : ∀ j, (w j).value =ᵐ[(volume.restrict (Ω : Set (Fin n → ℝ)))] fun x => ramp (κ j) (ℓ
          j) (hℓ j) (σ j * v (i j) x)) :
      Tendsto w atTop (𝓝 0) := by
    have H'' (j : ℕ) := (H' j).2.2.2.2 (w j) (hw j)
    refine squeeze_zero_norm (a := fun j => ‖(w j).value‖ + ‖(w j).grad‖)
      (fun j => sobolev_norm_le_add _) ?_
    exact ramp_decay hp hB hℓ ht (fun j => norm_nonneg _) (fun j => norm_nonneg _)
      (fun j => (H'' j).1) (fun j => (H'' j).2)
  refine ⟨hw0, ?_⟩
  choose w hw using fun j => (H' j).2.2.2.1
  refine diffuse_limit hΩb hΩc hΩL hp hpn hd.2.1 (hw0 w hw)
    (fun j => (H' j).2.2.1) ?_ ?_
  · intro j x
    obtain ⟨h0, h1⟩ := ramp_bounds (hℓ j) (κ j) (σ j * ut (i j) x)
    exact (abs_of_nonneg h0).le.trans h1
  · intro j
    exact ramp_rep hΩc hb hd (hs (i j)) (hv (i j)) (hr (i j)) (hκ j) (hℓ j) (hσ j)
      (w j) (hw j)

end PLaplace.Paper.lem_trunc_stab

end
