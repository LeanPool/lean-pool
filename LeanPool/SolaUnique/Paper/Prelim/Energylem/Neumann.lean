/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Frozen.Basic.IsLipschitzDomain
public import LeanPool.SolaUnique.Frozen.Sobolev.OneSobolev
public import LeanPool.SolaUnique.Frozen.Sobolev.SobolevSpaceGrad
public import LeanPool.SolaUnique.Frozen.Sobolev.SobolevSpaceValue
public import LeanPool.SolaUnique.Frozen.Structure.IsCaratheodory
public import LeanPool.SolaUnique.Frozen.Structure.SatisfiesGrowth
public import Mathlib.Analysis.Normed.Module.Dual
import LeanPool.SolaUnique.Library.Common.Sobolev.EnergySolutions
import LeanPool.SolaUnique.Library.FunctionalAnalysis.BrowderMinty.Surjective
import LeanPool.SolaUnique.Library.Sobolev.WeakCompactness.Reflexive
import LeanPool.SolaUnique.Paper.Prelim.Coercive.FluxContinuity
import LeanPool.SolaUnique.Paper.Prelim.Coercive.LowerBound
import LeanPool.SolaUnique.Paper.Prelim.Poincare

/-! # Energylem: Neumann -/

public section

open MeasureTheory Filter Topology

namespace PLaplace.Paper

variable {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
variable {p : ℝ} [Fact (1 ≤ p)]

local notation "W" => SobolevSpace Ω p
local notation "mΩ" => volume.restrict (Ω : Set (Fin n → ℝ))
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "P" => ENNReal.ofReal p
local notation "Q" => ENNReal.ofReal (p / (p - 1))

/-- Integration of the value component is a continuous linear functional. -/
private theorem exists_integral_functional
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ))) (hp : 1 < p) :
    ∃ M : StrongDual ℝ W, ∀ u : W, M u = ∫ x, u.value x ∂mΩ := by
  let : IsFiniteMeasure mΩ := isFiniteMeasure_restrict.2 hΩb.measure_lt_top.ne
  let : Fact (1 ≤ Q) := ⟨ENNReal.one_le_ofReal.2 ((one_le_div (sub_pos.mpr hp)).2 (by linarith))⟩
  let : ENNReal.HolderConjugate Q P :=
    (Real.HolderConjugate.conjExponent hp).symm.ennrealOfReal
  let value : W →L[ℝ] Lp ℝ P mΩ :=
    (WithLp.fstL P ℝ _ _).comp (sobolevSubmodule Ω p).subtypeL
  let h₁ : MemLp (fun _ : Fin n → ℝ => (1 : ℝ)) Q mΩ := memLp_const 1
  let ip : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := innerSL ℝ
  let I := ip.lpPairing mΩ Q P (h₁.toLp _)
  refine ⟨I.comp value, fun u => ?_⟩
  change ip.lpPairing mΩ Q P (h₁.toLp _) (value u) = _
  rw [ContinuousLinearMap.lpPairing_eq_integral]
  apply integral_congr_ae
  filter_upwards [h₁.coeFn_toLp] with x hx
  change inner ℝ (h₁.toLp _ x) (u.value x) = u.value x
  rw [hx, Real.inner_apply, one_mul]

/-- The full Sobolev flux operator is norm continuous and the pairing is integrable. -/
private theorem exists_neumann_flux_operator
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hp : 2 < p) (hpn : p < n) {ν Λ : ℝ} (hν : 0 < ν) (hνΛ : ν < Λ)
    {a : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    (ha : IsCaratheodory Ω a) (hg : SatisfiesGrowth Ω p hp hpn ν Λ hν hνΛ a) :
    ∃ B : W → StrongDual ℝ W, Continuous B ∧ ∀ u φ : W,
      let f := fun x => dot (a x (WithLp.ofLp (u.grad x))) (WithLp.ofLp (φ.grad x))
      Integrable f mΩ ∧ ∫ x, f x ∂mΩ = B u φ := by
  have hp₁ : 1 < p := one_lt_two.trans hp
  have hs : 0 < p - 1 := sub_pos.mpr hp₁
  let : IsFiniteMeasure mΩ := isFiniteMeasure_restrict.2 hΩb.measure_lt_top.ne
  let : Fact (1 ≤ Q) := ⟨ENNReal.one_le_ofReal.2 ((one_le_div hs).2 (by linarith))⟩
  let : ENNReal.HolderConjugate Q P :=
    (Real.HolderConjugate.conjExponent hp₁).symm.ennrealOfReal
  let grad : W →L[ℝ] Lp E P mΩ :=
    (WithLp.sndL P ℝ _ _).comp (sobolevSubmodule Ω p).subtypeL
  let flux (u : W) := fun x => WithLp.toLp 2 (a x (WithLp.ofLp (u.grad x)))
  have hgrow : ∀ᵐ x ∂mΩ, ∀ z, len (a x z) ≤ Λ * (1 + len z ^ (p - 1)) := by
    filter_upwards [hg] with x hx z
    exact (hx z z z).1
  have hflux (u : W) : MemLp (flux u) Q mΩ :=
    memLp_flux hp₁ ha.1 ha.2 (memLp_const (1 : ℝ)) hgrow (Lp.memLp u.grad)
  let N (u : W) : Lp E Q mΩ := (hflux u).toLp (flux u)
  have hN : Continuous N := by
    rw [continuous_iff_seqContinuous]
    intro uj u hu
    have hgrad : Tendsto (fun j => (uj j).grad) atTop (𝓝 u.grad) :=
      (grad.continuous.tendsto u).comp hu
    have hconv := (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).1 hgrad
    have h := (lem_coercive.flux_continuity p hp hpn ν Λ hν hνΛ Ω a ha hg p
      (by linarith) Ω Set.Subset.rfl Ω.isOpen.measurableSet.nullMeasurableSet
      hΩb.measure_lt_top (fun j x => WithLp.ofLp ((uj j).grad x))
      (fun x => WithLp.ofLp (u.grad x)) (fun j => Lp.memLp (uj j).grad)
      (Lp.memLp u.grad) hconv).2.2
    exact (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ (fun j => hflux (uj j)) _ (hflux u)).2 h
  let ip : E →L[ℝ] E →L[ℝ] ℝ := innerSL ℝ
  have hip (x y : E) : ip x y = dot (WithLp.ofLp x) (WithLp.ofLp y) := by
    rw [show ip x y = inner ℝ x y from rfl, PiLp.inner_apply]
    unfold dot
    exact Finset.sum_congr rfl fun i _ => by simp [mul_comm]
  let precompose : (Lp E P mΩ →L[ℝ] ℝ) →L[ℝ] StrongDual ℝ W :=
    (ContinuousLinearMap.compL ℝ W (Lp E P mΩ) ℝ).flip grad
  let pairing : Lp E Q mΩ →L[ℝ] StrongDual ℝ W :=
    precompose.comp (ip.lpPairing mΩ Q P)
  refine ⟨fun u => pairing (N u), pairing.continuous.comp hN, fun u φ => ?_⟩
  change Integrable _ mΩ ∧ _ = ip.lpPairing mΩ Q P (N u) (grad φ)
  constructor
  · have h := memLp_one_iff_integrable.1 (ip.memLp_of_bilin 1 (hflux u) (Lp.memLp (grad φ)))
    exact h.congr (Eventually.of_forall fun x => hip (flux u x) (grad φ x))
  · rw [ip.lpPairing_eq_integral]
    apply integral_congr_ae
    filter_upwards [(hflux u).coeFn_toLp] with x hx
    change _ = ip (N u x) (grad φ x)
    rw [hx, hip]
    rfl

/-- The difference pairing controls the full gradient of the difference. -/
private theorem neumann_flux_monotonicity
    (hp : 2 < p) (hpn : p < n) {ν Λ : ℝ} (hν : 0 < ν) (hνΛ : ν < Λ)
    {a : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    (hg : SatisfiesGrowth Ω p hp hpn ν Λ hν hνΛ a)
    (B : W → StrongDual ℝ W)
    (hB : ∀ u φ : W,
      let f := fun x => dot (a x (WithLp.ofLp (u.grad x))) (WithLp.ofLp (φ.grad x))
      Integrable f mΩ ∧ ∫ x, f x ∂mΩ = B u φ)
    (u v : W) : ν * ‖(u - v : W).grad‖ ^ p ≤ (B u - B v) (u - v) := by
  obtain ⟨hiu, hu⟩ := hB u (u - v)
  obtain ⟨hiv, hv⟩ := hB v (u - v)
  rw [sub_apply, ← hu, ← hv, ← integral_sub hiu hiv, ← integral_Lp_norm_rpow,
    ← integral_const_mul]
  refine integral_mono_ae ((integrable_norm_rpow _).const_mul ν) (hiu.sub hiv) ?_
  have hgrad : ⇑(u - v : W).grad =ᵐ[mΩ] fun x => u.grad x - v.grad x :=
    Lp.coeFn_sub u.grad v.grad
  filter_upwards [hgrad, hg] with x hx hgx
  change ν * ‖(u - v : W).grad x‖ ^ p ≤
    dot (a x (WithLp.ofLp (u.grad x))) (WithLp.ofLp ((u - v : W).grad x)) -
      dot (a x (WithLp.ofLp (v.grad x))) (WithLp.ofLp ((u - v : W).grad x))
  rw [hx, norm_ofLp_eq_len, WithLp.ofLp_sub, ← dot_sub_left]
  exact (hgx 0 _ _).2

/-- The zero-lift coercivity estimate integrated over the domain. -/
private theorem neumann_flux_coercivity
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hp : 2 < p) (hpn : p < n) {ν Λ : ℝ} (hν : 0 < ν) (hνΛ : ν < Λ)
    {a : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    (ha : IsCaratheodory Ω a) (hg : SatisfiesGrowth Ω p hp hpn ν Λ hν hνΛ a)
    (B : W → StrongDual ℝ W)
    (hB : ∀ u φ : W,
      let f := fun x => dot (a x (WithLp.ofLp (u.grad x))) (WithLp.ofLp (φ.grad x))
      Integrable f mΩ ∧ ∫ x, f x ∂mΩ = B u φ) :
    ∃ I : ℝ, 0 ≤ I ∧ ∀ u : W, ν / 2 * ‖u.grad‖ ^ p - I ≤ B u u := by
  let : IsFiniteMeasure mΩ := isFiniteMeasure_restrict.2 hΩb.measure_lt_top.ne
  obtain ⟨C, hC, hlow⟩ := lem_coercive.lower_bound p hp ν Λ hν hνΛ
  refine ⟨∫ _ : Fin n → ℝ, C ∂mΩ, integral_nonneg (fun _ => zero_le_one.trans hC), ?_⟩
  intro u
  have hnorm := (integrable_norm_rpow u.grad).const_mul (ν / 2)
  have hc : Integrable (fun _ : Fin n → ℝ => C) mΩ := integrable_const C
  rw [← (hB u u).2, ← integral_Lp_norm_rpow, ← integral_const_mul, ← integral_sub hnorm hc]
  refine integral_mono_ae (hnorm.sub hc) (hB u u).1 ?_
  filter_upwards [hlow hpn Ω a ha hg] with x hx
  change ν / 2 * ‖u.grad x‖ ^ p - C ≤ _
  rw [norm_ofLp_eq_len]
  exact hx _

/-- In the zero-mean subspace the gradient controls the entire Sobolev norm. -/
private theorem neumann_norm_le_grad
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩc : IsConnected (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ))) (hp : 2 < p) (hpn : p < n)
    (M : StrongDual ℝ W) (hM : ∀ u : W, M u = ∫ x, u.value x ∂mΩ) :
    ∃ K : ℝ, 0 < K ∧ ∀ u : W, M u = 0 → ‖u‖ ≤ K * ‖u.grad‖ := by
  obtain ⟨C, hC, hP⟩ := eq_poincare Ω hΩb hΩc hΩL p
  refine ⟨C + 1, by linarith, fun u hu => ?_⟩
  have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (Lp.eLpNorm_ne_top u.grad)) ((hP p hp hpn le_rfl).2 u ((hM u).symm.trans hu))
  have hval : ‖u.value‖ ≤ C * ‖u.grad‖ := by
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (zero_le_one.trans hC),
      ← Lp.norm_def] using h
  calc
    ‖u‖ ≤ ‖u.value‖ + ‖u.grad‖ := sobolev_norm_le_add u
    _ ≤ C * ‖u.grad‖ + ‖u.grad‖ := add_le_add_left hval _
    _ = (C + 1) * ‖u.grad‖ := by rw [add_mul, one_mul]

/-- Restrict the operator and the load to the closed kernel of the integral functional. -/
private theorem existsUnique_on_zero_mean
    (hp : 1 < p) (M : StrongDual ℝ W)
    (B : W → StrongDual ℝ W) (hBc : Continuous B) (F : StrongDual ℝ W)
    {ν K I : ℝ} (hν : 0 < ν) (hK : 0 < K) (hI : 0 ≤ I)
    (hmono : ∀ u v : W, ν * ‖(u - v : W).grad‖ ^ p ≤ (B u - B v) (u - v))
    (hlow : ∀ u : W, ν / 2 * ‖u.grad‖ ^ p - I ≤ B u u)
    (hNorm : ∀ u : W, M u = 0 → ‖u‖ ≤ K * ‖u.grad‖) :
    ∃! u : M.ker, ∀ φ : M.ker, B (u : W) (φ : W) = F (φ : W) := by
  let V := M.ker
  let iV : NormedAddCommGroup V := inferInstanceAs (NormedAddCommGroup M.ker)
  let iS : NormedSpace ℝ V := Submodule.normedSpace V
  have hV : IsClosed (V : Set W) := M.isClosed_ker
  let : CompleteSpace V := hV.completeSpace_coe
  let restrict : StrongDual ℝ W →L[ℝ] StrongDual ℝ V :=
    (ContinuousLinearMap.compL ℝ V W ℝ).flip V.subtypeL
  let A (u : V) := restrict (B (u : W))
  have hcA : Continuous A := restrict.continuous.comp (hBc.comp V.subtypeL.continuous)
  have hstrict (u v : V) (hne : u ≠ v) : 0 < (A u - A v) (u - v) := by
    have hpos : 0 < ‖u - v‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    have hgrad : 0 < ‖((u - v : V) : W).grad‖ := by
      by_contra! hle
      exact hpos.not_ge ((hNorm ((u - v : V) : W) (u - v).property).trans
        (mul_nonpos_of_nonneg_of_nonpos hK.le hle))
    exact (mul_pos hν (Real.rpow_pos_of_pos hgrad _)).trans_le (hmono (u : W) (v : W))
  have hhemi (u v w : V) : Continuous fun t : ℝ => A (u + t • v) w :=
    (ContinuousLinearMap.apply ℝ ℝ w).continuous.comp
      (hcA.comp (continuous_const.add (continuous_id.smul continuous_const)))
  have hco := exists_coercive_radius hp hK (show 0 < ν / 2 by positivity) hI
    (fun u : V => A u u) (fun u : V => ‖(u : W).grad‖)
    (fun u => hNorm (u : W) u.property) (fun u => hlow (u : W))
  have hVrefl := reflexive_of_isClosed_submodule (reflexive_w1p Ω p hp) V hV
  refine (existsUnique_congr fun u : V => ?_).mp
    (existsUnique_of_strict_monotone_hemicontinuous hVrefl A hstrict hhemi hco (restrict F))
  exact ⟨fun h φ => DFunLike.congr_fun h φ, fun h => ContinuousLinearMap.ext h⟩

omit [Fact (1 ≤ p)] in
variable (Ω p) in
/-- `energylem#neumann`.
A balanced load has a unique zero-mean Neumann solution and every other solution differs
from it by a constant. An unbalanced load has no solution. -/
theorem energylem.neumann
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩc : IsConnected (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
    (hp : 2 < p) (hpn : p < n) (ν Λ : ℝ) (hν : 0 < ν) (hνΛ : ν < Λ)
    (a : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (ha : IsCaratheodory Ω a) (hg : SatisfiesGrowth Ω p hp hpn ν Λ hν hνΛ a) :
    letI : Fact (1 ≤ p) := ⟨(one_lt_two.trans hp).le⟩
    ∀ F : StrongDual ℝ W,
      let one := oneSobolev Ω hΩb p
      let solves (u : W) : Prop := ∀ φ : W,
        (∫ x, dot (a x (WithLp.ofLp (u.grad x))) (WithLp.ofLp (φ.grad x)) ∂mΩ) = F φ
      (F one = 0 →
        (∃! U : W, (∫ x, U.value x ∂mΩ) = 0 ∧ solves U) ∧
        ∀ U : W, (∫ x, U.value x ∂mΩ) = 0 → solves U →
          ∀ U' : W, solves U' → ∃ c : ℝ, U' - U = c • one) ∧
      (F one ≠ 0 → ¬ ∃ U : W, solves U) := by
  let : Fact (1 ≤ p) := ⟨(one_lt_two.trans hp).le⟩
  intro F one solves
  have hp₁ : 1 < p := one_lt_two.trans hp
  let : IsFiniteMeasure mΩ := isFiniteMeasure_restrict.2 hΩb.measure_lt_top.ne
  obtain ⟨M, hM⟩ := exists_integral_functional hΩb hp₁
  obtain ⟨B, hBc, hB⟩ := exists_neumann_flux_operator hΩb hp hpn hν hνΛ ha hg
  have hSolve (u : W) : solves u ↔ B u = F :=
    ⟨fun h => ContinuousLinearMap.ext fun φ => (hB u φ).2.symm.trans (h φ),
      fun h φ => (hB u φ).2.trans (DFunLike.congr_fun h φ)⟩
  have honeGrad : (one : W).grad = 0 := rfl
  have hBone (u : W) : B u one = 0 := by
    rw [← (hB u one).2]
    have hzero : ⇑(one : W).grad =ᵐ[mΩ] 0 := by
      rw [honeGrad]
      exact Lp.coeFn_zero _ _ _
    calc
      _ = ∫ _ : Fin n → ℝ, (0 : ℝ) ∂mΩ := by
        apply integral_congr_ae
        filter_upwards [hzero] with x hx
        rw [hx, Pi.zero_apply, WithLp.ofLp_zero]
        simp [dot]
      _ = 0 := integral_zero _ _
  have honeValue : ⇑(one : W).value =ᵐ[mΩ] fun _ => (1 : ℝ) :=
    (memLp_const (1 : ℝ)).coeFn_toLp
  have hMone : 0 < M one := by
    rw [hM, integral_congr_ae honeValue, integral_const, Measure.real, Measure.restrict_apply_univ]
    simp only [smul_eq_mul, mul_one]
    exact ENNReal.toReal_pos (Ω.isOpen.measure_pos volume hΩc.nonempty).ne'
      hΩb.measure_lt_top.ne
  let center (u : W) : M.ker :=
    ⟨u - (M u / M one) • one, by
      change M (u - (M u / M one) • one) = 0
      rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hMone.ne', sub_self]⟩
  have hcenterGrad (u : W) : ((center u : M.ker) : W).grad = u.grad := by
    change u.grad - (M u / M one) • (one : W).grad = u.grad
    rw [honeGrad, smul_zero, sub_zero]
  have hmono := neumann_flux_monotonicity hp hpn hν hνΛ hg B hB
  obtain ⟨I, hI, hlow⟩ := neumann_flux_coercivity hΩb hp hpn hν hνΛ ha hg B hB
  obtain ⟨K, hK, hNorm⟩ := neumann_norm_le_grad hΩb hΩc hΩL hp hpn M hM
  constructor
  · intro hF
    obtain ⟨u, hu, huniq⟩ :=
      existsUnique_on_zero_mean hp₁ M B hBc F hν hK hI hmono hlow hNorm
    have hfull : B (u : W) = F := by
      let L := B (u : W) - F
      have hL : L one = 0 := by rw [sub_apply, hBone, hF, sub_zero]
      apply ContinuousLinearMap.ext
      intro φ
      have hc : L (center φ : W) = 0 := by
        rw [sub_apply, hu, sub_self]
      change L (φ - (M φ / M one) • one) = 0 at hc
      rw [map_sub, map_smul, hL, smul_zero, sub_zero] at hc
      exact sub_eq_zero.mp hc
    constructor
    · refine ⟨(u : W), ⟨(hM _).symm.trans u.property, (hSolve _).2 hfull⟩, ?_⟩
      rintro U ⟨hmean, hsol⟩
      let v : M.ker := ⟨U, (hM U).trans hmean⟩
      have hv : ∀ φ : M.ker, B (v : W) (φ : W) = F (φ : W) :=
        fun φ => DFunLike.congr_fun ((hSolve U).1 hsol) (φ : W)
      exact congrArg Subtype.val (huniq v hv)
    · intro U _ hU U' hU'
      have h := hmono U' U
      rw [(hSolve _).1 hU', (hSolve _).1 hU, sub_self, zero_apply] at h
      have hgrad : (U' - U : W).grad = 0 := by
        by_contra hne
        exact (mul_pos hν (Real.rpow_pos_of_pos (norm_pos_iff.mpr hne) p)).not_ge h
      let w : W := center (U' - U)
      have hw : w = 0 := by
        apply norm_eq_zero.mp
        apply le_antisymm _ (norm_nonneg w)
        have hwgrad : w.grad = 0 := (hcenterGrad _).trans hgrad
        simpa [hwgrad] using hNorm w (center (U' - U)).property
      exact ⟨M (U' - U) / M one, sub_eq_zero.mp hw⟩
  · rintro hF ⟨u, hu⟩
    exact hF ((DFunLike.congr_fun ((hSolve u).1 hu) one).symm.trans (hBone u))

end PLaplace.Paper

end
