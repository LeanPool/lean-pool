/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Frozen.Sobolev.OneSobolev
public import LeanPool.SolaUnique.Frozen.Sobolev.ProblemTestSubmodule
public import LeanPool.SolaUnique.Frozen.Sobolev.TraceSpace
public import LeanPool.SolaUnique.Paper.Prelim.Coercive.LowerBound
import LeanPool.SolaUnique.Library.Common.Flux
import LeanPool.SolaUnique.Library.Common.Sobolev.NormIntegrals
import LeanPool.SolaUnique.Library.Sobolev.TraceRange.Quotient
import LeanPool.SolaUnique.Paper.Prelim.Poincare
import Mathlib.MeasureTheory.Function.Holder

/-! # Energylem: Energy Bound -/

public section

open MeasureTheory Filter

namespace PLaplace.Paper

/-- Absorb the load term and take the p-th root, allowing a factor-two trace lift. -/
private theorem bound_of_energy {p k I K L : ℝ} (hp : 1 < p) (hk : 0 < k)
    (hI : 0 ≤ I) (hK : 0 ≤ K) (hL : 0 ≤ L) :
    ∃ c : ℝ, 0 < c ∧ ∀ {X Y B t : ℝ}, 0 ≤ X → 0 ≤ Y → 0 ≤ B → 0 ≤ t → Y ≤ 2 * t →
      k * X ^ p ≤ I + K * Y ^ p + L * B * (X + Y) →
      X ≤ c * (1 + B ^ (1 / (p - 1)) + t) := by
  let q := p / (p - 1)
  have hpq : p.HolderConjugate q := Real.HolderConjugate.conjExponent hp
  have hp0 : 0 < p := by linarith
  obtain ⟨M, hM, hYoung⟩ := young_mul_le_with_constant hpq (ε := k / 2) (by positivity)
  let A := I + (K + k / 2) * (2 : ℝ) ^ p + 2 * M * L ^ q + 1
  have hA : 0 < A := by dsimp [A]; positivity
  let c := (A / (k / 2)) ^ (1 / p)
  have hc : 0 < c := by dsimp [c]; positivity
  have hcp : c ^ p = A / (k / 2) := by
    dsimp [c]
    rw [← Real.rpow_mul (by positivity : 0 ≤ A / (k / 2)), one_div_mul_cancel hp0.ne',
      Real.rpow_one]
  refine ⟨c, hc, ?_⟩
  intro X Y B t hX hY hB ht hYt henergy
  let R := 1 + B ^ (1 / (p - 1)) + t
  have hpow := Real.rpow_nonneg hB (1 / (p - 1))
  have hR1 : 1 ≤ R := by dsimp [R]; linarith
  have hR : 0 ≤ R := zero_le_one.trans hR1
  have hRp : 1 ≤ R ^ p := Real.one_le_rpow hR1 hp0.le
  have hYR : Y ^ p ≤ (2 : ℝ) ^ p * R ^ p := by
    rw [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hR]
    apply Real.rpow_le_rpow hY _ hp0.le
    dsimp [R]
    linarith
  have hBR : B ^ q ≤ R ^ p := by
    have e : B ^ q = (B ^ (1 / (p - 1))) ^ p := by
      rw [← Real.rpow_mul hB]
      congr 1
      dsimp [q]
      ring
    rw [e]
    apply Real.rpow_le_rpow hpow _ hp0.le
    dsimp [R]
    linarith
  have hy₁ := hYoung X (L * B) hX (mul_nonneg hL hB)
  have hy₂ := hYoung Y (L * B) hY (mul_nonneg hL hB)
  rw [Real.mul_rpow hL hB] at hy₁ hy₂
  have hsum : k / 2 * X ^ p ≤ I + (K + k / 2) * Y ^ p + (2 * M * L ^ q) * B ^ q := by
    linarith only [henergy, hy₁, hy₂]
  have htotal : k / 2 * X ^ p ≤ A * R ^ p := by
    calc
      _ ≤ I + (K + k / 2) * Y ^ p + (2 * M * L ^ q) * B ^ q := hsum
      _ ≤ I * R ^ p + (K + k / 2) * ((2 : ℝ) ^ p * R ^ p) +
          (2 * M * L ^ q) * R ^ p :=
        add_le_add (add_le_add (le_mul_of_one_le_right hI hRp)
          (mul_le_mul_of_nonneg_left hYR (by positivity)))
          (mul_le_mul_of_nonneg_left hBR (by positivity))
      _ ≤ A * R ^ p := by
        dsimp [A]
        nlinarith only [Real.rpow_nonneg hR p]
  apply (Real.rpow_le_rpow_iff hX (mul_nonneg hc.le hR) hp0).1
  rw [Real.mul_rpow hc.le hR, hcp, div_mul_eq_mul_div, le_div_iff₀ (by positivity : 0 < k / 2)]
  simpa only [mul_comm (X ^ p)] using htotal

/-- Coercivity persists when the gradient of a lift is subtracted from the test gradient. -/
private theorem shifted_coercivity (p ν Λ : ℝ) (hp : 2 < p) (hν : 0 < ν) (hνΛ : ν < Λ) :
    ∃ D K : ℝ, 0 ≤ D ∧ 0 ≤ K ∧
      ∀ {n : ℕ} (hpn : p < n) (Ω : TopologicalSpace.Opens (Fin n → ℝ))
        (a : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)),
        IsCaratheodory Ω a → SatisfiesGrowth Ω p hp hpn ν Λ hν hνΛ a →
        ∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)), ∀ z y : Fin n → ℝ,
          ν / 4 * len z ^ p - D - K * len y ^ p ≤ dot (a x z) (z - y) := by
  have hpq : p.HolderConjugate (p / (p - 1)) :=
    Real.HolderConjugate.conjExponent (by linarith)
  have hΛ : 0 < Λ := hν.trans hνΛ
  obtain ⟨C₀, hC₀, hcoerc⟩ := lem_coercive.lower_bound p hp ν Λ hν hνΛ
  obtain ⟨M, hM, hYoung⟩ := young_mul_le_with_constant hpq.symm (ε := ν / 4) (by positivity)
  refine ⟨C₀ + Λ, Λ + M * Λ ^ p, by positivity, by positivity, ?_⟩
  intro n hpn Ω a ha hg
  filter_upwards [hcoerc hpn Ω a ha hg, hg] with x hx hgx z y
  have hy := len_nonneg y
  have hz := len_nonneg z
  have hy' : len y ≤ 1 + len y ^ p := by
    rcases le_or_gt (len y) 1 with h | h
    · linarith [Real.rpow_nonneg hy p]
    · have hpow := Real.rpow_le_rpow_of_exponent_le h.le (show 1 ≤ p by linarith)
      rw [Real.rpow_one] at hpow
      linarith
  have he : (len z ^ (p - 1)) ^ (p / (p - 1)) = len z ^ p := by
    rw [← Real.rpow_mul hz]
    congr 1
    field_simp [show p - 1 ≠ 0 by linarith]
  have hm := hYoung (len z ^ (p - 1)) (Λ * len y)
    (Real.rpow_nonneg hz _) (mul_nonneg hΛ.le hy)
  rw [he, Real.mul_rpow hΛ.le hy] at hm
  have hd := (dot_le (a x z) y).trans
    (mul_le_mul_of_nonneg_right (hgx z z y).1 hy)
  rw [← dot_sub_right]
  linarith only [hx z, hd, hm, mul_le_mul_of_nonneg_left hy' hΛ.le]

private theorem norm_le_of_poincare {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    {p C : ℝ} [Fact (1 ≤ p)] (hC : 0 ≤ C) (w : SobolevSpace Ω p)
    (hw : eLpNorm (⇑w.value) (ENNReal.ofReal p) (volume.restrict (Ω : Set (Fin n → ℝ))) ≤
      ENNReal.ofReal C * eLpNorm (⇑w.grad) (ENNReal.ofReal p)
        (volume.restrict (Ω : Set (Fin n → ℝ)))) :
    ‖w‖ ≤ (C + 1) * ‖w.grad‖ := by
  have h := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top w.grad)) hw
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC, ← Lp.norm_def, ← Lp.norm_def] at h
  linarith only [sobolev_norm_le_add w, h]

private theorem integrable_energy_flux {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ))) {p ν Λ : ℝ} [Fact (1 ≤ p)]
    {hp : 2 < p} {hpn : p < n} {hν : 0 < ν} {hνΛ : ν < Λ}
    {a : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)} (ha : IsCaratheodory Ω a)
    (hg : SatisfiesGrowth Ω p hp hpn ν Λ hν hνΛ a) (U w : SobolevSpace Ω p) :
    Integrable (fun x => dot (a x (WithLp.ofLp (U.grad x))) (WithLp.ofLp (w.grad x)))
      (volume.restrict (Ω : Set (Fin n → ℝ))) := by
  let μ : Measure (Fin n → ℝ) := volume.restrict (Ω : Set (Fin n → ℝ))
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.2 hΩb.measure_lt_top.ne
  have hp1 : 1 < p := by linarith
  have : (ENNReal.ofReal (p / (p - 1))).HolderConjugate (ENNReal.ofReal p) :=
    (Real.HolderConjugate.conjExponent hp1).symm.ennrealOfReal
  change Integrable _ μ
  have hflux := memLp_flux (μ := μ) hp1 ha.1 ha.2 (memLp_const (1 : ℝ))
    (hg.mono fun _ hx z => (hx z z z).1) (Lp.memLp U.grad)
  have hmeas (v : SobolevSpace Ω p) : AEStronglyMeasurable
      (fun x => WithLp.ofLp (v.grad x)) μ :=
    (PiLp.continuous_ofLp 2 _).comp_aestronglyMeasurable (Lp.aestronglyMeasurable v.grad)
  refine (hflux.norm.integrable_mul (Lp.memLp w.grad).norm).mono'
    (continuous_dot.comp_aestronglyMeasurable
      ((aestronglyMeasurable_caratheodory_comp ha (hmeas U)).prodMk (hmeas w))) ?_
  filter_upwards with x
  rw [Pi.mul_apply, Real.norm_eq_abs, norm_ofLp_eq_len (w.grad x),
    norm_ofLp_eq_len (WithLp.toLp 2 (a x (WithLp.ofLp (U.grad x)))), WithLp.ofLp_toLp]
  exact abs_dot_le _ _

/-- The integral lower bound for testing an equation by the difference with a lift. -/
private theorem test_energy {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ))) {p ν Λ D K C : ℝ} [Fact (1 ≤ p)]
    {hp : 2 < p} {hpn : p < n} {hν : 0 < ν} {hνΛ : ν < Λ}
    {a : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)} (ha : IsCaratheodory Ω a)
    (hg : SatisfiesGrowth Ω p hp hpn ν Λ hν hνΛ a) (hC : 0 ≤ C)
    (hshift : ∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)), ∀ z y : Fin n → ℝ,
      ν / 4 * len z ^ p - D - K * len y ^ p ≤ dot (a x z) (z - y))
    {P : Problem} (F : ↥(P.testSubmodule Ω p) →L[ℝ] ℝ)
    (U G : SobolevSpace Ω p) (w : ↥(P.testSubmodule Ω p))
    (hw : (w : SobolevSpace Ω p) = U - G)
    (hwP : ‖(w : SobolevSpace Ω p)‖ ≤ (C + 1) * ‖(w : SobolevSpace Ω p).grad‖)
    (hEq : (∫ x in (Ω : Set (Fin n → ℝ)), dot (a x (WithLp.ofLp (U.grad x)))
      (WithLp.ofLp ((w : SobolevSpace Ω p).grad x))) = F w) :
    ν / 4 * ‖U.grad‖ ^ p ≤ D * (volume (Ω : Set (Fin n → ℝ))).toReal +
      K * ‖G.grad‖ ^ p + (C + 1) * ‖F‖ * (‖U.grad‖ + ‖G.grad‖) := by
  let μ : Measure (Fin n → ℝ) := volume.restrict (Ω : Set (Fin n → ℝ))
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.2 hΩb.measure_lt_top.ne
  change (∫ x, _ ∂μ) = _ at hEq
  have hwgrad : (w : SobolevSpace Ω p).grad = U.grad - G.grad := by rw [hw]; rfl
  have hInt := integrable_energy_flux hΩb ha hg U w
  have hconst : Integrable (fun _ : Fin n → ℝ => D) μ := integrable_const _
  have hIntU := (integrable_norm_rpow U.grad).const_mul (ν / 4)
  have hIntG := (integrable_norm_rpow G.grad).const_mul K
  have hlow : ν / 4 * ‖U.grad‖ ^ p - D * (μ Set.univ).toReal - K * ‖G.grad‖ ^ p ≤ F w := by
    have hi := integral_mono_ae ((hIntU.sub hconst).sub hIntG) hInt (by
      rw [hwgrad]
      filter_upwards [hshift, Lp.coeFn_sub U.grad G.grad] with x hx hd
      rw [hd]
      simp only [Pi.sub_apply, WithLp.ofLp_sub, norm_ofLp_eq_len]
      exact hx _ _)
    rw [integral_sub' (hIntU.sub hconst) hIntG, integral_sub' hIntU hconst,
      integral_const_mul, integral_const_mul, integral_Lp_norm_rpow, integral_Lp_norm_rpow,
      integral_const, Measure.real, smul_eq_mul, mul_comm ((μ Set.univ).toReal), hEq] at hi
    exact hi
  let iN : NormedAddCommGroup ↥(P.testSubmodule Ω p) := inferInstance
  let iS : NormedSpace ℝ ↥(P.testSubmodule Ω p) := inferInstance
  have hF : F w ≤ ‖F‖ * ((C + 1) * (‖U.grad‖ + ‖G.grad‖)) := by
    have hOp : ‖F w‖ ≤ ‖F‖ * ‖w‖ := @ContinuousLinearMap.le_opNorm ℝ ℝ ↥(P.testSubmodule Ω p) ℝ
      iN.toSeminormedAddCommGroup _ _ _ iS _ (RingHom.id ℝ) _ F w
    refine (Real.le_norm_self _).trans (hOp.trans ?_)
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg F)
    change ‖(w : SobolevSpace Ω p)‖ ≤ _
    refine hwP.trans (mul_le_mul_of_nonneg_left ?_ (by linarith))
    rw [hwgrad]
    exact norm_sub_le _ _
  rw [Measure.restrict_apply_univ] at hlow
  linarith only [hlow, hF]

private theorem load_norm_nonneg {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    {p : ℝ} [Fact (1 ≤ p)] (S : Submodule ℝ (SobolevSpace Ω p)) (F : ↥S →L[ℝ] ℝ) :
    0 ≤ ‖F‖ :=
  @ContinuousLinearMap.opNorm_nonneg ℝ ℝ ↥S ℝ _ _ _ _ (Submodule.normedSpace S) _
    (RingHom.id ℝ) F

/-- `energylem#energy-bound`.
One constant depending only on the domain, exponent and growth constants bounds the energy
gradient of a Dirichlet solution and of a zero-mean Neumann solution. -/
theorem energylem.energy_bound {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩc : IsConnected (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ))) (p : ℝ) [Fact (1 ≤ p)]
    (hp : 2 < p) (hpn : p < (n : ℝ)) (ν Λ : ℝ) (hν : 0 < ν) (hνΛ : ν < Λ) :
    ∃ c : ℝ, 0 < c ∧
      ∀ (a : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)),
        IsCaratheodory Ω a → SatisfiesGrowth Ω p hp hpn ν Λ hν hνΛ a →
        (∀ (F : ↥(Problem.dirichlet.testSubmodule Ω p) →L[ℝ] ℝ)
          (g : TraceSpace Ω hΩb hΩL p) (U : SobolevSpace Ω p),
          Submodule.Quotient.mk U = g →
          (∀ φ : ↥(Problem.dirichlet.testSubmodule Ω p),
            (∫ x in (Ω : Set (Fin n → ℝ)), dot (a x (WithLp.ofLp (U.grad x)))
              (WithLp.ofLp ((φ : SobolevSpace Ω p).grad x))) = F φ) →
          ‖U.grad‖ ≤ c * (1 + ‖F‖ ^ (1 / (p - 1)) + ‖g‖)) ∧
        (∀ (F : ↥(Problem.neumann.testSubmodule Ω p) →L[ℝ] ℝ),
          F ⟨oneSobolev Ω hΩb p, Submodule.mem_top⟩ = 0 →
          ∀ U : SobolevSpace Ω p, (∫ x in (Ω : Set (Fin n → ℝ)), U.value x) = 0 →
          (∀ φ : ↥(Problem.neumann.testSubmodule Ω p),
            (∫ x in (Ω : Set (Fin n → ℝ)), dot (a x (WithLp.ofLp (U.grad x)))
              (WithLp.ofLp ((φ : SobolevSpace Ω p).grad x))) = F φ) →
          ‖U.grad‖ ≤ c * (1 + ‖F‖ ^ (1 / (p - 1)))) := by
  obtain ⟨C, hC, hP⟩ := eq_poincare Ω hΩb hΩc hΩL p
  obtain ⟨hPdir, hPneu⟩ := hP p hp hpn le_rfl
  obtain ⟨D, K, hD, hK, hshift⟩ := shifted_coercivity p ν Λ hp hν hνΛ
  let volumeΩ : ℝ := (volume (Ω : Set (Fin n → ℝ))).toReal
  have hvolumeΩ : 0 ≤ volumeΩ := ENNReal.toReal_nonneg
  have hp1 : 1 < p := one_lt_two.trans hp
  have hν4 : 0 < ν / 4 := div_pos hν (by norm_num)
  have hC₀ : 0 ≤ C := zero_le_one.trans hC
  have hScalar := @bound_of_energy p (ν / 4) (D * volumeΩ) K (C + 1) hp1 hν4
    (mul_nonneg hD hvolumeΩ) hK (add_nonneg hC₀ zero_le_one)
  obtain ⟨c, hc, hbound⟩ := hScalar
  refine ⟨c, hc, fun a ha hg => ?_⟩
  have hshift := hshift hpn Ω a ha hg
  refine ⟨?_, ?_⟩
  · intro F g U hTr hEq
    have hn : 2 ≤ n := by exact_mod_cast (hp.trans hpn).le
    obtain ⟨G, hG, hGn⟩ := exists_lift_le_two hn Ω hΩb hΩL p hp1 g
    have hw : U - G ∈ zeroTraceSubspace Ω p :=
      (Submodule.Quotient.eq (zeroTraceSubspace Ω p) (x := U) (y := G)).1 (hTr.trans hG.symm)
    let w : ↥(Problem.dirichlet.testSubmodule Ω p) := ⟨U - G, hw⟩
    have h := test_energy hΩb ha hg hC₀ hshift F U G w rfl
      (norm_le_of_poincare hC₀ _ (hPdir _ hw)) (hEq w)
    have hGgrad : ‖G.grad‖ ≤ ‖G‖ := WithLp.norm_snd_le _ G.1
    refine hbound (norm_nonneg U.grad) (norm_nonneg G.grad) ?_ (norm_nonneg g)
      (hGgrad.trans hGn) h
    exact load_norm_nonneg (Problem.dirichlet.testSubmodule Ω p) F
  · intro F _ U hmean hEq
    let w : ↥(Problem.neumann.testSubmodule Ω p) := ⟨U, Submodule.mem_top⟩
    have hzero : (0 : SobolevSpace Ω p).grad = 0 := rfl
    have h := test_energy hΩb ha hg hC₀ hshift F U 0 w (sub_zero U).symm
      (norm_le_of_poincare hC₀ U (hPneu U hmean)) (hEq w)
    have hGgrad : ‖(0 : SobolevSpace Ω p).grad‖ ≤ 2 * (0 : ℝ) := by
      rw [hzero, norm_zero, mul_zero]
    have hb := hbound (t := 0) (norm_nonneg U.grad) (norm_nonneg (0 : SobolevSpace Ω p).grad)
      (load_norm_nonneg (Problem.neumann.testSubmodule Ω p) F) le_rfl hGgrad h
    simpa only [add_zero] using hb

end PLaplace.Paper

end
