/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Paper.Excess.Sosilem.BallDomain
public import LeanPool.SolaUnique.Frozen.Basic.Trunc
import LeanPool.SolaUnique.Paper.Prelim.Qc
import LeanPool.SolaUnique.Library.Common.Potential.LocalIntegrability
import LeanPool.SolaUnique.Library.Common.Sobolev.CapacityBasics
import LeanPool.SolaUnique.Library.Common.Sobolev.EnergySolutions
import LeanPool.SolaUnique.Library.Common.Sobolev.SobolevGraph
import LeanPool.SolaUnique.Library.Sobolev.BallEmbedding.ZeroCritical
import LeanPool.SolaUnique.Library.Sobolev.ScalarChain.ZeroTrace
import Mathlib.MeasureTheory.Function.LpSeminorm.ChebyshevMarkov
import Mathlib.MeasureTheory.VectorMeasure.Variation.SignedMeasure

/-! # Sosilem: Step3 -/

public section

open MeasureTheory Filter Topology TopologicalSpace

namespace PLaplace.Paper

private theorem level_bound {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f : X → ℝ} {q t : ℝ} (hq : 0 < q) (ht : 0 < t) (hf : MemLp f (ENNReal.ofReal q) μ) :
    μ {x | t ≤ |f x|} ≤ ENNReal.ofReal ((lpNorm f (ENNReal.ofReal q) μ / t) ^ q) := by
  have h := meas_ge_le_mul_pow_eLpNorm_eNorm (f := f) μ
    (ENNReal.ofReal_pos.2 hq).ne' ENNReal.ofReal_ne_top
    (ε := ENNReal.ofReal t) (ENNReal.ofReal_pos.2 ht).ne' (fun h => (ENNReal.ofReal_ne_top h).elim)
  have heq : {x | ENNReal.ofReal t ≤ ‖f x‖ₑ} = {x | t ≤ |f x|} := by
    ext x
    simp only [Set.mem_ofPred_eq, ← ofReal_norm, Real.norm_eq_abs,
      ENNReal.ofReal_le_ofReal_iff (abs_nonneg _)]
  rw [heq, ENNReal.toReal_ofReal hq.le, ← ENNReal.ofReal_inv_of_pos ht, ← ofReal_lpNorm hf] at h
  calc
    _ ≤ ENNReal.ofReal t⁻¹ ^ q * ENNReal.ofReal (lpNorm f (ENNReal.ofReal q) μ) ^ q := h
    _ = _ := by
      rw [mul_comm (ENNReal.ofReal t⁻¹ ^ q),
        ENNReal.ofReal_rpow_of_nonneg (inv_nonneg.mpr ht.le) hq.le,
        ENNReal.ofReal_rpow_of_nonneg (lpNorm_nonneg (f := f)) hq.le,
        ← ENNReal.ofReal_mul (Real.rpow_nonneg lpNorm_nonneg _),
        ← Real.mul_rpow lpNorm_nonneg (inv_nonneg.mpr ht.le), ← div_eq_mul_inv]

private theorem absorb_power {a L ν d : ℝ} (ha : 0 < a) (hν : 0 < ν)
    (hd : 0 ≤ d) (hL : 0 ≤ L) (h : ν * d ^ (a + 1) ≤ L * d) :
    d ≤ (L / ν) ^ (1 / a) := by
  rcases hd.eq_or_lt with hz | hd'
  · rw [← hz]
    positivity
  have hh : d ^ a ≤ L / ν := by
    rw [le_div_iff₀ hν]
    apply le_of_mul_le_mul_right _ hd'
    rw [mul_comm _ ν, mul_assoc, ← Real.rpow_add_one hd'.ne']
    exact h
  have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hd _) hh (by positivity : 0 ≤ 1 / a)
  rwa [← Real.rpow_mul hd, mul_one_div_cancel ha.ne', Real.rpow_one] at hpow

private theorem truncated_level_power {p q M ν t C : ℝ}
    (hp : 0 < p) (hν : 0 < ν) (ht : 0 < t) (hM : 0 ≤ M) (hC : 0 ≤ C) :
    ((C * (t * M / ν) ^ (1 / p)) / t) ^ q =
      C ^ q * (M / (ν * t ^ (p - 1))) ^ (q / p) := by
  have h₁ : (t * M / ν) ^ (1 / p) / t = (M / (ν * t ^ (p - 1))) ^ (1 / p) := by
    rw [show t * M / ν = t * (M / ν) by ring, Real.mul_rpow ht.le (div_nonneg hM hν.le),
      Real.div_rpow hM (by positivity : 0 ≤ ν * t ^ (p - 1)),
      Real.mul_rpow hν.le (Real.rpow_nonneg ht.le _), ← Real.rpow_mul ht.le,
      Real.div_rpow hM hν.le]
    have he : t ^ (1 / p) * t ^ ((p - 1) * (1 / p)) = t := by
      rw [← Real.rpow_add ht, show 1 / p + (p - 1) * (1 / p) = 1 by field_simp; ring, Real.rpow_one]
    apply (div_eq_iff ht.ne').2
    nth_rw 3 [← he]
    field_simp [Real.rpow_pos_of_pos ht _ |>.ne']
  rw [mul_div_assoc, h₁, Real.mul_rpow hC (Real.rpow_nonneg (by positivity) _),
    ← Real.rpow_mul (by positivity), one_div_mul_eq_div]

section Ball

variable {n : ℕ} {B : Opens (Fin n → ℝ)} {p : ℝ} [Fact (1 ≤ p)]

local notation "W" => SobolevSpace B p
local notation "V" => (zeroTraceSubspace B p : Type _)
local notation "mB" => volume.restrict (B : Set (Fin n → ℝ))

private theorem exists_bounded_quasi_rep (hp : 2 < p) (hpn : p < n)
    (hB : Bornology.IsBounded (B : Set (Fin n → ℝ)))
    (hBL : IsLipschitzDomain (B : Set (Fin n → ℝ))) (w : W) {t : ℝ} (ht : 0 < t)
    (hw : ∀ᵐ x ∂mB, |w.value x| ≤ t) :
    ∃ f : (Fin n → ℝ) → ℝ, IsQuasiRepOn p .dirichlet B hB hBL w f ∧ ∀ x, |f x| ≤ t := by
  obtain ⟨f, hf, he, hu⟩ := (lem_qc (n := n) p hp hpn).2.2.1 B (⇑w.value)
    (fun x i => w.grad x i) (memSobolevLoc_of_sobolevSpace _ w)
  let g x := trunc t ht (f x)
  have hg : IsQuasiContinuousOn p (B : Set (Fin n → ℝ)) g := by
    intro ε hε
    obtain ⟨O, hO, hCap, hc⟩ := hf ε hε
    exact ⟨O, hO, hCap, (T4_lipschitzWith_trunc t ht).continuous.comp_continuousOn hc⟩
  have hge : g =ᵐ[mB] w.value := by
    filter_upwards [he, hw] with x hex hbx
    have h := abs_le.mp hbx
    change max (-t) (min (f x) t) = w.value x
    rw [hex, min_eq_left h.2, max_eq_right h.1]
  refine ⟨g, ⟨hg, hge, ?_⟩, fun x => abs_trunc_le_height t ht _⟩
  intro U F hU hF
  have hFqc : IsQuasiContinuousOn p (B : Set (Fin n → ℝ)) F := fun ε hε => by
    obtain ⟨O, hO, hCap, hc⟩ := hF.1 ε hε
    exact ⟨O, hO, hCap, hc.mono (Set.sdiff_subset_sdiff_left (Set.subset_univ _))⟩
  have hFe : F =ᵐ[mB] w.value := by
    have he : F =ᵐ[volume] U.value := hF.2
    have he' : F =ᵐ[mB] U.value := ae_mono Measure.restrict_le_self he
    exact he'.trans hU
  have hfg := hu g hg hge
  have hfF := hu F hFqc hFe
  exact isPolar_mono (by
    rintro x ⟨hx, hne⟩
    by_cases h : f x = g x
    · exact Or.inr ⟨hx, fun h' => hne (h.symm.trans h')⟩
    · exact Or.inl ⟨hx, h⟩) (isPolar_union (by linarith) hfg hfF)

private theorem load_stability {ν : ℝ} (hν : 0 < ν) (hp : 2 < p)
    {b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    (hmono : ∀ᵐ x ∂mB, ∀ ξ η : Fin n → ℝ,
      ν * len (ξ - η) ^ p ≤ dot (b x ξ - b x η) (ξ - η))
    (F : (Fin n → ℝ) → (Fin n → ℝ)) (hF : MemLp F (ENNReal.ofReal (p / (p - 1))) mB)
    (LF L : V →L[ℝ] ℝ)
    (hLF : ∀ φ : V, ∫ x, dot (F x) (WithLp.ofLp ((φ : W).grad x)) ∂mB = LF φ)
    (u v : V)
    (hu : ∀ φ : V,
        let f := fun x => dot (b x (WithLp.ofLp ((u : W).grad x)))
          (WithLp.ofLp ((φ : W).grad x))
        Integrable f mB ∧ ∫ x, f x ∂mB = (L - LF) φ)
    (hv : ∀ φ : V,
        let f := fun x => dot (b x (WithLp.ofLp ((v : W).grad x)))
          (WithLp.ofLp ((φ : W).grad x))
        Integrable f mB ∧ ∫ x, f x ∂mB = L φ) :
    ‖((u - v : V) : W).grad‖ ≤
      ((∫ x, len (F x) ^ (p / (p - 1)) ∂mB) ^ (1 / (p / (p - 1))) / ν) ^ (1 / (p - 1)) := by
  let d : V := u - v
  let H := ((d : W).grad)
  have hp₁ : 1 < p := one_lt_two.trans hp
  have hh : (p / (p - 1)).HolderConjugate p := (Real.HolderConjugate.conjExponent hp₁).symm
  have : (ENNReal.ofReal (p / (p - 1))).HolderConjugate (ENNReal.ofReal p) := hh.ennrealOfReal
  obtain ⟨hi, hI⟩ := integral_fluxDefect_eq_dual_sub b L (L - LF) v u hv hu
  have hlo : ν * ‖H‖ ^ p ≤ (L - LF - L) d := by
    rw [← hI, ← integral_Lp_norm_rpow, ← integral_const_mul]
    refine integral_mono_ae ((integrable_norm_rpow _).const_mul ν) hi ?_
    have hgrad : ⇑H =ᵐ[mB] fun x => (u : W).grad x - (v : W).grad x := Lp.coeFn_sub _ _
    filter_upwards [hgrad, hmono] with x hx hm
    rw [norm_ofLp_eq_len, hx, WithLp.ofLp_sub]
    exact hm _ _
  have hFm : MemLp (fun x => len (F x)) (ENNReal.ofReal (p / (p - 1))) mB := memLp_len hF
  have hHm : MemLp (fun x => ‖H x‖) (ENNReal.ofReal p) mB := (Lp.memLp H).norm
  have hprod := hFm.integrable_mul hHm
  have hdot : |∫ x, dot (F x) (WithLp.ofLp (H x)) ∂mB| ≤ ∫ x, len (F x) * ‖H x‖ ∂mB := by
    rw [← Real.norm_eq_abs]
    exact norm_integral_le_of_norm_le hprod (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, norm_ofLp_eq_len]
      exact abs_dot_le _ _)
  have hHolder := integral_mul_le_Lp_mul_Lq_of_nonneg hh
    (Eventually.of_forall fun x => len_nonneg (F x))
    (Eventually.of_forall fun x => norm_nonneg (H x)) hFm hHm
  have hH : (∫ x, ‖H x‖ ^ p ∂mB) ^ (1 / p) = ‖H‖ := by
    rw [integral_Lp_norm_rpow, ← Real.rpow_mul (norm_nonneg _),
      mul_one_div_cancel (zero_lt_one.trans hp₁).ne', Real.rpow_one]
  rw [hH] at hHolder
  have hF₀ : 0 ≤ (∫ x, len (F x) ^ (p / (p - 1)) ∂mB) ^ (1 / (p / (p - 1))) :=
    Real.rpow_nonneg (integral_nonneg fun _ => Real.rpow_nonneg (len_nonneg _) _) _
  have h := hlo.trans ((show (L - LF - L) d ≤ |LF d| from by
    rw [sub_apply, sub_apply,
      show L d - LF d - L d = -LF d by ring]
    exact neg_le_abs _) : _ ≤ _)
  rw [← hLF d] at h
  have hpow := absorb_power (a := p - 1) (by linarith) hν (norm_nonneg H) hF₀
  rw [sub_add_cancel] at hpow
  exact hpow (h.trans (hdot.trans hHolder))

private theorem truncated_stability {ν : ℝ} (hν : 0 < ν) (hp : 0 < p)
    {b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    (hmono : ∀ᵐ x ∂mB, ∀ ξ η : Fin n → ℝ,
      ν * len (ξ - η) ^ p ≤ dot (b x ξ - b x η) (ξ - η))
    (L₁ L₂ : V →L[ℝ] ℝ) (u v : V)
    (hu : ∀ φ : V,
        let f := fun x => dot (b x (WithLp.ofLp ((u : W).grad x)))
          (WithLp.ofLp ((φ : W).grad x))
        Integrable f mB ∧ ∫ x, f x ∂mB = L₁ φ)
    (hv : ∀ φ : V,
        let f := fun x => dot (b x (WithLp.ofLp ((v : W).grad x)))
          (WithLp.ofLp ((φ : W).grad x))
        Integrable f mB ∧ ∫ x, f x ∂mB = L₂ φ)
    {t M : ℝ} (ht : 0 < t)
    (hL : ∀ z : V, (∀ᵐ x ∂mB, |(z : W).value x| ≤ t) → (L₁ - L₂) z ≤ t * M) :
    ∃ z : V, IsTruncationOf t ht ((u - v : V) : W) z ∧ ‖(z : W).grad‖ ≤ (t * M / ν) ^ (1 / p) := by
  let d : V := u - v
  obtain ⟨z, hz, _⟩ := exists_truncation t ht (d : W)
  let z₀ : V := ⟨z, truncW_mem_zero t ht d.property hz⟩
  obtain ⟨hi, he⟩ := hu z₀
  obtain ⟨hi', he'⟩ := hv z₀
  have h0 : ν * ‖z.grad‖ ^ p ≤ (L₁ - L₂) z₀ := by
    rw [sub_apply, ← he, ← he', ← integral_sub hi hi',
      ← integral_Lp_norm_rpow, ← integral_const_mul]
    refine integral_mono_ae ((integrable_norm_rpow _).const_mul ν) (hi.sub hi') ?_
    have hd : ⇑(d : W).grad =ᵐ[mB] fun x => (u : W).grad x - (v : W).grad x := Lp.coeFn_sub _ _
    filter_upwards [hmono, hz.2, hd] with x hm hzg hdx
    change ν * ‖z.grad x‖ ^ p ≤
      dot (b x (WithLp.ofLp ((u : W).grad x))) (WithLp.ofLp (z.grad x)) -
      dot (b x (WithLp.ofLp ((v : W).grad x))) (WithLp.ofLp (z.grad x))
    rw [hzg]
    split_ifs with h
    · rw [← dot_sub_left, norm_ofLp_eq_len, hdx, WithLp.ofLp_sub]
      exact hm _ _
    · simp [Real.zero_rpow hp.ne', dot]
  have hval : ∀ᵐ x ∂mB, |(z₀ : W).value x| ≤ t := hz.1.mono fun _ hx =>
    hx ▸ abs_trunc_le_height t ht _
  have hpow : ‖z.grad‖ ^ p ≤ t * M / ν :=
    (le_div_iff₀ hν).mpr (by rw [mul_comm]; exact h0.trans (hL z₀ hval))
  have hg := Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg z.grad) _) hpow
    (by positivity : 0 ≤ 1 / p)
  rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp.ne', Real.rpow_one] at hg
  exact ⟨z₀, hz, hg⟩

private theorem truncated_level_estimate {ν : ℝ} (hν : 0 < ν) (hp : 0 < p)
    {b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    (hmono : ∀ᵐ x ∂mB, ∀ ξ η : Fin n → ℝ,
      ν * len (ξ - η) ^ p ≤ dot (b x ξ - b x η) (ξ - η))
    {C q : ℝ} (hC : 0 ≤ C) (hq : 0 < q)
    (hS : ∀ z : V, MemLp (z : W).value (ENNReal.ofReal q) mB ∧
      eLpNorm (z : W).value (ENNReal.ofReal q) mB ≤
        ENNReal.ofReal C * eLpNorm (z : W).grad (ENNReal.ofReal p) mB)
    (L₁ L₂ : V →L[ℝ] ℝ) (u v : V)
    (hu : ∀ φ : V,
        let f := fun x => dot (b x (WithLp.ofLp ((u : W).grad x)))
          (WithLp.ofLp ((φ : W).grad x))
        Integrable f mB ∧ ∫ x, f x ∂mB = L₁ φ)
    (hv : ∀ φ : V,
        let f := fun x => dot (b x (WithLp.ofLp ((v : W).grad x)))
          (WithLp.ofLp ((φ : W).grad x))
        Integrable f mB ∧ ∫ x, f x ∂mB = L₂ φ)
    {t M : ℝ} (ht : 0 < t) (hM : 0 ≤ M)
    (hL : ∀ z : V, (∀ᵐ x ∂mB, |(z : W).value x| ≤ t) → (L₁ - L₂) z ≤ t * M) :
    let D := fun x => (u : W).value x - (v : W).value x
    let T := fun x => trunc t ht (D x)
    MemLp T (ENNReal.ofReal q) mB ∧
    mB {x | t ≤ |D x|} ≤ ENNReal.ofReal ((lpNorm T (ENNReal.ofReal q) mB / t) ^ q) ∧
    ((lpNorm T (ENNReal.ofReal q) mB / t) ^ q) ≤
      C ^ q * (M / (ν * t ^ (p - 1))) ^ (q / p) := by
  dsimp only
  obtain ⟨z, hz, hzg⟩ := truncated_stability hν hp hmono L₁ L₂ u v hu hv ht hL
  let D := fun x => (u : W).value x - (v : W).value x
  let T := fun x => trunc t ht (D x)
  have he : ⇑(z : W).value =ᵐ[mB] T := by
    have hd : ⇑(((u - v : V) : W).value) =ᵐ[mB] D := Lp.coeFn_sub _ _
    exact hz.1.trans (hd.mono fun _ hx => congrArg (trunc t ht) hx)
  obtain ⟨hm, hn⟩ := hS z
  have hmT := hm.ae_eq he
  refine ⟨hmT, ?_, ?_⟩
  · apply le_trans _ (level_bound hq ht hmT)
    exact measure_mono fun x hx => by
      change t ≤ |T x|
      have hx' : t ≤ |D x| := hx
      rcases le_abs.mp hx' with hp' | hn
      · change t ≤ |max (-t) (min (D x) t)|
        rw [min_eq_right hp', max_eq_right (by linarith), abs_of_pos ht]
      · change t ≤ |max (-t) (min (D x) t)|
        have hn' : D x ≤ -t := by linarith
        rw [max_eq_left ((min_le_left _ _).trans hn'), abs_neg, abs_of_pos ht]
  · have hnT : lpNorm T (ENNReal.ofReal q) mB ≤ C * (t * M / ν) ^ (1 / p) := by
      have hN : 0 ≤ C * (t * M / ν) ^ (1 / p) := mul_nonneg hC
        (Real.rpow_nonneg (div_nonneg (mul_nonneg ht.le hM) hν.le) _)
      apply (ENNReal.ofReal_le_ofReal_iff hN).mp
      rw [ofReal_lpNorm hmT, ← eLpNorm_congr_ae he, ENNReal.ofReal_mul hC]
      rw [← Lp.eNorm_def, ← ofReal_norm] at hn
      exact hn.trans (mul_le_mul_right (ENNReal.ofReal_le_ofReal hzg) _)
    change (lpNorm T (ENNReal.ofReal q) mB / t) ^ q ≤ _
    rw [← truncated_level_power hp hν ht hM hC]
    exact Real.rpow_le_rpow (div_nonneg lpNorm_nonneg ht.le) (div_le_div_of_nonneg_right hnT
        ht.le) hq.le

end Ball

private theorem measure_pairing_bound {n : ℕ} (p : ℝ) [Fact (1 ≤ p)]
    (hp : 2 < p) (hpn : p < n) (ν Λ : ℝ) (x₀ : Fin n → ℝ) (r : ℝ) (hr : 0 < r)
    (b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (hb : SatisfiesCenteredStructure (euclidBall x₀ r) p hp hpn ν Λ b)
    (hBL : IsLipschitzDomain (euclidBall x₀ r : Set (Fin n → ℝ)))
    (κ : SignedMeasure (euclidBall x₀ r)) (hκ : IsBallEnergyMeasure x₀ r hr p κ)
    (L : ↥(zeroTraceSubspace (euclidBall x₀ r) p) →L[ℝ] ℝ)
    (hL : IsEnergyPairing .dirichlet (euclidBall x₀ r)
      (Metric.isBounded_ball.subset (euclidBall_subset_ball x₀ r)) hBL p κ L)
    (z : zeroTraceSubspace (euclidBall x₀ r) p) {t : ℝ} (ht : 0 < t)
    (hz : ∀ᵐ x ∂volume.restrict (euclidBall x₀ r : Set (Fin n → ℝ)),
      |(z : SobolevSpace (euclidBall x₀ r) p).value x| ≤ t) :
    L z ≤ t * κ.totalVariation.real Set.univ := by
  let B := euclidBall x₀ r
  let hB := Metric.isBounded_ball.subset (euclidBall_subset_ball x₀ r)
  obtain ⟨f, hf, hbnd⟩ := exists_bounded_quasi_rep hp hpn hB hBL (z : SobolevSpace B p) ht hz
  have hm := memLp_top_of_bound (Lp.aestronglyMeasurable (z : SobolevSpace B p).value)
    t (by simpa only [Real.norm_eq_abs] using hz)
  obtain ⟨_, hpair⟩ := (sosilem.ball_domain x₀ r hr p hp hpn ν Λ b hb).2.2
  obtain ⟨_, heq⟩ := (hpair κ hκ).2 L hL z hm f hf
  change L z = ∫ᵛ x, f ((x : B) : Fin n → ℝ) ∂<•κ at heq
  let : IsFiniteMeasure κ.variation := SignedMeasure.totalVariation_eq_variation κ ▸ inferInstance
  have h := VectorMeasure.norm_integral_le_of_norm_le_const
    (μ := κ) (B := (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).flip)
    (show ∀ᵐ x ∂κ.variation, ‖f ((x : B) : Fin n → ℝ)‖ ≤ t from
      Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hbnd x)
  rw [ContinuousLinearMap.opNorm_flip, ContinuousLinearMap.opNorm_lsmul,
    mul_one, ← SignedMeasure.totalVariation_eq_variation, ← heq, Real.norm_eq_abs] at h
  exact (le_abs_self _).trans h

private theorem sink_pairing_bound {n : ℕ} (p : ℝ) [Fact (1 ≤ p)]
    (hp : 2 < p) (hpn : p < n) (ν Λ : ℝ) (x₀ : Fin n → ℝ) (r : ℝ) (hr : 0 < r)
    (b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (hb : SatisfiesCenteredStructure (euclidBall x₀ r) p hp hpn ν Λ b)
    (hBL : IsLipschitzDomain (euclidBall x₀ r : Set (Fin n → ℝ)))
    (ϖm : Measure (euclidBall x₀ r)) [IsFiniteMeasure ϖm] (E : Set (euclidBall x₀ r))
    (hκ : IsBallEnergyMeasure x₀ r hr p (ϖm.restrict E).toSignedMeasure)
    (L : ↥(zeroTraceSubspace (euclidBall x₀ r) p) →L[ℝ] ℝ)
    (hL : IsEnergyPairing .dirichlet (euclidBall x₀ r)
      (Metric.isBounded_ball.subset (euclidBall_subset_ball x₀ r)) hBL p (ϖm.restrict
          E).toSignedMeasure L)
    (z : zeroTraceSubspace (euclidBall x₀ r) p) {t : ℝ} (ht : 0 < t)
    (hz : ∀ᵐ x ∂volume.restrict (euclidBall x₀ r : Set (Fin n → ℝ)),
      |(z : SobolevSpace (euclidBall x₀ r) p).value x| ≤ t) :
    L z ≤ t * ϖm.real Set.univ := by
  have h := measure_pairing_bound p hp hpn ν Λ x₀ r hr b hb hBL
    (ϖm.restrict E).toSignedMeasure hκ L hL z ht hz
  rw [SignedMeasure.totalVariation_eq_variation, Measure.variation_toSignedMeasure] at h
  exact h.trans (mul_le_mul_of_nonneg_left (ENNReal.toReal_mono (measure_ne_top ϖm Set.univ)
    (Measure.restrict_le_self (μ := ϖm) Set.univ)) ht.le)

/-- `sosilem#step3`: the (L^{p^*}) bound for the load comparison
and the two level-set estimates for the residual and sink comparisons use one scale-independent
Sobolev constant. -/
theorem sosilem.step3 {n : ℕ} (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (hpn : p < n) :
    let P := (n : ℝ) * p / (n - p)
    ∃ C > 0, ∀ (ν Λ : ℝ) (x₀ : Fin n → ℝ) (r : ℝ) (hr : 0 < r)
      (b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)),
      SatisfiesCenteredStructure (euclidBall x₀ r) p hp hpn ν Λ b →
      let B := euclidBall x₀ r
      let hB := Metric.isBounded_ball.subset (euclidBall_subset_ball x₀ r)
      let W := SobolevSpace B p
      let V := ↥(zeroTraceSubspace B p)
      let mB := volume.restrict (B : Set (Fin n → ℝ))
      let solves (L : V →L[ℝ] ℝ) (U : W) :=
        ∀ φ : V,
          let f := fun x => dot (b x (WithLp.ofLp (U.grad x))) (WithLp.ofLp ((φ : W).grad x))
          Integrable f mB ∧ ∫ x, f x ∂mB = L φ
      ∀ (hBL : IsLipschitzDomain (B : Set (Fin n → ℝ)))
        (F : (Fin n → ℝ) → (Fin n → ℝ)),
        MemLp F (ENNReal.ofReal (conjExponent n p hp hpn)) mB →
      ∀ (ϖm : Measure B) [IsFiniteMeasure ϖm] (E : ℕ → Set B) (res : ℕ → SignedMeasure B)
        (L LF : V →L[ℝ] ℝ) (Lp Lm : ℕ → V →L[ℝ] ℝ) (w' w'' : V) (w v : ℕ → V),
        (∀ φ : V, ∫ x, dot (F x) (WithLp.ofLp ((φ : W).grad x)) ∂mB = LF φ) →
        solves (L - LF) w' → solves L w'' →
        (∀ m, solves (Lp m - Lm m) (w m) ∧ solves (Lp m) (v m)) →
        (∀ m, IsBallEnergyMeasure x₀ r hr p (res m) ∧
          IsEnergyPairing .dirichlet B hB hBL p (res m) (L - (Lp m - Lm m))) →
        (∀ m, IsBallEnergyMeasure x₀ r hr p (ϖm.restrict (E m)).toSignedMeasure ∧
          IsEnergyPairing .dirichlet B hB hBL p (ϖm.restrict (E m)).toSignedMeasure (Lm m)) →
        let D := fun x => (w' : W).value x - (w'' : W).value x
        let A := (∫ x, len (F x) ^ conjExponent n p hp hpn ∂mB) ^ (1 / conjExponent n p hp hpn)
        MemLp D (ENNReal.ofReal P) mB ∧
        eLpNorm D (ENNReal.ofReal P) mB ≤ ENNReal.ofReal (C * (A / ν) ^ (1 / (p - 1))) ∧
        ∀ (m : ℕ) (t : ℝ) (ht : 0 < t),
          let d := fun x => (w'' : W).value x - (w m : W).value x
          let T := fun x => trunc t ht (d x)
          MemLp T (ENNReal.ofReal P) mB ∧
          mB {x | t ≤ |d x|} ≤ ENNReal.ofReal ((lpNorm T (ENNReal.ofReal P) mB / t) ^ P) ∧
          ((lpNorm T (ENNReal.ofReal P) mB / t) ^ P) ≤
            C ^ P * ((res m).totalVariation.real Set.univ / (ν * t ^ (p - 1))) ^ ((n : ℝ) / (n -
                p)) ∧
          mB {x | t ≤ |(v m : W).value x - (w m : W).value x|} ≤
            ENNReal.ofReal (C ^ P * (ϖm.real Set.univ / (ν * t ^ (p - 1))) ^ ((n : ℝ) / (n -
                p))) := by
  dsimp only
  have hn : 2 ≤ n := by exact_mod_cast (show (2 : ℝ) ≤ n by linarith)
  have hp₀ : 0 < p := zero_lt_two.trans hp
  let P := (n : ℝ) * p / (n - p)
  have hP : 0 < P := div_pos (mul_pos (hp₀.trans hpn) hp₀) (sub_pos.mpr hpn)
  have hE : P / p = (n : ℝ) / (n - p) := by dsimp [P]; field_simp
  obtain ⟨C, hC, hS⟩ := sobolev_zero hn p hpn
  refine ⟨C, hC, ?_⟩
  intro ν Λ x₀ r hr b hb hBL F hF ϖm _ E res L LF Lp Lm w' w'' w v hLF h₁ h₂ hw hRes hSink
  let B := euclidBall x₀ r
  let W := SobolevSpace B p
  let V := ↥(zeroTraceSubspace B p)
  let mB := volume.restrict (B : Set (Fin n → ℝ))
  have hmono : ∀ᵐ x ∂mB, ∀ ξ η : Fin n → ℝ,
      ν * len (ξ - η) ^ p ≤ dot (b x ξ - b x η) (ξ - η) :=
    hb.2.2.2.2.mono fun _ hx ξ η => (hx 0 ξ η).2
  have hmain := load_stability hb.2.1 hp hmono F hF LF L hLF w' w'' h₁ h₂
  have hd : ⇑((w' - w'' : V) : W).value =ᵐ[mB]
      fun x => (w' : W).value x - (w'' : W).value x := MeasureTheory.Lp.coeFn_sub _ _
  obtain ⟨hMp, hNorm⟩ := hS B (w' - w'')
  refine ⟨hMp.ae_eq hd, ?_, ?_⟩
  · rw [← eLpNorm_congr_ae hd]
    refine hNorm.trans ?_
    rw [← MeasureTheory.Lp.eNorm_def, ← ofReal_norm, ENNReal.ofReal_mul hC.le]
    exact mul_le_mul_right (ENNReal.ofReal_le_ofReal hmain) _
  · intro m t ht
    have hBr := truncated_level_estimate hb.2.1 hp₀ hmono hC.le hP (hS B) L (Lp m - Lm m)
      w'' (w m) h₂ (hw m).1 (M := (res m).totalVariation.real Set.univ) ht ENNReal.toReal_nonneg
      (fun z hz => measure_pairing_bound p hp hpn ν Λ x₀ r hr b hb hBL (res m)
        (hRes m).1 _ (hRes m).2 z ht hz)
    have e : Lp m - (Lp m - Lm m) = Lm m := by abel
    have hBnd (z : V) (hz : ∀ᵐ x ∂mB, |(z : W).value x| ≤ t) :
        (Lp m - (Lp m - Lm m)) z ≤ t * ϖm.real Set.univ := by
      rw [e]
      exact sink_pairing_bound p hp hpn ν Λ x₀ r hr b hb hBL ϖm (E m)
        (hSink m).1 (Lm m) (hSink m).2 z ht hz
    have hBs := truncated_level_estimate hb.2.1 hp₀ hmono hC.le hP (hS B) (Lp m) (Lp m - Lm m)
      (v m) (w m) (hw m).2 (hw m).1 (M := ϖm.real Set.univ) ht ENNReal.toReal_nonneg hBnd
    rw [hE] at hBr hBs
    exact ⟨hBr.1, hBr.2.1, hBr.2.2, hBs.2.1.trans (ENNReal.ofReal_le_ofReal hBs.2.2)⟩

end PLaplace.Paper

end
