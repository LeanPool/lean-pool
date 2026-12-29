/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Library.Positive.Weak.Defs
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import LeanPool.SolaUnique.Library.Common.Potential.LevelEnergy
public import LeanPool.SolaUnique.Library.Common.Potential.Supersolution

/-!
# Uniform local gradient bounds

Integer cap estimates bound the local `Lˢ` norms of the generalized
gradients uniformly along the increasing sequence.
-/

public section

open MeasureTheory Filter Topology
open scoped ContDiff

namespace PLaplace

open Metric _root_.PLaplace.Positive
open scoped Convolution ENNReal NNReal Manifold

private theorem OA3_truncated_gradient_bound {n : ℕ} {p s a m C0 R : ℝ} {K0 : ℕ}
    {B W : TopologicalSpace.Opens (Fin n → ℝ)} (hBW : (B : Set (Fin n → ℝ)) ⊆ W)
    {U : (Fin n → ℝ) → ℝ} {g : (Fin n → ℝ) → EReal} {G : (Fin n → ℝ) → (Fin n → ℝ)}
    (hs0 : 0 < s) (hsp : s < p) (hq : 0 < (1 + a) * s / (p - s))
    (hv0 : ∀ K : ℕ, ∀ᵐ y ∂(volume.restrict (W : Set (Fin n → ℝ))),
      0 ≤ (min (g y) (((K + K0 : ℕ) : ℝ) : EReal)).toReal + -m)
    (hvw : ∀ K : ℕ, ∀ᵐ y ∂(volume.restrict (W : Set (Fin n → ℝ))),
      (min (g y) (((K + K0 : ℕ) : ℝ) : EReal)).toReal + -m ≤ ‖U y - m‖)
    (hwB : MemLp (fun x => ‖U x - m‖) (ENNReal.ofReal ((1 + a) * s / (p - s)))
      (volume.restrict (B : Set (Fin n → ℝ))))
    (hA : ∀ K : ℕ, ∫⁻ x in (B : Set (Fin n → ℝ)),
      ENNReal.ofReal (((min (g x) (((K + K0 : ℕ) : ℝ) : EReal)).toReal + -m + 1) ^ (-a - 1) *
        len (if g x < (((K + K0 : ℕ) : ℝ) : EReal) then G x else 0) ^ p) ≤
      ENNReal.ofReal (C0 * R)) :
    ∀ K : ℕ, ∫⁻ x in (B : Set (Fin n → ℝ)),
      ‖(if g x < (((K + K0 : ℕ) : ℝ) : EReal) then G x else 0)‖ₑ ^ s ≤
      ENNReal.ofReal (C0 * R) + ∫⁻ x in (B : Set (Fin n → ℝ)),
        ENNReal.ofReal ((‖U x - m‖ + 1) ^ ((1 + a) * s / (p - s))) := by
  intro K
  have hvB := ae_restrict_of_ae_restrict_of_subset hBW (hv0 K)
  have hvwB := ae_restrict_of_ae_restrict_of_subset hBW (hvw K)
  calc ∫⁻ x in (B : Set (Fin n → ℝ)),
        ‖(if g x < (((K + K0 : ℕ) : ℝ) : EReal) then G x else 0)‖ₑ ^ s
      ≤ ∫⁻ x in (B : Set (Fin n → ℝ)),
        (ENNReal.ofReal (((min (g x) (((K + K0 : ℕ) : ℝ) : EReal)).toReal + -m + 1) ^ (-a - 1) *
          len (if g x < (((K + K0 : ℕ) : ℝ) : EReal) then G x else 0) ^ p) +
        ENNReal.ofReal ((‖U x - m‖ + 1) ^ ((1 + a) * s / (p - s)))) := by
        refine lintegral_mono_ae ?_
        filter_upwards [hvB, hvwB] with x hx hxw
        have hU : 0 < (min (g x) (((K + K0 : ℕ) : ℝ) : EReal)).toReal + -m + 1 := by linarith
        have hsplit := PLaplace.rpow_le_weighted_rpow_add (a := a) hs0 hsp hU
          (PLaplace.len_nonneg (if g x < (((K + K0 : ℕ) : ℝ) : EReal) then G x else 0))
        have hmono : ((min (g x) (((K + K0 : ℕ) : ℝ) : EReal)).toReal + -m + 1) ^
            ((1 + a) * s / (p - s)) ≤ (‖U x - m‖ + 1) ^ ((1 + a) * s / (p - s)) :=
          Real.rpow_le_rpow hU.le (by linarith) hq.le
        rw [← ENNReal.ofReal_add (mul_nonneg (Real.rpow_nonneg hU.le _)
          (Real.rpow_nonneg (PLaplace.len_nonneg _) _)) (Real.rpow_nonneg (by positivity) _),
          ← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hs0.le]
        refine ENNReal.ofReal_le_ofReal ?_
        refine (Real.rpow_le_rpow (norm_nonneg _) (PLaplace.norm_le_len _) hs0.le).trans ?_
        linarith
    _ = (∫⁻ x in (B : Set (Fin n → ℝ)),
        ENNReal.ofReal (((min (g x) (((K + K0 : ℕ) : ℝ) : EReal)).toReal + -m + 1) ^ (-a - 1) *
          len (if g x < (((K + K0 : ℕ) : ℝ) : EReal) then G x else 0) ^ p)) +
        ∫⁻ x in (B : Set (Fin n → ℝ)),
          ENNReal.ofReal ((‖U x - m‖ + 1) ^ ((1 + a) * s / (p - s))) :=
        lintegral_add_right' _ (((hwB.aestronglyMeasurable.aemeasurable.add_const 1).pow_const
          _).ennreal_ofReal)
    _ ≤ _ := add_le_add (hA K) le_rfl

/-- A small increase `a` of the exponent stays below the critical value. -/
private theorem OA3_exponent_lt {t c a s r : ℝ} (hts : t = s / r) (ht : 0 < t) (htc : t < c)
    (ha : a ≤ (c - t) / (2 * t)) : (1 + a) * s / r < c := by
  have e : (1 + a) * s / r = (1 + a) * t := by rw [hts, mul_div_assoc]
  rw [e]
  have h2 : a * t ≤ (c - t) / 2 := by
    have h3 := mul_le_mul_of_nonneg_right ha ht.le
    calc a * t ≤ (c - t) / (2 * t) * t := h3
      _ = (c - t) / 2 := by field_simp
  nlinarith

section OA3Ball

variable {n : ℕ} {Q : TopologicalSpace.Opens (Fin n → ℝ)} {p ν Λ : ℝ}
    {b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    (hp : 2 < p ∧ p < (n : ℝ)) (hνΛ : 0 < ν ∧ ν ≤ Λ) (hb : StructureOn Q p ν Λ b)
    {W B : TopologicalSpace.Opens (Fin n → ℝ)} (hBW : (B : Set (Fin n → ℝ)) ⊆ W)
    (hWQ : (W : Set (Fin n → ℝ)) ⊆ Q) (hWfin : volume (W : Set (Fin n → ℝ)) ≠ ⊤)
    (hBc : IsCompact (closure (B : Set (Fin n → ℝ))))
    (hBcQ : closure (B : Set (Fin n → ℝ)) ⊆ (Q : Set (Fin n → ℝ)))
    {ψ : (Fin n → ℝ) → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (hψW : tsupport ψ ⊆ (W : Set (Fin n → ℝ))) (hψ0 : ∀ x, 0 ≤ ψ x) (hψ1 : ∀ x, ψ x ≤ 1)
    (hψB : ∀ x ∈ (B : Set (Fin n → ℝ)), ψ x = 1) {m : ℝ} {U : (Fin n → ℝ) → ℝ}

include hp hνΛ hb hBW hWQ hWfin hBc hBcQ hψ hψc hψW hψ0 hψ1 hψB

/-- A bound on `∫_B |G|^s`, `1 ≤ s < n(p-1)/(n-1)`, uniform over all `g ≥ m` on `W` below a fixed
`U` whose integer caps are supersolutions with gradients `1_{g < k} G`. -/
theorem OA3_ball
    (hwmem : ∀ t : ℝ, 0 < t → t < (n : ℝ) * (p - 1) / ((n : ℝ) - p) → MemLp (fun x => ‖U x - m‖)
      (ENNReal.ofReal t) (volume.restrict (W : Set (Fin n → ℝ))))
    {s : ℝ} (hs1 : 1 ≤ s) (hs : s < (n : ℝ) * (p - 1) / ((n : ℝ) - 1)) :
    ∃ M : ℝ≥0∞, M < ⊤ ∧ ∀ (g : (Fin n → ℝ) → EReal) (G : (Fin n → ℝ) → (Fin n → ℝ)),
      (∀ y ∈ (W : Set (Fin n → ℝ)), (m : EReal) ≤ g y) →
      (∀ᵐ y ∂(volume.restrict (W : Set (Fin n → ℝ))), g y ≤ (U y : EReal)) →
      (∀ k : ℕ, IsSupersolution Q p b (fun x => (min (g x) ((k : ℝ) : EReal)).toReal)
        (fun x => if g x < ((k : ℝ) : EReal) then G x else 0)) →
      ∫⁻ x in (B : Set (Fin n → ℝ)), ‖G x‖ₑ ^ s ≤ M := by
  -- exponents
  have hp1 : 1 < p := by linarith [hp.1]
  have hpn : 0 < (n : ℝ) - p := by linarith [hp.2]
  have hn1 : 0 < (n : ℝ) - 1 := by linarith [hp.1, hp.2]
  have hs0 : 0 < s := by linarith
  have hsp : s < p :=
    hs.trans ((div_lt_iff₀ hn1).2 (by nlinarith [hp.2]))
  have hps : 0 < p - s := sub_pos.2 hsp
  have hq0 : s / (p - s) < (n : ℝ) * (p - 1) / ((n : ℝ) - p) := by
    rw [div_lt_div_iff₀ hps hpn]
    have h1 : s * ((n : ℝ) - 1) < (n : ℝ) * (p - 1) := (lt_div_iff₀ hn1).1 hs
    nlinarith [mul_lt_mul_of_pos_left h1 (by linarith : (0 : ℝ) < p)]
  have hq0pos : 0 < s / (p - s) := div_pos hs0 hps
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = min ((p - 1) / 2)
      (((n : ℝ) * (p - 1) / ((n : ℝ) - p) - s / (p - s)) / (2 * (s / (p - s)))) := ⟨_, rfl⟩
  have ha0 : 0 < a := by
    rw [ha]
    exact lt_min (by linarith) (div_pos (by linarith) (by linarith))
  have hap : a < p - 1 := by
    rw [ha]
    exact (min_le_left _ _).trans_lt (by linarith)
  have hqc : (1 + a) * s / (p - s) < (n : ℝ) * (p - 1) / ((n : ℝ) - p) :=
    OA3_exponent_lt rfl hq0pos hq0 (ha.trans_le (min_le_right _ _))
  have hq : 0 < (1 + a) * s / (p - s) := div_pos (mul_pos (by linarith) hs0) hps
  have he : 0 < p - 1 - a := by linarith
  have hec : p - 1 - a < (n : ℝ) * (p - 1) / ((n : ℝ) - p) := by
    rw [lt_div_iff₀ hpn]
    nlinarith
  have hBfin : volume (B : Set (Fin n → ℝ)) ≠ ⊤ :=
    ((measure_mono hBW).trans_lt hWfin.lt_top).ne
  -- structure constants and the cutoff
  have hκ : 0 < Λ / ν := div_pos (hνΛ.1.trans_le hνΛ.2) hνΛ.1
  have hstructW : ∀ᵐ x ∂(volume.restrict (W : Set (Fin n → ℝ))), ∀ ξ : Fin n → ℝ,
      ν * len ξ ^ p ≤ dot (b x ξ) ξ ∧ len (b x ξ) ≤ Λ / ν * ν * len ξ ^ (p - 1) := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hWQ hb.2.2] with x hx ξ
    rw [div_mul_cancel₀ Λ hνΛ.1.ne']
    exact hx ξ
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = ⌈p⌉₊ := ⟨_, rfl⟩
  have hpN : p ≤ N := by rw [hN]; exact Nat.le_ceil p
  have hNpos : (0 : ℝ) < N := by linarith
  obtain ⟨σ, hσ_def⟩ : ∃ σ : ℝ, σ = a / (2 * N * (Λ / ν)) := ⟨_, rfl⟩
  have hσ : 0 < σ := by rw [hσ_def]; positivity
  have hNσ : (N : ℝ) * (Λ / ν) * σ = a / 2 := by
    have h0 : (N : ℝ) * (Λ / ν) ≠ 0 := (mul_pos hNpos hκ).ne'
    rw [hσ_def, show 2 * (N : ℝ) * (Λ / ν) = 2 * ((N : ℝ) * (Λ / ν)) by ring,
      mul_div_assoc', mul_comm, mul_div_mul_right _ _ h0]
  -- the uniform right-hand side
  have hB_cont : Continuous fun x => len (fun i => fderiv ℝ ψ x (Pi.single i 1)) ^ p :=
    (PLaplace.continuous_len.comp (continuous_pi fun i =>
      (hψ.continuous_fderiv (by simp)).clm_apply continuous_const)).rpow_const
      fun _ => Or.inr (by linarith)
  have hB_supp : HasCompactSupport fun x => len (fun i => fderiv ℝ ψ x (Pi.single i 1)) ^ p := by
    refine (hψc.fderiv ℝ).mono fun x hx h0 => hx ?_
    have hp0 : p ≠ 0 := ne_of_gt (by linarith)
    simp [h0, len, dot, Real.zero_rpow hp0]
  obtain ⟨CB, hCB⟩ := hB_cont.bounded_above_of_compact_support hB_supp
  have hRint : Integrable (fun x => (‖U x - m‖ + 1) ^ (p - 1 - a) *
      len (fun i => fderiv ℝ ψ x (Pi.single i 1)) ^ p) (volume.restrict (W : Set (Fin n → ℝ))) :=
    Integrable.mul_bdd (c := CB)
      (PLaplace.integrableOn_rpow hWfin he he.le le_rfl one_pos (hwmem _ he hec)
        (ae_of_all _ fun y => norm_nonneg _))
      hB_cont.aestronglyMeasurable (ae_of_all _ fun x => hCB x)
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = ∫ x in (W : Set (Fin n → ℝ)),
      (‖U x - m‖ + 1) ^ (p - 1 - a) * len (fun i => fderiv ℝ ψ x (Pi.single i 1)) ^ p :=
    ⟨_, rfl⟩
  obtain ⟨C0, hC0_def⟩ : ∃ C0 : ℝ, C0 = 2 * N * (Λ / ν) * σ ^ (1 - p) / a := ⟨_, rfl⟩
  have hwB : MemLp (fun x => ‖U x - m‖) (ENNReal.ofReal ((1 + a) * s / (p - s)))
      (volume.restrict (B : Set (Fin n → ℝ))) :=
    (hwmem _ hq hqc).mono_measure (Measure.restrict_mono hBW le_rfl)
  have hqint : IntegrableOn (fun x => (‖U x - m‖ + 1) ^ ((1 + a) * s / (p - s)))
      (B : Set (Fin n → ℝ)) :=
    PLaplace.integrableOn_rpow hBfin hq hq.le le_rfl one_pos hwB (ae_of_all _ fun y =>
        norm_nonneg _)
  refine ⟨ENNReal.ofReal (C0 * R) + ∫⁻ x in (B : Set (Fin n → ℝ)),
      ENNReal.ofReal ((‖U x - m‖ + 1) ^ ((1 + a) * s / (p - s))),
    ENNReal.add_lt_top.2 ⟨ENNReal.ofReal_lt_top, hqint.lintegral_lt_top⟩, ?_⟩
  intro g G hlow hgU hsup
  -- the shifted caps
  obtain ⟨K0, hK0⟩ : ∃ K0 : ℕ, K0 = ⌈m⌉₊ := ⟨_, rfl⟩
  have hmL : ∀ K : ℕ, m ≤ ((K + K0 : ℕ) : ℝ) := fun K => by
    rw [hK0]
    exact (Nat.le_ceil m).trans (Nat.cast_le.2 (Nat.le_add_left _ _))
  have hvsup : ∀ K : ℕ, IsSupersolution W p b
      (fun y => (min (g y) (((K + K0 : ℕ) : ℝ) : EReal)).toReal + -m)
      (fun x => if g x < (((K + K0 : ℕ) : ℝ) : EReal) then G x else 0) := fun K =>
    PLaplace.isSupersolution_mono (PLaplace.isSupersolution_add_const (hsup (K + K0)) (-m)) hWQ
  have hv0 : ∀ K : ℕ, ∀ᵐ y ∂(volume.restrict (W : Set (Fin n → ℝ))),
      0 ≤ (min (g y) (((K + K0 : ℕ) : ℝ) : EReal)).toReal + -m := by
    intro K
    filter_upwards [ae_restrict_mem (W : TopologicalSpace.Opens (Fin n → ℝ)).isOpen.measurableSet]
      with y hy
    have hly := hlow y hy
    have h1 : (m : EReal) ≤ min (g y) (((K + K0 : ℕ) : ℝ) : EReal) :=
      le_min hly (EReal.coe_le_coe_iff.2 (hmL K))
    rw [← PLaplace.coe_toReal_min_eq hly (hmL K), EReal.coe_le_coe_iff] at h1
    linarith
  have hvw : ∀ K : ℕ, ∀ᵐ y ∂(volume.restrict (W : Set (Fin n → ℝ))),
      (min (g y) (((K + K0 : ℕ) : ℝ) : EReal)).toReal + -m ≤ ‖U y - m‖ := by
    intro K
    filter_upwards [hgU,
      ae_restrict_mem (W : TopologicalSpace.Opens (Fin n → ℝ)).isOpen.measurableSet] with y hyt hy
    have hly := hlow y hy
    have h1 : (min (g y) (((K + K0 : ℕ) : ℝ) : EReal)).toReal ≤ U y := by
      have := EReal.toReal_le_toReal ((min_le_left _ _).trans hyt)
        ((EReal.bot_lt_coe m).trans_le (le_min hly (EReal.coe_le_coe_iff.2 (hmL K)))).ne'
        (EReal.coe_ne_top (U y))
      rwa [EReal.toReal_coe] at this
    rw [Real.norm_eq_abs]
    linarith [le_abs_self (U y - m)]
  have hcore := fun K : ℕ => PLaplace.negativePower_energy_le (N := N) hp1 hpN hκ ha0 hap hσ hNσ
      hνΛ.1 hstructW
    (hvsup K) (hv0 K) one_pos hψ hψc hψW hψ0 hψ1
  have hA : ∀ K : ℕ, ∫⁻ x in (B : Set (Fin n → ℝ)),
      ENNReal.ofReal (((min (g x) (((K + K0 : ℕ) : ℝ) : EReal)).toReal + -m + 1) ^ (-a - 1) *
        len (if g x < (((K + K0 : ℕ) : ℝ) : EReal) then G x else 0) ^ p) ≤
      ENNReal.ofReal (C0 * R) := by
    intro K
    have hRK : (∫ x in (W : Set (Fin n → ℝ)),
        ((min (g x) (((K + K0 : ℕ) : ℝ) : EReal)).toReal + -m + 1) ^ (p - 1 - a) *
          len (fun i => fderiv ℝ ψ x (Pi.single i 1)) ^ p) ≤ R := by
      rw [hR]
      refine integral_mono_of_nonneg ?_ hRint ?_
      · filter_upwards [hv0 K] with x hx
        exact mul_nonneg (Real.rpow_nonneg (by linarith) _) (Real.rpow_nonneg
          (PLaplace.len_nonneg _) _)
      · filter_upwards [hv0 K, hvw K] with x hx hxw
        exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (by linarith) (by linarith) he.le)
          (Real.rpow_nonneg (PLaplace.len_nonneg _) _)
    calc ∫⁻ x in (B : Set (Fin n → ℝ)),
          ENNReal.ofReal (((min (g x) (((K + K0 : ℕ) : ℝ) : EReal)).toReal + -m + 1) ^ (-a - 1) *
            len (if g x < (((K + K0 : ℕ) : ℝ) : EReal) then G x else 0) ^ p)
        = ∫⁻ x in (B : Set (Fin n → ℝ)), ENNReal.ofReal (ψ x ^ N *
            (((min (g x) (((K + K0 : ℕ) : ℝ) : EReal)).toReal + -m + 1) ^ (-a - 1) *
              len (if g x < (((K + K0 : ℕ) : ℝ) : EReal) then G x else 0) ^ p)) :=
          setLIntegral_congr_fun B.isOpen.measurableSet fun x hx => by
            simp only [hψB x hx, one_pow, one_mul]
      _ ≤ ∫⁻ x in (W : Set (Fin n → ℝ)), ENNReal.ofReal (ψ x ^ N *
            (((min (g x) (((K + K0 : ℕ) : ℝ) : EReal)).toReal + -m + 1) ^ (-a - 1) *
              len (if g x < (((K + K0 : ℕ) : ℝ) : EReal) then G x else 0) ^ p)) :=
          lintegral_mono_set hBW
      _ = ENNReal.ofReal (∫ x in (W : Set (Fin n → ℝ)), ψ x ^ N *
            (((min (g x) (((K + K0 : ℕ) : ℝ) : EReal)).toReal + -m + 1) ^ (-a - 1) *
              len (if g x < (((K + K0 : ℕ) : ℝ) : EReal) then G x else 0) ^ p)) := by
          refine (ofReal_integral_eq_lintegral_ofReal (hcore K).1 ?_).symm
          filter_upwards [hv0 K] with x hx
          exact mul_nonneg (pow_nonneg (hψ0 x) _) (mul_nonneg (Real.rpow_nonneg (by linarith) _)
            (Real.rpow_nonneg (PLaplace.len_nonneg _) _))
      _ ≤ ENNReal.ofReal (C0 * R) := by
          refine ENNReal.ofReal_le_ofReal ((hcore K).2.trans ?_)
          rw [hC0_def]
          exact mul_le_mul_of_nonneg_left hRK (by positivity)
  have hbound := OA3_truncated_gradient_bound hBW hs0 hsp hq hv0 hvw hwB hA
  -- passage to the limit `K → ∞`
  have hgB : ∀ K : ℕ, MemLp (fun x => if g x < (((K + K0 : ℕ) : ℝ) : EReal) then G x else 0)
      (ENNReal.ofReal p) (volume.restrict (B : Set (Fin n → ℝ))) := fun K =>
    (hsup (K + K0)).2.1.2.1 B hBc hBcQ
  have hev : ∀ᵐ x ∂(volume.restrict (B : Set (Fin n → ℝ))), ∀ᶠ K in atTop,
      g x < (((K + K0 : ℕ) : ℝ) : EReal) := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hBW hgU,
      ae_restrict_mem (B : TopologicalSpace.Opens (Fin n → ℝ)).isOpen.measurableSet] with x hxt hx
    have hxb : g x ≠ ⊥ := ((EReal.bot_lt_coe m).trans_le (hlow x (hBW hx))).ne'
    have hxt' : g x ≠ ⊤ := (hxt.trans_lt (EReal.coe_lt_top _)).ne
    filter_upwards [((tendsto_natCast_atTop_atTop (R := ℝ)).comp
      (tendsto_add_atTop_nat K0)).eventually_gt_atTop (g x).toReal] with K hK
    rw [← EReal.coe_toReal hxt' hxb]
    exact EReal.coe_lt_coe_iff.2 hK
  have hGmeas : AEStronglyMeasurable G (volume.restrict (B : Set (Fin n → ℝ))) := by
    refine aestronglyMeasurable_of_tendsto_ae atTop (fun K => (hgB K).aestronglyMeasurable) ?_
    filter_upwards [hev] with x hx
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hx] with K hK
    rw [ite_eq_left hK]
  have hmonoK : ∀ x, Monotone fun K : ℕ =>
      ‖(if g x < (((K + K0 : ℕ) : ℝ) : EReal) then G x else 0)‖ₑ ^ s := by
    intro x K K' hKK'
    simp only
    split_ifs with h1 h2
    · exact le_rfl
    · exact absurd (h1.trans_le (EReal.coe_le_coe_iff.2 (Nat.cast_le.2 (by omega)))) h2
    · rw [eNorm_zero, ENNReal.zero_rpow_of_pos hs0]
      exact zero_le
    · exact le_rfl
  have hsupeq : ∀ᵐ x ∂(volume.restrict (B : Set (Fin n → ℝ))), ‖G x‖ₑ ^ s =
      ⨆ K : ℕ, ‖(if g x < (((K + K0 : ℕ) : ℝ) : EReal) then G x else 0)‖ₑ ^ s := by
    filter_upwards [hev] with x hx
    obtain ⟨K, hK⟩ := hx.exists
    refine le_antisymm (le_iSup_of_le K (by rw [ite_eq_left hK])) (iSup_le fun K' => ?_)
    split_ifs
    · exact le_rfl
    · rw [eNorm_zero, ENNReal.zero_rpow_of_pos hs0]
      exact zero_le
  rw [lintegral_congr_ae hsupeq, lintegral_iSup'
    (fun K => (hgB K).aestronglyMeasurable.eNorm.pow_const s)
    (ae_of_all _ fun x => hmonoK x)]
  exact iSup_le hbound

end OA3Ball

end PLaplace

end
