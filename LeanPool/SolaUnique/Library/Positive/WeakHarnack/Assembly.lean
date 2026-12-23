/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Library.Positive.Weak.Defs
public import LeanPool.SolaUnique.Library.Positive.WeakHarnack.Crossover
public import LeanPool.SolaUnique.Library.Positive.WeakHarnack.NegativeMoser
public import LeanPool.SolaUnique.Library.Positive.WeakHarnack.PositiveMoser
public import LeanPool.SolaUnique.Library.Sobolev.BallEmbedding.Defs
public import Mathlib.Data.EReal.Basic
public import Mathlib.MeasureTheory.Function.EssSup
public import Mathlib.MeasureTheory.Integral.Average

/-!
# The weak Harnack inequality

This file assembles the weak Harnack inequality `PLaplace.Positive.weakHarnack` from the
crossover estimate `crossover_mean_le`, the negative Moser iteration
`rpow_neg_mean_le_essInf` and the positive Moser iteration `rpow_mean_le_rpow_mean`.
The constants are chosen first: `p₀` and `C₃` from the crossover estimate, `C₄` from the negative
Moser estimate at `p₀`, and `C₅` from
the positive Moser estimate at `p₀` and `q`, and `C = max 1 (C₅ C₃^(1/p₀) C₄)`. For each `δ > 0`,
with `U = v + δ`, the
three estimates chain to `(⨍_{B_r} U^q)^(1/q) ≤ C (ess inf_{B_r} U)`, the negative mean being
strictly positive on the ball of positive finite volume. The essential infimum of `U` in `EReal`
is that of `v` translated by `δ`, so it is `m + δ` with `m = ess inf_{B_r} v ≥ 0`; since `v ≥ 0`
a.e., `(v₊)^q ≤ U^q` a.e. gives integrability and the bound `C (m + δ)`, and `δ ↓ 0` finishes.

Helpers:

* `Z6_mem_euclidBall`, `PLaplace.euclidBall_mono`, `Z6_volume_euclidBall_pos`,
  `Z6_volume_euclidBall_lt_top`: membership, monotonicity in the radius, and positive finite
  volume of the Euclidean ball `euclidBall`.
* `Z6_setAverage_pos`: the average of an integrable a.e. positive function over a set of positive
  finite measure is positive.
* `Z6_essInf_add_const`: the `EReal` essential infimum commutes with adding a real constant.
-/

public section

open MeasureTheory
open scoped ContDiff

namespace PLaplace.Positive

section Z6_helpers

theorem Z6_mem_euclidBall {n : ℕ} {x y : Fin n → ℝ} {R : ℝ} :
    y ∈ (euclidBall x R : Set (Fin n → ℝ)) ↔ len (y - x) < R :=
  Iff.rfl

theorem Z6_volume_euclidBall_pos {n : ℕ} (x : Fin n → ℝ) {R : ℝ} (hR : 0 < R) :
    0 < volume (euclidBall x R : Set (Fin n → ℝ)) :=
  (euclidBall x R).isOpen.measure_pos volume
    ⟨x, Z6_mem_euclidBall.2 (by simp [len, dot, hR])⟩

theorem Z6_volume_euclidBall_lt_top {n : ℕ} (x : Fin n → ℝ) (R : ℝ) :
    volume (euclidBall x R : Set (Fin n → ℝ)) < ⊤ := by
  have hsub : (euclidBall x R : Set (Fin n → ℝ)) ⊆ Metric.closedBall x |R| := by
    intro y hy
    rw [Metric.mem_closedBall, dist_pi_le_iff (abs_nonneg R)]
    intro i
    rw [Real.dist_eq]
    have h1 : |y i - x i| ≤ len (y - x) := by
      unfold len dot
      rw [← Real.sqrt_mul_self_eq_abs]
      apply Real.sqrt_le_sqrt
      exact Finset.single_le_sum (f := fun j => (y - x) j * (y - x) j)
        (fun j _ => mul_self_nonneg _) (Finset.mem_univ i)
    exact h1.trans ((Z6_mem_euclidBall.1 hy).le.trans (le_abs_self R))
  exact (Metric.isBounded_closedBall.subset hsub).measure_lt_top

theorem Z6_setAverage_pos {n : ℕ} {s : Set (Fin n → ℝ)} {f : (Fin n → ℝ) → ℝ}
    (h0 : 0 < volume s) (hfin : volume s < ⊤) (hf : IntegrableOn f s volume)
    (hpos : ∀ᵐ y ∂(volume.restrict s), 0 < f y) : 0 < ⨍ y in s, f y := by
  have hnn : 0 ≤ᵐ[volume.restrict s] f := hpos.mono fun y hy => hy.le
  have hint : 0 < ∫ y in s, f y := by
    refine lt_of_le_of_ne (integral_nonneg_of_ae hnn) fun h => ?_
    have hz := (integral_eq_zero_iff_of_nonneg_ae hnn hf).1 h.symm
    have hfalse : ∀ᵐ y ∂(volume.restrict s), False :=
      (hpos.and hz).mono fun y hy => by
        have h2 : f y = 0 := hy.2
        exact absurd hy.1 (by rw [h2]; exact lt_irrefl 0)
    have hbot := Filter.eventually_false_iff_eq_bot.1 hfalse
    rw [ae_eq_bot, Measure.restrict_eq_zero] at hbot
    exact h0.ne' hbot
  rw [setAverage_eq, smul_eq_mul, measureReal_def]
  exact mul_pos (inv_pos.2 (ENNReal.toReal_pos h0.ne' hfin.ne)) hint

theorem Z6_essInf_add_const {α : Type*} [MeasurableSpace α] (μ : Measure α) (f : α → ℝ)
    (c : ℝ) :
    essInf (fun y => ((f y + c : ℝ) : EReal)) μ = essInf (fun y => (f y : EReal)) μ + c := by
  let g : EReal ≃o EReal :=
    { toFun := fun a => a + c
      invFun := fun a => a - c
      left_inv := fun _ => EReal.add_sub_cancel_right
      right_inv := fun _ => EReal.sub_add_cancel
      map_rel_iff' := by
        intro a b
        exact (EReal.addLECancellable_coe c).add_le_add_iff_right }
  have h := OrderIso.essInf_apply (fun y => (f y : EReal)) μ g
  simp only [EReal.coe_add]
  exact h.symm

end Z6_helpers

/-- Weak Harnack: for `2 < p < n`, `κ ≥ 1` and `0 < q < n(p-1)/(n-p)` there is `C ≥ 1` such that
for every field with coercivity `ν > 0` and growth `κν` on `Q`, every ball with `B(x, 2r) ⊆ Q`
and every weak supersolution `v ≥ 0` a.e. in `B(x, 2r)`, `(v₊)^q` is integrable on `B(x, r)`, the
essential infimum of `v` on `B(x, r)` is a finite real `m ≥ 0`, and
`(⨍_{B(x, r)} (v₊)^q)^(1/q) ≤ C m`. -/
theorem weakHarnack (n : ℕ) (p κ q : ℝ) (hp : 2 < p ∧ p < (n : ℝ)) (hκ : 1 ≤ κ)
    (hq : 0 < q ∧ q < (n : ℝ) * (p - 1) / ((n : ℝ) - p)) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (Q : TopologicalSpace.Opens (Fin n → ℝ))
      (b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) (ν : ℝ), 0 < ν →
      StructureOn Q p ν (κ * ν) b →
      ∀ (x : Fin n → ℝ) (r : ℝ), 0 < r → euclidBall x (2 * r) ≤ Q →
      ∀ (v : (Fin n → ℝ) → ℝ) (G : (Fin n → ℝ) → (Fin n → ℝ)),
        IsSupersolution (euclidBall x (2 * r)) p b v G →
        (∀ᵐ y ∂(volume.restrict (euclidBall x (2 * r) : Set (Fin n → ℝ))), 0 ≤ v y) →
        IntegrableOn (fun y => max (v y) 0 ^ q) (euclidBall x r : Set (Fin n → ℝ)) volume ∧
          ∃ m : ℝ, 0 ≤ m ∧
            essInf (fun y => (v y : EReal))
                (volume.restrict (euclidBall x r : Set (Fin n → ℝ))) = (m : EReal) ∧
            (⨍ y in (euclidBall x r : Set (Fin n → ℝ)), max (v y) 0 ^ q) ^ (1 / q) ≤ C * m := by
  obtain ⟨p₀, C₃, hp₀0, hp₀1, hC₃, hZ3⟩ := crossover_mean_le n p κ hp hκ
  obtain ⟨C₄, hC₄, hZ4⟩ := rpow_neg_mean_le_essInf n p κ hp hκ hp₀0
  obtain ⟨C₅, hC₅, hZ5⟩ := rpow_mean_le_rpow_mean n p κ hp hκ ⟨hp₀0, hp₀1⟩ hq
  refine ⟨max 1 (C₅ * C₃ ^ (1 / p₀) * C₄), le_max_left _ _, ?_⟩
  intro Q b ν hν hS x r hr hQ v G hv hv0
  have hq0 : 0 < q := hq.1
  have hC₃0 : 0 ≤ C₃ := by linarith
  have hC₅0 : 0 ≤ C₅ := by linarith
  -- `v ≥ 0` a.e. on the smaller balls
  have hv0' : ∀ᵐ y ∂(volume.restrict (euclidBall x (3 / 2 * r) : Set (Fin n → ℝ))), 0 ≤ v y :=
    ae_restrict_of_ae_restrict_of_subset (PLaplace.euclidBall_mono x (by linarith)) hv0
  have hv0r : ∀ᵐ y ∂(volume.restrict (euclidBall x r : Set (Fin n → ℝ))), 0 ≤ v y :=
    ae_restrict_of_ae_restrict_of_subset (PLaplace.euclidBall_mono x (by linarith)) hv0
  -- the chain for each `δ > 0`
  have key : ∀ δ : ℝ, 0 < δ → ∃ mδ : ℝ, δ ≤ mδ ∧
      essInf (fun y => ((v y + δ : ℝ) : EReal))
          (volume.restrict (euclidBall x r : Set (Fin n → ℝ))) = (mδ : EReal) ∧
      IntegrableOn (fun y => (v y + δ) ^ q) (euclidBall x r : Set (Fin n → ℝ)) volume ∧
      (⨍ y in (euclidBall x r : Set (Fin n → ℝ)), (v y + δ) ^ q) ^ (1 / q) ≤
        C₅ * C₃ ^ (1 / p₀) * C₄ * mδ := by
    intro δ hδ
    obtain ⟨hI1, hI2, h3⟩ := hZ3 Q b ν hν hS x r hr hQ v G hv hv0 δ hδ
    obtain ⟨mδ, hmδ, hess, h4⟩ := hZ4 Q b ν hν hS x r hr hQ v G hv hv0 δ hδ
    obtain ⟨hI5, h5⟩ := hZ5 Q b ν hν hS x r hr hQ v G hv hv0 δ hδ
    refine ⟨mδ, hmδ, hess, hI5, ?_⟩
    have hvol0 := Z6_volume_euclidBall_pos x (show 0 < 3 / 2 * r by linarith)
    have hvolt := Z6_volume_euclidBall_lt_top x (3 / 2 * r)
    have hA : 0 < ⨍ y in (euclidBall x (3 / 2 * r) : Set (Fin n → ℝ)), (v y + δ) ^ p₀ :=
      Z6_setAverage_pos hvol0 hvolt hI1
        (hv0'.mono fun y hy => Real.rpow_pos_of_pos (by linarith) _)
    have hN : 0 < ⨍ y in (euclidBall x (3 / 2 * r) : Set (Fin n → ℝ)), (v y + δ) ^ (-p₀) :=
      Z6_setAverage_pos hvol0 hvolt hI2
        (hv0'.mono fun y hy => Real.rpow_pos_of_pos (by linarith) _)
    have hAN := (le_div_iff₀ hN).2 h3
    have h6 : (⨍ y in (euclidBall x (3 / 2 * r) : Set (Fin n → ℝ)), (v y + δ) ^ p₀) ^ (1 / p₀) ≤
        C₃ ^ (1 / p₀) *
          (⨍ y in (euclidBall x (3 / 2 * r) : Set (Fin n → ℝ)), (v y + δ) ^ (-p₀)) ^ (-1 / p₀) := by
      calc _ ≤ (C₃ / ⨍ y in (euclidBall x (3 / 2 * r) : Set (Fin n → ℝ)), (v y + δ) ^ (-p₀))
              ^ (1 / p₀) := Real.rpow_le_rpow hA.le hAN (by positivity)
        _ = _ := by
          rw [Real.div_rpow hC₃0 hN.le, div_eq_mul_inv, neg_div, Real.rpow_neg hN.le]
    calc _ ≤ C₅ * (⨍ y in (euclidBall x (3 / 2 * r) : Set (Fin n → ℝ)), (v y + δ) ^ p₀)
            ^ (1 / p₀) := h5
      _ ≤ C₅ * (C₃ ^ (1 / p₀) *
            (⨍ y in (euclidBall x (3 / 2 * r) : Set (Fin n → ℝ)), (v y + δ) ^ (-p₀))
              ^ (-1 / p₀)) := mul_le_mul_of_nonneg_left h6 hC₅0
      _ ≤ C₅ * (C₃ ^ (1 / p₀) * (C₄ * mδ)) := by
          have : 0 ≤ C₃ ^ (1 / p₀) := Real.rpow_nonneg hC₃0 _
          gcongr
      _ = C₅ * C₃ ^ (1 / p₀) * C₄ * mδ := by ring
  -- the essential infimum of `v`
  obtain ⟨m₁, hm₁, hess₁, hI₁, -⟩ := key 1 one_pos
  have hessv : essInf (fun y => (v y : EReal))
      (volume.restrict (euclidBall x r : Set (Fin n → ℝ))) = ((m₁ - 1 : ℝ) : EReal) := by
    have h := Z6_essInf_add_const (volume.restrict (euclidBall x r : Set (Fin n → ℝ))) v 1
    rw [hess₁] at h
    rw [EReal.coe_sub, h, EReal.add_sub_cancel_right]
  have hmδ : ∀ δ mδ : ℝ, essInf (fun y => ((v y + δ : ℝ) : EReal))
      (volume.restrict (euclidBall x r : Set (Fin n → ℝ))) = (mδ : EReal) →
      mδ = m₁ - 1 + δ := by
    intro δ mδ h
    have h' := Z6_essInf_add_const (volume.restrict (euclidBall x r : Set (Fin n → ℝ))) v δ
    rw [h, hessv, ← EReal.coe_add] at h'
    exact EReal.coe_injective h'
  -- measurability of `v` on `B(x, r)`
  have hvm : AEMeasurable v (volume.restrict (euclidBall x r : Set (Fin n → ℝ))) := by
    have h1 : AEMeasurable (fun y => ((v y + 1) ^ q) ^ q⁻¹ - 1)
        (volume.restrict (euclidBall x r : Set (Fin n → ℝ))) :=
      (hI₁.aestronglyMeasurable.aemeasurable.pow_const q⁻¹).sub_const 1
    refine h1.congr (hv0r.mono fun y hy => ?_)
    simp only
    rw [Real.rpow_rpow_inv (by linarith) hq0.ne']
    ring
  have hpm : AEStronglyMeasurable (fun y => max (v y) 0 ^ q)
      (volume.restrict (euclidBall x r : Set (Fin n → ℝ))) :=
    ((hvm.max aemeasurable_const).pow_const q).aestronglyMeasurable
  have hpt : ∀ δ : ℝ, 0 ≤ δ → ∀ᵐ y ∂(volume.restrict (euclidBall x r : Set (Fin n → ℝ))),
      0 ≤ max (v y) 0 ^ q ∧ max (v y) 0 ^ q ≤ (v y + δ) ^ q := by
    intro δ hδ
    refine hv0r.mono fun y hy => ?_
    rw [max_eq_left hy]
    exact ⟨Real.rpow_nonneg hy _, Real.rpow_le_rpow hy (by linarith) hq0.le⟩
  have hint : IntegrableOn (fun y => max (v y) 0 ^ q) (euclidBall x r : Set (Fin n → ℝ))
      volume :=
    Integrable.mono' hI₁ hpm ((hpt 1 zero_le_one).mono fun y hy => by
      rw [Real.norm_eq_abs, abs_of_nonneg hy.1]
      exact hy.2)
  refine ⟨hint, m₁ - 1, by linarith, hessv, ?_⟩
  -- the bound for each `δ > 0`, then `δ ↓ 0`
  have hCpos : 0 < max 1 (C₅ * C₃ ^ (1 / p₀) * C₄) := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hbound : ∀ δ : ℝ, 0 < δ →
      (⨍ y in (euclidBall x r : Set (Fin n → ℝ)), max (v y) 0 ^ q) ^ (1 / q) ≤
        max 1 (C₅ * C₃ ^ (1 / p₀) * C₄) * (m₁ - 1 + δ) := by
    intro δ hδ
    obtain ⟨mδ, hmδδ, hessδ, hIδ, hδbd⟩ := key δ hδ
    rw [hmδ δ mδ hessδ] at hδbd
    have hmono : ⨍ y in (euclidBall x r : Set (Fin n → ℝ)), max (v y) 0 ^ q ≤
        ⨍ y in (euclidBall x r : Set (Fin n → ℝ)), (v y + δ) ^ q := by
      rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul]
      exact mul_le_mul_of_nonneg_left
        (integral_mono_ae hint hIδ ((hpt δ hδ.le).mono fun y hy => hy.2))
        (inv_nonneg.2 measureReal_nonneg)
    have hnn : 0 ≤ ⨍ y in (euclidBall x r : Set (Fin n → ℝ)), max (v y) 0 ^ q := by
      rw [setAverage_eq, smul_eq_mul]
      exact mul_nonneg (inv_nonneg.2 measureReal_nonneg)
        (integral_nonneg_of_ae ((hpt δ hδ.le).mono fun y hy => hy.1))
    calc _ ≤ (⨍ y in (euclidBall x r : Set (Fin n → ℝ)), (v y + δ) ^ q) ^ (1 / q) :=
          Real.rpow_le_rpow hnn hmono (by positivity)
      _ ≤ C₅ * C₃ ^ (1 / p₀) * C₄ * (m₁ - 1 + δ) := hδbd
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith)
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have h := hbound (ε / max 1 (C₅ * C₃ ^ (1 / p₀) * C₄)) (div_pos hε hCpos)
  rw [mul_add, mul_div_cancel₀ _ hCpos.ne'] at h
  exact h

end PLaplace.Positive

end
