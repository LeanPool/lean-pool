/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Library.Capacity.Outer.Basic
public import LeanPool.SolaUnique.Library.Sobolev.Weak.Graph
public import LeanPool.SolaUnique.Library.Sobolev.Weak.MeyersSerrin
public import LeanPool.SolaUnique.Library.Sobolev.WeakCompactness.Reflexive
public import LeanPool.SolaUnique.Library.Sobolev.WeakCompactness.Subsequence
public import LeanPool.SolaUnique.Library.Sobolev.WeakCompactness.Liminf
public import LeanPool.SolaUnique.Library.Sobolev.ScalarChain.Lipschitz
public import LeanPool.SolaUnique.Library.Capacity.Outer.Defs
public import LeanPool.SolaUnique.Library.Sobolev.BallEmbedding.Defs
public import LeanPool.SolaUnique.Frozen.Capacity.IsQuasiContinuousRep
public import LeanPool.SolaUnique.Frozen.Capacity.QuasiEverywhereOn
public import LeanPool.SolaUnique.Frozen.Sobolev.ZeroTraceSubspace
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.MeasureTheory.Covering.Vitali
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.MeasureTheory.Integral.Prod
public import LeanPool.SolaUnique.Library.Common.EuclideanBalls
public import LeanPool.SolaUnique.Library.Common.CoordinateGeometry

/-!
# The capacitary weak-type bound of the maximal function

For `n ≥ 1`, `1 < p`, `w ∈ W^{1,p}(ℝⁿ)` and `t > 0`, the superlevel set
`E_t = {x | ∃ r > 0, t < ⨍_{B(x,r)} |w|}` of the centred Euclidean-ball maximal function has
`capacity p E_t ≤ C t^{-p} ‖w‖^p` (`capacity_maximal_superlevel_le`), following Kinnunen's route.

* Balls. `euclidBall` is transported to `EuclideanSpace` (`PR1_len_eq`, `PR1_volume_ball`);
  ball averages are integrals over the centred ball of translates (`PR1_avg_eq`).
* Maximal function. `PR1_T ρ g N` is the maximum of the averages over the radii
  `ρ 0, …, ρ N`. Vitali's covering lemma gives the weak `(1,1)` bound with constant `3ⁿ`
  (`PR1_weak11`); splitting `g` at height `s/2` and the layer-cake formula give the strong
  `(p,p)` bound uniformly in `N` (`PR1_strong`).
* Sobolev side. A fixed-radius average of a jet is a jet with the averaged gradient (Fubini and
  translation of the weak-gradient identity, `PR1_hasWeakGradient_avg`); `|·|` of a jet is a jet
  by the Lipschitz chain rule (`PR1_J_abs`), hence so is the maximum of two jets, with
  gradient bounded by the larger gradient (`PR1_J_max`). So the finite maxima of the averages of
  `|w|` are in `W^{1,p}` with norm `≤ K ‖w‖` (`PR1_J_T`).
* Limit. The rescaled finite maxima over an enumeration of the positive rationals are bounded;
  a weakly convergent subsequence by reflexivity has a limit of norm at most the bound (weak lower
  semicontinuity of the norm), and its
  value is at least one a.e. on each set `{t < A_q |w|}` (`PR1_ae_ge_one_of_weak`, by pairing
  with indicators). The set `E_t` is open and covered by these sets (`PR1_isOpen_superlevel`,
  `PR1_exists_rat`, both from continuity of ball integrals from below in the radius,
  `PR1_radius_below`), so the limit is an admissible test for `E_t`.

`PR1_weak11` follows from Mathlib’s Vitali covering lemma.
-/

public section

section PR1Balls

open MeasureTheory Filter Topology Set

namespace PLaplace.Capacity

variable {n : ℕ}

/-- The frozen length is the norm of `EuclideanSpace`. -/
theorem PR1_len_eq (z : Fin n → ℝ) : len z = ‖WithLp.toLp 2 z‖ := by
  rw [EuclideanSpace.norm_eq]
  change Real.sqrt (∑ i, z i * z i) = _
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [sq]

theorem PR1_len_self (x : Fin n → ℝ) : len (x - x) = 0 := by
  rw [sub_self, PR1_len_eq]
  simp

/-- The constant `|B(0,1)|` of the volume formula. -/
noncomputable def PR1_ballConst (n : ℕ) : ENNReal :=
  ENNReal.ofReal (√Real.pi ^ n / Real.Gamma (n / 2 + 1))

theorem PR1_ballConst_pos : 0 < PR1_ballConst n := by
  unfold PR1_ballConst
  refine ENNReal.ofReal_pos.2 (div_pos (pow_pos (Real.sqrt_pos.2 Real.pi_pos) _)
    (Real.Gamma_pos_of_pos (by positivity)))

theorem PR1_volume_ball [Nonempty (Fin n)] (x : Fin n → ℝ) (r : ℝ) :
    volume (euclidBall x r : Set (Fin n → ℝ)) = ENNReal.ofReal r ^ n * PR1_ballConst n := by
  have h : (euclidBall x r : Set (Fin n → ℝ)) =
      WithLp.toLp 2 ⁻¹' Metric.ball (WithLp.toLp 2 x : EuclideanSpace ℝ (Fin n)) r := by
    ext y
    simp only [mem_preimage, Metric.mem_ball, dist_eq_norm, ← WithLp.toLp_sub, ← PR1_len_eq]
    rfl
  rw [h, (PiLp.volume_preserving_toLp (Fin n)).measure_preimage
    measurableSet_ball.nullMeasurableSet, EuclideanSpace.volume_ball, Fintype.card_fin]
  rfl

theorem PR1_volume_ball_ne_top [Nonempty (Fin n)] (x : Fin n → ℝ) (r : ℝ) :
    volume (euclidBall x r : Set (Fin n → ℝ)) ≠ ⊤ := by
  rw [PR1_volume_ball]
  exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top

theorem PR1_volume_ball_pos [Nonempty (Fin n)] (x : Fin n → ℝ) {r : ℝ} (hr : 0 < r) :
    0 < volume (euclidBall x r : Set (Fin n → ℝ)) := by
  rw [PR1_volume_ball]
  exact ENNReal.mul_pos (pow_ne_zero _ (ENNReal.ofReal_pos.2 hr).ne') PR1_ballConst_pos.ne'

theorem PR1_volume_ball_center [Nonempty (Fin n)] (x : Fin n → ℝ) (r : ℝ) :
    volume (euclidBall x r : Set (Fin n → ℝ)) =
      volume (euclidBall (0 : Fin n → ℝ) r : Set (Fin n → ℝ)) := by
  rw [PR1_volume_ball, PR1_volume_ball]

theorem PR1_volume_ball_smul [Nonempty (Fin n)] (x : Fin n → ℝ) {c : ℝ} (hc : 0 ≤ c) (r : ℝ) :
    volume (euclidBall x (c * r) : Set (Fin n → ℝ)) =
      ENNReal.ofReal c ^ n * volume (euclidBall x r : Set (Fin n → ℝ)) := by
  rw [PR1_volume_ball, PR1_volume_ball, ENNReal.ofReal_mul hc, mul_pow, mul_assoc]

theorem PR1_ball_translate (x : Fin n → ℝ) (r : ℝ) :
    (fun y => y + x) ⁻¹' (euclidBall x r : Set (Fin n → ℝ)) =
      (euclidBall (0 : Fin n → ℝ) r : Set (Fin n → ℝ)) := by
  ext y
  change len (y + x - x) < r ↔ len (y - 0) < r
  simp

/-- The ball average as an integral over the centred ball. -/
theorem PR1_avg_eq [Nonempty (Fin n)] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (h : (Fin n → ℝ) → F)
    (x : Fin n → ℝ) (r : ℝ) :
    ⨍ y in (euclidBall x r : Set (Fin n → ℝ)), h y =
      (volume (euclidBall (0 : Fin n → ℝ) r : Set (Fin n → ℝ))).toReal⁻¹ •
        ∫ y in (euclidBall (0 : Fin n → ℝ) r : Set (Fin n → ℝ)), h (y + x) := by
  rw [setAverage_eq, measureReal_def, PR1_volume_ball_center, ← PR1_ball_translate x r,
    (measurePreserving_add_right volume x).setIntegral_preimage_emb
      (measurableEmbedding_addRight x)]

end PLaplace.Capacity

end PR1Balls

section PR1Translate

open MeasureTheory Filter Topology Set
open scoped ContDiff

namespace PLaplace.Capacity

variable {n : ℕ}

/-- The product integrand `(x, y) ↦ k (y + x) ψ x` is integrable for `k ∈ Lᵖ`, `ψ ∈ C_c`. -/
theorem PR1_integrable_prod [Nonempty (Fin n)] {p : ℝ} (hp : 1 < p) {k : (Fin n → ℝ) → ℝ}
    (hkm : StronglyMeasurable k) (hk : MemLp k (ENNReal.ofReal p) volume)
    {ψ : (Fin n → ℝ) → ℝ} (hψ : Continuous ψ) (hψc : HasCompactSupport ψ) (r : ℝ) :
    Integrable (fun z : (Fin n → ℝ) × (Fin n → ℝ) => k (z.2 + z.1) * ψ z.1)
      (volume.prod (volume.restrict (euclidBall (0 : Fin n → ℝ) r : Set (Fin n → ℝ)))) := by
  set B : Set (Fin n → ℝ) := (euclidBall (0 : Fin n → ℝ) r : Set (Fin n → ℝ))
  have : IsFiniteMeasure (volume.restrict B) :=
    isFiniteMeasure_restrict.2 (PR1_volume_ball_ne_top 0 r)
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨by simpa using hp.le⟩
  have hψq : MemLp ψ (ENNReal.ofReal p).conjExponent volume :=
    hψ.memLp_of_hasCompactSupport hψc
  have hsm : StronglyMeasurable (fun z : (Fin n → ℝ) × (Fin n → ℝ) => k (z.2 + z.1) * ψ z.1) :=
    (hkm.comp_measurable (measurable_snd.add measurable_fst)).mul
      (hψ.stronglyMeasurable.comp_measurable measurable_fst)
  have hkt : ∀ y : Fin n → ℝ, MemLp (fun x => k (y + x)) (ENNReal.ofReal p) volume :=
    fun y => hk.comp_measurePreserving (measurePreserving_add_left volume y)
  rw [integrable_prod_iff' hsm.aestronglyMeasurable]
  refine ⟨Eventually.of_forall fun y => ?_, ?_⟩
  · exact (hkt y).integrable_mul hψq
  · set C : ℝ := (eLpNorm k (ENNReal.ofReal p) volume *
      eLpNorm ψ (ENNReal.ofReal p).conjExponent volume).toReal
    refine Integrable.mono' (integrable_const C) hsm.norm.integral_prod_left'.aestronglyMeasurable
      (Eventually.of_forall fun y => ?_)
    have hm : AEStronglyMeasurable (fun x => k (y + x) * ψ x) volume :=
      (hsm.comp_measurable (measurable_id.prodMk measurable_const)).aestronglyMeasurable
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _),
      integral_norm_eq_lintegral_eNorm hm, ← eLpNorm_one_eq_lintegral_eNorm]
    refine ENNReal.toReal_mono (ENNReal.mul_ne_top hk.eLpNorm_ne_top hψq.eLpNorm_ne_top) ?_
    calc eLpNorm (fun x => k (y + x) * ψ x) 1 volume
        ≤ 1 * eLpNorm (fun x => k (y + x)) (ENNReal.ofReal p) volume *
            eLpNorm ψ (ENNReal.ofReal p).conjExponent volume :=
          eLpNorm_le_eLpNorm_mul_eLpNorm_of_norm (fun a b : ℝ => a * b) 1 continuous_mul
            (hkt y).aestronglyMeasurable hψq.aestronglyMeasurable
            (Eventually.of_forall fun x => by simp [norm_mul])
      _ = eLpNorm k (ENNReal.ofReal p) volume *
            eLpNorm ψ (ENNReal.ofReal p).conjExponent volume := by
          rw [one_mul]
          congr 1
          exact eLpNorm_comp_measurePreserving hkm.aestronglyMeasurable
            (measurePreserving_add_left volume y)
    exact hm

/-- Fubini for the ball average paired with a test function. -/
theorem PR1_integral_swap [Nonempty (Fin n)] {p : ℝ} (hp : 1 < p) {k : (Fin n → ℝ) → ℝ}
    (hkm : StronglyMeasurable k) (hk : MemLp k (ENNReal.ofReal p) volume)
    {ψ : (Fin n → ℝ) → ℝ} (hψ : Continuous ψ) (hψc : HasCompactSupport ψ) (r : ℝ) :
    ∫ x, (∫ y in (euclidBall (0 : Fin n → ℝ) r : Set (Fin n → ℝ)), k (y + x)) * ψ x =
      ∫ y in (euclidBall (0 : Fin n → ℝ) r : Set (Fin n → ℝ)), ∫ x, k (y + x) * ψ x := by
  have h := integral_integral_swap (f := fun x y => k (y + x) * ψ x)
    (PR1_integrable_prod hp hkm hk hψ hψc r)
  rw [← h]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  exact (integral_mul_const _ _).symm

/-- The integrability half of the Fubini identity. -/
theorem PR1_integrable_avg_mul [Nonempty (Fin n)] {p : ℝ} (hp : 1 < p) {k : (Fin n → ℝ) → ℝ}
    (hkm : StronglyMeasurable k) (hk : MemLp k (ENNReal.ofReal p) volume)
    {ψ : (Fin n → ℝ) → ℝ} (hψ : Continuous ψ) (hψc : HasCompactSupport ψ) (r : ℝ) :
    Integrable (fun x => (⨍ y in (euclidBall x r : Set (Fin n → ℝ)), k y) * ψ x) := by
  have h := (PR1_integrable_prod hp hkm hk hψ hψc r).integral_prod_left
  have h2 := h.const_mul
    (volume (euclidBall (0 : Fin n → ℝ) r : Set (Fin n → ℝ))).toReal⁻¹
  refine h2.congr (Eventually.of_forall fun x => ?_)
  simp only [PR1_avg_eq, smul_eq_mul, integral_mul_const]
  ring

/-- Translation of a weak-gradient identity. -/
theorem PR1_translate_identity {u : (Fin n → ℝ) → ℝ} {G : (Fin n → ℝ) → (Fin n → ℝ)}
    (hw : HasWeakGradient (⊤ : TopologicalSpace.Opens (Fin n → ℝ)) u G) (i : Fin n)
    {φ : (Fin n → ℝ) → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (y : Fin n → ℝ) :
    ∫ x, u (y + x) * fderiv ℝ φ x (Pi.single i 1) = -∫ x, G (y + x) i * φ x := by
  have hφ' : ContDiff ℝ ∞ (fun x => φ (x - y)) := hφ.comp (contDiff_id.sub contDiff_const)
  have hc' : HasCompactSupport (fun x => φ (x - y)) := hc.comp_homeomorph (Homeomorph.subRight y)
  obtain ⟨-, -, h⟩ := hw i (fun x => φ (x - y)) hφ' hc' (by simp)
  simp only [TopologicalSpace.Opens.coe_top, Measure.restrict_univ, fderiv_comp_sub] at h
  rw [← integral_sub_right_eq_self (fun x => u (y + x) * fderiv ℝ φ x (Pi.single i 1)) y,
    ← integral_sub_right_eq_self (fun x => G (y + x) i * φ x) y]
  simp only [add_sub_cancel]
  exact h

/-- The fixed-radius average of a whole-space jet is a jet, with the averaged gradient. -/
theorem PR1_hasWeakGradient_avg [Nonempty (Fin n)] {p : ℝ} (hp : 1 < p)
    {u : (Fin n → ℝ) → ℝ} {G : (Fin n → ℝ) → (Fin n → ℝ)} (hum : StronglyMeasurable u)
    (hu : MemLp u (ENNReal.ofReal p) volume) (hGm : ∀ i, StronglyMeasurable fun x => G x i)
    (hG : ∀ i, MemLp (fun x => G x i) (ENNReal.ofReal p) volume)
    (hw : HasWeakGradient (⊤ : TopologicalSpace.Opens (Fin n → ℝ)) u G) (r : ℝ) :
    HasWeakGradient (⊤ : TopologicalSpace.Opens (Fin n → ℝ))
      (fun x => ⨍ y in (euclidBall x r : Set (Fin n → ℝ)), u y)
      (fun x i => ⨍ y in (euclidBall x r : Set (Fin n → ℝ)), G y i) := by
  intro i φ hφ hc _
  simp only [TopologicalSpace.Opens.coe_top, Measure.restrict_univ]
  have hψ : Continuous (fun x => fderiv ℝ φ x (Pi.single i 1)) :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hψc : HasCompactSupport (fun x => fderiv ℝ φ x (Pi.single i 1)) :=
    hc.fderiv_apply ℝ _
  refine ⟨PR1_integrable_avg_mul hp hum hu hψ hψc r,
    PR1_integrable_avg_mul hp (hGm i) (hG i) hφ.continuous hc r, ?_⟩
  simp only [PR1_avg_eq, smul_eq_mul, mul_assoc, integral_const_mul]
  rw [PR1_integral_swap hp hum hu hψ hψc r,
    PR1_integral_swap hp (hGm i) (hG i) hφ.continuous hc r, ← mul_neg, ← integral_neg]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  exact PR1_translate_identity hw i hφ hc y

theorem PR1_hasWeakGradient_congr {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    {u u' : (Fin n → ℝ) → ℝ} {G G' : (Fin n → ℝ) → (Fin n → ℝ)} (h : HasWeakGradient Ω u G)
    (hu : u =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] u')
    (hG : G =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] G') : HasWeakGradient Ω u' G' := by
  intro i φ hφ hc hs
  obtain ⟨h1, h2, h3⟩ := h i φ hφ hc hs
  have e1 : (fun x => u x * fderiv ℝ φ x (Pi.single i 1)) =ᵐ[volume.restrict (Ω : Set _)]
      fun x => u' x * fderiv ℝ φ x (Pi.single i 1) := by
    filter_upwards [hu] with x hx
    rw [hx]
  have e2 : (fun x => G x i * φ x) =ᵐ[volume.restrict (Ω : Set _)] fun x => G' x i * φ x := by
    filter_upwards [hG] with x hx
    rw [hx]
  exact ⟨h1.congr e1, h2.congr e2, by rw [← integral_congr_ae e1, ← integral_congr_ae e2]; exact h3⟩

end PLaplace.Capacity

end PR1Translate

section PR1Elements

open MeasureTheory Filter Topology Set

namespace PLaplace.Capacity

variable {n : ℕ}

/-- The element of `W^{1,p}(ℝⁿ)` with a given value and gradient. -/
noncomputable def PR1_mk {p : ℝ} [Fact (1 ≤ p)] {v : (Fin n → ℝ) → ℝ}
    {H : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)}
    (hv : MemLp v (ENNReal.ofReal p)
      (volume.restrict ((⊤ : TopologicalSpace.Opens (Fin n → ℝ)) : Set (Fin n → ℝ))))
    (hH : MemLp H (ENNReal.ofReal p)
      (volume.restrict ((⊤ : TopologicalSpace.Opens (Fin n → ℝ)) : Set (Fin n → ℝ))))
    (hw : HasWeakGradient (⊤ : TopologicalSpace.Opens (Fin n → ℝ)) v (fun x i => H x i)) :
    SobolevSpace (⊤ : TopologicalSpace.Opens (Fin n → ℝ)) p :=
  ⟨WithLp.toLp (ENNReal.ofReal p) (hv.toLp v, hH.toLp H), by
    change HasWeakGradient _ (⇑(hv.toLp v)) (fun x i => (hH.toLp H) x i)
    refine PR1_hasWeakGradient_congr hw hv.coeFn_toLp.symm ?_
    filter_upwards [hH.coeFn_toLp] with x hx
    funext i
    rw [hx]⟩

theorem PR1_mk_value {p : ℝ} [Fact (1 ≤ p)] {v : (Fin n → ℝ) → ℝ}
    {H : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)}
    (hv : MemLp v (ENNReal.ofReal p)
      (volume.restrict ((⊤ : TopologicalSpace.Opens (Fin n → ℝ)) : Set (Fin n → ℝ))))
    (hH : MemLp H (ENNReal.ofReal p)
      (volume.restrict ((⊤ : TopologicalSpace.Opens (Fin n → ℝ)) : Set (Fin n → ℝ))))
    (hw : HasWeakGradient (⊤ : TopologicalSpace.Opens (Fin n → ℝ)) v (fun x i => H x i)) :
    (PR1_mk hv hH hw).value =ᵐ[volume] v := by
  have h := hv.coeFn_toLp
  simp only [TopologicalSpace.Opens.coe_top, Measure.restrict_univ] at h
  exact h

theorem PR1_mk_grad {p : ℝ} [Fact (1 ≤ p)] {v : (Fin n → ℝ) → ℝ}
    {H : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)}
    (hv : MemLp v (ENNReal.ofReal p)
      (volume.restrict ((⊤ : TopologicalSpace.Opens (Fin n → ℝ)) : Set (Fin n → ℝ))))
    (hH : MemLp H (ENNReal.ofReal p)
      (volume.restrict ((⊤ : TopologicalSpace.Opens (Fin n → ℝ)) : Set (Fin n → ℝ))))
    (hw : HasWeakGradient (⊤ : TopologicalSpace.Opens (Fin n → ℝ)) v (fun x i => H x i)) :
    (PR1_mk hv hH hw).grad =ᵐ[volume] H := by
  have h := hH.coeFn_toLp
  simp only [TopologicalSpace.Opens.coe_top, Measure.restrict_univ] at h
  exact h

/-- The jet of an element. -/
theorem PR1_jet {p : ℝ} [Fact (1 ≤ p)]
    (a : SobolevSpace (⊤ : TopologicalSpace.Opens (Fin n → ℝ)) p) :
    HasWeakGradient (⊤ : TopologicalSpace.Opens (Fin n → ℝ)) (⇑a.value)
      (fun x i => a.grad x i) := a.2

theorem PR1_restrict_top :
    (volume.restrict ((⊤ : TopologicalSpace.Opens (Fin n → ℝ)) : Set (Fin n → ℝ))) = volume := by
  simp

/-- `‖a‖ ^ p = ‖a.value‖ ^ p + ‖a.grad‖ ^ p`. -/
theorem PR1_norm_rpow {p : ℝ} [Fact (1 ≤ p)]
    (a : SobolevSpace (⊤ : TopologicalSpace.Opens (Fin n → ℝ)) p) :
    ‖a‖ ^ p = ‖a.value‖ ^ p + ‖a.grad‖ ^ p := by
  have hp : 0 < p := lt_of_lt_of_le zero_lt_one (Fact.out : 1 ≤ p)
  have hpr : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp.le
  have h := WithLp.prod_norm_eq_add (by rw [hpr]; exact hp) a.1
  rw [hpr] at h
  change ‖a.1‖ ^ p = _
  rw [h, ← Real.rpow_mul (by positivity), one_div_mul_cancel hp.ne', Real.rpow_one]
  rfl

/-- `ofReal (‖f‖ ^ p) = ∫⁻ ‖f‖ₑ ^ p` for an `Lᵖ` class on the whole space. -/
theorem PR1_ofReal_norm_rpow {E : Type*} [NormedAddCommGroup E] {p : ℝ} (hp : 0 < p)
    (f : Lp E (ENNReal.ofReal p)
      (volume.restrict ((⊤ : TopologicalSpace.Opens (Fin n → ℝ)) : Set (Fin n → ℝ)))) :
    ENNReal.ofReal (‖f‖ ^ p) = ∫⁻ x, ‖f x‖ₑ ^ p := by
  have hpr : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp.le
  rw [Lp.norm_def, ENNReal.toReal_rpow, ENNReal.ofReal_toReal
    (ENNReal.rpow_ne_top_of_nonneg hp.le (Lp.eLpNorm_ne_top _)),
    eLpNorm_eq_eLpNorm' (by simpa using hp) ENNReal.ofReal_ne_top (Lp.aestronglyMeasurable _),
    hpr,
    ← lintegral_rpow_eNorm_eq_rpow_eLpNorm' hp]
  exact congrArg (fun μ => ∫⁻ x, ‖f x‖ₑ ^ p ∂μ) PR1_restrict_top

end PLaplace.Capacity

end PR1Elements

section PR1Maximal

open MeasureTheory Filter Topology Set

namespace PLaplace.Capacity

variable {n : ℕ}

/-- The centred ball average `A_r g x`. -/
noncomputable def PR1_A (r : ℝ) (g : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : ℝ :=
  ⨍ y in (euclidBall x r : Set (Fin n → ℝ)), g y

/-- The maximal function over the radii `ρ 0, …, ρ N`. -/
noncomputable def PR1_T (ρ : ℕ → ℝ) (g : (Fin n → ℝ) → ℝ) : ℕ → (Fin n → ℝ) → ℝ
  | 0 => PR1_A (ρ 0) g
  | N + 1 => fun x => max (PR1_T ρ g N x) (PR1_A (ρ (N + 1)) g x)

theorem PR1_T_ge (ρ : ℕ → ℝ) (g : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    ∀ N k, k ≤ N → PR1_A (ρ k) g x ≤ PR1_T ρ g N x
  | 0, k, hk => by rw [Nat.le_zero.1 hk]; exact le_rfl
  | N + 1, k, hk => by
    rcases Nat.lt_or_eq_of_le hk with hk | rfl
    · exact (PR1_T_ge ρ g x N k (Nat.lt_succ_iff.1 hk)).trans (le_max_left _ _)
    · exact le_max_right _ _

theorem PR1_T_exists (ρ : ℕ → ℝ) (g : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    ∀ N, ∃ k ≤ N, PR1_T ρ g N x = PR1_A (ρ k) g x
  | 0 => ⟨0, le_rfl, rfl⟩
  | N + 1 => by
    obtain ⟨k, hk, h⟩ := PR1_T_exists ρ g x N
    change ∃ k ≤ N + 1, max (PR1_T ρ g N x) (PR1_A (ρ (N + 1)) g x) = _
    rcases le_total (PR1_T ρ g N x) (PR1_A (ρ (N + 1)) g x) with h' | h'
    · exact ⟨N + 1, le_rfl, max_eq_right h'⟩
    · exact ⟨k, hk.trans (Nat.le_succ N), (max_eq_left h').trans h⟩

theorem PR1_A_stronglyMeasurable [Nonempty (Fin n)] {g : (Fin n → ℝ) → ℝ}
    (hg : StronglyMeasurable g) (r : ℝ) : StronglyMeasurable (PR1_A r g) := by
  have h : StronglyMeasurable fun x : Fin n → ℝ =>
      ∫ y in (euclidBall (0 : Fin n → ℝ) r : Set (Fin n → ℝ)), g (y + x) :=
    StronglyMeasurable.integral_prod_right'
      (f := fun z : (Fin n → ℝ) × (Fin n → ℝ) => g (z.2 + z.1))
      (hg.comp_measurable (measurable_snd.add measurable_fst))
  have h2 := h.const_smul
    (volume (euclidBall (0 : Fin n → ℝ) r : Set (Fin n → ℝ))).toReal⁻¹
  have he : PR1_A r g = (volume (euclidBall (0 : Fin n → ℝ) r : Set (Fin n → ℝ))).toReal⁻¹ •
      fun x : Fin n → ℝ => ∫ y in (euclidBall (0 : Fin n → ℝ) r : Set (Fin n → ℝ)), g (y + x) := by
    funext x
    simp only [PR1_A, PR1_avg_eq, Pi.smul_apply]
  rw [he]
  exact h2

theorem PR1_T_measurable [Nonempty (Fin n)] (ρ : ℕ → ℝ) {g : (Fin n → ℝ) → ℝ}
    (hg : StronglyMeasurable g) : ∀ N, Measurable (PR1_T ρ g N)
  | 0 => (PR1_A_stronglyMeasurable hg _).measurable
  | N + 1 => (PR1_T_measurable ρ hg N).max (PR1_A_stronglyMeasurable hg _).measurable

theorem PR1_A_nonneg {g : (Fin n → ℝ) → ℝ} (hg : ∀ y, 0 ≤ g y) (r : ℝ) (x : Fin n → ℝ) :
    0 ≤ PR1_A r g x := by
  unfold PR1_A
  rw [setAverage_eq, smul_eq_mul]
  exact mul_nonneg (inv_nonneg.2 measureReal_nonneg) (setIntegral_nonneg
    (measurableSet_euclidBall x r) fun y _ => hg y)

theorem PR1_T_nonneg (ρ : ℕ → ℝ) {g : (Fin n → ℝ) → ℝ} (hg : ∀ y, 0 ≤ g y) (N : ℕ)
    (x : Fin n → ℝ) : 0 ≤ PR1_T ρ g N x :=
  (PR1_A_nonneg hg (ρ 0) x).trans (PR1_T_ge ρ g x N 0 (Nat.zero_le N))

/-- Splitting at height `s`: `A_r g ≤ A_r (g 1_{g > s}) + s`. -/
theorem PR1_A_le_split [Nonempty (Fin n)] {g : (Fin n → ℝ) → ℝ} (hgm : Measurable g)
    (hgi : ∀ (x : Fin n → ℝ) (r : ℝ), IntegrableOn g (euclidBall x r : Set (Fin n → ℝ)) volume)
    {r : ℝ}
    (hr : 0 < r) {s : ℝ} (hs : 0 ≤ s) (x : Fin n → ℝ) :
    PR1_A r g x ≤ PR1_A r ({y | s < g y}.indicator g) x + s := by
  unfold PR1_A
  set B : Set (Fin n → ℝ) := (euclidBall x r : Set (Fin n → ℝ))
  have hB : MeasurableSet B := measurableSet_euclidBall x r
  have hV : 0 < volume.real B :=
    ENNReal.toReal_pos (PR1_volume_ball_pos x hr).ne' (PR1_volume_ball_ne_top x r)
  have hmeas : MeasurableSet {y | s < g y} := measurableSet_lt measurable_const hgm
  have hind : IntegrableOn ({y | s < g y}.indicator g) B volume :=
    (hgi x r).indicator hmeas
  have hle : ∫ y in B, g y ≤ ∫ y in B, ({y | s < g y}.indicator g y + s) := by
    refine setIntegral_mono (hgi x r) (hind.add (integrableOn_const
      (PR1_volume_ball_ne_top x r))) fun y => ?_
    by_cases h : s < g y
    · rw [indicator_of_mem (show y ∈ {y | s < g y} from h)]
      linarith
    · rw [indicator_of_notMem (show y ∉ {y | s < g y} from h)]
      linarith [not_lt.1 h]
  rw [integral_add hind (integrableOn_const (PR1_volume_ball_ne_top x r)),
    setIntegral_const, smul_eq_mul] at hle
  rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul]
  calc (volume.real B)⁻¹ * ∫ y in B, g y
      ≤ (volume.real B)⁻¹ * ((∫ y in B, {y | s < g y}.indicator g y) + volume.real B * s) :=
        mul_le_mul_of_nonneg_left hle (inv_nonneg.2 hV.le)
    _ = _ := by field_simp

theorem PR1_T_le_split [Nonempty (Fin n)] {ρ : ℕ → ℝ} (hρ : ∀ k, 0 < ρ k)
    {g : (Fin n → ℝ) → ℝ} (hgm : Measurable g)
    (hgi : ∀ (x : Fin n → ℝ) (r : ℝ), IntegrableOn g (euclidBall x r : Set (Fin n → ℝ)) volume)
    {s : ℝ}
    (hs : 0 ≤ s) (x : Fin n → ℝ) :
    ∀ N, PR1_T ρ g N x ≤ PR1_T ρ ({y | s < g y}.indicator g) N x + s
  | 0 => PR1_A_le_split hgm hgi (hρ 0) hs x
  | N + 1 => by
    change max _ _ ≤ max _ _ + s
    rw [← max_add_add_right]
    exact max_le_max (PR1_T_le_split hρ hgm hgi hs x N)
      (PR1_A_le_split hgm hgi (hρ _) hs x)

/-- A large average controls the measure of its ball. -/
theorem PR1_lt_avg [Nonempty (Fin n)] {h : (Fin n → ℝ) → ℝ} (hh0 : ∀ y, 0 ≤ h y)
    (hhm : Measurable h) {x : Fin n → ℝ} {r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    (hl : s < PR1_A r h x) :
    ENNReal.ofReal s * volume (euclidBall x r : Set (Fin n → ℝ)) ≤
      ∫⁻ y in (euclidBall x r : Set (Fin n → ℝ)), ENNReal.ofReal (h y) := by
  set B : Set (Fin n → ℝ) := (euclidBall x r : Set (Fin n → ℝ))
  have hV : 0 < volume.real B :=
    ENNReal.toReal_pos (PR1_volume_ball_pos x hr).ne' (PR1_volume_ball_ne_top x r)
  unfold PR1_A at hl
  rw [setAverage_eq, smul_eq_mul, lt_inv_mul_iff₀ hV,
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hh0)
      hhm.aestronglyMeasurable] at hl
  by_cases hI : ∫⁻ y in B, ENNReal.ofReal (h y) = ⊤
  · rw [hI]
    exact le_top
  calc ENNReal.ofReal s * volume B = ENNReal.ofReal (s * volume.real B) := by
        rw [ENNReal.ofReal_mul hs.le, measureReal_def,
          ENNReal.ofReal_toReal (PR1_volume_ball_ne_top x r)]
    _ ≤ ENNReal.ofReal (∫⁻ y in B, ENNReal.ofReal (h y)).toReal :=
        ENNReal.ofReal_le_ofReal (by linarith)
    _ = _ := ENNReal.ofReal_toReal hI

/-- Weak type `(1,1)` of the finite maximal function (Vitali covering). -/
theorem PR1_weak11 [Nonempty (Fin n)] {ρ : ℕ → ℝ} (hρ : ∀ k, 0 < ρ k)
    {h : (Fin n → ℝ) → ℝ} (hh0 : ∀ y, 0 ≤ h y) (hhm : Measurable h) (N : ℕ) {s : ℝ}
    (hs : 0 < s) :
    volume {x | s < PR1_T ρ h N x} ≤
      3 ^ n * (ENNReal.ofReal s)⁻¹ * ∫⁻ y, ENNReal.ofReal (h y) := by
  set S := {x | s < PR1_T ρ h N x}
  have hex : ∀ x ∈ S, ∃ k, k ≤ N ∧ s < PR1_A (ρ k) h x := by
    intro x hx
    obtain ⟨k, hk, he⟩ := PR1_T_exists ρ h x N
    exact ⟨k, hk, he ▸ hx⟩
  choose! k hk using hex
  set δ : (Fin n → ℝ) → ℝ := fun x => ρ (k x)
  set B : (Fin n → ℝ) → Set (Fin n → ℝ) := fun x => (euclidBall x (δ x) : Set (Fin n → ℝ))
  have hδR : ∀ x ∈ S, δ x ≤ ∑ j ∈ Finset.range (N + 1), ρ j := fun x hx =>
    Finset.single_le_sum (fun j _ => (hρ j).le)
      (Finset.mem_range.2 (Nat.lt_succ_of_le (hk x hx).1))
  have hcen : ∀ x, x ∈ B x := fun x => by
    change len (x - x) < δ x
    rw [PR1_len_self]
    exact hρ (k x)
  obtain ⟨u, huS, hud, hcov⟩ := Vitali.exists_disjoint_subfamily_covering_enlargement B S δ 2
    one_lt_two (fun x _ => (hρ (k x)).le) _ hδR (fun x _ => ⟨x, hcen x⟩)
  have hu : u.Countable := hud.countable_of_isOpen (fun x _ => (euclidBall x (δ x)).isOpen)
    fun x _ => ⟨x, hcen x⟩
  have : Countable u := hu.to_subtype
  -- covering by the tripled balls
  have hsub : S ⊆ ⋃ b ∈ u, (euclidBall b (3 * δ b) : Set (Fin n → ℝ)) := by
    intro a ha
    obtain ⟨b, hb, ⟨z, hza, hzb⟩, hab⟩ := hcov a ha
    refine mem_biUnion hb ?_
    change len (a - b) < 3 * δ b
    have h1 : len (a - z) < δ a := by
      rw [PLaplace.len_sub_comm]
      exact hza
    have h2 : len (z - b) < δ b := hzb
    calc len (a - b) = len ((a - z) + (z - b)) := by rw [sub_add_sub_cancel]
      _ ≤ len (a - z) + len (z - b) := PLaplace.len_add_le _ _
      _ < 3 * δ b := by linarith
  -- each selected ball has large average
  have hball : ∀ b ∈ u, volume (B b) ≤
      (ENNReal.ofReal s)⁻¹ * ∫⁻ y in B b, ENNReal.ofReal (h y) := by
    intro b hb
    have := PR1_lt_avg hh0 hhm (hρ (k b)) hs (hk b (huS hb)).2
    have h0 : ENNReal.ofReal s ≠ 0 := (ENNReal.ofReal_pos.2 hs).ne'
    calc volume (B b) = (ENNReal.ofReal s)⁻¹ * (ENNReal.ofReal s * volume (B b)) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel h0 ENNReal.ofReal_ne_top, one_mul]
      _ ≤ _ := by gcongr
  calc volume S ≤ volume (⋃ b ∈ u, (euclidBall b (3 * δ b) : Set (Fin n → ℝ))) :=
        measure_mono hsub
    _ ≤ ∑' b : u, volume (euclidBall (b : Fin n → ℝ) (3 * δ b) : Set (Fin n → ℝ)) :=
        measure_biUnion_le volume hu _
    _ = ∑' b : u, 3 ^ n * volume (B b) := by
        refine tsum_congr fun b => ?_
        rw [PR1_volume_ball_smul _ (by norm_num : (0 : ℝ) ≤ 3)]
        simp [B]
    _ ≤ ∑' b : u, 3 ^ n * ((ENNReal.ofReal s)⁻¹ * ∫⁻ y in B b, ENNReal.ofReal (h y)) :=
        tsum_le_tsum fun b => by gcongr; exact hball b b.2
    _ = 3 ^ n * (ENNReal.ofReal s)⁻¹ * ∑' b : u, ∫⁻ y in B b, ENNReal.ofReal (h y) := by
        rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_left, mul_assoc]
    _ = 3 ^ n * (ENNReal.ofReal s)⁻¹ * ∫⁻ y in ⋃ b : u, B b, ENNReal.ofReal (h y) := by
        rw [lintegral_iUnion (fun b => measurableSet_euclidBall _ _) (hud.subtype _ _)]
    _ ≤ 3 ^ n * (ENNReal.ofReal s)⁻¹ * ∫⁻ y, ENNReal.ofReal (h y) :=
        by gcongr; exact Measure.restrict_le_self

/-- `∫⁻_{(0,a)} t ^ (p - 2) = a ^ (p - 1) / (p - 1)`. -/
theorem PR1_lintegral_rpow_Ioo {p : ℝ} (hp : 1 < p) {a : ℝ} (ha : 0 ≤ a) :
    ∫⁻ t in Ioo 0 a, ENNReal.ofReal (t ^ (p - 2)) = ENNReal.ofReal (a ^ (p - 1) / (p - 1)) := by
  have hint : IntegrableOn (fun t : ℝ => t ^ (p - 2)) (Ioc 0 a) :=
    (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < p - 2)).1
  rw [← ofReal_integral_eq_lintegral_ofReal (hint.mono_set Ioo_subset_Ioc_self)
    (ae_restrict_of_forall_mem measurableSet_Ioo fun t ht => Real.rpow_nonneg ht.1.le _)]
  congr 1
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ha,
    integral_rpow (Or.inl (by linarith))]
  have : p - 2 + 1 = p - 1 := by ring
  rw [this, Real.zero_rpow (by linarith), sub_zero]

theorem PR1_ennreal_alg {p t : ℝ} (ht : 0 < t) :
    (ENNReal.ofReal (t / 2))⁻¹ * ENNReal.ofReal (t ^ (p - 1)) =
      2 * ENNReal.ofReal (t ^ (p - 2)) := by
  rw [← ENNReal.ofReal_inv_of_pos (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  have h : (t / 2)⁻¹ * t ^ (p - 1) = 2 * t ^ (p - 2) := by
    have : t ^ (p - 1) = t ^ (p - 2) * t := by
      rw [show p - 1 = (p - 2) + 1 by ring, Real.rpow_add ht, Real.rpow_one]
    rw [this]
    field_simp
  rw [h, ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]

theorem PR1_integrableOn_ball [Nonempty (Fin n)] {p : ℝ} (hp : 1 ≤ p) {g : (Fin n → ℝ) → ℝ}
    (hg : MemLp g (ENNReal.ofReal p) volume) (x : Fin n → ℝ) (r : ℝ) :
    IntegrableOn g (euclidBall x r : Set (Fin n → ℝ)) volume := by
  have : IsFiniteMeasure (volume.restrict (euclidBall x r : Set (Fin n → ℝ))) :=
    isFiniteMeasure_restrict.2 (PR1_volume_ball_ne_top x r)
  exact (hg.restrict _).integrable (ENNReal.one_le_ofReal.2 hp)

/-- Strong type `(p,p)` of the finite maximal function, uniformly in `N`. -/
theorem PR1_strong [Nonempty (Fin n)] {ρ : ℕ → ℝ} (hρ : ∀ k, 0 < ρ k) {p : ℝ} (hp : 1 < p)
    {g : (Fin n → ℝ) → ℝ} (hg0 : ∀ y, 0 ≤ g y) (hgm : Measurable g)
    (hg : MemLp g (ENNReal.ofReal p) volume) (N : ℕ) :
    ∫⁻ x, ENNReal.ofReal (PR1_T ρ g N x ^ p) ≤
      ENNReal.ofReal p * 3 ^ n * 2 * ENNReal.ofReal (2 ^ (p - 1) / (p - 1)) *
        ∫⁻ y, ENNReal.ofReal (g y ^ p) := by
  have hp0 : 0 < p := by linarith
  have hgi := PR1_integrableOn_ball hp.le hg
  set F : ℝ → (Fin n → ℝ) → ENNReal := fun t y =>
    {q : ℝ × (Fin n → ℝ) | q.1 / 2 < g q.2}.indicator
      (fun q => ENNReal.ofReal (g q.2) * ENNReal.ofReal (q.1 ^ (p - 2))) (t, y)
  have hFm : Measurable (Function.uncurry F) := by
    refine Measurable.indicator ?_ (measurableSet_lt (measurable_fst.div_const 2)
      (hgm.comp measurable_snd))
    exact (ENNReal.measurable_ofReal.comp (hgm.comp measurable_snd)).mul
      (ENNReal.measurable_ofReal.comp (measurable_fst.pow_const _))
  -- the pointwise layer bound
  have hlayer : ∀ t ∈ Ioi (0 : ℝ), volume {x | t < PR1_T ρ g N x} *
      ENNReal.ofReal (t ^ (p - 1)) ≤ 3 ^ n * 2 * ∫⁻ y, F t y := by
    intro t ht
    have ht : 0 < t := ht
    set gt : (Fin n → ℝ) → ℝ := {y | t / 2 < g y}.indicator g
    have hgt0 : ∀ y, 0 ≤ gt y := fun y => by
      simp only [gt, indicator]
      split_ifs
      · exact hg0 y
      · exact le_rfl
    have hgtm : Measurable gt := hgm.indicator (measurableSet_lt measurable_const hgm)
    have hsub : {x | t < PR1_T ρ g N x} ⊆ {x | t / 2 < PR1_T ρ gt N x} := by
      intro x hx
      have := PR1_T_le_split hρ hgm hgi (by linarith : 0 ≤ t / 2) x N
      change t / 2 < PR1_T ρ gt N x
      have hx' : t < PR1_T ρ g N x := hx
      linarith
    have hw := PR1_weak11 hρ hgt0 hgtm N (by linarith : 0 < t / 2)
    have hF : ∀ y, ENNReal.ofReal (gt y) * ENNReal.ofReal (t ^ (p - 2)) = F t y := by
      intro y
      simp only [F, gt, indicator, mem_ofPred_eq]
      split_ifs <;> simp
    calc volume {x | t < PR1_T ρ g N x} * ENNReal.ofReal (t ^ (p - 1))
        ≤ 3 ^ n * (ENNReal.ofReal (t / 2))⁻¹ * (∫⁻ y, ENNReal.ofReal (gt y)) *
            ENNReal.ofReal (t ^ (p - 1)) := by
          gcongr
          exact (measure_mono hsub).trans hw
      _ = 3 ^ n * (∫⁻ y, ENNReal.ofReal (gt y)) *
            ((ENNReal.ofReal (t / 2))⁻¹ * ENNReal.ofReal (t ^ (p - 1))) := by ring
      _ = 3 ^ n * 2 * ((∫⁻ y, ENNReal.ofReal (gt y)) * ENNReal.ofReal (t ^ (p - 2))) := by
          rw [PR1_ennreal_alg ht]
          ring
      _ = 3 ^ n * 2 * ∫⁻ y, F t y := by
          rw [← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
          simp only [hF]
  -- the inner integral in `t`
  have hinner : ∀ y, ∫⁻ t in Ioi (0 : ℝ), F t y =
      ENNReal.ofReal (2 ^ (p - 1) / (p - 1)) * ENNReal.ofReal (g y ^ p) := by
    intro y
    have h1 : ∀ t, F t y = (Iio (2 * g y)).indicator
        (fun t => ENNReal.ofReal (g y) * ENNReal.ofReal (t ^ (p - 2))) t := by
      intro t
      simp only [F, indicator, mem_ofPred_eq, mem_Iio]
      split_ifs with h h' h' <;> first | rfl | (exfalso; linarith)
    simp_rw [h1]
    rw [lintegral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
      Iio_inter_Ioi, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      PR1_lintegral_rpow_Ioo hp (by linarith [hg0 y]),
      ← ENNReal.ofReal_mul (hg0 y)]
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [Real.mul_rpow (by norm_num) (hg0 y)]
    have : g y ^ p = g y ^ (1 : ℝ) * g y ^ (p - 1) := by
      rw [← Real.rpow_add' (hg0 y) (by linarith)]
      ring_nf
    rw [this, Real.rpow_one]
    ring
  calc ∫⁻ x, ENNReal.ofReal (PR1_T ρ g N x ^ p)
      = ENNReal.ofReal p * ∫⁻ t in Ioi 0, volume {x | t < PR1_T ρ g N x} *
          ENNReal.ofReal (t ^ (p - 1)) :=
        lintegral_rpow_eq_lintegral_meas_lt_mul volume
          (Eventually.of_forall (PR1_T_nonneg ρ hg0 N))
          (PR1_T_measurable ρ hgm.stronglyMeasurable N).aemeasurable hp0
    _ ≤ ENNReal.ofReal p * ∫⁻ t in Ioi 0, 3 ^ n * 2 * ∫⁻ y, F t y := by
        gcongr 1
        exact lintegral_mono_ae ((ae_restrict_iff' measurableSet_Ioi).2
          (Eventually.of_forall hlayer))
    _ = ENNReal.ofReal p * (3 ^ n * 2 * ∫⁻ y, ∫⁻ t in Ioi 0, F t y) := by
        rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top (ENNReal.pow_ne_top (by simp))
          (by simp)), lintegral_lintegral_swap hFm.aemeasurable]
    _ = ENNReal.ofReal p * 3 ^ n * 2 * ENNReal.ofReal (2 ^ (p - 1) / (p - 1)) *
          ∫⁻ y, ENNReal.ofReal (g y ^ p) := by
        simp_rw [hinner]
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        ring

/-- A nonnegative function with `∫ g ^ p < ∞` lies in `Lᵖ`. -/
theorem PR1_memLp_of_lintegral {p : ℝ} (hp : 0 < p) {g : (Fin n → ℝ) → ℝ} (hg0 : ∀ y, 0 ≤ g y)
    (hgm : AEStronglyMeasurable g volume) (h : ∫⁻ y, ENNReal.ofReal (g y ^ p) < ⊤) :
    MemLp g (ENNReal.ofReal p) volume := by
  rw [memLp_iff, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (by simpa using hp)
    ENNReal.ofReal_ne_top hgm, ENNReal.toReal_ofReal hp.le]
  have e : ∀ y, ‖g y‖ₑ ^ p = ENNReal.ofReal (g y ^ p) := fun y => by
    rw [Real.eNorm_eq_ofReal (hg0 y), ENNReal.ofReal_rpow_of_nonneg (hg0 y) hp.le]
  simp_rw [e]
  exact h

/-- `∫⁻ ‖f‖ₑ ^ p = ∫⁻ ofReal (‖f‖ ^ p)`. -/
theorem PR1_lintegral_enorm_rpow {E : Type*} [NormedAddCommGroup E] {p : ℝ} (hp : 0 < p)
    (f : (Fin n → ℝ) → E) :
    ∫⁻ x, ‖f x‖ₑ ^ p = ∫⁻ x, ENNReal.ofReal (‖f x‖ ^ p) := by
  congr 1 with x
  rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le]

theorem PR1_integrableOn_ball' [Nonempty (Fin n)] {E : Type*} [NormedAddCommGroup E] {p : ℝ}
    (hp : 1 ≤ p) {g : (Fin n → ℝ) → E} (hg : MemLp g (ENNReal.ofReal p) volume)
    (x : Fin n → ℝ) (r : ℝ) :
    IntegrableOn g (euclidBall x r : Set (Fin n → ℝ)) volume := by
  have : IsFiniteMeasure (volume.restrict (euclidBall x r : Set (Fin n → ℝ))) :=
    isFiniteMeasure_restrict.2 (PR1_volume_ball_ne_top x r)
  exact (hg.restrict _).integrable (ENNReal.one_le_ofReal.2 hp)

/-- The norm of an average is at most the average of the norm. -/
theorem PR1_norm_avg_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (H : (Fin n → ℝ) → E) (x : Fin n → ℝ) (r : ℝ) :
    ‖⨍ y in (euclidBall x r : Set (Fin n → ℝ)), H y‖ ≤ PR1_A r (fun y => ‖H y‖) x := by
  unfold PR1_A
  rw [setAverage_eq, setAverage_eq, norm_smul, smul_eq_mul, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.2 measureReal_nonneg)]
  exact mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _)
    (inv_nonneg.2 measureReal_nonneg)

/-- Averages are monotone in an a.e. larger locally integrable integrand. -/
theorem PR1_A_mono [Nonempty (Fin n)] {g₁ g₂ : (Fin n → ℝ) → ℝ} (h : ∀ᵐ y, g₁ y ≤ g₂ y)
    (h₁ : ∀ (x : Fin n → ℝ) (r : ℝ), IntegrableOn g₁ (euclidBall x r : Set (Fin n → ℝ)) volume)
    (h₂ : ∀ (x : Fin n → ℝ) (r : ℝ), IntegrableOn g₂ (euclidBall x r : Set (Fin n → ℝ)) volume)
    (r : ℝ) (x : Fin n → ℝ) : PR1_A r g₁ x ≤ PR1_A r g₂ x := by
  unfold PR1_A
  rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (setIntegral_mono_ae (h₁ x r) (h₂ x r) h)
    (inv_nonneg.2 measureReal_nonneg)

theorem PR1_A_congr {g₁ g₂ : (Fin n → ℝ) → ℝ} (h : g₁ =ᵐ[volume] g₂) (r : ℝ)
    (x : Fin n → ℝ) : PR1_A r g₁ x = PR1_A r g₂ x := by
  unfold PR1_A
  rw [setAverage_eq, setAverage_eq, setIntegral_congr_ae (measurableSet_euclidBall x r)
    (h.mono fun y hy _ => hy)]

theorem PR1_T_mono [Nonempty (Fin n)] (ρ : ℕ → ℝ) {g₁ g₂ : (Fin n → ℝ) → ℝ}
    (h : ∀ᵐ y, g₁ y ≤ g₂ y)
    (h₁ : ∀ (x : Fin n → ℝ) (r : ℝ), IntegrableOn g₁ (euclidBall x r : Set (Fin n → ℝ)) volume)
    (h₂ : ∀ (x : Fin n → ℝ) (r : ℝ), IntegrableOn g₂ (euclidBall x r : Set (Fin n → ℝ)) volume)
    (x : Fin n → ℝ) : ∀ N, PR1_T ρ g₁ N x ≤ PR1_T ρ g₂ N x
  | 0 => PR1_A_mono h h₁ h₂ _ x
  | N + 1 => max_le_max (PR1_T_mono ρ h h₁ h₂ x N) (PR1_A_mono h h₁ h₂ _ x)

theorem PR1_T_congr (ρ : ℕ → ℝ) {g₁ g₂ : (Fin n → ℝ) → ℝ} (h : g₁ =ᵐ[volume] g₂)
    (x : Fin n → ℝ) : ∀ N, PR1_T ρ g₁ N x = PR1_T ρ g₂ N x
  | 0 => PR1_A_congr h _ x
  | N + 1 => by
    change max _ _ = max _ _
    rw [PR1_T_congr ρ h x N, PR1_A_congr h _ x]

/-- The finite maximal function of an `Lᵖ` function is in `Lᵖ`, with the uniform bound. -/
theorem PR1_T_memLp [Nonempty (Fin n)] {ρ : ℕ → ℝ} (hρ : ∀ k, 0 < ρ k) {p : ℝ} (hp : 1 < p)
    {g : (Fin n → ℝ) → ℝ} (hg0 : ∀ y, 0 ≤ g y) (hgm : Measurable g)
    (hg : MemLp g (ENNReal.ofReal p) volume) (N : ℕ) :
    MemLp (PR1_T ρ g N) (ENNReal.ofReal p) volume := by
  have hp0 : 0 < p := by linarith
  refine PR1_memLp_of_lintegral hp0 (PR1_T_nonneg ρ hg0 N)
    (PR1_T_measurable ρ hgm.stronglyMeasurable N).aestronglyMeasurable
    (lt_of_le_of_lt (PR1_strong hρ hp hg0 hgm hg N) ?_)
  have hfin : ∫⁻ y, ENNReal.ofReal (g y ^ p) < ⊤ := by
    have h := hg.eLpNorm_lt_top
    rw [eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (by simpa using hp0)
      ENNReal.ofReal_ne_top hgm.aestronglyMeasurable, ENNReal.toReal_ofReal hp0.le] at h
    have e : ∀ y, ‖g y‖ₑ ^ p = ENNReal.ofReal (g y ^ p) := fun y => by
      rw [Real.eNorm_eq_ofReal (hg0 y), ENNReal.ofReal_rpow_of_nonneg (hg0 y) hp0.le]
    simp_rw [e] at h
    exact h
  refine ENNReal.mul_lt_top ?_ hfin
  refine ENNReal.mul_lt_top (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (ENNReal.pow_lt_top (by simp))) (by simp)) ENNReal.ofReal_lt_top

end PLaplace.Capacity

end PR1Maximal

section PR1Jets

open MeasureTheory Filter Topology Set

namespace PLaplace.Capacity

variable {n : ℕ}

/-- A whole-space jet: value and Euclidean gradient in `Lᵖ` with the weak-gradient identity. -/
def PR1_J (p : ℝ) (v : (Fin n → ℝ) → ℝ) (H : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)) : Prop :=
  MemLp v (ENNReal.ofReal p) volume ∧ MemLp H (ENNReal.ofReal p) volume ∧
    HasWeakGradient (⊤ : TopologicalSpace.Opens (Fin n → ℝ)) v (fun x i => H x i)

theorem PR1_J_elem {p : ℝ} [Fact (1 ≤ p)]
    (a : SobolevSpace (⊤ : TopologicalSpace.Opens (Fin n → ℝ)) p) :
    PR1_J p (⇑a.value) (⇑a.grad) :=
  ⟨(Lp.memLp a.value).mono_measure PR1_restrict_top.symm.le,
    (Lp.memLp a.grad).mono_measure PR1_restrict_top.symm.le, PR1_jet a⟩

/-- The element of a jet. -/
noncomputable def PR1_Jmk {p : ℝ} [Fact (1 ≤ p)] {v : (Fin n → ℝ) → ℝ}
    {H : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)} (h : PR1_J p v H) :
    SobolevSpace (⊤ : TopologicalSpace.Opens (Fin n → ℝ)) p :=
  PR1_mk (by rw [PR1_restrict_top]; exact h.1) (by rw [PR1_restrict_top]; exact h.2.1) h.2.2

theorem PR1_Jmk_value {p : ℝ} [Fact (1 ≤ p)] {v : (Fin n → ℝ) → ℝ}
    {H : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)} (h : PR1_J p v H) :
    (PR1_Jmk h).value =ᵐ[volume] v := PR1_mk_value _ _ _

theorem PR1_Jmk_grad {p : ℝ} [Fact (1 ≤ p)] {v : (Fin n → ℝ) → ℝ}
    {H : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)} (h : PR1_J p v H) :
    (PR1_Jmk h).grad =ᵐ[volume] H := PR1_mk_grad _ _ _

theorem PR1_J_add {p : ℝ} {v₁ v₂ : (Fin n → ℝ) → ℝ}
    {H₁ H₂ : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)} (h₁ : PR1_J p v₁ H₁)
    (h₂ : PR1_J p v₂ H₂) : PR1_J p (fun x => v₁ x + v₂ x) (fun x => H₁ x + H₂ x) := by
  refine ⟨h₁.1.add h₂.1, h₁.2.1.add h₂.2.1, ?_⟩
  intro i φ hφ hc hs
  obtain ⟨a₁, b₁, c₁⟩ := h₁.2.2 i φ hφ hc hs
  obtain ⟨a₂, b₂, c₂⟩ := h₂.2.2 i φ hφ hc hs
  refine ⟨?_, ?_, ?_⟩
  · simp only [add_mul]
    exact a₁.add a₂
  · simp only [PiLp.add_apply, add_mul]
    exact b₁.add b₂
  · simp only [PiLp.add_apply, add_mul]
    rw [integral_add a₁ a₂, integral_add b₁ b₂, c₁, c₂]
    ring

theorem PR1_J_smul {p : ℝ} {v : (Fin n → ℝ) → ℝ}
    {H : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)} (h : PR1_J p v H) (c : ℝ) :
    PR1_J p (fun x => c * v x) (fun x => c • H x) := by
  refine ⟨h.1.const_mul c, h.2.1.const_smul c, ?_⟩
  intro i φ hφ hc hs
  obtain ⟨a, b, e⟩ := h.2.2 i φ hφ hc hs
  refine ⟨?_, ?_, ?_⟩
  · simpa only [mul_assoc] using a.const_mul c
  · simpa only [PiLp.smul_apply, smul_eq_mul, mul_assoc] using b.const_mul c
  · simp only [PiLp.smul_apply, smul_eq_mul, mul_assoc]
    rw [integral_const_mul, integral_const_mul, e]
    ring

theorem PR1_J_congr {p : ℝ} {v v' : (Fin n → ℝ) → ℝ}
    {H H' : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)} (h : PR1_J p v H) (hv : v = v')
    (hH : H = H') : PR1_J p v' H' := hv ▸ hH ▸ h

theorem PR1_lipschitz_abs : LipschitzWith 1 (fun s : ℝ => |s|) :=
  LipschitzWith.of_dist_le_mul fun a b => by
    simp only [Real.dist_eq, NNReal.coe_one, one_mul]
    exact abs_abs_sub_abs_le_abs_sub a b

/-- The absolute value of a jet (the Lipschitz chain rule). -/
theorem PR1_J_abs {p : ℝ} (hp : 1 ≤ p) {v : (Fin n → ℝ) → ℝ}
    {H : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)} (h : PR1_J p v H) :
    PR1_J p (fun x => |v x|) (fun x => deriv (fun s : ℝ => |s|) (v x) • H x) := by
  have hG : MemLp (fun x => WithLp.ofLp (H x)) (ENNReal.ofReal p) volume :=
    (PiLp.lipschitzWith_ofLp 2 _).comp_memLp (by simp) h.2.1
  have hv' : MemLp v (ENNReal.ofReal p)
      (volume.restrict ((⊤ : TopologicalSpace.Opens (Fin n → ℝ)) : Set (Fin n → ℝ))) := by
    rw [PR1_restrict_top]; exact h.1
  have hG' : MemLp (fun x => WithLp.ofLp (H x)) (ENNReal.ofReal p)
      (volume.restrict ((⊤ : TopologicalSpace.Opens (Fin n → ℝ)) : Set (Fin n → ℝ))) := by
    rw [PR1_restrict_top]; exact hG
  have habs : MemLp ((fun s : ℝ => |s|) ∘ v) (ENNReal.ofReal p)
      (volume.restrict ((⊤ : TopologicalSpace.Opens (Fin n → ℝ)) : Set (Fin n → ℝ))) := by
    rw [PR1_restrict_top]; exact h.1.abs
  obtain ⟨-, -, hw⟩ := lipschitz_comp_jet (Ω := ⊤) (u := v) (G := fun x => WithLp.ofLp (H x))
    hp ⟨hv', hG', h.2.2⟩ PR1_lipschitz_abs habs
  refine ⟨h.1.abs, ?_, hw⟩
  refine MemLp.of_le_mul (c := 1) h.2.1
    (((measurable_deriv (fun s : ℝ => |s|)).comp_aemeasurable
      h.1.aestronglyMeasurable.aemeasurable).aestronglyMeasurable.smul
        h.2.1.aestronglyMeasurable)
    (Eventually.of_forall fun x => ?_)
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_right (by simpa using norm_deriv_le_of_lipschitz PR1_lipschitz_abs)
    (norm_nonneg _)

theorem PR1_max_eq (a b : ℝ) : max a b = 1 / 2 * (a + b + |a - b|) := by
  rcases le_total a b with h | h
  · rw [max_eq_right h, abs_of_nonpos (by linarith)]
    ring
  · rw [max_eq_left h, abs_of_nonneg (by linarith)]
    ring

theorem PR1_norm_comb_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {d : ℝ}
    (hd : |d| ≤ 1) (a b : E) :
    ‖(1 / 2 : ℝ) • (a + b + d • (a - b))‖ ≤ max ‖a‖ ‖b‖ := by
  have h1 : (1 / 2 : ℝ) • (a + b + d • (a - b)) =
      ((1 + d) / 2) • a + ((1 - d) / 2) • b := by
    module
  have hd1 : 0 ≤ (1 + d) / 2 := by linarith [neg_abs_le d]
  have hd2 : 0 ≤ (1 - d) / 2 := by linarith [le_abs_self d]
  rw [h1]
  calc ‖((1 + d) / 2) • a + ((1 - d) / 2) • b‖
      ≤ (1 + d) / 2 * ‖a‖ + (1 - d) / 2 * ‖b‖ := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, norm_smul, Real.norm_of_nonneg hd1, Real.norm_of_nonneg hd2]
    _ ≤ (1 + d) / 2 * max ‖a‖ ‖b‖ + (1 - d) / 2 * max ‖a‖ ‖b‖ := by
        gcongr
        · exact le_max_left _ _
        · exact le_max_right _ _
    _ = max ‖a‖ ‖b‖ := by ring

/-- The maximum of two jets, with the gradient bounded by the larger gradient. -/
theorem PR1_J_max {p : ℝ} (hp : 1 ≤ p) {v₁ v₂ : (Fin n → ℝ) → ℝ}
    {H₁ H₂ : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)} (h₁ : PR1_J p v₁ H₁)
    (h₂ : PR1_J p v₂ H₂) :
    ∃ H : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n), PR1_J p (fun x => max (v₁ x) (v₂ x)) H ∧
      ∀ x, ‖H x‖ ≤ max ‖H₁ x‖ ‖H₂ x‖ := by
  have hsub : PR1_J p (fun x => v₁ x + -1 * v₂ x) (fun x => H₁ x + (-1 : ℝ) • H₂ x) :=
    PR1_J_add h₁ (PR1_J_smul h₂ (-1))
  have habs := PR1_J_abs hp hsub
  have hsum := PR1_J_smul (PR1_J_add (PR1_J_add h₁ h₂) habs) (1 / 2)
  refine ⟨_, PR1_J_congr hsum ?_ rfl, fun x => ?_⟩
  · funext x
    rw [PR1_max_eq]
    ring_nf
  · have hd : |deriv (fun s : ℝ => |s|) (v₁ x + -1 * v₂ x)| ≤ 1 := by
      simpa using norm_deriv_le_of_lipschitz PR1_lipschitz_abs
    have := PR1_norm_comb_le hd (H₁ x) (H₂ x)
    convert this using 2
    simp only [neg_one_smul, sub_eq_add_neg]

theorem PR1_avg_stronglyMeasurable [Nonempty (Fin n)] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {H : (Fin n → ℝ) → E} (hH : StronglyMeasurable H) (r : ℝ) :
    StronglyMeasurable fun x : Fin n → ℝ => ⨍ y in (euclidBall x r : Set (Fin n → ℝ)), H y := by
  have h : StronglyMeasurable fun x : Fin n → ℝ =>
      ∫ y in (euclidBall (0 : Fin n → ℝ) r : Set (Fin n → ℝ)), H (y + x) :=
    StronglyMeasurable.integral_prod_right'
      (f := fun z : (Fin n → ℝ) × (Fin n → ℝ) => H (z.2 + z.1))
      (hH.comp_measurable (measurable_snd.add measurable_fst))
  have h2 := h.const_smul
    (volume (euclidBall (0 : Fin n → ℝ) r : Set (Fin n → ℝ))).toReal⁻¹
  have he : (fun x : Fin n → ℝ => ⨍ y in (euclidBall x r : Set (Fin n → ℝ)), H y) =
      (volume (euclidBall (0 : Fin n → ℝ) r : Set (Fin n → ℝ))).toReal⁻¹ •
      fun x : Fin n → ℝ => ∫ y in (euclidBall (0 : Fin n → ℝ) r : Set (Fin n → ℝ)), H (y + x) := by
    funext x
    simp only [PR1_avg_eq, Pi.smul_apply]
  rw [he]
  exact h2

/-- The average of an `Lᵖ` function over balls of a fixed radius is in `Lᵖ`. -/
theorem PR1_avg_memLp [Nonempty (Fin n)] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : ℝ} (hp : 1 < p) {H : (Fin n → ℝ) → E} (hHm : StronglyMeasurable H)
    (hH : MemLp H (ENNReal.ofReal p) volume) {r : ℝ} (hr : 0 < r) :
    MemLp (fun x : Fin n → ℝ => ⨍ y in (euclidBall x r : Set (Fin n → ℝ)), H y) (ENNReal.ofReal p)
      volume := by
  have hT := PR1_T_memLp (ρ := fun _ => r) (fun _ => hr) hp (g := fun y => ‖H y‖)
    (fun y => norm_nonneg _) hHm.norm.measurable hH.norm 0
  refine hT.of_le (PR1_avg_stronglyMeasurable hHm r).aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (PR1_T_nonneg _ (fun y => norm_nonneg _) 0 x)]
  exact PR1_norm_avg_le H x r

/-- Components of a Euclidean average. -/
theorem PR1_avg_apply {H : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)} {x : Fin n → ℝ} {r : ℝ}
    (hH : IntegrableOn H (euclidBall x r : Set (Fin n → ℝ)) volume) (i : Fin n) :
    (⨍ y in (euclidBall x r : Set (Fin n → ℝ)), H y) i =
      ⨍ y in (euclidBall x r : Set (Fin n → ℝ)), H y i := by
  rw [setAverage_eq, setAverage_eq, PiLp.smul_apply, smul_eq_mul, smul_eq_mul]
  congr 1
  exact ((EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm hH).symm

/-- The fixed-radius average of an element is a jet. -/
theorem PR1_J_avg [Nonempty (Fin n)] {p : ℝ} [Fact (1 ≤ p)] (hp : 1 < p)
    (b : SobolevSpace (⊤ : TopologicalSpace.Opens (Fin n → ℝ)) p) {r : ℝ} (hr : 0 < r) :
    PR1_J p (PR1_A r ⇑b.value)
      (fun x : Fin n → ℝ => ⨍ y in (euclidBall x r : Set (Fin n → ℝ)), b.grad y) := by
  obtain ⟨hu, hG, hw⟩ := PR1_J_elem b
  refine ⟨PR1_avg_memLp hp (Lp.stronglyMeasurable _) hu hr,
    PR1_avg_memLp hp (Lp.stronglyMeasurable _) hG hr, ?_⟩
  have hGi : ∀ i, MemLp (fun x => b.grad x i) (ENNReal.ofReal p) volume := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp' hG
  have hGm : ∀ i, StronglyMeasurable fun x => b.grad x i := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_stronglyMeasurable
      (Lp.stronglyMeasurable _)
  have h := PR1_hasWeakGradient_avg hp (Lp.stronglyMeasurable _) hu hGm hGi hw r
  refine PR1_hasWeakGradient_congr h (Eventually.of_forall fun x => rfl)
    (Eventually.of_forall fun x => ?_)
  funext i
  exact (PR1_avg_apply (PR1_integrableOn_ball' hp.le hG x r) i).symm

/-- The finite maxima of the averages of an element are jets, with gradients bounded by the
finite maximal function of the gradient norm. -/
theorem PR1_J_T [Nonempty (Fin n)] {p : ℝ} [Fact (1 ≤ p)] (hp : 1 < p) {ρ : ℕ → ℝ}
    (hρ : ∀ k, 0 < ρ k) (b : SobolevSpace (⊤ : TopologicalSpace.Opens (Fin n → ℝ)) p) :
    ∀ N, ∃ H : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n), PR1_J p (PR1_T ρ ⇑b.value N) H ∧
      ∀ x, ‖H x‖ ≤ PR1_T ρ (fun y => ‖b.grad y‖) N x
  | 0 => ⟨_, PR1_J_avg hp b (hρ 0), fun x => PR1_norm_avg_le _ x _⟩
  | N + 1 => by
    obtain ⟨H, hJ, hH⟩ := PR1_J_T hp hρ b N
    obtain ⟨H', hJ', hH'⟩ := PR1_J_max hp.le hJ (PR1_J_avg hp b (hρ (N + 1)))
    exact ⟨H', hJ', fun x => (hH' x).trans (max_le_max (hH x) (PR1_norm_avg_le _ x _))⟩

end PLaplace.Capacity

end PR1Jets

section PR1Superlevel

open MeasureTheory Filter Topology Set

namespace PLaplace.Capacity

variable {n : ℕ}

theorem PR1_lt_A_iff [Nonempty (Fin n)] {f : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ} {r t : ℝ}
    (hr : 0 < r) :
    t < PR1_A r f x ↔ t * volume.real (euclidBall x r : Set (Fin n → ℝ)) <
      ∫ y in (euclidBall x r : Set (Fin n → ℝ)), f y := by
  have hV : 0 < volume.real (euclidBall x r : Set (Fin n → ℝ)) :=
    ENNReal.toReal_pos (PR1_volume_ball_pos x hr).ne' (PR1_volume_ball_ne_top x r)
  unfold PR1_A
  rw [setAverage_eq, smul_eq_mul, lt_inv_mul_iff₀ hV, mul_comm]

/-- Continuity from below in the radius: a strict lower bound for the integral over a ball
persists on a slightly smaller ball. -/
theorem PR1_radius_below [Nonempty (Fin n)] {f : (Fin n → ℝ) → ℝ}
    (hfi : ∀ (x : Fin n → ℝ) (r : ℝ), IntegrableOn f (euclidBall x r : Set (Fin n → ℝ)) volume)
    {x : Fin n → ℝ} {r c : ℝ} (hr : 0 < r)
    (h : c < ∫ y in (euclidBall x r : Set (Fin n → ℝ)), f y) :
    ∃ r', 0 < r' ∧ r' < r ∧ c < ∫ y in (euclidBall x r' : Set (Fin n → ℝ)), f y := by
  set s : ℕ → Set (Fin n → ℝ) := fun k => (euclidBall x (r - r / (k + 2)) : Set (Fin n → ℝ))
  have hmono : Monotone s := by
    intro k l hkl y hy
    change len (y - x) < r - r / (l + 2)
    have hy' : len (y - x) < r - r / (k + 2) := hy
    have hkl' : (k : ℝ) + 2 ≤ (l : ℝ) + 2 := by exact_mod_cast Nat.add_le_add_right hkl 2
    have : r / ((l : ℝ) + 2) ≤ r / ((k : ℝ) + 2) :=
      div_le_div_of_nonneg_left hr.le (by positivity) hkl'
    linarith
  have hU : ⋃ k, s k = (euclidBall x r : Set (Fin n → ℝ)) := by
    ext y
    simp only [mem_iUnion]
    constructor
    · rintro ⟨k, hk⟩
      have hk' : len (y - x) < r - r / (k + 2) := hk
      change len (y - x) < r
      have : 0 < r / ((k : ℝ) + 2) := by positivity
      linarith
    · intro hy
      have hy' : len (y - x) < r := hy
      have hε : 0 < r - len (y - x) := by linarith
      obtain ⟨k, hk⟩ := exists_nat_gt (r / (r - len (y - x)))
      refine ⟨k, ?_⟩
      change len (y - x) < r - r / (k + 2)
      rw [div_lt_iff₀ hε] at hk
      have : r / ((k : ℝ) + 2) < r - len (y - x) := by
        rw [div_lt_iff₀ (by positivity)]
        nlinarith
      linarith
  have ht := tendsto_setIntegral_of_monotone (μ := volume) (f := f)
    (fun k => measurableSet_euclidBall x _) hmono (by rw [hU]; exact hfi x r)
  rw [hU] at ht
  obtain ⟨k, hk⟩ := (ht.eventually (lt_mem_nhds h)).exists
  refine ⟨r - r / (k + 2), ?_, ?_, hk⟩
  · have hk2 : (2 : ℝ) ≤ (k : ℝ) + 2 := by linarith [k.cast_nonneg (α := ℝ)]
    have : r / ((k : ℝ) + 2) ≤ r / 2 := div_le_div_of_nonneg_left hr.le (by norm_num) hk2
    linarith
  · have : 0 < r / ((k : ℝ) + 2) := by positivity
    linarith

/-- The superlevel set of the maximal function is open. -/
theorem PR1_isOpen_superlevel [Nonempty (Fin n)] {f : (Fin n → ℝ) → ℝ} (hf0 : ∀ y, 0 ≤ f y)
    (hfi : ∀ (x : Fin n → ℝ) (r : ℝ), IntegrableOn f (euclidBall x r : Set (Fin n → ℝ)) volume)
    (t : ℝ) : IsOpen {x : Fin n → ℝ | ∃ r : ℝ, 0 < r ∧ t < PR1_A r f x} := by
  rw [isOpen_iff_mem_nhds]
  rintro x ⟨r, hr, hx⟩
  rw [PR1_lt_A_iff hr] at hx
  obtain ⟨r', hr', hr'r, h'⟩ := PR1_radius_below hfi hr hx
  have hx0 : x ∈ (euclidBall x (r - r') : Set (Fin n → ℝ)) := by
    change len (x - x) < r - r'
    rw [PR1_len_self]
    linarith
  refine Filter.mem_of_superset ((euclidBall x (r - r')).isOpen.mem_nhds hx0)
    fun x' hx' => ⟨r, hr, ?_⟩
  have hx'' : len (x' - x) < r - r' := hx'
  have hv : volume.real (euclidBall x' r : Set (Fin n → ℝ)) =
      volume.real (euclidBall x r : Set (Fin n → ℝ)) := by
    simp only [measureReal_def, PR1_volume_ball_center x' r, PR1_volume_ball_center x r]
  rw [PR1_lt_A_iff hr, hv]
  refine lt_of_lt_of_le h' (setIntegral_mono_set (hfi x' r)
    (Eventually.of_forall fun y => hf0 y) (Eventually.of_forall fun y hy => ?_))
  have hy' : len (y - x) < r' := hy
  change len (y - x') < r
  calc len (y - x') = len ((y - x) + (x - x')) := by rw [sub_add_sub_cancel]
    _ ≤ len (y - x) + len (x - x') := PLaplace.len_add_le _ _
    _ = len (y - x) + len (x' - x) := by rw [PLaplace.len_sub_comm x x']
    _ < r := by linarith

/-- An enumeration of the rationals. -/
noncomputable def PR1_q : ℕ → ℚ := Classical.choose (exists_surjective_nat ℚ)

theorem PR1_q_surj : Function.Surjective PR1_q := Classical.choose_spec (exists_surjective_nat ℚ)

/-- Positive rational radii; every positive rational occurs. -/
noncomputable def PR1_ρ (m : ℕ) : ℝ := if 0 < PR1_q m then (PR1_q m : ℝ) else 1

theorem PR1_ρ_pos (m : ℕ) : 0 < PR1_ρ m := by
  unfold PR1_ρ
  split_ifs with h
  · exact_mod_cast h
  · exact one_pos

/-- Rational radii suffice for the superlevel set. -/
theorem PR1_exists_rat [Nonempty (Fin n)] {f : (Fin n → ℝ) → ℝ} (hf0 : ∀ y, 0 ≤ f y)
    (hfi : ∀ (x : Fin n → ℝ) (r : ℝ), IntegrableOn f (euclidBall x r : Set (Fin n → ℝ)) volume)
    {x : Fin n → ℝ} {t r : ℝ} (ht : 0 < t) (hr : 0 < r) (h : t < PR1_A r f x) :
    ∃ m, t < PR1_A (PR1_ρ m) f x := by
  rw [PR1_lt_A_iff hr] at h
  obtain ⟨r', hr', hr'r, h'⟩ := PR1_radius_below hfi hr h
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hr'r
  obtain ⟨m, hm⟩ := PR1_q_surj q
  have hq0 : (0 : ℚ) < q := by exact_mod_cast hr'.trans hq1
  have hρ : PR1_ρ m = q := by
    unfold PR1_ρ
    simp [hm, hq0]
  refine ⟨m, ?_⟩
  rw [hρ, PR1_lt_A_iff (hr'.trans hq1)]
  calc t * volume.real (euclidBall x q : Set (Fin n → ℝ))
      ≤ t * volume.real (euclidBall x r : Set (Fin n → ℝ)) := by
        refine mul_le_mul_of_nonneg_left (measureReal_mono (fun y hy => ?_)
          (PR1_volume_ball_ne_top x r)) ht.le
        exact lt_trans (show len (y - x) < q from hy) hq2
    _ < ∫ y in (euclidBall x r' : Set (Fin n → ℝ)), f y := h'
    _ ≤ ∫ y in (euclidBall x q : Set (Fin n → ℝ)), f y :=
        setIntegral_mono_set (hfi x q) (Eventually.of_forall fun y => hf0 y)
          (Eventually.of_forall fun y hy => lt_trans (show len (y - x) < r' from hy) hq1)

end PLaplace.Capacity

end PR1Superlevel

section PR1Weak

open MeasureTheory Filter Topology Set

namespace PLaplace.Capacity

variable {n : ℕ}

/-- The value map `W^{1,p}(ℝⁿ) → Lᵖ` as a continuous linear map. -/
@[expose] noncomputable def PR1_valueCLM (p : ℝ) [Fact (1 ≤ p)] :
    SobolevSpace (⊤ : TopologicalSpace.Opens (Fin n → ℝ)) p →L[ℝ]
      Lp ℝ (ENNReal.ofReal p)
        (volume.restrict ((⊤ : TopologicalSpace.Opens (Fin n → ℝ)) : Set (Fin n → ℝ))) :=
  (ContinuousLinearMap.fst ℝ _ _).comp
    ((WithLp.prodContinuousLinearEquiv (ENNReal.ofReal p) ℝ _ _).toContinuousLinearMap.comp
      (Submodule.subtypeL _ :
        SobolevSpace (⊤ : TopologicalSpace.Opens (Fin n → ℝ)) p →L[ℝ] _))

theorem PR1_valueCLM_apply {p : ℝ} [Fact (1 ≤ p)]
    (a : SobolevSpace (⊤ : TopologicalSpace.Opens (Fin n → ℝ)) p) :
    PR1_valueCLM p a = a.value := rfl

/-- Integration of the value over a set of finite measure is a continuous functional. -/
theorem PR1_exists_functional {p : ℝ} [Fact (1 ≤ p)] {A : Set (Fin n → ℝ)}
    (hA : MeasurableSet A) (hμA : volume A ≠ ⊤) :
    ∃ ℓ : StrongDual ℝ (SobolevSpace (⊤ : TopologicalSpace.Opens (Fin n → ℝ)) p),
      ∀ a, ℓ a = ∫ x in A, a.value x := by
  have : Fact (1 ≤ (ENNReal.ofReal p).conjExponent) :=
    ⟨by rw [ENNReal.conjExponent]; exact le_self_add⟩
  have hμA' : (volume.restrict ((⊤ : TopologicalSpace.Opens (Fin n → ℝ)) :
      Set (Fin n → ℝ))) A ≠ ⊤ := by
    rw [PR1_restrict_top]
    exact hμA
  set g := indicatorConstLp (ENNReal.ofReal p).conjExponent hA hμA' (1 : ℝ)
  refine ⟨(((ContinuousLinearMap.mul ℝ ℝ).lpPairing _ (ENNReal.ofReal p)
    (ENNReal.ofReal p).conjExponent).flip g).comp (PR1_valueCLM p), fun a => ?_⟩
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.lpPairing_eq_integral, PR1_valueCLM_apply, ← integral_indicator hA]
  have hg := indicatorConstLp_coeFn (p := (ENNReal.ofReal p).conjExponent) (hs := hA)
    (hμs := hμA') (c := (1 : ℝ))
  have e : (fun x => (ContinuousLinearMap.mul ℝ ℝ) (a.value x) (g x)) =ᵐ[volume.restrict
      ((⊤ : TopologicalSpace.Opens (Fin n → ℝ)) : Set (Fin n → ℝ))]
      fun x => A.indicator (⇑a.value) x := by
    filter_upwards [hg] with x hx
    rw [ContinuousLinearMap.mul_apply', hx]
    by_cases hxA : x ∈ A
    · simp [hxA]
    · simp [hxA]
  rw [integral_congr_ae e]
  simp only [TopologicalSpace.Opens.coe_top, Measure.restrict_univ]

/-- A weak limit of elements whose values are at least one a.e. on `V` has the same property. -/
theorem PR1_ae_ge_one_of_weak [Nonempty (Fin n)] {p : ℝ} [Fact (1 ≤ p)] (hp : 1 < p)
    {zs : ℕ → SobolevSpace (⊤ : TopologicalSpace.Opens (Fin n → ℝ)) p}
    {z : SobolevSpace (⊤ : TopologicalSpace.Opens (Fin n → ℝ)) p}
    (hz : ∀ ℓ : StrongDual ℝ (SobolevSpace (⊤ : TopologicalSpace.Opens (Fin n → ℝ)) p),
      Tendsto (fun j => ℓ (zs j)) atTop (𝓝 (ℓ z)))
    {V : Set (Fin n → ℝ)} (hV : MeasurableSet V)
    (h : ∀ᶠ j in atTop, ∀ᵐ x ∂volume, x ∈ V → 1 ≤ (zs j).value x) :
    ∀ᵐ x ∂volume, x ∈ V → 1 ≤ z.value x := by
  have hzm : Measurable (⇑z.value) := (Lp.stronglyMeasurable _).measurable
  set A₀ := V ∩ {x | z.value x < 1}
  have hA₀ : MeasurableSet A₀ := hV.inter (measurableSet_lt hzm measurable_const)
  rw [ae_iff]
  have hset : {x | ¬(x ∈ V → 1 ≤ z.value x)} = A₀ := by
    ext x
    simp only [mem_ofPred_eq, not_imp, not_le, A₀, mem_inter_iff]
  rw [hset]
  by_contra hne
  -- a piece of finite positive measure
  have hcov : A₀ = ⋃ R : ℕ, A₀ ∩ (euclidBall (0 : Fin n → ℝ) R : Set (Fin n → ℝ)) := by
    ext x
    simp only [mem_iUnion, mem_inter_iff]
    constructor
    · intro hx
      obtain ⟨R, hR⟩ := exists_nat_gt (len (x - 0))
      exact ⟨R, hx, hR⟩
    · rintro ⟨_, hx, _⟩
      exact hx
  obtain ⟨R, hR⟩ : ∃ R : ℕ,
      volume (A₀ ∩ (euclidBall (0 : Fin n → ℝ) R : Set (Fin n → ℝ))) ≠ 0 := by
    by_contra hall
    simp only [not_exists, ne_eq, not_not] at hall
    exact hne (by rw [hcov]; exact measure_iUnion_null hall)
  set A := A₀ ∩ (euclidBall (0 : Fin n → ℝ) R : Set (Fin n → ℝ))
  have hA : MeasurableSet A := hA₀.inter (measurableSet_euclidBall _ _)
  have hμA : volume A ≠ ⊤ :=
    ne_top_of_le_ne_top (PR1_volume_ball_ne_top (0 : Fin n → ℝ) R) (measure_mono inter_subset_right)
  have hfin : IsFiniteMeasure (volume.restrict A) := isFiniteMeasure_restrict.2 hμA
  obtain ⟨ℓ, hℓ⟩ := PR1_exists_functional (p := p) hA hμA
  have hint : ∀ a : SobolevSpace (⊤ : TopologicalSpace.Opens (Fin n → ℝ)) p,
      IntegrableOn (⇑a.value) A volume := fun a =>
    ((PR1_J_elem a).1.restrict A).integrable (ENNReal.one_le_ofReal.2 hp.le)
  -- lower bound along the sequence
  have hlow : volume.real A ≤ ℓ z := by
    refine ge_of_tendsto (hz ℓ) ?_
    filter_upwards [h] with j hj
    rw [hℓ]
    calc volume.real A = ∫ _ in A, (1 : ℝ) := by simp
      _ ≤ ∫ x in A, (zs j).value x := by
        refine setIntegral_mono_ae_restrict (integrableOn_const hμA) (hint _) ?_
        refine (ae_restrict_iff' hA).2 ?_
        filter_upwards [hj] with x hx
        exact fun (hxA : x ∈ A) => hx hxA.1.1
  -- strict upper bound at the limit
  have hpos : 0 < ∫ x in A, (1 - z.value x) := by
    rw [integral_pos_iff_support_of_nonneg_ae]
    · rw [Measure.restrict_apply' hA]
      refine lt_of_lt_of_le (pos_iff_ne_zero.2 hR) (measure_mono fun x hx => ⟨?_, hx⟩)
      exact (sub_pos.2 hx.1.2).ne'
    · exact (ae_restrict_iff' hA).2 (Eventually.of_forall fun x hx => sub_nonneg.2 hx.1.2.le)
    · exact (integrableOn_const hμA).sub (hint z)
  rw [integral_sub (integrableOn_const hμA) (hint z), ← hℓ] at hpos
  simp at hpos
  linarith

end PLaplace.Capacity

end PR1Weak

open MeasureTheory Filter Topology

namespace PLaplace.Capacity

/-- The capacitary weak-type estimate of the centered Euclidean-ball maximal function. For `n ≥ 1`
and
`1 < p` there is `C > 0` such that for every `w ∈ W^{1,p}(ℝⁿ)` and `t > 0` the superlevel set
`{x | ∃ r > 0, t < ⨍_{B(x,r)} |w|}` has capacity at most `C t^{-p} ‖w‖^p` (Kinnunen's bound
`‖Mw‖_{W^{1,p}} ≤ C ‖w‖_{W^{1,p}}` and the lower semicontinuity of `Mw`). -/
theorem capacity_maximal_superlevel_le {n : ℕ} (hn : 0 < n) {p : ℝ} [Fact (1 ≤ p)]
    (hp : 1 < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ (w : SobolevSpace (⊤ : TopologicalSpace.Opens (Fin n → ℝ)) p) (t : ℝ),
      0 < t →
      capacity p {x : Fin n → ℝ | ∃ r : ℝ, 0 < r ∧
          t < ⨍ y in (euclidBall x r : Set (Fin n → ℝ)), |w.value y|} ≤
        ENNReal.ofReal (C * t ^ (-p) * ‖w‖ ^ p) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hp0 : 0 < p := by linarith
  set K : ENNReal := ENNReal.ofReal p * 3 ^ n * 2 * ENNReal.ofReal (2 ^ (p - 1) / (p - 1))
    with hK
  have hKtop : K ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.pow_ne_top (by simp))) (by simp)) ENNReal.ofReal_ne_top
  refine ⟨K.toReal + 1, by positivity, fun w t ht => ?_⟩
  -- the data of `w`
  set f : (Fin n → ℝ) → ℝ := fun y => |w.value y| with hf
  set g : (Fin n → ℝ) → ℝ := fun y => ‖w.grad y‖ with hg
  have hf0 : ∀ y, 0 ≤ f y := fun y => abs_nonneg _
  have hg0 : ∀ y, 0 ≤ g y := fun y => norm_nonneg _
  have hfm : Measurable f := continuous_abs.measurable.comp (Lp.stronglyMeasurable _).measurable
  have hgm : Measurable g := (Lp.stronglyMeasurable w.grad).norm.measurable
  have hfLp : MemLp f (ENNReal.ofReal p) volume := (PR1_J_elem w).1.abs
  have hgLp : MemLp g (ENNReal.ofReal p) volume := (PR1_J_elem w).2.1.norm
  have hfi := PR1_integrableOn_ball hp.le hfLp
  have hgi := PR1_integrableOn_ball hp.le hgLp
  -- the element `|w|`
  have hJb := PR1_J_abs hp.le (PR1_J_elem w)
  set b := PR1_Jmk hJb with hb
  have hbv : (⇑b.value) =ᵐ[volume] f := PR1_Jmk_value hJb
  have hbg : ∀ᵐ y ∂volume, ‖b.grad y‖ ≤ g y := by
    filter_upwards [PR1_Jmk_grad hJb] with y hy
    rw [hy, norm_smul]
    calc ‖deriv (fun s : ℝ => |s|) (w.value y)‖ * ‖w.grad y‖ ≤ 1 * ‖w.grad y‖ :=
          mul_le_mul_of_nonneg_right
            (by simpa using norm_deriv_le_of_lipschitz PR1_lipschitz_abs) (norm_nonneg _)
      _ = g y := one_mul _
  have hbgi := PR1_integrableOn_ball hp.le (PR1_J_elem b).2.1.norm
  -- the finite maxima of the averages, as elements
  choose H hJ hH using PR1_J_T hp PR1_ρ_pos b
  set m : ℕ → SobolevSpace (⊤ : TopologicalSpace.Opens (Fin n → ℝ)) p :=
    fun N => PR1_Jmk (hJ N) with hm
  have hmv : ∀ N, (⇑(m N).value) =ᵐ[volume] PR1_T PR1_ρ f N := fun N => by
    filter_upwards [PR1_Jmk_value (hJ N)] with x hx
    rw [hx, PR1_T_congr _ hbv x N]
  have hbound : ∀ N, ENNReal.ofReal (‖m N‖ ^ p) ≤ K * ENNReal.ofReal (‖w‖ ^ p) := by
    intro N
    have h1 : ∫⁻ x, ‖(m N).value x‖ₑ ^ p = ∫⁻ x, ENNReal.ofReal (PR1_T PR1_ρ f N x ^ p) := by
      rw [PR1_lintegral_enorm_rpow hp0]
      refine lintegral_congr_ae ?_
      filter_upwards [hmv N] with x hx
      rw [hx, Real.norm_of_nonneg (PR1_T_nonneg _ hf0 N x)]
    have h2 : ∫⁻ x, ‖(m N).grad x‖ₑ ^ p ≤ ∫⁻ x, ENNReal.ofReal (PR1_T PR1_ρ g N x ^ p) := by
      rw [PR1_lintegral_enorm_rpow hp0]
      refine lintegral_mono_ae ?_
      filter_upwards [PR1_Jmk_grad (hJ N)] with x hx
      rw [hx]
      refine ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (norm_nonneg _) ?_ hp0.le)
      exact (hH N x).trans (PR1_T_mono _ hbg hbgi hgi x N)
    have h5 : ∫⁻ y, ENNReal.ofReal (f y ^ p) = ENNReal.ofReal (‖w.value‖ ^ p) := by
      rw [PR1_ofReal_norm_rpow hp0, PR1_lintegral_enorm_rpow hp0]
      simp only [f, Real.norm_eq_abs]
    have h6 : ∫⁻ y, ENNReal.ofReal (g y ^ p) = ENNReal.ofReal (‖w.grad‖ ^ p) := by
      rw [PR1_ofReal_norm_rpow hp0, PR1_lintegral_enorm_rpow hp0]
    rw [PR1_norm_rpow (m N), ENNReal.ofReal_add (by positivity) (by positivity),
      PR1_ofReal_norm_rpow hp0 (m N).value, PR1_ofReal_norm_rpow hp0 (m N).grad, h1,
      PR1_norm_rpow w, ENNReal.ofReal_add (by positivity) (by positivity), ← h5, ← h6, mul_add]
    exact add_le_add (PR1_strong PR1_ρ_pos hp hf0 hfm hfLp N)
      (h2.trans (PR1_strong PR1_ρ_pos hp hg0 hgm hgLp N))
  -- rescale by `t`
  set zs : ℕ → SobolevSpace (⊤ : TopologicalSpace.Opens (Fin n → ℝ)) p :=
    fun N => t⁻¹ • m N with hzs
  set B : ℝ := (K.toReal + 1) * t ^ (-p) * ‖w‖ ^ p with hB
  have hB0 : 0 ≤ B := by positivity
  have hzB : ∀ N, ‖zs N‖ ^ p ≤ B := by
    intro N
    have hn : ‖zs N‖ ^ p = t ^ (-p) * ‖m N‖ ^ p := by
      simp only [zs]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 ht.le),
        Real.mul_rpow (inv_nonneg.2 ht.le) (norm_nonneg _), Real.inv_rpow ht.le,
        Real.rpow_neg ht.le]
    have hmN : ‖m N‖ ^ p ≤ K.toReal * ‖w‖ ^ p := by
      have := hbound N
      rw [← ENNReal.ofReal_toReal hKtop, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg] at this
      exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 this
    have ht' : 0 ≤ t ^ (-p) := by positivity
    have hw' : 0 ≤ ‖w‖ ^ p := by positivity
    rw [hn]
    calc t ^ (-p) * ‖m N‖ ^ p ≤ t ^ (-p) * (K.toReal * ‖w‖ ^ p) :=
          mul_le_mul_of_nonneg_left hmN ht'
      _ ≤ B := by nlinarith [mul_nonneg ht' hw']
  have hzM : ∀ N, ‖zs N‖ ≤ B ^ (1 / p) := fun N => by
    calc ‖zs N‖ = (‖zs N‖ ^ p) ^ (1 / p) := by
          rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp0.ne', Real.rpow_one]
      _ ≤ B ^ (1 / p) := Real.rpow_le_rpow (by positivity) (hzB N) (by positivity)
  -- a weakly convergent subsequence and the norm of its limit
  obtain ⟨z, k, hk, hzk⟩ := exists_weakly_convergent_subseq
    (reflexive_w1p (⊤ : TopologicalSpace.Opens (Fin n → ℝ)) p hp) zs ⟨B ^ (1 / p), hzM⟩
  have hzn : ‖z‖ ≤ B ^ (1 / p) := by
    have h := enorm_map_le_liminf_of_weakLim (ContinuousLinearMap.id ℝ _)
      (z := fun j => zs (k j)) hzk
    simp only [ContinuousLinearMap.id_apply] at h
    have h2 : liminf (fun j => ‖zs (k j)‖ₑ) atTop ≤ ENNReal.ofReal (B ^ (1 / p)) :=
      liminf_le_of_frequently_le' (Frequently.of_forall fun j => by
        rw [← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal (hzM _))
    have h3 := h.trans h2
    rw [← ofReal_norm] at h3
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h3
  have hzp : ‖z‖ ^ p ≤ B := by
    calc ‖z‖ ^ p ≤ (B ^ (1 / p)) ^ p := Real.rpow_le_rpow (norm_nonneg _) hzn hp0.le
      _ = B := by rw [← Real.rpow_mul hB0, one_div_mul_cancel hp0.ne', Real.rpow_one]
  -- the limit is at least one on the superlevel set
  have hEo : IsOpen {x : Fin n → ℝ | ∃ r : ℝ, 0 < r ∧
      t < ⨍ y in (euclidBall x r : Set (Fin n → ℝ)), |w.value y|} :=
    PR1_isOpen_superlevel hf0 hfi t
  have hVm : ∀ j, MeasurableSet {x | t < PR1_A (PR1_ρ j) f x} := fun j =>
    measurableSet_lt measurable_const
      (PR1_A_stronglyMeasurable hfm.stronglyMeasurable _).measurable
  have hzsv : ∀ N, ∀ᵐ x ∂volume, (zs N).value x = t⁻¹ * PR1_T PR1_ρ f N x := by
    intro N
    have h1 : (zs N).value = t⁻¹ • (m N).value := by
      change PR1_valueCLM p (t⁻¹ • m N) = t⁻¹ • PR1_valueCLM p (m N)
      exact map_smul _ _ _
    have h2 := Lp.coeFn_smul t⁻¹ (m N).value
    simp only [TopologicalSpace.Opens.coe_top, Measure.restrict_univ] at h2
    filter_upwards [h2, hmv N] with x hx hx'
    rw [h1, hx, Pi.smul_apply, hx', smul_eq_mul]
  have hV1 : ∀ j, ∀ᵐ x ∂volume, x ∈ {x | t < PR1_A (PR1_ρ j) f x} → 1 ≤ z.value x := by
    intro j
    refine PR1_ae_ge_one_of_weak hp hzk (hVm j) ?_
    filter_upwards [eventually_ge_atTop j] with i hi
    filter_upwards [hzsv (k i)] with x hx hxV
    rw [hx]
    have hT : PR1_A (PR1_ρ j) f x ≤ PR1_T PR1_ρ f (k i) x :=
      PR1_T_ge _ _ x _ j (hi.trans (hk.id_le i))
    have hxV' : t < PR1_A (PR1_ρ j) f x := hxV
    rw [le_inv_mul_iff₀ ht]
    linarith
  have hae : ∀ᵐ x ∂(volume.restrict {x : Fin n → ℝ | ∃ r : ℝ, 0 < r ∧
      t < ⨍ y in (euclidBall x r : Set (Fin n → ℝ)), |w.value y|}), 1 ≤ z.value x := by
    refine (ae_restrict_iff' hEo.measurableSet).2 ?_
    filter_upwards [ae_all_iff.2 hV1] with x hx hxE
    obtain ⟨r, hr, hxr⟩ := hxE
    obtain ⟨j, hj⟩ := PR1_exists_rat hf0 hfi ht hr hxr
    exact hx j hj
  calc capacity p {x : Fin n → ℝ | ∃ r : ℝ, 0 < r ∧
        t < ⨍ y in (euclidBall x r : Set (Fin n → ℝ)), |w.value y|}
      ≤ ENNReal.ofReal (‖z‖ ^ p) := iInf₂_le z ⟨_, hEo, subset_rfl, hae⟩
    _ ≤ ENNReal.ofReal B := ENNReal.ofReal_le_ofReal hzp

end PLaplace.Capacity

end
