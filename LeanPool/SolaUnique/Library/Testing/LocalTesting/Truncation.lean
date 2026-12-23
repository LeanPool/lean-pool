/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Library.Positive.UpperTruncation.Caps
public import LeanPool.SolaUnique.Library.Positive.UpperTruncation.Precise
public import LeanPool.SolaUnique.Library.Positive.RieszMeasure.Gradient
public import LeanPool.SolaUnique.Library.Capacity.Representative.Unique
public import LeanPool.SolaUnique.Library.Capacity.Representative.Subsequence
public import LeanPool.SolaUnique.Library.Capacity.Outer.Basic
public import LeanPool.SolaUnique.Library.Capacity.Outer.Union
public import LeanPool.SolaUnique.Library.Capacity.Outer.Null
public import LeanPool.SolaUnique.Library.Sobolev.Product.CompactSupport
public import LeanPool.SolaUnique.Library.Sobolev.Product.ZeroMultiplier
public import LeanPool.SolaUnique.Library.Sobolev.Product.BoundedZero
public import LeanPool.SolaUnique.Library.Sobolev.ScalarChain.Lipschitz
public import LeanPool.SolaUnique.Library.Sobolev.VectorChain.Chain
public import LeanPool.SolaUnique.Library.Testing.LocalTesting.Defs
public import LeanPool.SolaUnique.Library.Positive.Weak.Defs
public import LeanPool.SolaUnique.Library.Positive.UpperTruncation.Defs
public import LeanPool.SolaUnique.Frozen.Capacity.IsQuasiContinuousOn
public import LeanPool.SolaUnique.Frozen.Capacity.QuasiEverywhereOn
public import LeanPool.SolaUnique.Frozen.Basic.Dot
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.EMetricSpace.Lipschitz
public import LeanPool.SolaUnique.Library.Common.Mollification
public import LeanPool.SolaUnique.Library.Common.Sobolev.CapacityBasics

/-!
# A superharmonic function is a truncation version of its caps

For `2 < p < n` and a KKT field on the open `Q` (structural and strictly monotone a.e.), a
superharmonic `u` is a truncation version of itself, is finite quasi everywhere on `Q`, and equals
every truncation version quasi everywhere on `Q`
`PLaplace.Testing.truncationRep_of_superharmonic`.

The proof.
1. `IsTruncationRep Q p u u`. `1 < p` from `2 < p`; `u ≠ ⊥` on `Q` and the Borel property on the
   subtype `Q` (lower semicontinuity) come from `IsSuperharmonic`. For `k > 0` the cap lies in
   `W^{1,p}_loc(Q)` by the upper truncation theorem, the quasi-continuous cap representative
   theorem gives a version `w` of the cap, Borel on `Q` and
   quasi continuous on each `D ⋐ Q`, and `w` equals the cap quasi everywhere on `Q`.
2. Finiteness q.e. (`KT2_local_polar`, `KT2_qe_finite`). Around `x₀ ∈ Q`, with a cutoff `e = 1` on
   `B(x₀, r)`, a lower bound `m` of `u` near `x₀` and the level `k = m + t`, `t ≥ 1`, the
   Caccioppoli inequality with the negative power `-a`, `a = p - 2`, of `v - m + 1`, `v` the cap at
   level `k` (`PLaplace.negativePower_energy_le`), bounds `∫ e^N |∇v|^p` by `C (t + 1)^(p-1)`,
   with `C`
   depending on `∫ |u|` only. The function `t⁻¹ e^N (v - m)` lies in `W^{1,p}_0` of a ball
   (`KT2_exists_sobolev`, the compact-support criterion), its extension by zero is `1` on the open
   set
   `B(x₀, r) ∩ {u > k}` containing `{u = ⊤} ∩ B(x₀, r)`, and its norm to the power `p` is at most
   `C' / t`. So `{u = ⊤} ∩ B(x₀, r)` is polar; a countable subcover of `Q` and countable
   capacity subadditivity give the claim.
3. Uniqueness. For a truncation version `ū` and each level `j + 1`, the version `z` of the cap
   attached to `ū` equals the cap quasi everywhere by uniqueness of the cap representative, so
   `min(ū, j+1) = min(u, j+1)`
   q.e. on `Q`; the integer caps separate extended reals (`KT2_eq_of_caps`) and countable
   subadditivity finishes.
-/

public section

open MeasureTheory Filter Topology
open scoped ContDiff NNReal

namespace PLaplace.Testing

section KT2_helpers

open Metric
open scoped Convolution ENNReal

/-! ### Euclidean length through `EuclideanSpace`, cutoffs and lower bounds -/

theorem KT2_norm_toLp {n : ℕ} (z : Fin n → ℝ) :
    ‖(WithLp.toLp 2 z : EuclideanSpace ℝ (Fin n))‖ = len z := by
  rw [EuclideanSpace.norm_eq]
  unfold len dot
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [Real.norm_eq_abs, pow_two]

theorem KT2_add_rpow_le {A B p : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hp : 0 ≤ p) :
    (A + B) ^ p ≤ 2 ^ p * (A ^ p + B ^ p) := by
  rcases le_total A B with h | h
  · calc (A + B) ^ p ≤ (2 * B) ^ p := Real.rpow_le_rpow (by positivity) (by linarith) hp
      _ = 2 ^ p * B ^ p := Real.mul_rpow (by norm_num) hB
      _ ≤ 2 ^ p * (A ^ p + B ^ p) := mul_le_mul_of_nonneg_left
          (le_add_of_nonneg_left (Real.rpow_nonneg hA p)) (by positivity)
  · calc (A + B) ^ p ≤ (2 * A) ^ p := Real.rpow_le_rpow (by positivity) (by linarith) hp
      _ = 2 ^ p * A ^ p := Real.mul_rpow (by norm_num) hA
      _ ≤ 2 ^ p * (A ^ p + B ^ p) := mul_le_mul_of_nonneg_left
          (le_add_of_nonneg_right (Real.rpow_nonneg hB p)) (by positivity)

theorem KT2_grad_rpow_bdd {n : ℕ} {p : ℝ} (hp0 : 0 < p) {e : (Fin n → ℝ) → ℝ}
    (he : ContDiff ℝ ∞ e) (hec : HasCompactSupport e) :
    ∃ C : ℝ, ∀ x, len (fun i => fderiv ℝ e x (Pi.single i 1)) ^ p ≤ C := by
  have hB_cont : Continuous fun x => len (fun i => fderiv ℝ e x (Pi.single i 1)) ^ p :=
    (PLaplace.continuous_len.comp (continuous_pi fun i =>
      (he.continuous_fderiv (by simp)).clm_apply continuous_const)).rpow_const
      fun _ => Or.inr hp0.le
  have hB_supp : HasCompactSupport fun x => len (fun i => fderiv ℝ e x (Pi.single i 1)) ^ p := by
    refine (hec.fderiv ℝ).mono fun x hx h0 => hx ?_
    simp [h0, len, dot, Real.zero_rpow hp0.ne']
  obtain ⟨C, hC⟩ := hB_cont.bounded_above_of_compact_support hB_supp
  exact ⟨C, fun x => (Real.le_norm_self _).trans (hC x)⟩

theorem KT2_exists_cutoff {n : ℕ} (x0 : Fin n → ℝ) {r : ℝ} (hr : 0 < r) :
    ∃ e : (Fin n → ℝ) → ℝ, ContDiff ℝ ∞ e ∧ HasCompactSupport e ∧
      tsupport e = closedBall x0 (2 * r) ∧ (∀ x, 0 ≤ e x) ∧ (∀ x, e x ≤ 1) ∧
      ∀ x ∈ ball x0 r, e x = 1 := by
  let η : ContDiffBump x0 := ⟨r, 2 * r, hr, by linarith⟩
  exact ⟨η, η.contDiff, η.hasCompactSupport, η.tsupport_eq, fun x => η.nonneg,
    fun x => η.le_one, fun x hx => η.one_of_mem_closedBall (ball_subset_closedBall hx)⟩

theorem KT2_exists_lower {n : ℕ} {Q : TopologicalSpace.Opens (Fin n → ℝ)}
    {u : (Fin n → ℝ) → EReal} (hu : LowerSemicontinuousOn u (Q : Set (Fin n → ℝ)))
    (hbot : ∀ x ∈ (Q : Set (Fin n → ℝ)), u x ≠ ⊥) {K : Set (Fin n → ℝ)} (hK : IsCompact K)
    (hKne : K.Nonempty) (hKQ : K ⊆ (Q : Set (Fin n → ℝ))) :
    ∃ m : ℝ, ∀ x ∈ K, (m : EReal) ≤ u x := by
  obtain ⟨z, hz, hzmin⟩ := (hu.mono hKQ).exists_isMinOn hKne hK
  obtain ⟨m, -, hmz⟩ := EReal.lt_iff_exists_real_btwn.1 (bot_lt_iff_ne_bot.2 (hbot z (hKQ hz)))
  exact ⟨m, fun x hx => hmz.le.trans (isMinOn_iff.1 hzmin x hx)⟩

theorem KT2_isOpen_superlevel {n : ℕ} {Q : TopologicalSpace.Opens (Fin n → ℝ)}
    {u : (Fin n → ℝ) → EReal} (hu : LowerSemicontinuousOn u (Q : Set (Fin n → ℝ))) (c : EReal) :
    IsOpen ((Q : Set (Fin n → ℝ)) ∩ u ⁻¹' Set.Ioi c) := by
  obtain ⟨U, hU, hEq⟩ := lowerSemicontinuousOn_iff_preimage_Ioi.1 hu c
  rw [hEq]
  exact Q.isOpen.inter hU

theorem KT2_cap_bounds {a : EReal} {m k : ℝ} (ha : (m : EReal) ≤ a) (hmk : m ≤ k) :
    m ≤ (min a (k : EReal)).toReal ∧ (min a (k : EReal)).toReal ≤ k := by
  have h1 : (m : EReal) ≤ min a (k : EReal) := le_min ha (EReal.coe_le_coe_iff.2 hmk)
  have h2 : min a (k : EReal) ≤ (k : EReal) := min_le_right _ _
  have hc : (((min a (k : EReal)).toReal : ℝ) : EReal) = min a (k : EReal) :=
    EReal.coe_toReal (h2.trans_lt (EReal.coe_lt_top k)).ne ((EReal.bot_lt_coe m).trans_le h1).ne'
  constructor
  · rw [← EReal.coe_le_coe_iff, hc]
    exact h1
  · rw [← EReal.coe_le_coe_iff, hc]
    exact h2

theorem KT2_cap_le_toReal {a : EReal} {m k : ℝ} (ha : (m : EReal) ≤ a) (hmk : m ≤ k)
    (hat : a ≠ ⊤) : (min a (k : EReal)).toReal ≤ a.toReal :=
  EReal.toReal_le_toReal (min_le_left _ _)
    ((EReal.bot_lt_coe m).trans_le (le_min ha (EReal.coe_le_coe_iff.2 hmk))).ne' hat

theorem KT2_coe_cap {a : EReal} (ha : a ≠ ⊥) (k : ℝ) :
    (((min a (k : EReal)).toReal : ℝ) : EReal) = min a (k : EReal) := by
  refine EReal.coe_toReal ?_ ?_
  · exact ne_top_of_le_ne_top (EReal.coe_ne_top k) (min_le_right _ _)
  · exact (lt_min (bot_lt_iff_ne_bot.2 ha) (EReal.bot_lt_coe k)).ne'

/-! ### Polar sets -/

theorem KT2_capacity_iUnion_eq_zero {n : ℕ} {p : ℝ} [Fact (1 ≤ p)] (hp : 1 < p)
    {A : ℕ → Set (Fin n → ℝ)} (hA : ∀ j, capacity p (A j) = 0) {E : Set (Fin n → ℝ)}
    (hE : E ⊆ ⋃ j, A j) : capacity p E = 0 :=
  le_antisymm ((Capacity.wholeCap_mono hp hE).trans
    ((Capacity.wholeCap_iUnion_le hp A).trans (by simp [hA]))) zero_le

theorem KT2_qe_mono {n : ℕ} {p : ℝ} [Fact (1 ≤ p)] (hp : 1 < p) {S : Set (Fin n → ℝ)}
    {P P' : (Fin n → ℝ) → Prop} (h : QuasiEverywhereOn p S P)
    (hPP' : ∀ x ∈ S, P x → P' x) : QuasiEverywhereOn p S P' := by
  change capacity p _ = 0
  have h0 : capacity p {x | x ∈ S ∧ ¬ P x} = 0 := h
  exact le_antisymm ((Capacity.wholeCap_mono hp
    fun x (hx : x ∈ {x | x ∈ S ∧ ¬ P' x}) =>
      (⟨hx.1, fun h' => hx.2 (hPP' x hx.1 h')⟩ : x ∈ {x | x ∈ S ∧ ¬ P x})).trans
    h0.le) zero_le

theorem KT2_qe_and {n : ℕ} {p : ℝ} [Fact (1 ≤ p)] (hp : 1 < p) {S : Set (Fin n → ℝ)}
    {P P' : (Fin n → ℝ) → Prop} (h1 : QuasiEverywhereOn p S P)
    (h2 : QuasiEverywhereOn p S P') : QuasiEverywhereOn p S (fun x => P x ∧ P' x) := by
  change capacity p _ = 0
  have h1' : capacity p {x | x ∈ S ∧ ¬ P x} = 0 := h1
  have h2' : capacity p {x | x ∈ S ∧ ¬ P' x} = 0 := h2
  refine KT2_capacity_iUnion_eq_zero hp
    (A := fun j => if j = 0 then {x | x ∈ S ∧ ¬ P x} else {x | x ∈ S ∧ ¬ P' x})
    (fun j => ?_) ?_
  · by_cases hj : j = 0
    · simp only [hj, ↓reduceIte]
      exact h1'
    · simp only [hj, ↓reduceIte]
      exact h2'
  · rintro x ⟨hxS, hx⟩
    rw [Set.mem_iUnion]
    by_cases hP : P x
    · refine ⟨1, ?_⟩
      simp only [one_ne_zero, ↓reduceIte]
      exact ⟨hxS, fun h => hx ⟨hP, h⟩⟩
    · refine ⟨0, ?_⟩
      simp only [↓reduceIte]
      exact ⟨hxS, hP⟩

theorem KT2_qe_all {n : ℕ} {p : ℝ} [Fact (1 ≤ p)] (hp : 1 < p) {S : Set (Fin n → ℝ)}
    {P : ℕ → (Fin n → ℝ) → Prop} (h : ∀ j, QuasiEverywhereOn p S (P j)) :
    QuasiEverywhereOn p S (fun x => ∀ j, P j x) := by
  change capacity p _ = 0
  refine KT2_capacity_iUnion_eq_zero hp (A := fun j => {x | x ∈ S ∧ ¬ P j x}) (fun j => h j) ?_
  rintro x ⟨hxS, hx⟩
  obtain ⟨j, hj⟩ := not_forall.1 hx
  exact Set.mem_iUnion.2 ⟨j, hxS, hj⟩

/-! ### A Sobolev function with its norm -/

/-- An `Lᵖ(Ω)` function with an `Lᵖ(Ω)` weak gradient is the value of an element `z` of
`W^{1,p}(Ω)`, and `‖z‖^p = ∫_Ω |f|^p + ∫_Ω |H|^p`. -/
theorem KT2_exists_sobolev {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)} {p : ℝ}
    [Fact (1 ≤ p)] (hp : 1 < p) {f : (Fin n → ℝ) → ℝ} {H : (Fin n → ℝ) → (Fin n → ℝ)}
    (hf : MemLp f (ENNReal.ofReal p) (volume.restrict (Ω : Set (Fin n → ℝ))))
    (hH : MemLp H (ENNReal.ofReal p) (volume.restrict (Ω : Set (Fin n → ℝ))))
    (hW : HasWeakGradient Ω f H) :
    ∃ z : SobolevSpace Ω p,
      (z.value : (Fin n → ℝ) → ℝ) =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] f ∧
      ‖z‖ ^ p = (∫ x in (Ω : Set (Fin n → ℝ)), |f x| ^ p) +
        ∫ x in (Ω : Set (Fin n → ℝ)), len (H x) ^ p := by
  have hp0 : 0 < p := by linarith
  have hH' : MemLp (fun x => WithLp.toLp 2 (H x) : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n))
      (ENNReal.ofReal p) (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)).symm.toContinuousLinearMap.comp_memLp'
      hH
  have hcoe1 := hf.coeFn_toLp
  have hcoe2 := hH'.coeFn_toLp
  refine ⟨⟨WithLp.toLp (ENNReal.ofReal p) (hf.toLp f, hH'.toLp _), ?_⟩, hcoe1, ?_⟩
  · intro i φ hφ hc hs
    obtain ⟨h1, h2, h3⟩ := hW i φ hφ hc hs
    have e1 : (fun x => (hf.toLp f : (Fin n → ℝ) → ℝ) x * fderiv ℝ φ x (Pi.single i 1))
        =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
        fun x => f x * fderiv ℝ φ x (Pi.single i 1) := by
      filter_upwards [hcoe1] with x hx
      rw [hx]
    have e2 : (fun x => (hH'.toLp _ : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)) x i * φ x)
        =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] fun x => H x i * φ x := by
      filter_upwards [hcoe2] with x hx
      rw [hx]
    refine ⟨h1.congr e1.symm, h2.congr e2.symm, ?_⟩
    rw [integral_congr_ae e1, integral_congr_ae e2, h3]
  · have hq : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp0.le
    have hq0 : 0 < (ENNReal.ofReal p).toReal := by
      rw [hq]
      exact hp0
    have hP0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.2 hp0).ne'
    have hA : ‖hf.toLp f‖ ^ p = ∫ x in (Ω : Set (Fin n → ℝ)), |f x| ^ p := by
      have hI : 0 ≤ ∫ x in (Ω : Set (Fin n → ℝ)), ‖f x‖ ^ p :=
        integral_nonneg fun x => Real.rpow_nonneg (norm_nonneg _) _
      rw [Lp.norm_toLp, hf.eLpNorm_eq_integral_rpow_norm hP0 ENNReal.ofReal_ne_top, hq,
        ENNReal.toReal_ofReal (Real.rpow_nonneg hI _), Real.rpow_inv_rpow hI hp0.ne']
      simp only [Real.norm_eq_abs]
    have hB : ‖hH'.toLp _‖ ^ p = ∫ x in (Ω : Set (Fin n → ℝ)), len (H x) ^ p := by
      have hI : 0 ≤ ∫ x in (Ω : Set (Fin n → ℝ)),
          ‖(WithLp.toLp 2 (H x) : EuclideanSpace ℝ (Fin n))‖ ^ p :=
        integral_nonneg fun x => Real.rpow_nonneg (norm_nonneg _) _
      rw [Lp.norm_toLp, hH'.eLpNorm_eq_integral_rpow_norm hP0 ENNReal.ofReal_ne_top, hq,
        ENNReal.toReal_ofReal (Real.rpow_nonneg hI _), Real.rpow_inv_rpow hI hp0.ne']
      simp only [KT2_norm_toLp]
    change ‖WithLp.toLp (ENNReal.ofReal p) (hf.toLp f, hH'.toLp _)‖ ^ p = _
    rw [WithLp.prod_norm_eq_add hq0, hq]
    simp only [WithLp.toLp_fst, WithLp.toLp_snd]
    rw [← Real.rpow_mul (add_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
      (Real.rpow_nonneg (norm_nonneg _) _)), one_div_mul_cancel hp0.ne', Real.rpow_one, hA, hB]

/-! ### Finiteness quasi everywhere -/

private theorem KT2_shifted_cap_energy {n : ℕ} {W Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    {p ν κ a s t m Cc CB1 J : ℝ} [Fact (1 ≤ p)] {N : ℕ}
    (hp1 : 1 < p) (hpN : p ≤ (N : ℝ)) (hκ0 : 0 < κ) (ha0 : 0 < a)
    (hap : a < p - 1) (hs0 : 0 < s) (hNs : (N : ℝ) * κ * s = a / 2)
    (hν : 0 < ν) (ht : 1 ≤ t) (hp1a : p - 1 - a = 1)
    (hCc : Cc = 2 * N * κ * s ^ (1 - p) / a) (hCc0 : 0 ≤ Cc)
    (hΩW : (Ω : Set (Fin n → ℝ)) ⊆ W)
    (hΩc : IsCompact (closure (Ω : Set (Fin n → ℝ))))
    (hΩcW : closure (Ω : Set (Fin n → ℝ)) ⊆ W)
    {b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    (hstW : ∀ᵐ x ∂(volume.restrict (W : Set (Fin n → ℝ))), ∀ ξ : Fin n → ℝ,
      ν * len ξ ^ p ≤ dot (b x ξ) ξ ∧ len (b x ξ) ≤ κ * ν * len ξ ^ (p - 1))
    {v g e : (Fin n → ℝ) → ℝ} {G : (Fin n → ℝ) → (Fin n → ℝ)}
    (hsupW : Positive.IsSupersolution W p b (fun x => v x + -m) G)
    (hvW : ∀ x ∈ (W : Set (Fin n → ℝ)), 0 ≤ v x + -m ∧ v x + -m ≤ t)
    (hvg : ∀ᵐ x ∂volume.restrict (W : Set (Fin n → ℝ)), v x + -m + 1 ≤ g x)
    (hgW : Integrable g (volume.restrict (W : Set (Fin n → ℝ)))) (hgnn : ∀ x, 0 ≤ g x)
    (hJ : J = ∫ x in (W : Set (Fin n → ℝ)), g x)
    (hes : ContDiff ℝ ∞ e) (hec : HasCompactSupport e) (heW : tsupport e ⊆ (W : Set (Fin n → ℝ)))
    (he0 : ∀ x, 0 ≤ e x) (he1 : ∀ x, e x ≤ 1)
    (hCB1 : ∀ x, len (fun i => fderiv ℝ e x (Pi.single i 1)) ^ p ≤ CB1) :
    Integrable (fun x => e x ^ N * len (G x) ^ p) (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
      (∫ x in (Ω : Set (Fin n → ℝ)), e x ^ N * len (G x) ^ p) ≤
        (t + 1) ^ (a + 1) * (Cc * (CB1 * J)) := by
  have hv0W : ∀ᵐ x ∂(volume.restrict (W : Set (Fin n → ℝ))), 0 ≤ v x + -m := by
    filter_upwards [ae_restrict_mem W.isOpen.measurableSet] with x hx using (hvW x hx).1
  obtain ⟨hcI, hc⟩ := PLaplace.negativePower_energy_le hp1 hpN hκ0 ha0 hap hs0 hNs hν hstW
      hsupW hv0W one_pos hes
    hec heW he0 he1
  rw [← hCc] at hc
  have hRHS : (∫ x in (W : Set (Fin n → ℝ)), (v x + -m + 1) ^ (p - 1 - a) *
      len (fun i => fderiv ℝ e x (Pi.single i 1)) ^ p) ≤ CB1 * J := by
    rw [hJ, ← integral_const_mul]
    refine integral_mono_of_nonneg ?_ (hgW.const_mul CB1) ?_
    · filter_upwards [ae_restrict_mem W.isOpen.measurableSet] with x hx
      change (0 : ℝ) ≤ _
      rw [hp1a, Real.rpow_one]
      exact mul_nonneg (by linarith [(hvW x hx).1]) (Real.rpow_nonneg (PLaplace.len_nonneg _) _)
    · filter_upwards [hvg, ae_restrict_mem W.isOpen.measurableSet] with x hx hxW
      rw [hp1a, Real.rpow_one]
      calc (v x + -m + 1) * len (fun i => fderiv ℝ e x (Pi.single i 1)) ^ p
          ≤ g x * CB1 := mul_le_mul hx (hCB1 x) (Real.rpow_nonneg (PLaplace.len_nonneg _) _)
            (hgnn x)
        _ = CB1 * g x := mul_comm _ _
  -- the energy of the cap on `Ω`
  have hT0 : 0 ≤ (t + 1) ^ (a + 1) := Real.rpow_nonneg (by linarith) _
  have hpt1 : ∀ x ∈ (W : Set (Fin n → ℝ)), e x ^ N * len (G x) ^ p ≤
      (t + 1) ^ (a + 1) * (e x ^ N * ((v x + -m + 1) ^ (-a - 1) * len (G x) ^ p)) := by
    intro x hx
    obtain ⟨h0, h1⟩ := hvW x hx
    have hU : 0 < v x + -m + 1 := by linarith
    have hw : (t + 1) ^ (-a - 1) ≤ (v x + -m + 1) ^ (-a - 1) :=
      Real.rpow_le_rpow_of_nonpos hU (by linarith) (by linarith)
    have hprod : (t + 1) ^ (a + 1) * (t + 1) ^ (-a - 1) = 1 := by
      rw [← Real.rpow_add (by linarith), show a + 1 + (-a - 1) = (0 : ℝ) by ring,
        Real.rpow_zero]
    have hA : 0 ≤ e x ^ N * len (G x) ^ p :=
      mul_nonneg (pow_nonneg (he0 x) N) (Real.rpow_nonneg (PLaplace.len_nonneg _) _)
    calc e x ^ N * len (G x) ^ p
        = (t + 1) ^ (a + 1) * ((t + 1) ^ (-a - 1) * (e x ^ N * len (G x) ^ p)) := by
          rw [← mul_assoc, hprod, one_mul]
      _ ≤ (t + 1) ^ (a + 1) * ((v x + -m + 1) ^ (-a - 1) * (e x ^ N * len (G x) ^ p)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hw hA) hT0
      _ = _ := by ring
  have hcIΩ : Integrable (fun x => e x ^ N * ((v x + -m + 1) ^ (-a - 1) * len (G x) ^ p))
      (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    hcI.mono_measure (Measure.restrict_mono hΩW le_rfl)
  have hcnn : ∀ᵐ x ∂(volume.restrict (W : Set (Fin n → ℝ))),
      0 ≤ e x ^ N * ((v x + -m + 1) ^ (-a - 1) * len (G x) ^ p) := by
    filter_upwards [ae_restrict_mem W.isOpen.measurableSet] with x hx
    have hU : 0 < v x + -m + 1 := by linarith [(hvW x hx).1]
    exact mul_nonneg (pow_nonneg (he0 x) N)
      (mul_nonneg (Real.rpow_nonneg hU.le _) (Real.rpow_nonneg (PLaplace.len_nonneg _) _))
  have hcΩ : (∫ x in (Ω : Set (Fin n → ℝ)),
        e x ^ N * ((v x + -m + 1) ^ (-a - 1) * len (G x) ^ p)) ≤
      ∫ x in (W : Set (Fin n → ℝ)), e x ^ N * ((v x + -m + 1) ^ (-a - 1) * len (G x) ^ p) :=
    setIntegral_mono_set hcI hcnn (ae_of_all _ hΩW)
  have hGΩ : MemLp G (ENNReal.ofReal p) (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    hsupW.2.1.2.1 Ω hΩc hΩcW
  have hE_meas : AEStronglyMeasurable (fun x => e x ^ N * len (G x) ^ p)
      (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    ((hes.continuous.pow N).measurable.aemeasurable.mul
      ((PLaplace.memLp_len hGΩ).aestronglyMeasurable.aemeasurable.pow_const
          p)).aestronglyMeasurable
  have hEint : Integrable (fun x => e x ^ N * len (G x) ^ p)
      (volume.restrict (Ω : Set (Fin n → ℝ))) := by
    refine (hcIΩ.const_mul ((t + 1) ^ (a + 1))).mono' hE_meas ?_
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
    rw [Real.norm_of_nonneg
      (mul_nonneg (pow_nonneg (he0 x) N) (Real.rpow_nonneg (PLaplace.len_nonneg _) _))]
    exact hpt1 x (hΩW hx)
  have hE : (∫ x in (Ω : Set (Fin n → ℝ)), e x ^ N * len (G x) ^ p) ≤
      (t + 1) ^ (a + 1) * (Cc * (CB1 * J)) := by
    calc (∫ x in (Ω : Set (Fin n → ℝ)), e x ^ N * len (G x) ^ p)
        ≤ ∫ x in (Ω : Set (Fin n → ℝ)), (t + 1) ^ (a + 1) *
            (e x ^ N * ((v x + -m + 1) ^ (-a - 1) * len (G x) ^ p)) := by
          refine integral_mono_of_nonneg (ae_of_all _ fun x => ?_)
            (hcIΩ.const_mul _) ?_
          · exact mul_nonneg (pow_nonneg (he0 x) N) (Real.rpow_nonneg (PLaplace.len_nonneg _) _)
          · filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
            exact hpt1 x (hΩW hx)
      _ = (t + 1) ^ (a + 1) * ∫ x in (Ω : Set (Fin n → ℝ)),
            e x ^ N * ((v x + -m + 1) ^ (-a - 1) * len (G x) ^ p) :=
          integral_const_mul _ _
      _ ≤ (t + 1) ^ (a + 1) * ∫ x in (W : Set (Fin n → ℝ)),
            e x ^ N * ((v x + -m + 1) ^ (-a - 1) * len (G x) ^ p) :=
          mul_le_mul_of_nonneg_left hcΩ hT0
      _ ≤ (t + 1) ^ (a + 1) * (Cc * (CB1 * J)) :=
          mul_le_mul_of_nonneg_left (hc.trans (mul_le_mul_of_nonneg_left hRHS hCc0)) hT0
  exact ⟨hEint, hE⟩

private theorem KT2_cap_test_capacity {n : ℕ} {Q W Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    {p m t r : ℝ} [Fact (1 ≤ p)] {N : ℕ}
    (hp1 : 1 < p) (ht : 1 ≤ t) (hN0 : N ≠ 0) {x0 : Fin n → ℝ} (hr0 : 0 < r)
    (hΩe : (Ω : Set (Fin n → ℝ)) = ball x0 (3 * r))
    (hWe : (W : Set (Fin n → ℝ)) = ball x0 (4 * r))
    (hΩW : (Ω : Set (Fin n → ℝ)) ⊆ W) (hWQ : (W : Set (Fin n → ℝ)) ⊆ Q)
    (hΩc : IsCompact (closure (Ω : Set (Fin n → ℝ))))
    (hΩcW : closure (Ω : Set (Fin n → ℝ)) ⊆ W)
    {u : (Fin n → ℝ) → EReal} (hulsc : LowerSemicontinuousOn u Q)
    {v e : (Fin n → ℝ) → ℝ} {G : (Fin n → ℝ) → (Fin n → ℝ)}
    (hvx : ∀ x, v x = (min (u x) ((m + t : ℝ) : EReal)).toReal)
    (hjetv : MemSobolevLoc W p hp1.le (fun x => v x + -m) G)
    (hec : HasCompactSupport e) (het : tsupport e = closedBall x0 (2 * r))
    (he0 : ∀ x, 0 ≤ e x) (he1 : ∀ x, e x ≤ 1) (heD : ∀ x ∈ ball x0 r, e x = 1)
    (heN : ContDiff ℝ ∞ (fun y => e y ^ N)) :
    ∃ ζ f : (Fin n → ℝ) → ℝ, ∃ Ψ : (Fin n → ℝ) → (Fin n → ℝ),
      (∀ x, ζ x = t⁻¹ * e x ^ N) ∧ (∀ x, 0 ≤ ζ x) ∧ (∀ x, ζ x ≤ t⁻¹) ∧
      (∀ x, (fun i => fderiv ℝ ζ x (Pi.single i 1)) =
        t⁻¹ • fun i => fderiv ℝ (fun y => e y ^ N) x (Pi.single i 1)) ∧
      (∀ x, f x = ζ x * (v x + -m)) ∧
      (∀ x, Ψ x = ζ x • G x + (v x + -m) • fun i => fderiv ℝ ζ x (Pi.single i 1)) ∧
      capacity p {y | y ∈ ball x0 r ∧ u y = ⊤} ≤ ENNReal.ofReal
        ((∫ x in (Ω : Set (Fin n → ℝ)), |f x| ^ p) +
          ∫ x in (Ω : Set (Fin n → ℝ)), len (Ψ x) ^ p) := by
  have ht0 : 0 < t := by linarith
  have hti : 0 ≤ t⁻¹ := inv_nonneg.2 ht0.le
  -- the test function `ζ (v - m)`, `ζ = t⁻¹ e^N`
  obtain ⟨ζ, hζ⟩ : ∃ ζ : (Fin n → ℝ) → ℝ, ζ = fun x => t⁻¹ * e x ^ N := ⟨_, rfl⟩
  have hζx : ∀ x, ζ x = t⁻¹ * e x ^ N := fun x => by rw [hζ]
  have hζs : ContDiff ℝ ∞ ζ := by
    rw [hζ]
    exact contDiff_const.mul heN
  have hζc : HasCompactSupport ζ := by
    rw [hζ]
    exact hec.comp_left (g := fun s : ℝ => t⁻¹ * s ^ N) (by simp [zero_pow hN0])
  have hζ0 : ∀ x, 0 ≤ ζ x := fun x => by
    rw [hζx]
    exact mul_nonneg hti (pow_nonneg (he0 x) N)
  have hζle : ∀ x, ζ x ≤ t⁻¹ := fun x => by
    rw [hζx]
    exact mul_le_of_le_one_right hti (pow_le_one₀ (he0 x) (he1 x))
  have hdζ : ∀ x, (fun i => fderiv ℝ ζ x (Pi.single i 1)) =
      t⁻¹ • fun i => fderiv ℝ (fun y => e y ^ N) x (Pi.single i 1) := by
    intro x
    have h : HasFDerivAt ζ (t⁻¹ • fderiv ℝ (fun y => e y ^ N) x) x := by
      rw [hζ]
      exact ((heN.differentiable (by simp)) x).hasFDerivAt.const_mul t⁻¹
    rw [h.fderiv]
    funext i
    simp
  obtain ⟨f, hf⟩ : ∃ f : (Fin n → ℝ) → ℝ, f = fun x => ζ x * (v x + -m) := ⟨_, rfl⟩
  have hfx : ∀ x, f x = ζ x * (v x + -m) := fun x => by rw [hf]
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : (Fin n → ℝ) → (Fin n → ℝ), Ψ = fun x =>
      ζ x • G x + (v x + -m) • fun i => fderiv ℝ ζ x (Pi.single i 1) := ⟨_, rfl⟩
  have hΨx : ∀ x, Ψ x = ζ x • G x + (v x + -m) • fun i => fderiv ℝ ζ x (Pi.single i 1) :=
    fun x => by rw [hΨ]
  have hjet : MemSobolevLoc W p hp1.le f Ψ := by
    rw [hf, hΨ]
    exact PLaplace.smooth_mul_locJet hjetv hζs hζc
  have hfΩ : MemLp f (ENNReal.ofReal p) (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    hjet.1 Ω hΩc hΩcW
  have hΨΩ : MemLp Ψ (ENNReal.ofReal p) (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    hjet.2.1 Ω hΩc hΩcW
  have hWΩ : HasWeakGradient Ω f Ψ := PLaplace.hasWeakGradient_mono hjet.2.2 hΩW
  obtain ⟨z, hzf, hzn⟩ := KT2_exists_sobolev hp1 hfΩ hΨΩ hWΩ
  have hfK : ∀ x, x ∉ closedBall x0 (2 * r) → f x = 0 := by
    intro x hx
    rw [← het] at hx
    rw [hfx, hζx, image_eq_zero_of_notMem_tsupport hx, zero_pow hN0, mul_zero, zero_mul]
  have hz0 : z ∈ zeroTraceSubspace Ω p := by
    refine mem_zeroTraceSubspace_of_isCompact z (isCompact_closedBall x0 (2 * r))
      (by rw [hΩe]; exact closedBall_subset_ball (by linarith)) ?_
    filter_upwards [hzf] with x hx hxK
    rw [hx]
    exact hfK x hxK
  obtain ⟨Z, hZ⟩ := exists_zeroExtension Ω p
  -- the open set where the extension equals `1`
  obtain ⟨S, hS⟩ : ∃ S : Set (Fin n → ℝ), S = ball x0 r ∩
      ((Q : Set (Fin n → ℝ)) ∩ u ⁻¹' Set.Ioi ((m + t : ℝ) : EReal)) := ⟨_, rfl⟩
  have hSo : IsOpen S := by
    rw [hS]
    exact isOpen_ball.inter (KT2_isOpen_superlevel hulsc _)
  have hSΩ : S ⊆ (Ω : Set (Fin n → ℝ)) := by
    rw [hS, hΩe]
    exact Set.inter_subset_left.trans (ball_subset_ball (by linarith))
  have hES : {y | y ∈ ball x0 r ∧ u y = ⊤} ⊆ S := by
    rintro y ⟨hy, hyt⟩
    rw [hS]
    refine ⟨hy, hWQ (by rw [hWe]; exact ball_subset_ball (by linarith) hy), ?_⟩
    change ((m + t : ℝ) : EReal) < u y
    rw [hyt]
    exact EReal.coe_lt_top _
  have hfS : ∀ x ∈ S, f x = 1 := by
    intro x hx
    rw [hS] at hx
    obtain ⟨hxD, -, hxu⟩ := hx
    have hxu' : ((m + t : ℝ) : EReal) < u x := hxu
    have hvx' : v x = m + t := by
      rw [hvx, min_eq_right hxu'.le, EReal.toReal_coe]
    rw [hfx, hζx, heD x hxD, one_pow, mul_one, hvx', show m + t + -m = t by ring,
      inv_mul_cancel₀ ht0.ne']
  have hae : ∀ᵐ x ∂(volume.restrict S), 1 ≤ (Z ⟨z, hz0⟩).value x := by
    filter_upwards [ae_restrict_of_ae (hZ ⟨z, hz0⟩).1,
      ae_restrict_of_ae_restrict_of_subset hSΩ hzf,
      ae_restrict_mem hSo.measurableSet] with x hx1 hx2 hx3
    rw [hx1, Set.indicator_of_mem (hSΩ hx3)]
    rw [hx2, hfS x hx3]
  have hcap : capacity p {y | y ∈ ball x0 r ∧ u y = ⊤} ≤
      ENNReal.ofReal (‖Z ⟨z, hz0⟩‖ ^ p) :=
    iInf₂_le (Z ⟨z, hz0⟩) ⟨S, hSo, hES, hae⟩
  have hnorm : ‖Z ⟨z, hz0⟩‖ = ‖z‖ := Z.norm_map ⟨z, hz0⟩
  refine ⟨ζ, f, Ψ, hζx, hζ0, hζle, hdζ, hfx, hΨx, ?_⟩
  rwa [hnorm, hzn] at hcap

private theorem KT2_cutoff_test_norm_bound {n : ℕ} {W Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    {p m t a Ct Cc CB1 CB2 J : ℝ} {N : ℕ}
    (hp1 : 1 < p) (ht : 1 ≤ t) (ha1 : a + 1 = p - 1)
    (hΩW : (Ω : Set (Fin n → ℝ)) ⊆ W)
    (hCt : Ct = J + 2 ^ p * (2 ^ (p - 1) * (Cc * (CB1 * J)) + CB2 * J))
    (hCc0 : 0 ≤ Cc) (hCB1' : 0 ≤ CB1) (hCB2' : 0 ≤ CB2) (hJ0 : 0 ≤ J)
    {v g e ζ f : (Fin n → ℝ) → ℝ} {G Ψ : (Fin n → ℝ) → (Fin n → ℝ)}
    (hvW : ∀ x ∈ (W : Set (Fin n → ℝ)), 0 ≤ v x + -m ∧ v x + -m ≤ t)
    (hvg : ∀ᵐ x ∂volume.restrict (W : Set (Fin n → ℝ)), v x + -m + 1 ≤ g x)
    (hgΩint : Integrable g (volume.restrict (Ω : Set (Fin n → ℝ))))
    (hgΩ : (∫ x in (Ω : Set (Fin n → ℝ)), g x) ≤ J)
    (he0 : ∀ x, 0 ≤ e x) (he1 : ∀ x, e x ≤ 1)
    (hCB2 : ∀ x, len (fun i => fderiv ℝ (fun y => e y ^ N) x (Pi.single i 1)) ^ p ≤ CB2)
    (hζx : ∀ x, ζ x = t⁻¹ * e x ^ N) (hζ0 : ∀ x, 0 ≤ ζ x) (hζle : ∀ x, ζ x ≤ t⁻¹)
    (hdζ : ∀ x, (fun i => fderiv ℝ ζ x (Pi.single i 1)) =
      t⁻¹ • fun i => fderiv ℝ (fun y => e y ^ N) x (Pi.single i 1))
    (hfx : ∀ x, f x = ζ x * (v x + -m))
    (hΨx : ∀ x, Ψ x = ζ x • G x + (v x + -m) • fun i => fderiv ℝ ζ x (Pi.single i 1))
    (hEint : Integrable (fun x => e x ^ N * len (G x) ^ p) (volume.restrict (Ω : Set (Fin n → ℝ))))
    (hE : (∫ x in (Ω : Set (Fin n → ℝ)), e x ^ N * len (G x) ^ p) ≤
      (t + 1) ^ (a + 1) * (Cc * (CB1 * J))) :
    (∫ x in (Ω : Set (Fin n → ℝ)), |f x| ^ p) +
      (∫ x in (Ω : Set (Fin n → ℝ)), len (Ψ x) ^ p) ≤ Ct / t := by
  have ht0 : 0 < t := by linarith
  have hti : 0 ≤ t⁻¹ := inv_nonneg.2 ht0.le
  have hp0 : 0 < p := by linarith
  -- the bound of the norm
  have hq : ∀ x ∈ (W : Set (Fin n → ℝ)), 0 ≤ t⁻¹ * (v x + -m) ∧ t⁻¹ * (v x + -m) ≤ 1 := by
    intro x hx
    obtain ⟨h0, h1⟩ := hvW x hx
    refine ⟨mul_nonneg hti h0, ?_⟩
    rw [inv_mul_le_iff₀ ht0]
    linarith
  have hpw1 : ∀ x ∈ (W : Set (Fin n → ℝ)), |f x| ^ p ≤ t⁻¹ * (v x + -m) := by
    intro x hx
    obtain ⟨hq0, hq1⟩ := hq x hx
    have hy0 := (hvW x hx).1
    have h1 : |f x| ≤ t⁻¹ * (v x + -m) := by
      rw [hfx, abs_of_nonneg (mul_nonneg (hζ0 x) hy0)]
      exact mul_le_mul_of_nonneg_right (hζle x) hy0
    calc |f x| ^ p ≤ (t⁻¹ * (v x + -m)) ^ p := Real.rpow_le_rpow (abs_nonneg _) h1 hp0.le
      _ ≤ (t⁻¹ * (v x + -m)) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge' hq0 hq1 zero_le_one hp1.le
      _ = t⁻¹ * (v x + -m) := Real.rpow_one _
  have hI1 : (∫ x in (Ω : Set (Fin n → ℝ)), |f x| ^ p) ≤ t⁻¹ * J := by
    calc (∫ x in (Ω : Set (Fin n → ℝ)), |f x| ^ p)
        ≤ ∫ x in (Ω : Set (Fin n → ℝ)), t⁻¹ * g x := by
          refine integral_mono_of_nonneg
            (ae_of_all _ fun x => Real.rpow_nonneg (abs_nonneg _) _)
            (hgΩint.const_mul _) ?_
          filter_upwards [ae_restrict_of_ae_restrict_of_subset hΩW hvg,
            ae_restrict_mem Ω.isOpen.measurableSet] with x hx hxΩ
          exact (hpw1 x (hΩW hxΩ)).trans (mul_le_mul_of_nonneg_left (by linarith) hti)
      _ = t⁻¹ * ∫ x in (Ω : Set (Fin n → ℝ)), g x := integral_const_mul _ _
      _ ≤ t⁻¹ * J := mul_le_mul_of_nonneg_left hgΩ hti
  have hpw2 : ∀ x ∈ (W : Set (Fin n → ℝ)), v x + -m + 1 ≤ g x → len (Ψ x) ^ p ≤
      2 ^ p * (t⁻¹ ^ p * (e x ^ N * len (G x) ^ p) + t⁻¹ * (CB2 * g x)) := by
    intro x hx hxg
    obtain ⟨hq0, hq1⟩ := hq x hx
    have hy0 := (hvW x hx).1
    have hL1 := PLaplace.len_nonneg (G x)
    have hL2 := PLaplace.len_nonneg (fun i => fderiv ℝ (fun y => e y ^ N) x (Pi.single i 1))
    have hsplit : len (Ψ x) ≤ ζ x * len (G x) + (t⁻¹ * (v x + -m)) *
        len (fun i => fderiv ℝ (fun y => e y ^ N) x (Pi.single i 1)) := by
      rw [hΨx]
      refine (PLaplace.len_add_le _ _).trans (le_of_eq ?_)
      rw [PLaplace.len_smul, PLaplace.len_smul, hdζ x, PLaplace.len_smul, abs_of_nonneg (hζ0 x),
        abs_of_nonneg hy0, abs_of_nonneg hti]
      ring
    have hA : (ζ x * len (G x)) ^ p ≤ t⁻¹ ^ p * (e x ^ N * len (G x) ^ p) := by
      have he1N : (e x ^ N) ^ p ≤ e x ^ N :=
        (Real.rpow_le_rpow_of_exponent_ge' (pow_nonneg (he0 x) N)
          (pow_le_one₀ (he0 x) (he1 x)) zero_le_one hp1.le).trans_eq (Real.rpow_one _)
      rw [hζx, Real.mul_rpow (mul_nonneg hti (pow_nonneg (he0 x) N)) hL1,
        Real.mul_rpow hti (pow_nonneg (he0 x) N)]
      calc t⁻¹ ^ p * (e x ^ N) ^ p * len (G x) ^ p
          = t⁻¹ ^ p * ((e x ^ N) ^ p * len (G x) ^ p) := by ring
        _ ≤ t⁻¹ ^ p * (e x ^ N * len (G x) ^ p) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right he1N (Real.rpow_nonneg hL1 p))
            (Real.rpow_nonneg hti p)
    have hB : ((t⁻¹ * (v x + -m)) *
        len (fun i => fderiv ℝ (fun y => e y ^ N) x (Pi.single i 1))) ^ p ≤
        t⁻¹ * (CB2 * g x) := by
      rw [Real.mul_rpow hq0 hL2]
      have h1 : (t⁻¹ * (v x + -m)) ^ p ≤ t⁻¹ * (v x + -m) :=
        (Real.rpow_le_rpow_of_exponent_ge' hq0 hq1 zero_le_one hp1.le).trans_eq
          (Real.rpow_one _)
      calc (t⁻¹ * (v x + -m)) ^ p *
            len (fun i => fderiv ℝ (fun y => e y ^ N) x (Pi.single i 1)) ^ p
          ≤ (t⁻¹ * (v x + -m)) * CB2 :=
            mul_le_mul h1 (hCB2 x) (Real.rpow_nonneg hL2 _) hq0
        _ ≤ (t⁻¹ * g x) * CB2 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hti) hCB2'
        _ = t⁻¹ * (CB2 * g x) := by ring
    calc len (Ψ x) ^ p ≤ (ζ x * len (G x) + (t⁻¹ * (v x + -m)) *
          len (fun i => fderiv ℝ (fun y => e y ^ N) x (Pi.single i 1))) ^ p :=
          Real.rpow_le_rpow (PLaplace.len_nonneg _) hsplit hp0.le
      _ ≤ 2 ^ p * ((ζ x * len (G x)) ^ p + ((t⁻¹ * (v x + -m)) *
          len (fun i => fderiv ℝ (fun y => e y ^ N) x (Pi.single i 1))) ^ p) :=
          KT2_add_rpow_le (mul_nonneg (hζ0 x) hL1) (mul_nonneg hq0 hL2) hp0.le
      _ ≤ 2 ^ p * (t⁻¹ ^ p * (e x ^ N * len (G x) ^ p) + t⁻¹ * (CB2 * g x)) :=
          mul_le_mul_of_nonneg_left (add_le_add hA hB) (by positivity)
  have h2p : (0 : ℝ) ≤ 2 ^ p := by positivity
  have htp : 0 ≤ t⁻¹ ^ p := Real.rpow_nonneg hti p
  have hI2 : (∫ x in (Ω : Set (Fin n → ℝ)), len (Ψ x) ^ p) ≤
      2 ^ p * (t⁻¹ ^ p * ((t + 1) ^ (a + 1) * (Cc * (CB1 * J))) + t⁻¹ * (CB2 * J)) := by
    have hint1 : Integrable (fun x => t⁻¹ ^ p * (e x ^ N * len (G x) ^ p))
        (volume.restrict (Ω : Set (Fin n → ℝ))) := hEint.const_mul _
    have hint2 : Integrable (fun x => t⁻¹ * (CB2 * g x))
        (volume.restrict (Ω : Set (Fin n → ℝ))) := (hgΩint.const_mul CB2).const_mul _
    calc (∫ x in (Ω : Set (Fin n → ℝ)), len (Ψ x) ^ p)
        ≤ ∫ x in (Ω : Set (Fin n → ℝ)),
            2 ^ p * (t⁻¹ ^ p * (e x ^ N * len (G x) ^ p) + t⁻¹ * (CB2 * g x)) := by
          refine integral_mono_of_nonneg
            (ae_of_all _ fun x => Real.rpow_nonneg (PLaplace.len_nonneg _) _)
            ((hint1.add hint2).const_mul _) ?_
          filter_upwards [ae_restrict_of_ae_restrict_of_subset hΩW hvg,
            ae_restrict_mem Ω.isOpen.measurableSet] with x hx hxΩ
          exact hpw2 x (hΩW hxΩ) hx
      _ = 2 ^ p * (t⁻¹ ^ p * (∫ x in (Ω : Set (Fin n → ℝ)), e x ^ N * len (G x) ^ p) +
            t⁻¹ * (CB2 * ∫ x in (Ω : Set (Fin n → ℝ)), g x)) := by
          rw [integral_const_mul, integral_add hint1 hint2, integral_const_mul,
            integral_const_mul, integral_const_mul]
      _ ≤ 2 ^ p * (t⁻¹ ^ p * ((t + 1) ^ (a + 1) * (Cc * (CB1 * J))) + t⁻¹ * (CB2 * J)) :=
          mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hE htp)
            (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hgΩ hCB2') hti)) h2p
  have hT : t⁻¹ ^ p * (t + 1) ^ (a + 1) ≤ 2 ^ (p - 1) * t⁻¹ := by
    rw [ha1]
    have h1 : (t + 1) ^ (p - 1) ≤ (2 * t) ^ (p - 1) :=
      Real.rpow_le_rpow (by linarith) (by linarith) (by linarith)
    have h2 : (2 * t) ^ (p - 1) = 2 ^ (p - 1) * (t ^ p / t) := by
      rw [Real.mul_rpow (by norm_num) ht0.le, Real.rpow_sub_one ht0.ne']
    have htp0 : t ^ p ≠ 0 := (Real.rpow_pos_of_pos ht0 p).ne'
    have h3 : t⁻¹ ^ p * (t ^ p / t) = t⁻¹ := by
      rw [Real.inv_rpow ht0.le, div_eq_mul_inv, ← mul_assoc, inv_mul_cancel₀ htp0, one_mul]
    calc t⁻¹ ^ p * (t + 1) ^ (p - 1) ≤ t⁻¹ ^ p * (2 * t) ^ (p - 1) :=
          mul_le_mul_of_nonneg_left h1 htp
      _ = 2 ^ (p - 1) * (t⁻¹ ^ p * (t ^ p / t)) := by
          rw [h2]
          ring
      _ = 2 ^ (p - 1) * t⁻¹ := by rw [h3]
  have hX : 0 ≤ Cc * (CB1 * J) := mul_nonneg hCc0 (mul_nonneg hCB1' hJ0)
  have hbound : (∫ x in (Ω : Set (Fin n → ℝ)), |f x| ^ p) +
      (∫ x in (Ω : Set (Fin n → ℝ)), len (Ψ x) ^ p) ≤ Ct / t := by
    have h1 : t⁻¹ ^ p * ((t + 1) ^ (a + 1) * (Cc * (CB1 * J))) ≤
        2 ^ (p - 1) * t⁻¹ * (Cc * (CB1 * J)) := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hT hX
    calc (∫ x in (Ω : Set (Fin n → ℝ)), |f x| ^ p) +
          ∫ x in (Ω : Set (Fin n → ℝ)), len (Ψ x) ^ p
        ≤ t⁻¹ * J + 2 ^ p * (t⁻¹ ^ p * ((t + 1) ^ (a + 1) * (Cc * (CB1 * J))) +
            t⁻¹ * (CB2 * J)) := add_le_add hI1 hI2
      _ ≤ t⁻¹ * J + 2 ^ p * (2 ^ (p - 1) * t⁻¹ * (Cc * (CB1 * J)) + t⁻¹ * (CB2 * J)) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add h1 le_rfl) h2p)
      _ = Ct / t := by
          rw [hCt, div_eq_mul_inv]
          ring
  exact hbound

/-- Around every point of `Q` there is an open ball `D` on which `{u = ⊤}` is polar. -/
theorem KT2_local_polar {n : ℕ} {Q : TopologicalSpace.Opens (Fin n → ℝ)} {p ν Λ : ℝ}
    [Fact (1 ≤ p)] {b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    (hp : 2 < p ∧ p < (n : ℝ)) (hνΛ : 0 < ν ∧ ν ≤ Λ) (hb : Positive.StructureOn Q p ν Λ b)
    (hm : ∀ᵐ x ∂(volume.restrict (Q : Set (Fin n → ℝ))), ∀ ξ η : Fin n → ℝ, ξ ≠ η →
      0 < dot (b x ξ - b x η) (ξ - η))
    {u : (Fin n → ℝ) → EReal} (hu : Positive.IsSuperharmonic Q p b u)
    {x0 : Fin n → ℝ} (hx0 : x0 ∈ (Q : Set (Fin n → ℝ))) :
    ∃ D : Set (Fin n → ℝ), IsOpen D ∧ x0 ∈ D ∧ capacity p {y | y ∈ D ∧ u y = ⊤} = 0 := by
  have hp1 : 1 < p := by linarith [hp.1]
  have hp0 : 0 < p := by linarith
  obtain ⟨ε, hε, hεQ⟩ := Metric.isOpen_iff.1 Q.isOpen x0 hx0
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = ε / 8 := ⟨_, rfl⟩
  have hr0 : 0 < r := by
    rw [hr]
    positivity
  have hB4 : closedBall x0 (4 * r) ⊆ (Q : Set (Fin n → ℝ)) :=
    (closedBall_subset_ball (by rw [hr]; linarith)).trans hεQ
  let W : TopologicalSpace.Opens (Fin n → ℝ) := ⟨ball x0 (4 * r), isOpen_ball⟩
  let Ω : TopologicalSpace.Opens (Fin n → ℝ) := ⟨ball x0 (3 * r), isOpen_ball⟩
  have hWe : (W : Set (Fin n → ℝ)) = ball x0 (4 * r) := rfl
  have hΩe : (Ω : Set (Fin n → ℝ)) = ball x0 (3 * r) := rfl
  have hWQ : (W : Set (Fin n → ℝ)) ⊆ (Q : Set (Fin n → ℝ)) := by
    rw [hWe]
    exact ball_subset_closedBall.trans hB4
  have hWc : IsCompact (closure (W : Set (Fin n → ℝ))) := by
    rw [hWe]
    exact (isCompact_closedBall x0 (4 * r)).of_isClosed_subset isClosed_closure
      closure_ball_subset_closedBall
  have hWcQ : closure (W : Set (Fin n → ℝ)) ⊆ (Q : Set (Fin n → ℝ)) := by
    rw [hWe]
    exact closure_ball_subset_closedBall.trans hB4
  have hΩc : IsCompact (closure (Ω : Set (Fin n → ℝ))) := by
    rw [hΩe]
    exact (isCompact_closedBall x0 (3 * r)).of_isClosed_subset isClosed_closure
      closure_ball_subset_closedBall
  have hΩcW : closure (Ω : Set (Fin n → ℝ)) ⊆ (W : Set (Fin n → ℝ)) := by
    rw [hΩe, hWe]
    exact closure_ball_subset_closedBall.trans (closedBall_subset_ball (by linarith))
  have hΩW : (Ω : Set (Fin n → ℝ)) ⊆ (W : Set (Fin n → ℝ)) := subset_closure.trans hΩcW
  have hWfin : IsFiniteMeasure (volume.restrict (W : Set (Fin n → ℝ))) :=
    isFiniteMeasure_restrict.2 (by rw [hWe]; exact measure_ball_lt_top.ne)
  -- the cutoff
  obtain ⟨e, hes, hec, het, he0, he1, heD⟩ := KT2_exists_cutoff x0 hr0
  have heW : tsupport e ⊆ (W : Set (Fin n → ℝ)) := by
    rw [het, hWe]
    exact closedBall_subset_ball (by linarith)
  -- a lower bound of `u` near `x0`
  obtain ⟨m, hmu⟩ := KT2_exists_lower hu.2.2.2.1 hu.2.2.1 (isCompact_closedBall x0 (4 * r))
    ⟨x0, mem_closedBall_self (by linarith)⟩ hB4
  have hmuW : ∀ x ∈ (W : Set (Fin n → ℝ)), (m : EReal) ≤ u x := fun x hx =>
    hmu x (ball_subset_closedBall hx)
  -- finiteness a.e. and local integrability
  obtain ⟨hfin, hmom⟩ := Positive.finiteAE_locLp_of_bSuper hp hνΛ hb hm hu
  have hn1 : (1 : ℝ) < (n : ℝ) * (p - 1) / ((n : ℝ) - p) := by
    rw [lt_div_iff₀ (by linarith [hp.2])]
    nlinarith [hp.1, hp.2]
  have huW : Integrable (fun x => (u x).toReal) (volume.restrict (W : Set (Fin n → ℝ))) := by
    have h := hmom 1 one_pos hn1 W hWc hWcQ
    rw [ENNReal.ofReal_one] at h
    exact memLp_one_iff_integrable.1 h
  obtain ⟨g, hg⟩ : ∃ g : (Fin n → ℝ) → ℝ, g = fun x => |(u x).toReal| + |m| + 1 := ⟨_, rfl⟩
  have hgx : ∀ x, g x = |(u x).toReal| + |m| + 1 := fun x => by rw [hg]
  have hgW : Integrable g (volume.restrict (W : Set (Fin n → ℝ))) := by
    rw [hg]
    exact (huW.abs.add (integrable_const _)).add (integrable_const _)
  have hgnn : ∀ x, 0 ≤ g x := fun x => by
    rw [hgx]
    positivity
  obtain ⟨J, hJ⟩ : ∃ J : ℝ, J = ∫ x in (W : Set (Fin n → ℝ)), g x := ⟨_, rfl⟩
  have hJ0 : 0 ≤ J := by
    rw [hJ]
    exact integral_nonneg hgnn
  have hgΩint : Integrable g (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    hgW.mono_measure (Measure.restrict_mono hΩW le_rfl)
  have hgΩ : (∫ x in (Ω : Set (Fin n → ℝ)), g x) ≤ J := by
    rw [hJ]
    exact setIntegral_mono_set hgW (ae_of_all _ hgnn) (ae_of_all _ hΩW)
  -- constants of the Caccioppoli inequality
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = ⌈p⌉₊ := ⟨_, rfl⟩
  have hpN : p ≤ (N : ℝ) := by
    rw [hN]
    exact Nat.le_ceil p
  have hNpos : (0 : ℝ) < N := lt_of_lt_of_le hp0 hpN
  have hN0 : N ≠ 0 := by
    rintro rfl
    simp at hNpos
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = Λ / ν := ⟨_, rfl⟩
  have hκ0 : 0 < κ := by
    rw [hκ]
    exact div_pos (hνΛ.1.trans_le hνΛ.2) hνΛ.1
  have hκν : κ * ν = Λ := by
    rw [hκ]
    exact div_mul_cancel₀ Λ hνΛ.1.ne'
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = p - 2 := ⟨_, rfl⟩
  have ha0 : 0 < a := by
    rw [ha]
    linarith [hp.1]
  have hap : a < p - 1 := by
    rw [ha]
    linarith
  have hp1a : p - 1 - a = 1 := by
    rw [ha]
    ring
  have ha1 : a + 1 = p - 1 := by
    rw [ha]
    ring
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = a / (2 * N * κ) := ⟨_, rfl⟩
  have hs0 : 0 < s := by
    rw [hs]
    positivity
  have hNs : (N : ℝ) * κ * s = a / 2 := by
    rw [hs, mul_div_assoc', div_eq_div_iff (by positivity : (0 : ℝ) < 2 * N * κ).ne'
      (by norm_num : (2 : ℝ) ≠ 0)]
    ring
  obtain ⟨Cc, hCc⟩ : ∃ Cc : ℝ, Cc = 2 * N * κ * s ^ (1 - p) / a := ⟨_, rfl⟩
  have hCc0 : 0 ≤ Cc := by
    rw [hCc]
    have := Real.rpow_nonneg hs0.le (1 - p)
    positivity
  have hstW : ∀ᵐ x ∂(volume.restrict (W : Set (Fin n → ℝ))), ∀ ξ : Fin n → ℝ,
      ν * len ξ ^ p ≤ dot (b x ξ) ξ ∧ len (b x ξ) ≤ κ * ν * len ξ ^ (p - 1) := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hWQ hb.2.2] with x hx ξ
    rw [hκν]
    exact hx ξ
  -- bounds of the gradients of the cutoffs
  obtain ⟨CB1, hCB1⟩ := KT2_grad_rpow_bdd hp0 hes hec
  have heN : ContDiff ℝ ∞ (fun y => e y ^ N) := hes.pow N
  have heNc : HasCompactSupport (fun y => e y ^ N) :=
    hec.comp_left (g := fun t : ℝ => t ^ N) (zero_pow hN0)
  obtain ⟨CB2, hCB2⟩ := KT2_grad_rpow_bdd hp0 heN heNc
  have hCB1' : 0 ≤ CB1 := le_trans (Real.rpow_nonneg (PLaplace.len_nonneg _) p) (hCB1 0)
  have hCB2' : 0 ≤ CB2 := le_trans (Real.rpow_nonneg (PLaplace.len_nonneg _) p) (hCB2 0)
  obtain ⟨Ct, hCt⟩ : ∃ Ct : ℝ,
      Ct = J + 2 ^ p * (2 ^ (p - 1) * (Cc * (CB1 * J)) + CB2 * J) := ⟨_, rfl⟩
  -- the capacity bound at the level `m + t`
  have key : ∀ t : ℝ, 1 ≤ t →
      capacity p {y | y ∈ ball x0 r ∧ u y = ⊤} ≤ ENNReal.ofReal (Ct / t) := by
    intro t ht
    have ht0 : 0 < t := by linarith
    have hti : 0 ≤ t⁻¹ := inv_nonneg.2 ht0.le
    obtain ⟨G, hG⟩ := Positive.super_upperCap_of_bSuper hp hνΛ hb hm hu (m + t)
    obtain ⟨v, hv⟩ : ∃ v : (Fin n → ℝ) → ℝ,
        v = fun x => (min (u x) ((m + t : ℝ) : EReal)).toReal := ⟨_, rfl⟩
    have hvx : ∀ x, v x = (min (u x) ((m + t : ℝ) : EReal)).toReal := fun x => by rw [hv]
    have hGv : Positive.IsSupersolution Q p b v G := by
      rw [hv]
      exact hG
    -- the cap on `W`
    have hvW : ∀ x ∈ (W : Set (Fin n → ℝ)), 0 ≤ v x + -m ∧ v x + -m ≤ t := by
      intro x hx
      obtain ⟨h1, h2⟩ := KT2_cap_bounds (hmuW x hx) (show m ≤ m + t by linarith)
      rw [hvx]
      exact ⟨by linarith, by linarith⟩
    have hvg : ∀ᵐ x ∂(volume.restrict (W : Set (Fin n → ℝ))), v x + -m + 1 ≤ g x := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hWQ hfin,
        ae_restrict_mem W.isOpen.measurableSet] with x hx hxW
      have h1 : v x ≤ (u x).toReal := by
        rw [hvx]
        exact KT2_cap_le_toReal (hmuW x hxW) (show m ≤ m + t by linarith) hx.2
      rw [hgx]
      linarith [le_abs_self (u x).toReal, neg_abs_le m]
    -- the Caccioppoli inequality for the shifted cap on `W`
    have hsupW : Positive.IsSupersolution W p b (fun x => v x + -m) G :=
      PLaplace.isSupersolution_add_const (PLaplace.isSupersolution_mono hGv hWQ) (-m)
    obtain ⟨hEint, hE⟩ := KT2_shifted_cap_energy hp1 hpN hκ0 ha0 hap hs0 hNs hνΛ.1 ht hp1a
      hCc hCc0 hΩW hΩc hΩcW hstW hsupW hvW hvg hgW hgnn hJ hes hec heW he0 he1 hCB1
    obtain ⟨ζ, f, Ψ, hζx, hζ0, hζle, hdζ, hfx, hΨx, hcap⟩ :=
      KT2_cap_test_capacity hp1 ht hN0 hr0 hΩe hWe hΩW hWQ hΩc hΩcW hu.2.2.2.1 hvx
        hsupW.2.1 hec het he0 he1 heD heN
    exact hcap.trans (ENNReal.ofReal_le_ofReal (KT2_cutoff_test_norm_bound hp1 ht ha1 hΩW hCt
      hCc0 hCB1' hCB2' hJ0 hvW hvg hgΩint hgΩ he0 he1 hCB2 hζx hζ0 hζle hdζ hfx hΨx hEint hE))
  refine ⟨ball x0 r, isOpen_ball, mem_ball_self hr0, le_antisymm ?_ zero_le⟩
  have hlim : Tendsto (fun t : ℝ => ENNReal.ofReal (Ct / t)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ => Ct / t) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have h2 := ENNReal.tendsto_ofReal h1
    rwa [ENNReal.ofReal_zero] at h2
  exact ge_of_tendsto hlim ((eventually_ge_atTop 1).mono fun t ht => key t ht)

/-- A superharmonic function is finite quasi everywhere on `Q`: a countable subcover of `Q` by
the balls of `KT2_local_polar` and countable subadditivity. -/
theorem KT2_qe_finite {n : ℕ} {Q : TopologicalSpace.Opens (Fin n → ℝ)} {p ν Λ : ℝ}
    [Fact (1 ≤ p)] {b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    (hp : 2 < p ∧ p < (n : ℝ)) (hνΛ : 0 < ν ∧ ν ≤ Λ) (hb : Positive.StructureOn Q p ν Λ b)
    (hm : ∀ᵐ x ∂(volume.restrict (Q : Set (Fin n → ℝ))), ∀ ξ η : Fin n → ℝ, ξ ≠ η →
      0 < dot (b x ξ - b x η) (ξ - η))
    {u : (Fin n → ℝ) → EReal} (hu : Positive.IsSuperharmonic Q p b u) :
    QuasiEverywhereOn p (Q : Set (Fin n → ℝ)) (fun x => u x ≠ ⊤) := by
  have hp1 : 1 < p := by linarith [hp.1]
  set S : Set (Set (Fin n → ℝ)) :=
    {D | IsOpen D ∧ capacity p {y | y ∈ D ∧ u y = ⊤} = 0} with hS
  obtain ⟨T, hTc, hTS, hTU⟩ := TopologicalSpace.isOpen_sUnion_countable S (fun s hs => hs.1)
  have hQ : (Q : Set (Fin n → ℝ)) ⊆ ⋃₀ S := by
    intro x hx
    obtain ⟨D, hDo, hxD, hD⟩ := KT2_local_polar hp hνΛ hb hm hu hx
    exact ⟨D, ⟨hDo, hD⟩, hxD⟩
  obtain ⟨F, hF⟩ := Set.countable_iff_exists_subset_range.1 hTc
  change capacity p _ = 0
  refine KT2_capacity_iUnion_eq_zero hp1
    (A := fun j => {y | F j ∈ T ∧ y ∈ F j ∧ u y = ⊤}) (fun j => ?_) ?_
  · by_cases hj : F j ∈ T
    · obtain ⟨-, hFj⟩ := hTS hj
      refine le_antisymm ((Capacity.wholeCap_mono hp1
        fun y (hy : y ∈ {y | F j ∈ T ∧ y ∈ F j ∧ u y = ⊤}) =>
          (⟨hy.2.1, hy.2.2⟩ : y ∈ {y | y ∈ F j ∧ u y = ⊤})).trans hFj.le) zero_le
    · have h0 : {y | F j ∈ T ∧ y ∈ F j ∧ u y = ⊤} = ∅ :=
        Set.eq_empty_of_forall_notMem fun y hy => hj hy.1
      change capacity p {y | F j ∈ T ∧ y ∈ F j ∧ u y = ⊤} = 0
      rw [h0]
      exact PLaplace.capacity_empty hp1
  · rintro x ⟨hxQ, hx⟩
    have hxT : x ∈ ⋃₀ T := hTU ▸ hQ hxQ
    obtain ⟨s, hsT, hxs⟩ := hxT
    obtain ⟨j, rfl⟩ := hF hsT
    exact Set.mem_iUnion.2 ⟨j, hsT, hxs, not_not.1 hx⟩

/-- Extended reals with the same caps at every positive integer level are equal. -/
theorem KT2_eq_of_caps {a c : EReal}
    (h : ∀ j : ℕ, min a (((j : ℝ) + 1 : ℝ) : EReal) = min c (((j : ℝ) + 1 : ℝ) : EReal)) :
    a = c := by
  have key : ∀ a c : EReal,
      (∀ j : ℕ, min a (((j : ℝ) + 1 : ℝ) : EReal) = min c (((j : ℝ) + 1 : ℝ) : EReal)) →
      a ≠ ⊤ → a = c := by
    intro a c h ha
    obtain ⟨j, hj⟩ : ∃ j : ℕ, a < (((j : ℝ) + 1 : ℝ) : EReal) := by
      induction a using EReal.rec with
      | bot => exact ⟨0, EReal.bot_lt_coe _⟩
      | coe x =>
        obtain ⟨j, hj⟩ := exists_nat_gt x
        exact ⟨j, EReal.coe_lt_coe_iff.2 (by linarith)⟩
      | top => exact absurd rfl ha
    have h1 := h j
    rw [min_eq_left hj.le] at h1
    rcases le_total c (((j : ℝ) + 1 : ℝ) : EReal) with hc | hc
    · rw [min_eq_left hc] at h1
      exact h1
    · rw [min_eq_right hc] at h1
      exact absurd h1 hj.ne
  by_cases ha : a = ⊤
  · by_cases hc : c = ⊤
    · rw [ha, hc]
    · exact (key c a (fun j => (h j).symm) hc).symm
  · exact key a c h ha

end KT2_helpers

/-- For `2 < p < n` and a KKT field on the open `Q`, a superharmonic `u` is itself a truncation
version of its caps, is finite quasi everywhere on `Q`, and equals every truncation version quasi
everywhere on `Q`. -/
theorem truncationRep_of_superharmonic {n : ℕ} (Q : TopologicalSpace.Opens (Fin n → ℝ))
    (p ν Λ : ℝ) [Fact (1 ≤ p)] (b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (u : (Fin n → ℝ) → EReal) (hp : 2 < p) (hpn : p < (n : ℝ)) (hν : 0 < ν) (hΛ : 0 < Λ)
    (hb : Positive.StructureOn Q p ν Λ b)
    (hm : ∀ᵐ x ∂(volume.restrict (Q : Set (Fin n → ℝ))), ∀ ξ η : Fin n → ℝ, ξ ≠ η →
      0 < dot (b x ξ - b x η) (ξ - η))
    (hu : Positive.IsSuperharmonic Q p b u) :
    IsTruncationRep Q p u u ∧ QuasiEverywhereOn p (Q : Set (Fin n → ℝ)) (fun x => u x ≠ ⊤) ∧
      ∀ ū : (Fin n → ℝ) → EReal, IsTruncationRep Q p u ū →
        QuasiEverywhereOn p (Q : Set (Fin n → ℝ)) (fun x => ū x = u x) := by
  have _ : 0 < Λ := hΛ
  have hp1 : 1 < p := by linarith
  have hp2 : 2 < p ∧ p < (n : ℝ) := ⟨hp, hpn⟩
  have hνΛ : 0 < ν ∧ ν ≤ max ν Λ := ⟨hν, le_max_left _ _⟩
  have hb' : Positive.StructureOn Q p ν (max ν Λ) b := PLaplace.structureOn_mono_growth hb
      (le_max_right _ _)
  have hbot : ∀ x ∈ (Q : Set (Fin n → ℝ)), u x ≠ ⊥ := hu.2.2.1
  refine ⟨⟨hp1, hbot, ?_, fun k hk => ?_⟩, KT2_qe_finite hp2 hνΛ hb' hm hu, fun ū hū => ?_⟩
  · have h1 : LowerSemicontinuous ((Q : Set (Fin n → ℝ)).domRestrict u) :=
      lowerSemicontinuous_restrict_iff.2 hu.2.2.2.1
    exact h1.measurable
  · obtain ⟨-, ⟨w, hwm, hwae, hwqc⟩, huniq⟩ := Positive.upperCap_precise hp2 hνΛ hb' hm hu k
    obtain ⟨G, hG⟩ := Positive.super_upperCap_of_bSuper hp2 hνΛ hb' hm hu k
    refine ⟨w, ⟨G, hG.2.1⟩, hwae, hwm, hwqc, ?_⟩
    refine KT2_qe_mono hp1 (huniq w hwae hwqc) fun x hx hwx => ?_
    have hwx' : w x = (min (u x) (k : EReal)).toReal := hwx
    rw [hwx']
    exact (KT2_coe_cap (hbot x hx) k).symm
  · obtain ⟨-, -, -, hū'⟩ := hū
    have hj : ∀ j : ℕ, QuasiEverywhereOn p (Q : Set (Fin n → ℝ))
        (fun x => min (ū x) (((j : ℝ) + 1 : ℝ) : EReal) =
          min (u x) (((j : ℝ) + 1 : ℝ) : EReal)) := by
      intro j
      have hk : (0 : ℝ) < (j : ℝ) + 1 := by positivity
      obtain ⟨z, -, hzae, -, hzqc, hzq⟩ := hū' _ hk
      obtain ⟨-, -, huniq⟩ := Positive.upperCap_precise hp2 hνΛ hb' hm hu ((j : ℝ) + 1)
      refine KT2_qe_mono hp1 (KT2_qe_and hp1 hzq (huniq z hzae hzqc)) fun x hx hxx => ?_
      obtain ⟨h1, h2⟩ := hxx
      have h2' : z x = (min (u x) (((j : ℝ) + 1 : ℝ) : EReal)).toReal := h2
      rw [h1, h2']
      exact KT2_coe_cap (hbot x hx) _
    exact KT2_qe_mono hp1 (KT2_qe_all hp1 hj) fun x _ hx => KT2_eq_of_caps hx

end PLaplace.Testing

end
