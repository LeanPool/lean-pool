/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Library.Positive.RieszMeasure.Ext
public import LeanPool.SolaUnique.Library.Positive.RieszMeasure.Moments
public import LeanPool.SolaUnique.Library.Positive.RieszMeasure.Gradient
public import LeanPool.SolaUnique.Library.Positive.UpperTruncation.Caps
public import LeanPool.SolaUnique.Library.Positive.UpperTruncation.Defs
public import LeanPool.SolaUnique.Library.Sobolev.BallEmbedding.Defs
public import LeanPool.SolaUnique.Library.Measure.SignedRadon.Positive
public import LeanPool.SolaUnique.Library.Positive.WeakHarnack.Assembly
public import LeanPool.SolaUnique.Library.Sobolev.ScalarChain.Lipschitz
public import LeanPool.SolaUnique.Library.Sobolev.ACL.Defs
public import LeanPool.SolaUnique.Library.Positive.Weak.Defs
public import LeanPool.SolaUnique.Library.Positive.RieszMeasure.Defs
public import LeanPool.SolaUnique.Frozen.Definitions
public import Mathlib.Data.EReal.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.Analysis.Convex.Cone.Extension
public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Mathlib.Algebra.Order.Module.PositiveLinearMap
public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
public import LeanPool.SolaUnique.Library.Common.Potential.FluxMeasure

/-!
# The Riesz measure of a superharmonic function

For `2 < p < n`, `0 < ν ≤ Λ`, a structural strictly monotone field `b` on the open `Q` and a
superharmonic `u`, there is exactly one regular locally finite measure `μ` on the subtype `↥Q`
with `IsRieszMeasure Q b u μ` (`PLaplace.Positive.existsUnique_rieszMeasure`).

The proof.
1. Gradient and finiteness. `exists_weakGradient_upperCaps` gives one `G` with
   `(u x).toReal ∈ W^{1,s}_loc(Q)` for `1 ≤ s < n(p-1)/(n-1)`, in particular for `s = 1` and
   `s = p - 1`, and caps `min(u, k)` in `W^{1,p}_loc(Q)` with gradients `1_{u<k} G`; local
   integrability and gradient moments
   (`finiteAE_locLp_of_bSuper`) gives `u` finite a.e. in `Q`.
2. Flux (`SR4_memLpLoc_flux`, `PLaplace.integrable_flux`). The Carathéodory composition
   `x ↦ b(x, G x)` is measurable, and `|b(x, G)| ≤ Λ |G|^{p-1}` with `G ∈ L^{p-1}_loc` puts it in
   `L¹_loc(Q)`; against `Dφ`, `φ` smooth with compact support in `Q`, it is integrable on `Q`.
3. Positivity (`SR4_flux_nonneg`). Each cap is a supersolution (the upper truncation theorem
`super_upperCap_of_bSuper`)
   whose gradient agrees a.e. with `1_{u<k} G` (`PLaplace.weakGradient_ae_eq_of_memLpLoc`), so
   `∫_Q b(x, 1_{u<k} G) · Dφ ≥ 0` for `φ ≥ 0`. Since `b(x, 0) = 0` a.e. `SR4_b_zero` and `u` is
   finite a.e., these integrands equal `b(x, G) · Dφ` for all large `k` and are dominated by its
   absolute value; dominated convergence gives `∫_Q b(x, G) · Dφ ≥ 0`.
4. Measure (`PLaplace.exists_measure_of_nonneg_flux`). The restrictions of the smooth tests to `↥Q`
   (`PLaplace.smoothCompactTests`, `PLaplace.restrictSmoothTest`) form a subspace of `C_c(↥Q, ℝ)`
   on which the flux functional
   (`PLaplace.smoothTestFlux`) is linear and nonnegative on nonnegative elements, and every `y ∈
   C_c(↥Q, ℝ)` lies
   above minus some test (`PLaplace.exists_nonneg_smoothTest_dominating`: a constant times a
   smooth cutoff, equal to `1` on
   the support of `y`, from `exists_contDiff_support_eq_eq_one_iff`). The M. Riesz extension
   theorem (`riesz_extension`, for the cone `PLaplace.nonnegSmoothTestCone` of nonnegative
   functions) extends the
   functional to a positive linear functional on `C_c(↥Q, ℝ)`, and Riesz–Markov–Kakutani
   (`RealRMK.rieszMeasure`, `RealRMK.integral_rieszMeasure`, `RealRMK.regular_rieszMeasure`)
   represents it by a regular measure, locally finite since `↥Q` is locally compact.
5. Uniqueness. Two Riesz measures come with weak gradients of the same function, which agree a.e.
   (`PLaplace.weakGradient_ae_eq_of_memLpLoc`), so their smooth-test integrals agree, and the
   Riesz identity on smooth tests
   (`measure_ext_of_smoothTests`) identifies the measures.
-/

public section

open MeasureTheory Filter Topology
open scoped ContDiff

namespace PLaplace.Positive

section SR4_helpers

open Metric
open scoped CompactlySupported

/-! ### The flux -/

/-- The growth bound gives `b(x, 0) = 0` for a.e. `x ∈ Q`. -/
theorem SR4_b_zero {n : ℕ} {Q : TopologicalSpace.Opens (Fin n → ℝ)} {p ν Λ : ℝ}
    {b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)} (hp : 1 < p) (hb : StructureOn Q p ν Λ b) :
    ∀ᵐ x ∂(volume.restrict (Q : Set (Fin n → ℝ))), b x 0 = 0 := by
  filter_upwards [hb.2.2] with x hx
  have h := (hx 0).2
  have h0 : len (0 : Fin n → ℝ) = 0 := by simp [len, dot]
  rw [h0, Real.zero_rpow (by linarith), mul_zero] at h
  exact norm_le_zero_iff.1 ((PLaplace.norm_le_len _).trans h)

/-- The flux `b(·, G)` of a gradient `G ∈ L^{p-1}_loc` is in `L¹_loc`. -/
theorem SR4_memLpLoc_flux {n : ℕ} {Q : TopologicalSpace.Opens (Fin n → ℝ)} {p ν Λ : ℝ}
    {b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)} (hΛ : 0 ≤ Λ) (hb : StructureOn Q p ν Λ b)
    {hr : 1 ≤ p - 1} {G : (Fin n → ℝ) → (Fin n → ℝ)} (hG : MemLpLoc Q (p - 1) hr G) :
    MemLpLoc Q 1 le_rfl (fun x => b x (G x)) := by
  intro V hVc hVQ
  have hVQ' : (V : Set (Fin n → ℝ)) ⊆ Q := subset_closure.trans hVQ
  have hGV := hG V hVc hVQ
  have hcar : IsCaratheodory V b :=
    ⟨fun z => (hb.2.1.1 z).mono_measure (Measure.restrict_mono hVQ' le_rfl),
      ae_restrict_of_ae_restrict_of_subset hVQ' hb.2.1.2⟩
  have hm := PLaplace.aestronglyMeasurable_flux hcar hGV.aestronglyMeasurable
  have hlen : Integrable (fun x => len (G x) ^ (p - 1)) (volume.restrict (V : Set (Fin n → ℝ)))
      := by
    have h := (PLaplace.memLp_len hGV).integrable_norm_rpow
      (by rw [Ne, ENNReal.ofReal_eq_zero, not_le]; linarith) ENNReal.ofReal_ne_top
    rw [ENNReal.toReal_ofReal (by linarith)] at h
    refine h.congr (Eventually.of_forall fun x => ?_)
    change ‖len (G x)‖ ^ (p - 1) = len (G x) ^ (p - 1)
    rw [Real.norm_of_nonneg (PLaplace.len_nonneg _)]
  have hbound : MemLp (fun x => Λ * len (G x) ^ (p - 1)) (ENNReal.ofReal 1)
      (volume.restrict (V : Set (Fin n → ℝ))) := by
    rw [ENNReal.ofReal_one, memLp_one_iff_integrable]
    exact hlen.const_mul Λ
  refine hbound.of_le hm ?_
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hVQ' hb.2.2] with x hx
  rw [Real.norm_of_nonneg (mul_nonneg hΛ (Real.rpow_nonneg (PLaplace.len_nonneg _) _))]
  exact (PLaplace.norm_le_len _).trans (hx (G x)).2

/-! ### Tests, restriction, and the flux functional -/

/-- Positivity of the flux functional: the cap fluxes are nonnegative on nonnegative tests and
converge to the flux of `G` by dominated convergence. -/
theorem SR4_flux_nonneg {n : ℕ} {Q : TopologicalSpace.Opens (Fin n → ℝ)} {p ν Λ : ℝ}
    {b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)} (hp : 1 < p) (hb : StructureOn Q p ν Λ b)
    {u : (Fin n → ℝ) → EReal} {G : (Fin n → ℝ) → (Fin n → ℝ)}
    (hfin : ∀ᵐ x ∂(volume.restrict (Q : Set (Fin n → ℝ))), u x ≠ ⊥ ∧ u x ≠ ⊤)
    (hflux : MemLpLoc Q 1 le_rfl (fun x => b x (G x)))
    (hcap : ∀ k : ℕ, ∀ φ : (Fin n → ℝ) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ (Q : Set (Fin n → ℝ)) → (∀ x, 0 ≤ φ x) →
      Integrable (fun x => dot (b x (if u x < ((k : ℝ) : EReal) then G x else 0))
          (fun i => fderiv ℝ φ x (Pi.single i 1))) (volume.restrict (Q : Set (Fin n → ℝ))) ∧
        0 ≤ ∫ x in (Q : Set (Fin n → ℝ)),
          dot (b x (if u x < ((k : ℝ) : EReal) then G x else 0))
            (fun i => fderiv ℝ φ x (Pi.single i 1)))
    (φ : (Fin n → ℝ) → ℝ) (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (hφQ : tsupport φ ⊆ (Q : Set (Fin n → ℝ))) (hφ0 : ∀ x, 0 ≤ φ x) :
    0 ≤ ∫ x in (Q : Set (Fin n → ℝ)),
      dot (b x (G x)) (fun i => fderiv ℝ φ x (Pi.single i 1)) := by
  have hb0 := SR4_b_zero hp hb
  have hint := PLaplace.integrable_flux hflux hφ hφc hφQ
  have hlim : Tendsto (fun k : ℕ => ∫ x in (Q : Set (Fin n → ℝ)),
      dot (b x (if u x < ((k : ℝ) : EReal) then G x else 0))
        (fun i => fderiv ℝ φ x (Pi.single i 1))) atTop
      (𝓝 (∫ x in (Q : Set (Fin n → ℝ)),
        dot (b x (G x)) (fun i => fderiv ℝ φ x (Pi.single i 1)))) := by
    refine tendsto_integral_of_dominated_convergence
      (fun x => ‖dot (b x (G x)) (fun i => fderiv ℝ φ x (Pi.single i 1))‖)
      (fun k => (hcap k φ hφ hφc hφQ hφ0).1.aestronglyMeasurable) hint.norm (fun k => ?_) ?_
    · filter_upwards [hb0] with x hx
      split_ifs
      · exact le_rfl
      · rw [hx]
        simp [dot]
    · filter_upwards [hfin] with x hx
      refine tendsto_const_nhds.congr' ?_
      obtain ⟨N, hN⟩ := exists_nat_gt (u x).toReal
      filter_upwards [eventually_ge_atTop N] with k hk
      have hlt : u x < ((k : ℝ) : EReal) := by
        rw [← EReal.coe_toReal hx.2 hx.1, EReal.coe_lt_coe_iff]
        exact hN.trans_le (Nat.cast_le.2 hk)
      simp only [hlt, ite_true]
  exact ge_of_tendsto' hlim fun k => (hcap k φ hφ hφc hφQ hφ0).2

end SR4_helpers

/-- Under the same hypotheses every superharmonic `u` has exactly one Riesz measure: a regular
locally finite measure `μ` on the open subtype `Q` with `-div b(x, Du) = μ` on smooth tests. -/
theorem existsUnique_rieszMeasure {n : ℕ} {Q : TopologicalSpace.Opens (Fin n → ℝ)} {p ν Λ : ℝ}
    {b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    (hp : 2 < p ∧ p < (n : ℝ)) (hνΛ : 0 < ν ∧ ν ≤ Λ) (hb : StructureOn Q p ν Λ b)
    (hm : ∀ᵐ x ∂(volume.restrict (Q : Set (Fin n → ℝ))), ∀ ξ η : Fin n → ℝ, ξ ≠ η →
      0 < dot (b x ξ - b x η) (ξ - η))
    {u : (Fin n → ℝ) → EReal} (hu : IsSuperharmonic Q p b u) :
    ∃! μ : Measure Q, IsRieszMeasure Q b u μ := by
  have hp1 : 1 < p := by linarith [hp.1]
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by linarith [hp.1, hp.2]
  have hs1 : (1 : ℝ) < (n : ℝ) * (p - 1) / ((n : ℝ) - 1) := by
    rw [lt_div_iff₀ hn1]
    nlinarith [hp.1, hp.2]
  have hsp : p - 1 < (n : ℝ) * (p - 1) / ((n : ℝ) - 1) := by
    rw [lt_div_iff₀ hn1]
    nlinarith [hp.1, hp.2]
  have hpm : (1 : ℝ) ≤ p - 1 := by linarith [hp.1]
  obtain ⟨hfin, -⟩ := finiteAE_locLp_of_bSuper hp hνΛ hb hm hu
  obtain ⟨G, hGs, hGcap, -, -⟩ := exists_weakGradient_upperCaps hp hνΛ hb hm hu
  have hG1 : MemSobolevLoc Q 1 le_rfl (fun x => (u x).toReal) G := hGs 1 le_rfl hs1
  have hGp : MemSobolevLoc Q (p - 1) hpm (fun x => (u x).toReal) G := hGs (p - 1) hpm hsp
  have hflux : MemLpLoc Q 1 le_rfl (fun x => b x (G x)) :=
    SR4_memLpLoc_flux (hνΛ.1.le.trans hνΛ.2) hb hGp.2.1
  have hcap : ∀ k : ℕ, ∀ φ : (Fin n → ℝ) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ (Q : Set (Fin n → ℝ)) → (∀ x, 0 ≤ φ x) →
      Integrable (fun x => dot (b x (if u x < ((k : ℝ) : EReal) then G x else 0))
          (fun i => fderiv ℝ φ x (Pi.single i 1))) (volume.restrict (Q : Set (Fin n → ℝ))) ∧
        0 ≤ ∫ x in (Q : Set (Fin n → ℝ)),
          dot (b x (if u x < ((k : ℝ) : EReal) then G x else 0))
            (fun i => fderiv ℝ φ x (Pi.single i 1)) := by
    intro k φ hφ hφc hφQ hφ0
    obtain ⟨Gc, hGc⟩ := super_upperCap_of_bSuper hp hνΛ hb hm hu (k : ℝ)
    obtain ⟨_, hGcS, hGct⟩ := hGc
    have hae : Gc =ᵐ[volume.restrict (Q : Set (Fin n → ℝ))]
        fun x => if u x < ((k : ℝ) : EReal) then G x else 0 :=
      PLaplace.weakGradient_ae_eq_of_memLpLoc hGcS (hGcap (k : ℝ))
    obtain ⟨h1, h2⟩ := hGct φ hφ hφc hφQ hφ0
    have e : (fun x => dot (b x (Gc x)) (fun i => fderiv ℝ φ x (Pi.single i 1)))
        =ᵐ[volume.restrict (Q : Set (Fin n → ℝ))]
        fun x => dot (b x (if u x < ((k : ℝ) : EReal) then G x else 0))
          (fun i => fderiv ℝ φ x (Pi.single i 1)) := by
      filter_upwards [hae] with x hx
      rw [hx]
    exact ⟨h1.congr e, (integral_congr_ae e) ▸ h2⟩
  obtain ⟨μ, hreg, hlf, hid⟩ := PLaplace.exists_measure_of_nonneg_flux Q (fun x => b x (G x)) hflux
    (SR4_flux_nonneg hp1 hb hfin hflux hcap)
  refine ⟨μ, ⟨hfin, hreg, hlf, G, hG1, hflux, hid⟩, fun ν' hν' => ?_⟩
  obtain ⟨-, hνreg, -, H, hH1, -, hHid⟩ := hν'
  have hGH : H =ᵐ[volume.restrict (Q : Set (Fin n → ℝ))] G :=
      PLaplace.weakGradient_ae_eq_of_memLpLoc hH1 hG1
  refine measure_ext_of_smoothTests Q ν' μ hνreg hreg fun φ hφ hφc hφQ => ?_
  rw [← hHid φ hφ hφc hφQ, ← hid φ hφ hφc hφQ]
  refine integral_congr_ae ?_
  filter_upwards [hGH] with x hx
  rw [hx]

end PLaplace.Positive

end
