/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Library.Sobolev.Product.Global
public import LeanPool.SolaUnique.Frozen.Structure.IsCaratheodory
public import LeanPool.SolaUnique.Library.DMOP.Existence.Tail.GradientMoments
public import LeanPool.SolaUnique.Library.Common.Sobolev.EnergyNorms
public import LeanPool.SolaUnique.Library.Common.CoordinateGeometry
public import LeanPool.SolaUnique.Library.Common.Flux
public import LeanPool.SolaUnique.Library.Common.Sobolev.SobolevGraph
public import LeanPool.SolaUnique.Library.Common.Sobolev.SobolevTests
public import LeanPool.SolaUnique.Library.Common.Sobolev.Truncation

/-!
# Product tests of the energy solutions

Establish the zero-trace property and the gradient of the product tests,
then test the energy equation with them.
-/

public section

open MeasureTheory Filter Topology

namespace PLaplace.DMOP

open scoped ContDiff

/-- The jet of `h(w) φ` for `w ∈ W^{1,p}(Ω)`, a bounded Lipschitz `h` and a bounded
`φ ∈ W^{1,p}(Ω)`: it is an element of `W^{1,p}(Ω)` with gradient `h(w) Dφ + φ h'(w) Dw` by the
chain and product rules. -/
theorem DE1_comp_mul_jet {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    (hΩ : Bornology.IsBounded (Ω : Set (Fin n → ℝ))) {p : ℝ} [Fact (1 ≤ p)]
    {h : ℝ → ℝ} {L : NNReal} (hL : LipschitzWith L h) {Ch : ℝ} (hCh : ∀ t, |h t| ≤ Ch)
    {φ : (Fin n → ℝ) → ℝ} {Gφ : (Fin n → ℝ) → (Fin n → ℝ)}
    (hφ : MemSobolev Ω p Fact.out φ Gφ)
    (hφb : MemLp φ ⊤ (volume.restrict (Ω : Set (Fin n → ℝ)))) (w : SobolevSpace Ω p) :
    ∃ z : SobolevSpace Ω p,
      z.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (fun x => h (w.value x) * φ x) ∧
      (fun x => WithLp.ofLp (z.grad x)) =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
        (fun x => h (w.value x) • Gφ x + φ x • (deriv h (w.value x) • WithLp.ofLp (w.grad x))) := by
  have : IsFiniteMeasure (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    isFiniteMeasure_restrict.2 hΩ.measure_lt_top.ne
  have hp1 : (1 : ℝ) ≤ p := Fact.out
  have hfb : MemLp (h ∘ ⇑w.value) ⊤ (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    memLp_top_of_bound (hL.continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable _)) Ch
      (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs]
        exact hCh _)
  have hfS := lipschitz_comp_jet hp1 (memSobolev_of_sobolevSpace w) hL (hfb.mono_exponent le_top)
  have hprod := (bounded_mul_jet hp1 hfS hφ hfb hφb).1
  exact exists_sobolev_of_memSobolev_fact hprod

/-- A norm bound for the jets of `DE1_comp_mul_jet`: `‖z‖ ≤ c₁ + c₂ ‖Dw‖ₚ` whenever `z` has value
`h(w) φ` and gradient `h(w) Dφ + φ h'(w) Dw`, with `c₁, c₂` depending only on `h` and `φ`. -/
theorem DE1_comp_mul_norm_le {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    (hΩ : Bornology.IsBounded (Ω : Set (Fin n → ℝ))) {p : ℝ} [Fact (1 ≤ p)]
    {h : ℝ → ℝ} {L : NNReal} (hL : LipschitzWith L h) {Ch : ℝ} (hCh : ∀ t, |h t| ≤ Ch)
    {φ : (Fin n → ℝ) → ℝ} {Gφ : (Fin n → ℝ) → (Fin n → ℝ)}
    (hφ : MemSobolev Ω p Fact.out φ Gφ)
    (hφb : MemLp φ ⊤ (volume.restrict (Ω : Set (Fin n → ℝ)))) :
    ∃ c₁ c₂ : ℝ, ∀ w z : SobolevSpace Ω p,
      z.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (fun x => h (w.value x) * φ x) →
      (fun x => WithLp.ofLp (z.grad x)) =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
        (fun x => h (w.value x) • Gφ x + φ x • (deriv h (w.value x) • WithLp.ofLp (w.grad x))) →
      ‖z‖ ≤ c₁ + c₂ * ‖w.grad‖ := by
  have : IsFiniteMeasure (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    isFiniteMeasure_restrict.2 hΩ.measure_lt_top.ne
  have hp1 : (1 : ℝ) ≤ p := Fact.out
  have hCh0 : 0 ≤ Ch := (abs_nonneg _).trans (hCh 0)
  obtain ⟨Cφ, hCφ0, hCφ⟩ : ∃ Cφ : ℝ, 0 ≤ Cφ ∧
      ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), |φ x| ≤ Cφ :=
    ⟨_, lpNorm_nonneg, (ae_le_lpNorm_exponent_top hφb).mono fun x hx => by
      rwa [Real.norm_eq_abs] at hx⟩
  set c0 : ℝ := ((measureUnivNNReal (volume.restrict (Ω : Set (Fin n → ℝ)))) : ℝ) ^
    (ENNReal.ofReal p).toReal⁻¹ with hc0
  have hE : MemLp (fun x => (EuclideanSpace.equiv (Fin n) ℝ).symm (Gφ x)) (ENNReal.ofReal p)
      (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    (EuclideanSpace.equiv (Fin n) ℝ).symm.toContinuousLinearMap.comp_memLp' hφ.2.1
  have hGφl : MemLp (fun x => len (Gφ x)) (ENNReal.ofReal p)
      (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    hE.norm.ae_eq (Eventually.of_forall fun x => by
      simp only
      rw [norm_ofLp_eq_len]
      rfl)
  set Kφ : ℝ := (eLpNorm (fun x => len (Gφ x)) (ENNReal.ofReal p)
    (volume.restrict (Ω : Set (Fin n → ℝ)))).toReal with hKφ
  refine ⟨c0 * (Ch * Cφ) + Ch * Kφ, Cφ * L, fun w z hzv hzg => ?_⟩
  have hvalb : ‖z.value‖ ≤ c0 * (Ch * Cφ) := by
    refine (Lp.norm_le_of_ae_bound (C := Ch * Cφ) (by positivity) ?_).trans
      (le_of_eq (by rw [hc0]))
    filter_upwards [hzv, hCφ] with x h1 h2
    rw [h1, Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hCh _) h2 (abs_nonneg _) hCh0
  have hgradb : ‖z.grad‖ ≤ Ch * Kφ + Cφ * L * ‖w.grad‖ := by
    have hpt : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), ‖z.grad x‖ ≤
        ‖Ch * len (Gφ x) + Cφ * L * ‖w.grad x‖‖ := by
      filter_upwards [hzg, hCφ] with x h1 h2
      rw [Real.norm_of_nonneg (by
        have := len_nonneg (Gφ x)
        positivity)]
      have e1 : ‖z.grad x‖ = ‖WithLp.toLp 2 (WithLp.ofLp (z.grad x))‖ := rfl
      have hd : |deriv h (w.value x)| ≤ L := by
        rw [← Real.norm_eq_abs]
        exact norm_deriv_le_of_lipschitz hL
      rw [e1, h1, WithLp.toLp_add, WithLp.toLp_smul, WithLp.toLp_smul, WithLp.toLp_smul]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, norm_smul, norm_ofLp_eq_len, Real.norm_eq_abs, Real.norm_eq_abs,
        Real.norm_eq_abs]
      have e2 : ‖WithLp.toLp 2 (WithLp.ofLp (w.grad x))‖ = ‖w.grad x‖ := rfl
      rw [e2]
      have := len_nonneg (Gφ x)
      have := norm_nonneg (w.grad x)
      have h3 : |h (w.value x)| * len (Gφ x) ≤ Ch * len (Gφ x) :=
        mul_le_mul_of_nonneg_right (hCh _) (len_nonneg _)
      have h4 : |φ x| * (|deriv h (w.value x)| * ‖w.grad x‖) ≤ Cφ * (L * ‖w.grad x‖) :=
        mul_le_mul h2 (mul_le_mul_of_nonneg_right hd (norm_nonneg _))
          (by positivity) hCφ0
      linarith
    rw [Lp.norm_def]
    have h1 := (eLpNorm_mono_ae (Lp.aestronglyMeasurable _) hpt).trans
      (eLpNorm_add_le (f := fun x => Ch * len (Gφ x)) (g := fun x => Cφ * L * ‖w.grad x‖)
        (ENNReal.one_le_ofReal.2 hp1))
    have e1 : eLpNorm (fun x => Ch * len (Gφ x)) (ENNReal.ofReal p)
        (volume.restrict (Ω : Set (Fin n → ℝ))) = ‖Ch‖ₑ * eLpNorm (fun x => len (Gφ x))
          (ENNReal.ofReal p) (volume.restrict (Ω : Set (Fin n → ℝ))) :=
      eLpNorm_const_smul Ch (fun x => len (Gφ x)) _ _
    have e2 : eLpNorm (fun x => Cφ * L * ‖w.grad x‖) (ENNReal.ofReal p)
        (volume.restrict (Ω : Set (Fin n → ℝ))) = ‖Cφ * (L : ℝ)‖ₑ * eLpNorm (fun x => ‖w.grad x‖)
          (ENNReal.ofReal p) (volume.restrict (Ω : Set (Fin n → ℝ))) :=
      eLpNorm_const_smul (Cφ * L) (fun x => ‖w.grad x‖) _ _
    have e3 : eLpNorm (fun x => ‖w.grad x‖) (ENNReal.ofReal p)
        (volume.restrict (Ω : Set (Fin n → ℝ))) =
        eLpNorm (⇑w.grad) (ENNReal.ofReal p) (volume.restrict (Ω : Set (Fin n → ℝ))) :=
      eLpNorm_norm _ (Lp.aestronglyMeasurable _)
    rw [e1, e2, e3] at h1
    have hfin1 : eLpNorm (fun x => len (Gφ x)) (ENNReal.ofReal p)
        (volume.restrict (Ω : Set (Fin n → ℝ))) ≠ ⊤ := hGφl.ne
    have hfin2 := Lp.eLpNorm_ne_top w.grad
    refine (ENNReal.toReal_mono (by finiteness) h1).trans (le_of_eq ?_)
    rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_mul, ENNReal.toReal_mul,
      ← Lp.norm_def, ← hKφ, toReal_eNorm, toReal_eNorm, Real.norm_of_nonneg hCh0,
      Real.norm_of_nonneg (by positivity)]
  have h1 := sobolev_norm_le_add z
  linarith

/-- Lipschitz compositions vanishing at `0` times bounded `W^{1,p}` factors stay in
`W^{1,p}_0(Ω)`: for `v ∈ W^{1,p}_0(Ω)`, a bounded Lipschitz `h` with `h(0) = 0` and a bounded
`φ ∈ W^{1,p}(Ω)`, `h(v) φ` is the value of an element of `W^{1,p}_0(Ω)`. Approximate `v` by smooth
tests `ψ_m`; `h(ψ_m) φ` has compact support in `Ω` (the compact-support criterion) and a weak
gradient by the chain and product rules, and is bounded
in `W^{1,p}(Ω)`; a weak limit by reflexivity lies in `W^{1,p}_0(Ω)` and has value `h(v) φ`. -/
theorem DE1_comp_mul_mem_zero {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    (hΩ : Bornology.IsBounded (Ω : Set (Fin n → ℝ))) {p : ℝ} [Fact (1 ≤ p)] (hp : 1 < p)
    {h : ℝ → ℝ} {L : NNReal} (hL : LipschitzWith L h) (h0 : h 0 = 0) {Ch : ℝ}
    (hCh : ∀ t, |h t| ≤ Ch)
    {φ : (Fin n → ℝ) → ℝ} {Gφ : (Fin n → ℝ) → (Fin n → ℝ)}
    (hφ : MemSobolev Ω p Fact.out φ Gφ)
    (hφb : MemLp φ ⊤ (volume.restrict (Ω : Set (Fin n → ℝ))))
    (v : SobolevSpace Ω p) (hv : v ∈ zeroTraceSubspace Ω p) :
    ∃ z : SobolevSpace Ω p, z ∈ zeroTraceSubspace Ω p ∧
      z.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (fun x => h (v.value x) * φ x) := by
  have : IsFiniteMeasure (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    isFiniteMeasure_restrict.2 hΩ.measure_lt_top.ne
  have hp1 : (1 : ℝ) ≤ p := Fact.out
  have hp0 : 0 < p := by linarith
  have hCh0 : 0 ≤ Ch := (abs_nonneg _).trans (hCh 0)
  obtain ⟨Cφ, hCφ0, hCφ⟩ : ∃ Cφ : ℝ, 0 ≤ Cφ ∧
      ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), |φ x| ≤ Cφ :=
    ⟨_, lpNorm_nonneg, (ae_le_lpNorm_exponent_top hφb).mono fun x hx => by
      rwa [Real.norm_eq_abs] at hx⟩
  -- the product element for any Sobolev `w`
  choose Z hZv hZg using fun w => DE1_comp_mul_jet hΩ hL hCh hφ hφb w
  -- a smooth approximating sequence
  have hv' := hv
  unfold zeroTraceSubspace at hv'
  rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe] at hv'
  obtain ⟨s, hsS, hslim⟩ := mem_closure_iff_seq_limit.1 hv'
  choose ψ hψ hψc hψs hψv hψg using fun m => exists_smooth_of_mem_span_tests (hsS m)
  -- the products of the tests lie in `W^{1,p}_0(Ω)`
  have hZ0 : ∀ m, Z (s m) ∈ zeroTraceSubspace Ω p := by
    intro m
    refine mem_zeroTraceSubspace_of_isCompact (Z (s m)) (hψc m) (hψs m) ?_
    filter_upwards [hZv (s m), hψv m] with x h1 h2 hx
    rw [h1, h2, image_eq_zero_of_notMem_tsupport hx, h0, zero_mul]
  -- boundedness of the approximations and of their products
  obtain ⟨M0, hM0⟩ : ∃ M0 : ℝ, ∀ m, ‖s m‖ ≤ M0 := by
    obtain ⟨M0, hM0⟩ := hslim.norm.bddAbove_range
    exact ⟨M0, fun m => hM0 ⟨m, rfl⟩⟩
  set c0 : ℝ := ((measureUnivNNReal (volume.restrict (Ω : Set (Fin n → ℝ)))) : ℝ) ^
    (ENNReal.ofReal p).toReal⁻¹ with hc0
  have hc00 : 0 ≤ c0 := by positivity
  have hvalb : ∀ w : SobolevSpace Ω p, ‖(Z w).value‖ ≤ c0 * (Ch * Cφ) := fun w => by
    refine (Lp.norm_le_of_ae_bound (C := Ch * Cφ) (by positivity) ?_).trans
      (le_of_eq (by rw [hc0]))
    filter_upwards [hZv w, hCφ] with x h1 h2
    rw [h1, Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hCh _) h2 (abs_nonneg _) hCh0
  have hE : MemLp (fun x => (EuclideanSpace.equiv (Fin n) ℝ).symm (Gφ x)) (ENNReal.ofReal p)
      (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    (EuclideanSpace.equiv (Fin n) ℝ).symm.toContinuousLinearMap.comp_memLp' hφ.2.1
  have hGφl : MemLp (fun x => len (Gφ x)) (ENNReal.ofReal p)
      (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    hE.norm.ae_eq (Eventually.of_forall fun x => by
      simp only
      rw [norm_ofLp_eq_len]
      rfl)
  set Kφ : ℝ := (eLpNorm (fun x => len (Gφ x)) (ENNReal.ofReal p)
    (volume.restrict (Ω : Set (Fin n → ℝ)))).toReal with hKφ
  -- the gradient bound `‖D(h(w) φ)‖ₚ ≤ Ch ‖Gφ‖ₚ + Cφ L ‖Dw‖ₚ`
  have hgradb : ∀ w : SobolevSpace Ω p, ‖(Z w).grad‖ ≤ Ch * Kφ + Cφ * L * ‖w.grad‖ := by
    intro w
    have hpt : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), ‖(Z w).grad x‖ ≤
        ‖Ch * len (Gφ x) + Cφ * L * ‖w.grad x‖‖ := by
      filter_upwards [hZg w, hCφ] with x h1 h2
      rw [Real.norm_of_nonneg (by
        have := len_nonneg (Gφ x)
        positivity)]
      have e1 : ‖(Z w).grad x‖ = ‖WithLp.toLp 2 (WithLp.ofLp ((Z w).grad x))‖ := rfl
      have hd : |deriv h (w.value x)| ≤ L := by
        rw [← Real.norm_eq_abs]
        exact norm_deriv_le_of_lipschitz hL
      rw [e1, h1, WithLp.toLp_add, WithLp.toLp_smul, WithLp.toLp_smul, WithLp.toLp_smul]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, norm_smul, norm_ofLp_eq_len, Real.norm_eq_abs, Real.norm_eq_abs,
        Real.norm_eq_abs]
      have e2 : ‖WithLp.toLp 2 (WithLp.ofLp (w.grad x))‖ = ‖w.grad x‖ := rfl
      rw [e2]
      have := len_nonneg (Gφ x)
      have := norm_nonneg (w.grad x)
      have h3 : |h (w.value x)| * len (Gφ x) ≤ Ch * len (Gφ x) :=
        mul_le_mul_of_nonneg_right (hCh _) (len_nonneg _)
      have h4 : |φ x| * (|deriv h (w.value x)| * ‖w.grad x‖) ≤ Cφ * (L * ‖w.grad x‖) :=
        mul_le_mul h2 (mul_le_mul_of_nonneg_right hd (norm_nonneg _))
          (by positivity) hCφ0
      linarith
    rw [Lp.norm_def]
    have h1 := (eLpNorm_mono_ae (Lp.aestronglyMeasurable _) hpt).trans
      (eLpNorm_add_le (f := fun x => Ch * len (Gφ x)) (g := fun x => Cφ * L * ‖w.grad x‖)
        (ENNReal.one_le_ofReal.2 hp1))
    have e1 : eLpNorm (fun x => Ch * len (Gφ x)) (ENNReal.ofReal p)
        (volume.restrict (Ω : Set (Fin n → ℝ))) = ‖Ch‖ₑ * eLpNorm (fun x => len (Gφ x))
          (ENNReal.ofReal p) (volume.restrict (Ω : Set (Fin n → ℝ))) :=
      eLpNorm_const_smul Ch (fun x => len (Gφ x)) _ _
    have e2 : eLpNorm (fun x => Cφ * L * ‖w.grad x‖) (ENNReal.ofReal p)
        (volume.restrict (Ω : Set (Fin n → ℝ))) = ‖Cφ * (L : ℝ)‖ₑ * eLpNorm (fun x => ‖w.grad x‖)
          (ENNReal.ofReal p) (volume.restrict (Ω : Set (Fin n → ℝ))) :=
      eLpNorm_const_smul (Cφ * L) (fun x => ‖w.grad x‖) _ _
    have e3 : eLpNorm (fun x => ‖w.grad x‖) (ENNReal.ofReal p)
        (volume.restrict (Ω : Set (Fin n → ℝ))) =
        eLpNorm (⇑w.grad) (ENNReal.ofReal p) (volume.restrict (Ω : Set (Fin n → ℝ))) :=
      eLpNorm_norm _ (Lp.aestronglyMeasurable _)
    rw [e1, e2, e3] at h1
    have hfin1 : eLpNorm (fun x => len (Gφ x)) (ENNReal.ofReal p)
        (volume.restrict (Ω : Set (Fin n → ℝ))) ≠ ⊤ := hGφl.ne
    have hfin2 := Lp.eLpNorm_ne_top w.grad
    refine (ENNReal.toReal_mono (by finiteness) h1).trans (le_of_eq ?_)
    rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_mul, ENNReal.toReal_mul,
      ← Lp.norm_def, ← hKφ, toReal_eNorm, toReal_eNorm, Real.norm_of_nonneg hCh0,
      Real.norm_of_nonneg (by positivity)]
  have hZb : ∀ m, ‖(⟨Z (s m), hZ0 m⟩ : zeroTraceSubspace Ω p)‖ ≤
      c0 * (Ch * Cφ) + (Ch * Kφ + Cφ * L * M0) := fun m => by
    have h1 := sobolev_norm_le_add (Z (s m))
    have h2 := hvalb (s m)
    have h3 := hgradb (s m)
    have h4 := (DE1_norm_grad_le (s m)).trans (hM0 m)
    have h5 : Cφ * L * ‖(s m).grad‖ ≤ Cφ * L * M0 :=
      mul_le_mul_of_nonneg_left h4 (by positivity)
    change ‖Z (s m)‖ ≤ _
    linarith
  -- a weak limit in `W^{1,p}_0(Ω)`
  let iN : NormedAddCommGroup (zeroTraceSubspace Ω p) := inferInstance
  let iS : NormedSpace ℝ (zeroTraceSubspace Ω p) := inferInstance
  obtain ⟨V0, σ, hσ, hweak⟩ := exists_weakly_convergent_subseq (reflexive_w1pZero Ω p hp)
    (fun m => (⟨Z (s m), hZ0 m⟩ : zeroTraceSubspace Ω p)) ⟨_, hZb⟩
  refine ⟨V0, V0.2, ?_⟩
  -- identification of its value: `∫_A h(ψ_m) φ → ∫_A h(v) φ` since `s_m → v`
  have hcL1 : ∀ f : Lp ℝ (ENNReal.ofReal p) (volume.restrict (Ω : Set (Fin n → ℝ))),
      ∫ x in (Ω : Set (Fin n → ℝ)), |f x| ≤
        (volume.restrict (Ω : Set (Fin n → ℝ)) Set.univ ^ (1 - 1 / p)).toReal * ‖f‖ := by
    intro f
    have hexp : (1 : ENNReal) ≤ ENNReal.ofReal p := ENNReal.one_le_ofReal.2 hp1
    have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ hexp (Lp.aestronglyMeasurable f)
    rw [ENNReal.toReal_one, ENNReal.toReal_ofReal hp0.le, div_one] at h
    have hcf : volume.restrict (Ω : Set (Fin n → ℝ)) Set.univ ^ (1 - 1 / p) ≠ ⊤ :=
      ENNReal.rpow_ne_top_of_nonneg (by
        rw [sub_nonneg]
        exact div_le_one_of_le₀ hp1 (by linarith)) (measure_ne_top _ _)
    have h2 : ∫ x in (Ω : Set (Fin n → ℝ)), |f x| =
        (eLpNorm f 1 (volume.restrict (Ω : Set (Fin n → ℝ)))).toReal := by
      rw [eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable f),
        ← integral_norm_eq_lintegral_eNorm (Lp.aestronglyMeasurable f)]
      rfl
    rw [h2, Lp.norm_def, mul_comm, ← ENNReal.toReal_mul]
    exact ENNReal.toReal_mono (ENNReal.mul_ne_top (Lp.eLpNorm_ne_top f) hcf) h
  set c1 : ℝ := (volume.restrict (Ω : Set (Fin n → ℝ)) Set.univ ^ (1 - 1 / p)).toReal with hc1
  have hc10 : 0 ≤ c1 := ENNReal.toReal_nonneg
  have hhv : Integrable (fun x => h (v.value x) * φ x) (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    Integrable.of_bound ((hL.continuous.comp_aestronglyMeasurable
      (Lp.aestronglyMeasurable _)).mul hφb.aestronglyMeasurable) (Ch * Cφ)
      (by
        filter_upwards [hCφ] with x hx
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hCh _) hx (abs_nonneg _) hCh0)
  refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
    (fun A _ _ => ((Lp.memLp (V0 : SobolevSpace Ω p).value).integrable
      (ENNReal.one_le_ofReal.2 hp1)).integrableOn) (fun A _ _ => hhv.integrableOn)
    fun A hA _ => ?_
  have hind : MemLp (A.indicator fun _ => (1 : ℝ)) (ENNReal.ofReal (p / (p - 1)))
      (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    (memLp_top_of_bound (measurable_const.indicator hA).aestronglyMeasurable 1
      (Eventually.of_forall fun x => by
        by_cases hx : x ∈ A <;> simp [hx])).mono_exponent le_top
  have hsint : ∀ f : (Fin n → ℝ) → ℝ,
      ∫ x in (Ω : Set (Fin n → ℝ)), A.indicator (fun _ => (1 : ℝ)) x * f x =
        ∫ x in A, f x ∂(volume.restrict (Ω : Set (Fin n → ℝ))) := fun f => by
    rw [← integral_indicator hA]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ A <;> simp [hx]
  obtain ⟨ℓ, hℓ⟩ := DE1_exists_dual_value hp _ hind
  have h1 : Tendsto (fun m => ∫ x in A, (Z (s (σ m))).value x
      ∂(volume.restrict (Ω : Set (Fin n → ℝ)))) atTop
      (𝓝 (∫ x in A, (V0 : SobolevSpace Ω p).value x ∂(volume.restrict (Ω : Set (Fin n → ℝ))))) := by
    rw [← hsint, (hℓ V0).2]
    exact (hweak ℓ).congr fun m => by rw [← hsint, (hℓ ⟨Z (s (σ m)), hZ0 (σ m)⟩).2]
  have h2 : Tendsto (fun m => ∫ x in A, (Z (s (σ m))).value x
      ∂(volume.restrict (Ω : Set (Fin n → ℝ)))) atTop
      (𝓝 (∫ x in A, h (v.value x) * φ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))))) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hsv : Tendsto (fun m => ‖s (σ m) - v‖) atTop (𝓝 0) :=
      (tendsto_iff_norm_sub_tendsto_zero.1 hslim).comp hσ.tendsto_atTop
    have hlim0 : Tendsto (fun m => Cφ * L * c1 * ‖s (σ m) - v‖) atTop (𝓝 0) := by
      simpa using hsv.const_mul (Cφ * L * c1)
    refine squeeze_zero (fun m => norm_nonneg _) (fun m => ?_) hlim0
    change _ ≤ Cφ * L * c1 * ‖s (σ m) - v‖
    have hZi : Integrable (Z (s (σ m))).value (volume.restrict (Ω : Set (Fin n → ℝ))) :=
      (Lp.memLp _).integrable (ENNReal.one_le_ofReal.2 hp1)
    rw [← integral_sub hZi.integrableOn hhv.integrableOn]
    refine (norm_integral_le_integral_norm _).trans ?_
    have hd : (s (σ m) - v).value = (s (σ m)).value - v.value := rfl
    calc ∫ x in A, ‖(Z (s (σ m))).value x - h (v.value x) * φ x‖
          ∂(volume.restrict (Ω : Set (Fin n → ℝ)))
        ≤ ∫ x in (Ω : Set (Fin n → ℝ)), Cφ * L * |(s (σ m) - v).value x| := by
          refine (setIntegral_le_integral (hZi.sub hhv).norm
            (Eventually.of_forall fun x => norm_nonneg _)).trans ?_
          refine integral_mono_ae (hZi.sub hhv).norm
            ((((Lp.memLp _).integrable (ENNReal.one_le_ofReal.2 hp1)).abs).const_mul _) ?_
          filter_upwards [hZv (s (σ m)), hCφ, hd ▸ Lp.coeFn_sub (s (σ m)).value v.value]
            with x h1 h2 h3
          rw [Pi.sub_apply, h1, h3, Pi.sub_apply, Real.norm_eq_abs, ← sub_mul, abs_mul]
          have hl := hL.dist_le_mul ((s (σ m)).value x) (v.value x)
          rw [Real.dist_eq, Real.dist_eq] at hl
          calc |h ((s (σ m)).value x) - h (v.value x)| * |φ x|
              ≤ (L * |(s (σ m)).value x - v.value x|) * Cφ :=
                mul_le_mul hl h2 (abs_nonneg _) (by positivity)
            _ = Cφ * L * |(s (σ m)).value x - v.value x| := by ring
      _ = Cφ * L * ∫ x in (Ω : Set (Fin n → ℝ)), |(s (σ m) - v).value x| := integral_const_mul _ _
      _ ≤ Cφ * L * (c1 * ‖(s (σ m) - v).value‖) :=
          mul_le_mul_of_nonneg_left (hcL1 _) (by positivity)
      _ ≤ Cφ * L * c1 * ‖s (σ m) - v‖ := by
          have := sobolev_norm_value_le (s (σ m) - v)
          have : Cφ * L * c1 * ‖(s (σ m) - v).value‖ ≤ Cφ * L * c1 * ‖s (σ m) - v‖ :=
            mul_le_mul_of_nonneg_left this (by positivity)
          linarith
  exact tendsto_nhds_unique h1 h2

/-- The product hypothesis of `IsProduct` passes to every element of `W^{1,p}_0(Ω)`: if `h` is
Lipschitz and constant on `(-∞, -M]` and on `[M, ∞)`, `T_M u` and `h(u) φ` are values of elements of
`W^{1,p}_0(Ω)`, and `φ ∈ W^{1,p}(Ω)` is bounded, then `h(v) φ` is the value of an element of
`W^{1,p}_0(Ω)` for every `v ∈ W^{1,p}_0(Ω)`. With `h̃ = h - h(0)`,
`h(0) φ = h(T_M u) φ - h̃(T_M u) φ` and `h(v) φ = h̃(v) φ + h(0) φ` (`DE1_comp_mul_mem_zero`). -/
theorem DE1_mul_mem_zero_of_trunc {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    (hΩ : Bornology.IsBounded (Ω : Set (Fin n → ℝ))) {p : ℝ} [Fact (1 ≤ p)] (hp : 1 < p)
    {h : ℝ → ℝ} {L : NNReal} (hL : LipschitzWith L h) {M : ℝ} (hM : 0 < M)
    (hhM : ∀ t, M ≤ t → h t = h M) (hhm : ∀ t, t ≤ -M → h t = h (-M))
    {φ : (Fin n → ℝ) → ℝ} {Gφ : (Fin n → ℝ) → (Fin n → ℝ)}
    (hφ : MemSobolev Ω p Fact.out φ Gφ)
    (hφb : MemLp φ ⊤ (volume.restrict (Ω : Set (Fin n → ℝ))))
    {u : (Fin n → ℝ) → ℝ} (V : SobolevSpace Ω p) (hV : V ∈ zeroTraceSubspace Ω p)
    (hVu : V.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (fun x => trunc M hM (u x)))
    (hu : ∃ z ∈ zeroTraceSubspace Ω p,
      z.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (fun x => h (u x) * φ x))
    (v : SobolevSpace Ω p) (hv : v ∈ zeroTraceSubspace Ω p) :
    ∃ z ∈ zeroTraceSubspace Ω p,
      z.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (fun x => h (v.value x) * φ x) := by
  have htr : ∀ t, h (trunc M hM t) = h t := fun t => by
    unfold trunc
    rcases le_total t M with h1 | h1
    · rcases le_total t (-M) with h2 | h2
      · rw [min_eq_left h1, max_eq_left h2, hhm t h2]
      · rw [min_eq_left h1, max_eq_right h2]
    · rw [min_eq_right h1, max_eq_right (by linarith), hhM t h1]
  obtain ⟨h', hh'⟩ : ∃ h' : ℝ → ℝ, h' = fun t => h t - h 0 := ⟨_, rfl⟩
  have hL' : LipschitzWith L h' := LipschitzWith.of_dist_le_mul fun s t => by
    rw [hh', dist_sub_right]
    exact hL.dist_le_mul s t
  have h'0 : h' 0 = 0 := by
    rw [hh']
    exact sub_self _
  have hb : ∀ t, |h' t| ≤ L * M := fun t => by
    have e1 := hL.dist_le_mul (trunc M hM t) 0
    rw [Real.dist_eq, Real.dist_eq, sub_zero, htr] at e1
    rw [hh']
    exact e1.trans (mul_le_mul_of_nonneg_left (abs_trunc_le_both M hM t).2 L.2)
  obtain ⟨z1, hz1, hz1v⟩ := DE1_comp_mul_mem_zero hΩ hp hL' h'0 hb hφ hφb V hV
  obtain ⟨z2, hz2, hz2v⟩ := DE1_comp_mul_mem_zero hΩ hp hL' h'0 hb hφ hφb v hv
  obtain ⟨z0, hz0, hz0v⟩ := hu
  refine ⟨z2 + (z0 - z1), add_mem hz2 (sub_mem hz0 hz1), ?_⟩
  have e1 : (z2 + (z0 - z1)).value = z2.value + (z0.value - z1.value) := rfl
  filter_upwards [e1 ▸ Lp.coeFn_add z2.value (z0.value - z1.value),
    Lp.coeFn_sub z0.value z1.value, hz1v, hz2v, hz0v, hVu] with x hx1 hx2 hx3 hx4 hx5 hx6
  rw [hx1, Pi.add_apply, hx2, Pi.sub_apply, hx3, hx4, hx5, hx6, hh']
  simp only
  rw [htr]
  ring

/-- The product identity of one approximant: if `w ∈ W^{1,p}(Ω)` satisfies
`∫ a(x, Dw)·Dz = ∫ F z + ∫ g·Dz` for every `z ∈ W^{1,p}_0(Ω)`, `|a(x, Dw)| ∈ L^{p'}`, and `h(w) φ`
is the value of an element of `W^{1,p}_0(Ω)` for a bounded Lipschitz `h` and a bounded
`φ ∈ W^{1,p}(Ω)`, then testing with `h(w) φ` gives
`∫ h'(w) φ a(x, Dw)·Dw + ∫ h(w) a(x, Dw)·Dφ = ∫ F h(w) φ + ∫ g·(h(w) Dφ + φ h'(w) Dw)`. -/
theorem DE1_approx_product {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    (hΩ : Bornology.IsBounded (Ω : Set (Fin n → ℝ))) {p : ℝ} [Fact (1 ≤ p)] (hp : 1 < p)
    {a : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)} (ha : IsCaratheodory Ω a)
    (w : SobolevSpace Ω p) {F : (Fin n → ℝ) → ℝ} {g : (Fin n → ℝ) → (Fin n → ℝ)}
    (hA : MemLp (fun x => len (a x (WithLp.ofLp (w.grad x)))) (ENNReal.ofReal (p / (p - 1)))
      (volume.restrict (Ω : Set (Fin n → ℝ))))
    (hw : ∀ z : SobolevSpace Ω p, z ∈ zeroTraceSubspace Ω p →
      Integrable (fun x => dot (a x (WithLp.ofLp (w.grad x))) (WithLp.ofLp (z.grad x)))
        (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
      ∫ x in (Ω : Set (Fin n → ℝ)), dot (a x (WithLp.ofLp (w.grad x))) (WithLp.ofLp (z.grad x)) =
        (∫ x in (Ω : Set (Fin n → ℝ)), F x * z.value x) +
          ∫ x in (Ω : Set (Fin n → ℝ)), dot (g x) (WithLp.ofLp (z.grad x)))
    {h : ℝ → ℝ} {L : NNReal} (hL : LipschitzWith L h) {Ch : ℝ} (hCh : ∀ t, |h t| ≤ Ch)
    {φ : (Fin n → ℝ) → ℝ} {Gφ : (Fin n → ℝ) → (Fin n → ℝ)}
    (hφ : MemSobolev Ω p Fact.out φ Gφ)
    (hφb : MemLp φ ⊤ (volume.restrict (Ω : Set (Fin n → ℝ))))
    (hz : ∃ z ∈ zeroTraceSubspace Ω p,
      z.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (fun x => h (w.value x) * φ x)) :
    Integrable (fun x => deriv h (w.value x) * φ x *
        dot (a x (WithLp.ofLp (w.grad x))) (WithLp.ofLp (w.grad x)))
      (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
    Integrable (fun x => h (w.value x) * dot (a x (WithLp.ofLp (w.grad x))) (Gφ x))
      (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
    (∫ x in (Ω : Set (Fin n → ℝ)), deriv h (w.value x) * φ x *
        dot (a x (WithLp.ofLp (w.grad x))) (WithLp.ofLp (w.grad x))) +
      ∫ x in (Ω : Set (Fin n → ℝ)), h (w.value x) * dot (a x (WithLp.ofLp (w.grad x))) (Gφ x) =
    (∫ x in (Ω : Set (Fin n → ℝ)), F x * (h (w.value x) * φ x)) +
      ∫ x in (Ω : Set (Fin n → ℝ)), dot (g x)
        (h (w.value x) • Gφ x + φ x • (deriv h (w.value x) • WithLp.ofLp (w.grad x))) := by
  obtain ⟨z, hz0, hzv⟩ := hz
  obtain ⟨Z, hZv, hZg⟩ := DE1_comp_mul_jet hΩ hL hCh hφ hφb w
  have hzg : (fun x => WithLp.ofLp (z.grad x)) =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
      (fun x => h (w.value x) • Gφ x + φ x • (deriv h (w.value x) • WithLp.ofLp (w.grad x))) :=
    (sobolev_ofLp_grad_ae_eq (hzv.trans hZv.symm)).trans hZg
  obtain ⟨_, hE⟩ := hw z hz0
  obtain ⟨Cφ, hCφ0, hCφ⟩ : ∃ Cφ : ℝ, 0 ≤ Cφ ∧
      ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), |φ x| ≤ Cφ :=
    ⟨_, lpNorm_nonneg, (ae_le_lpNorm_exponent_top hφb).mono fun x hx => by
      rwa [Real.norm_eq_abs] at hx⟩
  have hpq : (p / (p - 1)).HolderConjugate p := (Real.HolderConjugate.conjExponent hp).symm
  have : (ENNReal.ofReal (p / (p - 1))).HolderConjugate (ENNReal.ofReal p) :=
    hpq.ennrealOfReal
  have hDw : AEStronglyMeasurable (fun x => WithLp.ofLp (w.grad x))
      (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    (PiLp.continuous_ofLp 2 _).comp_aestronglyMeasurable (Lp.aestronglyMeasurable w.grad)
  have hAm : AEStronglyMeasurable (fun x => a x (WithLp.ofLp (w.grad x)))
      (volume.restrict (Ω : Set (Fin n → ℝ))) := aestronglyMeasurable_caratheodory_comp ha hDw
  have hwm : AEStronglyMeasurable (fun x => w.value x) (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    Lp.aestronglyMeasurable _
  have hgw : MemLp (fun x => ‖w.grad x‖) (ENNReal.ofReal p)
      (volume.restrict (Ω : Set (Fin n → ℝ))) := (Lp.memLp w.grad).norm
  have hE' : MemLp (fun x => (EuclideanSpace.equiv (Fin n) ℝ).symm (Gφ x)) (ENNReal.ofReal p)
      (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    (EuclideanSpace.equiv (Fin n) ℝ).symm.toContinuousLinearMap.comp_memLp' hφ.2.1
  have hGφl : MemLp (fun x => len (Gφ x)) (ENNReal.ofReal p)
      (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    hE'.norm.ae_eq (Eventually.of_forall fun x => by
      simp only
      rw [norm_ofLp_eq_len]
      rfl)
  have hGm : AEStronglyMeasurable Gφ (volume.restrict (Ω : Set (Fin n → ℝ))) := by
    have h1 := (EuclideanSpace.equiv (Fin n)
        ℝ).toContinuousLinearMap.continuous.comp_aestronglyMeasurable
      hE'.aestronglyMeasurable
    exact h1.congr (Eventually.of_forall fun x => rfl)
  have hI1 : Integrable (fun x => deriv h (w.value x) * φ x *
      dot (a x (WithLp.ofLp (w.grad x))) (WithLp.ofLp (w.grad x)))
      (volume.restrict (Ω : Set (Fin n → ℝ))) := by
    refine ((hA.integrable_mul hgw).const_mul (L * Cφ)).mono' ?_ ?_
    · exact (((measurable_deriv h).comp_aemeasurable hwm.aemeasurable).aestronglyMeasurable.mul
        hφb.aestronglyMeasurable).mul
        (continuous_dot.comp_aestronglyMeasurable (hAm.prodMk hDw))
    · filter_upwards [hCφ] with x hx
      rw [Real.norm_eq_abs, abs_mul, abs_mul]
      have h1 : |deriv h (w.value x)| ≤ L := by
        rw [← Real.norm_eq_abs]
        exact norm_deriv_le_of_lipschitz hL
      have h2 : |dot (a x (WithLp.ofLp (w.grad x))) (WithLp.ofLp (w.grad x))| ≤
          len (a x (WithLp.ofLp (w.grad x))) * ‖w.grad x‖ := by
        rw [norm_ofLp_eq_len]
        exact abs_dot_le _ _
      have h3 := len_nonneg (a x (WithLp.ofLp (w.grad x)))
      have h4 := norm_nonneg (w.grad x)
      calc |deriv h (w.value x)| * |φ x| * |dot (a x (WithLp.ofLp (w.grad x)))
            (WithLp.ofLp (w.grad x))|
          ≤ (L * Cφ) * (len (a x (WithLp.ofLp (w.grad x))) * ‖w.grad x‖) :=
            mul_le_mul (mul_le_mul h1 hx (abs_nonneg _) L.2) h2 (abs_nonneg _)
              (mul_nonneg L.2 hCφ0)
        _ = _ := rfl
  have hI2 : Integrable (fun x => h (w.value x) * dot (a x (WithLp.ofLp (w.grad x))) (Gφ x))
      (volume.restrict (Ω : Set (Fin n → ℝ))) := by
    refine ((hA.integrable_mul hGφl).const_mul Ch).mono' ?_ ?_
    · exact (hL.continuous.comp_aestronglyMeasurable hwm).mul
        (continuous_dot.comp_aestronglyMeasurable (hAm.prodMk hGm))
    · refine Eventually.of_forall fun x => ?_
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hCh _) (abs_dot_le _ _) (abs_nonneg _)
        ((abs_nonneg _).trans (hCh 0))
  refine ⟨hI1, hI2, ?_⟩
  have eL : ∫ x in (Ω : Set (Fin n → ℝ)),
      dot (a x (WithLp.ofLp (w.grad x))) (WithLp.ofLp (z.grad x)) =
      ∫ x in (Ω : Set (Fin n → ℝ)), (deriv h (w.value x) * φ x *
        dot (a x (WithLp.ofLp (w.grad x))) (WithLp.ofLp (w.grad x)) +
        h (w.value x) * dot (a x (WithLp.ofLp (w.grad x))) (Gφ x)) := by
    refine integral_congr_ae ?_
    filter_upwards [hzg] with x hx
    rw [hx, dot_add_right, dot_smul, dot_smul, dot_smul]
    ring
  have eF : ∫ x in (Ω : Set (Fin n → ℝ)), F x * z.value x =
      ∫ x in (Ω : Set (Fin n → ℝ)), F x * (h (w.value x) * φ x) :=
    integral_congr_ae (hzv.mono fun x hx => by
      simp only at hx ⊢
      rw [hx])
  have eg : ∫ x in (Ω : Set (Fin n → ℝ)), dot (g x) (WithLp.ofLp (z.grad x)) =
      ∫ x in (Ω : Set (Fin n → ℝ)), dot (g x)
        (h (w.value x) • Gφ x + φ x • (deriv h (w.value x) • WithLp.ofLp (w.grad x))) :=
    integral_congr_ae (hzg.mono fun x hx => by
      simp only at hx ⊢
      rw [hx])
  rw [← integral_add hI1 hI2, ← eL, hE, eF, eg]

end PLaplace.DMOP

end
