/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

/- Literal finite synthesis and normalized exterior forms for the printed analyzer tags. -/
module
public import LeanPool.C182DirectionalRank.PhaseOrderLift
public import LeanPool.C182DirectionalRank.NativeTriadEnergy
import Mathlib.Tactic

/-! # Phase Native Comparison -/

@[expose] public section
noncomputable section

open MeasureTheory C182TriadOp U22V
open scoped InnerProductSpace CStarAlgebra ComplexConjugate ENNReal

namespace C182FiniteTag

/-- The three diagonal phase factors used in the comparison with the pi-phase tags. -/
def nativePhaseGauge (q : ℂ) : Fin 3 → ℂ := ![1, star q, (star q)^2]

/-- The pi-phase tag vectors multiplied by the corresponding gauge factors. -/
def nativeGaugedPiTags (q : ℂ) : Tags 3 3 :=
  fun i => nativePhaseGauge q i • unitPhaseTag (-1) i

/-- FIRST NEW MATHEMATICAL DECLARATION TO COMPILE.
The actual finite scalar synthesis, not a substitute matrix/operator. -/
theorem nativeTriad_scalar_phase_bounds
    (q : ℂ) (hq : ‖q‖ = 1) (hr : (1 / 2 : ℝ) ≤ q.re)
    (c : Fin 3 → ℂ) :
    let E (u : Tags 3 3) := ∑ s : Fin 3, ‖∑ i : Fin 3, u i s * c i‖^2
    let M := ∑ i : Fin 3, ‖c i‖^2
    (1-q.re)*M ≤ E (unitPhaseTag (-(q^3))) ∧
    E (unitPhaseTag (-(q^3))) ≤
      (1-q.re)*M + (4/3 : ℝ)*E (nativeGaugedPiTags q) ∧
    (1/3 : ℝ)*E (nativeGaugedPiTags q) ≤ E (unitPhaseTag (-(q^3))) := by
  classical
  dsimp only
  have hsq : Complex.normSq q = 1 := by
    rw [← Complex.sq_norm, hq]
    norm_num
  have qc : q * star q = 1 := by
    rw [mul_comm, Complex.star_def, Complex.conj_mul', hq]
    norm_num
  let x := c 0
  let y := -(star q * c 1)
  let z := (star q)^2 * c 2
  have coords : (![x, -q*y, q^2*z] : Fin 3 → ℂ) = c := by
    funext i
    fin_cases i
    · rfl
    · change -q * -(star q * c 1) = c 1
      calc
        _ = (q * star q) * c 1 := by ring
        _ = _ := by rw [qc, one_mul]
    · change q^2 * ((star q)^2 * c 2) = c 2
      calc
        _ = (q * star q)^2 * c 2 := by ring
        _ = _ := by rw [qc, one_pow, one_mul]
  have singular : nativeTriadEnergy (-1) ![x, -y, z] =
      ∑ s : Fin 3, ‖∑ i : Fin 3, nativeGaugedPiTags q i s * c i‖^2 := by
    have vec : (![x, -y, z] : Fin 3 → ℂ) =
        fun i => nativePhaseGauge q i * c i := by
      funext i
      fin_cases i <;> simp [x, y, z, nativePhaseGauge]
    rw [vec]
    unfold nativeTriadEnergy
    apply Finset.sum_congr rfl
    intro s _
    have row :
        (∑ i : Fin 3, unitPhaseTag (-1) i s * (nativePhaseGauge q i * c i)) =
        ∑ i : Fin 3, nativeGaugedPiTags q i s * c i := by
      apply Finset.sum_congr rfl
      intro i _
      change unitPhaseTag (-1) i s * (nativePhaseGauge q i * c i) =
        (nativePhaseGauge q i * unitPhaseTag (-1) i s) * c i
      ring
    rw [row]
  have mass : cyclicMass x y z = ∑ i : Fin 3, ‖c i‖^2 := by
    simp only [cyclicMass, x, y, z, ← Complex.sq_norm, norm_neg,
      norm_mul, norm_pow, norm_star, hq, one_pow, one_mul, Fin.sum_univ_three]
  obtain ⟨he, he₀⟩ := nativeTriadEnergy_cyclic q x y z hsq
  have out := cyclicEnergy_phase_bounds q x y z hsq hr
  rw [← he, ← he₀, coords, singular, mass] at out
  exact out

/-- The scalar floor is attained in the actual finite synthesis.  Thus its
value is the smallest Gram eigenvalue, not an arbitrary lower bound. -/
theorem nativeTriad_phase_bottom
    (q : ℂ) (hq : ‖q‖ = 1) (hr : (1 / 2 : ℝ) ≤ q.re) :
    0 ≤ 1-q.re ∧ 1-q.re ≤ (1/2 : ℝ) ∧
    (∑ i : Fin 3, ‖(![1, -q, q^2] : Fin 3 → ℂ) i‖^2) = 3 ∧
    nativeTriadEnergy (-(q^3)) ![1, -q, q^2] = 3*(1-q.re) := by
  have hsq : Complex.normSq q = 1 := by
    rw [← Complex.sq_norm, hq]
    norm_num
  have parts : q.re^2 + q.im^2 = 1 := by
    simpa only [Complex.normSq_apply, pow_two] using hsq
  have re1 : q.re ≤ 1 := by
    nlinarith only [parts, sq_nonneg q.im, sq_nonneg (q.re-1)]
  have he : nativeTriadEnergy (-(q^3)) ![1, -q, q^2] =
      cyclicEnergy q 1 1 1 := by
    simpa only [mul_one] using (nativeTriadEnergy_cyclic q 1 1 1 hsq).1
  refine ⟨sub_nonneg.mpr re1, by linarith only [hr], ?_, ?_⟩
  · rw [Fin.sum_univ_three]
    norm_num [hq, norm_pow]
  · rw [he]
    simp only [cyclicEnergy, mul_one, Complex.normSq_apply,
      Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im]
    nlinarith only [parts]

/-- Only the already supplied Gram diagonal is used to certify unit tags. -/
theorem native_unitPhaseTag_norm (z : ℂ) (hz : ‖z‖ = 1) (i : Fin 3) :
    ‖unitPhaseTag z i‖ = 1 := by
  have hi : ⟪unitPhaseTag z i, unitPhaseTag z i⟫_ℂ = 1 := by
    rw [unitPhaseTag_inner hz]
    fin_cases i <;> norm_num [phaseGram, triadPencil, Matrix.of_apply]
  have hs : ‖unitPhaseTag z i‖^2 = 1 := by
    have hre := congrArg (RCLike.re (K := ℂ)) hi
    rw [inner_self_eq_norm_sq] at hre
    exact hre
  nlinarith [norm_nonneg (unitPhaseTag z i)]

theorem nativeGaugedPiTags_norm (q : ℂ) (hq : ‖q‖ = 1) (i : Fin 3) :
    ‖nativeGaugedPiTags q i‖ = 1 := by
  have hg : ‖nativePhaseGauge q i‖ = 1 := by
    fin_cases i <;> simp [nativePhaseGauge, norm_pow, hq]
  simp only [nativeGaugedPiTags, norm_smul, hg,
    native_unitPhaseTag_norm (-1) (by simp) i, mul_one]

private theorem sum_univ_mark {α : Type*} [AddCommMonoid α]
    (f : ↥(Finset.univ : Finset (Fin 3)) → α) :
    (∑ i, f i) = ∑ i : Fin 3, f ⟨i, Finset.mem_univ i⟩ := by
  classical
  let g (i : Fin 3) := f ⟨i, Finset.mem_univ i⟩
  change (∑ i : (Finset.univ : Finset (Fin 3)), g i.val) = ∑ i : Fin 3, g i
  exact Finset.sum_finset_coe g Finset.univ

/-- Literal normalized exterior comparison, in quadratic-form form.
It uses the common actual CFC whitening through PhaseOrderLift, on the same
physical probe Hilbert space.  The hypotheses are exactly those of that lift.
The phase parameter is the entire closed cubic sector, not just endpoints. -/
theorem actualNormalizedB_triad_gauge_forms
    {d : ℕ} (hd : 0 < d)
    (q : ℂ) (hq : ‖q‖ = 1) (hr : (1 / 2 : ℝ) ≤ q.re)
    (Ω : Fin 3 → Set (Site d)) (A : Set (Site d))
    (meas : ∀ i, MeasurableSet (Ω i))
    (bound : ∀ i, Bornology.IsBounded (Ω i))
    (sep : Pairwise fun i j => Disjoint (Ω i) (Ω j))
    (hA : volume A ≠ ⊤) (ma : MeasurableSet A) (ab : Bornology.IsBounded A)
    (R : ℝ) (hR : 0 < R) :
    let S : Finset (Fin 3) := Finset.univ
    let u := unitPhaseTag (-(q^3))
    let v := nativeGaugedPiTags q
    let hu : ∀ i, ‖u i‖ = 1 :=
      native_unitPhaseTag_norm (-(q^3)) (by simp [hq])
    let hv : ∀ i, ‖v i‖ = 1 := nativeGaugedPiTags_norm q hq
    ∀ f : H2 (probeMeasure S Ω),
      (1-q.re)*‖f‖^2 ≤
        (⟪f, actualNormalizedB u hu S Ω A bound hA R f⟫_ℂ).re ∧
      (⟪f, actualNormalizedB u hu S Ω A bound hA R f⟫_ℂ).re ≤
        (1-q.re)*‖f‖^2 + (4/3 : ℝ)*
          (⟪f, actualNormalizedB v hv S Ω A bound hA R f⟫_ℂ).re ∧
      (1/3 : ℝ)*(⟪f, actualNormalizedB v hv S Ω A bound hA R f⟫_ℂ).re ≤
        (⟪f, actualNormalizedB u hu S Ω A bound hA R f⟫_ℂ).re := by
  classical
  intro S u v hu hv f
  have finite (c : S → ℂ) :
      (1-q.re)*(∑ i : S, ‖c i‖^2) ≤
        (∑ s : Fin 3, ‖∑ i : S, u i.val s * c i‖^2) ∧
      (∑ s : Fin 3, ‖∑ i : S, u i.val s * c i‖^2) ≤
        (1-q.re)*(∑ i : S, ‖c i‖^2) + (4/3 : ℝ)*
          (∑ s : Fin 3, ‖∑ i : S, v i.val s * c i‖^2) ∧
      (1/3 : ℝ)*(∑ s : Fin 3, ‖∑ i : S, v i.val s * c i‖^2) ≤
        (∑ s : Fin 3, ‖∑ i : S, u i.val s * c i‖^2) := by
    simpa only [S, u, v, sum_univ_mark] using
      nativeTriad_scalar_phase_bounds q hq hr
        (fun i => c ⟨i, Finset.mem_univ i⟩)
  have low := actualNormalizedB_form_le_of_scalar_synthesis_le
    hd u u hu hu S Ω A meas bound sep hA ma ab R hR (-(1-q.re)) 2
    (fun c => by linarith only [(finite c).1]) f
  have upper := actualNormalizedB_form_le_of_scalar_synthesis_le
    hd u v hu hv S Ω A meas bound sep hA ma ab R hR (1-q.re) (4/3)
    (fun c => (finite c).2.1) f
  have gauge := actualNormalizedB_form_le_of_scalar_synthesis_le
    hd v u hv hu S Ω A meas bound sep hA ma ab R hR 0 3
    (fun c => by linarith only [(finite c).2.2]) f
  refine ⟨?_, upper, ?_⟩
  · linarith only [low]
  · linarith only [gauge]

end C182FiniteTag
