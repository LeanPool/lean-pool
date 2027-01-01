/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Paper.Prelim.Fieldlem.FluxContinuity
public import LeanPool.SolaUnique.Paper.Prelim.Fieldlem.RateAndConjugate
public import LeanPool.SolaUnique.Library.Sobolev.ACL.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import LeanPool.SolaUnique.Library.Common.WeakGradient
import LeanPool.SolaUnique.Library.Common.CoordinateGeometry

/-! # Prelim: Fieldlem -/

public section

open MeasureTheory Filter Set Topology
open scoped ENNReal

namespace PLaplace.Paper

open scoped ContDiff in
/-- The weak equation on interior smooth tests. The signed Radon datum is represented by
the difference of two locally finite measures on the open set, and negation swaps the two. -/
@[expose] def fieldlem.WeakEquation {n : ℕ} (Q : TopologicalSpace.Opens (Fin n → ℝ))
    (b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) (G : (Fin n → ℝ) → (Fin n → ℝ))
    (mPos mNeg : Measure ↥Q) : Prop :=
  ∀ φ : (Fin n → ℝ) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ (Q : Set _) →
    let F x := dot (b x (G x)) (fun i => fderiv ℝ φ x (Pi.single i 1))
    IntegrableOn F (Q : Set _) ∧
      (∫ x in (Q : Set _), F x) =
        (∫ x : ↥Q, φ x ∂mPos) - (∫ x : ↥Q, φ x ∂mNeg)

/-- Strong Euclidean-valued convergence of the specified representatives in a finite exponent. -/
@[expose] def fieldlem.StrongConvergence {n : ℕ} (D : Set (Fin n → ℝ)) (r : ℝ)
    (u : ℕ → (Fin n → ℝ) → (Fin n → ℝ)) (v : (Fin n → ℝ) → (Fin n → ℝ)) : Prop :=
  let μ := volume.restrict D
  let V (f : (Fin n → ℝ) → (Fin n → ℝ)) : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n) :=
    fun x => WithLp.toLp 2 (f x)
  (∀ j, MemLp (V (u j)) (ENNReal.ofReal r) μ) ∧
    MemLp (V v) (ENNReal.ofReal r) μ ∧
    Tendsto (fun j => eLpNorm (V (u j) - V v) (ENNReal.ofReal r) μ) atTop (𝓝 0)

/-- The weighted Dini integral of the recession modulus. -/
@[expose] noncomputable def fieldlem.diniIntegral (q : ℝ) (ω : ℝ → ℝ) : ℝ≥0∞ :=
  ∫⁻ r in Ioi (1 : ℝ), ENNReal.ofReal (ω r ^ q / r)

/-- Recession data for the already specified fields and modulus. The homogeneous-field
conditions are stated with the frozen predicate at `ν / 2` and the sharp monotonicity
inequality at `ν`. This expresses all three inequalities of (hom) at the given constants
even when the bound `ν ≤ Λ` is an equality. -/
@[expose] def fieldlem.RecessionData {n : ℕ} (Q : TopologicalSpace.Opens (Fin n → ℝ))
    (p : ℝ) (hp : 2 < p) (hpn : p < n) (ν Λ : ℝ) (hν : 0 < ν) (hνΛ : ν ≤ Λ)
    (b A E : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) (ω : ℝ → ℝ) : Prop :=
  (∀ x ∈ (Q : Set _), ∀ z, b x z = A x z + E x z) ∧
  IsCaratheodory Q A ∧ IsCaratheodory Q E ∧
  SatisfiesHomogeneity Q p hp hpn (ν / 2) Λ (half_pos hν) ((half_lt_self hν).trans_le hνΛ) A ∧
  (∀ᵐ x ∂volume.restrict (Q : Set _), ∀ z₁ z₂,
    ν * len (z₁ - z₂) ^ p ≤ dot (A x z₁ - A x z₂) (z₁ - z₂)) ∧
  BddAbove (ω '' Ici 1) ∧ AntitoneOn ω (Ici 1) ∧ (∀ r : ℝ, 1 ≤ r → 0 ≤ ω r) ∧
  (∀ᵐ x ∂volume.restrict (Q : Set _), ∀ z, 1 ≤ len z →
    len (E x z) ≤ Λ + len z ^ (p - 1) * ω (len z)) ∧
  fieldlem.diniIntegral (conjExponent n p hp hpn) ω < ⊤

private theorem dot_conjugate {n : ℕ}
    (b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) (x z₁ z₂ : Fin n → ℝ) :
    dot (conjugateField b x z₁ - conjugateField b x z₂) (z₁ - z₂) =
      dot (b x (-z₁) - b x (-z₂)) (-z₁ - -z₂) := by
  unfold dot
  apply Finset.sum_congr rfl
  intro i _
  simp only [conjugateField, Pi.sub_apply, Pi.neg_apply]
  ring

private theorem centered_of_conjugate {n : ℕ} {Q : TopologicalSpace.Opens (Fin n → ℝ)}
    {p ν Λ : ℝ} {hp : 2 < p} {hpn : p < n}
    {b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    (hb : SatisfiesCenteredStructure Q p hp hpn ν Λ b) :
    SatisfiesCenteredStructure Q p hp hpn ν Λ (conjugateField b) := by
  obtain ⟨hbCar, hν, hν₁, hΛ, hbGrowth⟩ := hb
  refine ⟨⟨fun z => (hbCar.1 (-z)).neg, ?_⟩, hν, hν₁, hΛ, ?_⟩
  · filter_upwards [hbCar.2] with x hx
    exact (hx.comp continuous_neg).neg
  · filter_upwards [hbGrowth] with x hx z z₁ z₂
    have hz : -z₁ - -z₂ = -(z₁ - z₂) := by abel
    refine ⟨?_, ?_⟩
    · simpa only [conjugateField, len_neg] using (hx (-z) (-z₁) (-z₂)).1
    · rw [dot_conjugate]
      simpa only [hz, len_neg] using (hx (-z) (-z₁) (-z₂)).2

private theorem weakEquation_conjugate {n : ℕ} {Q : TopologicalSpace.Opens (Fin n → ℝ)}
    (b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) {G H : (Fin n → ℝ) → (Fin n → ℝ)}
    (hHG : H =ᵐ[volume.restrict (Q : Set _)] fun x => -G x) (mPos mNeg : Measure ↥Q) :
    fieldlem.WeakEquation Q b G mPos mNeg ↔
      fieldlem.WeakEquation Q (conjugateField b) H mNeg mPos := by
  have hflux (φ : (Fin n → ℝ) → ℝ) :
      (fun x => dot (conjugateField b x (H x)) (fun i => fderiv ℝ φ x (Pi.single i 1)))
        =ᵐ[volume.restrict (Q : Set _)]
      fun x => -dot (b x (G x)) (fun i => fderiv ℝ φ x (Pi.single i 1)) := by
    filter_upwards [hHG] with x hx
    simp only [hx, conjugateField, neg_neg, dot_neg_left]
  constructor
  · intro h φ hφ hc hs
    obtain ⟨hi, he⟩ := h φ hφ hc hs
    refine ⟨hi.neg.congr (hflux φ).symm, ?_⟩
    rw [integral_congr_ae (hflux φ), integral_neg, he, neg_sub]
  · intro h φ hφ hc hs
    obtain ⟨hi, he⟩ := h φ hφ hc hs
    have hn := hi.congr (hflux φ)
    rw [integral_congr_ae (hflux φ), integral_neg] at he
    refine ⟨integrable_neg_iff.mp hn, ?_⟩
    linarith only [he]

/-- `fieldlem`. Centered fields are coercive, are
preserved by sign conjugation, and carry strong convergence to strong flux convergence.
The recession data are preserved by conjugation and their Dini integral bounds the scale sum. -/
theorem fieldlem {n : ℕ} (Q : TopologicalSpace.Opens (Fin n → ℝ))
    (p : ℝ) (hp : 2 < p) (hpn : p < n) (ν Λ : ℝ)
    (b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (hb : SatisfiesCenteredStructure Q p hp hpn ν Λ b) :
    let bNeg := conjugateField b
    -- (f1)
    (∀ᵐ x ∂volume.restrict (Q : Set _), b x 0 = 0 ∧ ∀ z,
      ν * len z ^ p ≤ dot (b x z) z) ∧
    -- (f2)
    (SatisfiesCenteredStructure Q p hp hpn ν Λ bNeg ∧
      (∀ x ∈ (Q : Set _), ∀ z, dot (bNeg x (-z)) (-z) = dot (b x z) z) ∧
      (∀ (w : (Fin n → ℝ) → ℝ) (G : (Fin n → ℝ) → (Fin n → ℝ)),
        MemSobolevLoc Q p (by linarith) w G →
          MemSobolevLoc Q p (by linarith) (fun x => -w x) (fun x => -G x) ∧
          ∀ (H : (Fin n → ℝ) → (Fin n → ℝ)),
            MemSobolevLoc Q p (by linarith) (fun x => -w x) H →
            ∀ (mPos mNeg : Measure ↥Q) [IsLocallyFiniteMeasure mPos] [IsLocallyFiniteMeasure mNeg],
              fieldlem.WeakEquation Q b G mPos mNeg ↔ fieldlem.WeakEquation Q bNeg H mNeg mPos)) ∧
    -- (f3)
    (∀ (r : ℝ), p - 1 ≤ r → ∀ D : Set (Fin n → ℝ), D ⊆ Q → NullMeasurableSet D volume →
      ∀ ξj ξ, fieldlem.StrongConvergence D r ξj ξ →
        fieldlem.StrongConvergence D (r / (p - 1))
          (fun j x => b x (ξj j x)) (fun x => b x (ξ x))) ∧
    -- (f4)
    (∀ (A E : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) (ω : ℝ → ℝ),
      let q := conjExponent n p hp hpn
      let I := fieldlem.diniIntegral q ω
      let hνΛ := hb.2.2.1.trans hb.2.2.2.1
      fieldlem.RecessionData Q p hp hpn ν Λ hb.2.1 hνΛ b A E ω →
        (∀ᵐ x ∂volume.restrict (Q : Set _), A x 0 = 0 ∧ E x 0 = 0 ∧ ∀ z,
          len (A x z) ≤ Λ * len z ^ (p - 1) ∧ len (E x z) ≤ 2 * Λ * len z ^ (p - 1)) ∧
        fieldlem.RecessionData Q p hp hpn ν Λ hb.2.1 hνΛ bNeg
          (conjugateField A) (conjugateField E) ω ∧
        ((∑' i : ℕ, ENNReal.ofReal (ω ((2 : ℝ) ^ (((i : ℝ) + 1) / (2 * p))) ^ q)) ≤
          ENNReal.ofReal (2 * p / Real.log 2) * I ∧
          ENNReal.ofReal (2 * p / Real.log 2) * I < ⊤)) := by
  dsimp only
  refine ⟨?_, ⟨centered_of_conjugate hb, ?_, ?_⟩, ?_, ?_⟩
  · filter_upwards [hb.2.2.2.2] with x hx
    have hzero := (hx 0 0 0).1
    rw [len_zero, Real.zero_rpow (by linarith : p - 1 ≠ 0), mul_zero] at hzero
    have hzero' := norm_le_zero_iff.mp ((norm_le_len (b x 0)).trans hzero)
    exact ⟨hzero', fun z => by simpa only [sub_zero, hzero'] using (hx z z 0).2⟩
  · intro x _ z
    simp [conjugateField, dot]
  · intro w G hw
    have hn := memSobolevLoc_neg hw
    refine ⟨hn, ?_⟩
    intro H hH mPos mNeg _ _
    exact weakEquation_conjugate b (weakGradient_ae_eq_of_memLpLoc hH hn) mPos mNeg
  · intro r hr D hD hDm ξj ξ hξ
    exact fieldlem.flux_continuity p hp hpn Q b ⟨ν, Λ, hb⟩ r hr D hD hDm ξj ξ
      hξ.1 hξ.2.1 hξ.2.2
  · intro A E ω hdata
    obtain ⟨hsum, hAc, hEc, hA, hSharp, hBound, hAnti, hNonneg, hE, hDini⟩ := hdata
    have hHalf : SatisfiesCenteredStructure Q p hp hpn (ν / 2) Λ b := by
      obtain ⟨hCar, hν, hν₁, hΛ, hGrowth⟩ := hb
      refine ⟨hCar, half_pos hν, (half_lt_self hν).le.trans hν₁, hΛ, ?_⟩
      filter_upwards [hGrowth] with x hx z z₁ z₂
      refine ⟨(hx z z₁ z₂).1, ?_⟩
      exact (mul_le_mul_of_nonneg_right (half_lt_self hν).le
        (Real.rpow_nonneg (len_nonneg _) _)).trans (hx z z₁ z₂).2
    obtain ⟨hGrowth, ⟨hsumNeg, _, hAcNeg, hEcNeg, hANeg, hBound, hAnti, hNonneg, hENeg, hDini⟩,
      hSeries⟩ := fieldlem.rate_and_conjugate Q p hp hpn (ν / 2) Λ _ _ b A E ω
        hHalf hsum hAc hEc hA hBound hAnti hNonneg hE hDini
    refine ⟨hGrowth, ⟨hsumNeg, hAcNeg, hEcNeg, hANeg, ?_, hBound, hAnti, hNonneg, hENeg, hDini⟩,
      hSeries⟩
    filter_upwards [hSharp] with x hx z₁ z₂
    have hz : -z₁ - -z₂ = -(z₁ - z₂) := by abel
    rw [dot_conjugate]
    simpa only [hz, len_neg] using hx (-z₁) (-z₂)

end PLaplace.Paper

end
