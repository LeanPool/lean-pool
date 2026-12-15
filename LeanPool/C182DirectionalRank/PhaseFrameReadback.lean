/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C182DirectionalRank.PhaseGaugeTransport
public import LeanPool.C182DirectionalRank.PhaseNativeComparison
public import LeanPool.C182DirectionalRank.C182FiniteTagRank.DependentFrame
import Mathlib.Tactic

/-! # Phase Frame Readback -/

@[expose] public section
noncomputable section

open Filter MeasureTheory ContinuousLinearMap C182TriadOp U22V
open scoped InnerProductSpace CStarAlgebra ComplexConjugate ENNReal Topology

namespace C182FiniteTag

/-- Transport a single fixed physical frame to every phase without varying
its dimension or its singular-phase decay rate. -/
theorem actual_nativePhase_frame_from_pi
    {d N : ℕ} (hd : 0 < d)
    (Ω : Fin 3 → Set (Site d)) (A : Set (Site d))
    (meas : ∀ i, MeasurableSet (Ω i)) (bound : ∀ i, Bornology.IsBounded (Ω i))
    (sep : Pairwise fun i j => Disjoint (Ω i) (Ω j))
    (hA : volume A ≠ ⊤) (ma : MeasurableSet A) (ab : Bornology.IsBounded A)
    (R : ℝ) (hR : 0 < R)
    (q : ℂ) (hq : ‖q‖ = 1) (hr : (1 / 2 : ℝ) ≤ q.re)
    (t : ℝ) :
    let S : Finset (Fin 3) := Finset.univ
    let πTag := unitPhaseTag (-1)
    let hπ := native_unitPhaseTag_norm (-1) (by simp)
    let z := -(q^3)
    let hz := native_unitPhaseTag_norm z (by simp [z, hq])
    ∀ (v : Fin N → H2 (probeMeasure S Ω)), Orthonormal ℂ v →
      (∀ j, (⟪v j, actualNormalizedB πTag hπ S Ω A bound hA R (v j)⟫_ℂ).re ≤ t) →
      ∃ w : Fin N → H2 (probeMeasure S Ω), Orthonormal ℂ w ∧
        ∀ j, (⟪w j, actualNormalizedB (unitPhaseTag z) hz S Ω A bound hA R (w j)⟫_ℂ).re ≤
          1-q.re + (4/3 : ℝ)*t := by
  classical
  intro S πTag hπ z hz v hv ray
  let g := nativePhaseGauge q
  have hg : ∀ i, ‖g i‖ = 1 := by
    intro i
    fin_cases i <;> simp [g, nativePhaseGauge, hq, norm_pow]
  let U := ∑ i : S, g i.val • (actualTagBlocks S Ω).P i
  let Bπ := actualNormalizedB πTag hπ S Ω A bound hA R
  let Bg := actualNormalizedB (nativeGaugedPiTags q)
    (nativeGaugedPiTags_norm q hq) S Ω A bound hA R
  have con := actualNormalizedB_rephase_unitary hd πTag hπ g hg S Ω A meas bound
    sep hA ma ab R hR
  have hU : U * U.adjoint = 1 := con.2.1
  have hBg : Bg = U.adjoint * Bπ * U := con.2.2
  obtain ⟨hw, wRay⟩ := unitary_conjugate_displayed_frame U Bπ Bg hU hBg v hv t ray
  refine ⟨fun j => U.adjoint (v j), hw, ?_⟩
  intro j
  let f := U.adjoint (v j)
  have hu := (actualNormalizedB_triad_gauge_forms hd q hq hr Ω A meas bound sep
    hA ma ab R hR f).2.1
  have hnorm : ‖f‖ = 1 := hw.norm_eq_one j
  rw [hnorm, one_pow, mul_one] at hu
  exact hu.trans (add_le_add_right (mul_le_mul_of_nonneg_left (wRay j)
      (by norm_num : (0 : ℝ) ≤ 4/3)) _)

end C182FiniteTag
