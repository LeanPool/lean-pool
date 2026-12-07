/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

/- Unitary rephasing on the physical marked probe Hilbert space. -/
module
public import LeanPool.C182DirectionalRank.PhaseWhitening
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Tactic

/-! # Phase Gauge Transport -/

@[expose] public section
noncomputable section

open MeasureTheory ContinuousLinearMap C182TriadOp
open scoped InnerProductSpace CStarAlgebra ENNReal

namespace C182FiniteTag

/-- Package the already checked native rephasing sum as an actual unitary
conjugacy.  This transports one fixed singular frame with unchanged constants. -/
theorem actualNormalizedB_rephase_unitary
    {d m k : ℕ} (hd : 0 < d) (u : Tags m k) (unit : ∀ i, ‖u i‖ = 1)
    (phase : Fin m → ℂ) (hphase : ∀ i, ‖phase i‖ = 1)
    (S : Finset (Fin m)) (Ω : Fin m → Set (Site d)) (A : Set (Site d))
    (meas : ∀ i, MeasurableSet (Ω i)) (bound : ∀ i, Bornology.IsBounded (Ω i))
    (sep : Pairwise fun i j => Disjoint (Ω i) (Ω j))
    (hA : volume A ≠ ⊤) (ma : MeasurableSet A) (ab : Bornology.IsBounded A)
    (R : ℝ) (hR : 0 < R) :
    let p := actualTagBlocks S Ω
    let U := ∑ i : S, phase i.val • p.P i
    let tags : Tags m k := fun i => phase i • u i
    let ht : ∀ i, ‖tags i‖ = 1 := fun i => by
      simp [tags, norm_smul, hphase, unit]
    U.adjoint * U = 1 ∧ U * U.adjoint = 1 ∧
      actualNormalizedB tags ht S Ω A bound hA R =
        U.adjoint * actualNormalizedB u unit S Ω A bound hA R * U := by
  classical
  intro p U tags ht
  let V := ∑ i : S, star (phase i.val) • p.P i
  have adj : U.adjoint = V := by
    change star U = V
    dsimp only [U, V]
    rw [star_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [star_smul, (p.selfAdjoint i).star_eq]
  have mark_mul (a b : S → ℂ) :
      (∑ i : S, a i • p.P i) * (∑ i : S, b i • p.P i) =
        ∑ i : S, (a i * b i) • p.P i := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum, Finset.sum_eq_single i]
    · rw [smul_mul_assoc, mul_smul_comm, smul_smul, p.mul_eq]
      simp only [ite_true]
    · intro j _ hji
      rw [smul_mul_assoc, mul_smul_comm, smul_smul, p.mul_eq]
      simp [Ne.symm hji]
    · intro hi
      exact (hi (Finset.mem_univ i)).elim
  have un (i : S) : star (phase i.val) * phase i.val = 1 := by
    rw [Complex.star_def, Complex.conj_mul', hphase i.val]
    norm_num
  have un' (i : S) : phase i.val * star (phase i.val) = 1 := by
    rw [mul_comm]
    exact un i
  have vu : V * U = 1 := by
    change (∑ i : S, star (phase i.val) • p.P i) *
      (∑ i : S, phase i.val • p.P i) = 1
    rw [mark_mul]
    simp only [un, one_smul, p.sum_eq_one]
  have uv : U * V = 1 := by
    change (∑ i : S, phase i.val • p.P i) *
      (∑ i : S, star (phase i.val) • p.P i) = 1
    rw [mark_mul]
    simp only [un', one_smul, p.sum_eq_one]
  let B := actualNormalizedB u unit S Ω A bound hA R
  let B' := actualNormalizedB tags ht S Ω A bound hA R
  have phased := actualNormalizedB_rephase_sum hd u unit phase hphase
    S Ω A meas bound sep hA ma ab R hR
  have diff : B' - 1 = V * (B - 1) * U := by
    change B' - 1 = ∑ i : S, ∑ j : S, _ at phased
    rw [phased]
    simp only [V, U, Finset.sum_mul]
    simp only [Finset.mul_sum, smul_mul_assoc, mul_smul_comm, smul_smul,
        mul_comm (phase _) (star _)]
    rfl
  have diff' : B' - 1 = V * B * U - 1 := by
    simpa only [mul_sub, sub_mul, mul_one, vu] using diff
  have eq : B' = V * B * U := by
    calc
      B' = (B' - 1) + 1 := (sub_add_cancel B' 1).symm
      _ = (V * B * U - 1) + 1 := by rw [diff']
      _ = V * B * U := sub_add_cancel _ _
  refine ⟨?_, ?_, ?_⟩
  · rw [adj]
    exact vu
  · rw [adj]
    exact uv
  · change B' = U.adjoint * B * U
    simpa only [adj] using eq

/-- A displayed orthonormal frame transports without a min--max claim. -/
theorem unitary_conjugate_displayed_frame
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (U B C : H →L[ℂ] H) (hU : U * U.adjoint = 1)
    (hC : C = U.adjoint * B * U)
    {N : ℕ} (v : Fin N → H) (hv : Orthonormal ℂ v) (t : ℝ)
    (ray : ∀ j, (⟪v j, B (v j)⟫_ℂ).re ≤ t) :
    Orthonormal ℂ (fun j => U.adjoint (v j)) ∧
      ∀ j, (⟪U.adjoint (v j), C (U.adjoint (v j))⟫_ℂ).re ≤ t := by
  have inv (f : H) : U (U.adjoint f) = f := DFunLike.congr_fun hU f
  have inner_map (f g : H) : ⟪U.adjoint f, U.adjoint g⟫_ℂ = ⟪f, g⟫_ℂ := by
    rw [adjoint_inner_right, inv]
  have norm_map (f : H) : ‖U.adjoint f‖ = ‖f‖ := by
    have hs : ‖U.adjoint f‖^2 = ‖f‖^2 := by
      have hre := congrArg (RCLike.re (K := ℂ)) (inner_map f f)
      simpa only [inner_self_eq_norm_sq] using hre
    nlinarith only [hs, norm_nonneg (U.adjoint f), norm_nonneg f]
  let L : H →ₗᵢ[ℂ] H :=
    { toLinearMap := U.adjoint.toLinearMap
      norm_map' := norm_map }
  refine ⟨hv.comp_linearIsometry L, ?_⟩
  intro j
  rw [hC]
  change (⟪U.adjoint (v j), U.adjoint (B (U (U.adjoint (v j))))⟫_ℂ).re ≤ t
  rw [inv, inner_map]
  exact ray j

end C182FiniteTag
