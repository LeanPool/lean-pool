/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173NativeSpringDarkForce
public import LeanPool.C173.C173NativeSpringDarkOddEvenCov
public import LeanPool.C173.C173NativeProfileE1MomentAlgebra
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Ring

/-! # C173 Native Spring Dark Force Moments -/

public section
noncomputable section
open Matrix Filter Set MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators ProbabilityTheory

namespace C173.SpringBridge

open C173.Pathwise C173.RootDensity C173.Call38 C173.Call43 C173.Call47

/-- The original H(z) insertion has a stationary mean and exact
centered second moment on the physical dark path. This is the
fixed-window uniform input for the remaining force-clock covariance. -/
theorem native_spring_dark_force_clock_moments
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (G : PairGraph) {α κ T : ℝ}
    (hK : (pairStiffness G α κ).PosDef) (hα : 0 < α) (hκ : 0 ≤ κ) (hT : 0 < T)
    (path : GibbsQuarticPath P (pairStiffness G α κ) 0 0 T)
    (hind : path.InitialNoiseIndependent) {H : ℝ≥0} (hH : 0 < H)
    (s : Horizon (H : ℝ)) :
    let μ := Call34.shiftedDarkKernel (P.map (Call34.darkProject ∘ path.stateSegment H))
      (0 : Call34.BrightPath H)
    let C := 15 * T + 16 * α * nativeProfileDarkVariance α κ T
    let F := nativeSpringDarkForce G α κ s
    MemLp F 2 μ ∧ (∫ x, F x ∂μ) = C ∧
      (∫ x, (F x-C) ^ 2 ∂μ) = 2 * T ^ 2 * C173.SpringProfile.twoTimeKernel α 0 κ := by
  let μ := Call34.shiftedDarkKernel (P.map (Call34.darkProject ∘ path.stateSegment H))
      (0 : Call34.BrightPath H)
  let C := 15 * T + 16 * α * nativeProfileDarkVariance α κ T
  let F := nativeSpringDarkForce G α κ s
  let L (a : Fin 2) (i : Site) (x : StatePath Site H) :=
    Call27.linearMode (pairLegRow G α κ a i) (x s)
  let D (a : Fin 2) (i : Site) (x : StatePath Site H) := L 0 i x * L a i x
  let G' (i : Site) (x : StatePath Site H) := D 1 i x + α * D 0 i x
  let _ : IsProbabilityMeasure μ :=
    (C173.native_harmonic_conditional_legs_gaussian _ hK hT path hind hH
      (0 : Call34.BrightPath H) (fun _ : Unit => pairLegRow G α κ 0 0)
      (fun _ => s)).isProbabilityMeasure
  have hD (a : Fin 2) (i : Site) : MemLp (D a i) 2 μ := by
    have h := native_spring_dark_occurrence_memLp_two G hK hT path hind hH
      (![0, a] : Fin 2 → Fin 2) (fun _ => i) (fun _ => s) [0, 1]
    simp only [Call29.occurrenceProduct, mul_one] at h
    exact h
  have hI (a : Fin 2) (i : Site) : Integrable (D a i) μ := (hD a i).integrable (by norm_num)
  have hG (i : Site) : MemLp (G' i) 2 μ := (hD 1 i).add ((hD 0 i).const_mul α)
  have e : F = fun x => ∑ i : Site, G' i x := by
    funext x
    unfold F nativeSpringDarkForce
    apply Finset.sum_congr rfl
    intro i _
    dsimp only [G', D, L]
    ring
  have hFp : MemLp F 2 μ := by
    rw [e]
    exact memLp_finsetSum Finset.univ (fun i _ => hG i)
  have hOne (a : Fin 2) (i : Site) :
      (∫ x, D a i x ∂μ) = darkCovEntry G α κ T s s 0 a i i := by
    have h := native_pair_conditional_occurrence G hK hα hκ hT path hind hH
      (0 : Call34.BrightPath H) (![0, a] : Fin 2 → Fin 2) (fun _ => i) (fun _ => s) [0, 1]
    change (∫ x, Call29.occurrenceProduct _ [0, 1] ∂μ) =
      Call17.wickFuel (fun p : Fin 2 => α ^ ((![0, a] : Fin 2 → Fin 2) p).val*
        ((0 : Call34.BrightPath H) s/16))
        (fun p q : Fin 2 => darkCovEntry G α κ T s s (![0, a] p) (![0, a] q) i i) 2 [0, 1] at h
    simp only [ContinuousMap.zero_apply, zero_div, mul_zero, Call29.occurrenceProduct,
      Call17.wickFuel, Call17.chooseOne, List.map_nil, List.map_cons, List.sum_nil, List.sum_cons,
      add_zero, zero_add, mul_one] at h
    exact h
  have hMean : (∫ x, F x ∂μ) = C := by
    rw [e, integral_finsetSum Finset.univ (fun i _ => (hG i).integrable (by norm_num))]
    have E (i : Site) : (∫ x, G' i x ∂μ) = (15/16) * T + α * nativeProfileDarkVariance α κ T := by
      unfold G'
      rw [integral_add (hI 1 i) ((hI 0 i).const_mul α), integral_const_mul, hOne 1 i, hOne 0 i]
      rw [nativeProfileDarkDiagonal01 G hα hκ s i, nativeProfileDarkDiagonal00 G α κ T s i]
    simp only [E, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_ofNat, C]
    ring
  change MemLp F 2 μ ∧ (∫ x, F x ∂μ) = C ∧ _
  refine ⟨hFp, hMean, ?_⟩
  have hcov := native_spring_dark_force_measured_covariance G hK hα hκ hT path hind hH s s
  change cov[F, F;μ] = 2 * T ^ 2 * C173.SpringProfile.twoTimeKernel α |(s : ℝ)-(s : ℝ)| κ at hcov
  rw [sub_self, abs_zero] at hcov
  change (∫ x, (F x-C) ^ 2 ∂μ) = _
  convert hcov using 1
  unfold covariance
  rw [hMean]
  apply integral_congr_ae
  filter_upwards with x
  exact pow_two _

end C173.SpringBridge
