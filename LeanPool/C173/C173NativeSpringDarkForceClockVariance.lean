/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173NativeSpringDarkForceMoments
public import LeanPool.C173.C173Call44NativeFubiniCandidate
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # C173 Native Spring Dark Force Clock Variance -/

public section
noncomputable section
open Matrix Filter Set MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BigOperators ProbabilityTheory

namespace C173.SpringBridge

open C173.Pathwise C173.RootDensity C173.Call38 C173.Call40 C173.Call43 C173.Call44 C173.Call47

/-- Covariance Fubini for the actual dark quadratic force averaged on
the original unnormalized bulk clock. The output attaches the physical
(38) kernel to the variance of the original force slot, for the
actual dark marginal and any continuous deterministic clock weight
(in particular the squared original bright trajectory). -/
theorem native_spring_dark_force_bulk_variance
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (G : PairGraph) {α κ T : ℝ}
    (hK : (pairStiffness G α κ).PosDef) (hα : 0 < α) (hκ : 0 ≤ κ) (hT : 0 < T)
    (path : GibbsQuarticPath P (pairStiffness G α κ) 0 0 T)
    (hind : path.InitialNoiseIndependent) {H : ℝ≥0} (hH : 0 < H)
    (β : Horizon (H : ℝ) → ℝ) (hβ : Continuous β) :
    let μ := Call34.shiftedDarkKernel (P.map (Call34.darkProject ∘ path.stateSegment H))
      (0 : Call34.BrightPath H)
    let ν := vertexTimeMeasure H .force
    let J (x : StatePath Site H) := ∫ t, β t * nativeSpringDarkForce G α κ t x ∂ν
    let F (s : Horizon (H : ℝ) × Horizon (H : ℝ)) :=
      β s.1 * β s.2 * C173.SpringProfile.twoTimeKernel α |(s.1 : ℝ)-(s.2 : ℝ)| κ
    Var[J;μ] = 2 * T ^ 2 * ∫ s, F s ∂(ν.prod ν) := by
  let μ := Call34.shiftedDarkKernel (P.map (Call34.darkProject ∘ path.stateSegment H))
      (0 : Call34.BrightPath H)
  let _ : IsProbabilityMeasure μ :=
    (C173.native_harmonic_conditional_legs_gaussian _ hK hT path hind hH
      (0 : Call34.BrightPath H) (fun _ : Unit => pairLegRow G α κ 0 0)
      (fun _ => ⟨0, le_rfl, H.coe_nonneg⟩)).isProbabilityMeasure
  let ν := vertexTimeMeasure H .force
  let _ : IsFiniteMeasure ν := vertex_time_finite H .force
  let D := Horizon (H : ℝ)
  let F (t : D) := nativeSpringDarkForce G α κ t
  let c := 15 * T + 16 * α * nativeProfileDarkVariance α κ T
  let V := 2 * T ^ 2 * C173.SpringProfile.twoTimeKernel α 0 κ
  let B (x : StatePath Site H) (t : D) := β t * (F t x-c)
  let J (x : StatePath Site H) := ∫ t, β t * F t x ∂ν
  let J₀ (x : StatePath Site H) := ∫ t, B x t ∂ν
  have hF (t : D) := native_spring_dark_force_clock_moments G hK hα hκ hT path hind hH t
  have fC : Continuous (fun q : StatePath Site H × D => F q.2 q.1) := by
    unfold F nativeSpringDarkForce
    have hE : Continuous (fun q : StatePath Site H × D => q.1 q.2) :=
      continuous_fst.eval continuous_snd
    have line (a : Fin 2) (i : Site) : Continuous (Call27.linearMode (pairLegRow G α κ a i)) :=
      continuous_finsetSum _ (fun j _ => continuous_const.mul (continuous_apply j))
    exact continuous_finsetSum _ (fun i _ => ((line 0 i).comp hE).mul
      (((line 1 i).comp hE).add (((line 0 i).comp hE).const_mul _)))
  have bC : Continuous (fun q : StatePath Site H × D => B q.1 q.2) :=
    (hβ.comp continuous_snd).mul (fC.sub continuous_const)
  have bLp (t : D) : MemLp (fun x => B x t) 2 μ :=
    ((hF t).1.sub (memLp_const c)).const_mul (β t)
  have zB (t : D) : (∫ x, B x t ∂μ) = 0 := by
    have iF := (hF t).1.integrable (show (1 : ℝ≥0∞) ≤ 2 by norm_num)
    have e : (∫ x, F t x ∂μ) = c := (hF t).2.1
    simp only [B, integral_const_mul]
    rw [integral_sub iF (integrable_const _), e, integral_const, probReal_univ, one_smul,
      sub_self, mul_zero]
  have bSq (t : D) : (∫ x, (B x t) ^ 2 ∂μ) = (β t) ^ 2 * V := by
    simp only [B, mul_pow, integral_const_mul]
    exact congrArg ((β t) ^ 2 * ·) (hF t).2.2
  obtain ⟨M, hM⟩ := (isCompact_univ : IsCompact (univ : Set D)).exists_bound_of_continuousOn
    hβ.continuousOn
  have hM' (t : D) : ‖β t‖ ≤ M := hM t trivial
  have hV : 0 ≤ V := by
    have eq := (hF (⟨0, le_rfl, H.coe_nonneg⟩ : D)).2.2
    change _ = V at eq
    rw [← eq]
    exact integral_nonneg fun _ => sq_nonneg _
  have BS (t : D) : (∫ x, (B x t) ^ 2 ∂μ) ≤ M ^ 2 * V := by
    rw [bSq]
    apply mul_le_mul_of_nonneg_right _ hV
    rw [← sq_abs (β t)]
    exact pow_le_pow_left₀ (abs_nonneg _) (by simpa [Real.norm_eq_abs] using hM' t) _
  have bI : Integrable (fun q : StatePath Site H × D => B q.1 q.2) (μ.prod ν) := by
    refine integrable_prod_of_uniform_sections _ bC.aestronglyMeasurable (1 + M ^ 2 * V)
      (fun t => (bLp t).integrable (by norm_num)) ?_
    intro t
    have e (x : StatePath Site H) : ‖B x t‖ ≤ 1 + (B x t) ^ 2 := by
      rw [Real.norm_eq_abs]
      nlinarith [sq_nonneg (|B x t|-1), sq_abs (B x t)]
    calc
      _ ≤ ∫ x, 1 + (B x t) ^ 2 ∂μ :=
        integral_mono ((bLp t).integrable (by norm_num)).norm
          ((integrable_const _).add (bLp t).integrable_sq) e
      _ ≤ _ := by
        rw [integral_add (integrable_const _) (bLp t).integrable_sq, integral_const,
          probReal_univ, one_smul]
        exact add_le_add le_rfl (BS t)
  let Q (p : StatePath Site H × (D × D)) := B p.1 p.2.1 * B p.1 p.2.2
  have qC : Continuous Q :=
    (bC.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).mul
      (bC.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))
  have qI : Integrable Q (μ.prod (ν.prod ν)) := by
    refine integrable_prod_of_uniform_sections _ qC.aestronglyMeasurable (2 * (M ^ 2 * V))
      (fun t => by exact (bLp t.1).integrable_mul (bLp t.2)) ?_
    intro t
    have e (x : StatePath Site H) : ‖Q (x, t)‖ ≤ (B x t.1) ^ 2 + (B x t.2) ^ 2 := by
      change ‖B x t.1 * B x t.2‖ ≤ _
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      nlinarith [sq_nonneg (|B x t.1|-|B x t.2|), sq_abs (B x t.1), sq_abs (B x t.2),
        sq_nonneg (B x t.1), sq_nonneg (B x t.2)]
    calc
      _ ≤ ∫ x, (B x t.1) ^ 2 + (B x t.2) ^ 2 ∂μ :=
        integral_mono ((bLp t.1).integrable_mul (bLp t.2)).norm
          ((bLp t.1).integrable_sq.add (bLp t.2).integrable_sq) e
      _ ≤ _ := by
        rw [integral_add (bLp t.1).integrable_sq (bLp t.2).integrable_sq, two_mul]
        exact add_le_add (BS t.1) (BS t.2)
  have Jmean : (∫ x, J₀ x ∂μ) = 0 := by
    have h := integral_integral_swap (f := B) bI
    change (∫ x, J₀ x ∂μ) = _ at h
    rw [h]
    simp only [zB, integral_zero]
  have Jensen0 : ∀ x, J₀ x ^ 2 = ∫ s, Q (x, s) ∂(ν.prod ν) := by
    intro x
    have h := integral_prod_mul (μ := ν) (ν := ν) (f := B x) (g := B x)
    simpa only [J₀, Q, pow_two] using h.symm
  have Jint : Integrable J₀ μ := bI.integral_prod_left
  have JE : J = fun x => J₀ x + c * (∫ t, β t ∂ν) := by
    funext x
    have bx : Continuous (B x) := bC.comp (continuous_const.prodMk continuous_id)
    have ax : Integrable (B x) ν :=
      bx.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have ci : Integrable (fun t => c * β t) ν :=
      (hβ.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).const_mul _
    have fe (t : D) : β t * F t x = B x t + c * β t := by unfold B; ring
    simp only [J, fe, J₀]
    have E : (∫ t, B x t + c * β t ∂ν) = (∫ t, B x t ∂ν)+∫ t, c * β t ∂ν :=
      integral_add ax ci
    rw [E, integral_const_mul]
  have hVar : Var[J;μ] = Var[J₀;μ] := by
    rw [JE]
    exact variance_add_const Jint.aestronglyMeasurable _
  have qPair (s : D × D) : (∫ x, Q (x, s) ∂μ) =
      2 * T ^ 2 * (β s.1 * β s.2 * C173.SpringProfile.twoTimeKernel α |(s.1 : ℝ)-(s.2 : ℝ)| κ) := by
    have h := native_spring_dark_force_measured_covariance G hK hα hκ hT path hind hH s.1 s.2
    change cov[F s.1, F s.2;μ] = _ at h
    unfold covariance at h
    have hMean (s : D) : (∫ x, F s x ∂μ) = c := (hF s).2.1
    simp only [hMean] at h
    have e (x : StatePath Site H) : Q (x, s) =
        (β s.1 * β s.2) * ((F s.1 x-c) * (F s.2 x-c)) := by
      dsimp only [Q, B]
      ring
    simp_rw [e]
    rw [integral_const_mul, h]
    ring
  change Var[J;μ] = _
  rw [hVar, variance_eq_integral Jint.aemeasurable, Jmean]
  simp only [sub_zero, Jensen0]
  rw [integral_integral_swap qI]
  simp only [qPair, integral_const_mul, ν]

end C173.SpringBridge
