/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Ported from scottnarmstrong/Critical2DKPZ at f1c98dacb2a8.
Modified for Lean Pool's pinned toolchain and module layout. -/

module

public import LeanPool.CriticalPolymerMoments.SHF.DeltaBose.PathDominating
import Mathlib.Tactic

/-!
# Form bounds for path-dominating kernels

Uniform bilinear form bounds for the recursively split supremum/Laplace
majorant, including the initial incoming block and its fused collision tail.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace Critical2DKPZ.DeltaBose

private noncomputable def pathLaplaceFactor (A rate : ℝ) : ℝ :=
  max integratedPotentialRowConstant.toReal 1 * (4 * Real.pi) *
    (Real.log rate - A)⁻¹

private theorem pathLaplaceFactor_pos {A rate : ℝ}
    (hA : Real.exp (A + 1) ≤ rate) : 0 < pathLaplaceFactor A rate := by
  have hrate : 0 < rate := (Real.exp_pos _).trans_le hA
  have hlog : A + 1 ≤ Real.log rate := by
    calc
      A + 1 = Real.log (Real.exp (A + 1)) := (Real.log_exp _).symm
      _ ≤ Real.log rate := Real.log_le_log (Real.exp_pos _) hA
  have hgap : 0 < Real.log rate - A := by linarith
  unfold pathLaplaceFactor
  exact mul_pos (mul_pos
    (lt_of_lt_of_le zero_lt_one (le_max_right _ _))
    (mul_pos (by norm_num) Real.pi_pos)) (inv_pos.mpr hgap)

private theorem laplaceCollision_le_pathLaplaceFactor {A θ rate : ℝ}
    (hθ : θ ≤ A) (hExp : Real.exp (A + 1) ≤ rate) :
    ENNReal.ofReal (4 * Real.pi * (Real.log rate - θ)⁻¹) ≤
      ENNReal.ofReal (pathLaplaceFactor A rate) := by
  have hlog : A + 1 ≤ Real.log rate := by
    calc
      A + 1 = Real.log (Real.exp (A + 1)) := (Real.log_exp _).symm
      _ ≤ Real.log rate := Real.log_le_log (Real.exp_pos _) hExp
  have hdenA : 0 < Real.log rate - A := by linarith
  have hdenθ : 0 < Real.log rate - θ := by linarith
  have hdenle : Real.log rate - A ≤ Real.log rate - θ := by linarith
  have hinv : (Real.log rate - θ)⁻¹ ≤ (Real.log rate - A)⁻¹ :=
    (inv_le_inv₀ hdenθ hdenA).mpr hdenle
  apply ENNReal.ofReal_le_ofReal
  unfold pathLaplaceFactor
  have hM : 1 ≤ max integratedPotentialRowConstant.toReal 1 := le_max_right _ _
  calc
    4 * Real.pi * (Real.log rate - θ)⁻¹ =
        (1 : ℝ) * (4 * Real.pi) * (Real.log rate - θ)⁻¹ := by ring
    _ ≤ max integratedPotentialRowConstant.toReal 1 *
          (4 * Real.pi) * (Real.log rate - θ)⁻¹ :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hM (by positivity)) (by positivity)
    _ ≤ max integratedPotentialRowConstant.toReal 1 *
          (4 * Real.pi) * (Real.log rate - A)⁻¹ :=
      mul_le_mul_of_nonneg_left hinv (by positivity)

private theorem formBound_laplace_pathTimeKernel_coarse {n : ℕ}
    (A θ rate : ℝ) (hθ : θ ≤ A)
    (hExp : Real.exp (A + 1) ≤ rate) (hrateOne : 1 ≤ rate)
    (α₀ : CollisionPair n)
    (w : List (CollisionPair n))
    (hchain : (α₀ :: w).IsChain (· ≠ ·)) :
    FormBound volume volume
      (laplaceTimeKernel rate (pathTimeKernel θ w (collisionEmbedding α₀) id))
      (ENNReal.ofReal (pathLaplaceFactor A rate ^ w.length)) := by
  have hrate : 0 < rate := (Real.exp_pos _).trans_le hExp
  have hlog : A + 1 ≤ Real.log rate := by
    calc
      A + 1 = Real.log (Real.exp (A + 1)) := (Real.log_exp _).symm
      _ ≤ Real.log rate := Real.log_le_log (Real.exp_pos _) hExp
  have hdenA : 0 < Real.log rate - A := by linarith
  have hdenθ : 0 < Real.log rate - θ := by linarith
  have hdenle : Real.log rate - A ≤ Real.log rate - θ := by linarith
  have hinv : (Real.log rate - θ)⁻¹ ≤ (Real.log rate - A)⁻¹ :=
    (inv_le_inv₀ hdenθ hdenA).mpr hdenle
  have hPtop : integratedPotentialRowConstant ≠ ⊤ :=
    integratedPotentialRowConstant_ne_top
  have hP : integratedPotentialRowConstant =
      ENNReal.ofReal integratedPotentialRowConstant.toReal := by
    exact (ENNReal.ofReal_toReal hPtop).symm
  have hbase : integratedPotentialRowConstant *
      ENNReal.ofReal (4 * Real.pi * (Real.log rate - θ)⁻¹) ≤
      ENNReal.ofReal (pathLaplaceFactor A rate) := by
    rw [hP, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
    apply ENNReal.ofReal_le_ofReal
    unfold pathLaplaceFactor
    have hPM : integratedPotentialRowConstant.toReal ≤
        max integratedPotentialRowConstant.toReal 1 := le_max_left _ _
    have hcoeff : integratedPotentialRowConstant.toReal * (4 * Real.pi) ≤
        max integratedPotentialRowConstant.toReal 1 * (4 * Real.pi) :=
      mul_le_mul_of_nonneg_right hPM (by positivity)
    calc
      integratedPotentialRowConstant.toReal *
          (4 * Real.pi * (Real.log rate - θ)⁻¹) =
        (integratedPotentialRowConstant.toReal * (4 * Real.pi)) *
          (Real.log rate - θ)⁻¹ := by ring
      _ ≤ (max integratedPotentialRowConstant.toReal 1 * (4 * Real.pi)) *
          (Real.log rate - θ)⁻¹ :=
        mul_le_mul_of_nonneg_right hcoeff (by positivity)
      _ ≤ (max integratedPotentialRowConstant.toReal 1 * (4 * Real.pi)) *
          (Real.log rate - A)⁻¹ :=
        mul_le_mul_of_nonneg_left hinv (by positivity)
      _ = max integratedPotentialRowConstant.toReal 1 * (4 * Real.pi) *
          (Real.log rate - A)⁻¹ := by ring
  have hsqrt : 1 ≤ Real.sqrt rate := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hrateOne
  have hinvsqrt : (Real.sqrt rate)⁻¹ ≤ 1 :=
    (inv_le_one₀ (Real.sqrt_pos.2 hrate)).2 hsqrt
  have hendpoint : ENNReal.ofReal ((Real.sqrt rate)⁻¹) ≤ 1 := by
    rw [ENNReal.ofReal_le_one]
    exact hinvsqrt
  have hbasepow :
      (integratedPotentialRowConstant *
        ENNReal.ofReal (4 * Real.pi * (Real.log rate - θ)⁻¹)) ^ w.length ≤
      ENNReal.ofReal (pathLaplaceFactor A rate) ^ w.length :=
    pow_le_pow_left₀ (by positivity) hbase _
  have hfactor :
      (integratedPotentialRowConstant *
        ENNReal.ofReal (4 * Real.pi * (Real.log rate - θ)⁻¹)) ^ w.length *
          ENNReal.ofReal ((Real.sqrt rate)⁻¹) ≤
        ENNReal.ofReal (pathLaplaceFactor A rate ^ w.length) := by
    calc
      _ ≤ ENNReal.ofReal (pathLaplaceFactor A rate) ^ w.length * 1 :=
        mul_le_mul' hbasepow hendpoint
      _ = ENNReal.ofReal (pathLaplaceFactor A rate ^ w.length) := by
        rw [← ENNReal.ofReal_pow (pathLaplaceFactor_pos hExp).le]
        simp
  have hD1 := formBound_laplace_pathTimeKernel (rate := rate) θ hrateOne
    (by linarith) α₀ w hchain
  exact hD1.mono (fun _ _ => le_rfl) hfactor

private theorem rpow_div_nat_neg {a τ : ℝ} (ha : 0 < a) (hτ : 0 < τ)
    (n : ℕ) :
    (τ / a) ^ (-(n : ℝ)) = a ^ n * τ ^ (-(n : ℝ)) := by
  rw [Real.div_rpow hτ.le ha.le, Real.rpow_neg hτ.le, Real.rpow_neg ha.le,
    Real.rpow_natCast, Real.rpow_natCast]
  field_simp

/-- The two terms of a path split have a form bound obtained from their constituent kernels. -/
private theorem splitPathFormBound
    {X Y Z : Type*} [MeasureSpace X] [MeasureSpace Y] [MeasureSpace Z]
    [SigmaFinite (volume : Measure Y)]
    [SigmaFinite (volume : Measure Z)]
    {I : TimeKernel X Y} {J : TimeKernel Y Y} {T : TimeKernel Y Z}
    {Tail : Y → Z → ℝ≥0∞} (rate τ : ℝ)
    (hI : Measurable I) (hJ : Measurable J) (hT : Measurable T)
    (hTail : Measurable (Function.uncurry Tail)) (hTcausal : causalKernel T = T)
    (hSupI : Measurable (Function.uncurry (supTimeKernel rate (τ / 2) I)))
    (hSupJ : Measurable (Function.uncurry (supTimeKernel rate (τ / 4) J)))
    {free entrance collisionSup collisionLap pathLap tailBound : ℝ≥0∞}
    (hFree : FormBound volume volume (supTimeKernel rate (τ / 2) I) free)
    (hEntrance : FormBound volume volume (laplaceTimeKernel rate I) entrance)
    (hCollisionSup : FormBound volume volume (supTimeKernel rate (τ / 4) J) collisionSup)
    (hCollisionLap : FormBound volume volume (laplaceTimeKernel rate J) collisionLap)
    (hPathLap : FormBound volume volume (laplaceTimeKernel rate T) pathLap)
    (hTailBound : FormBound volume volume Tail tailBound) :
    FormBound volume volume
      (fun x y =>
        spatialKernelComp volume (supTimeKernel rate (τ / 2) I)
          (laplaceTimeKernel rate (timeKernelComp volume (causalKernel J) T)) x y +
        spatialKernelComp volume (laplaceTimeKernel rate I)
          (fun z y =>
            spatialKernelComp volume (supTimeKernel rate (τ / 4) J)
              (laplaceTimeKernel rate T) z y +
            spatialKernelComp volume (laplaceTimeKernel rate J) Tail z y) x y)
      (free * (collisionLap * pathLap) + entrance *
        (collisionSup * pathLap + collisionLap * tailBound)) := by
  let Q := timeKernelComp volume (causalKernel J) T
  have hLapI := measurable_laplaceTimeKernel rate hI
  have hLapJ := measurable_laplaceTimeKernel rate hJ
  have hLapT := measurable_laplaceTimeKernel rate hT
  have hLapQ := measurable_laplaceTimeKernel rate
    (measurable_timeKernelComp volume (measurable_causalKernel hJ) hT)
  have hSupComp := measurable_spatialKernelComp volume hSupJ hLapT
  have hTailComp := measurable_spatialKernelComp volume hLapJ hTail
  have hInner := hSupComp.add hTailComp
  have hQeq (x : Y) (y : Z) : laplaceTimeKernel rate Q x y =
      spatialKernelComp volume (laplaceTimeKernel rate J) (laplaceTimeKernel rate T) x y := by
    simpa [Q, hTcausal] using
      laplaceTimeKernel_timeKernelComp_causal volume hJ hT rate x y
  have hQ := (FormBound.comp volume volume volume hLapJ hLapT
    hCollisionLap hPathLap).mono (fun x y => (hQeq x y).le) le_rfl
  have hFirst := FormBound.comp volume volume volume hSupI hLapQ hFree hQ
  have hSupTerm := FormBound.comp volume volume volume hSupJ hLapT hCollisionSup hPathLap
  have hTailTerm := FormBound.comp volume volume volume hLapJ hTail hCollisionLap hTailBound
  have hInnerBound := FormBound.add hSupComp hTailComp hSupTerm hTailTerm
  have hSecond := FormBound.comp volume volume volume hLapI hInner hEntrance hInnerBound
  exact FormBound.add (measurable_spatialKernelComp volume hSupI hLapQ)
    (measurable_spatialKernelComp volume hLapI hInner) hFirst hSecond

/-- A split path contributes one third each from the free, collision and remaining path bounds. -/
private theorem splitPathConstants_le {n k : ℕ}
    {τ Cfree Ccollision C P factor target : ℝ} (hτ : 0 < τ)
    (hfree : 0 ≤ Cfree) (hcollision : 0 ≤ Ccollision) (hC : 0 ≤ C)
    (hP : 0 ≤ P) (hf : 0 ≤ factor) (hft : factor ≤ target)
    (hfone : factor ≤ 1)
    (hfreePart : Cfree * (2 : ℝ) ^ n ≤ C / 3)
    (hcollisionPart : P * Ccollision * (4 : ℝ) ^ n ≤ C / 3)
    (hsmall : P * factor * (4 : ℝ) ^ n ≤ 1 / 3)
    (hrelative : P * factor * (4 : ℝ) ^ n ≤ target / 3) :
    ENNReal.ofReal (Cfree * (τ / 2) ^ (-(n : ℝ))) *
        (ENNReal.ofReal factor * ENNReal.ofReal (factor ^ k)) +
      ENNReal.ofReal P *
        (ENNReal.ofReal (Ccollision * (τ / 4) ^ (-(n : ℝ))) * ENNReal.ofReal (factor ^ k) +
          ENNReal.ofReal factor *
            ENNReal.ofReal (C * (τ / 4) ^ (-(n : ℝ)) * target ^ (k - 1))) ≤
        ENNReal.ofReal (C * τ ^ (-(n : ℝ)) * target ^ k) := by
  have ht : 0 ≤ target := hf.trans hft
  have hpow := pow_le_pow_left₀ hf hft k
  have hstep : factor * factor ^ k ≤ target ^ k :=
    (mul_le_mul_of_nonneg_right hfone (pow_nonneg hf k)).trans (by simpa using hpow)
  have scale₂ := rpow_div_nat_neg (by norm_num : (0 : ℝ) < 2) hτ n
  have scale₄ := rpow_div_nat_neg (by norm_num : (0 : ℝ) < 4) hτ n
  have htail : P * factor * (4 : ℝ) ^ n * target ^ (k - 1) ≤ target ^ k / 3 := by
    cases k with
    | zero => simpa using hsmall
    | succ k =>
      rw [Nat.succ_sub_one]
      calc
        _ ≤ (target / 3) * target ^ k := mul_le_mul_of_nonneg_right hrelative (pow_nonneg ht k)
        _ = _ := by rw [pow_succ]; ring
  rw [← ENNReal.ofReal_mul hf, ← ENNReal.ofReal_mul (by positivity : 0 ≤ Cfree *
      (τ / 2) ^ (-(n : ℝ))), ← ENNReal.ofReal_mul (by positivity : 0 ≤ Ccollision *
      (τ / 4) ^ (-(n : ℝ))), ← ENNReal.ofReal_mul hf,
    ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul hP,
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [scale₂, scale₄]
  have hfreeBound := mul_le_mul hfreePart hstep (by positivity) (by positivity)
  have hcollisionBound := mul_le_mul hcollisionPart hpow (by positivity) (by positivity)
  have htailBound := mul_le_mul_of_nonneg_right htail
    (mul_nonneg hC (by positivity : 0 ≤ τ ^ (-(n : ℝ))))
  have hsum := add_le_add (add_le_add
    (mul_le_mul_of_nonneg_right hfreeBound (by positivity : 0 ≤ τ ^ (-(n : ℝ))))
    (mul_le_mul_of_nonneg_right hcollisionBound (by positivity : 0 ≤ τ ^ (-(n : ℝ)))))
    htailBound
  convert hsum using 1 <;> ring

/-- At the chosen Laplace rate the collision factor is small and bounded by one. -/
private theorem pathLaplaceFactor_small {A rate M q K : ℝ} (n : ℕ)
    (hMone : 1 ≤ M) (hgap : 0 < Real.log rate - A)
    (hgapStrong : K + 1 ≤ Real.log rate - A) (hK : K = 3 * M * q * (4 : ℝ) ^ n)
    (hfactor : pathLaplaceFactor A rate = q / (Real.log rate - A)) :
    pathLaplaceFactor A rate ≤ 1 / (3 * M * (4 : ℝ) ^ n) ∧ pathLaplaceFactor A rate ≤ 1 := by
  have hMpos : 0 < M := zero_lt_one.trans_le hMone
  have hsmall : pathLaplaceFactor A rate ≤ 1 / (3 * M * (4 : ℝ) ^ n) := by
    rw [hfactor, div_le_div_iff₀ hgap (by positivity)]
    calc
      q * (3 * M * (4 : ℝ) ^ n) = K := by rw [hK]; ring
      _ ≤ K + 1 := le_add_of_nonneg_right zero_le_one
      _ ≤ 1 * (Real.log rate - A) := by simpa only [one_mul] using hgapStrong
  refine ⟨hsmall, hsmall.trans ((div_le_one (by positivity)).2 ?_)⟩
  have hpower : 1 ≤ (4 : ℝ) ^ n := one_le_pow₀ (by norm_num)
  exact one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by norm_num : (1 : ℝ) ≤ 3) hMone) hpower

private theorem pathFactor_step_pow_le {factor target : ℝ} (hfactor : 0 ≤ factor)
    (hsmall : factor ≤ 1) (htarget : factor ≤ target) (k : ℕ) :
    factor ^ (k + 1) ≤ target ^ k := by
  rw [pow_succ]
  calc
    _ ≤ target ^ k * 1 :=
      mul_le_mul (pow_le_pow_left₀ hfactor htarget k) hsmall hfactor
        (pow_nonneg (hfactor.trans htarget) k)
    _ = _ := mul_one _

/-- At a sufficiently large Laplace rate, the scaled tail fits both geometric bounds. -/
private theorem splitPathTailFactor_le {n : ℕ} {A rate P M q c : ℝ}
    (hP : 0 ≤ P) (hPM : P ≤ M) (hM : 0 < M) (hgap : 0 < Real.log rate - A)
    (hsmall : q / (Real.log rate - A) ≤ 1 / (3 * M * (4 : ℝ) ^ n))
    (hrelative : P * q * (4 : ℝ) ^ n ≤ c / 3) :
    P * (q / (Real.log rate - A)) * (4 : ℝ) ^ n ≤ 1 / 3 ∧
      P * (q / (Real.log rate - A)) * (4 : ℝ) ^ n ≤ (c / (Real.log rate - A)) / 3 := by
  have hM4 : 0 < M * (4 : ℝ) ^ n := by positivity
  constructor
  · calc
      _ ≤ P * (1 / (3 * M * (4 : ℝ) ^ n)) * (4 : ℝ) ^ n :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsmall hP) (by positivity)
      _ ≤ M * (1 / (3 * M * (4 : ℝ) ^ n)) * (4 : ℝ) ^ n :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hPM (by positivity))
          (by positivity)
      _ = 1 / 3 := by field_simp [ne_of_gt hM4]
  · calc
      _ = (P * q * (4 : ℝ) ^ n) / (Real.log rate - A) := by ring
      _ ≤ (c / 3) / (Real.log rate - A) := div_le_div_of_nonneg_right hrelative hgap.le
      _ = _ := by ring

private theorem exists_formBound_fusedPathDominatingKernel (n : ℕ) (A : ℝ) :
    ∃ C c rate₀ : ℝ, 0 < C ∧ 0 < c ∧ Real.exp (A + 1) ≤ rate₀ ∧
      ∀ θ : ℝ, θ ≤ A → ∀ rate : ℝ, rate₀ ≤ rate →
        ∀ β : CollisionPair n, ∀ w : List (CollisionPair n),
          (β :: w).IsChain (· ≠ ·) →
          ∀ τ₀ : ℝ, 0 < τ₀ → τ₀ ≤ 1 →
            FormBound volume volume
              (pathDominatingKernel θ rate w (collisionEmbedding β) τ₀)
              (ENNReal.ofReal (C * τ₀ ^ (-(n : ℝ)) *
                (c / (Real.log rate - A)) ^ (w.length - 1))) := by
  obtain ⟨Cfree, hCfree, hFree⟩ := exists_formBound_sup_free n
  obtain ⟨Ccollision, rateCollision, hCcollision, hCollision⟩ :=
    exists_formBound_sup_collision n A
  let P : ℝ := integratedPotentialRowConstant.toReal
  let M : ℝ := max P 1
  let q : ℝ := M * (4 * Real.pi)
  let K : ℝ := 3 * M * q * (4 : ℝ) ^ n
  let c : ℝ := K + q + 1
  let C : ℝ := 3 * (Cfree * (2 : ℝ) ^ n +
    M * Ccollision * (4 : ℝ) ^ n + 1)
  let rate₀ : ℝ := max rateCollision (max 1 (Real.exp (A + K + 1)))
  have hPnonneg : 0 ≤ P := by dsimp [P]; exact ENNReal.toReal_nonneg
  have hPtop : integratedPotentialRowConstant ≠ ⊤ :=
    integratedPotentialRowConstant_ne_top
  have hPENN : integratedPotentialRowConstant = ENNReal.ofReal P := by
    dsimp [P]
    exact (ENNReal.ofReal_toReal hPtop).symm
  have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hMone : 1 ≤ M := le_max_right _ _
  have hPM : P ≤ M := le_max_left _ _
  have hqpos : 0 < q := by dsimp [q]; positivity
  have hKpos : 0 < K := by dsimp [K]; positivity
  have hcpos : 0 < c := by dsimp [c]; linarith
  have hCpos : 0 < C := by dsimp [C]; positivity
  have hcq : q ≤ c := by dsimp [c]; linarith
  have hcTail : 3 * M * q * (4 : ℝ) ^ n ≤ c := by
    dsimp [c, K]
    linarith
  have hRate₀exp : Real.exp (A + 1) ≤ rate₀ := by
    dsimp [rate₀]
    apply le_trans ?_ (le_max_of_le_right (le_max_of_le_right le_rfl))
    exact Real.exp_le_exp.mpr (by linarith [hKpos])
  refine ⟨C, c, rate₀, hCpos, hcpos, hRate₀exp, ?_⟩
  intro θ hθ rate hrate β w
  have hrate₀one : 1 ≤ rate₀ := by
    dsimp [rate₀]
    exact le_max_of_le_right (le_max_of_le_left le_rfl)
  have hrateOne : 1 ≤ rate := hrate₀one.trans hrate
  have hRate₀ExpStrong : Real.exp (A + K + 1) ≤ rate₀ := by
    dsimp [rate₀]
    exact le_max_of_le_right (le_max_of_le_right le_rfl)
  have hRateExpStrong : Real.exp (A + K + 1) ≤ rate :=
    hRate₀ExpStrong.trans hrate
  have hExp : Real.exp (A + 1) ≤ rate := hRate₀exp.trans hrate
  have hlog : A + 1 ≤ Real.log rate := by
    calc
      A + 1 = Real.log (Real.exp (A + 1)) := (Real.log_exp _).symm
      _ ≤ Real.log rate := Real.log_le_log (Real.exp_pos _)
        hExp
  have hlogStrong : A + K + 1 ≤ Real.log rate := by
    calc
      A + K + 1 = Real.log (Real.exp (A + K + 1)) := (Real.log_exp _).symm
      _ ≤ Real.log rate := Real.log_le_log (Real.exp_pos _) hRateExpStrong
  have hgap : 0 < Real.log rate - A := by linarith
  have hgapStrong : K + 1 ≤ Real.log rate - A := by linarith
  have hδpos : 0 < pathLaplaceFactor A rate :=
    pathLaplaceFactor_pos hExp
  obtain ⟨hδsmall, hδleOne⟩ := pathLaplaceFactor_small n hMone hgap hgapStrong
    (rfl : K = 3 * M * q * (4 : ℝ) ^ n) (by
      simp [pathLaplaceFactor, q, M, P]
      ring)
  have htargetPos : 0 < c / (Real.log rate - A) := div_pos hcpos hgap
  have hδleTarget : pathLaplaceFactor A rate ≤ c / (Real.log rate - A) := by
    change q * (Real.log rate - A)⁻¹ ≤ c * (Real.log rate - A)⁻¹
    exact mul_le_mul_of_nonneg_right hcq (inv_nonneg.mpr hgap.le)
  have hCsPart : Cfree * (2 : ℝ) ^ n ≤ C / 3 := by
    have hnonneg : 0 ≤ M * Ccollision * (4 : ℝ) ^ n := by positivity
    linarith
  have hCcPart : M * Ccollision * (4 : ℝ) ^ n ≤ C / 3 := by
    have hnonneg : 0 ≤ Cfree * (2 : ℝ) ^ n := by positivity
    linarith
  induction w generalizing β with
  | nil =>
      intro hchain τ₀ hτ₀ hτ₀le
      have hbase := (hFree rate hrateOne τ₀ hτ₀ hτ₀le).2.1 β
      have hpow2 : 1 ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
      have hCfreeC : Cfree ≤ C := by
        calc
          Cfree = Cfree * 1 := (mul_one _).symm
          _ ≤ Cfree * (2 : ℝ) ^ n := mul_le_mul_of_nonneg_left hpow2 hCfree.le
          _ ≤ C / 3 := hCsPart
          _ ≤ C := div_le_self hCpos.le (by norm_num)
      have hconst :
          ENNReal.ofReal (Cfree * τ₀ ^ (-(n : ℝ))) ≤
            ENNReal.ofReal (C * τ₀ ^ (-(n : ℝ))) := by
        apply ENNReal.ofReal_le_ofReal
        exact mul_le_mul_of_nonneg_right hCfreeC (by positivity)
      have hbound := hbase.mono (fun _ _ => le_rfl) hconst
      simpa [pathDominatingKernel] using hbound
  | cons γ v ih =>
      intro hchain τ₀ hτ₀ hτ₀le
      rw [List.isChain_cons_cons] at hchain
      rcases hchain with ⟨hne, hrest⟩
      let I : TimeKernel (FusedConfiguration β) (FusedConfiguration γ) :=
        freeTimeKernel (collisionEmbedding β) (collisionEmbedding γ)
      let J : TimeKernel (FusedConfiguration γ) (FusedConfiguration γ) :=
        collisionTimeKernel γ θ
      let T : TimeKernel (FusedConfiguration γ) (Configuration n) :=
        pathTimeKernel θ v (collisionEmbedding γ) id
      let Q : TimeKernel (FusedConfiguration γ) (Configuration n) :=
        timeKernelComp volume (causalKernel J) T
      let Tail : FusedConfiguration γ → Configuration n → ℝ≥0∞ :=
        pathDominatingKernel θ rate v (collisionEmbedding γ) (τ₀ / 4)
      let Inner : FusedConfiguration γ → Configuration n → ℝ≥0∞ := fun z y =>
        spatialKernelComp volume (supTimeKernel rate (τ₀ / 4) J)
          (laplaceTimeKernel rate T) z y +
        spatialKernelComp volume (laplaceTimeKernel rate J) Tail z y
      let factor : ℝ := pathLaplaceFactor A rate
      let targetFactor : ℝ := c / (Real.log rate - A)
      let tauPow : ℝ := τ₀ ^ (-(n : ℝ))
      let d : ℝ≥0∞ := ENNReal.ofReal factor
      have hfactorPos : 0 < factor := by exact hδpos
      have htargetFactorPos : 0 < targetFactor := htargetPos
      have hfactorle : factor ≤ targetFactor := hδleTarget
      have hfactorpow (k : ℕ) :
          factor ^ k ≤ targetFactor ^ k := by
        exact pow_le_pow_left₀ hfactorPos.le hfactorle k
      have hfactorstep (k : ℕ) :
          factor ^ (k + 1) ≤ targetFactor ^ k := by
        simpa [factor, targetFactor] using pathFactor_step_pow_le hδpos.le hδleOne hδleTarget k
      have hfactorone : factor ≤ 1 := by simpa [factor] using hδleOne
      have hDpow (k : ℕ) : d ^ k = ENNReal.ofReal (factor ^ k) := by
        exact (ENNReal.ofReal_pow hfactorPos.le k).symm
      have hI : Measurable I :=
        measurable_freeTimeKernel (measurable_collisionEmbedding β)
          (measurable_collisionEmbedding γ)
      have hJ : Measurable J := measurable_collisionTimeKernel γ θ
      have hT : Measurable T :=
        measurable_pathTimeKernel θ v (measurable_collisionEmbedding γ) measurable_id
      have hSupI : Measurable (Function.uncurry
          (supTimeKernel rate (τ₀ / 2) I)) :=
        measurable_supTimeKernel (K := I) hI
          (fun (x : FusedConfiguration β) (y : FusedConfiguration γ) => by
            simpa only [I] using
              continuousOn_freeTimeKernel_time
                (eX := collisionEmbedding β) (eY := collisionEmbedding γ) x y)
          rate (by positivity)
      have hSupJ : Measurable (Function.uncurry
          (supTimeKernel rate (τ₀ / 4) J)) :=
        measurable_supTimeKernel (K := J) hJ
          (fun x y => by
            simpa only [J] using continuousOn_collisionTimeKernel_time γ θ x y)
          rate (by positivity)
      have hTail : Measurable (Function.uncurry Tail) :=
        measurable_pathDominatingKernel θ rate v
          (measurable_collisionEmbedding γ) (by positivity)
      have hPathLapRaw := formBound_laplace_pathTimeKernel_coarse A θ rate hθ
        hExp hrateOne γ v hrest
      have hPathLap : FormBound volume volume (laplaceTimeKernel rate T)
          (ENNReal.ofReal (factor ^ v.length)) := by
        simpa [T, factor] using hPathLapRaw
      have hθlog : θ < Real.log rate := by linarith
      have hLapCollisionRaw := formBound_laplace_collision γ
        (rate := rate) (by linarith) hθlog
      have hLapCollisionLe := laplaceCollision_le_pathLaplaceFactor hθ hExp
      have hLapCollision : FormBound volume volume (laplaceTimeKernel rate J) d := by
        have h := hLapCollisionRaw.mono (fun _ _ => le_rfl) hLapCollisionLe
        simpa [J, d, factor] using h
      have hSupIForm : FormBound volume volume
          (supTimeKernel rate (τ₀ / 2) I)
          (ENNReal.ofReal (Cfree * (τ₀ / 2) ^ (-(n : ℝ)))) :=
        (hFree rate hrateOne (τ₀ / 2) (by positivity) (by linarith)).2.2 β γ
      have hSupJForm : FormBound volume volume
          (supTimeKernel rate (τ₀ / 4) J)
          (ENNReal.ofReal (Ccollision * (τ₀ / 4) ^ (-(n : ℝ)))) :=
        hCollision θ hθ rate (le_trans (le_max_left _ _) hrate)
          (τ₀ / 4) (by positivity) (by linarith) γ
      have hLapIForm : FormBound volume volume (laplaceTimeKernel rate I)
          integratedPotentialRowConstant :=
        formBound_laplace_swapping β γ hne (by linarith)
      have hTailForm := ih γ hrest (τ₀ / 4) (by positivity) (by linarith)
      have hTcausal : causalKernel T = T :=
        pathTimeKernel_causal θ v (collisionEmbedding γ) id
      have hRaw := splitPathFormBound rate τ₀ hI hJ hT hTail hTcausal hSupI hSupJ
        hSupIForm hLapIForm hSupJForm hLapCollision hPathLap hTailForm
      have hcoeff : P * q * (4 : ℝ) ^ n ≤ c / 3 := by
        apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 3)).2
        calc
          P * q * (4 : ℝ) ^ n * 3 ≤ M * q * (4 : ℝ) ^ n * 3 := by gcongr
          _ = 3 * M * q * (4 : ℝ) ^ n := by ring
          _ ≤ c := hcTail
      have hfactor : factor = q / (Real.log rate - A) := by
        simp only [factor, pathLaplaceFactor, q, M, P, div_eq_mul_inv, mul_assoc]
      obtain ⟨hs, hr⟩ := splitPathTailFactor_le hPnonneg hPM hMpos hgap
        (by rw [← hfactor]; exact hδsmall) hcoeff
      rw [← hfactor] at hs hr
      have hconstant := splitPathConstants_le (n := n) (k := v.length) hτ₀ hCfree.le hCcollision.le
          hCpos.le
        hPnonneg hfactorPos.le hfactorle hfactorone hCsPart
        ((by gcongr : P * Ccollision * (4 : ℝ) ^ n ≤
          M * Ccollision * (4 : ℝ) ^ n).trans hCcPart) hs hr
      rw [← hPENN] at hconstant
      have hTotal := hRaw.mono (fun _ _ => le_rfl) hconstant
      simpa [pathDominatingKernel, I, J, T, Q, Tail, factor,
        targetFactor, tauPow] using hTotal

/-! The form bound on the full configuration space includes the initial incoming block and the
remaining path on the fused collision space. -/
/-- For bounded interaction parameters and large Laplace rates, path-dominating kernels obey
geometric form bounds. -/
theorem exists_formBound_pathDominatingKernel (n : ℕ) (A : ℝ) :
    ∃ C c rate₀ : ℝ, 0 < C ∧ 0 < c ∧ Real.exp (A + 1) ≤ rate₀ ∧
      ∀ θ : ℝ, θ ≤ A → ∀ rate : ℝ, rate₀ ≤ rate →
        ∀ w : List (CollisionPair n), w ≠ [] → w.IsChain (· ≠ ·) →
          ∀ τ₀ : ℝ, 0 < τ₀ → τ₀ ≤ 1 →
            FormBound volume volume (pathDominatingKernel θ rate w id τ₀)
              (ENNReal.ofReal (C * τ₀ ^ (-(n : ℝ)) *
                (c / (Real.log rate - A)) ^ (w.length - 1))) := by
  obtain ⟨Ctail, ctail, rateTail, hCtail, hctail, hRateTailExp, hFused⟩ :=
    exists_formBound_fusedPathDominatingKernel n A
  obtain ⟨Cfree, hCfree, hFree⟩ := exists_formBound_sup_free n
  obtain ⟨Ccollision, rateCollision, hCcollision, hCollision⟩ :=
    exists_formBound_sup_collision n A
  let P : ℝ := integratedPotentialRowConstant.toReal
  let M : ℝ := max P 1
  let q : ℝ := M * (4 * Real.pi)
  let K : ℝ := 3 * M * q * (4 : ℝ) ^ n
  let C : ℝ := Ctail + 3 *
    (Cfree * (2 : ℝ) ^ n + Ccollision * (4 : ℝ) ^ n + 1)
  let c : ℝ := ctail + 3 * q * (4 : ℝ) ^ n + 1
  let rate₀ : ℝ := max (max rateTail rateCollision)
    (max 1 (Real.exp (A + K + 1)))
  have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hMone : 1 ≤ M := le_max_right _ _
  have hqpos : 0 < q := by dsimp [q]; positivity
  have hKpos : 0 < K := by dsimp [K]; positivity
  have hCpos : 0 < C := by dsimp [C]; positivity
  have hcpos : 0 < c := by dsimp [c]; positivity
  have hRateTail : rateTail ≤ rate₀ := by
    dsimp [rate₀]
    exact le_trans (le_max_left _ _) (le_max_left _ _)
  have hRateCollision : rateCollision ≤ rate₀ := by
    dsimp [rate₀]
    exact le_trans (le_max_right _ _) (le_max_left _ _)
  have hRateOne : 1 ≤ rate₀ := by
    dsimp [rate₀]
    exact le_trans (le_max_left _ _) (le_max_right _ _)
  have hRateStrong : Real.exp (A + K + 1) ≤ rate₀ := by
    dsimp [rate₀]
    exact le_trans (le_max_right _ _) (le_max_right _ _)
  have hRate₀exp : Real.exp (A + 1) ≤ rate₀ :=
    le_trans hRateTailExp hRateTail
  have hCsPart : Cfree * (2 : ℝ) ^ n ≤ C / 3 := by
    have hnonneg : 0 ≤ Ccollision * (4 : ℝ) ^ n := by positivity
    linarith
  have hCcPart : Ccollision * (4 : ℝ) ^ n ≤ C / 3 := by
    have hnonneg : 0 ≤ Cfree * (2 : ℝ) ^ n := by positivity
    linarith
  have hCtailLe : Ctail ≤ C := by
    dsimp [C]
    exact le_add_of_nonneg_right (by positivity)
  have hcTailMass : 3 * q * (4 : ℝ) ^ n ≤ c := by
    dsimp [c]
    have hExtra : 0 ≤ ctail + 1 := by positivity
    linarith
  have hqleC : q ≤ c := by
    have hpow4 : 1 ≤ (4 : ℝ) ^ n := one_le_pow₀ (by norm_num)
    have hnonneg : 0 ≤ ctail := hctail.le
    dsimp [c]
    have hqterm : q ≤ 3 * q * (4 : ℝ) ^ n := by
      calc
        q = q * 1 := (mul_one _).symm
        _ ≤ q * (3 * (4 : ℝ) ^ n) :=
          mul_le_mul_of_nonneg_left
            (one_le_mul_of_one_le_of_one_le (by norm_num : (1 : ℝ) ≤ 3) hpow4) hqpos.le
        _ = _ := by ring
    have hExtra : 0 ≤ ctail + 1 := by positivity
    exact le_trans hqterm (by linarith)
  refine ⟨C, c, rate₀, hCpos, hcpos, hRate₀exp, ?_⟩
  intro θ hθ rate hrate w hwne hwchain τ₀ hτ₀ hτ₀le
  have hrateTail : rateTail ≤ rate := le_trans hRateTail hrate
  have hrateCollision : rateCollision ≤ rate := le_trans hRateCollision hrate
  have hrateOne : 1 ≤ rate := le_trans hRateOne hrate
  have hRateExpStrong : Real.exp (A + K + 1) ≤ rate := le_trans hRateStrong hrate
  have hExp : Real.exp (A + 1) ≤ rate :=
    le_trans hRate₀exp hrate
  have hlogStrong : A + K + 1 ≤ Real.log rate := by
    calc
      A + K + 1 = Real.log (Real.exp (A + K + 1)) := (Real.log_exp _).symm
      _ ≤ Real.log rate := Real.log_le_log (Real.exp_pos _) hRateExpStrong
  have hlog : A + 1 ≤ Real.log rate := by
    calc
      A + 1 = Real.log (Real.exp (A + 1)) := (Real.log_exp _).symm
      _ ≤ Real.log rate := Real.log_le_log (Real.exp_pos _) hExp
  have hgap : 0 < Real.log rate - A := by linarith
  have hgapStrong : K + 1 ≤ Real.log rate - A := by linarith
  have hfactorPos : 0 < pathLaplaceFactor A rate := pathLaplaceFactor_pos hExp
  obtain ⟨hδsmall, hδleOne⟩ := pathLaplaceFactor_small n hMone hgap hgapStrong
    (rfl : K = 3 * M * q * (4 : ℝ) ^ n) (by
      simp [pathLaplaceFactor, q, M, P]
      ring)
  have hδleTarget : pathLaplaceFactor A rate ≤ c / (Real.log rate - A) := by
    change q * (Real.log rate - A)⁻¹ ≤ c * (Real.log rate - A)⁻¹
    exact mul_le_mul_of_nonneg_right hqleC (inv_nonneg.mpr hgap.le)
  cases w with
  | nil => simp at hwne
  | cons α v =>
      let I : TimeKernel (Configuration n) (FusedConfiguration α) :=
        freeTimeKernel id (collisionEmbedding α)
      let J : TimeKernel (FusedConfiguration α) (FusedConfiguration α) :=
        collisionTimeKernel α θ
      let T : TimeKernel (FusedConfiguration α) (Configuration n) :=
        pathTimeKernel θ v (collisionEmbedding α) id
      let Q : TimeKernel (FusedConfiguration α) (Configuration n) :=
        timeKernelComp volume (causalKernel J) T
      let Tail : FusedConfiguration α → Configuration n → ℝ≥0∞ :=
        pathDominatingKernel θ rate v (collisionEmbedding α) (τ₀ / 4)
      let factor : ℝ := pathLaplaceFactor A rate
      let targetFactor : ℝ := c / (Real.log rate - A)
      let tauPow : ℝ := τ₀ ^ (-(n : ℝ))
      let d : ℝ≥0∞ := ENNReal.ofReal factor
      have hfactorle : factor ≤ targetFactor := hδleTarget
      have hI : Measurable I :=
        measurable_freeTimeKernel measurable_id (measurable_collisionEmbedding α)
      have hJ : Measurable J := measurable_collisionTimeKernel α θ
      have hT : Measurable T :=
        measurable_pathTimeKernel θ v (measurable_collisionEmbedding α) measurable_id
      have hSupI : Measurable (Function.uncurry
          (supTimeKernel rate (τ₀ / 2) I)) :=
        measurable_supTimeKernel (K := I) hI
          (fun (x : Configuration n) (y : FusedConfiguration α) => by
            simpa only [I] using
              continuousOn_freeTimeKernel_time
                (eX := id) (eY := collisionEmbedding α) x y)
          rate (by positivity)
      have hSupJ : Measurable (Function.uncurry
          (supTimeKernel rate (τ₀ / 4) J)) :=
        measurable_supTimeKernel (K := J) hJ
          (fun x y => by
            simpa only [J] using continuousOn_collisionTimeKernel_time α θ x y)
          rate (by positivity)
      have hTail : Measurable (Function.uncurry Tail) :=
        measurable_pathDominatingKernel θ rate v
          (measurable_collisionEmbedding α) (by positivity)
      have hPathLapRaw := formBound_laplace_pathTimeKernel_coarse A θ rate hθ
        hExp hrateOne α v hwchain
      have hPathLap : FormBound volume volume (laplaceTimeKernel rate T)
          (ENNReal.ofReal (factor ^ v.length)) := by
        simpa [T, factor] using hPathLapRaw
      have hθlog : θ < Real.log rate := by linarith
      have hLapJRaw := formBound_laplace_collision α
        (rate := rate) (by linarith) hθlog
      have hLapJLe := laplaceCollision_le_pathLaplaceFactor hθ hExp
      have hLapJForm : FormBound volume volume (laplaceTimeKernel rate J) d := by
        have h := hLapJRaw.mono (fun _ _ => le_rfl) hLapJLe
        simpa [J, d, factor] using h
      have hLapIRaw := formBound_laplace_incoming (rate := rate) α (by linarith)
      have hsqrt : 1 ≤ Real.sqrt rate := by
        simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hrateOne
      have hinvsqrt : (Real.sqrt rate)⁻¹ ≤ 1 :=
        (inv_le_one₀ (Real.sqrt_pos.2 (lt_of_lt_of_le zero_lt_one hrateOne))).2 hsqrt
      have hLapIConst : ENNReal.ofReal ((Real.sqrt rate)⁻¹) ≤ 1 := by
        rw [ENNReal.ofReal_le_one]
        exact hinvsqrt
      have hLapIForm : FormBound volume volume (laplaceTimeKernel rate I) 1 :=
        hLapIRaw.mono (fun _ _ => le_rfl) hLapIConst
      have hSupIForm : FormBound volume volume
          (supTimeKernel rate (τ₀ / 2) I)
          (ENNReal.ofReal (Cfree * (τ₀ / 2) ^ (-(n : ℝ)))) :=
        (hFree rate hrateOne (τ₀ / 2) (by positivity) (by linarith)).1 α
      have hSupJForm : FormBound volume volume
          (supTimeKernel rate (τ₀ / 4) J)
          (ENNReal.ofReal (Ccollision * (τ₀ / 4) ^ (-(n : ℝ)))) :=
        hCollision θ hθ rate hrateCollision (τ₀ / 4)
          (by positivity) (by linarith) α
      have hTailRaw := hFused θ hθ rate hrateTail α v hwchain
        (τ₀ / 4) (by positivity) (by linarith)
      have hcTailLe : ctail ≤ c := by
        have hExtra : 0 ≤ 3 * q * (4 : ℝ) ^ n := by positivity
        dsimp only [c]
        linarith only [hExtra]
      have hTailConst : ENNReal.ofReal
          (Ctail * (τ₀ / 4) ^ (-(n : ℝ)) * (ctail / (Real.log rate - A)) ^ (v.length - 1)) ≤
          ENNReal.ofReal (C * (τ₀ / 4) ^ (-(n : ℝ)) * targetFactor ^ (v.length - 1)) :=
        ENNReal.ofReal_le_ofReal (mul_le_mul
          (mul_le_mul_of_nonneg_right hCtailLe (by positivity))
          (pow_le_pow_left₀ (div_nonneg hctail.le hgap.le)
            (div_le_div_of_nonneg_right hcTailLe hgap.le) _)
          (by positivity) (by positivity))
      have hTailForm : FormBound volume volume Tail
          (ENNReal.ofReal (C * (τ₀ / 4) ^ (-(n : ℝ)) *
            targetFactor ^ (v.length - 1))) := by
        exact hTailRaw.mono (fun _ _ => le_rfl) hTailConst
      have hTcausal : causalKernel T = T :=
        pathTimeKernel_causal θ v (collisionEmbedding α) id
      have hRaw := splitPathFormBound rate τ₀ hI hJ hT hTail hTcausal hSupI hSupJ
        hSupIForm hLapIForm hSupJForm hLapJForm hPathLap hTailForm
      have hcoeff : (1 : ℝ) * q * 4 ^ n ≤ c / 3 := by
        simp only [one_mul]
        apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 3)).2
        convert hcTailMass using 1
        ring
      have hfactor : factor = q / (Real.log rate - A) := by
        simp only [factor, pathLaplaceFactor, q, M, P, div_eq_mul_inv, mul_assoc]
      obtain ⟨hs, hr⟩ := splitPathTailFactor_le zero_le_one hMone hMpos hgap
        (by rw [← hfactor]; exact hδsmall) hcoeff
      rw [← hfactor, one_mul] at hs hr
      have hconstant := splitPathConstants_le (n := n) (k := v.length) hτ₀ hCfree.le hCcollision.le
          hCpos.le
        zero_le_one hfactorPos.le hfactorle hδleOne hCsPart
        (by simpa only [one_mul] using hCcPart)
        (by simpa only [one_mul] using hs) (by simpa only [one_mul] using hr)
      rw [ENNReal.ofReal_one] at hconstant
      have hTotal := hRaw.mono (fun _ _ => le_rfl) hconstant
      simpa [pathDominatingKernel, I, J, T, Q, Tail, factor, targetFactor, tauPow,
        List.length_cons, Nat.add_sub_cancel] using hTotal

end Critical2DKPZ.DeltaBose
