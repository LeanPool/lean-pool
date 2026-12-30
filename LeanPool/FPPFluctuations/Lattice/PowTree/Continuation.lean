/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPFluctuations.Lattice.PowTree.Defs
public import LeanPool.FPPFluctuations.Lattice.Strip.Fields
import LeanPool.FPPFluctuations.Lattice.PowTree.PinGeometry
import LeanPool.FPPFluctuations.Lattice.PowTree.Tangent
import LeanPool.FPPFluctuations.Lattice.PowTree.Strip
import LeanPool.FPPFluctuations.Lattice.Strip.PassageTime
import LeanPool.FPPFluctuations.Lattice.Classical.Passage
import LeanPool.FPPFluctuations.Lattice.ThmD
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Model
import Mathlib.MeasureTheory.Order.Lattice
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Percolation.BondCriticalProb

/-! Continuation to the nearest vertex to the doubled displacement, using reflection
and translation of the full strip field. -/

public section

namespace FPPLattice

open CurvatureVariance CurvatureVariance.Infra.FPP MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

private theorem powTree_vtx_neg (a b : ℤ) : -vtx a b = vtx (-a) (-b) := rfl
private theorem powTree_vtx_add (a b c d : ℤ) : vtx a b + vtx c d = vtx (a + c) (b + d) := rfl

theorem powTree_abs_near_from_upper
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hzero : F {0} < ENNReal.ofReal (bondCriticalProb 1))
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ)
    (n : ℕ) (hn : 2 ≤ n) (t w : ℝ) (hw : 3 ≤ w) (k : ℤ)
    (hd : DifferentiableAt ℝ (slopeCost μ) t)
    (B : ℝ)
    (hupper : ∀ i : ℤ, ∃ V : Config 1 → ℝ, Integrable V P ∧ (∀ᵐ ω ∂P, 0 ≤ V ω) ∧
        (∫ ω, V ω ∂P) ≤ B ∧
        (∀ᵐ ω ∂P, ∀ y : ℤ, |(y : ℝ) - i - n * t| ≤ w / 2 →
          (stripTime 0 n ω (vtx 0 i) (vtx n y)).toReal -
            powTangent μ t (point (vtx n y) - point (vtx 0 i)) ≤ V ω)) :
    ∃ V : Config 1 → ℝ, Integrable V P ∧ (∀ᵐ ω ∂P, 0 ≤ V ω) ∧
      (∫ ω, V ω ∂P) ≤ 3 * B ∧
      (∀ᵐ ω ∂P, ∀ y : ℤ, |(y : ℝ) - k - n * t| ≤ w / 3 →
        |(stripTime 0 n ω (vtx 0 k) (vtx n y)).toReal -
          powTangent μ t (point (vtx n y) - point (vtx 0 k))| ≤ V ω) := by
  classical
  let c : ℤ := round (k + 2 * (n : ℝ) * t)
  let r : ℝ := k + (n : ℝ) * t
  let I := Finset.Icc ⌈r - w / 3⌉ ⌊r + w / 3⌋
  have hI (y : ℤ) : y ∈ I ↔ |(y : ℝ) - k - n * t| ≤ w / 3 := by
    dsimp only [I]
    rw [Finset.mem_Icc, Int.ceil_le, Int.le_floor, abs_le]
    dsimp [r]
    constructor <;> intro ⟨h₁, h₂⟩ <;> constructor <;> linarith only [h₁, h₂]
  have hclose : round r ∈ I := by
    apply (hI _).mpr
    have hh := abs_sub_round r
    rw [abs_sub_comm] at hh
    dsimp [r] at hh
    have he : |((round r : ℤ) : ℝ) - k - n * t| = |((round r : ℤ) : ℝ) - (k + n * t)| := by
      rw [sub_sub]
    rw [he]
    exact hh.trans (by linarith only [hw])
  have hIn : I.Nonempty := ⟨_, hclose⟩
  let x := vtx 0 k
  let z := vtx (2 * (n : ℤ)) c
  let X y ω := (stripTime 0 n ω x (vtx n y)).toReal -
    powTangent μ t (point (vtx n y) - point x)
  let Z ω := (passageTime ω x z : ℝ) - powTangent μ t (point z - point x)
  obtain ⟨V, hV, hV₀, hVmean, hVle⟩ := hupper k
  obtain ⟨U, hU, hU₀, hUmean, hUle⟩ := hupper (-c)
  let f y (D : Vertex 1 × Vertex 1 → ℝ≥0∞) := max 0
    ((D (vtx 0 (-c), vtx n (-y))).toReal -
      powTangent μ t (point z - point (vtx n y)))
  let G (D : Vertex 1 × Vertex 1 → ℝ≥0∞) := I.sup' hIn (fun y => f y D)
  have hG : Measurable G := by
    have hf (y : ℤ) : Measurable (f y) :=
      measurable_const.max ((measurable_pi_apply _).ennreal_toReal.sub_const _)
    have he : G = I.sup' hIn f := by
      funext D
      exact (Finset.sup'_apply _ _ _).symm
    rw [he]
    exact Finset.measurable_sup' hIn (fun y _ => hf y)
  let D₀ (ω : Config 1) (uv : Vertex 1 × Vertex 1) := stripTime 0 n ω uv.1 uv.2
  let D₁ (ω : Config 1) (uv : Vertex 1 × Vertex 1) :=
    stripTime (n : ℤ) (2 * (n : ℤ)) ω (-uv.1 + vtx (2 * n) 0) (-uv.2 + vtx (2 * n) 0)
  have hid₁ := identDistrib_stripTime_add F P hP (-(n : ℤ)) 0 (vtx (2 * n) 0)
  have hid₁ := hid₁.comp
    (show Measurable (fun D (uv : Vertex 1 × Vertex 1) => D (-uv.1, -uv.2)) from
      measurable_pi_iff.mpr fun _ => measurable_pi_apply _)
  have hid₂ := identDistrib_stripTime_neg F P hP 0 (n : ℤ)
  have he₁ : -(n : ℤ) + (2 * (n : ℤ)) = n := by omega
  have hid : IdentDistrib D₁ D₀ P P := by
    simpa only [D₁, D₀, Function.comp_def, show (vtx (2 * n) 0).1 = 2 * (n : ℤ) from rfl,
      he₁, zero_add, neg_zero] using hid₁.trans (by simpa only [Function.comp_def, neg_zero] using
        hid₂)
  let U₀ := G ∘ D₀
  let U₁ := G ∘ D₁
  have hUlaw : IdentDistrib U₀ U₁ P P := hid.symm.comp hG
  have hU₀₀ (ω : Config 1) : 0 ≤ U₀ ω := by
    change 0 ≤ I.sup' hIn _
    have h := Finset.le_sup' (fun y => f y (D₀ ω)) hclose
    exact (show 0 ≤ f (round r) (D₀ ω) from le_max_left ..).trans h
  have hU₀le : ∀ᵐ ω ∂P, U₀ ω ≤ U ω := by
    filter_upwards [hU₀, hUle] with ω h₀ hh
    change I.sup' hIn _ ≤ _
    apply Finset.sup'_le
    intro y hy
    have hwin := powTree_continuation_window hw k y ((hI _).mp hy)
    have hrefl : powTangent μ t (point (vtx n (-y)) - point (vtx 0 (-c))) =
        powTangent μ t (point z - point (vtx n y)) := by
      dsimp only [z]
      rw [powTree_point_vtx_sub, powTree_point_vtx_sub]
      push_cast
      congr 2 <;> ring
    change max 0 ((stripTime 0 n ω (vtx 0 (-c)) (vtx n (-y))).toReal -
      powTangent μ t (point z - point (vtx n y))) ≤ U ω
    rw [← hrefl]
    exact max_le h₀ (hh (-y) (by simpa only [Int.cast_neg] using hwin))
  have hU₀i : Integrable U₀ P := hU.mono' hUlaw.aestronglyMeasurable_fst (by
    filter_upwards [hU₀le] with ω hω
    rwa [Real.norm_of_nonneg (hU₀₀ ω)])
  have hU₁i := hUlaw.integrable_snd hU₀i
  have hU₁mean : (∫ ω, U₁ ω ∂P) ≤ B :=
    hUlaw.integral_eq.ge.trans ((integral_mono_ae hU₀i hU hU₀le).trans hUmean)
  have hcont (y : ℤ) (hy : y ∈ I) (ω : Config 1) :
      (stripTime (n : ℤ) (2 * (n : ℤ)) ω (vtx n y) z).toReal -
        powTangent μ t (point z - point (vtx n y)) ≤ U₁ ω := by
    have hh := Finset.le_sup' (fun y => f y (D₁ ω)) hy
    change max 0 ((stripTime (n : ℤ) (2 * (n : ℤ)) ω
        (-vtx 0 (-c) + vtx (2 * n) 0) (-vtx n (-y) + vtx (2 * n) 0)).toReal -
        powTangent μ t (point z - point (vtx n y))) ≤ _ at hh
    rw [powTree_vtx_neg, powTree_vtx_neg, powTree_vtx_add, powTree_vtx_add,
      neg_zero, neg_neg, neg_neg, add_zero, add_zero, zero_add,
      show -(n : ℤ) + 2 * (n : ℤ) = n by omega, stripTime_symm] at hh
    exact (le_max_right _ _).trans hh
  have hxz : x ≠ z := by
    intro h
    have hh := congrArg Prod.fst h
    change (0 : ℤ) = 2 * n at hh
    omega
  obtain ⟨_, _, hmean⟩ :=
    integral_passageTime_sub_timeConstant_bounds F ⟨hexp, hzero⟩
  have hZ₀ : 0 ≤ ∫ ω, Z ω ∂P := by
    have hh := (hmean P hP μ hμ x z hxz).1
    have hnorm : powTangent μ t (point z - point x) ≤ μ.val (point z - point x) := by
      dsimp only [z, x]
      rw [powTree_point_vtx_sub, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast, Int.cast_zero,
        sub_zero]
      have hN : 0 < (2 : ℝ) * n := by
        have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
        positivity
      rw [powTree_norm_pt2_of_pos μ hN, powTree_tangent_pt2]
      have h := mul_le_mul_of_nonneg_left (powTree_slope_support μ hd (((c : ℝ) - k) / (2 * n)))
        hN.le
      have hh' : (2 * (n : ℝ)) * (((c : ℝ) - k) / (2 * n) - t) =
          (c : ℝ) - k - t * (2 * n) := by field_simp
      rw [mul_add, mul_left_comm _ (deriv (slopeCost μ) t), hh'] at h
      exact h
    dsimp only [Z]
    rw [integral_sub (integrable_passageTime_of_exp F hexp P hP _ _) (integrable_const _)]
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
    exact sub_nonneg.mpr (hnorm.trans hh)
  have htriangle (y : ℤ) (hy : y ∈ I) (ω : Config 1) : Z ω ≤ X y ω + U₁ ω := by
    have hh := hcont y hy ω
    have htan : powTangent μ t (point z - point x) =
        powTangent μ t (point z - point (vtx n y)) +
          powTangent μ t (point (vtx n y) - point x) := by
      rw [← powTree_tangent_add, sub_add_sub_cancel]
    have hfin₁ := powTree_strip_finite hn 0 k y ω
    have hfin₂ := powTree_strip_finite hn n y c ω
    simp only [zero_add] at hfin₁
    rw [show (n : ℤ) + n = 2 * (n : ℤ) by omega] at hfin₂
    have h₁ := ENNReal.toReal_mono hfin₁ (passageTime_le_stripTime 0 n ω x (vtx n y))
    have h₂ := ENNReal.toReal_mono hfin₂ (passageTime_le_stripTime n (2 * n) ω (vtx n y) z)
    simp only [ENNReal.coe_toReal] at h₁ h₂
    have htri : (passageTime ω x z : ℝ) ≤
        (passageTime ω x (vtx n y) : ℝ) + (passageTime ω (vtx n y) z : ℝ) := by
      exact_mod_cast passageTime_triangle ω x (vtx n y) z
    dsimp only [Z, X]
    rw [htan]
    linarith only [htri, h₁, h₂, hh]
  obtain ⟨E, hE, hE₀, hEmean, hEle⟩ :=
    powTree_two_sided_of_continuation P (↑I : Set ℤ)
      (by simpa only [Finset.coe_nonempty] using hIn) X V U₁ Z hV hU₁i
      ((integrable_passageTime_of_exp F hexp P hP _ _).sub (integrable_const _)) hZ₀ hV₀
      (by
        filter_upwards [hVle] with ω hω
        intro y hy
        exact hω y (((hI y).mp hy).trans (by linarith only [hw])))
      (ae_of_all _ fun ω y hy => htriangle y hy ω)
  refine ⟨E, hE, hE₀, hEmean.trans (by linarith only [hVmean, hU₁mean]), ?_⟩
  filter_upwards [hEle] with ω hω
  exact fun y hy => hω y ((hI y).mpr hy)

end FPPLattice
