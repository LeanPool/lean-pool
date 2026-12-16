/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.ApTight.Penalty
public import LeanPool.FPPFluctuations.Lattice.Planar.Defs
import LeanPool.FPPFluctuations.Lattice.Planar.Monge
import LeanPool.FPPFluctuations.Lattice.Planar.StripCrossing
import LeanPool.FPPFluctuations.Lattice.Strip.PassageTime
import LeanPool.FPPFluctuations.Lattice.ApGeom.AngleChart
import Mathlib.Analysis.Convex.Function
import Mathlib.Tactic.Linarith

/-! The finite-strip penalty infimum is Monge in its two centers. -/

public section

namespace FPPLattice

open CurvatureVariance Set
open scoped ENNReal

/-- The two endpoint centers in Euclidean coordinates. -/
@[expose] def apertureBalanceCenter (a b : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (fun i => if i = 0 then a else b)

theorem aperture_balance_center_zero (a b : ℝ) : apertureBalanceCenter a b 0 = a := rfl
theorem aperture_balance_center_one (a b : ℝ) : apertureBalanceCenter a b 1 = b := rfl

theorem aperture_balance_center_continuous : Continuous fun p : ℝ × ℝ =>
    apertureBalanceCenter p.1 p.2 := by
  apply (PiLp.continuous_toLp 2 _).comp
  exact continuous_pi fun i => by
    by_cases hi : i = 0
    · simpa only [ite_eq_left hi] using (continuous_fst : Continuous (Prod.fst : ℝ × ℝ → ℝ))
    · simpa only [ite_eq_right hi] using (continuous_snd : Continuous (Prod.snd : ℝ × ℝ → ℝ))

private theorem aperture_balance_penalty_convex {M : ℝ} (hM : 0 ≤ M) (lam : ℝ) :
    ConvexOn ℝ univ (aperturePenalty M lam) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb hab
  have he : pt2 lam (a • x + b • y) = a • pt2 lam x + b • pt2 lam y := by
    apply WithLp.ofLp_injective
    apply Prod.ext
    · change lam = a * lam + b * lam
      rw [← add_mul, hab, one_mul]
    · apply PiLp.ext
      intro i
      rfl
  simp only [aperturePenalty, ← apGeom_pt2_norm, he]
  calc
    _ ≤ M * (‖a • pt2 lam x‖ + ‖b • pt2 lam y‖) :=
      mul_le_mul_of_nonneg_left (norm_add_le _ _) hM
    _ = _ := by
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ha,
        abs_of_nonneg hb]
      simp only [smul_eq_mul]
      ring

private theorem aperture_balance_kernel_monge (c : ApertureChart) (μ : PtNorm 1)
    {N : ℤ} (hN : 2 ≤ N) (ω : Config 1) :
    IsMonge (fun i j => (c.stripKernel μ N ω i j).toReal) := by
  intro i₁ i₂ j₁ j₂ hi hj
  let T (i j : ℤ) := stripTime 0 N ω (vtx 0 i) (vtx N j)
  have hf (i j : ℤ) : T i j ≠ ∞ := by
    apply ne_of_lt
    apply stripTime_lt_top (show (0 : ℤ) + 2 ≤ N by omega)
    · exact ⟨le_rfl, show 0 ≤ N by omega⟩
    · exact ⟨show 0 ≤ N by omega, le_rfl⟩
  have h := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hf i₁ j₂, hf i₂ j₁⟩)
    (stripTime_add_stripTime_le_of_lt 0 N ω hi hj)
  change (T i₁ j₁ + T i₂ j₂).toReal ≤ (T i₁ j₂ + T i₂ j₁).toReal at h
  rw [ENNReal.toReal_add (hf i₁ j₁) (hf i₂ j₂),
    ENNReal.toReal_add (hf i₁ j₂) (hf i₂ j₁)] at h
  let B (i j : ℤ) := c.linear μ (c.secant μ) (vtx 0 i) (vtx N j)
  have hB : B i₁ j₁ + B i₂ j₂ = B i₁ j₂ + B i₂ j₁ := by
    dsimp [B, ApertureChart.linear]
    ring
  simp only [c.stripKernel_eq_coe_reduced μ hN, EReal.toReal_coe, ApertureChart.reduced]
  change ((T i₁ j₁).toReal - B i₁ j₁) / c.Q + ((T i₂ j₂).toReal - B i₂ j₂) / c.Q ≤
    ((T i₁ j₂).toReal - B i₁ j₂) / c.Q + ((T i₂ j₁).toReal - B i₂ j₁) / c.Q
  rw [← add_div, ← add_div]
  exact div_le_div_of_nonneg_right (by linarith only [h, hB]) c.Q_pos.le

private theorem aperture_balance_exists_min_int (f : ℤ → ℝ) (s d t B : ℝ)
    (hs : 0 < s) (hd : 0 < d) (hbound : ∀ i : ℤ, s * |((i : ℝ) - t) / d| - B ≤ f i) :
    ∃ i : ℤ, ∀ k : ℤ, f i ≤ f k := by
  let A : Set ℤ := {i | f i ≤ f 0}
  let R := (f 0 + B) / s * d
  have hA : A.Finite := by
    refine (Set.finite_Icc ⌊t - R⌋ ⌈t + R⌉).subset ?_
    intro i hi
    have hu : f i ≤ f 0 := hi
    have hb := hbound i
    have hiR : |(i : ℝ) - t| ≤ R := by
      rw [abs_div, abs_of_pos hd] at hb
      exact (div_le_iff₀ hd).mp ((le_div_iff₀' hs).mpr (by linarith only [hu, hb]))
    obtain ⟨hl, hr⟩ := abs_le.mp hiR
    have hlo : t - R ≤ (i : ℝ) := by linarith only [hl]
    have hhi : (i : ℝ) ≤ t + R := by linarith only [hr]
    exact ⟨Int.cast_le.mp ((Int.floor_le _).trans hlo),
      Int.cast_le.mp (hhi.trans (Int.le_ceil _))⟩
  obtain ⟨i, hi, hmin⟩ := Set.exists_min_image A f hA ⟨0, show f 0 ≤ f 0 from le_rfl⟩
  refine ⟨i, fun k => ?_⟩
  by_cases hk : k ∈ A
  · exact hmin k hk
  · exact (show f i ≤ f 0 from hi).trans (le_of_not_ge hk)

theorem aperture_balance_penalized_monge (c : ApertureChart) (μ : PtNorm 1)
    {N : ℤ} (hN : 2 ≤ N) {g M : ℝ} (hg : 0 ≤ g) (hM : 1 ≤ M)
    (lam : ℝ) (ω : Config 1) (hω : c.kernelDeficit μ N g ω < ⊤)
    (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (hf : ∀ z, c.penalized μ N M lam ω z = (f z : EReal)) :
    IsMonge (fun a b => f (apertureBalanceCenter a b)) := by
  let P (a : ℝ) (i : ℤ) := aperturePenalty M lam ((c.coords μ (vtx 0 i)).2 - a)
  let R (b : ℝ) (j : ℤ) := aperturePenalty M lam ((c.coords μ (vtx N j)).2 - b)
  let K (i j : ℤ) := (c.stripKernel μ N ω i j).toReal
  let u (a b : ℝ) := f (apertureBalanceCenter a b)
  have hp := isMonge_comp_sub (aperture_balance_penalty_convex (zero_le_one.trans hM) lam)
  have hcoord (k : ℤ) : StrictMono fun i => (c.coords μ (vtx k i)).2 := by
    intro i j hij
    simp only [aperture_face_coord]
    exact (div_lt_div_iff_of_pos_right (c.width_pos μ)).2
      (sub_lt_sub_right (Int.cast_lt.mpr hij) _)
  have hP : IsMonge P := fun a b i j hab hij => hp a b _ _ hab (hcoord 0 hij)
  have hR : IsMonge R := fun a b i j hab hij => hp a b _ _ hab (hcoord N hij)
  have hK : IsMonge K := aperture_balance_kernel_monge c μ hN ω
  have he (a b : ℝ) (i j : ℤ) :
      c.penaltyPair μ N M lam ω (apertureBalanceCenter a b) i j =
        ((K i j + (P a i + R b j) : ℝ) : EReal) := by
    rw [c.penaltyPair_eq_coe μ hN, aperture_balance_center_zero, aperture_balance_center_one]
  have hle (a b : ℝ) (i j : ℤ) : u a b ≤ K i j + (P a i + R b j) := by
    have h := c.penalized_le_penaltyPair μ N M lam ω (apertureBalanceCenter a b) i j
    rw [hf, he, EReal.coe_le_coe_iff] at h
    exact h
  let D := (c.kernelDeficit μ N g ω).toReal
  have hD : 0 ≤ D := EReal.toReal_nonneg (c.kernelDeficit_nonneg μ N g ω)
  have hde : (D : EReal) = c.kernelDeficit μ N g ω :=
    EReal.coe_toReal hω.ne
      (EReal.bot_lt_zero.trans_le (c.kernelDeficit_nonneg μ N g ω)).ne'
  -- For a fixed terminal height, minimizing over starting heights is coercive.
  have hpartial (a : ℝ) (j : ℤ) : ∃ i : ℤ, ∀ k : ℤ,
      P a i + K i j ≤ P a k + K k j := by
    let Y := (c.coords μ (vtx N j)).2
    let B := D + M * |a| + R 0 j
    apply aperture_balance_exists_min_int _ (M - 1 / 4) (c.width μ) 0 B
      (by linarith only [hM]) (c.width_pos μ)
    intro i
    have h := c.real_penaltyPair_lower μ hN hg hD (zero_le_one.trans hM) lam hde.ge
      (apertureBalanceCenter a 0) i j
    rw [he, EReal.toReal_coe, aperture_balance_center_zero, aperture_balance_center_one,
      abs_zero, add_zero, aperture_face_coord, Int.cast_zero, mul_zero] at h
    have hY : 0 ≤ (M - 1 / 4) * |Y| :=
      mul_nonneg (by linarith only [hM]) (abs_nonneg _)
    change (M - 1 / 4) * (|((i : ℝ) - 0) / c.width μ| + |Y|) -
      (D + M * |a|) ≤ K i j + (P a i + R 0 j) at h
    dsimp only [B]
    rw [mul_add] at h
    linarith only [h, hY]
  let L (a : ℝ) (j : ℤ) := sInf (Set.range fun i : ℤ => P a i + K i j)
  have hLmin (a : ℝ) (j : ℤ) : ∃ i : ℤ, L a j = P a i + K i j ∧
      ∀ k : ℤ, L a j ≤ P a k + K k j := by
    obtain ⟨i, hi⟩ := hpartial a j
    have hleast : IsLeast (Set.range fun k : ℤ => P a k + K k j) (P a i + K i j) :=
      ⟨mem_range_self i, by rintro _ ⟨k, rfl⟩; exact hi k⟩
    have hEq : L a j = P a i + K i j := hleast.csInf_eq
    exact ⟨i, hEq, by simpa only [hEq] using hi⟩
  have hL : IsMonge L := by
    refine isMonge_of_isMinPlus hP hK (fun a i j => ?_) (fun a j => ?_)
    · obtain ⟨_, _, hmin⟩ := hLmin a j
      exact hmin i
    · obtain ⟨i, hi, _⟩ := hLmin a j
      exact ⟨i, hi⟩
  -- The second minimization is attained by the terminal height of a joint optimizer.
  have hu (a b : ℝ) (j : ℤ) : u a b ≤ L a j + R b j := by
    obtain ⟨i, hi, _⟩ := hLmin a j
    rw [hi]
    simpa only [add_assoc, add_comm (P a i) (K i j)] using hle a b i j
  have hatt (a b : ℝ) : ∃ j : ℤ, u a b = L a j + R b j := by
    obtain ⟨i, j, _, hopt⟩ :=
      c.exists_penaltyPair_eq_penalized μ hN hg hD hM lam hde.ge (apertureBalanceCenter a b)
    rw [he, hf, EReal.coe_eq_coe_iff] at hopt
    obtain ⟨_, _, hmin⟩ := hLmin a j
    have hb := hmin i
    refine ⟨j, le_antisymm (hu a b j) ?_⟩
    change K i j + (P a i + R b j) = u a b at hopt
    linarith only [hb, hopt]
  have hRt : IsMonge (fun j b => R b j) := by
    intro i j a b hij hab
    simpa only [add_comm (R a j) (R b i)] using hR a b i j hab hij
  exact isMonge_of_isMinPlus hL hRt (fun a j b => hu a b j) hatt

end FPPLattice
