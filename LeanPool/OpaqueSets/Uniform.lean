/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/

/-
Modified from vltanh/lean4-opaque-sets for Lean Pool.
-/

module

public import LeanPool.OpaqueSets.Geometry

/-!
# Compactness and shape dependence of the planar deficit

The support of a body containing the unit ball is at least one in each unit
direction. Hausdorff perturbations bound support perturbations in each such
direction. This file proves continuity of a nonnegative homogeneous monotone
functional from precisely these two inequalities. Taking a difference and
applying the extreme value theorem then gives uniformity of a pointwise
strict gap. The compactness of the normalized body class and pointwise strictness
are hypotheses. The last theorem gives the width/diameter estimate from the
two John-axis inequalities and the affine transfer of the deficit.
-/

@[expose] public section

namespace OpaqueSets

open Set
open scoped InnerProductSpace

/-- The body given by Euclidean support half-spaces for a profile on unit
normals. Its dilates have the corresponding scaled supporting inequalities. -/
noncomputable def supportBody {d : ℕ} (h : {u : Space d // ‖u‖ = 1} → ℝ) : Set (Space d) :=
  {p | ∀ u, ⟪p, u.val⟫_ℝ ≤ h u}

/-- A comparison of support profiles gives a genuine inclusion between two
homothetic bodies in Euclidean space. -/
theorem dilatedSupportBody_subset {d : ℕ}
    {h k : {u : Space d // ‖u‖ = 1} → ℝ} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b)
    (hle : ∀ u, a * h u ≤ b * k u) :
    (fun p => a • p) '' supportBody h ⊆ (fun p => b • p) '' supportBody k := by
  rintro _ ⟨x, hx, rfl⟩
  refine ⟨(a / b) • x, ?_, ?_⟩
  · intro u
    rw [real_inner_smul_left]
    calc
      (a / b) * ⟪x, u.val⟫_ℝ ≤ (a / b) * h u :=
        mul_le_mul_of_nonneg_left (hx u) (div_nonneg ha hb.le)
      _ = (a * h u) / b := by ring
      _ ≤ k u := (div_le_iff₀ hb).2 (by simpa only [mul_comm (k u) b] using hle u)
  · change b • ((a / b) • x) = a • x
    rw [smul_smul, show b * (a / b) = a by field_simp [hb.ne']]

/-- Restricting the target enlarges its class of opaque barriers in every
dimension. This remains valid even when an infimum is infinite. -/
theorem barrierInf_mono {d : ℕ} {K L : Set (Space d)} (h : K ⊆ L) :
    barrierInf K ≤ barrierInf L := by
  apply le_sInf
  rintro z ⟨B, hr, hb, rfl⟩
  exact sInf_le ⟨B, hr, (fun p hp => hb p (h hp)), rfl⟩

/-- Comparison with a scaled support function. -/
theorem supportSandwich {h k η : ℝ} (hunit : 1 ≤ h) (hη : 0 ≤ η)
    (hnear : |k - h| ≤ η) : (1 - η) * h ≤ k ∧ k ≤ (1 + η) * h := by
  obtain ⟨hl, hr⟩ := abs_le.mp hnear
  have hscale := mul_nonneg hη (sub_nonneg.mpr hunit)
  constructor <;> nlinarith

/-- Support functions compare inclusions of homothetic copies. This property
encodes monotonicity and degree-one homogeneity on those copies only. -/
def RespectsSupportOrder {X I : Type*} (s : Set X) (support : X → I → ℝ)
    (f : X → ℝ) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, ∀ a b : ℝ, 0 < a → 0 < b →
    (∀ i, a * support x i ≤ b * support y i) → a * f x ≤ b * f y

/-- Every nonnegative functional respecting the homothetic support order is
continuous on a class containing the unit ball whose distance controls its
directional supports. -/
theorem continuousOn_of_supportOrder {X I : Type*} [PseudoMetricSpace X]
    {s : Set X} {support : X → I → ℝ} {f : X → ℝ}
    (hunit : ∀ x ∈ s, ∀ i, 1 ≤ support x i)
    (hnear : ∀ x ∈ s, ∀ y ∈ s, ∀ i, |support y i - support x i| ≤ dist y x)
    (hpos : ∀ x ∈ s, 0 ≤ f x) (horder : RespectsSupportOrder s support f) :
    ContinuousOn f s := by
  rw [Metric.continuousOn_iff]
  intro x hx ε hε
  have hden : 0 < f x + 1 := by linarith [hpos x hx]
  refine ⟨min 1 (ε / (f x + 1)), lt_min zero_lt_one (div_pos hε hden), ?_⟩
  intro y hy hdist
  have hd : 0 ≤ dist y x := dist_nonneg
  have hd₁ : dist y x < 1 := lt_of_lt_of_le hdist (min_le_left _ _)
  have hdε : dist y x * (f x + 1) < ε :=
    (lt_div_iff₀ hden).mp (lt_of_lt_of_le hdist (min_le_right _ _))
  have hs := fun i => supportSandwich (hunit x hx i) hd (hnear x hx y hy i)
  have hlo := horder x hx y hy (1 - dist y x) 1 (sub_pos.mpr hd₁) zero_lt_one
    (fun i => by simpa only [one_mul] using (hs i).1)
  have hhi := horder y hy x hx 1 (1 + dist y x) zero_lt_one (by linarith)
    (fun i => by simpa only [one_mul] using (hs i).2)
  rw [Real.dist_eq, abs_lt]
  constructor <;> nlinarith only [hlo, hhi, hdε, hd]

/-- The normalized excess has a uniform positive lower bound. Boundary length
and optimal barrier length are compared through their individual homothetic
support orders, so no continuity of the deficit needs to be assumed. -/
theorem uniformPositiveGap_of_supportOrder {X I : Type*} [PseudoMetricSpace X]
    {s : Set X} {support : X → I → ℝ} {barrier perimeter : X → ℝ}
    (hcompact : IsCompact s)
    (hunit : ∀ x ∈ s, ∀ i, 1 ≤ support x i)
    (hnear : ∀ x ∈ s, ∀ y ∈ s, ∀ i, |support y i - support x i| ≤ dist y x)
    (hbpos : ∀ x ∈ s, 0 ≤ barrier x) (hppos : ∀ x ∈ s, 0 ≤ perimeter x)
    (hb : RespectsSupportOrder s support barrier)
    (hp : RespectsSupportOrder s support perimeter)
    (hstrict : ∀ x ∈ s, perimeter x / 2 < barrier x) :
    ∃ c : ℝ, 0 < c ∧ ∀ x ∈ s, c ≤ barrier x - perimeter x / 2 := by
  have hbc := continuousOn_of_supportOrder hunit hnear hbpos hb
  have hpc := continuousOn_of_supportOrder hunit hnear hppos hp
  have hhalf : ContinuousOn (fun x => perimeter x / 2) s := by
    exact hpc.div continuousOn_const (fun _ _ => two_ne_zero)
  exact hcompact.exists_forall_le' (hbc.sub hhalf) (fun x hx => sub_pos.mpr (hstrict x hx))

/-- In a planar John ellipse, let `v` be the small semiaxis and `u` the large
one. An affine deficit multiplier of `v²/u`, together with width at most
`4v` and diameter at least `2u`, gives the claimed coefficient `1/8`. -/
theorem planarGap_of_width_diameter
    (c normalizedGap gap width diam u v : ℝ)
    (hc : 0 ≤ c) (hw : 0 ≤ width) (hv : 0 ≤ v) (hu : 0 < u)
    (hd : 0 < diam) (hwidth : width ≤ 4 * v) (hdiam : 2 * u ≤ diam)
    (hnorm : c ≤ normalizedGap) (htransport : v ^ 2 / u * normalizedGap ≤ gap) :
    c * width ^ 2 / (8 * diam) ≤ gap := by
  have hsq : width ^ 2 ≤ 16 * v ^ 2 := by
    have hs := mul_nonneg (sub_nonneg.mpr hwidth) (show 0 ≤ 4 * v + width by linarith)
    nlinarith only [hs]
  calc
    c * width ^ 2 / (8 * diam) ≤ c * v ^ 2 / u := by
      apply (div_le_div_iff₀ (show 0 < 8 * diam by positivity) hu).2
      have h₁ := mul_le_mul_of_nonneg_right hsq (mul_nonneg hc hu.le)
      have h₂ := mul_le_mul_of_nonneg_right hdiam (show 0 ≤ 8 * c * v ^ 2 by positivity)
      nlinarith only [h₁, h₂]
    _ = v ^ 2 / u * c := by ring
    _ ≤ v ^ 2 / u * normalizedGap := mul_le_mul_of_nonneg_left hnorm (by positivity)
    _ ≤ gap := htransport

end OpaqueSets
