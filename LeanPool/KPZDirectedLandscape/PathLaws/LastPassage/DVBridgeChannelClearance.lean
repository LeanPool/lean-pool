/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianBridgeGaussianChannelTail
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AvoidingWalkConditionedPathLaw

/-! The scoped affine-wall channel estimate for Dauvergne–Virág Lemma 7.3,
Step 3. Assembly with the paper's parabolic reference wall remains to be done. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace PathLaws

/-- Endpoint gaps interpolate to gaps between affine chords, as used in
Dauvergne–Virág Lemma 7.3, Step 3, equations (60)–(61). -/
theorem dv_affine_gap {T u x₀ x₁ y₀ y₁ d : ℝ}
    (hT : 0 < T) (hu : u ∈ Icc 0 T)
    (h₀ : d ≤ y₀ - x₀) (h₁ : d ≤ y₁ - x₁) :
    d ≤ (y₀ + u / T * (y₁ - y₀)) - (x₀ + u / T * (x₁ - x₀)) := by
  -- The interpolation weight and its complement are nonnegative.
  have hw₀ : 0 ≤ u / T := div_nonneg hu.1 hT.le
  have hw₁ : u / T ≤ 1 := (div_le_one₀ hT).2 hu.2
  -- Interpolate the two endpoint inequalities.
  have hleft := mul_nonneg (sub_nonneg.mpr hw₁) (sub_nonneg.mpr h₀)
  have hright := mul_nonneg hw₀ (sub_nonneg.mpr h₁)
  nlinarith only [hleft, hright]

/-- Strict channels around endpoint chords preserve row order, wall avoidance,
and clearance from the exterior chord in Dauvergne–Virág Lemma 7.3, Step 3. -/
theorem dv_channels_imply_order_wall_clearance
    {n : ℕ} {T b δ : ℝ} (hT : 0 < T) (hb : 0 < b)
    (x y : Fin (n + 1) → ℝ) (l₀ l₁ v₀ v₁ : ℝ)
    (p : Fin (n + 1) → C(Icc (0 : ℝ) T, ℝ))
    (hgap₀ : ∀ i : Fin n, b * Real.sqrt T ≤ x i.succ - x i.castSucc)
    (hgap₁ : ∀ i : Fin n, b * Real.sqrt T ≤ y i.succ - y i.castSucc)
    (hl₀ : b * Real.sqrt T ≤ x 0 - l₀)
    (hl₁ : b * Real.sqrt T ≤ y 0 - l₁)
    (hv₀ : δ + b * Real.sqrt T / 2 ≤ v₀ - x (Fin.last n))
    (hv₁ : δ + b * Real.sqrt T / 2 ≤ v₁ - y (Fin.last n))
    (hchannel : ∀ i u, |p i u - (x i + u.val / T * (y i - x i))| <
      b * Real.sqrt T / 2) :
    (∀ i : Fin n, ∀ u, p i.castSucc u < p i.succ u) ∧
    (∀ u, l₀ + u.val / T * (l₁ - l₀) < p 0 u) ∧
    (∀ u, δ ≤ (v₀ + u.val / T * (v₁ - v₀)) - p (Fin.last n) u) := by
  have ha : 0 < b * Real.sqrt T / 2 := by positivity
  constructor
  · -- Adjacent interpolated gaps dominate the two channel deviations.
    intro i u
    have hg := dv_affine_gap hT u.property (hgap₀ i) (hgap₁ i)
    have hlow := (abs_lt.mp (hchannel i.castSucc u)).2
    have hhigh := (abs_lt.mp (hchannel i.succ u)).1
    linarith
  constructor
  · -- The lower endpoint margins keep the bottom path above the wall.
    intro u
    have hg := dv_affine_gap hT u.property hl₀ hl₁
    have hc := (abs_lt.mp (hchannel 0 u)).1
    linarith
  · -- The exterior endpoint margins leave the requested clearance.
    intro u
    have hg := dv_affine_gap hT u.property hv₀ hv₁
    have hc := (abs_lt.mp (hchannel (Fin.last n) u)).2
    linarith

/-- A supremum-norm bridge channel gives the pointwise affine channel of
Dauvergne–Virág Lemma 7.3, Step 3, equation (61). -/
theorem dv_norm_channel_implies_pointwise {T a : ℝ} (hT : 0 < T)
    (x y : ℝ) (p : C(Icc (0 : ℝ) T, ℝ))
    (h : ‖p - brownianBridgePath hT x y 0‖ < a) :
    ∀ u : Icc (0 : ℝ) T, |p u - (x + u.val / T * (y - x))| < a := by
  intro u
  -- Evaluation is bounded by the supremum norm, and the zero-noise bridge is affine.
  have hc : brownianBridgePath hT x y 0 u = x + u.val / T * (y - x) := by
    change (0 : ℝ) - ((u.val - 0) / (T - 0)) * 0 + x +
      ((u.val - 0) / (T - 0)) * (y - x) = _
    ring
  have hn := ContinuousMap.norm_coe_le_norm (p - brownianBridgePath hT x y 0) u
  apply lt_of_le_of_lt _ h
  simpa only [sub_apply, Real.norm_eq_abs, hc] using hn

/-- The independent variance-two bridge channels obey the union bound in
Dauvergne–Virág Lemma 7.3, equation (61), using
`brownianBridge_gaussian_channel_tail` for each coordinate. -/
theorem dv_independent_channel_failure_bound
    {T b : ℝ} (hT : 0 < T) (hb : 0 < b) (n : ℕ)
    (x y : Fin (n + 1) → ℝ)
    (W : ProbabilityMeasure C(ℝ≥0, ℝ))
    (hW : IsBrownianReal (fun u w => w u) (W : Measure C(ℝ≥0, ℝ))) :
    (Measure.pi fun i : Fin (n + 1) =>
      (brownianBridgeLaw hT (x i) (y i) (scaledPathLaw 2 W) :
        Measure C(Icc (0 : ℝ) T, ℝ)))
      {p | ∃ i, b * Real.sqrt T / 2 ≤
        ‖p i - brownianBridgePath hT (x i) (y i) 0‖} ≤
      (n + 1 : ℕ) * ENNReal.ofReal (4 * Real.exp (-(b ^ 2) / 64)) := by
  let μ := Measure.pi fun i : Fin (n + 1) =>
    (brownianBridgeLaw hT (x i) (y i) (scaledPathLaw 2 W) :
      Measure C(Icc (0 : ℝ) T, ℝ))
  let B := fun i : Fin (n + 1) => {q : C(Icc (0 : ℝ) T, ℝ) |
    b * Real.sqrt T / 2 ≤ ‖q - brownianBridgePath hT (x i) (y i) 0‖}
  have ha : 0 < b * Real.sqrt T / 2 := by positivity
  have hexp : -(b * Real.sqrt T / 2) ^ 2 / (16 * (T - 0)) = -(b ^ 2) / 64 := by
    have hs := Real.sq_sqrt hT.le
    simp only [sub_zero]
    field_simp [ne_of_gt hT]
    nlinarith [hs]
  -- Each coordinate has the physical bridge marginal and its Gaussian tail.
  have hcoord (i : Fin (n + 1)) : μ ((fun p => p i) ⁻¹' B i) ≤
      ENNReal.ofReal (4 * Real.exp (-(b ^ 2) / 64)) := by
    have hm : MeasurableSet (B i) := measurableSet_le measurable_const (by fun_prop)
    rw [(measurePreserving_eval (fun j : Fin (n + 1) =>
      (brownianBridgeLaw hT (x j) (y j) (scaledPathLaw 2 W) :
        Measure C(Icc (0 : ℝ) T, ℝ))) i).measure_preimage hm.nullMeasurableSet]
    simpa only [B, hexp] using
      brownianBridge_gaussian_channel_tail hT (x i) (y i) W hW _ ha
  -- Union bound over the finite row set.
  calc
    μ {p | ∃ i, b * Real.sqrt T / 2 ≤
        ‖p i - brownianBridgePath hT (x i) (y i) 0‖} ≤
        ∑ i ∈ Finset.univ, μ ((fun p => p i) ⁻¹' B i) := by
      apply (measure_mono ?_).trans (measure_biUnion_finset_le Finset.univ _)
      intro p hp
      obtain ⟨i, hi⟩ := hp
      exact mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨Finset.mem_univ i, hi⟩⟩
    _ ≤ ∑ _i ∈ Finset.univ, ENNReal.ofReal (4 * Real.exp (-(b ^ 2) / 64)) :=
      Finset.sum_le_sum fun i _ => hcoord i
    _ = _ := by simp

/-- Conditioning on the avoiding event increases the mass of a successful
channel event, as in Dauvergne–Virág Lemma 7.3, Step 3, equation (60). -/
theorem dv_conditioned_success_lower_bound {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (R S P : Set Ω)
    (hS : MeasurableSet S) (hR : R ⊆ S ∩ P) :
    μ R ≤ ((μ S)⁻¹ • μ.restrict S) P := by
  -- The successful samples lie in the intersection defining conditioned mass.
  have hmass : μ R ≤ μ (P ∩ S) := measure_mono (by
    intro x hx
    exact ⟨(hR hx).2, (hR hx).1⟩)
  have hs : μ S ≤ 1 := by simpa using (measure_mono (μ := μ) (show S ⊆ univ from subset_univ S))
  have hinv : 1 ≤ (μ S)⁻¹ := by
    simpa only [inv_one] using (ENNReal.inv_le_inv.mpr hs)
  rw [smul_apply, smul_eq_mul, Measure.restrict_apply' hS]
  calc
    μ R ≤ μ (P ∩ S) := hmass
    _ = 1 * μ (P ∩ S) := by simp only [one_mul]
    _ ≤ (μ S)⁻¹ * μ (P ∩ S) := mul_le_mul' hinv le_rfl

/-- The independent variance-two bridge product in DV Lemma 7.3, Step 3. -/
noncomputable def dvBridgeProduct {n : ℕ} {T : ℝ} (hT : 0 < T)
    (x y : Fin (n + 1) → ℝ) (W : ProbabilityMeasure C(ℝ≥0, ℝ)) :
    Measure (Fin (n + 1) → C(Icc (0 : ℝ) T, ℝ)) :=
  Measure.pi fun i => (brownianBridgeLaw hT (x i) (y i) (scaledPathLaw 2 W) :
    Measure C(Icc (0 : ℝ) T, ℝ))

/-- The strict norm channels in DV Lemma 7.3, equation (61). -/
def dvBridgeChannels {n : ℕ} {T : ℝ} (hT : 0 < T) (b : ℝ)
    (x y : Fin (n + 1) → ℝ) : Set (Fin (n + 1) → C(Icc (0 : ℝ) T, ℝ)) :=
  {p | ∀ i, ‖p i - brownianBridgePath hT (x i) (y i) 0‖ < b * Real.sqrt T / 2}

/-- Strict row order above an affine lower wall for DV Lemma 7.3, Step 3. -/
def dvBridgeAvoidance {n : ℕ} {T : ℝ} (l₀ l₁ : ℝ) :
    Set (Fin (n + 1) → C(Icc (0 : ℝ) T, ℝ)) :=
  {p | (∀ i : Fin n, ∀ u, p i.castSucc u < p i.succ u) ∧
    (∀ u, l₀ + u.val / T * (l₁ - l₀) < p 0 u)}

/-- Clearance from the upper affine chord in DV Lemma 7.3, equation (60). -/
def dvBridgeClearance {n : ℕ} {T : ℝ} (δ v₀ v₁ : ℝ) :
    Set (Fin (n + 1) → C(Icc (0 : ℝ) T, ℝ)) :=
  {p | ∀ u, δ ≤ (v₀ + u.val / T * (v₁ - v₀)) - p (Fin.last n) u}

/-- The channels imply avoidance and clearance in DV Lemma 7.3, Step 3,
by `dv_norm_channel_implies_pointwise` and
`dv_channels_imply_order_wall_clearance`. -/
theorem dvBridgeChannels_subset {n : ℕ} {T b δ : ℝ} (hT : 0 < T) (hb : 0 < b)
    (x y : Fin (n + 1) → ℝ) (l₀ l₁ v₀ v₁ : ℝ)
    (hgap₀ : ∀ i : Fin n, b * Real.sqrt T ≤ x i.succ - x i.castSucc)
    (hgap₁ : ∀ i : Fin n, b * Real.sqrt T ≤ y i.succ - y i.castSucc)
    (hl₀ : b * Real.sqrt T ≤ x 0 - l₀)
    (hl₁ : b * Real.sqrt T ≤ y 0 - l₁)
    (hv₀ : δ + b * Real.sqrt T / 2 ≤ v₀ - x (Fin.last n))
    (hv₁ : δ + b * Real.sqrt T / 2 ≤ v₁ - y (Fin.last n)) :
    dvBridgeChannels hT b x y ⊆
      dvBridgeAvoidance l₀ l₁ ∩ dvBridgeClearance δ v₀ v₁ := by
  intro p hp
  -- Transfer each norm bound to its pointwise chord bound.
  have hc : ∀ i u, |p i u - (x i + u.val / T * (y i - x i))| <
      b * Real.sqrt T / 2 := fun i => dv_norm_channel_implies_pointwise hT (x i) (y i) (p i) (hp i)
  -- The interpolated gaps give order, lower-wall avoidance and clearance.
  obtain ⟨ho, hl, hv⟩ := dv_channels_imply_order_wall_clearance hT hb x y l₀ l₁ v₀ v₁ p
    hgap₀ hgap₁ hl₀ hl₁ hv₀ hv₁ hc
  exact ⟨⟨ho, hl⟩, hv⟩

/-- The norm-channel event in DV Lemma 7.3, equation (61), is measurable. -/
theorem measurableSet_dvBridgeChannels {n : ℕ} {T : ℝ} (hT : 0 < T) (b : ℝ)
    (x y : Fin (n + 1) → ℝ) : MeasurableSet (dvBridgeChannels hT b x y) := by
  -- Each coordinate norm is continuous and there are finitely many rows.
  have he : dvBridgeChannels hT b x y = (⋂ i, {p : Fin (n + 1) → C(Icc (0 : ℝ) T, ℝ) | ‖p i -
    brownianBridgePath hT (x i) (y i) 0‖ <
    b * Real.sqrt T / 2}) := by ext p; simp [dvBridgeChannels]
  rw [he]
  exact MeasurableSet.iInter fun _ => measurableSet_lt (by fun_prop) measurable_const

/-- Clearance from the upper chord is measurable in DV Lemma 7.3, equation (60). -/
theorem measurableSet_dvBridgeClearance {n : ℕ} {T δ v₀ v₁ : ℝ} :
    MeasurableSet (dvBridgeClearance (n := n) (T := T) δ v₀ v₁) := by
  -- Intersect the closed clearance inequalities over time.
  have he : dvBridgeClearance (n := n) (T := T) δ v₀ v₁ = (⋂ u : Icc (0 : ℝ) T,
    {p : Fin (n + 1) → C(Icc (0 : ℝ) T, ℝ) | δ ≤ (v₀ + u.val / T * (v₁ - v₀)) - p (Fin.last n) u})
      := by
    ext p; simp [dvBridgeClearance]
  rw [he]
  exact (isClosed_iInter fun _ => isClosed_le continuous_const (by fun_prop)).measurableSet

/-- Affine lower-wall avoidance is measurable by
`PathLaws.DL.measurableSet_physical_avoiding` (DV Lemma 7.3, Step 3). -/
theorem measurableSet_dvBridgeAvoidance {n : ℕ} {T l₀ l₁ : ℝ} :
    MeasurableSet (dvBridgeAvoidance (n := n) (T := T) l₀ l₁) := by
  let wall : C(Icc (0 : ℝ) T, ℝ) := ⟨fun u => l₀ + u.val / T * (l₁ - l₀), by fun_prop⟩
  -- Adjacent order is strict monotonicity; the bottom-wall bound extends to all rows.
  have he : dvBridgeAvoidance (n := n) (T := T) l₀ l₁ =
      {p | (∀ i u, wall u < p i u) ∧ ∀ u, StrictMono (fun i => p i u)} := by
    ext p
    constructor
    · rintro ⟨ho, hl⟩
      have hs : ∀ u, StrictMono (fun i => p i u) := fun u =>
        Fin.strictMono_iff_lt_succ.mpr (fun i => ho i u)
      exact ⟨fun i u => lt_of_lt_of_le (hl u) ((hs u).monotone (Fin.zero_le i)), hs⟩
    · rintro ⟨hl, ho⟩
      exact ⟨fun i u => Fin.strictMono_iff_lt_succ.mp (ho u) i, hl 0⟩
  rw [he]
  exact DL.measurableSet_physical_avoiding T wall

/-- The probability of all channels in DV Lemma 7.3, equation (61), follows
from `dv_independent_channel_failure_bound` and the probability complement. -/
theorem dvBridgeChannels_mass {n : ℕ} {T b : ℝ} (hT : 0 < T) (hb : 0 < b)
    (x y : Fin (n + 1) → ℝ) (W : ProbabilityMeasure C(ℝ≥0, ℝ))
    (hW : IsBrownianReal (fun u w => w u) (W : Measure C(ℝ≥0, ℝ))) :
    1 - (n + 1 : ℕ) * ENNReal.ofReal (4 * Real.exp (-(b ^ 2) / 64)) ≤
      dvBridgeProduct hT x y W (dvBridgeChannels hT b x y) := by
  -- The complement is exactly the union of the coordinate failures.
  have hf := dv_independent_channel_failure_bound hT hb n x y W hW
  have he : (dvBridgeChannels hT b x y)ᶜ =
      {p | ∃ i, b * Real.sqrt T / 2 ≤ ‖p i - brownianBridgePath hT (x i) (y i) 0‖} := by
    ext p
    simp only [dvBridgeChannels, mem_compl_iff, mem_ofPred_eq, not_forall, not_lt]
  have hm : dvBridgeProduct hT x y W (dvBridgeChannels hT b x y)ᶜ ≤
      (n + 1 : ℕ) * ENNReal.ofReal (4 * Real.exp (-(b ^ 2) / 64)) := by
    rw [he]
    exact hf
  -- Subtract the failure probability from one.
  have : IsProbabilityMeasure (dvBridgeProduct hT x y W) := by
    unfold dvBridgeProduct
    infer_instance
  have hs := measure_add_measure_compl (μ := dvBridgeProduct hT x y W)
    (measurableSet_dvBridgeChannels hT b x y)
  have hsum : dvBridgeProduct hT x y W (dvBridgeChannels hT b x y) +
      dvBridgeProduct hT x y W (dvBridgeChannels hT b x y)ᶜ = 1 := by
    simpa only [measure_univ] using hs
  apply tsub_le_iff_right.mpr
  rw [← hsum]
  exact add_le_add_right hm _

/-- The affine lower-wall version of the conditioned clearance estimate in DV
Lemma 7.3, equations (60)–(61), follows from `dvBridgeChannels_mass` and
`dv_conditioned_success_lower_bound`. The parabolic reference wall requires
further assembly. -/
theorem dvBridge_conditioned_clearance {n : ℕ} {T b δ : ℝ} (hT : 0 < T)
    (hb : 0 < b) (x y : Fin (n + 1) → ℝ) (l₀ l₁ v₀ v₁ : ℝ)
    (W : ProbabilityMeasure C(ℝ≥0, ℝ))
    (hW : IsBrownianReal (fun u w => w u) (W : Measure C(ℝ≥0, ℝ)))
    (hgap₀ : ∀ i : Fin n, b * Real.sqrt T ≤ x i.succ - x i.castSucc)
    (hgap₁ : ∀ i : Fin n, b * Real.sqrt T ≤ y i.succ - y i.castSucc)
    (hl₀ : b * Real.sqrt T ≤ x 0 - l₀)
    (hl₁ : b * Real.sqrt T ≤ y 0 - l₁)
    (hv₀ : δ + b * Real.sqrt T / 2 ≤ v₀ - x (Fin.last n))
    (hv₁ : δ + b * Real.sqrt T / 2 ≤ v₁ - y (Fin.last n)) :
    1 - (n + 1 : ℕ) * ENNReal.ofReal (4 * Real.exp (-(b ^ 2) / 64)) ≤
      cond (dvBridgeProduct hT x y W) (dvBridgeAvoidance l₀ l₁)
        (dvBridgeClearance δ v₀ v₁) := by
  have : IsProbabilityMeasure (dvBridgeProduct hT x y W) := by
    unfold dvBridgeProduct
    infer_instance
  -- The channel event has the Gaussian lower bound.
  have hm := dvBridgeChannels_mass hT hb x y W hW
  -- Conditioning on avoidance can only increase the successful channel mass.
  have hc := dv_conditioned_success_lower_bound (dvBridgeProduct hT x y W)
    (dvBridgeChannels hT b x y) (dvBridgeAvoidance l₀ l₁)
    (dvBridgeClearance δ v₀ v₁) measurableSet_dvBridgeAvoidance
    (dvBridgeChannels_subset hT hb x y l₀ l₁ v₀ v₁ hgap₀ hgap₁ hl₀ hl₁ hv₀ hv₁)
  exact hm.trans hc

/-- A positive channel lower bound yields positive avoiding mass in DV Lemma 7.3,
Step 3, by `dvBridgeChannels_mass` and `dvBridgeChannels_subset`. -/
theorem dvBridgeAvoidance_pos {n : ℕ} {T b : ℝ} (hT : 0 < T)
    (hb : 0 < b) (x y : Fin (n + 1) → ℝ) (l₀ l₁ : ℝ)
    (W : ProbabilityMeasure C(ℝ≥0, ℝ))
    (hW : IsBrownianReal (fun u w => w u) (W : Measure C(ℝ≥0, ℝ)))
    (hgap₀ : ∀ i : Fin n, b * Real.sqrt T ≤ x i.succ - x i.castSucc)
    (hgap₁ : ∀ i : Fin n, b * Real.sqrt T ≤ y i.succ - y i.castSucc)
    (hl₀ : b * Real.sqrt T ≤ x 0 - l₀)
    (hl₁ : b * Real.sqrt T ≤ y 0 - l₁)
    (hlarge : 0 < 1 - (n + 1 : ℕ) * ENNReal.ofReal (4 * Real.exp (-(b ^ 2) / 64))) :
    dvBridgeProduct hT x y W (dvBridgeAvoidance l₀ l₁) ≠ 0 := by
  -- An auxiliary chord supplies the unused clearance part of the channel implication.
  have hv₀ : 0 + b * Real.sqrt T / 2 ≤
      (x (Fin.last n) + b * Real.sqrt T / 2) - x (Fin.last n) := by linarith
  have hv₁ : 0 + b * Real.sqrt T / 2 ≤
      (y (Fin.last n) + b * Real.sqrt T / 2) - y (Fin.last n) := by linarith
  have hsub := dvBridgeChannels_subset (δ := 0) hT hb x y l₀ l₁
    (x (Fin.last n) + b * Real.sqrt T / 2) (y (Fin.last n) + b * Real.sqrt T / 2)
    hgap₀ hgap₁ hl₀ hl₁ hv₀ hv₁
  -- Successful channels are contained in avoidance, so their positive mass transfers.
  have hm := dvBridgeChannels_mass hT hb x y W hW
  exact (lt_of_lt_of_le hlarge (hm.trans (measure_mono fun p hp => (hsub hp).1))).ne'

/-- The conditional measure in DV Lemma 7.3, equation (60), is a probability
measure when avoidance has positive mass, by `cond_isProbabilityMeasure`. -/
theorem dvBridge_conditioned_isProbabilityMeasure {n : ℕ} {T : ℝ} (hT : 0 < T)
    (x y : Fin (n + 1) → ℝ) (l₀ l₁ : ℝ)
    (W : ProbabilityMeasure C(ℝ≥0, ℝ))
    (hpos : dvBridgeProduct hT x y W (dvBridgeAvoidance l₀ l₁) ≠ 0) :
    IsProbabilityMeasure (cond (dvBridgeProduct hT x y W) (dvBridgeAvoidance l₀ l₁)) := by
  -- Normalize the restriction using the nonzero avoiding mass.
  have : IsProbabilityMeasure (dvBridgeProduct hT x y W) := by
    unfold dvBridgeProduct
    infer_instance
  exact cond_isProbabilityMeasure hpos

end PathLaws
