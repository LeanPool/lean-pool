/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Upper.Zero.Defs
public import LeanPool.FPPFluctuations.Lattice.ScBal.Monge
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import LeanPool.FPPFluctuations.Curvature.Contact.Monge.Monge
import LeanPool.FPPFluctuations.Curvature.Upper.Tight.Kernel
import LeanPool.FPPFluctuations.Curvature.Upper.Local.Geometry
import LeanPool.FPPFluctuations.Lattice.CorChart.Rectangle
import LeanPool.FPPFluctuations.Lattice.CorChart.Coordinates
import LeanPool.FPPFluctuations.Lattice.Planar.Monge

/-! Composition and weak-limit closure of the adapted Monge inequality (pl:1176–1177). -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Field" => C(Plane, ℝ)
local notation "diag" => (EuclideanSpace.single (0 : Fin 2) (1 : ℝ) + EuclideanSpace.single 1 1)

private noncomputable def upperDetReduced (c : UpperZeroFrame) (μ : PtNorm 1)
    (ω : Config 1) (i k : ℤ) : ℝ :=
  ((stripCost c.chart c.length ω i k).toReal -
    upperForm μ c.slope c.secant (point (corVtx c.chart c.length k - corVtx c.chart 0 i))) / c.Q

private theorem upper_det_pair_eq (c : UpperZeroFrame) (μ : PtNorm 1)
    (hk : |c.chart| ≤ 1) (hN : 2 ≤ c.length) (φ : Fin 2 → ℝ → ℝ)
    (ω : Config 1) (z : Plane) (i k : ℤ) :
    c.penaltyPair μ φ ω z i k = ((upperDetReduced c μ ω i k +
      (φ 0 (c.startHeight i - z 0) + φ 1 (c.endHeight k - z 1)) : ℝ) : EReal) := by
  unfold UpperZeroFrame.penaltyPair UpperZeroFrame.kernel
  rw [upper_tight_kernel_eq μ c.chart hk _ _ _ _ hN, ← EReal.coe_add]
  rfl

private theorem upper_det_reduced_monge (c : UpperZeroFrame) (μ : PtNorm 1)
    (hk : |c.chart| ≤ 1) (hN : 2 ≤ c.length) (hQ : 0 < c.Q) (ω : Config 1) :
    IsMonge (upperDetReduced c μ ω) := by
  intro i i' k k' hi hj
  let T (a b : ℤ) := stripCost c.chart c.length ω a b
  have hn : (1 : ℤ) ≤ c.length := by exact_mod_cast (show 1 ≤ c.length by omega)
  have hh : T i k + T i' k' ≤ T i k' + T i' k :=
    stripCost_add_stripCost_le_of_lt hk hn ω hi hj
  have hfin (a b : ℤ) : T a b ≠ ⊤ :=
    (corTime_lt_top hk (by exact_mod_cast hN : (0 : ℤ) + 2 ≤ (c.length : ℤ)) ω
      (u := corVtx c.chart 0 a) (v := corVtx c.chart c.length b)
      (by simp [corInStrip]) (by simp [corInStrip])).ne
  have h := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin i k', hfin i' k⟩) hh
  simp only [ENNReal.toReal_add (hfin _ _) (hfin _ _)] at h
  have hlin (a b d e : Vertex 1) :
      upperForm μ c.slope c.secant (point (b - a)) +
        upperForm μ c.slope c.secant (point (e - d)) =
      upperForm μ c.slope c.secant (point (e - a)) +
        upperForm μ c.slope c.secant (point (b - d)) := by
    simp only [upper_local_form_sub]
    ring
  simp only [upperDetReduced, ← add_div]
  apply div_le_div_of_nonneg_right _ hQ.le
  change (T i k).toReal - _ + ((T i' k').toReal - _) ≤
    (T i k').toReal - _ + ((T i' k).toReal - _)
  linarith only [h, hlin (corVtx c.chart 0 i) (corVtx c.chart c.length k)
    (corVtx c.chart 0 i') (corVtx c.chart c.length k')]

private theorem upper_det_min_two_le {α : Type*} (i j : α) (g : α → ℝ)
    (t : ({i, j} : Set α)) : min (g i) (g j) ≤ g t := by
  obtain ⟨t, ht⟩ := t
  change min (g i) (g j) ≤ g t
  rcases mem_insert_iff.mp ht with rfl | ht
  · exact min_le_left _ _
  · rw [mem_singleton_iff.mp ht]
    exact min_le_right _ _

private theorem upper_det_min_two_attained {α : Type*} (i j : α) (g : α → ℝ) :
    ∃ t : ({i, j} : Set α), min (g i) (g j) = g t := by
  rcases le_total (g i) (g j) with h | h
  · exact ⟨⟨i, mem_insert i _⟩, min_eq_left h⟩
  · exact ⟨⟨j, mem_insert_of_mem _ (mem_singleton j)⟩, min_eq_right h⟩

private theorem upper_det_monge_of_joint_minimum
    {K : ℤ → ℤ → ℝ} {L : ℝ → ℤ → ℝ} {R : ℤ → ℝ → ℝ} {f : ℝ → ℝ → ℝ}
    (hK : IsMonge K) (hL : IsMonge L) (hR : IsMonge R)
    (hle : ∀ a b i k, f a b ≤ K i k + (L a i + R k b))
    (hmin : ∀ a b, ∃ i k, f a b = K i k + (L a i + R k b)) : IsMonge f := by
  intro a₁ a₂ b₁ b₂ ha hb
  obtain ⟨i₁, k₂, h₁⟩ := hmin a₁ b₂
  obtain ⟨i₂, k₁, h₂⟩ := hmin a₂ b₁
  -- For this inequality it suffices to retain the endpoints of both crossing minimizers.
  let I : Set ℤ := {i₁, i₂}
  let J : Set ℤ := {k₁, k₂}
  let M (a : ℝ) (k : ℤ) := min (L a i₁ + K i₁ k) (L a i₂ + K i₂ k)
  let G (a b : ℝ) := min (M a k₁ + R k₁ b) (M a k₂ + R k₂ b)
  have hMle (a : ℝ) (i : I) (k : ℤ) : M a k ≤ L a i + K i k :=
    upper_det_min_two_le i₁ i₂ (fun i => L a i + K i k) i
  have hMatt (a : ℝ) (k : ℤ) : ∃ i : I, M a k = L a i + K i k :=
    upper_det_min_two_attained i₁ i₂ (fun i => L a i + K i k)
  have hM : IsMonge M :=
    isMonge_of_isMinPlus
      (fun a a' (i i' : I) ha hi => hL a a' i i' ha hi)
      (fun (i i' : I) k k' hi hk => hK i i' k k' hi hk) hMle hMatt
  have hGle (a : ℝ) (k : J) (b : ℝ) : G a b ≤ M a k + R k b :=
    upper_det_min_two_le k₁ k₂ (fun k => M a k + R k b) k
  have hGatt (a b : ℝ) : ∃ k : J, G a b = M a k + R k b :=
    upper_det_min_two_attained k₁ k₂ (fun k => M a k + R k b)
  have hG : IsMonge G :=
    isMonge_of_isMinPlus
      (fun a a' (k k' : J) ha hk => hM a a' k k' ha hk)
      (fun (k k' : J) b b' hk hb => hR k k' b b' hk hb) hGle hGatt
  have hfg (a b : ℝ) : f a b ≤ G a b := by
    obtain ⟨k, hk⟩ := hGatt a b
    obtain ⟨i, hi⟩ := hMatt a k
    rw [hk, hi]
    linarith only [hle a b i k]
  have hg₁ : G a₁ b₂ ≤ f a₁ b₂ := by
    have hg := min_le_right (M a₁ k₁ + R k₁ b₂) (M a₁ k₂ + R k₂ b₂)
    have hm := min_le_left (L a₁ i₁ + K i₁ k₂) (L a₁ i₂ + K i₂ k₂)
    change G a₁ b₂ ≤ _ at hg
    change M a₁ k₂ ≤ _ at hm
    linarith only [hg, hm, h₁]
  have hg₂ : G a₂ b₁ ≤ f a₂ b₁ := by
    have hg := min_le_left (M a₂ k₁ + R k₁ b₁) (M a₂ k₂ + R k₂ b₁)
    have hm := min_le_right (L a₂ i₁ + K i₁ k₁) (L a₂ i₂ + K i₂ k₁)
    change G a₂ b₁ ≤ _ at hg
    change M a₂ k₁ ≤ _ at hm
    linarith only [hg, hm, h₂]
  exact ((add_le_add (hfg a₁ b₁) (hfg a₂ b₂)).trans (hG a₁ a₂ b₁ b₂ ha hb)).trans
    (add_le_add hg₁ hg₂)

theorem upper_det_penalized_monge (c : UpperZeroFrame) (μ : PtNorm 1) (hchart : |c.chart| ≤ 1)
    (hN : 2 ≤ c.length) (hQ : 0 < c.Q) (hw : 0 < c.gridWidth)
    (ω : Config 1) (φ : Fin 2 → ℝ → ℝ) (hφ : ∀ i, ConvexOn ℝ univ (φ i))
    (f : Plane → ℝ)
    (hf : ∀ z, c.penalized μ φ ω z = (f z : EReal) ∧
      ∃ i k : ℤ, c.penaltyPair μ φ ω z i k = (f z : EReal)) :
    IsMonge fun a b => f (scBalCenter a b) := by
  have hs : StrictMono (c.startHeight) :=
    fun _ _ h => div_lt_div_of_pos_right (Int.cast_lt.mpr h) hw
  have he : StrictMono (c.endHeight) :=
    fun _ _ h => div_lt_div_of_pos_right (sub_lt_sub_right (Int.cast_lt.mpr h) _) hw
  let L (a : ℝ) (i : ℤ) := φ 0 (c.startHeight i - a)
  let R (k : ℤ) (b : ℝ) := φ 1 (c.endHeight k - b)
  have hL : IsMonge L :=
    fun a₁ a₂ i₁ i₂ ha hi => isMonge_comp_sub (hφ 0) a₁ a₂ _ _ ha (hs hi)
  have hR : IsMonge R := by
    intro k₁ k₂ b₁ b₂ hk hb
    have h := isMonge_comp_sub (hφ 1) b₁ b₂ _ _ hb (he hk)
    simpa only [R, add_comm (φ 1 (c.endHeight k₂ - b₁))] using h
  refine upper_det_monge_of_joint_minimum (upper_det_reduced_monge c μ hchart hN hQ ω) hL hR ?_ ?_
  · intro a b i k
    have h := iInf₂_le (f := c.penaltyPair μ φ ω (scBalCenter a b)) i k
    change c.penalized μ φ ω (scBalCenter a b) ≤ _ at h
    rw [(hf _).1, upper_det_pair_eq c μ hchart hN, EReal.coe_le_coe_iff] at h
    simpa only [scBalCenter_apply_zero, scBalCenter_apply_one, L, R] using h
  · intro a b
    obtain ⟨i, k, hk⟩ := (hf (scBalCenter a b)).2
    rw [upper_det_pair_eq c μ hchart hN, EReal.coe_eq_coe_iff] at hk
    exact ⟨i, k, by simpa only [scBalCenter_apply_zero, scBalCenter_apply_one, L, R] using hk.symm⟩

private theorem upper_det_continuous_eval (z : Plane) : Continuous (fun f : Field => f z) :=
  continuous_eval.comp (continuous_id.prodMk continuous_const)

theorem upper_det_isClosed_monge :
    IsClosed {f : Field | IsMonge fun a b => f (scBalCenter a b)} := by
  let S (a₁ a₂ b₁ b₂ : ℝ) (_ : a₁ < a₂) (_ : b₁ < b₂) :=
    {f : Field | f (scBalCenter a₁ b₁) + f (scBalCenter a₂ b₂) ≤
      f (scBalCenter a₁ b₂) + f (scBalCenter a₂ b₁)}
  have heq : {f : Field | IsMonge fun a b => f (scBalCenter a b)} =
      ⋂ a₁, ⋂ a₂, ⋂ b₁, ⋂ b₂, ⋂ ha, ⋂ hb, S a₁ a₂ b₁ b₂ ha hb := by
    ext f
    simp only [mem_ofPred_eq, mem_iInter, IsMonge, S]
  rw [heq]
  refine isClosed_iInter fun a₁ => isClosed_iInter fun a₂ => isClosed_iInter fun b₁ =>
    isClosed_iInter fun b₂ => isClosed_iInter fun ha => isClosed_iInter fun hb => ?_
  exact isClosed_le ((upper_det_continuous_eval _).add (upper_det_continuous_eval _))
    ((upper_det_continuous_eval _).add (upper_det_continuous_eval _))

theorem upper_det_convex_profile (f : Field)
    (hinv : ∀ (z : Plane) (s : ℝ), f (z + s • diag) = f z)
    (hmonge : IsMonge fun a b => f (scBalCenter a b)) :
    ∃ H : ℝ → ℝ, Continuous H ∧ ConvexOn ℝ univ H ∧ ∀ z : Plane, f z = H (z 1 - z 0) := by
  let H (r : ℝ) := f (scBalCenter 0 r)
  have hc : Continuous (fun r : ℝ => scBalCenter 0 r) := by
    change Continuous (fun r : ℝ => EuclideanSpace.single 0 0 + EuclideanSpace.single 1 r)
    apply continuous_const.add
    apply (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp
    apply continuous_pi
    intro i
    fin_cases i
    · change Continuous (fun r : ℝ => (Pi.single (1 : Fin 2) r : Fin 2 → ℝ) 0)
      have hzero (r : ℝ) : (Pi.single (1 : Fin 2) r : Fin 2 → ℝ) 0 = 0 :=
        Pi.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1) r
      simp_rw [hzero]
      exact continuous_const
    · change Continuous (fun r : ℝ => (Pi.single (1 : Fin 2) r : Fin 2 → ℝ) 1)
      simp only [Pi.single_eq_same]
      exact continuous_id
  have heq (z : Plane) : f z = H (z 1 - z 0) := by
    have h := hinv z (-z 0)
    have hz : z + (-z 0) • diag = scBalCenter 0 (z 1 - z 0) := by
      ext i
      fin_cases i <;> simp [PiLp.add_apply, PiLp.smul_apply, sub_eq_add_neg]
    rw [hz] at h
    exact h.symm
  have hH := f.continuous.comp hc
  refine ⟨H, hH, convexOn_of_isMonge_comp_sub hH ?_, heq⟩
  intro a₁ a₂ b₁ b₂ ha hb
  have hh := hmonge a₁ a₂ b₁ b₂ ha hb
  simpa only [heq, scBalCenter_apply_zero, scBalCenter_apply_one] using hh

end FPPCurvature
