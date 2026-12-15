/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.ScPen.Defs
public import LeanPool.FPPFluctuations.Lattice.Planar.Defs
import LeanPool.FPPFluctuations.Lattice.ScTight.Minimum
import LeanPool.FPPFluctuations.Lattice.Planar.Monge
import LeanPool.FPPFluctuations.Lattice.Planar.StripCrossing
import LeanPool.FPPFluctuations.Lattice.Strip.PassageTime

/-! The two endpoint optimizations preserve strip planarity in the form of a Monge inequality. -/

public section

namespace FPPLattice

open CurvatureVariance Set
open scoped ENNReal

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- The ordered pair of center coordinates as a point of the Euclidean plane. -/
@[expose] noncomputable def scBalCenter (a b : ℝ) : Plane :=
  EuclideanSpace.single 0 a + EuclideanSpace.single 1 b

@[simp] theorem scBalCenter_apply_zero (a b : ℝ) : scBalCenter a b 0 = a := by
  simp [scBalCenter, PiLp.add_apply]

@[simp] theorem scBalCenter_apply_one (a b : ℝ) : scBalCenter a b 1 = b := by
  simp [scBalCenter, PiLp.add_apply]

private theorem sc_bal_reduced_monge (c : ScStripFrame) (μ : PtNorm 1) (N : ℕ)
    (hN : 2 ≤ N) (ω : Config 1) :
    IsMonge fun i k : ℤ =>
      c.reduced μ (vtx 0 i) (vtx N k) (stripTime 0 N ω (vtx 0 i) (vtx N k)).toReal := by
  intro i₁ i₂ k₁ k₂ hi hk
  let T (i k : ℤ) := stripTime 0 N ω (vtx 0 i) (vtx N k)
  have hfin (i k : ℤ) : T i k ≠ ⊤ :=
    (stripTime_lt_top (by exact_mod_cast hN : (0 : ℤ) + 2 ≤ (N : ℤ)) ω
      (sc_tight_start_inStrip N i) (sc_tight_end_inStrip N k)).ne
  have h := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin i₁ k₂, hfin i₂ k₁⟩)
    (stripTime_add_stripTime_le_of_lt 0 N ω hi hk)
  change (T i₁ k₁ + T i₂ k₂).toReal ≤ (T i₁ k₂ + T i₂ k₁).toReal at h
  simp only [ENNReal.toReal_add (hfin _ _) (hfin _ _)] at h
  have hc (i k : ℤ) : scLinear μ c.t (c.secant μ) (vtx N k - vtx 0 i) =
      (N : ℝ) * slopeCost μ c.t + c.secant μ * ((k : ℝ) - i - c.t * N) := by
    simp [scLinear, vtx, Pi.sub_apply]
  simp only [ScStripFrame.reduced, hc, ← add_div]
  apply div_le_div_of_nonneg_right _ c.hQ.le
  change _ ≤ (T i₁ k₂).toReal - _ + ((T i₂ k₁).toReal - _)
  change (T i₁ k₁).toReal - _ + ((T i₂ k₂).toReal - _) ≤ _
  linarith only [h]

private theorem sc_bal_min_two_le {α : Type*} (i j : α) (g : α → ℝ)
    (t : ({i, j} : Set α)) : min (g i) (g j) ≤ g t := by
  obtain ⟨t, ht⟩ := t
  change min (g i) (g j) ≤ g t
  rcases mem_insert_iff.mp ht with rfl | ht
  · exact min_le_left _ _
  · rw [mem_singleton_iff.mp ht]
    exact min_le_right _ _

private theorem sc_bal_min_two_attained {α : Type*} (i j : α) (g : α → ℝ) :
    ∃ t : ({i, j} : Set α), min (g i) (g j) = g t := by
  rcases le_total (g i) (g j) with h | h
  · exact ⟨⟨i, mem_insert i _⟩, min_eq_left h⟩
  · exact ⟨⟨j, mem_insert_of_mem _ (mem_singleton j)⟩, min_eq_right h⟩

private theorem sc_bal_monge_of_joint_minimum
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
    sc_bal_min_two_le i₁ i₂ (fun i => L a i + K i k) i
  have hMatt (a : ℝ) (k : ℤ) : ∃ i : I, M a k = L a i + K i k :=
    sc_bal_min_two_attained i₁ i₂ (fun i => L a i + K i k)
  have hM : IsMonge M :=
    isMonge_of_isMinPlus
      (fun a a' (i i' : I) ha hi => hL a a' i i' ha hi)
      (fun (i i' : I) k k' hi hk => hK i i' k k' hi hk) hMle hMatt
  have hGle (a : ℝ) (k : J) (b : ℝ) : G a b ≤ M a k + R k b :=
    sc_bal_min_two_le k₁ k₂ (fun k => M a k + R k b) k
  have hGatt (a b : ℝ) : ∃ k : J, G a b = M a k + R k b :=
    sc_bal_min_two_attained k₁ k₂ (fun k => M a k + R k b)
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

theorem sc_bal_penalized_monge (c : ScStripFrame) (μ : PtNorm 1) (N : ℕ) (hN : 2 ≤ N)
    (ω : Config 1) (φ : Fin 2 → ℝ → ℝ) (hφ : ∀ i, ConvexOn ℝ univ (φ i))
    (f : Plane → ℝ)
    (hf : ∀ z, c.penalized μ 0 N φ ω z = (f z : EReal) ∧
      ∃ i k : ℤ, c.penaltyPair μ 0 N φ ω z i k = (f z : EReal)) :
    IsMonge fun a b => f (scBalCenter a b) := by
  have hw := c.sc_tight_width_pos μ
  have hs : StrictMono (c.startHeight μ) :=
    fun _ _ h => div_lt_div_of_pos_right (Int.cast_lt.mpr h) hw
  have he : StrictMono (c.endHeight μ N) :=
    fun _ _ h => div_lt_div_of_pos_right (sub_lt_sub_right (Int.cast_lt.mpr h) _) hw
  let L (a : ℝ) (i : ℤ) := φ 0 (c.startHeight μ i - a)
  let R (k : ℤ) (b : ℝ) := φ 1 (c.endHeight μ N k - b)
  have hL : IsMonge L :=
    fun a₁ a₂ i₁ i₂ ha hi => isMonge_comp_sub (hφ 0) a₁ a₂ _ _ ha (hs hi)
  have hR : IsMonge R := by
    intro k₁ k₂ b₁ b₂ hk hb
    have h := isMonge_comp_sub (hφ 1) b₁ b₂ _ _ hb (he hk)
    simpa only [R, add_comm (φ 1 (c.endHeight μ N k₂ - b₁))] using h
  refine sc_bal_monge_of_joint_minimum (sc_bal_reduced_monge c μ N hN ω) hL hR ?_ ?_
  · intro a b i k
    have h := c.sc_tight_penalized_le_pair μ N φ ω (scBalCenter a b) i k
    rw [(hf _).1, c.sc_tight_penaltyPair_eq μ N hN, EReal.coe_le_coe_iff] at h
    simpa only [scBalCenter_apply_zero, scBalCenter_apply_one, L, R] using h
  · intro a b
    obtain ⟨i, k, hk⟩ := (hf (scBalCenter a b)).2
    rw [c.sc_tight_penaltyPair_eq μ N hN, EReal.coe_eq_coe_iff] at hk
    exact ⟨i, k, by simpa only [scBalCenter_apply_zero, scBalCenter_apply_one, L, R] using hk.symm⟩

end FPPLattice
