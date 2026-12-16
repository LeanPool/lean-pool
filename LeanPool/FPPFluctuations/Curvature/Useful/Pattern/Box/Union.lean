/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Useful.Pattern.Base.Basic
public import LeanPool.FPPFluctuations.Frozen.Lattice.Defs.MinWeight
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Finite-box union bounds for the typicality estimates (J1:974–979 and J1:1399). -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology BigOperators

namespace FPPCurvature

open CurvatureVariance CurvatureVariance.Infra.FPP FPPLattice

private theorem exists_finset_patBox (N r : ℕ) (s : Vertex 1) :
    ∃ S : Finset (Vertex 1), (S : Set (Vertex 1)) = patBox N r s ∧
      S.card ≤ (2 * (r * N) + 1)^2 := by
  classical
  let c : Vertex 1 := N • s
  let R : ℤ := (r * N : ℕ)
  let I := Finset.Icc (-R) R
  let f (z : ℤ × ℤ) : Vertex 1 := (z.1 + c.1, fun _ => z.2 + c.2 0)
  let S := ((I ×ˢ I).image f).filter (· ∈ patBox N r s)
  refine ⟨S, ?_, ?_⟩
  · ext u
    constructor
    · exact fun hu => (Finset.mem_filter.mp hu).2
    · intro hu
      have hd : (u.1 - c.1).natAbs + (u.2 0 - c.2 0).natAbs ≤ r * N := by
        simpa only [patBox, mem_ofPred_eq, l1Dist, Fin.sum_univ_one] using hu
      have h₁ : (u.1 - c.1).natAbs ≤ r * N := by omega
      have h₂ : (u.2 0 - c.2 0).natAbs ≤ r * N := by omega
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_image.mpr ⟨(u.1 - c.1, u.2 0 - c.2 0), ?_, ?_⟩, hu⟩
      · apply Finset.mem_product.mpr
        simp only [I, Finset.mem_Icc, R]
        omega
      · apply Prod.ext
        · exact sub_add_cancel _ _
        · funext j
          rw [show j = 0 from Subsingleton.elim _ _]
          exact sub_add_cancel _ _
  · refine (Finset.card_filter_le _ _).trans (Finset.card_image_le.trans ?_)
    rw [Finset.card_product, ← pow_two]
    have hI : I.card = 2 * (r * N) + 1 := by
      rw [show I = Finset.Icc (-R) R from rfl, Int.card_Icc]
      dsimp [R]
      omega
    rw [hI]

theorem pattern_edgesIn_patBox_card_le (N r : ℕ) (s : Vertex 1) :
    (finite_edgesIn_patBox N r s).toFinset.card ≤ (2 * (r * N) + 1)^4 := by
  classical
  obtain ⟨S, hS, hcard⟩ := exists_finset_patBox N r s
  let f (z : Vertex 1 × Vertex 1) : Sym2 (Vertex 1) := Function.uncurry Sym2.mk z
  have hsub : ∀ e ∈ (finite_edgesIn_patBox N r s).toFinset,
      (e : Sym2 (Vertex 1)) ∈ (S ×ˢ S).image f := by
    intro e he
    have hmem : (e : Sym2 (Vertex 1)) ∈ (S : Set (Vertex 1)).sym2 := by
      rw [hS]
      exact Set.mem_sym2_iff_subset.mpr ((Set.Finite.mem_toFinset _).mp he)
    rw [Set.sym2_eq_mk_image] at hmem
    obtain ⟨z, hz, hz'⟩ := hmem
    exact Finset.mem_image.mpr ⟨z, Finset.mem_product.mpr hz, hz'⟩
  calc
    _ ≤ ((S ×ˢ S).image f).card :=
      Finset.card_le_card_of_injOn Subtype.val hsub Subtype.val_injective.injOn
    _ ≤ (S ×ˢ S).card := Finset.card_image_le
    _ = S.card ^ 2 := by rw [Finset.card_product, pow_two]
    _ ≤ _ := by
      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul]
      exact Nat.pow_le_pow_left hcard _

theorem pattern_l1Dist_le_length_of_mem {u w : Vertex 1} (γ : (latticeGraph 1).Walk u w)
    {z : Vertex 1} (hz : z ∈ γ.support) : l1Dist u z ≤ γ.length := by
  classical
  exact (l1Dist_le_length (γ.takeUntil z hz)).trans (γ.length_takeUntil_le_length hz)

theorem pattern_l1Dist_le_of_mem_patBox {N r : ℕ} {s u w : Vertex 1}
    (hu : u ∈ patBox N r s) (hw : w ∈ patBox N r s) : l1Dist u w ≤ 2 * (r * N) := by
  change l1Dist u (N • s) ≤ r * N at hu
  change l1Dist w (N • s) ≤ r * N at hw
  have ht := l1Dist_triangle u (N • s) w
  rw [l1Dist_comm (N • s) w] at ht
  omega

theorem pattern_measure_box_union_le (P : Measure (Config 1)) (N r : ℕ) (s : Vertex 1)
    (E : Vertex 1 → Set (Config 1)) {a : ℝ≥0∞}
    (h : ∀ x ∈ patBox N r s, P (E x) ≤ a) :
    P {ω | ∃ x ∈ patBox N r s, ω ∈ E x} ≤
      ENNReal.ofReal ((2 * ((r : ℝ) * N) + 1)^2) * a := by
  obtain ⟨S, hS, hcard⟩ := exists_finset_patBox N r s
  have heq : {ω | ∃ x ∈ patBox N r s, ω ∈ E x} = ⋃ x ∈ S, E x := by
    rw [← hS]
    ext ω
    simp only [mem_ofPred_eq, Finset.mem_coe, mem_iUnion]
    exact ⟨fun ⟨x, hx, hw⟩ => ⟨x, hx, hw⟩, fun ⟨x, hx, hw⟩ => ⟨x, hx, hw⟩⟩
  rw [heq]
  refine (measure_biUnion_finset_le _ _).trans ?_
  calc
    _ ≤ ∑ _x ∈ S, a := Finset.sum_le_sum fun x hx => h x (hS ▸ hx)
    _ = (S.card : ℝ≥0∞) * a := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := by
      rw [← ENNReal.ofReal_natCast]
      exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (by exact_mod_cast hcard)) a

theorem pattern_measure_box_pair_union_le (P : Measure (Config 1)) (N r : ℕ) (s : Vertex 1)
    (E : Vertex 1 → Vertex 1 → Set (Config 1)) {a : ℝ≥0∞}
    (h : ∀ x ∈ patBox N r s, ∀ y ∈ patBox N r s, P (E x y) ≤ a) :
    P {ω | ∃ x ∈ patBox N r s, ∃ y ∈ patBox N r s, ω ∈ E x y} ≤
      ENNReal.ofReal ((2 * ((r : ℝ) * N) + 1)^4) * a := by
  have hu := pattern_measure_box_union_le P N r s
    (fun x => {ω | ∃ y ∈ patBox N r s, ω ∈ E x y})
    (fun x hx => pattern_measure_box_union_le P N r s (E x) (h x hx))
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← pow_add] at hu
  exact hu

theorem pattern_eventually_box_poly_mul_exp_le (r : ℕ) {A d η : ℝ}
    (hA : 0 ≤ A) (hd : 0 < d) (hη : 0 < η) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      (2 * ((r : ℝ) * N) + 1)^4 * (A * Real.exp (-(d * N))) ≤ η := by
  have ht : Tendsto (fun n : ℝ => n^4 * Real.exp (-(d * n))) atTop (𝓝 0) := by
    simpa only [Real.rpow_natCast, neg_mul] using
      tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (4 : ℕ) d hd
  have ht' := (ht.const_mul ((2 * (r : ℝ) + 1)^4 * A)).comp tendsto_natCast_atTop_atTop
  rw [mul_zero] at ht'
  have he := ht'.eventually (gt_mem_nhds hη)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp he
  refine ⟨max 1 N₀, le_max_left _ _, fun N hN => ?_⟩
  have hN₁ : (1 : ℝ) ≤ N := by exact_mod_cast (le_max_left 1 N₀).trans hN
  have hbound : 2 * ((r : ℝ) * N) + 1 ≤ (2 * (r : ℝ) + 1) * N := by linarith
  calc
    _ ≤ ((2 * (r : ℝ) + 1) * N)^4 * (A * Real.exp (-(d * N))) := by
      gcongr
    _ = ((2 * (r : ℝ) + 1)^4 * A) * ((N : ℝ)^4 * Real.exp (-(d * N))) := by ring
    _ ≤ η := (hN₀ N ((le_max_right 1 N₀).trans hN)).le

/-- The probability of a cheap long walk in a box, using (1.21) for its endpoints. -/
theorem pattern_measure_exists_cheap_box_walk_le (G : Measure ℝ≥0)
    (δ D : ℝ) (hD : 0 < D)
    (h121 : ∀ (P : Measure (Config 1)) [IsProbabilityMeasure P], IsIIDWeights P G →
      ∀ u w : Vertex 1, P {ω | ∃ γ : (latticeGraph 1).Walk u w,
        (walkCost ω γ : ℝ) ≤ ((minWeight G : ℝ) + δ) * (l1Dist u w : ℝ)} ≤
          ENNReal.ofReal (Real.exp (-(D * (l1Dist u w : ℝ)))))
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P G)
    (N r k : ℕ) (hk : N ≤ k) (s : Vertex 1) :
    P {ω | ∃ u ∈ patBox N r s, ∃ w ∈ patBox N r s, k ≤ l1Dist u w ∧
        ∃ γ : (latticeGraph 1).Walk u w,
          (walkCost ω γ : ℝ) ≤ ((minWeight G : ℝ) + δ) * (l1Dist u w : ℝ)} ≤
      ENNReal.ofReal ((2 * ((r : ℝ) * N) + 1)^4 * Real.exp (-(D * N))) := by
  rw [ENNReal.ofReal_mul (by positivity)]
  refine pattern_measure_box_pair_union_le P N r s
    (fun u w => {ω | k ≤ l1Dist u w ∧ ∃ γ : (latticeGraph 1).Walk u w,
      (walkCost ω γ : ℝ) ≤ ((minWeight G : ℝ) + δ) * (l1Dist u w : ℝ)}) ?_
  intro u _ w _
  by_cases hd : k ≤ l1Dist u w
  · simp only [hd, true_and]
    apply (h121 P hP u w).trans
    apply ENNReal.ofReal_le_ofReal
    exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left
      (by exact_mod_cast hk.trans hd) hD.le))
  · rw [show {ω : Config 1 | k ≤ l1Dist u w ∧ ∃ γ : (latticeGraph 1).Walk u w,
        (walkCost ω γ : ℝ) ≤ ((minWeight G : ℝ) + δ) * (l1Dist u w : ℝ)} = ∅ by
      ext ω
      simp [hd]]
    rw [measure_empty]
    exact zero_le

end FPPCurvature
