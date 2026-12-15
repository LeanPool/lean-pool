/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Useful.Pattern.Base.Basic
public import LeanPool.FPPFluctuations.Frozen.Lattice.Defs.MinWeight
import LeanPool.FPPFluctuations.Curvature.Useful.Pattern.ModB.Core
import LeanPool.FPPFluctuations.Curvature.Useful.Pattern.ModB.Lower
import LeanPool.FPPFluctuations.Curvature.Useful.Pattern.ModB.Walks
import LeanPool.FPPFluctuations.Lattice.RegPredictable.Heavy
import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Percolation.Weights.Levels

/-! The bounded-support modification for the mean single-edge pattern bound used in the strict
comparison of `planar.tex`, line 286. It adapts the typical-box and highway arguments in
Jacquet (arXiv:2204.02021v3, §3). See PF-4 in the upstream `lean/ledger/PLANAR-FINDINGS.md`. -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology BigOperators

namespace FPPCurvature

open CurvatureVariance CurvatureVariance.Infra.FPP FPPLattice
open SimpleGraph.Walk

theorem measure_Icc_minWeight_add_pos (G : Measure ℝ≥0) [IsProbabilityMeasure G] (δ' : ℝ≥0)
    (hδ' : 0 < δ') : 0 < G (Icc (minWeight G) (minWeight G + δ')) := by
  have hz : G (Iio (minWeight G)) = 0 :=
    AhlbergHoffman.Strict.Percolation.measure_Iio_weightEssInf G
  have ha : minWeight G < minWeight G + δ' := lt_add_of_pos_right _ hδ'
  have hpos : 0 < G (Iic (minWeight G + δ')) :=
    (ENNReal.toReal_pos_iff.mp (reg_measure_Iic_pos_of_minWeight_lt G ha)).1
  have hle := measure_union_le (μ := G) (Iio (minWeight G))
    (Icc (minWeight G) (minWeight G + δ'))
  rw [Iio_union_Icc_eq_Iic ha.le, hz, zero_add] at hle
  exact hpos.trans_le hle

theorem measure_Icc_pos_of_measure_Ioi_eq_zero (G : Measure ℝ≥0)
    {S M : ℝ≥0} (hS : G (Ioi S) = 0) (hM : 0 < G (Ici M)) : 0 < G (Icc M S) := by
  have hsub : Ici M ⊆ Icc M S ∪ Ioi S := by
    intro x hx
    by_cases h : x ≤ S
    · exact Or.inl ⟨hx, h⟩
    · exact Or.inr (lt_of_not_ge h)
  have hle := (measure_mono hsub : G (Ici M) ≤ G (Icc M S ∪ Ioi S)).trans
    (measure_union_le (Icc M S) (Ioi S))
  rw [hS, add_zero] at hle
  exact hM.trans_le hle

/-- The modification lemma (J1 Lemma 3.5 (i) for the one-edge pattern `{T(e) ≥ M}`, bounded
case): from a typical box crossed by a geodesic, lowering a highway and raising every other edge
of `B₂` makes every geodesic cross an edge of weight at least `M` in `B₂`. -/
theorem exists_heavyModification_bounded (G : Measure ℝ≥0) [IsProbabilityMeasure G]
    (S : ℝ≥0) (hS : G (Ioi S) = 0) (δ : ℝ) (hδ : 0 < δ) (M : ℝ≥0) (hM : 0 < G (Ici M))
    (hτ : 0 < minWeight G) :
    ∃ (δ' : ℝ≥0) (r₁ r₂ : ℕ), 0 < δ' ∧ 0 < G (Icc (minWeight G) (minWeight G + δ')) ∧
      0 < G (Icc M S) ∧ 1 ≤ r₁ ∧ r₁ < r₂ ∧
      ∀ (μ : PtNorm 1) (ε : ℝ) (r₃ r₄ N : ℕ), 2 * r₂ ≤ r₄ → 1 ≤ N →
      ∀ (s z : Vertex 1) (ω : Config 1), (0 : Vertex 1) ∉ patBox N r₂ s →
      z ∉ patBox N r₂ s → (∀ e, minWeight G ≤ ω e) →
      IsTypicalBox μ (minWeight G) δ ε N r₃ r₄ s ω →
      ∀ γ : (latticeGraph 1).Walk 0 z, walkCost ω γ = passageTime ω 0 z →
      (∃ x ∈ γ.support, x ∈ patBox N r₁ s) →
      ∃ low heavy : Finset (Edge 1), Disjoint low heavy ∧
        (↑(low ∪ heavy) : Set (Edge 1)) ⊆ edgesIn (patBox N r₂ s) ∧
        ∀ ξ : Config 1, (∀ e, minWeight G ≤ ξ e) →
          (∀ e ∈ low, ξ e ≤ minWeight G + δ') → (∀ e ∈ heavy, ξ e ∈ Icc M S) →
          AllGeodesicsHeavyIn M (patBox N r₂ s) z (replaceOn (low ∪ heavy) ξ ω) := by
  let τ := minWeight G
  let δ' := Real.toNNReal (δ / 2)
  have hδreal : (δ' : ℝ) = δ / 2 := Real.coe_toNNReal _ (by positivity)
  have hδ' : 0 < δ' := by
    apply NNReal.coe_pos.mp
    rw [hδreal]
    positivity
  let r₂ : ℕ := ⌈((S : ℝ) + 2 * τ + 2 * δ) / δ⌉₊ + 1
  have hcut : (S : ℝ) < δ * (r₂ : ℝ) - 2 * τ - 2 * δ := by
    have hceil : ((S : ℝ) + 2 * τ + 2 * δ) / δ ≤
        (⌈((S : ℝ) + 2 * τ + 2 * δ) / δ⌉₊ : ℝ) := Nat.le_ceil _
    have hmul := (div_le_iff₀ hδ).mp hceil
    dsimp only [r₂]
    push_cast
    linarith only [hmul, hδ, show
      δ * ((⌈((S : ℝ) + 2 * τ + 2 * δ) / δ⌉₊ : ℝ) + 1) =
        (⌈((S : ℝ) + 2 * τ + 2 * δ) / δ⌉₊ : ℝ) * δ + δ by ring]
  have hr₂ : 1 < r₂ := by
    have hnum : 0 < ((S : ℝ) + 2 * τ + 2 * δ) / δ := by positivity
    have hceil := hnum.trans_le (Nat.le_ceil (((S : ℝ) + 2 * τ + 2 * δ) / δ))
    have hnat : 0 < ⌈((S : ℝ) + 2 * τ + 2 * δ) / δ⌉₊ := by exact_mod_cast hceil
    dsimp [r₂]
    omega
  refine ⟨δ', 1, r₂, hδ', measure_Icc_minWeight_add_pos G δ' hδ',
    measure_Icc_pos_of_measure_Ioi_eq_zero G hS hM, le_rfl, hr₂, ?_⟩
  intro μ ε r₃ r₄ N hr₄ hN s z ω hzero hz hω hT γ hγ hcross
  obtain ⟨c, hc, hc₁⟩ := hcross
  have hcDist : l1Dist c (N • s) ≤ N := by
    change l1Dist c (N • s) ≤ 1 * N at hc₁
    simpa only [one_mul] using hc₁
  have hc₂ : c ∈ patBox N r₂ s :=
    hc₁.trans (Nat.mul_le_mul_right N hr₂.le)
  obtain ⟨u, v, p, q, r, hsplit, hu, hv, hcq, hp, hr⟩ :=
    exists_append_entry_exit (patBox N r₂ s) γ hc hc₂
  have huDist := l1Dist_eq_of_entry p hzero hu hp
  have hrev : ∀ w ∈ r.reverse.support, w ∈ patBox N r₂ s → w = v := by
    simpa only [support_reverse, List.mem_reverse] using hr
  have hvDist := l1Dist_eq_of_entry r.reverse hz hv hrev
  obtain ⟨π, hpath, hlen, hπB⟩ := exists_isPath_through_centre N r₂ s huDist hvDist
  let k := (r₂ - 1) * N
  have hNk : N ≤ k := by
    simpa only [one_mul] using Nat.mul_le_mul_right N (show 1 ≤ r₂ - 1 by omega)
  have hkr : k ≤ (r₄ - r₂) * N := Nat.mul_le_mul_right N (by omega)
  have hr₂₄ : r₂ ≤ r₄ := by omega
  have dist {a : Vertex 1} (ha : l1Dist a (N • s) = r₂ * N) : k ≤ l1Dist a c := by
    have htri := l1Dist_triangle a c (N • s)
    rw [ha] at htri
    dsimp only [k]
    rw [Nat.sub_mul, one_mul]
    omega
  have hτδ : 0 ≤ (τ : ℝ) + δ := by positivity
  have hleft := le_walkCost_of_isTypicalBox hT hτδ hr₂₄ hu (q.takeUntil c hcq)
    k hNk (dist huDist) hkr
  have hright := le_walkCost_of_isTypicalBox hT hτδ hr₂₄ hv (q.dropUntil c hcq).reverse
    k hNk (dist hvDist) hkr
  rw [walkCost_reverse] at hright
  have hq : 2 * ((τ : ℝ) + δ) * (k : ℝ) ≤ walkCost ω q := calc
    _ = ((τ : ℝ) + δ) * (k : ℝ) + ((τ : ℝ) + δ) * (k : ℝ) := by ring
    _ ≤ (walkCost ω (q.takeUntil c hcq) : ℝ) + (walkCost ω (q.dropUntil c hcq) : ℝ) :=
      add_le_add hleft hright
    _ = _ := by rw [← NNReal.coe_add, ← walkCost_append, q.take_spec hcq]
  have hπlen : ((π.length - 1 : ℕ) : ℝ) ≤ 2 * (r₂ : ℝ) * N := by
    have hlen' := (Nat.sub_le π.length 1).trans hlen
    exact_mod_cast (by simpa only [Nat.mul_assoc] using hlen' :
      π.length - 1 ≤ 2 * r₂ * N)
  have hkreal : (k : ℝ) = ((r₂ : ℝ) - 1) * N := by
    dsimp only [k]
    rw [Nat.cast_mul, Nat.cast_sub hr₂.le, Nat.cast_one]
  have hNreal : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hNcut : (S : ℝ) < (N : ℝ) * (δ * r₂ - 2 * τ - 2 * δ) := by
    have hs : (0 : ℝ) ≤ S := NNReal.coe_nonneg _
    calc
      (S : ℝ) < δ * r₂ - 2 * τ - 2 * δ := hcut
      _ = 1 * (δ * r₂ - 2 * τ - 2 * δ) := (one_mul _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right hNreal (hs.trans hcut.le)
  have hgap : ((π.length - 1 : ℕ) : ℝ≥0) * (τ + δ') + S < walkCost ω q := by
    apply NNReal.coe_lt_coe.mp
    simp only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_natCast, hδreal]
    have hτδhalf : 0 ≤ (τ : ℝ) + δ / 2 := by positivity
    calc
      _ ≤ (2 * (r₂ : ℝ) * N) * (τ + δ / 2) + S :=
        add_le_add_left (mul_le_mul_of_nonneg_right hπlen hτδhalf) _
      _ < 2 * ((τ : ℝ) + δ) * (k : ℝ) := by
        rw [hkreal]
        have hid : 2 * ((τ : ℝ) + δ) * (((r₂ : ℝ) - 1) * N) -
            (2 * (r₂ : ℝ) * N) * (τ + δ / 2) =
            (N : ℝ) * (δ * r₂ - 2 * τ - 2 * δ) := by ring
        linarith only [hid, hNcut]
      _ ≤ _ := hq
  exact exists_heavyModification_of_highway ω τ δ' M S hτ hω _ (finite_edgesIn_patBox N r₂ s)
    p q r (hsplit ▸ hγ) hp hr π hpath hπB hgap

end FPPCurvature
