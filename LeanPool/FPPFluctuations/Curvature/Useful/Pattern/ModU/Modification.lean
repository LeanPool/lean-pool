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
import LeanPool.FPPFluctuations.Curvature.Useful.Pattern.ModB.Modification
import LeanPool.FPPFluctuations.Curvature.Useful.Pattern.ModB.Walks
import LeanPool.FPPFluctuations.Curvature.Useful.Pattern.ModU.Geodesic
import Mathlib.Combinatorics.SimpleGraph.Walk.Traversal
import Mathlib.MeasureTheory.OuterMeasure.Basic

/-! The unbounded modification for the single-edge pattern at pl:286. The cost gap uses the
unbounded typical-box estimate at J1:1117–1120 and the deterministic ModB core. -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology BigOperators

namespace FPPCurvature

open CurvatureVariance CurvatureVariance.Infra.FPP FPPLattice
open SimpleGraph.Walk

/-- A positive upper tail contains a bounded interval of positive mass (J1:667–670). -/
theorem exists_measure_Icc_pos (G : Measure ℝ≥0) {M : ℝ≥0}
    (hM : 0 < G (Ici M)) : ∃ M' : ℝ≥0, M ≤ M' ∧ 0 < G (Icc M M') := by
  have hUnion : Ici M = ⋃ n : ℕ, Icc M (M + n) := by
    ext x
    constructor
    · intro hx
      obtain ⟨n, hn⟩ := exists_nat_ge x
      exact mem_iUnion.mpr ⟨n, hx, hn.trans le_add_self⟩
    · intro hx
      obtain ⟨n, hn⟩ := mem_iUnion.mp hx
      exact hn.1
  have hpos : ∃ n : ℕ, 0 < G (Icc M (M + n)) := by
    by_contra! h
    apply hM.ne'
    rw [hUnion]
    exact measure_iUnion_null fun n => le_antisymm (h n) zero_le
  obtain ⟨n, hn⟩ := hpos
  exact ⟨M + n, le_self_add, hn⟩

/-- The modification lemma for the unbounded branch of CV-COUNT (J1 Lemma 2.5 (i) for the
one-edge pattern `{T(e) ≥ M}`): it holds for every law; only the typical predicate differs. -/
theorem exists_heavyModification_unbounded (G : Measure ℝ≥0) [IsProbabilityMeasure G]
    (δ : ℝ) (hδ : 0 < δ) (M : ℝ≥0) (hM : 0 < G (Ici M)) (hτ : 0 < minWeight G) :
    ∃ (δ' M' : ℝ≥0) (r₁ r₂ : ℕ), 0 < δ' ∧ 0 < G (Icc (minWeight G) (minWeight G + δ')) ∧
      0 < G (Icc M M') ∧ 1 ≤ r₁ ∧ r₁ < r₂ ∧
      ∀ (a Θ : ℝ) (r₃ N : ℕ), 0 < a → r₂ < r₃ → 1 ≤ N →
      ∀ (s z : Vertex 1) (ω : Config 1), (0 : Vertex 1) ∉ patBox N r₂ s →
      z ∉ patBox N r₂ s → (∀ e, minWeight G ≤ ω e) →
      IsTypicalBoxU (minWeight G) δ a Θ N r₁ r₂ r₃ s ω →
      ∀ γ : (latticeGraph 1).Walk 0 z, walkCost ω γ = passageTime ω 0 z →
      (∃ x ∈ γ.support, x ∈ patBox N r₁ s) →
      ∃ low heavy : Finset (Edge 1), Disjoint low heavy ∧
        (↑(low ∪ heavy) : Set (Edge 1)) ⊆ edgesIn (patBox N r₂ s) ∧
        ∀ ξ : Config 1, (∀ e, minWeight G ≤ ξ e) →
          (∀ e ∈ low, ξ e ≤ minWeight G + δ') → (∀ e ∈ heavy, ξ e ∈ Icc M M') →
          AllGeodesicsHeavyIn M (patBox N r₂ s) z (replaceOn (low ∪ heavy) ξ ω) := by
  obtain ⟨M', _, hM'⟩ := exists_measure_Icc_pos G hM
  let τ := minWeight G
  let δ' := Real.toNNReal (δ / 2)
  have hδreal : (δ' : ℝ) = δ / 2 := Real.coe_toNNReal _ (by positivity)
  have hδ' : 0 < δ' := by
    apply NNReal.coe_pos.mp
    rw [hδreal]
    positivity
  let r₂ : ℕ := ⌈((M' : ℝ) + 2 * τ + 2 * δ) / δ⌉₊ + 1
  have hcut : (M' : ℝ) < δ * (r₂ : ℝ) - 2 * τ - 2 * δ := by
    have hceil : ((M' : ℝ) + 2 * τ + 2 * δ) / δ ≤
        (⌈((M' : ℝ) + 2 * τ + 2 * δ) / δ⌉₊ : ℝ) := Nat.le_ceil _
    have hmul := (div_le_iff₀ hδ).mp hceil
    dsimp only [r₂]
    push_cast
    linarith only [hmul, hδ, show
      δ * ((⌈((M' : ℝ) + 2 * τ + 2 * δ) / δ⌉₊ : ℝ) + 1) =
        (⌈((M' : ℝ) + 2 * τ + 2 * δ) / δ⌉₊ : ℝ) * δ + δ by ring]
  have hr₂ : 1 < r₂ := by
    have hnum : 0 < ((M' : ℝ) + 2 * τ + 2 * δ) / δ := by positivity
    have hceil := hnum.trans_le (Nat.le_ceil (((M' : ℝ) + 2 * τ + 2 * δ) / δ))
    have hnat : 0 < ⌈((M' : ℝ) + 2 * τ + 2 * δ) / δ⌉₊ := by exact_mod_cast hceil
    dsimp [r₂]
    omega
  refine ⟨δ', M', 1, r₂, hδ', measure_Icc_minWeight_add_pos G δ' hδ',
    hM', le_rfl, hr₂, ?_⟩
  intro a Θ r₃ N ha hr₃ hN s z ω hzero hz hω hT γ hγ hcross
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
  have dist {a : Vertex 1} (ha : l1Dist a (N • s) = r₂ * N) : k ≤ l1Dist a c := by
    have htri := l1Dist_triangle a c (N • s)
    rw [ha] at htri
    dsimp only [k]
    rw [Nat.sub_mul, one_mul]
    omega
  have hγsplit : walkCost ω (p.append (q.append r)) = passageTime ω 0 z := hsplit ▸ hγ
  let left := q.takeUntil c hcq
  let right := q.dropUntil c hcq
  have hqsplit : left.append right = q := q.take_spec hcq
  have hleftGeo : walkCost ω left = passageTime ω u c :=
    walkCost_eq_passageTime_of_append ω p left (right.append r) (by
      rwa [append_assoc left right r, hqsplit])
  have hrightGeo : walkCost ω right.reverse = passageTime ω v c := by
    rw [walkCost_reverse, passageTime_symm ω v c]
    exact walkCost_eq_passageTime_of_append ω (p.append left) right r (by
      rwa [← append_assoc p left (right.append r),
        append_assoc left right r, hqsplit])
  have hleft := le_walkCost_of_isTypicalBoxU hT ha hN hr₃ hu hc₂ (dist huDist) left hleftGeo
  have hright :=
    le_walkCost_of_isTypicalBoxU hT ha hN hr₃ hv hc₂ (dist hvDist) right.reverse hrightGeo
  have hτδ : 0 ≤ (τ : ℝ) + δ := by positivity
  have lower {w : Vertex 1} (hw : l1Dist w (N • s) = r₂ * N) :
      ((τ : ℝ) + δ) * (k : ℝ) ≤ ((τ : ℝ) + δ) * (l1Dist w c : ℝ) :=
    mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (dist hw)) hτδ
  rw [walkCost_reverse] at hright
  have hq : 2 * ((τ : ℝ) + δ) * (k : ℝ) ≤ walkCost ω q := calc
    _ = ((τ : ℝ) + δ) * (k : ℝ) + ((τ : ℝ) + δ) * (k : ℝ) := by ring
    _ ≤ (walkCost ω (q.takeUntil c hcq) : ℝ) + (walkCost ω (q.dropUntil c hcq) : ℝ) :=
      add_le_add ((lower huDist).trans hleft) ((lower hvDist).trans hright)
    _ = _ := by rw [← NNReal.coe_add, ← walkCost_append, q.take_spec hcq]
  have hπlen : ((π.length - 1 : ℕ) : ℝ) ≤ 2 * (r₂ : ℝ) * N := by
    have hlen' := (Nat.sub_le π.length 1).trans hlen
    exact_mod_cast (by simpa only [Nat.mul_assoc] using hlen' :
      π.length - 1 ≤ 2 * r₂ * N)
  have hkreal : (k : ℝ) = ((r₂ : ℝ) - 1) * N := by
    dsimp only [k]
    rw [Nat.cast_mul, Nat.cast_sub hr₂.le, Nat.cast_one]
  have hNreal : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hNcut : (M' : ℝ) < (N : ℝ) * (δ * r₂ - 2 * τ - 2 * δ) := by
    have hs : (0 : ℝ) ≤ M' := NNReal.coe_nonneg _
    calc
      (M' : ℝ) < δ * r₂ - 2 * τ - 2 * δ := hcut
      _ = 1 * (δ * r₂ - 2 * τ - 2 * δ) := (one_mul _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right hNreal (hs.trans hcut.le)
  have hgap : ((π.length - 1 : ℕ) : ℝ≥0) * (τ + δ') + M' < walkCost ω q := by
    apply NNReal.coe_lt_coe.mp
    simp only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_natCast, hδreal]
    have hτδhalf : 0 ≤ (τ : ℝ) + δ / 2 := by positivity
    calc
      _ ≤ (2 * (r₂ : ℝ) * N) * (τ + δ / 2) + M' :=
        add_le_add_left (mul_le_mul_of_nonneg_right hπlen hτδhalf) _
      _ < 2 * ((τ : ℝ) + δ) * (k : ℝ) := by
        rw [hkreal]
        have hid : 2 * ((τ : ℝ) + δ) * (((r₂ : ℝ) - 1) * N) -
            (2 * (r₂ : ℝ) * N) * (τ + δ / 2) =
            (N : ℝ) * (δ * r₂ - 2 * τ - 2 * δ) := by ring
        linarith only [hid, hNcut]
      _ ≤ _ := hq
  exact exists_heavyModification_of_highway ω τ δ' M M' hτ hω _ (finite_edgesIn_patBox N r₂ s)
    p q r hγsplit hp hr π hpath hπB hgap

end FPPCurvature
