/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Probability.Distributions.SetBernoulli
public import LeanPool.FPPFluctuations.Lattice.CorFill.TileWalk
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
import LeanPool.FPPFluctuations.Lattice.CorFill.Independence
import LeanPool.FPPFluctuations.Lattice.CorFill.Lower
import LeanPool.FPPFluctuations.Lattice.CorCoarse.Geometry
import Mathlib.Combinatorics.Pigeonhole

/-! Local marked tiles, finite-range dependence, and the tail for a fixed simple tile path. -/

@[expose] public section

open MeasureTheory Set Filter ProbabilityTheory
open scoped NNReal ENNReal Topology

namespace FPPLattice

open CurvatureVariance SimpleGraph

/-- A tile contains a strip vertex that fails the good-box conditions. -/
def corFillTileMark (P : Measure (Config 1)) (μ : PtNorm 1) (k N : ℤ)
    (ℓ r s : ℕ) (h u : ℝ) (t : ℤ × ℤ) : Set (Config 1) :=
  {ω | ∃ x : Vertex 1, corFillTile k ℓ x = t ∧ corInStrip k 0 N x ∧
    ¬corGood P μ k N x r s h u ω}

theorem corFillTile_mem_box {k : ℤ} {ℓ : ℕ} (hℓ : 0 < ℓ) {x : Vertex 1} {t : ℤ × ℤ}
    (ht : corFillTile k ℓ x = t) : x ∈ corBox k (corFillTileBase k ℓ t) ℓ := by
  subst t
  rw [mem_corBox_iff, corFillTileBase, corColumn_corVtx, corVtx_height]
  have hℓ' : (0 : ℤ) < ℓ := by exact_mod_cast hℓ
  have hc := Int.mul_ediv_add_emod (corColumn k x) ℓ
  have hj := Int.mul_ediv_add_emod (x.2 0) ℓ
  have hcl := Int.emod_nonneg (corColumn k x) hℓ'.ne'
  have hcu := Int.emod_lt_of_pos (corColumn k x) hℓ'
  have hjl := Int.emod_nonneg (x.2 0) hℓ'.ne'
  have hju := Int.emod_lt_of_pos (x.2 0) hℓ'
  dsimp only [corFillTile]
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem measurableSet_corFillTileMark (P : Measure (Config 1)) [SFinite P] (μ : PtNorm 1)
    (k N : ℤ) (ℓ r s : ℕ) (h u : ℝ) (t : ℤ × ℤ) :
    MeasurableSet (corFillTileMark P μ k N ℓ r s h u t) := by
  rw [show corFillTileMark P μ k N ℓ r s h u t =
    ⋃ x : Vertex 1, {ω | corFillTile k ℓ x = t ∧ corInStrip k 0 N x ∧
      ¬corGood P μ k N x r s h u ω} by ext ω; simp [corFillTileMark]]
  refine MeasurableSet.iUnion fun x => ?_
  by_cases hx : corFillTile k ℓ x = t ∧ corInStrip k 0 N x
  · simp only [hx.1, hx.2, true_and]
    exact (measurableSet_corGood P μ k N x r s h u).compl
  · simp [← and_assoc, hx]

theorem corFillTileMark_congr {P : Measure (Config 1)} {μ : PtNorm 1}
    {k N : ℤ} {ℓ r s : ℕ} {h u : ℝ} {t : ℤ × ℤ} {ω ξ : Config 1}
    (hℓ : 0 < ℓ) (hrs : r ≤ s)
    (he : ∀ e ∈ corInternalEdges (corBox k (corFillTileBase k ℓ t) (s + ℓ)), ω e = ξ e) :
    ω ∈ corFillTileMark P μ k N ℓ r s h u t ↔ ξ ∈ corFillTileMark P μ k N ℓ r s h u t := by
  have H (x : Vertex 1) (hx : corFillTile k ℓ x = t) :
      corGood P μ k N x r s h u ω ↔ corGood P μ k N x r s h u ξ := by
    apply corGood_congr hrs
    intro e hae
    apply he e
    intro z hz
    exact (corCoarse_radius_sub_le_add k (corFillTileBase k ℓ t) x z).trans
      (add_le_add (hae.2 z hz) (corFillTile_mem_box hℓ hx))
  simp only [corFillTileMark, mem_ofPred_eq]
  exact exists_congr fun x => and_congr_right fun hx => and_congr_right fun _ => not_congr (H x hx)

theorem corFill_measure_tileMark_le (P : Measure (Config 1)) (μ : PtNorm 1)
    {k N : ℤ} {ℓ r s : ℕ} {h u : ℝ} (t : ℤ × ℤ) (hℓ : 0 < ℓ) {a : ℝ≥0∞}
    (ha : ∀ x : Vertex 1, corInStrip k 0 N x → P {ω | ¬corGood P μ k N x r s h u ω} ≤ a) :
    P (corFillTileMark P μ k N ℓ r s h u t) ≤ ENNReal.ofReal ((2 * (ℓ : ℝ) + 1)^2) * a := by
  let E (x : Vertex 1) := {ω | corInStrip k 0 N x ∧ ¬corGood P μ k N x r s h u ω}
  have hsub : corFillTileMark P μ k N ℓ r s h u t ⊆
      {ω | ∃ x ∈ corBox k (corFillTileBase k ℓ t) ℓ, ω ∈ E x} := by
    rintro ω ⟨x, ht, hs, hg⟩
    exact ⟨x, corFillTile_mem_box hℓ ht, hs, hg⟩
  refine (measure_mono hsub).trans (corFill_measure_box_union_le P _ _ _ E fun x _ => ?_)
  by_cases hs : corInStrip k 0 N x
  · simpa only [E, hs, true_and] using ha x hs
  · simp [E, hs]

private theorem corFill_abs_le_of_same_tile_color {a b d q : ℤ} (hd : 0 < d)
    (hcolor : a % d = b % d) (hab : |b - a| ≤ q) (hq : q < d) : a = b := by
  have ha := Int.mul_ediv_add_emod a d
  have hb := Int.mul_ediv_add_emod b d
  have heq : b - a = d * (b / d - a / d) := by nlinarith only [ha, hb, hcolor]
  rw [heq, abs_mul, abs_of_pos hd] at hab
  by_contra hne
  have hquot : b / d ≠ a / d := by
    intro h
    rw [h, sub_self, mul_zero] at heq
    exact hne (sub_eq_zero.mp heq).symm
  have h₁ : 1 ≤ |b / d - a / d| := by
    have := abs_pos.mpr (sub_ne_zero.mpr hquot)
    omega
  have h₂ := mul_le_mul_of_nonneg_left h₁ hd.le
  linarith

private theorem corFill_color_separation {k : ℤ} {ℓ K' : ℕ} (hℓ : 0 < ℓ)
    {t v : ℤ × ℤ} (hne : t ≠ v)
    (h₁ : t.1 % (2 * (K' : ℤ) + 3) = v.1 % (2 * (K' : ℤ) + 3))
    (h₂ : t.2 % (2 * (K' : ℤ) + 3) = v.2 % (2 * (K' : ℤ) + 3)) :
    Disjoint (corInternalEdges (corBox k (corFillTileBase k ℓ t) (K' * ℓ + ℓ)))
      (corInternalEdges (corBox k (corFillTileBase k ℓ v) (K' * ℓ + ℓ))) := by
  refine Set.disjoint_left.mpr fun e ht hv => ?_
  let x := (e : Sym2 (Vertex 1)).out.1
  have hx : x ∈ (e : Sym2 (Vertex 1)) := Sym2.out_fst_mem _
  have hsym (p : Vertex 1) (r : ℕ) (hp : x ∈ corBox k p r) : p ∈ corBox k x r := by
    obtain ⟨hl, hu, hb, hu'⟩ := (mem_corBox_iff ..).mp hp
    exact (mem_corBox_iff ..).mpr ⟨by omega, by omega, by omega, by omega⟩
  have hb := corCoarse_chord_radius_le (hsym _ _ (ht x hx)) (hsym _ _ (hv x hx))
  have hℓ' : (0 : ℤ) < ℓ := by exact_mod_cast hℓ
  have hcoord (a b : ℤ) (h : ((ℓ : ℤ) * b - (ℓ : ℤ) * a).natAbs ≤ 2 * (K' * ℓ + ℓ)) :
      |b - a| ≤ 2 * (K' : ℤ) + 2 := by
    have h' : (↑((ℓ : ℤ) * b - (ℓ : ℤ) * a).natAbs : ℤ) ≤ ↑(2 * (K' * ℓ + ℓ)) := by
      exact_mod_cast h
    rw [Int.natCast_natAbs, ← mul_sub, abs_mul, abs_of_pos hℓ'] at h'
    apply le_of_mul_le_mul_left _ hℓ'
    push_cast at h'
    linarith only [h']
  have hh₁ := (le_max_left ..).trans hb
  have hh₂ := (le_max_right ..).trans hb
  have hh₁' := hcoord t.1 v.1 (by simpa only [corFillTileBase, corColumn_sub, corColumn_corVtx]
    using hh₁)
  have hh₂' := hcoord t.2 v.2 (by simpa only [corFillTileBase, Prod.snd_sub, Pi.sub_apply,
    corVtx_height] using hh₂)
  exact hne (Prod.ext (corFill_abs_le_of_same_tile_color (by positivity) h₁ hh₁' (by omega))
    (corFill_abs_le_of_same_tile_color (by positivity) h₂ hh₂' (by omega)))

theorem corFill_measure_tile_path_le (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) {k N : ℤ} {ℓ K K' : ℕ} {h u v : ℝ}
    (hℓ : 0 < ℓ) (hK : K ≤ K') (hv : 0 ≤ v)
    (hmark : ∀ t, P (corFillTileMark P μ k N ℓ (K * ℓ) (K' * ℓ) h u t) ≤
      ENNReal.ofReal (Real.exp (-v)))
    {t w : ℤ × ℤ} (γ : corFillTileGraph.Walk t w) (hγ : γ.IsPath) :
    P {ω | ∀ t ∈ γ.support, ω ∈ corFillTileMark P μ k N ℓ (K * ℓ) (K' * ℓ) h u t} ≤
      ENNReal.ofReal (Real.exp (-(v * ((γ.length + 1 : ℝ) / (2 * K' + 3)^2)))) := by
  classical
  let D := 2 * K' + 3
  let color (t : ℤ × ℤ) := (t.1 % (D : ℤ), t.2 % (D : ℤ))
  let C := (Finset.Ico (0 : ℤ) D ×ˢ Finset.Ico (0 : ℤ) D : Finset (ℤ × ℤ))
  let S := γ.support.toFinset
  have hD : 0 < D := by dsimp [D]; omega
  have hD' : (0 : ℤ) < D := by exact_mod_cast hD
  have hcard : S.card = γ.length + 1 := by
    rw [List.toFinset_card_of_nodup hγ.support_nodup, Walk.length_support]
  have hC : C.card = D ^ 2 := by simp [C, Finset.card_product, Int.card_Ico, sq]
  have hmap (z : ℤ × ℤ) : color z ∈ C := by
    exact Finset.mem_product.mpr
      ⟨Finset.mem_Ico.mpr ⟨Int.emod_nonneg _ hD'.ne', Int.emod_lt_of_pos _ hD'⟩,
       Finset.mem_Ico.mpr ⟨Int.emod_nonneg _ hD'.ne', Int.emod_lt_of_pos _ hD'⟩⟩
  let q := γ.length / D ^ 2
  obtain ⟨j, _, hj⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (f := color) (s := S) (t := C) (fun z _ => hmap z)
    (show C.card * q < S.card by rw [hC, hcard]; exact Nat.lt_succ_of_le (Nat.mul_div_le ..))
  let W := S.filter fun z => color z = j
  let E (z : W) := corFillTileMark P μ k N ℓ (K * ℓ) (K' * ℓ) h u z.val
  let A (z : W) := corInternalEdges (corBox k (corFillTileBase k ℓ z.val) (K' * ℓ + ℓ))
  have hdis : Pairwise fun (x y : W) => Disjoint (A x) (A y) := by
    intro x y hxy
    have heq : color x.val = color y.val :=
      (Finset.mem_filter.mp x.property).2.trans (Finset.mem_filter.mp y.property).2.symm
    have h₁ := congrArg Prod.fst heq
    have h₂ := congrArg Prod.snd heq
    apply corFill_color_separation hℓ (fun h => hxy (Subtype.ext h))
    · simpa only [color, D, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using h₁
    · simpa only [color, D, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using h₂
  have hindep := corFill_iIndepSet_of_local F P hP A hdis E
    (fun z => measurableSet_corFillTileMark ..)
    (fun z _ _ he => corFillTileMark_congr hℓ (Nat.mul_le_mul_right ℓ hK) he)
  have hsub : {ω | ∀ z ∈ γ.support, ω ∈ corFillTileMark P μ k N ℓ (K * ℓ) (K' * ℓ) h u z} ⊆
      ⋂ z ∈ (Finset.univ : Finset W), E z := by
    intro ω hω
    refine mem_iInter₂.mpr fun z _ => hω z.val ?_
    exact List.mem_toFinset.mp (Finset.mem_filter.mp z.property).1
  refine (measure_mono hsub).trans ?_
  rw [hindep.meas_biInter]
  refine (Finset.prod_le_prod (fun z _ => hmark z.val)).trans ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe, ← ENNReal.ofReal_pow (Real.exp_nonneg
    _),
    ← Real.exp_natCast_mul]
  apply ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
  have hNat : γ.length + 1 ≤ D ^ 2 * W.card := by
    have h₁ : γ.length < (q + 1) * D ^ 2 :=
      (Nat.div_lt_iff_lt_mul (by positivity)).mp (Nat.lt_succ_self q)
    exact (Nat.succ_le_of_lt h₁).trans (Nat.mul_le_mul_right (D ^ 2) (Nat.succ_le_of_lt hj))
      |>.trans_eq (mul_comm ..)
  have hreal : (γ.length + 1 : ℝ) / (2 * K' + 3)^2 ≤ (W.card : ℝ) := by
    apply (div_le_iff₀ (by positivity)).mpr
    have hn' : ((γ.length + 1 : ℕ) : ℝ) ≤ ((D ^ 2 * W.card : ℕ) : ℝ) := by exact_mod_cast hNat
    simpa only [D, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat,
      mul_comm] using hn'
  have := mul_le_mul_of_nonneg_left hreal hv
  linarith

end FPPLattice
