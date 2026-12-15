/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Identity.Defs.Tests
public import LeanPool.FPPFluctuations.Curvature.Brownian.Defs.Response
import LeanPool.FPPFluctuations.Curvature.Found.Sample.Laws
import LeanPool.FPPFluctuations.Curvature.Identity.Whole.Probability
import LeanPool.FPPFluctuations.Curvature.Marks.Repair.Indices
import LeanPool.FPPFluctuations.Curvature.Marks.Strict.LayerBounds
import LeanPool.FPPFluctuations.Lattice.Scale
import Mathlib.Tactic.Linarith

/-! Simultaneous one-layer kernel bounds for rerouting near the cutoff. -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace FPPCurvature

open CurvatureVariance FPPLattice

private theorem strict_layer_test_card {k m : ℕ} {ζ : ℝ} (hk₂ : 2 ≤ k)
    (hζ : ζ < 1 / 100) (hm : m < 2 * respLayers ζ k) :
    (((Finset.range m) ×ˢ repairHeights (3 * (k ^ 20) ^ 2)).card : ℝ) ≤
      28 * ((k : ℝ) ^ 20) ^ (4 : ℝ) := by
  let L : ℕ := k ^ 19
  let n : ℕ := k ^ 20
  have hkr : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hn : (1 : ℝ) ≤ n := by simp only [n, Nat.cast_pow]; exact one_le_pow₀ hkr
  have hL : (1 : ℝ) ≤ L := by simp only [L, Nat.cast_pow]; exact one_le_pow₀ hkr
  have hL₀ : 0 < (L : ℝ) := zero_lt_one.trans_le hL
  have hN := whole_respLayers_bound hk₂ hζ
  have hm' : (m : ℝ) ≤ 2 * respLayers ζ k := by exact_mod_cast hm.le
  have hmL := mul_le_mul_of_nonneg_right hm' (le_of_lt hL₀)
  rw [Nat.cast_pow] at hmL
  have hnn : ((k : ℝ) ^ 20) ^ (101 / 100 : ℝ) ≤ ((k : ℝ) ^ 20) ^ (2 : ℕ) := by
    conv_rhs => rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ hkr) (by norm_num)
  have hmN : (m : ℝ) ≤ 4 * (n : ℝ) ^ 2 := by
    have hL' : 1 ≤ (k : ℝ) ^ 19 := one_le_pow₀ hkr
    have hh := (le_mul_of_one_le_right (Nat.cast_nonneg (α := ℝ) m) hL').trans
      (hmL.trans (hN.trans (mul_le_mul_of_nonneg_left hnn (by norm_num))))
    simpa only [n, Nat.cast_pow] using hh
  let S := (Finset.range m) ×ˢ repairHeights (3 * n ^ 2)
  change (S.card : ℝ) ≤ _
  simp only [S, Finset.card_product, Finset.card_range, repair_card_heights, Nat.cast_mul,
    Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
  have hr : ((k : ℝ) ^ 20) ^ (4 : ℝ) = ((k : ℝ) ^ 20) ^ (4 : ℕ) := by
    rw [← Real.rpow_natCast]
    norm_num
  rw [hr]
  have hn' : 1 ≤ (n : ℝ) ^ 2 := one_le_pow₀ hn
  have hc' : 2 * (3 * (n : ℝ) ^ 2) + 1 ≤ 7 * (n : ℝ) ^ 2 := by linarith only [hn']
  have hh := mul_le_mul hmN hc' (by positivity) (by positivity)
  refine hh.trans_eq ?_
  simp only [n, Nat.cast_pow]
  ring

/-- At every layer and bounded entrance height, the near-transverse crossings satisfy both
kernel bounds on a single measurable event. -/
theorem strict_layer_kernel_events
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (P : Measure (Config 1)) (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (A : ℝ) (hA : 0 ≤ A) (ζ : ℝ) (hζ : ζ < 1 / 100)
    (htests : ∃ c₁ uStar Cε B : ℝ, 0 < c₁ ∧ 0 < uStar ∧ 0 < Cε ∧ 0 < B ∧
      ∀ D A C₀ : ℝ, 0 < D → 0 ≤ A → 0 < C₀ → ∃ C : ℝ, 0 < C ∧ ∃ k₀ : ℕ,
        ∀ k ≥ k₀, ∀ t : ℝ, |t| ≤ 1 → ∀ {ι : Type} (S : Finset ι),
          (S.card : ℝ) ≤ C₀ * ((k : ℝ) ^ 20) ^ A →
          ∀ (i : ι → ℤ) (y : ι → ℤ) (field : ι → RSample → Config 1),
          (∀ j ∈ S, MeasurePreserving (field j) (sampleLaw F) P) →
          ∃ G : Set RSample, MeasurableSet G ∧
            sampleLaw F Gᶜ ≤ ENNReal.ofReal (C * ((k : ℝ) ^ 20) ^ (-D)) ∧
            ∀ ω ∈ G, ∀ j ∈ S,
              IntervalTests μ t ((y j : ℝ) - t * (i j * (k ^ 19))) (k ^ 19)
                (i j) (i j + 1) c₁ uStar (1 / 2) Cε (Real.log ((k : ℝ) ^ 20) ^ B) (field j ω))
    (hUdecay : ∃ γ C : ℝ, 0 < γ ∧ 0 < C ∧ ∀ t : ℝ, |t| ≤ 1 → ∀ s : ℝ,
      1 ≤ s → scaleU μ s t ≤ C * s ^ (-γ))
    (hKbound : ∃ p C : ℝ, 0 ≤ p ∧ 0 ≤ C ∧ ∀ t : ℝ, |t| ≤ 1 → ∀ s : ℝ, 1 ≤ s →
      ∀ y : ℝ, 0 ≤ profileK μ t s y ∧
        profileK μ t s y ≤ C * (1 + |y| / scaleW μ s t) ^ p * scaleR μ s t)
    (hprice : ∀ t : ℝ, |t| ≤ 1 → ∀ z : Vertex 1,
      kernelPrice μ t z = tangentLine μ t (deriv (slopeCost μ) t) z) :
    ∃ B' : ℝ, 0 < B' ∧ ∀ D : ℝ, 0 < D → ∃ C : ℝ, 0 < C ∧ ∃ k₀ : ℕ,
      ∀ k ≥ k₀, ∀ t : ℝ, |t| ≤ 1 → ∀ m : ℕ, m < 2 * respLayers ζ k →
      ∃ G : Set RSample, MeasurableSet G ∧
        sampleLaw F Gᶜ ≤ ENNReal.ofReal (C * ((k : ℝ) ^ 20) ^ (-D)) ∧ ∀ ω ∈ G,
          ∀ i : ℕ, i < m → ∀ y w : ℤ, |(y : ℝ)| ≤ 3 * ((k : ℝ) ^ 20) ^ 2 →
          |(w : ℝ) - y - t * (k : ℝ) ^ 19| ≤
            Real.log ((k : ℝ) ^ 20) ^ A * scaleW μ ((k : ℝ) ^ 19) t →
          ((-(Real.log ((k : ℝ) ^ 20) ^ B' * scaleR μ ((k : ℝ) ^ 19) t) : ℝ) : EReal) ≤
            layerKernel μ t (k ^ 19) i (primaryField ω) y w ∧
          layerKernel μ t (k ^ 19) i (primaryField ω) y w ≤
            ((Real.log ((k : ℝ) ^ 20) ^ B' * scaleR μ ((k : ℝ) ^ 19) t : ℝ) : EReal) := by
  obtain ⟨γ, C₁, hγ, hC₁, hscale⟩ := hUdecay
  obtain ⟨p, C₂, hp, hC₂, hprofile⟩ := hKbound
  obtain ⟨c₁, uStar, Cε, B, _, huStar, hCε, _, htests⟩ := htests
  obtain ⟨B', hB', kb, hbudget⟩ := strict_layer_budget (B := B) hA hCε.le hC₂ hp
  obtain ⟨ks, hshape⟩ := strict_layer_radius_le_length_mul μ A hγ hC₁ huStar hscale
  refine ⟨B', hB', ?_⟩
  intro D hD
  obtain ⟨C, hC, kt, htest⟩ := htests D 4 28 hD (by norm_num) (by norm_num)
  refine ⟨C, hC, max 2 (max kt (max kb ks)), ?_⟩
  intro k hk t ht m hm
  let L : ℕ := k ^ 19
  let n : ℕ := k ^ 20
  let S := (Finset.range m) ×ˢ repairHeights (3 * n ^ 2)
  have hk₂ : 2 ≤ k := (le_max_left 2 _).trans hk
  have hkr : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hL : (1 : ℝ) ≤ L := by simp only [L, Nat.cast_pow]; exact one_le_pow₀ hkr
  have hL₀ : 0 < (L : ℝ) := zero_lt_one.trans_le hL
  have hcard : (S.card : ℝ) ≤ 28 * ((k : ℝ) ^ 20) ^ (4 : ℝ) := strict_layer_test_card hk₂ hζ hm
  obtain ⟨G, hG, htail, hGtests⟩ := htest k (by omega) t ht S hcard
    (fun q => (q.1 : ℤ)) Prod.snd (fun _ => primaryField)
    (fun _ _ => measurePreserving_primaryField F hP)
  refine ⟨G, hG, htail, ?_⟩
  intro ω hω i hi y w hy hnear
  have hiy : (i, y) ∈ S := Finset.mem_product.mpr ⟨Finset.mem_range.mpr hi,
    repair_mem_heights.mpr (by simpa only [n, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow] using hy)⟩
  have htest' := hGtests ω hω (i, y) hiy
  have hQ : 0 ≤ scaleR μ L t := (FPPLattice.Provider.scaleR_spec μ hL₀ t).1.le
  have hkB : kb ≤ k := (le_max_left kb ks).trans
    ((le_max_right kt _).trans ((le_max_right 2 _).trans hk))
  have hkS : ks ≤ k := (le_max_right kb ks).trans
    ((le_max_right kt _).trans ((le_max_right 2 _).trans hk))
  have hshape'' := hnear.trans (hshape k hkS t ht)
  let A' := Real.log ((k : ℝ) ^ 20) ^ A
  let Z := Real.log ((k : ℝ) ^ 20) ^ B
  let M := Real.log ((k : ℝ) ^ 20) ^ B'
  have hshapeL : |(w : ℝ) - y - t * L| ≤ uStar * L := by
    simpa only [L, Nat.cast_pow] using hshape''
  have hnearL : |(w : ℝ) - y - t * L| ≤ A' * scaleW μ L t := by
    simpa only [L, Nat.cast_pow, A'] using hnear
  have htt : IntervalTests μ t ((y : ℝ) - t * ((i : ℤ) * L : ℝ)) L i (i + 1)
      c₁ uStar (1 / 2) Cε Z (primaryField ω) := by
    simpa only [Prod.fst, Prod.snd, L, Nat.cast_pow, Z] using htest'
  have h := strict_layerKernel_bounds (μ := μ) (L := L) (i := (i : ℤ)) (y := y) (w := w)
    (C := C₂) (p := p) (M := M) (A := A') hL₀ hQ htt hshapeL hnearL
    (hprofile t ht L hL _) (hprice t ht _) (hbudget k hkB) hC₂
  simpa only [L, Nat.cast_pow, M] using h

end FPPCurvature
