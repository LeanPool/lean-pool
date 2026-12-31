/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.PowPinCore
public import LeanPool.FPPFluctuations.Lattice.PowTest.Defs
public import LeanPool.FPPFluctuations.Lattice.Dual.Support
public import Mathlib.Analysis.Calculus.Deriv.Basic
import LeanPool.FPPFluctuations.Lattice.PowPatch.Chords
import LeanPool.FPPFluctuations.Lattice.PowPatch.ExitCost
import LeanPool.FPPFluctuations.Lattice.PowPatch.LocalEstimates
import LeanPool.FPPFluctuations.Lattice.Contact.PlanarCosts
import LeanPool.FPPFluctuations.Lattice.StripCompare.Crossing
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Walks

/-! A rounded terminal competitor bounds the supporting-functional deficit on long chords. -/

public section

open scoped NNReal ENNReal

namespace FPPLattice

open CurvatureVariance CurvatureVariance.Infra.FPP SimpleGraph

/-- Uniform macroscopic support control once the route lies in a fixed multiple of its width
about the regular center. -/
theorem pow_direct_exists_macroscopic_gap (μ : PtNorm 1)
    (hC1 : IsC1HolderOnCircle μ (1 / 4))
    (A a B δ : ℝ) (hA : 0 < A) (ha : 0 < a) (hB : 1 ≤ B) (hδ : 0 < δ) :
    ∃ η M : ℝ, 0 < η ∧ 1 ≤ M ∧ ∀ {n K : ℕ} {l t : ℝ} {ω : Config 1}
      {f : ℤ → ℝ} {k y : ℤ} {γ : (latticeGraph 1).Walk (vtx 0 k) (vtx n y)} {j : ℕ},
      2 ≤ n → M ≤ (n : ℝ) → l ≤ n →
      PowRegularFrom μ n (γ.getVert j) K A a l ω → |t| ≤ 3 / 2 →
      (∀ a b : ℤ, |f a - f b + deriv (slopeCost μ) t * ((a : ℝ) - b)| ≤ 2 * η * |(a : ℝ) - b|) →
      PowNearTerminal n ω f k y γ 3 →
      (∀ i : ℕ, ‖point (γ.getVert i) - point (γ.getVert j)‖ ≤ B * n) →
      ∀ i : ℕ,
        let v := point (γ.getVert (max i j)) - point (γ.getVert (min i j))
        μ.val v - fderiv ℝ (fun w => μ.val w) (pt2 1 t) v ≤ δ * n := by
  let d := min (1 / (450 * B)) (δ / (192 * A * B))
  let η := δ / (200 * B)
  let C := μ.val (pt2 0 1) + 3
  have hB₀ : 0 < B := zero_lt_one.trans_le hB
  have hd : 0 < d := lt_min (by positivity) (by positivity)
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨M₁, hM₁, hcost⟩ := powPatch_exit_reduced_cost_le μ hC1 A a d 2 hA ha hd
  obtain ⟨M₂, _, hlocal⟩ := powPatch_local_estimates A a d hA ha hd
  let M := max M₁ (max M₂ (2 * C / δ))
  refine ⟨η, M, hη, hM₁.trans (le_max_left _ _), ?_⟩
  intro n K l t ω f k y γ j hn hMn hl hreg ht hpen hnear hbox i
  let x := γ.getVert j
  let S := B * (n : ℝ)
  let L := fderiv ℝ (fun w => μ.val w) (pt2 1 t)
  have hN : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  have hNS : (n : ℝ) ≤ S := le_mul_of_one_le_left hN hB
  have hs : InStrip 0 n (vtx 0 k) := ⟨le_rfl, Int.natCast_nonneg n⟩
  have hx : InStrip 0 n x :=
    contact_support_inStrip γ hnear.1 hs (Walk.getVert_mem_support γ j)
  have hS₀ : 0 ≤ S := hN.trans hNS
  have hface : (n : ℝ) - x.1 ≤ 10 * S := by
    have hh : 0 ≤ (x.1 : ℝ) := by exact_mod_cast hx.1
    linarith only [hh, hNS, hS₀]
  have hstart : ‖point (vtx 0 k) - point x‖ ≤ S := by simpa only [Walk.getVert_zero] using hbox 0
  have hend : ‖point (vtx n y) - point x‖ ≤ S := by
    simpa only [Walk.getVert_length] using hbox γ.length
  have hy : |(y : ℝ) - (γ.getVert 0).2 0| ≤ 2 * S := by
    have hh := (stripCompare_abs_snd_le_norm (point (vtx n y) - point (vtx 0 k))).trans
      (norm_sub_le_norm_sub_add_norm_sub (point (vtx n y)) (point x) (point (vtx 0 k)))
    rw [norm_sub_rev (point x)] at hh
    change |(y : ℝ) - k| ≤ _ at hh
    rw [Walk.getVert_zero]
    exact hh.trans (by linarith only [hstart, hend])
  have hdwidth : 450 * d * B ≤ 1 := by
    have hh := (le_div_iff₀ (by positivity : 0 < 450 * B)).mp
      (show d ≤ 1 / (450 * B) from min_le_left _ _)
    linarith only [hh]
  have hwidth : 450 * d * S ≤ (n : ℝ) := by
    simpa only [S, mul_assoc, one_mul] using mul_le_mul_of_nonneg_right hdwidth hN
  have hM₁S := (le_max_left M₁ (max M₂ (2 * C / δ))).trans (hMn.trans hNS)
  have hM₂S : M₂ ≤ S := (le_max_left _ _).trans ((le_max_right M₁ _).trans (hMn.trans hNS))
  have hlS := hl.trans hNS
  have hcost' := hcost (r := 0) hn hx hreg hM₁S hlS hface
    (show ‖point (γ.getVert 0) - point x‖ ≤ 5 * S by linarith only [hbox 0, hS₀])
    ht hη.le hwidth hy hpen hnear
  have htotal : (walkCost ω γ : ℝ) - L (point (vtx n y) - point (vtx 0 k)) ≤
      C + 45 * A * d * S + (2 * η) * (25 * S) := by
    simp only [Walk.drop_zero, walkCost, Walk.darts_copy, Walk.getVert_zero] at hcost' ⊢
    change _ - L _ ≤ _ at hcost'
    dsimp [C]
    linarith only [hcost']
  have ht₀ : pt2 1 t ≠ 0 := by
    intro ht'
    have h := congrArg (fun w : Pt 1 => w.fst) ht'
    change (1 : ℝ) = 0 at h
    exact one_ne_zero h
  have hL : ∀ w, L w ≤ μ.val w := fderiv_apply_le_norm μ ht₀ (hC1.1 _ ht₀)
  have hf {u v : Vertex 1} (hu : ‖point u - point x‖ ≤ S) (hv : ‖point v - point x‖ ≤ S) :
      |(passageTime ω u v : ℝ) - μ.val (point v - point u)| ≤ A * d * S :=
    (hlocal hx hreg hM₂S hlS hu hv).1
  let q := min i j
  let r := max i j
  have hprep := (abs_le.mp (hf hstart (hbox q))).1
  have hprepass : (passageTime ω (vtx 0 k) (γ.getVert q) : ℝ) ≤ walkCost ω (γ.take q) :=
    NNReal.coe_le_coe.mpr (passageTime_le_walkCost ω (γ.take q))
  have hsplit : (walkCost ω γ : ℝ) = (walkCost ω (γ.take q) : ℝ) + walkCost ω (γ.drop q) := by
    rw [← NNReal.coe_add, ← walkCost_append, γ.append_take_drop_eq]
  have hlin : L (point (vtx n y) - point (vtx 0 k)) =
      L (point (γ.getVert q) - point (vtx 0 k)) + L (point (vtx n y) - point (γ.getVert q)) := by
    rw [← map_add]
    congr 1
    abel
  have hsuff : (walkCost ω (γ.drop q) : ℝ) - L (point (vtx n y) - point (γ.getVert q)) ≤
      C + 45 * A * d * S + (2 * η) * (25 * S) + A * d * S := by
    linarith only [htotal, hprep, hprepass, hsplit, hlin, hL (point (γ.getVert q) - point (vtx 0
    k))]
  have hgap := powPatch_support_gap_of_suffix @hf γ
    (show q ≤ r from le_trans (min_le_left _ _) (le_max_left _ _))
    (hbox q) (hbox r) hend L hL hsuff
  have hsmall : 48 * A * d * B ≤ δ / 4 := by
    have hh := (le_div_iff₀ (by positivity : 0 < 192 * A * B)).mp
      (show d ≤ δ / (192 * A * B) from min_le_right _ _)
    linarith only [hh]
  have heta : (2 * η) * (25 * B) = δ / 4 := by dsimp [η]; field_simp; ring
  have hC : C ≤ δ / 2 * (n : ℝ) := by
    have hh := (div_le_iff₀ hδ).mp
      ((le_max_right M₂ (2 * C / δ)).trans ((le_max_right M₁ _).trans hMn))
    linarith only [hh]
  have hsmall' := mul_le_mul_of_nonneg_right hsmall hN
  have heta' := congrArg (fun x : ℝ => x * (n : ℝ)) heta
  dsimp only [S] at hgap
  dsimp only [q, r] at hgap
  nlinarith only [hgap, hsmall', heta', hC]

end FPPLattice
