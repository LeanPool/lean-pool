/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Probability.Distributions.SetBernoulli
public import LeanPool.FPPFluctuations.Lattice.ScPen.Defs
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Lattice.WalkCost
public import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Translation
import LeanPool.FPPFluctuations.Lattice.ScTight.TestWalk
import LeanPool.FPPFluctuations.Lattice.ScTight.Minimum
import LeanPool.FPPFluctuations.Lattice.Strip.Fields
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.Geodesics.Basic

/-! Local strip coordinates, translations, and the trimming comparison at actual cut heights. -/

public section

namespace FPPLattice

open CurvatureVariance CurvatureVariance.Infra.FPP Set
open scoped ENNReal

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- The origin of a translated strip, with the vertical coordinate rounded down. -/
@[expose] noncomputable def scCentralOrigin (c : ScStripFrame) (N l : ℕ) : Vertex 1 :=
  vtx (l * N : ℕ) ⌊c.t * (l * N : ℕ)⌋

theorem sc_central_penalized_translate (c : ScStripFrame) (μ : PtNorm 1)
    (o : Vertex 1) (N : ℕ) (φ : Fin 2 → ℝ → ℝ) (ω : Config 1) (z : Plane) :
    c.penalized μ 0 N φ (translate o ω) z = c.penalized μ o N φ ω z := by
  have hp (i j : ℤ) :
      c.penaltyPair μ 0 N φ (translate o ω) z i j = c.penaltyPair μ o N φ ω z i j := by
    simp only [ScStripFrame.penaltyPair, ScStripFrame.stripKernel, Prod.fst_zero, zero_add,
      stripTime_translate, add_comm o]
    rw [add_comm (N : ℤ) o.1]
  simp only [ScStripFrame.penalized, hp]

/-- Compact set of centers with both coordinates in the same interval. -/
@[expose] def scCentralWindow (L : ℝ) : Set Plane :=
  WithLp.toLp 2 '' (univ.pi fun _ : Fin 2 => Icc (-L) L)

theorem sc_central_window_isCompact (L : ℝ) : IsCompact (scCentralWindow L) :=
  (isCompact_univ_pi fun _ => isCompact_Icc).image (PiLp.continuous_toLp 2 _)

theorem sc_central_window_mem (L a b : ℝ) (ha : |a| ≤ L) (hb : |b| ≤ L) :
    WithLp.toLp 2 (![a, b] : Fin 2 → ℝ) ∈ scCentralWindow L := by
  refine ⟨_, mem_univ_pi.mpr fun i => ?_, rfl⟩
  fin_cases i
  · exact abs_le.mp ha
  · exact abs_le.mp hb

/-- The uniform bad event in the trimming estimate for one translated strip. -/
@[expose] noncomputable def scCentralTrimBad (c : ScStripFrame) (μ : PtNorm 1) (o : Vertex 1)
    (N : ℕ) (φ : Fin 2 → ℝ → ℝ) (D : ℕ) (C : ℝ) : Set (Config 1) :=
  {ω | ∃ (i j : ℤ) (p : (latticeGraph 1).Walk (o + vtx 0 i) (o + vtx N j)),
    (∀ q ∈ p.support, |((q - o).1 : ℝ)| ≤ (2 + (c.n : ℝ)) ^ D ∧
      |((q - o).2 0 : ℝ)| ≤ (2 + (c.n : ℝ)) ^ D) ∧
    ∃ z : Plane,
      ((c.reduced μ (o + vtx 0 i) (o + vtx N j) (walkCost ω p : ℝ) +
        φ 0 (c.startHeight μ i - z 0) + φ 1 (c.endHeight μ N j - z 1) +
        C * Real.log (2 + c.n) ^ 2 / c.Q : ℝ) : EReal) < c.penalized μ o N φ ω z}

private theorem sc_central_column_vertex (o u : Vertex 1) (a : ℤ)
    (h : u.1 = o.1 + a) : o + vtx a (u.2 0 - o.2 0) = u := by
  apply Prod.ext h.symm
  funext l
  have hl : l = 0 := Subsingleton.elim _ _
  subst l
  change o.2 0 + (u.2 0 - o.2 0) = u.2 0
  omega

theorem sc_central_piece_lower (c : ScStripFrame) (μ : PtNorm 1) (N l D : ℕ)
    (φ : Fin 2 → ℝ → ℝ) (ω : Config 1) (H : ℝ → ℝ)
    (L C η : ℝ) (hw : 1 ≤ c.width μ)
    (htrim : ω ∉ scCentralTrimBad c μ (scCentralOrigin c N l) N φ D C)
    (hfield : ∀ z ∈ scCentralWindow (L + 1),
      ((H (z 1 - z 0) - η : ℝ) : EReal) ≤ c.penalized μ (scCentralOrigin c N l) N φ ω z)
    {u v : Vertex 1} (p : (latticeGraph 1).Walk u v)
    (hu : u.1 = (l * N : ℕ)) (hv : v.1 = ((l + 1) * N : ℕ))
    (hU : |scCoordY c.t (c.width μ) u| ≤ L)
    (hV : |scCoordY c.t (c.width μ) v| ≤ L)
    (hbox : ∀ q ∈ p.support,
      |((q - scCentralOrigin c N l).1 : ℝ)| ≤ (2 + (c.n : ℝ)) ^ D ∧
      |((q - scCentralOrigin c N l).2 0 : ℝ)| ≤ (2 + (c.n : ℝ)) ^ D) :
    H (scCoordY c.t (c.width μ) v - scCoordY c.t (c.width μ) u) -
      (η + (φ 0 0 + φ 1 0) + C * Real.log (2 + c.n) ^ 2 / c.Q) ≤
        c.reduced μ u v (walkCost ω p : ℝ) := by
  let o := scCentralOrigin c N l
  let i := u.2 0 - o.2 0
  let j := v.2 0 - o.2 0
  let a := c.startHeight μ i
  let b := c.endHeight μ N j
  let z : Plane := WithLp.toLp 2 ![a, b]
  let e := (c.t * (l * N : ℕ) - (⌊c.t * (l * N : ℕ)⌋ : ℝ)) / c.width μ
  have he : |e| ≤ 1 := by
    dsimp only [e]
    rw [abs_div, abs_of_pos (c.sc_tight_width_pos μ), div_le_iff₀ (c.sc_tight_width_pos μ), one_mul,
      abs_sub_comm]
    exact (sc_tight_round_dist _).trans hw
  have ha : a = scCoordY c.t (c.width μ) u + e := by
    change ((u.2 0 - o.2 0 : ℤ) : ℝ) / c.width μ =
      ((u.2 0 : ℝ) - c.t * u.1) / c.width μ + e
    rw [hu, Int.cast_sub, Int.cast_natCast, ← add_div]
    simp only [o, scCentralOrigin, vtx]
    congr 1
    ring
  have hb : b = scCoordY c.t (c.width μ) v + e := by
    change (((v.2 0 - o.2 0 : ℤ) : ℝ) - c.t * N) / c.width μ =
      ((v.2 0 : ℝ) - c.t * v.1) / c.width μ + e
    rw [hv, Int.cast_sub, Int.cast_natCast, ← add_div]
    simp only [o, scCentralOrigin, vtx, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    congr 1
    ring
  have hz : z ∈ scCentralWindow (L + 1) :=
    sc_central_window_mem _ _ _
      (ha ▸ (abs_add_le _ _).trans (add_le_add hU he) : |a| ≤ L + 1)
      (hb ▸ (abs_add_le _ _).trans (add_le_add hV he) : |b| ≤ L + 1)
  have hz₀ : z 0 = a := rfl
  have hz₁ : z 1 = b := rfl
  have hdiff : z 1 - z 0 = scCoordY c.t (c.width μ) v - scCoordY c.t (c.width μ) u := by
    rw [hz₀, hz₁, ha, hb]
    ring
  have hfield' := hfield z hz
  rw [hdiff] at hfield'
  have hui : o + vtx 0 i = u := sc_central_column_vertex o u 0 (by simpa [o, scCentralOrigin,
    vtx] using hu)
  have hvj : o + vtx N j = v := sc_central_column_vertex o v N (by
    simp only [o, scCentralOrigin, vtx] at *
    rw [hv]
    push_cast
    ring)
  let p' := p.copy hui.symm hvj.symm
  have hp' : walkCost ω p' = walkCost ω p := by simp only [p',
    CurvatureVariance.Infra.Geodesics.walkCost_copy]
  have hb' : ∀ q ∈ p'.support, |((q - o).1 : ℝ)| ≤ (2 + (c.n : ℝ)) ^ D ∧
      |((q - o).2 0 : ℝ)| ≤ (2 + (c.n : ℝ)) ^ D := by simpa [p'] using hbox
  have ht := le_of_not_gt (fun h => htrim ⟨i, j, p', hb', z, h⟩)
  rw [hp', hui, hvj, hz₀, hz₁, show c.startHeight μ i - a = 0 from sub_self _,
    show c.endHeight μ N j - b = 0 from sub_self _] at ht
  have h := EReal.coe_le_coe_iff.mp (hfield'.trans ht)
  linarith only [h]

end FPPLattice
