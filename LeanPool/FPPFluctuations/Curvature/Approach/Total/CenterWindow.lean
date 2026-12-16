/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Identity.Defs.Tests
public import LeanPool.FPPFluctuations.Curvature.Approach.Defs.Encounter
public import LeanPool.FPPFluctuations.Curvature.Approach.Total.Grid
import LeanPool.FPPFluctuations.Curvature.Approach.Total.Center
import LeanPool.FPPFluctuations.Curvature.Approach.Total.Move
import LeanPool.FPPFluctuations.Curvature.Approach.Total.Walks
import LeanPool.FPPFluctuations.Curvature.Found.Layers.Walks

/-! The two-sided center estimate at the encounter transition, with the shifted box origin. -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph

theorem encounter_shifted_window (μ : PtNorm 1) (t : ℝ) {L ρ D : ℕ} (hL : 0 < L)
    (hρ : 0 < ρ) (hD : 0 < D) (a b i h : ℤ)
    (hi : a ≤ i) (hi' : i ≤ b) (ω : Config 1)
    (f g : ℤ → EReal) {Pstar Rstar s B G C : ℝ}
    (hs : 0 < s) (hLs : (L : ℝ) ≤ s) (hR : 2 * s ≤ Rstar)
    (hPstar : 0 ≤ Pstar) (hamp : (1 + B) * Pstar ≤ G)
    (hcomp : ∀ d : ℝ, (L : ℝ) ≤ d → scaleW μ L t ≤ B * scaleW μ d t)
    (hleft : Rstar ≤ (((i - a) * L : ℤ) : ℝ)) (hright : Rstar ≤ (((b - i) * L : ℤ) : ℝ))
    (hwidth : (D : ℝ) ≤ scaleW μ (ρ * L) t) (hQ : 0 < scaleR μ (ρ * L) t)
    (hsmallQ : Pstar * scaleR μ L t ≤ scaleR μ (ρ * L) t)
    (hsmallW : Pstar * scaleW μ L t ≤ scaleW μ (ρ * L) t)
    {y w y₀ : ℤ} (p : (latticeGraph 1).Walk (cutSite L a y) (cutSite L i y₀))
    (q : (latticeGraph 1).Walk (cutSite L i y₀) (cutSite L b w))
    (hp : IsLayeredWalk L a i p) (hq : IsLayeredWalk L i b q)
    (hfin : pricedCost μ t L a b f g ω (p.append q) ≠ ⊤ ∧
      pricedCost μ t L a b f g ω (p.append q) ≠ ⊥)
    (hslack : pricedCost μ t L a b f g ω (p.append q) ≤
      layeredValue μ t L a b f g ω + ((Pstar * scaleR μ L t : ℝ) : EReal))
    (hnear : |lineOffset t 0 (cutSite L i y₀ - cutSite L i h)| ≤ Pstar * scaleW μ L t)
    (hfar : ∀ c : ℤ, a ≤ c → c ≤ b → (L : ℝ) ≤ |(((c - i) * L : ℤ) : ℝ)| →
      |(((c - i) * L : ℤ) : ℝ)| ≤ Rstar →
      |lineOffset t 0 (cutSite L c (walkCutHeight L c (p.append q)) - cutSite L i h)| ≤
        Pstar * scaleW μ |(((c - i) * L : ℤ) : ℝ)| t)
    (hcenter :
      let o := cutSite L i h
      let r : ℝ := ρ * L
      let π := p.append q
      let m₀ := p.length
      IsLayeredWalk L a b π →
      reducedCost μ t (deriv (slopeCost μ) t) ω π ≤ cutReduced μ t L ω a b y w +
        ((24 * scaleR μ r t : ℝ) : EReal) →
      m₀ ≤ π.length → (π.getVert m₀).1 = i * L →
      |scaledU o r (π.getVert m₀)| ≤ 1 → |scaledY μ t o r (π.getVert m₀)| ≤ 1 →
      ∀ σ : ℤ, (σ = 1 ∨ σ = -1) →
        2 * s ≤ (σ * ((if σ = 1 then b else a) - i) * L : ℝ) →
        (∀ c : ℤ, s ≤ (σ * (c - i) * L : ℝ) → (σ * (c - i) * L : ℝ) ≤ 2 * s →
          |lineOffset t 0 (cutSite L c (walkCutHeight L c π) - π.getVert m₀)| ≤
            G * scaleW μ (σ * (c - i) * L : ℝ) t) →
        ∀ m ≤ π.length, 0 ≤ σ * ((m : ℤ) - m₀) →
          (σ * ((π.getVert m).1 - (π.getVert m₀).1) : ℝ) ≤ 24 * r →
          |scaledY μ t o r (π.getVert m)| ≤ C) :
    let z := encounterGridPoint t L ρ D i h
    ∀ v ∈ (p.append q).support,
      (z.1 - 20 * (ρ : ℤ)) * L ≤ v.1 → v.1 ≤ (z.1 + 20 * (ρ : ℤ)) * L →
      |lineOffset t 0 (v - cutSite L z.1 z.2)| ≤ (C + 1) * scaleW μ (ρ * L) t := by
  let r : ℝ := ρ * L
  let o := cutSite L i h
  let z := encounterGridPoint t L ρ D i h
  let π := p.append q
  have hL₀ : (0 : ℝ) < L := by exact_mod_cast hL
  have hW : 0 < scaleW μ r t := sq_pos_of_pos hQ
  have hm : π.getVert p.length = cutSite L i y₀ := by
    dsimp only [π]
    rw [Walk.getVert_append', ite_eq_left le_rfl, Walk.getVert_length]
  have hmk : (π.getVert p.length).1 = i * L := by rw [hm]; rfl
  have hfix := encounter_reducedCost_le_cutReduced_add μ t L a b f g ω π _ hfin hslack
  have hfix' : (reducedCost μ t (deriv (slopeCost μ) t) ω π : EReal) ≤
      cutReduced μ t L ω a b y w + ((24 * scaleR μ r t : ℝ) : EReal) :=
    hfix.trans (add_le_add_right
      (EReal.coe_le_coe_iff.mpr (hsmallQ.trans (by linarith only [hQ]))) _)
  have hlo : |scaledU o r (π.getVert p.length)| ≤ 1 := by
    rw [scaledU, hmk]
    change |(((i * L - i * L : ℤ) : ℝ) / r)| ≤ 1
    simp
  have hyo : |scaledY μ t o r (π.getVert p.length)| ≤ 1 := by
    rw [scaledY, hm, abs_div, abs_of_pos hW, div_le_iff₀ hW, one_mul]
    exact hnear.trans hsmallW
  have hz : |lineOffset t 0 (o - cutSite L z.1 z.2)| ≤ 1 * scaleW μ r t := by
    rw [encounter_abs_lineOffset_comm]
    exact (encounterGridPoint_rounding t L ρ hD i h).trans (by linarith only [hW, hwidth])
  have hg (σ : ℤ) (hσ : σ = 1 ∨ σ = -1) :
      2 * s ≤ (σ * ((if σ = 1 then b else a) - i) * L : ℝ) := hR.trans (by
    rcases hσ with rfl | rfl
    · simpa using hright
    · push_cast at hleft ⊢
      linarith only [hleft])
  have hcent (σ : ℤ) (hσ : σ = 1 ∨ σ = -1) :=
    hcenter (hp.append hi hi' hq) hfix' (by simp) hmk hlo hyo σ hσ (hg σ hσ)
      (fun c hc hc' => (encounter_center_displacement μ t L p q hnear hfar hL₀ hs hLs hR
        hPstar hcomp hσ (hg σ hσ) hi hi' c hc hc').trans
          (mul_le_mul_of_nonneg_right hamp (sq_nonneg _)))
  change ∀ v ∈ π.support,
    (z.1 - 20 * (ρ : ℤ)) * L ≤ v.1 → v.1 ≤ (z.1 + 20 * (ρ : ℤ)) * L →
    |lineOffset t 0 (v - cutSite L z.1 z.2)| ≤ (C + 1) * scaleW μ r t
  intro v hv hvl hvr
  refine encounter_window_of_center μ t r C 1 o (cutSite L z.1 z.2) π p.length hmk
    hW hz hcent v hv ?_
  have hcb := encounterGridCut_bounds hρ i
  have hc : z.1 = encounterGridCut ρ i := rfl
  rw [← hc] at hcb
  have hh₁ : i - 24 * (ρ : ℤ) ≤ z.1 - 20 * (ρ : ℤ) := by omega
  have hh₂ : z.1 + 20 * (ρ : ℤ) ≤ i + 24 * (ρ : ℤ) := by omega
  have hl := (mul_le_mul_of_nonneg_right hh₁ (Int.natCast_nonneg L)).trans hvl
  have hu := hvr.trans (mul_le_mul_of_nonneg_right hh₂ (Int.natCast_nonneg L))
  have hl' : ((i - 24 * (ρ : ℤ)) * L : ℝ) ≤ v.1 := by exact_mod_cast hl
  have hu' : (v.1 : ℝ) ≤ ((i + 24 * (ρ : ℤ)) * L : ℝ) := by exact_mod_cast hu
  simp only [o, cutSite, vtx, Int.cast_sub]
  exact abs_le.mpr ⟨by dsimp [r]; push_cast at hl' ⊢; linarith only [hl'],
    by dsimp [r]; push_cast at hu' ⊢; linarith only [hu']⟩

end FPPCurvature
