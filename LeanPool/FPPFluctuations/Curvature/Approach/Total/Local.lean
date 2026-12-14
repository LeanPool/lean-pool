/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Approach.Total.Grid
public import LeanPool.FPPFluctuations.Curvature.Identity.Defs.Tests
public import LeanPool.FPPFluctuations.Curvature.Approach.Defs.Encounter
import LeanPool.FPPFluctuations.Curvature.Approach.Total.Bridge
import LeanPool.FPPFluctuations.Curvature.Approach.Total.Connections
import LeanPool.FPPFluctuations.Curvature.Approach.Total.Move
import LeanPool.FPPFluctuations.Curvature.Approach.Total.Square

/-! Compactness and layer-end connections for the shifted approach event. -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph

theorem encounter_moved_event_of_connections (μ : PtNorm 1) (t : ℝ) {L ρ D : ℕ}
    (hL : 0 < L) (hρ : 0 < ρ) (hD : 0 < D) (a b i h : ℤ)
    (hi : a ≤ i) (hi' : i ≤ b) (ω : Config 1) (f g : Fin 2 → ℤ → EReal)
    {Pstar C C₀ Bf Bc Bw : ℝ}
    (hC₁ : C + 1 ≤ C₀) (hC₂ : Bc + 2 ≤ C₀) (hC₃ : max (Bw + 1) 5 ≤ C₀) (hC₄ : 1 ≤ C₀)
    (hBf : 5 ≤ Bf) (hBf' : max (C + 1) 5 + 1 ≤ Bf)
    (hQ : 0 < scaleR μ (ρ * L) t) (hW : 1 ≤ scaleW μ (ρ * L) t)
    (hD' : (D : ℝ) ≤ scaleW μ (ρ * L) t)
    (hslack : Pstar * scaleR μ L t ≤ scaleR μ (ρ * L) t)
    (y₀ y₁ y₂ : Fin 2 → ℤ)
    (p : ∀ J : Fin 2, (latticeGraph 1).Walk (cutSite L a (y₀ J)) (cutSite L i (y₁ J)))
    (q : ∀ J : Fin 2, (latticeGraph 1).Walk (cutSite L i (y₁ J)) (cutSite L b (y₂ J)))
    (hp : ∀ J, IsLayeredWalk L a i (p J)) (hq : ∀ J, IsLayeredWalk L i b (q J))
    (hd : Disjoint (walkEdgeSet (p 0)) (walkEdgeSet (p 1)))
    (hnearly : ∀ J, pricedCost μ t L a b (f J) (g J) ω ((p J).append (q J)) ≤
      layeredValue μ t L a b (f J) (g J) ω + ((Pstar * scaleR μ L t : ℝ) : EReal)) :
    let z := encounterGridPoint t L ρ D i h
    let o := cutSite L i h
    let r : ℝ := ρ * L
    let InSq := fun v : Vertex 1 => |scaledU o r v| ≤ Bf ∧ |scaledY μ t o r v| ≤ Bf
    a ≤ z.1 - 2 * (ρ : ℤ) → z.1 + 2 * (ρ : ℤ) ≤ b →
    (∀ J, ∀ v ∈ ((p J).append (q J)).support,
      (z.1 - 20 * (ρ : ℤ)) * L ≤ v.1 → v.1 ≤ (z.1 + 20 * (ρ : ℤ)) * L →
      |lineOffset t 0 (v - cutSite L z.1 z.2)| ≤ (C + 1) * scaleW μ r t) →
    (∀ i' j' y w : ℤ, InSq (cutSite L i' y) → InSq (cutSite L j' w) →
      (ρ : ℤ) ≤ j' - i' →
      ∃ S : ℝ, cutReduced μ t L ω i' j' y w = (S : EReal) ∧ |S| ≤ Bc * scaleR μ r t) →
    (∀ (i' j' : ℤ) (x y : Vertex 1) (π : (latticeGraph 1).Walk x y), IsLayeredWalk L i' j' π →
      InSq x → InSq y → reducedCost μ t (deriv (slopeCost μ) t) ω π ≤ (Bc + 1) * scaleR μ r t →
      ∀ v ∈ π.support, |scaledY μ t o r v| ≤ Bw) →
    (∀ (i' j' : ℤ) (x y : Vertex 1) (π : (latticeGraph 1).Walk x y), IsLayeredWalk L i' j' π →
      InSq x → InSq y → -(Bc * scaleR μ r t) ≤ reducedCost μ t (deriv (slopeCost μ) t) ω π) →
    (∀ (v : Vertex 1) (l : ℤ), v ∈ approachBox μ t L ρ z.1 z.2 → z.1 ≤ l → l < z.1 + ρ →
      l * L ≤ v.1 → v.1 ≤ (l + 1) * L →
      let lo := round ((v.2 0 : ℝ) + t * ((l * L : ℝ) - v.1))
      let hi := round ((v.2 0 : ℝ) + t * ((((l + 1 : ℤ) : ℝ) * L) - v.1))
      (∃ p : (latticeGraph 1).Walk (cutSite L l lo) v,
        IsLayeredWalk L l (l + 1) p ∧
        reducedCost μ t (deriv (slopeCost μ) t) ω p ≤ scaleR μ r t ∧
        ∀ x ∈ p.support, |lineOffset t 0 (x - v)| ≤ scaleW μ r t) ∧
      (∃ q : (latticeGraph 1).Walk v (cutSite L (l + 1) hi),
        IsLayeredWalk L l (l + 1) q ∧
        reducedCost μ t (deriv (slopeCost μ) t) ω q ≤ scaleR μ r t ∧
        ∀ x ∈ q.support, |lineOffset t 0 (x - v)| ≤ scaleW μ r t)) →
    ω ∈ approachEvent μ t L a b f g ρ C₀ z.1 z.2 := by
  dsimp only
  intro ha hb hwindow hcut hcost hshort hends
  let z := encounterGridPoint t L ρ D i h
  let o := cutSite L i h
  let r : ℝ := ρ * L
  let W := scaleW μ r t
  let Q := scaleR μ r t
  have hoff : |lineOffset t 0 (o - cutSite L z.1 z.2)| ≤ W := by
    rw [encounter_abs_lineOffset_comm]
    exact (encounterGridPoint_rounding t L ρ hD i h).trans (by linarith only [hW, hD'])
  have hsq (j w : ℤ) (hj : |j - z.1| ≤ 2 * (ρ : ℤ))
      (hw : |lineOffset t 0 (cutSite L j w - cutSite L z.1 z.2)| ≤ max (C + 1) 5 * W) :=
    encounter_scaled_square μ t hL hρ hD i h hD' hBf hBf' hj hw
  change ω ∈ approachEvent μ t L a b f g ρ C₀ z.1 z.2
  refine approachEvent_of_encounter_walks μ t C₀ (C + 1) (by omega) hC₁ a b i z.1 z.2 f g ω
    hi hi' ?_ ha hb p q hp hq hd ?_ hwindow ?_ ?_
  · have hh := (encounterGridCut_bounds hρ i).2
    change z.1 < i + 3 * (ρ : ℤ) at hh
    omega
  · intro J
    exact (hnearly J).trans (add_le_add_right (EReal.coe_le_coe_iff.mpr (hslack.trans
      (le_mul_of_one_le_left hQ.le hC₄))) _)
  · intro ya yb π hπ hya hyb
    have H₁ := hsq (z.1 - 2 * (ρ : ℤ)) ya (by rw [abs_le]; omega)
      (hya.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (zero_le_one.trans hW)))
    have H₂ := hsq (z.1 + 2 * (ρ : ℤ)) yb (by rw [abs_le]; omega)
      (hyb.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (zero_le_one.trans hW)))
    refine le_trans ?_ (hshort _ _ _ _ π hπ H₁ H₂)
    exact neg_le_neg (mul_le_mul_of_nonneg_right (by linarith only [hC₂]) hQ.le)
  · intro ya yb _π _hπ hya hyb v l hv hl hl' hvl hvr
    apply encounter_connect_box_site μ t L ρ z.1 z.2 ya yb l ω v (C + 1) (Bc + 1) (Bw + 1)
      hW hQ.le hv hl hl' hya hyb _ (hends v l hv hl hl' hvl hvr) C₀ (by linarith only [hC₂]) hC₃
    intro u u' w w' hlow hupp hsep h₁ h₂
    have hu : |u - z.1| ≤ 2 * (ρ : ℤ) := abs_le.mpr ⟨by omega, by omega⟩
    have hu' : |u' - z.1| ≤ 2 * (ρ : ℤ) := abs_le.mpr ⟨by omega, by omega⟩
    have h₁' := hsq u w hu h₁
    have h₂' := hsq u' w' hu' h₂
    obtain ⟨π, hπ, hc, hπw⟩ := encounter_cut_connection μ t r Bc Bw hQ ω o
      (hcut _ _ _ _ h₁' h₂' hsep) (fun π hl hA => hcost _ _ _ _ π hl h₁' h₂' hA)
    exact ⟨π, hπ, hc, fun x hx => (encounter_abs_lineOffset_le t (hπw x hx) hoff).trans_eq (by
      ring)⟩

end FPPCurvature
