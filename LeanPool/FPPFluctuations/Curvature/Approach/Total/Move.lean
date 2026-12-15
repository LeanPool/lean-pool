/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Approach.Defs.Approach
public import LeanPool.FPPFluctuations.Curvature.Approach.Defs.Encounter
public import LeanPool.FPPFluctuations.Curvature.Identity.Defs.Tests
import LeanPool.FPPFluctuations.Curvature.Identity.Compact.CutSplits
import LeanPool.FPPFluctuations.Curvature.Found.Layers.Walks
import LeanPool.FPPFluctuations.Curvature.Approach.Total.Walks

/-! Assembling the displaced approach event from the encounter witnesses (pl:4060–4065). -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph

theorem encounter_lineOffset_sub (t : ℝ) (u v w : Vertex 1) :
    lineOffset t 0 (u - w) = lineOffset t 0 (u - v) + lineOffset t 0 (v - w) := by
  simp only [lineOffset, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply, Int.cast_sub]
  ring

theorem encounter_abs_lineOffset_le (t : ℝ) {u v w : Vertex 1} {A B : ℝ}
    (hA : |lineOffset t 0 (u - v)| ≤ A) (hB : |lineOffset t 0 (v - w)| ≤ B) :
    |lineOffset t 0 (u - w)| ≤ A + B := by
  rw [encounter_lineOffset_sub t u v w]
  exact (abs_add_le ..).trans (add_le_add hA hB)

theorem encounter_abs_lineOffset_comm (t : ℝ) (u v : Vertex 1) :
    |lineOffset t 0 (u - v)| = |lineOffset t 0 (v - u)| := by
  have h : lineOffset t 0 (u - v) = -lineOffset t 0 (v - u) := by
    simp only [lineOffset, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply, Int.cast_sub]
    ring
  rw [h, abs_neg]

/-- At every visit in the shifted window, one of the forward and backward center estimates
applies. The width is measured from the shifted grid point. -/
theorem encounter_window_of_center (μ : PtNorm 1) (t r C δ : ℝ) (o z : Vertex 1)
    {x y : Vertex 1} (π : (latticeGraph 1).Walk x y) (m₀ : ℕ)
    (hc : (π.getVert m₀).1 = o.1)
    (hW : 0 < scaleW μ r t)
    (hz : |lineOffset t 0 (o - z)| ≤ δ * scaleW μ r t)
    (hcenter : ∀ σ : ℤ, σ = 1 ∨ σ = -1 → ∀ m ≤ π.length,
      0 ≤ σ * ((m : ℤ) - m₀) →
      (σ * ((π.getVert m).1 - (π.getVert m₀).1) : ℝ) ≤ 24 * r →
      |scaledY μ t o r (π.getVert m)| ≤ C) :
    ∀ v ∈ π.support, |((v.1 - o.1 : ℤ) : ℝ)| ≤ 24 * r →
      |lineOffset t 0 (v - z)| ≤ (C + δ) * scaleW μ r t := by
  intro v hv hdist
  obtain ⟨m, hm, hlen⟩ := Walk.mem_support_iff_exists_getVert.mp hv
  have hh : |scaledY μ t o r v| ≤ C := by
    have hh := abs_le.mp hdist
    by_cases h : m₀ ≤ m
    · have hp := hcenter 1 (Or.inl rfl) m hlen (by omega)
      simpa only [hm, hc, Int.cast_sub, Int.cast_one, one_mul] using
        hp (by simpa only [hm, hc, Int.cast_sub, Int.cast_one, one_mul] using hh.2)
    · have hp := hcenter (-1) (Or.inr rfl) m hlen (by omega)
      simpa only [hm, hc] using hp (by
        push_cast
        rw [hm, hc]
        push_cast at hh
        linarith only [hh.1])
  have hv' : |lineOffset t 0 (v - o)| ≤ C * scaleW μ r t :=
    (div_le_iff₀ hW).mp (by rwa [scaledY, abs_div, abs_of_pos hW] at hh)
  rw [add_mul]
  exact encounter_abs_lineOffset_le t hv' hz

/-- Turn the two original encounter walks into witnesses of the shifted approach event. -/
theorem approachEvent_of_encounter_walks (μ : PtNorm 1) (t C₀ Cwin : ℝ) {L ρ : ℕ}
    (hL : 1 ≤ L) (hC : Cwin ≤ C₀) (i₀ i₁ i κ y : ℤ) (f g : Fin 2 → ℤ → EReal) (ω : Config 1)
    (hi₀ : i₀ ≤ i) (hi₁ : i ≤ i₁) (hpre : κ - 4 * (ρ : ℤ) ≤ i)
    (ha : i₀ ≤ κ - 2 * (ρ : ℤ)) (hb : κ + 2 * (ρ : ℤ) ≤ i₁)
    {a b d : Fin 2 → ℤ}
    (p : ∀ J : Fin 2, (latticeGraph 1).Walk (cutSite L i₀ (a J)) (cutSite L i (d J)))
    (q : ∀ J : Fin 2, (latticeGraph 1).Walk (cutSite L i (d J)) (cutSite L i₁ (b J)))
    (hp : ∀ J, IsLayeredWalk L i₀ i (p J)) (hq : ∀ J, IsLayeredWalk L i i₁ (q J))
    (hd : Disjoint (walkEdgeSet (p 0)) (walkEdgeSet (p 1)))
    (hslack : ∀ J, pricedCost μ t L i₀ i₁ (f J) (g J) ω ((p J).append (q J)) ≤
      layeredValue μ t L i₀ i₁ (f J) (g J) ω + ((C₀ * scaleR μ (ρ * L) t : ℝ) : EReal))
    (hwindow : ∀ J, ∀ v ∈ ((p J).append (q J)).support,
      (κ - 20 * (ρ : ℤ)) * L ≤ v.1 → v.1 ≤ (κ + 20 * (ρ : ℤ)) * L →
      |lineOffset t 0 (v - cutSite L κ y)| ≤ Cwin * scaleW μ (ρ * L) t)
    (hshort : ∀ (ya yb : ℤ)
      (p : (latticeGraph 1).Walk (cutSite L (κ - 2 * ρ) ya) (cutSite L (κ + 2 * ρ) yb)),
      IsLayeredWalk L (κ - 2 * ρ) (κ + 2 * ρ) p →
      |lineOffset t 0 (cutSite L (κ - 2 * ρ) ya - cutSite L κ y)| ≤ Cwin * scaleW μ (ρ * L) t →
      |lineOffset t 0 (cutSite L (κ + 2 * ρ) yb - cutSite L κ y)| ≤ Cwin * scaleW μ (ρ * L) t →
      -(C₀ * scaleR μ (ρ * L) t) ≤ reducedCost μ t (deriv (slopeCost μ) t) ω p)
    (hjoin : ∀ (ya yb : ℤ)
      (p : (latticeGraph 1).Walk (cutSite L (κ - 2 * ρ) ya) (cutSite L (κ + 2 * ρ) yb)),
      IsLayeredWalk L (κ - 2 * ρ) (κ + 2 * ρ) p →
      |lineOffset t 0 (cutSite L (κ - 2 * ρ) ya - cutSite L κ y)| ≤ Cwin * scaleW μ (ρ * L) t →
      |lineOffset t 0 (cutSite L (κ + 2 * ρ) yb - cutSite L κ y)| ≤ Cwin * scaleW μ (ρ * L) t →
      ∀ (v : Vertex 1) (l : ℤ), v ∈ approachBox μ t L ρ κ y → κ ≤ l → l < κ + ρ →
        l * L ≤ v.1 → v.1 ≤ (l + 1) * L →
        ∃ (p : (latticeGraph 1).Walk (cutSite L (κ - 2 * ρ) ya) v)
          (q : (latticeGraph 1).Walk v (cutSite L (κ + 2 * ρ) yb)),
          IsLayeredWalk L (κ - 2 * ρ) (l + 1) p ∧ IsLayeredWalk L l (κ + 2 * ρ) q ∧
          reducedCost μ t (deriv (slopeCost μ) t) ω p ≤ C₀ * scaleR μ (ρ * L) t ∧
          reducedCost μ t (deriv (slopeCost μ) t) ω q ≤ C₀ * scaleR μ (ρ * L) t ∧
          (∀ w ∈ p.support, |lineOffset t 0 (w - cutSite L κ y)| ≤ C₀ * scaleW μ (ρ * L) t) ∧
          (∀ w ∈ q.support, |lineOffset t 0 (w - cutSite L κ y)| ≤ C₀ * scaleW μ (ρ * L) t)) :
    ω ∈ approachEvent μ t L i₀ i₁ f g ρ C₀ κ y := by
  let π := fun J : Fin 2 => (p J).append (q J)
  have hπ (J : Fin 2) : IsLayeredWalk L i₀ i₁ (π J) := (hp J).append hi₀ hi₁ (hq J)
  refine ⟨a, b, π, fun J => ⟨hπ J, hslack J⟩, ?_, ?_, ?_⟩
  · intro e he he'
    exact (mul_le_mul_of_nonneg_right hpre (Int.natCast_nonneg L)).trans
      (encounter_prefix_separation hL _ _ _ _ hd (hq 0) (hq 1) e he he')
  · intro J v hv hl hr
    exact (hwindow J v hv hl hr).trans (mul_le_mul_of_nonneg_right hC (sq_nonneg _))
  · intro J
    obtain ⟨p₁, p₂, p₃, hdec, hl₁, hl₂, hl₃⟩ :=
      compact_two_cut_split hL ha (by omega) hb (π J) (hπ J)
    rw [← Walk.append_assoc] at hdec
    have hcut (j : ℤ) (hj : κ - 20 * (ρ : ℤ) ≤ j) (hj' : j ≤ κ + 20 * (ρ : ℤ))
        (w : ℤ) (hw : cutSite L j w ∈ (π J).support) :
        |lineOffset t 0 (cutSite L j w - cutSite L κ y)| ≤ Cwin * scaleW μ (ρ * L) t :=
      hwindow J _ hw (mul_le_mul_of_nonneg_right hj (Int.natCast_nonneg L))
        (mul_le_mul_of_nonneg_right hj' (Int.natCast_nonneg L))
    have hya := hcut (κ - 2 * (ρ : ℤ)) (by omega) (by omega) _ (by
      rw [hdec, Walk.mem_support_append_iff]
      exact Or.inl p₁.end_mem_support)
    have hyb := hcut (κ + 2 * (ρ : ℤ)) (by omega) (by omega) _ (by
      rw [hdec, Walk.mem_support_append_iff, Walk.mem_support_append_iff]
      exact Or.inr (Or.inl p₂.end_mem_support))
    exact ⟨_, _, p₁, p₂, p₃, hdec, hl₁, hl₂, hl₃, hshort _ _ p₂ hl₂ hya hyb,
      hjoin _ _ p₂ hl₂ hya hyb⟩

end FPPCurvature
