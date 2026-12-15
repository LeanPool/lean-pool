/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Approach.Defs.Cylinder
public import LeanPool.FPPFluctuations.Curvature.Approach.ODefs.Defs
import LeanPool.FPPFluctuations.Curvature.Approach.Project.Prices
import LeanPool.FPPFluctuations.Curvature.Approach.Effect.Cost
import LeanPool.FPPFluctuations.Curvature.Approach.Effect.Walks
import LeanPool.FPPFluctuations.Curvature.Profile.Defs.BasicAPI

/-! The crossing test after a refill, expressed as a cylinder test with fixed prices. -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph Set

section

variable {μ : PtNorm 1} {t : ℝ} {L ρ T₀ : ℕ} {D : ℝ} {κ y i₀ i₁ : ℤ}

local notation "T" => (T₀ + 2)
local notation "lo" => (κ - ((T₀ + 2 : ℕ) : ℤ) * ρ : ℤ)
local notation "hi" => (κ + ((T₀ + 2 : ℕ) : ℤ) * ρ : ℤ)
local notation "m" => (2 * T * ρ : ℕ)
local notation "r" => (ρ * L : ℝ)
local notation "s" => (m * L : ℝ)
local notation "S" => resampleCylinderEdges μ t L ρ T D κ y
local notation "offset" => ((y : ℝ) - t * ((κ * L : ℤ) : ℝ))

private theorem project_faces_eq : lo + (m : ℤ) = hi := by
  push_cast
  ring

private theorem project_cylinder_region_eq (hs : 0 < scaleW μ s t) (w : Vertex 1) :
    w ∈ cylinderRegion μ t L m lo offset ((D * scaleW μ r t / scaleW μ s t : ℝ) : EReal) ↔
      w ∈ resampleCylinder μ t L ρ T D κ y := by
  have hoffset := lineOffset_sub t offset (cutSite L κ y) w
  have hz : lineOffset t offset (cutSite L κ y) = 0 := by
    change (y : ℝ) - offset - t * ((κ * L : ℤ) : ℝ) = 0
    ring
  rw [hz, sub_zero] at hoffset
  unfold cylinderRegion resampleCylinder
  simp only [mem_ofPred_eq, project_faces_eq, ← EReal.coe_mul, EReal.coe_le_coe_iff,
    hoffset, div_mul_cancel₀ _ hs.ne']

/-- The exterior prices for the probability bound, frozen at the original exterior. -/
noncomputable def projectCylinderPrice (μ : PtNorm 1) (t : ℝ) (L ρ width : ℕ) (κ i₀ i₁ : ℤ)
    (f g : ℤ → EReal) (ω : Config 1) (u v : ℤ) : EReal :=
  arrivalValue μ t L i₀ f (κ - width * ρ) ω u + continuationValue μ t L i₁ g (κ + width * ρ) ω v

private theorem project_prices_refill (ω ξ : Config 1) (f g : ℤ → EReal) (u v : ℤ) :
    arrivalValue μ t L i₀ f lo (refill S ω ξ) u = arrivalValue μ t L i₀ f lo ω u ∧
    continuationValue μ t L i₁ g hi (refill S ω ξ) v = continuationValue μ t L i₁ g hi ω v := by
  unfold arrivalValue continuationValue
  constructor
  · congr 1
    funext a
    congr 1
    funext p
    congr 1
    funext hp
    congr 2
    exact approach_reducedCost_eq μ t _ p fun e he => refill_apply_of_notMem _ _ fun hS =>
      not_lt_of_ge hS.2.1 (approach_walkEdgeSet_subset_regionEdges (R := Set.univ)
        ⟨hp, fun _ _ => mem_univ _⟩ he).2.2.1
  · congr 1
    funext b
    congr 1
    funext p
    congr 1
    funext hp
    congr 2
    exact approach_reducedCost_eq μ t _ p fun e he => refill_apply_of_notMem _ _ fun hS =>
      not_lt_of_ge (approach_walkEdgeSet_subset_regionEdges (R := Set.univ)
        ⟨hp, fun _ _ => mem_univ _⟩ he).2.1 hS.2.2.1

theorem project_cylinderPrice_finite (ω ξ : Config 1) (f g : ℤ → EReal) (hL : 2 ≤ L)
    (h₀ : i₀ < lo) (h₁ : hi < i₁) (hm : 0 < m)
    (hfin : layeredValue μ t L i₀ i₁ f g (refill S ω ξ) ≠ ⊤ ∧
      layeredValue μ t L i₀ i₁ f g (refill S ω ξ) ≠ ⊥) (u v : ℤ) :
    projectCylinderPrice μ t L ρ T κ i₀ i₁ f g ω u v ≠ ⊤ ∧
      projectCylinderPrice μ t L ρ T κ i₀ i₁ f g ω u v ≠ ⊥ := by
  have hlohi : lo < hi := by
    have he := project_faces_eq (κ := κ) (T₀ := T₀) (ρ := ρ)
    rw [← he]
    exact lt_add_of_pos_right _ (by exact_mod_cast hm)
  have ha := (project_exterior_values_finite hL h₀ (hlohi.trans h₁) hfin u).1
  have hb := (project_exterior_values_finite hL (h₀.trans hlohi) h₁ hfin v).2
  obtain ⟨ha', hb'⟩ := project_prices_refill (μ := μ) (t := t) (L := L) (T₀ := T₀) (ρ := ρ)
    (D := D) (κ := κ) (y := y) (i₀ := i₀) (i₁ := i₁) ω ξ f g u v
  rw [ha'] at ha
  rw [hb'] at hb
  exact ⟨EReal.add_ne_top ha.1 hb.1, EReal.add_ne_bot_iff.mpr ⟨ha.2, hb.2⟩⟩

private theorem project_price_middle_eq (ω ξ : Config 1) (f g : ℤ → EReal) {u v : ℤ}
    (p : (latticeGraph 1).Walk (cutSite L lo u) (cutSite L hi v))
    (hp : IsLayeredWalk L lo hi p) (hr : ∀ z ∈ p.support, z ∈ resampleCylinder μ t L ρ T D κ y) :
    arrivalValue μ t L i₀ f lo (refill S ω ξ) u +
        (reducedCost μ t (deriv (slopeCost μ) t) (refill S ω ξ) p : EReal) +
        continuationValue μ t L i₁ g hi (refill S ω ξ) v =
      projectCylinderPrice μ t L ρ T κ i₀ i₁ f g ω u v +
        (reducedCost μ t (deriv (slopeCost μ) t) ξ p : EReal) := by
  obtain ⟨ha, hb⟩ := project_prices_refill (μ := μ) (t := t) (L := L) (T₀ := T₀) (ρ := ρ)
    (D := D) (κ := κ) (y := y) (i₀ := i₀) (i₁ := i₁) ω ξ f g u v
  have hc := approach_reducedCost_eq μ t (deriv (slopeCost μ) t) (ω := ξ) (ω' := refill S ω ξ)
    p fun e he => refill_apply_of_mem _ _ (approach_walkEdgeSet_subset_regionEdges ⟨hp, hr⟩ he)
  rw [ha, hb, hc, projectCylinderPrice]
  ac_rfl

private theorem project_crossingValue_eq (ω ξ : Config 1) (f g : ℤ → EReal)
    (hs : 0 < scaleW μ s t) :
    crossingValue μ t L i₀ i₁ f g ρ T D κ y (refill S ω ξ) =
      cylinderValue μ t L m lo offset ((D * scaleW μ r t / scaleW μ s t : ℝ) : EReal)
        (projectCylinderPrice μ t L ρ T κ i₀ i₁ f g ω) ξ := by
  unfold cylinderValue crossingValue
  generalize he : lo + (m : ℤ) = b
  rw [project_faces_eq] at he
  subst b
  simp only [project_cylinder_region_eq hs]
  refine congrArg iInf (funext fun u => congrArg iInf (funext fun v =>
    congrArg iInf (funext fun p => congrArg iInf (funext fun h => ?_))))
  exact project_price_middle_eq ω ξ f g p h.1 h.2

private theorem project_middle_implies_test (ω ξ : Config 1) (f g : ℤ → EReal)
    (hs : 0 < scaleW μ s t) (hW : 0 ≤ scaleW μ r t) (H v σ M₀ : ℝ) {u v' : ℤ}
    (hW₁ : (D - 1) * scaleW μ r t ≤ H * scaleW μ s t)
    (hW₂ : scaleW μ s t / H ≤ scaleW μ r t)
    (hQ₁ : M₀ * scaleR μ r t ≤ H * scaleR μ s t)
    (hQ₂ : 2 * σ * scaleR μ r t ≤ v * scaleR μ s t)
    (hφ : projectCylinderPrice μ t L ρ T κ i₀ i₁ f g ω u v' ≠ ⊤ ∧
      projectCylinderPrice μ t L ρ T κ i₀ i₁ f g ω u v' ≠ ⊥)
    (p : (latticeGraph 1).Walk (cutSite L lo u) (cutSite L hi v'))
    (hp : IsMiddleTestWalk μ t L i₀ i₁ f g ρ T D σ M₀ κ y (refill S ω ξ) p) :
    IsLayeredWalk L lo hi p ∧
    (∀ w ∈ p.support, w ∈ cylinderRegion μ t L m lo offset ((D * scaleW μ r t / scaleW μ s t : ℝ) :
      EReal)) ∧
    projectCylinderPrice μ t L ρ T κ i₀ i₁ f g ω u v' ≠ ⊤ ∧
    projectCylinderPrice μ t L ρ T κ i₀ i₁ f g ω u v' ≠ ⊥ ∧
    projectCylinderPrice μ t L ρ T κ i₀ i₁ f g ω u v' +
      (reducedCost μ t (deriv (slopeCost μ) t) ξ p : EReal) ≤
      cylinderValue μ t L m lo offset ((D * scaleW μ r t / scaleW μ s t : ℝ) : EReal)
        (projectCylinderPrice μ t L ρ T κ i₀ i₁ f g ω) ξ + ((v * scaleR μ s t : ℝ) : EReal) ∧
    (∀ w ∈ p.support, |lineOffset t offset w| ≤ H * scaleW μ s t ∧
      ((|lineOffset t offset w| : ℝ) : EReal) ≤
        (((D * scaleW μ r t / scaleW μ s t : ℝ) : EReal) - ((H⁻¹ : ℝ) : EReal)) *
          (scaleW μ s t : EReal)) ∧
    reducedCost μ t (deriv (slopeCost μ) t) ξ p ≤ H * scaleR μ s t := by
  obtain ⟨hp, hR, hcost, hrc⟩ := hp
  have hR' (w) (hw : w ∈ p.support) : w ∈ resampleCylinder μ t L ρ T D κ y := by
    obtain ⟨h₀, h₁, ht⟩ := hR w hw
    exact ⟨h₀, h₁, ht.trans (mul_le_mul_of_nonneg_right (sub_le_self _ zero_le_one) hW)⟩
  have hc := project_price_middle_eq (i₀ := i₀) (i₁ := i₁) ω ξ f g p hp hR'
  have hrc' := approach_reducedCost_eq μ t (deriv (slopeCost μ) t) (ω := ξ) (ω' := refill S ω ξ)
    p fun e he => refill_apply_of_mem _ _ (approach_walkEdgeSet_subset_regionEdges ⟨hp, hR'⟩ he)
  rw [hc, project_crossingValue_eq ω ξ f g hs] at hcost
  rw [hrc'] at hrc
  refine ⟨hp, fun w hw => (project_cylinder_region_eq hs w).mpr (hR' w hw), hφ.1, hφ.2,
    hcost.trans (add_le_add_right (EReal.coe_le_coe_iff.mpr hQ₂) _), ?_, hrc.trans hQ₁⟩
  · intro w hw
    have hoffset := lineOffset_sub t offset (cutSite L κ y) w
    have hz : lineOffset t offset (cutSite L κ y) = 0 := by
      change (y : ℝ) - offset - t * ((κ * L : ℤ) : ℝ) = 0
      ring
    rw [hz, sub_zero] at hoffset
    have hw' := (hR w hw).2.2
    refine ⟨?_, ?_⟩
    · rw [hoffset]
      exact hw'.trans hW₁
    · rw [← EReal.coe_sub, ← EReal.coe_mul, EReal.coe_le_coe_iff, hoffset, sub_mul, div_mul_cancel₀
      _ hs.ne']
      rw [inv_eq_one_div, div_mul_eq_mul_div, one_mul]
      linarith only [hw', hW₂, sub_mul D 1 (scaleW μ r t), one_mul (scaleW μ r t)]

/-- A crossing failure after refill forces the corresponding fixed-price cylinder test to fail
on the independent weights supplied to the refill. -/
theorem project_not_cylinderTight_of_crossingFail (ω ξ : Config 1) (f g : Fin 2 → ℤ → EReal)
    (H v σ M₀ τ : ℝ)
    (hs : 0 < scaleW μ s t) (hW : 0 ≤ scaleW μ r t)
    (hW₁ : (D - 1) * scaleW μ r t ≤ H * scaleW μ s t)
    (hW₂ : scaleW μ s t / H ≤ scaleW μ r t)
    (hW₃ : scaleW μ s t / H ≤ τ * scaleW μ r t / 2)
    (hQ₁ : M₀ * scaleR μ r t ≤ H * scaleR μ s t)
    (hQ₂ : 2 * σ * scaleR μ r t ≤ v * scaleR μ s t)
    (hmargin : s / H ≤ r) (hinterval : s / H ≤ τ * r / 5)
    (hφ : ∀ J u v', projectCylinderPrice μ t L ρ T κ i₀ i₁ (f J) (g J) ω u v' ≠ ⊤ ∧
      projectCylinderPrice μ t L ρ T κ i₀ i₁ (f J) (g J) ω u v' ≠ ⊥)
    (hfail : refill S ω ξ ∈ crossingFailSet μ t L i₀ i₁ f g ρ T T₀ D σ M₀ τ κ y) :
    ∃ J : Fin 2, ¬ CylinderTight μ t L m lo offset ((D * scaleW μ r t / scaleW μ s t : ℝ) : EReal)
      (projectCylinderPrice μ t L ρ T κ i₀ i₁ (f J) (g J) ω) H v ξ := by
  obtain ⟨J, u, z, u', z', p, q, hp, hq, hbad⟩ := hfail
  refine ⟨J, fun htight => ?_⟩
  unfold CylinderTight IsCylinderTestWalk at htight
  generalize he : lo + (m : ℤ) = b at htight
  rw [project_faces_eq] at he
  subst b
  have hp' := project_middle_implies_test ω ξ (f J) (g J) hs hW H v σ M₀
    hW₁ hW₂ hQ₁ hQ₂ (hφ J u z) p hp
  have hq' := project_middle_implies_test ω ξ (f J) (g J) hs hW H v σ M₀
    hW₁ hW₂ hQ₁ hQ₂ (hφ J u' z') q hq
  obtain ⟨hdiam, hshare⟩ := htight u z u' z' p q hp' hq'
  have hcast : 0 ≤ (L : ℝ) := by positivity
  have hleft (k : ℤ) (hk : κ - ((T₀ + 1 : ℕ) : ℤ) * ρ ≤ k) :
      ((lo * L : ℤ) : ℝ) + s / H ≤ ((k * L : ℤ) : ℝ) := by
    refine (add_le_add_right hmargin _).trans ?_
    have hk' : lo + (ρ : ℤ) ≤ k := by
      push_cast at hk ⊢
      linarith only [hk]
    push_cast
    exact_mod_cast (show lo * L + ρ * L ≤ k * L by
      rw [← add_mul]
      exact mul_le_mul_of_nonneg_right hk' (Int.natCast_nonneg L))
  have hright (k : ℤ) (hk : k ≤ κ + ((T₀ + 1 : ℕ) : ℤ) * ρ) :
      ((k * L : ℤ) : ℝ) ≤ ((lo * L : ℤ) : ℝ) + s - s / H := by
    have hk' : k + (ρ : ℤ) ≤ hi := by
      push_cast at hk ⊢
      linarith only [hk]
    have heq : ((lo * L : ℤ) : ℝ) + s = ((hi * L : ℤ) : ℝ) := by
      rw [← project_faces_eq]
      push_cast
      ring
    rw [heq]
    apply le_sub_iff_add_le.mpr
    refine (add_le_add_right hmargin _).trans ?_
    push_cast
    exact_mod_cast (show k * L + ρ * L ≤ hi * L by
      rw [← add_mul]
      exact mul_le_mul_of_nonneg_right hk' (Int.natCast_nonneg L))
  rcases hbad with ⟨k, hk₀, hk₁, hsep⟩ | ⟨a, b, ha, hb, hab, hnone⟩
  · exact hsep.not_ge ((hdiam k (hleft k hk₀) (hright k hk₁)).trans hW₃)
  · have hlen : s / H ≤ (((b - a) * L : ℤ) : ℝ) := by
      refine hinterval.trans ?_
      push_cast at hab ⊢
      rw [show τ * ((ρ : ℝ) * L) / 5 = (τ * ρ / 5) * L by ring]
      exact mul_le_mul_of_nonneg_right (by linarith only [hab]) hcast
    obtain ⟨e, he, he', ha', hb'⟩ := hshare a b (hleft a ha) (hright b hb) hlen
    exact hnone e he he' ⟨ha', hb'⟩

end

end FPPCurvature
