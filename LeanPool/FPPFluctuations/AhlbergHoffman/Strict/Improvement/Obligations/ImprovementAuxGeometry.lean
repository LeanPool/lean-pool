/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Scale
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Topology.Instances.Rat
import Mathlib.Tactic

/-!
# Rational face geometries with a prescribed slope (density step of Proposition 9.1)

Source: Part V, Section 9.5 ("choose the rational directions within both final tolerances").
Deterministic linear
algebra and density: for every admissible slope `s` and tolerance `η`, a road geometry `g` of the
face `f` with
`g.s = s` whose frame vectors `v, w` are within `η` of the two endpoints `a, b` of the face.
-/

@[expose] public noncomputable section

open Set Module
open scoped Topology

namespace AhlbergHoffman.Strict.Improvement.ImprovementAux

variable {μ : PlaneNorm}

/-- The supporting form is one at both endpoints of the face. -/
theorem face_h_endpoints (f : FlatFace μ) : f.h f.a = 1 ∧ f.h f.b = 1 := by
  have ha : f.a ∈ {x : Plane | μ.val x ≤ 1 ∧ f.h x = 1} := by
    rw [f.contact_eq]; exact left_mem_segment ℝ f.a f.b
  have hb : f.b ∈ {x : Plane | μ.val x ≤ 1 ∧ f.h x = 1} := by
    rw [f.contact_eq]; exact right_mem_segment ℝ f.a f.b
  exact ⟨ha.2, hb.2⟩

/-- The endpoints of the face are linearly independent. -/
theorem endpoints_linearIndependent (f : FlatFace μ) : LinearIndependent ℝ ![f.a, f.b] := by
  obtain ⟨hha, hhb⟩ := face_h_endpoints f
  rw [LinearIndependent.pair_iff]
  intro s t hst
  have h1 := congrArg f.h hst
  simp only [map_add, map_smul, smul_eq_mul, hha, hhb, mul_one, map_zero] at h1
  have ht : t = -s := by linarith
  subst ht
  have h2 : s • (f.a - f.b) = 0 := by
    rw [smul_sub]; rw [neg_smul, ← sub_eq_add_neg] at hst; exact hst
  rcases smul_eq_zero.1 h2 with h | h
  · exact ⟨h, by rw [h]; simp⟩
  · exact absurd (sub_eq_zero.1 h) f.a_ne_b

/-- The rational points are dense in the plane. -/
private theorem rational_dense :
    DenseRange (fun q : Fin 2 → ℚ => (PiLp.homeomorph 2 (fun _ : Fin 2 => ℝ)).symm
      (fun i => (q i : ℝ))) :=
  (PiLp.homeomorph 2 (fun _ : Fin 2 => ℝ)).symm.surjective.denseRange.comp
    (DenseRange.piMap fun _ => Rat.denseRange_cast) (by fun_prop)


/-- A rational point near `e₀`, strictly inside the cone of `e₀, e₁`, strictly closer to the axis
`e₀`.
-/
theorem exists_rational_near (e₀ e₁ : Plane) (hli : LinearIndependent ℝ ![e₀, e₁]) (η : ℝ)
    (hη : 0 < η) :
    ∃ v : Plane, (∀ j : Fin 2, ∃ q : ℚ, v j = (q : ℝ)) ∧ ‖v - e₀‖ < η ∧
      ∃ α β : ℝ, 0 < β ∧ β < α ∧ v = α • e₀ + β • e₁ := by
  let bs : Basis (Fin 2) ℝ Plane := basisOfLinearIndependentOfCardEqFinrank hli (by simp [Plane])
  let Φ : Plane ≃L[ℝ] (Fin 2 → ℝ) := bs.equivFun.toContinuousLinearEquiv
  have hbs : ∀ i, bs i = ![e₀, e₁] i := fun i => by simp [bs]
  have hΦ : ∀ i, Φ (bs i) = Pi.single i 1 := fun i => by
    change bs.equivFun (bs i) = _
    ext j
    simp [Pi.single_apply, eq_comm]
  have hrec : ∀ x : Plane, x = Φ x 0 • e₀ + Φ x 1 • e₁ := fun x => by
    have h := bs.equivFun.symm_apply_apply x
    simpa [Basis.equivFun_symm_apply, Fin.sum_univ_two, hbs, Φ] using h.symm
  let t := min (1 / 4 : ℝ) (η / (2 * (‖e₁ - e₀‖ + 1)))
  have ht : 0 < t := lt_min (by norm_num) (div_pos hη (by positivity))
  have ht4 : t ≤ 1 / 4 := min_le_left _ _
  have htn : t * ‖e₁ - e₀‖ < η := by
    have hm := (le_div_iff₀ (by positivity : 0 < 2 * (‖e₁ - e₀‖ + 1))).mp
      (min_le_right (1 / 4 : ℝ) (η / (2 * (‖e₁ - e₀‖ + 1))))
    nlinarith only [hm, ht, norm_nonneg (e₁ - e₀), hη]
  let u : Plane := (1 - t) • e₀ + t • e₁
  have hu : ‖u - e₀‖ < η := by
    have he : u - e₀ = t • (e₁ - e₀) := by dsimp [u]; module
    rw [he, norm_smul, Real.norm_of_nonneg ht.le]
    exact htn
  let V : Set Plane := {v | 0 < Φ v 1 ∧ Φ v 1 < Φ v 0 ∧ ‖v - e₀‖ < η}
  have hopen : IsOpen V := by
    apply IsOpen.and _ (IsOpen.and _ _)
    · exact isOpen_lt continuous_const (by fun_prop)
    · exact isOpen_lt (by fun_prop) (by fun_prop)
    · exact isOpen_lt (by fun_prop) continuous_const
  have hmem : u ∈ V := by
    have h0 : Φ e₀ = Pi.single 0 1 := by rw [← hΦ 0, hbs]; rfl
    have h1 : Φ e₁ = Pi.single 1 1 := by rw [← hΦ 1, hbs]; rfl
    dsimp [V, u]
    rw [map_add, map_smul, map_smul, h0, h1]
    simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
    simp only [Pi.single_apply, show (1 : Fin 2) ≠ 0 by decide, show (0 : Fin 2) ≠ 1 by decide,
      ite_false, mul_zero, add_zero, zero_add]
    exact ⟨ht, by linarith only [ht4], hu⟩
  obtain ⟨q, hq⟩ := rational_dense.exists_mem_open hopen ⟨u, hmem⟩
  exact ⟨_, fun j => ⟨q j, rfl⟩, hq.2.2, _, _, hq.1, hq.2.1, hrec _⟩

/-- Rational independent face-cone directions near the two endpoints of the face, with any
prescribed
admissible slope. -/
theorem exists_nearby_geometry (f : FlatFace μ) (s : ℚ) (hs : 0 < s) (hs4 : s < 1 / 4) (η : ℝ)
    (hη : 0 < η) :
    ∃ g : RoadGeometry f, g.s = s ∧ ‖frameV g - f.a‖ ≤ η ∧ ‖frameW g - f.b‖ ≤ η := by
  have hab := endpoints_linearIndependent f
  have hba : LinearIndependent ℝ ![f.b, f.a] := by
    rw [LinearIndependent.pair_iff] at hab ⊢
    intro s t hst
    obtain ⟨h1, h2⟩ := hab t s (by rw [add_comm]; exact hst)
    exact ⟨h2, h1⟩
  obtain ⟨v, hvq, hvη, α, β, hβ, hβα, hv⟩ := exists_rational_near f.a f.b hab η hη
  obtain ⟨w, hwq, hwη, α', β', hβ', hβα', hw⟩ := exists_rational_near f.b f.a hba η hη
  -- `v = α a + β b`, `w = β' a + α' b` with `0 < β < α`, `0 < β' < α'`
  have hli : LinearIndependent ℝ ![v, w] := by
    rw [LinearIndependent.pair_iff]
    intro c d hcd
    rw [hv, hw] at hcd
    have hcd' : (c * α + d * β') • f.a + (c * β + d * α') • f.b = 0 := by
      rw [← hcd]; module
    obtain ⟨e1, e2⟩ := (LinearIndependent.pair_iff.1 hab) _ _ hcd'
    have hdet : 0 < α * α' - β * β' := by nlinarith
    have hc : c = 0 := by
      have : c * (α * α' - β * β') = 0 := by linear_combination α' * e1 - β' * e2
      rcases mul_eq_zero.1 this with h | h
      · exact h
      · exact absurd h hdet.ne'
    refine ⟨hc, ?_⟩
    rw [hc] at e1
    have : d * β' = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · exact h
    · exact absurd h hβ'.ne'
  let bs : Basis (Fin 2) ℝ Plane := basisOfLinearIndependentOfCardEqFinrank hli (by simp [Plane])
  let A : Plane ≃L[ℝ] (Fin 2 → ℝ) := bs.equivFun.toContinuousLinearEquiv
  have hA (i : Fin 2) : A.symm (Pi.single i 1) = ![v, w] i := by
    simp [A, Basis.equivFun_symm_apply, bs]
  refine ⟨⟨A, ?_, ?_, s, hs, hs4⟩, rfl, ?_, ?_⟩
  · intro i j
    rw [hA]
    fin_cases i
    · exact hvq j
    · exact hwq j
  · intro i
    rw [hA]
    fin_cases i
    · exact ⟨α, β, (hβ.trans hβα).le, hβ.le, hv⟩
    · exact ⟨β', α', hβ'.le, (hβ'.trans hβα').le, by rw [hw]; simp [add_comm]⟩
  · have := hA 0
    simpa [frameV, this] using hvη.le
  · have := hA 1
    simpa [frameW, this] using hwη.le

end AhlbergHoffman.Strict.Improvement.ImprovementAux
