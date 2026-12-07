/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C179Clock.C179Cover.ActualE3PhysicalChartUndo
public import LeanPool.C179Clock.C179Cover.ActualE3NativeDeckFaithfulness
public import LeanPool.C179Clock.C179Cover.CalibratedAcquisition
import Mathlib.Algebra.Group.End
import Mathlib.Tactic.Group
import Mathlib.Tactic.NormNum

/-! Appendix E: Actual E3 Original Subgroup Inclusion. -/

@[expose] public section
namespace C179Cover

open Matrix UpperHalfPlane A62U5.Deck C179Cover.CalibratedAcquisition
open scoped MatrixGroups UpperHalfPlane
noncomputable section

theorem c179_E3_original_generator_in_B85 (Λ : Subgroup PGL(2, ℝ)) (v₀ : ℍ) (D : ℝ)
    (g : Λ) (hg : g ∈ alphabet Λ v₀ D) : g ∈ wordBall (alphabet Λ v₀ D) 85 := by
  refine ⟨[g],?_,?_,?_⟩
  · intro s hs
    have h : s = g := List.mem_singleton.mp hs
    exact h.symm ▸ hg
  · norm_num
  · simp

/-- Native host membership from one genuine matched generator and one native
anchored branch. In the inverse branch invert only inside the original host. -/
theorem c179_E3_original_B85_generator_host_membership
    (Γ Λ : Subgroup PGL(2, ℝ)) (u v u' v₀ : ℍ) (D : ℝ) (t : Λ)
    (T : CoverMatrix →ₗ[ℝ] CoverMatrix)
    (hMatch : ∀ g ∈ wordBall (alphabet Λ v₀ D) 85,
      ∃ a : Γ, dist u' ((g * t) • v₀) = dist u (a • v) ∧
        T (actualDeckMatrix (g : PGL(2, ℝ))) = actualDeckMatrix (a : PGL(2, ℝ)))
    (A₀ : PGL(2, ℝ)) (C₀ : Γ) (flipped : Bool)
    (hFormula : ∀ g : PGL(2, ℝ), T (actualDeckMatrix g) =
      actualDeckMatrix (A₀*(if flipped then g⁻¹ else g)*A₀⁻¹*(C₀:PGL(2, ℝ))))
    (g : Λ) (hg : g ∈ alphabet Λ v₀ D) :
    A₀*(g:PGL(2, ℝ))*A₀⁻¹ ∈ Γ := by
  obtain ⟨a,_,ha⟩ := hMatch g (c179_E3_original_generator_in_B85 Λ v₀ D g hg)
  let k : PGL(2, ℝ) := if flipped then (g:PGL(2, ℝ))⁻¹ else (g:PGL(2, ℝ))
  have hLabel : A₀*k*A₀⁻¹*(C₀:PGL(2, ℝ)) = (a:PGL(2, ℝ)) :=
    c179_E3_original_deck_injective ((hFormula (g:PGL(2, ℝ))).symm.trans ha)
  have hMem : A₀*k*A₀⁻¹*(C₀:PGL(2, ℝ)) ∈ Γ := hLabel.symm ▸ a.property
  have hMul : (A₀*k*A₀⁻¹*(C₀:PGL(2, ℝ)))*(C₀:PGL(2, ℝ))⁻¹ = A₀*k*A₀⁻¹ := by group
  have hCut : A₀*k*A₀⁻¹ ∈ Γ :=
    hMul ▸ Γ.mul_mem hMem (Γ.inv_mem C₀.property)
  cases flipped
  · exact hCut
  · change A₀*(g:PGL(2, ℝ))⁻¹*A₀⁻¹ ∈ Γ at hCut
    have hInv : (A₀*(g:PGL(2, ℝ))⁻¹*A₀⁻¹)⁻¹ = A₀*(g:PGL(2, ℝ))*A₀⁻¹ := by group
    exact hInv ▸ Γ.inv_mem hCut

/-- Exact subgroup inclusion through generation by the physical short alphabet. -/
theorem c179_E3_transport_generated_original_subgroup
    (Γ Λ : Subgroup PGL(2, ℝ)) [ProperlyDiscontinuousSMul Λ ℍ]
    {D : ℝ} (hΛ : DiamLe Λ D) (h0 : 0 ≤ D) (v₀ : ℍ) (A₀ : PGL(2, ℝ))
    (hAlphabet : ∀ g ∈ alphabet Λ v₀ D, A₀*(g:PGL(2, ℝ))*A₀⁻¹ ∈ Γ) :
    Λ.map (MulAut.conj A₀).toMonoidHom ≤ Γ := by
  let K := Γ.comap ((MulAut.conj A₀).toMonoidHom.comp Λ.subtype)
  have hGen : Subgroup.closure (alphabet Λ v₀ D) = ⊤ :=
    (actual_short_alphabet Λ hΛ h0 v₀).2.2
  have hClosure : Subgroup.closure (alphabet Λ v₀ D) ≤ K :=
    (Subgroup.closure_le (K:=K)).2 (fun g hg => hAlphabet g hg)
  have hTop : (⊤ : Subgroup Λ) ≤ K := hGen ▸ hClosure
  intro x hx
  obtain ⟨g,hg,rfl⟩ := Subgroup.mem_map.mp hx
  have hK : (⟨g,hg⟩ : Λ) ∈ K := hTop (Subgroup.mem_top _)
  exact hK

/-- The exact transported original group and both original endpoint alternatives,
with the same true B85 host anchor, not just distance-image containment. -/
theorem c179_E3_original_native_host_subgroup_and_ports
    (Γ Λ : Subgroup PGL(2, ℝ)) [ProperlyDiscontinuousSMul Λ ℍ]
    (u v u' v₀ : ℍ) {D : ℝ} (hΛ : DiamLe Λ D) (h0 : 0 ≤ D) (t : Λ)
    (T : CoverMatrix →ₗ[ℝ] CoverMatrix)
    (hScalar : ∀ X : CoverMatrix, coverScalar u v (T X) = coverScalar u' (t • v₀) X)
    (hMatch : ∀ g ∈ wordBall (alphabet Λ v₀ D) 85,
      ∃ a : Γ, dist u' ((g * t) • v₀) = dist u (a • v) ∧
        T (actualDeckMatrix (g : PGL(2, ℝ))) = actualDeckMatrix (a : PGL(2, ℝ))) :
    ∃ A₀ B₀ : PGL(2, ℝ), ∃ C₀ : Γ,
      A₀*B₀=(C₀:PGL(2, ℝ)) ∧ Λ.map (MulAut.conj A₀).toMonoidHom ≤ Γ ∧
      ((A₀ • u' = u ∧ B₀ • v = t • v₀ ∧ A₀ • (t • v₀) = (C₀:PGL(2, ℝ)) • v ∧
        ∀ g : PGL(2, ℝ), T (actualDeckMatrix g) = actualDeckMatrix (A₀*g*A₀⁻¹*(C₀:PGL(2, ℝ)))) ∨
       (A₀ • (t • v₀) = u ∧ B₀ • v = u' ∧ A₀ • u' = (C₀:PGL(2, ℝ)) • v ∧
        ∀ g : PGL(2, ℝ), T (actualDeckMatrix g) =
          actualDeckMatrix (A₀*g⁻¹*A₀⁻¹*(C₀:PGL(2, ℝ))))) := by
  obtain ⟨A₀,B₀,C₀,hAB,hPorts⟩ :=
    c179_E3_original_anchored_deck_and_ports Γ Λ u v u' v₀ hΛ h0 t T hScalar hMatch
  refine ⟨A₀,B₀,C₀,hAB,?_,hPorts⟩
  apply c179_E3_transport_generated_original_subgroup Γ Λ hΛ h0 v₀ A₀
  rcases hPorts with h | h
  · exact c179_E3_original_B85_generator_host_membership Γ Λ u v u' v₀ D t T hMatch
      A₀ C₀ false h.2.2.2
  · exact c179_E3_original_B85_generator_host_membership Γ Λ u v u' v₀ D t T hMatch
      A₀ C₀ true h.2.2.2

end
end C179Cover
