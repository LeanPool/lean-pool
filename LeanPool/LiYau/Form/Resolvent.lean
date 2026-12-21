/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.Dirichlet
public import LeanPool.LiYau.DirichletForms.Dirichlet.Regular
public import LeanPool.LiYau.DirichletForms.Resolvent.Contraction
public import LeanPool.LiYau.DirichletForms.Resolvent.Existence

/-! Transport the form to the actual range of j in L². -/

@[expose] public section

open MeasureTheory DirichletForms
namespace LiYau.FormData.IsDirichlet
noncomputable section

variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup F] [NormedSpace ℝ F] {D : FormData μ F} (h : D.IsDirichlet)

/-- The linear equivalence between the form domain and its image in L². -/
def rangeEquiv : F ≃ₗ[ℝ] LinearMap.range D.j.toLinearMap :=
  LinearEquiv.ofInjective D.j.toLinearMap h.injective

/-- The symmetric energy form transported to the image of the domain in L². -/
def transported : SymmetricForm (Lp ℝ 2 μ) where
  domain := LinearMap.range D.j.toLinearMap
  form := LinearMap.BilinForm.comp D.energy.toLinearMap₁₂
    h.rangeEquiv.symm.toLinearMap h.rangeEquiv.symm.toLinearMap
  posSemidef := ⟨⟨fun x y => h.symm (h.rangeEquiv.symm x) (h.rangeEquiv.symm y)⟩,
    ⟨fun x => h.nonneg (h.rangeEquiv.symm x)⟩⟩

theorem transported_energy (a b : F) :
    h.transported.form (h.rangeEquiv a) (h.rangeEquiv b) = D.energy a b := by
  change D.energy (h.rangeEquiv.symm (h.rangeEquiv a)) (h.rangeEquiv.symm (h.rangeEquiv b)) = _
  rw [LinearEquiv.symm_apply_apply,LinearEquiv.symm_apply_apply]

/-- The isometry from the original form domain to the transported energy space. -/
def energyEquiv : F ≃ₗᵢ[ℝ] h.transported.EnergySpace where
  toLinearEquiv := h.rangeEquiv
  norm_map' a := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [SymmetricForm.energySpace_norm_sq,h.graph]
    change h.transported.form (h.rangeEquiv a) (h.rangeEquiv a) + ‖D.j a‖^2 = _
    rw [h.transported_energy,add_comm]

theorem transported_closed [CompleteSpace F] : h.transported.IsClosed :=
  h.transported.isClosed_of_completeEnergySpace
    (h.energyEquiv.toIsometryEquiv.completeSpace_iff.mp inferInstance)

theorem transported_unit : h.transported.IsUnitMarkovian μ := by
  intro u
  obtain ⟨a,rfl⟩ := h.rangeEquiv.surjective u
  obtain ⟨b,e,k⟩ := h.markov a
  refine ⟨h.rangeEquiv b,?_,?_⟩
  · apply Lp.ext
    apply Filter.EventuallyEq.trans _ (unitContraction.lipschitz.coeFn_compLp
      unitContraction.map_zero (D.j a)).symm
    filter_upwards [e] with x hx
    exact hx.trans (min_comm _ _)
  · unfold SymmetricForm.energy
    rw [h.transported_energy,h.transported_energy]
    exact k

theorem transported_regular : h.transported.IsRegular μ := by
  constructor
  · intro y
    obtain ⟨a,rfl⟩ := h.energyEquiv.surjective y
    refine closure_mono ?_ (mem_closure_image h.energyEquiv.continuous.continuousAt (h.core a))
    rintro _ ⟨b,⟨g,c,k,e⟩,rfl⟩
    exact ⟨⟨⟨g,c⟩,k⟩,e⟩
  intro f ε hε
  obtain ⟨a,g,c,k,e,r⟩ := h.uniform f f.continuous f.hasCompactSupport ε hε
  exact ⟨⟨⟨g,c⟩,k⟩,⟨h.energyEquiv a,e⟩,r⟩

variable [CompleteSpace F]

include h in
theorem variational_resolvent (α : ℝ) (hα : 0 < α) (f : Lp ℝ 2 μ) :
    ∃! u : F, ∀ v : F, D.energy u v + α * inner ℝ (D.j u) (D.j v) = inner ℝ f (D.j v) := by
  let : Fact (0 < α) := ⟨hα⟩
  have eq (u : F) : h.transported.IsResolventSolution α f (h.rangeEquiv u) ↔
      ∀ v : F, D.energy u v + α * inner ℝ (D.j u) (D.j v) = inner ℝ f (D.j v) := by
    constructor
    · intro l v
      have j := l (h.rangeEquiv v)
      unfold SymmetricForm.shifted at j
      rw [h.transported_energy] at j
      exact j
    intro l y
    obtain ⟨v,rfl⟩ := h.rangeEquiv.surjective y
    unfold SymmetricForm.shifted
    rw [h.transported_energy]
    exact l v
  obtain ⟨w,i,k⟩ := h.transported.existsUnique_resolventSolution α h.transported_closed f
  obtain ⟨u,rfl⟩ := h.rangeEquiv.surjective w
  exact ⟨u,(eq u).mp i,fun v j => h.rangeEquiv.injective (k _ ((eq v).mpr j))⟩

variable [LocallyCompactSpace X] [SecondCountableTopology X] [BorelSpace X] [μ.Regular]

/-- The transported form together with its regular Dirichlet form properties. -/
def asRegular : RegularSymmetricDirichletForm μ where
  toForm := h.transported
  dense_domain := h.dense
  closed := h.transported_closed
  markovian := h.transported.unit_imp_markovian μ h.transported_closed h.transported_unit
  regular := h.transported_regular

include h in
theorem normal_contraction (φ : ℝ → ℝ) (h0 : φ 0 = 0) (hl : LipschitzWith 1 φ) (a : F) :
    ∃ b : F, ⇑(D.j b) =ᵐ[μ] φ ∘ ⇑(D.j a) ∧ D.energy b b ≤ D.energy a a := by
  obtain ⟨v,e,k⟩ := h.asRegular.markovian ⟨φ,h0,hl⟩ (h.rangeEquiv a)
  obtain ⟨b,rfl⟩ := h.rangeEquiv.surjective v
  refine ⟨b,?_,?_⟩
  · change D.j b = hl.compLp h0 (D.j a) at e
    rw [e]
    exact hl.coeFn_compLp h0 _
  change h.transported.energy (h.rangeEquiv b) ≤ h.transported.energy (h.rangeEquiv a) at k
  unfold SymmetricForm.energy at k
  rwa [h.transported_energy,h.transported_energy] at k

end
end LiYau.FormData.IsDirichlet
