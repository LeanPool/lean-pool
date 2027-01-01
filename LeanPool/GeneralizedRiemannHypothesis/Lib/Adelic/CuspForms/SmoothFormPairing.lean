/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import LeanPool.GeneralizedRiemannHypothesis.Lib.Weil.Unramified.SphericalHecke
public import LeanPool.GeneralizedRiemannHypothesis.Lib.GLn.SchurModule.WeightRepBasic
public import LeanPool.GeneralizedRiemannHypothesis.Lib.Adelic.CuspForms.RealConvolution

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).

/-! Part of: Cusp forms: rapid decay, finite dimension, Poincaré series; algebraic modular forms
(known result; see Lib.Adelic.CuspForms.Petersson).

Part of: Congruence subgroups and level structures of adelic groups (known result; see
Lib.Adelic.Unitary.CongruenceLevel).

This file: Integral elements supported off a modulus are congruent to one; block embedding. Smooth
algebraic modular forms on definite unitary groups, right translation, invariant pairing. -/

@[expose] public section

namespace GRH

noncomputable section

open NumberField Matrix Valued
variable {E n n' : Type} [Field E] [NumberField E] [IsCMField E] [Fintype n] [Fintype n'] {a : 𝓞 E}

lemma sub_one_mem_span_iff_atPlace {g i j} (hg : g ∈ Kf E n) :
  (g.val.val - 1) i j ∈ Ô E ∙ algebraMap _ _ a ↔ ∀ u, a ∈ u.asIdeal →
      v (((g.atPlace u).val - 1) i j) ≤
  u.intValuation a := mem_span_iff_valuation_le.trans (by aesop (add simp mem_Kf))

lemma inf_supportedOn_le_principalLevel {S} (h : ∀ w ∈ S, a ∉ w.asIdeal ∧ a ∉ (star w).asIdeal) :
  Kf .. ⊓ Gf.supportedOn n S ≤ principalLevel n a :=
  fun _ ⟨b, c⟩ ↦ ⟨b, by simp +contextual (disch := grind [star_star])
  [↓← mem_span_singleton_iff_exists_mul, ↓sub_one_mem_span_iff_atPlace b, Gf.mem_supportedOn.1 c]⟩

lemma block_embFin {E : Type} [Field E] [CMType E]
    (ε : _ ⊕ Unit ≃ n') γ : U.block ε ((stdSpace E n).embFin γ, 1) =
  stdEmbFin (U.block ε (γ, 1)) := by ext : 2; erw [stdSpace_embFin]; simp [← submatrix_map]

variable {E n : Type} [Field E] [CMType E] [Fintype n]
  (V : Space E n 1) (κ : Weight E)

/-- Algebraic modular forms of weight κ on a definite space V: functions f on G_f with open
right stabiliser and f(γg) = ρ_κ(γ)f(g) for rational γ, ρ_κ = `Space.weightRep`. -/
def Space.forms := SmoothForm V.embFin (V.weightRep κ.1 κ.2)

/-- The representation of the finite adelic unitary group on forms of weight κ on V by right
translation. -/
@[simps! -fullyApplied apply_apply_coe] def Space.formTranslation :=
  (rightRegular ..).subrepresentation (V.forms κ) fun a φ h ↦ (smoothFormRep _ _ a ⟨φ, h⟩).property

variable {V κ} {σ : ℂ →+* ℂ}
  {B : (WeylIndex n κ.1 → ℂ) →ₛₗ[σ] (WeylIndex n κ.1 → ℂ) →ₗ[ℂ] ℂ}
  (hB : ∀ γ v v', B (V.weightRep κ.1 κ.2 γ v) (V.weightRep κ.1 κ.2 γ v') = B v v')

include hB in
@[local simp] lemma pairing_mem_smoothInvariants (φ ψ : V.forms κ) :
    (fun g ↦ B (φ.val g) (ψ.val g)) ∈ smoothInvariants V.Γf := by
  refine ⟨Set.forall_mem_range.2 ?_, ?_⟩
  · intro γ g
    simp [φ.property.2 γ, ψ.property.2 γ, hB]
  · have smoothφ : IsOpen ((rightStab φ.val : Subgroup (Gf E n)) : Set (Gf E n)) := φ.property.1
    have smoothψ : IsOpen ((rightStab ψ.val : Subgroup (Gf E n)) : Set (Gf E n)) := ψ.property.1
    exact (rightStab φ.val ⊓ rightStab ψ.val).isOpen_mono
      (fun k hk g ↦ by
        change B (φ.val (g * k)) (ψ.val (g * k)) = _
        rw [hk.1 g, hk.2 g])
      (smoothφ.inter smoothψ)

variable (B) in
/-- For a σ-sesquilinear B invariant under the weight κ action of U(J)(E), V definite, the
pairing (φ, φ') ↦ ∫ B(φ(g), φ'(g)) dg of forms, over Γ\G_f with vol K₀ = 1. -/
def smoothPairing
    (hB : ∀ γ v v', B (V.weightRep κ.1 κ.2 γ v) (V.weightRep κ.1 κ.2 γ v') = B v v') :
    V.forms κ →ₛₗ[σ] V.forms κ →ₗ[ℂ] ℂ :=
  LinearMap.mk₂'ₛₗ σ (RingHom.id ℂ)
    (fun φ ψ ↦ classIntegral V.Γf (Kf ..) fun g ↦ B (φ.val g) (ψ.val g))
    (fun φ₁ φ₂ ψ ↦ by simp [classIntegral_add, ← Pi.add_def, hB])
    (fun c φ ψ ↦ by simp)
    (fun φ ψ₁ ψ₂ ↦ by simp [classIntegral_add, ← Pi.add_def, hB])
    (fun c φ ψ ↦ by simp)

lemma smoothPairing_formTranslation a φ φ' : smoothPairing B hB (V.formTranslation κ a φ)
    (V.formTranslation κ a φ') = smoothPairing B hB φ φ' :=
  map_classIntegral (.id _) a (pairing_mem_smoothInvariants hB φ φ') (by simp)

end

end GRH
