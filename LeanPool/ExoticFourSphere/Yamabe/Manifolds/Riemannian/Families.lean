/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import LeanPool.ExoticFourSphere.Yamabe.Manifolds.Bundle.OrthogonalAction

/-!
# Parameterized families of metrics and solder fields
-/

namespace ExoticFourSphere

@[expose] public section

noncomputable section
namespace Yamabe.Manifolds

open Filter Set Topology
open scoped Yamabe.NormedInstances

variable {X : Type*} [TopologicalSpace X] [Space X]
  {E : Type*} [Model X E] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {T : Type*} [TopologicalSpace T] [Space T]

namespace Riemannian

variable (n : ℕ∞) (g : T → Riemannian X)

/-- A family of metrics, jointly regular in space and parameters. -/
abbrev MetricFamilyWithin (s : Set X) (p : T) (x : X) :=
  ((tangentBundle X).pull Prod.snd).SmoothFiberMetricWithin n (fun z =>
    g z.1 z.2) (Prod.snd ⁻¹' s) (p, x)

/-- Abbreviation for `MetricFamilyWithin n g univ`. -/
abbrev MetricFamilyAt := MetricFamilyWithin n g univ
/-- The condition `∀ p x, x ∈ s → MetricFamilyWithin n g s p x`. -/
def MetricFamilyOn (s : Set X) := ∀ p x, x ∈ s → MetricFamilyWithin n g s p x
/-- The condition `∀ p x, MetricFamilyAt n g p x`. -/
def MetricFamily := ∀ p x, MetricFamilyAt n g p x

end Riemannian

namespace Solder

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  (P : VectorBundle X V) (n : ℕ∞) (θ : T → Solder X V)

/-- A family of solder fields, jointly regular in space and parameters. -/
def RegularFamilyWithin (s : Set X) (p : T) (x : X) : Prop :=
  (((tangentBundle X).hom P).pull Prod.snd).SmoothSectionWithin n (fun z =>
    θ z.1 z.2) (Prod.snd ⁻¹' s) (p, x) ∧
    ∀ᶠ z in 𝓝[insert (p, x) (Prod.snd ⁻¹' s)] (p, x), (θ z.1 z.2).IsInvertible

/-- Regular family at defined by `RegularFamilyWithin P n θ univ`. -/
def RegularFamilyAt := RegularFamilyWithin P n θ univ
/-- The condition `∀ p x, x ∈ s → RegularFamilyWithin P n θ s p x`. -/
def RegularFamilyOn (s : Set X) := ∀ p x, x ∈ s → RegularFamilyWithin P n θ s p x
/-- The condition `∀ p x, RegularFamilyAt P n θ p x`. -/
def RegularFamily := ∀ p x, RegularFamilyAt P n θ p x

end Solder

namespace Bundle

variable {G : Type*} [Group G] [TopologicalSpace G] [Space G]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [OrthogonalAction G V]
  (P : Bundle X G) (n : ℕ∞) (θ : T → Solder X V)

/-- Abbreviation for `Solder.RegularFamilyWithin (P.push (OrthogonalAction.rot G V)) n θ`. -/
abbrev SolderFamilyWithin := Solder.RegularFamilyWithin (P.push (OrthogonalAction.rot G V)) n θ
/-- Abbreviation for `Solder.RegularFamilyAt (P.push (OrthogonalAction.rot G V)) n θ`. -/
abbrev SolderFamilyAt := Solder.RegularFamilyAt (P.push (OrthogonalAction.rot G V)) n θ
/-- Abbreviation for `Solder.RegularFamilyOn (P.push (OrthogonalAction.rot G V)) n θ`. -/
abbrev SolderFamilyOn := Solder.RegularFamilyOn (P.push (OrthogonalAction.rot G V)) n θ
/-- Abbreviation for `Solder.RegularFamily (P.push (OrthogonalAction.rot G V)) n θ`. -/
abbrev SolderFamily := Solder.RegularFamily (P.push (OrthogonalAction.rot G V)) n θ

end Bundle
end Yamabe.Manifolds

end

end

end ExoticFourSphere
