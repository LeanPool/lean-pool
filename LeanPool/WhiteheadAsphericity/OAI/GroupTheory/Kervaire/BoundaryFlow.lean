/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for this import.
-- Only the flow lemmas are used in the multi-row proof.
module

public import LeanPool.WhiteheadAsphericity.OAI.GroupTheory.Kervaire.Imports

/-! Boundary flows carried by the oriented bands of a diagram. -/

@[expose] public section

namespace OAI

noncomputable section

open Filter
open scoped Topology
open scoped CompactlySupported ComplexOrder
open MeasureTheory Filter
open scoped Topology
open Filter
open scoped Topology
open scoped ComplexOrder
open scoped lp ComplexConjugate
open scoped ComplexOrder
open MeasureTheory Measure Set Filter
open scoped Topology
open MeasureTheory ContinuousAlternatingMap Set VectorField
open scoped Topology ContDiff
open ContinuousAlternatingMap
open scoped ContDiff
open MeasureTheory NormedSpace
open scoped ContDiff
open Module Set ContinuousAlternatingMap
open Matrix Module
open scoped ContDiff Matrix.Norms.L2Operator
open scoped ComplexOrder
open scoped ContDiff
open NormedSpace Complex
open scoped ContDiff Matrix.Norms.L2Operator
open MeasureTheory Set Filter
open scoped Topology ContDiff
open Matrix

namespace KervaireFlow

section
variable {D Z : Type*} [Fintype D] [Fintype Z]

/-- The subspace of weights that change sign across each edge pairing. -/
def antisymmetric (θ : Equiv.Perm D) : Submodule ℝ (D → ℝ) where
  carrier := {γ | ∀ d, γ (θ d) = -γ d}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy d
    change x (θ d) + y (θ d) = -(x d + y d)
    rw [hx d, hy d, neg_add]
  smul_mem' := by
    intro r x hx d
    change r • x (θ d) = -(r • x d)
    rw [hx d, smul_neg]

/-- Literal sum of corner phases on each boundary circle. -/
def divergence (b : D → Z) : (D → ℝ) →ₗ[ℝ] (Z → ℝ) :=
  open scoped Classical in
  { toFun γ z := ∑ d, if b d = z then γ d else 0
    map_add' γ δ := by
      ext z
      simp only [Pi.add_apply, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro d _
      split_ifs <;> simp
    map_smul' r γ := by
      ext z
      simp only [Pi.smul_apply, RingHom.id_apply, Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro d _
      split_ifs <;> simp }

omit [Fintype Z] in
lemma divergence_single (b : D → Z) (d : D) (c : ℝ) :
    open scoped Classical in
    divergence b (Pi.single d c) = Pi.single (b d) c := by
  classical
  ext z
  simp only [divergence, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Finset.sum_eq_single d]
  · simp [Pi.single_apply, eq_comm]
  · intro e _ he
    simp [he]
  · simp

/-- Supported on the two ends of one band, including the harmless loop case. -/
def edgeFlow (θ : Equiv.Perm D) (d : D) : D → ℝ :=
  open scoped Classical in Pi.single d 1 - Pi.single (θ d) 1

omit [Fintype D] in
lemma edgeFlow_mem (θ : Equiv.Perm D) (hθ : ∀ d, θ (θ d) = d) (d : D) :
    edgeFlow θ d ∈ antisymmetric θ := by
  classical
  intro e
  change (Pi.single d 1 : D → ℝ) (θ e) - (Pi.single (θ d) 1 : D → ℝ) (θ e) =
    -((Pi.single d 1 : D → ℝ) e - (Pi.single (θ d) 1 : D → ℝ) e)
  have he : θ e = d ↔ e = θ d := by
    constructor
    · intro h
      simpa only [hθ] using congrArg θ h
    · intro h
      rw [h,hθ]
  simp only [Pi.single_apply, he, Equiv.apply_eq_iff_eq, eq_comm]
  ring

omit [Fintype Z] in
lemma divergence_edgeFlow (b : D → Z) (θ : Equiv.Perm D) (d : D) :
    open scoped Classical in
    divergence b (edgeFlow θ d) = Pi.single (b d) 1 - Pi.single (b (θ d)) 1 := by
  classical
  rw [edgeFlow, map_sub, divergence_single, divergence_single]

/-- Adjacency in the graph dual to the band sides, with orientations retained. -/
def Adj (b : D → Z) (θ : Equiv.Perm D) (x y : Z) : Prop :=
  ∃ d, b d = x ∧ b (θ d) = y

omit [Fintype Z] in
lemma difference_mem_range (b : D → Z) (θ : Equiv.Perm D)
    (hθ : ∀ d, θ (θ d) = d) {x y : Z}
    (hxy : Relation.ReflTransGen (Adj b θ) x y) :
    open scoped Classical in
    Pi.single x 1 - Pi.single y 1 ∈
      LinearMap.range ((divergence b).comp (antisymmetric θ).subtype) := by
  classical
  induction hxy with
  | refl => simp
  | @tail y z hxy hyz ih =>
    obtain ⟨d,rfl,rfl⟩ := hyz
    have hd : Pi.single (b d) 1 - Pi.single (b (θ d)) 1 ∈
        LinearMap.range ((divergence b).comp (antisymmetric θ).subtype) := by
      refine ⟨⟨edgeFlow θ d, edgeFlow_mem θ hθ d⟩, ?_⟩
      exact divergence_edgeFlow b θ d
    convert (LinearMap.range ((divergence b).comp (antisymmetric θ).subtype)).add_mem ih hd using 1
    ext z
    simp only [Pi.sub_apply, Pi.add_apply]
    ring

/-- Any total-zero boundary phases are
realized by antisymmetric phases on the paired slots of a connected diagram. -/
theorem exists_flow (b : D → Z) (θ : Equiv.Perm D) (hθ : ∀ d, θ (θ d) = d)
    (hconn : ∀ x y, Relation.ReflTransGen (Adj b θ) x y)
    (root : Z) (η : Z → ℝ) (hη : ∑ z, η z = 0) :
    open scoped Classical in
    ∃ γ : D → ℝ, (∀ d, γ (θ d) = -γ d) ∧
      ∀ z, (∑ d, if b d = z then γ d else 0) = η z := by
  classical
  let R := LinearMap.range ((divergence b).comp (antisymmetric θ).subtype)
  have he : η = ∑ z, η z • (Pi.single z 1 - Pi.single root 1) := by
    ext y
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
      mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hη, zero_mul, sub_zero]
    simp [Pi.single_apply]
  have hm : η ∈ R := by
    rw [he]
    apply Submodule.sum_mem
    intro z _
    exact R.smul_mem _ (difference_mem_range b θ hθ (hconn z root))
  obtain ⟨γ,hγ⟩ := hm
  refine ⟨γ,γ.property,?_⟩
  intro z
  exact congrFun hγ z
end

variable {D Z : Type*}
/-- Changing the disk successor to the boundary successor does not change
connectivity of the dual graph. -/
lemma dual_connected (b : D → Z) (hb : Function.Surjective b)
    (σ θ : Equiv.Perm D) (hθ : ∀ d, θ (θ d) = d)
    (hcycle : ∀ d, b (σ (θ d)) = b d)
    (hconn : ∀ d e, Relation.ReflTransGen (fun d e => e = σ d ∨ e = θ d) d e) :
    ∀ x y, Relation.ReflTransGen (Adj b θ) x y := by
  intro x y
  obtain ⟨d,rfl⟩ := hb x
  obtain ⟨e,rfl⟩ := hb y
  have hnext : ∀ a, b (σ a) = b (θ a) := by
    intro a
    simpa only [hθ] using hcycle (θ a)
  induction hconn d e with
  | refl => exact .refl
  | @tail a c h ha ih =>
    apply Relation.ReflTransGen.tail ih
    rcases ha with rfl | rfl
    · exact ⟨a,rfl,(hnext a).symm⟩
    · exact ⟨a,rfl,rfl⟩
end KervaireFlow

end

end OAI
