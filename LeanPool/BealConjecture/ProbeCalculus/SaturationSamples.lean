/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for Lean 4.36.0 and Mathlib v4.36.0.

module
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Basic.Countable.Defs

/-! # Saturation Samples in the Probe Calculus development -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Beal.ProbeCalculus.Internal.Saturation

variable {ι : Type} {Tag : Type 1}

open scoped Classical in
/-- An index identifying a sample in the saturation construction. -/
inductive Address (Args : Tag → ι → Type)
  | root
  | fresh (r : ℕ) (tag : Tag) (n : ℕ) (f : ∀ i, (Fin n → ℕ) → Args tag i)
      (children : Fin n → Address Args)

open scoped Classical in
/-- The sample for the probe model, given by `Address Args → ℕ`. -/
abbrev Sample (Args : Tag → ι → Type) := Address Args → ℕ

variable {Args : Tag → ι → Type}

open scoped Classical in
/-- The nonce of type `Address Args → ℕ | .root => 0 | .fresh r _ _ _ _ => r` used in the probe
  model. -/
def Address.nonce : Address Args → ℕ
  | .root => 0
  | .fresh r _ _ _ _ => r

open scoped Classical in
/-- Extract the request associated with the sampled address, when present. -/
def Address.request : Address Args → Option (Σ tag, ∀ i, Sample Args → Args tag i)
  | .root => none
  | .fresh _ tag _ f children => some ⟨tag, fun i ω => f i (ω ∘ children)⟩

open scoped Classical in
/-- Projection of the sample space onto one chart. -/
structure Projection (Args : Tag → ι → Type) (C : ι → Type) where
  /-- The map of `Projection`, of type `∀ i, Sample Args → C i`. -/
  map : ∀ i, Sample Args → C i
  surj : ∀ i, Function.Surjective (map i)
  /-- The supp of `Projection`, of type `Finset (Address Args`. -/
  supp : Finset (Address Args)
  dep : ∀ i ⦃ω ω'⦄, Set.EqOn ω ω' supp → map i ω = map i ω'

variable {C : ι → Type} (p : Projection Args C)

open scoped Classical in
/-- Coordinates request `(tag,x)` at some fresh address. -/
theorem Projection.exists_address (tag : Tag) (x : ∀ i, C i → Args tag i) :
    ∃ a ∉ p.supp, a.request = some ⟨tag, fun i ω => x i (p.map i ω)⟩ := by
  obtain ⟨r,hr⟩ := Infinite.exists_notMem_finset (p.supp.image Address.nonce)
  let n := Fintype.card p.supp
  let e : Fin n ≃ p.supp := (Fintype.equivFin p.supp).symm
  let c := Subtype.val ∘ e
  have hc := Subtype.val_injective.comp e.injective
  refine ⟨Address.fresh r tag n (fun i y => x i (p.map i (Function.extend c y 0))) c,
    fun h => hr (Finset.mem_image_of_mem _ h), ?_⟩
  rw [Address.request]
  congr 2
  funext i ω
  apply congrArg (x i)
  apply p.dep
  intro a ha
  obtain ⟨k,rfl⟩ : ∃ k, c k = a := ⟨e.symm ⟨a,ha⟩, by simp [c]⟩
  exact hc.extend_apply _ _ _

variable (Y : ι → Type) [∀ i, Finite (Y i)] [∀ i, Nonempty (Y i)]

open scoped Classical in
/-- Use an address as a variable (via a surjection from ℕ). -/
def letter (a : Address Args) (i : ι) (ω : Sample Args) : Y i :=
  (exists_surjective_nat (Y i)).choose (ω a)

open scoped Classical in
/-- The root projection. -/
def Projection.root : Projection Args Y where
  map := letter Y .root
  surj i y := by
    obtain ⟨r,hr⟩ := (exists_surjective_nat (Y i)).choose_spec y
    exact ⟨fun _ => r, hr⟩
  supp := {.root}
  dep i _ _ e := congrArg (exists_surjective_nat (Y i)).choose (e <| Finset.mem_singleton_self _)

open scoped Classical in
/-- Add a fresh variable to the chart projection. -/
def Projection.fresh (a : Address Args) (ha : a ∉ p.supp) :
    Projection Args (fun i => C i × Y i) where
  map i ω := (p.map i ω, letter Y a i ω)
  surj i z := by
    obtain ⟨ω,hω⟩ := p.surj i z.1
    obtain ⟨r,hr⟩ := (exists_surjective_nat (Y i)).choose_spec z.2
    refine ⟨Function.update ω a r, Prod.ext ((p.dep i ?_).trans hω) ?_⟩
    · exact fun _ hk => Function.update_of_ne (by rintro rfl; contradiction) _ _
    · simpa only [letter, Function.update_self] using hr
  supp := insert a p.supp
  dep i _ _ e := Prod.ext (p.dep i (fun _ h => e (Finset.mem_insert_of_mem h)))
    (congrArg (exists_surjective_nat (Y i)).choose (e <| Finset.mem_insert_self ..))

end OAI.NumberTheory.Beal.ProbeCalculus.Internal.Saturation
