/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module  -- Adapted for Lean Pool from upstream.

public import LeanPool.MatrixProductStateFundamentalTheorem.QICLean.Algebra.Combinatorics.FinSum

/-!
# Configurations of a system of sites

A system of sites assigns a basis type `X v` to every site `v : V`; it stands for the tensor
product `⊗_v ℂ^{X v}`, whose standard basis is indexed by the configurations `(v : V) → X v`.
A region is a finite set `D` of sites. Its configurations are the families `(v : D) → X v`,
and every configuration of the system is a pair of a configuration of `D` and a configuration
of the sites outside `D`.

The basis types are arbitrary. One local dimension `d` on sites `ι` is the system
`fun _ : ι ↦ Fin d`, with configurations `ι → Fin d`; site-dependent dimensions `n : V → ℕ`
are the system `fun v ↦ Fin (n v)`. Both are instances by unfolding, so a statement about a
system `X` applies to them as it stands.

## Main definitions

* `ManyBody.Config` — configurations of a system.
* `ManyBody.RegionConfig`, `ManyBody.ComplConfig` — configurations of a region and of its
  complement.
* `ManyBody.Qudits` — the system with the basis `Fin d` at every site.
* `ManyBody.cutEquiv` — a configuration as a pair of a configuration of a region and one of
  its complement.
* `ManyBody.complementEquiv` — configurations outside a region as configurations of the
  complement region.
* `ManyBody.regionUnionEquiv` — a configuration of a disjoint union of two regions as a pair of
  configurations of the two regions.
-/

@[expose] public section

namespace ManyBody

variable {V : Type*}

/-- Configurations of a system of sites with basis types `X`: the index type of the standard
basis of `⊗_v ℂ^{X v}`. -/
abbrev Config (X : V → Type*) := (v : V) → X v

/-- The system with the basis `Fin d` at every site of `V`. -/
abbrev Qudits (V : Type) (d : ℕ) : V → Type := fun _ ↦ Fin d

/-- Configurations of a region `D`. -/
abbrev RegionConfig (X : V → Type*) (D : Finset V) := (v : {v // v ∈ D}) → X v

/-- Configurations of the sites outside a region `D`. -/
abbrev ComplConfig (X : V → Type*) (D : Finset V) := (v : {v // v ∉ D}) → X v

variable [DecidableEq V]

/-- The cut of a configuration into its parts on a region `D` and outside it. -/
abbrev cutEquiv (X : V → Type*) (D : Finset V) :
    Config X ≃ RegionConfig X D × ComplConfig X D :=
  Equiv.piEquivPiSubtypeProd (· ∈ D) X

section RegionUnion

variable {β : V → Type*}

/-- Configurations of a disjoint union of regions are pairs of configurations. -/
def regionUnionEquiv {X T : Finset V} (hXT : Disjoint X T) :
    RegionConfig β (X ∪ T) ≃ RegionConfig β X × RegionConfig β T where
  toFun σ := (fun v ↦ σ ⟨v.val, Finset.mem_union_left T v.property⟩,
    fun v ↦ σ ⟨v.val, Finset.mem_union_right X v.property⟩)
  invFun p v := if h : v.val ∈ X then p.1 ⟨v.val, h⟩ else
    p.2 ⟨v.val, (Finset.mem_union.mp v.property).resolve_left h⟩
  left_inv σ := by
    funext v
    by_cases h : v.val ∈ X <;> simp [h]
  right_inv p := by
    ext v
    · simp [v.property]
    · have : v.val ∉ X := fun hv ↦ Finset.disjoint_left.mp hXT hv v.property
      simp [this]

@[simp] theorem regionUnionEquiv_apply_fst {X T : Finset V} (hXT : Disjoint X T)
    (σ : RegionConfig β (X ∪ T)) (v : {v // v ∈ X}) :
    (regionUnionEquiv hXT σ).1 v = σ ⟨v.val, Finset.mem_union_left T v.property⟩ := rfl

@[simp] theorem regionUnionEquiv_apply_snd {X T : Finset V} (hXT : Disjoint X T)
    (σ : RegionConfig β (X ∪ T)) (v : {v // v ∈ T}) :
    (regionUnionEquiv hXT σ).2 v = σ ⟨v.val, Finset.mem_union_right X v.property⟩ := rfl

end RegionUnion

variable {X : V → Type*} {D : Finset V}

/-- At a site of `D`, the configuration glued from `x` on `D` and `y` outside `D` takes the
value of `x`. -/
theorem cutEquiv_symm_apply_mem (x : RegionConfig X D) (y : ComplConfig X D) {v : V}
    (hv : v ∈ D) : (cutEquiv X D).symm (x, y) v = x ⟨v, hv⟩ := by
  simp [Equiv.piEquivPiSubtypeProd, hv]

/-- At a site outside `D`, the configuration glued from `x` on `D` and `y` outside `D` takes
the value of `y`. -/
theorem cutEquiv_symm_apply_not_mem (x : RegionConfig X D) (y : ComplConfig X D) {v : V}
    (hv : v ∉ D) : (cutEquiv X D).symm (x, y) v = y ⟨v, hv⟩ := by
  simp [Equiv.piEquivPiSubtypeProd, hv]

/-- Two configurations have the same part on `D` exactly when they agree on `D`. -/
theorem cutEquiv_fst_eq_iff {σ τ : Config X} :
    (cutEquiv X D σ).1 = (cutEquiv X D τ).1 ↔ ∀ v ∈ D, σ v = τ v :=
  ⟨fun h v hv ↦ congrFun h ⟨v, hv⟩, fun h ↦ funext fun v ↦ h v.val v.property⟩

/-- Two configurations have the same part outside `D` exactly when they agree outside `D`. -/
theorem cutEquiv_snd_eq_iff {σ τ : Config X} :
    (cutEquiv X D σ).2 = (cutEquiv X D τ).2 ↔ ∀ v ∉ D, σ v = τ v :=
  ⟨fun h v hv ↦ congrFun h ⟨v, hv⟩, fun h ↦ funext fun v ↦ h v.val v.property⟩

section Compl

variable [Fintype V]

variable (X D) in
/-- Configurations outside `D` are configurations of the complement region `Dᶜ`. -/
def complementEquiv : ComplConfig X D ≃ RegionConfig X Dᶜ where
  toFun x v := x ⟨v, Finset.mem_compl.mp v.property⟩
  invFun x v := x ⟨v, Finset.mem_compl.mpr v.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The relabelling of configurations onto `Dᶜ` reads a configuration outside `D` at the
corresponding site. -/
theorem complementEquiv_apply (x : ComplConfig X D) (v : {v // v ∈ Dᶜ}) :
    complementEquiv X D x v = x ((Finset.complSubtypeEquiv D).symm v) :=
  rfl

end Compl

end ManyBody
