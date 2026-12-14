/-
Copyright (c) 2026 Carlo Perassi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carlo Perassi
-/
module

public import LeanPool.MoebiusSymmetry.FamilySphereClassification
public import LeanPool.MoebiusSymmetry.SphereActions

/-!
# FamilyAmbientGroup

The group of ambient Möbius symmetries of the extremal family, with its dilation and
inversion generators.

Vendored from `carlok/curve-symmetry-lean` at `ad8d394`.
-/

@[expose] public section

namespace CurveSymmetry

open OnePoint
noncomputable section

/-- Actual ambient Möbius symmetries, independently of the anticipated normal
forms or root conditions. The no-anti-map theorem excludes the other parity. -/
def familyAmbientGroup (m : ℕ) (α : ℂ) : Subgroup (Equiv.Perm Sphere) :=
  sphereMobiusHom.range ⊓ sphereSetStabilizer (sphericalFamily m α)

theorem mem_familyAmbientGroup_iff (m : ℕ) (α : ℂ) (f : Equiv.Perm Sphere) :
    f ∈ familyAmbientGroup m α ↔
      (∃ g : MobiusMatrix, ∀ p : Sphere, g • p = f p) ∧
        ∀ p, f p ∈ sphericalFamily m α ↔ p ∈ sphericalFamily m α := by
  constructor
  · rintro ⟨⟨g, hg⟩, hf⟩
    exact ⟨⟨g, fun p => congrArg (fun k : Equiv.Perm Sphere => k p) hg⟩, hf⟩
  · rintro ⟨⟨g, hg⟩, hf⟩
    exact ⟨⟨g, Equiv.ext hg⟩, hf⟩

theorem sphereDilationPerm_mem {m : ℕ} (hm : 0 < m) {α c : ℂ}
    (ha : α ≠ star α) (hα : ‖α‖ = 1) (hc : c ≠ 0) (hr : c ^ (2 * m) = 1) :
    sphereDilationPerm c hc ∈ familyAmbientGroup m α := by
  refine ⟨⟨dilationMatrix c hc, rfl⟩, ?_⟩
  intro p
  rw [sphereDilationPerm_apply]
  exact family_sphere_dilation_mem_iff hm ha hα hc hr p

theorem sphereInversionPerm_mem {m : ℕ} (hm : 0 < m) {α c : ℂ}
    (ha : α ≠ star α) (hα : ‖α‖ = 1) (hc : c ≠ 0)
    (hr : c ^ (2 * m) = star α ^ 2) :
    sphereInversionPerm c hc ∈ familyAmbientGroup m α := by
  refine ⟨⟨inversionMatrix c hc, rfl⟩, ?_⟩
  intro p
  rw [sphereInversionPerm_apply]
  exact family_sphere_inversion_mem_iff hm hα ha hc hr p

/-- The previously proved ambient completeness theorem now classifies the
elements of the independently defined actual transformation group. -/
theorem familyAmbientGroup_normal_forms {m : ℕ} (hm : 2 ≤ m) {α : ℂ}
    (ha : α ≠ star α) (hα : ‖α‖ = 1) (f : familyAmbientGroup m α) :
    ∃ c : ℂ, ∃ hc : c ≠ 0,
      (c ^ (2 * m) = 1 ∧ f.val = sphereDilationPerm c hc) ∨
      (c ^ (2 * m) = star α ^ 2 ∧ f.val = sphereInversionPerm c hc) := by
  obtain ⟨⟨g, hg⟩, hf⟩ := (mem_familyAmbientGroup_iff m α f.val).mp f.property
  have hi : ∀ p ∈ sphericalFamily m α, g • p ∈ sphericalFamily m α := by
    intro p hp
    rw [hg]
    exact (hf p).mpr hp
  obtain ⟨c, hc, ⟨hr, he⟩ | ⟨hr, he⟩⟩ := (family_mobius_self_filter hm ha hα g).mp hi
  · refine ⟨c, hc, Or.inl ⟨hr, ?_⟩⟩
    ext p
    rw [sphereDilationPerm_apply, ← hg, he]
  · refine ⟨c, hc, Or.inr ⟨hr, ?_⟩⟩
    ext p
    rw [sphereInversionPerm_apply, ← hg, he]

end
end CurveSymmetry
