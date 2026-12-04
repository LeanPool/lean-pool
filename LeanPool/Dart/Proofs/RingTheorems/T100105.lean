/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.RingProperties.P79.Def
public import LeanPool.Dart.Proofs.RingTheorems.T214

/-! # `T100105` — a right FPF right primitive ring is simple Artinian

**Citation** (`T100105/CITE.yaml`): C. Faith, *Algebra II: Ring Theory*, Grundlehren 191
(1976), Exercise 24.25A, p. 219: a (right) FPF (right) primitive ring is simple Artinian.

**Scope.**  The left-handed form `T100105_left` is proved too
(`symmetric: true`).

Proof (left form): a faithful simple module `M` is finitely generated, so FPF gives a surjection
`Mⁿ ↠ R`; hence `R` is a semisimple (in particular left Artinian) module over itself.  A left
primitive ring is prime (`P9_of_P74_left`), and prime ∧ left Artinian ⟹ simple Artinian
(`T214`). -/

@[expose] public section

universe u

namespace DartLean



variable {R : Type u} [Ring R]

/-- A left primitive ring is prime. -/
theorem P9_of_P74_left (h : P74.left R) : P9 R := by
  obtain ⟨M, _, _, hs, hf⟩ := h
  intro a b hab
  by_contra hne
  push Not at hne
  obtain ⟨m, hm⟩ : ∃ m : M, b • m ≠ 0 := by
    by_contra h
    push Not at h
    exact hne.2 (eq_of_smul_eq_smul (α := M) fun m => by rw [h m, zero_smul])
  have htop : (R ∙ (b • m)) = ⊤ :=
    (hs.eq_bot_or_eq_top _).resolve_left (by simpa using hm)
  refine hne.1 (eq_of_smul_eq_smul (α := M) fun x => ?_)
  have hx : x ∈ R ∙ (b • m) := htop ▸ Submodule.mem_top
  obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hx
  rw [zero_smul, ← mul_smul, ← mul_smul, hab r, zero_smul]

/-- Left FPF ∧ left primitive ⟹ semisimple. -/
theorem isSemisimpleRing_of_P79_left_of_P74_left (h79 : P79.left R) (h74 : P74.left R) :
    IsSemisimpleRing R := by
  obtain ⟨M, _, _, hs, hf⟩ := h74
  have : Module.Finite R M := inferInstance
  obtain ⟨n, f, hsurj⟩ := h79 M this hf
  exact IsSemisimpleModule.of_surjective f hsurj

/-- Left-handed form of **T100105**: *left FPF ∧ left primitive ⟹ simple Artinian*. -/
theorem T100105_left : P79.left R ∧ P74.left R → P4 R := by
  rintro ⟨h79, h74⟩
  have : IsSemisimpleRing R := isSemisimpleRing_of_P79_left_of_P74_left h79 h74
  have : Nontrivial R := by
    obtain ⟨M, _, _, hs, hf⟩ := h74
    have : Nontrivial M := IsSimpleModule.nontrivial R M
    exact Module.nontrivial R M
  exact T214.mpr ⟨(inferInstance : IsArtinianRing R), P9_of_P74_left h74⟩

/-- **T100105** (DaRT side codes `3 ∧ 3 ⟹ 0`): *right FPF ∧ right primitive ⟹ simple Artinian*. -/
@[dart_ring_theorem]
theorem T100105 : P79.right R ∧ P74.right R → P4 R := fun h =>
  (SymmetricRingProperty.symmetric_iff R P4).mpr (T100105_left (R := Rᵐᵒᵖ) h)

end DartLean
