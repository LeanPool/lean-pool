/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import Mathlib.Algebra.DualNumber
public import Mathlib.Algebra.Module.StablyFree.Basic
public import LeanPool.GeneralizedRiemannHypothesis.Lib.General.Analysis.ZpowSum

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).

/-! General lemmas of commutative and general algebra (textbook or folklore). -/

@[expose] public section

namespace GRH

open DualNumber Module RingHom Algebra FinitePresentation Ideal Quotient TrivSqZeroExt

/-- Nakayama in tangent form: let x : S → V be a section of a finite type V-algebra, φ : V → k a
field point, I ⊆ ker x. If every k[ε]-point over φ lifting φ∘x that kills I kills ker x,
some b with b·ker x ⊆ I has φ(x(b)) ≠ 0. -/
lemma exists_mem_colon_of_tangent {V S k} [CommRing V] [CommRing S] [Algebra V S] [FiniteType V S]
    [Field k] [Algebra V k] {x : S →ₐ[V] V} {o} (e : (ofId V k).comp x = o) {I}
    (hI : I ≤ ker (x : S →+* V)) (h : ∀ w : S →ₐ[V] k[ε], (∀ s, (w s).fst = o s) →
    I ≤ ker (w : S →+* k[ε]) → ∀ s, (w s).snd = 0) : ∃ b ∈ I.colon (ker (x : S →+* V)),
    o b ≠ 0 := by
  algebraize [x.toRingHom]; by_contra! H
  have hx {a} : a ∈ ker (x : S →+* V) ↔ x a = 0 := mem_ker
  let ϖ a : Submodule.map I.mkQ (ker (x : S →+* V)) := ⟨_, a - ofId V S (x a), by simp, rfl⟩
  have := of_restrict_scalars_finitePresentation V S
  have := Finite.of_fg (N := ker (x : S →+* V))
    (ker_fG_of_surjective (ofId S V) (⟨_, x.commutes ·⟩))
  refine (@exists_ne _ ((LinearMap.liftBaseChangeEquiv _).nontrivial_congr.2 ((nontrivial_dual_iff
    _).2 ((mem_support_iff_nontrivial_residueField_tensorProduct ⟨_, ker_isPrime (o : S →+* k)⟩).1
    (mem_support_iff_of_finite.2 (I.annihilator_map_mkQ_eq_colon ▸ H))))) 0).elim fun l ↦ (· ?_)
  ext ⟨_, q, g, rfl⟩; convert h {
    toRingHom := ⟨⟨⟨fun s ↦ inl (o s) + inr ((l (ϖ s)).lift
      (ker (o : S →+* k)) _ le_rfl fun _ ↦ .mk0 _), ?_⟩, by
      have ϖ_mul s t : ϖ (s * t) = s • ϖ t + x t • ϖ s := by simp [ϖ, smul_def]; grind
      simp [ϖ_mul, @smul_def S, ← algebraMap_smul S, TrivSqZeroExt.ext_iff, ← e]; grind⟩, _, _⟩
    commutes' := _ } _ _ q <;>
    simp +contextual [← map_add, ϖ, sub_add_sub_comm, ← e, hx.1 g, TrivSqZeroExt.ext_iff,
    ← ZeroMemClass.zero_def, LE.le, hx.1 (hI _), eq_zero_iff_mem.2, algebraMap_eq_inl']

end GRH
