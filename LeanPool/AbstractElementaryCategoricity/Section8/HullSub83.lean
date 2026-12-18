/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section8.HullReduct83

/-!
# Lemma 8.3: hulls in a sublanguage

The sort objects of the pair template (`X_H → Y_H → L_H`) are term hulls of one tuple in
nested sublanguages of the expanded sample language.  For `ψ : L₀ →ᴸ L` and
`φ₀ : K.τ →ᴸ L₀`, the `L₀`-hull of a tuple maps into its `L`-hull by `ψ.onTerm`; after
reducts this is a `τ`-embedding over the sample, and it is strong when both hulls are strong
in the sample (coherence).
-/

@[expose] public section

namespace AEC
namespace Hull83

universe u

open FirstOrder FirstOrder.Language Cardinal

variable {K : AbstractElementaryClass.{u}}


variable {L₀ L : Language.{u, u}} (ψ : L₀ →ᴸ L)

section SubHull

variable {M : Type u} [L.Structure M] {ι : Type}

/-- The `L₀`-hull of a tuple of an `L`-structure (computed in the reduct). -/
def subHull (v : ι → M) : Type u := @Hull L₀ M (ψ.reduct M) ι v


end SubHull

variable (φ₀ : K.τ →ᴸ L₀)

/-- The `τ`-model of the `L₀`-hull. -/
noncomputable def subHullModel {M : Type u} [L.Structure M] {ι : Type} (v : ι → M) : Model K.τ :=
  @red K L₀ φ₀ (subHull ψ v) (@hullStructure L₀ M (ψ.reduct M) ι v)


/-- The `L₀`-hull embedding into the sample, after reduct. -/
noncomputable def subHullEmb {M : Type u} [L.Structure M] {ι : Type} (v : ι → M) :
    (subHullModel ψ φ₀ v).carrier ↪[K.τ] (red (ψ.comp φ₀) M).carrier :=
  @redEmb K L₀ φ₀ (subHull ψ v) M (@hullStructure L₀ M (ψ.reduct M) ι v) (ψ.reduct M)
    (@hullEmb L₀ M (ψ.reduct M) ι v)


/-- Vertex LS witnesses for the sublanguage hulls. -/
def SubHullStrong (P : ∀ (M : Type u) [L.Structure M], Prop) : Prop :=
  ∀ (M : Type u) [L.Structure M], P M → ∀ {ι : Type} [Finite ι] [Nonempty ι] (v : ι → M),
    K.Strong (subHullEmb ψ φ₀ v)

/-- The admitted `L₀`-structures: reducts of admitted `L`-structures. -/
def reductClass (P : ∀ (M : Type u) [L.Structure M], Prop) :
    ∀ (M : Type u) [L₀.Structure M], Prop :=
  fun M inst₀ => ∃ inst : L.Structure M, @P M inst ∧ inst₀ = @LHom.reduct L₀ L ψ M inst

theorem hullStrong_reductClass {P : ∀ (M : Type u) [L.Structure M], Prop}
    (hP : SubHullStrong ψ φ₀ P) : HullStrong φ₀ (reductClass ψ P) := by
  intro M inst₀ hM ι hι hι' v
  obtain ⟨inst, hPM, rfl⟩ := hM
  exact hP M hPM v

section SubPieces

variable {P : ∀ (M : Type u) [L.Structure M], Prop} {c : (m : ℕ) → 0 < m → TpColor L m}
  (hc : ∀ (n : ℕ) (κ : Cardinal.{u}), Joint (TpSample P) n c κ)
  (hcoh : ∀ {m m' : ℕ} (hm' : 0 < m') (hm : 0 < m) (f : Fin m' ↪o Fin m),
    c m' hm' = tpRes f (c m hm))


end SubPieces

end Hull83
end AEC
