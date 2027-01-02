/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C12.Spectrum
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Mix.Copies
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.ST.QScalar
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Pencil.Core.Consequences

/-!
# Seeding Mix with realizations of aligned vectors
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Mix

open scoped Quaternion

/-- Quaternionic row vectors assigned on all lanes. -/
def row (a : ℕ) : ℕ → Fin a → ℍ :=
  Function.extend (Function.uncurry μ)
    (fun p : Lane a × Fin 4 => Pi.single p.1.1 (qb p.2)) (fun _ => 0)

lemma row_μ {a : ℕ} (l : Lane a) (j) :
    row a (μ l j) = Pi.single l.1 (qb j) := by
  have h : Function.Injective (Function.uncurry (μ (a := a))) := by
    rintro ⟨l,i⟩ ⟨m,j⟩ e
    exact Prod.ext (μ_inj.mp e).1 (μ_inj.mp e).2
  exact h.extend_apply _ _ (l,j)

/-- Theorem interface producing a seed with lane copies from any lawful spectrum. -/
class SeedService : Prop where
  exists_seed {T : Tower} {W : Coh} {a : ℕ} [T.Laws] [W.C.Linear KB] [W.Strict]
    (S : C12.Spectrum T W a) [S.Laws] :
    ∃ A, Seed A ∧ LaneCopies A ∧ ∀ l : Lane a, S.Shows (A l) (row a)

end OAI.NumberTheory.BSD.RADCOM.Mix
