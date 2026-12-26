/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import Mathlib.Algebra.MonoidAlgebra.Defs
public import Mathlib.Combinatorics.Enumerative.Partition.YoungDiagram
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Finset.Sort
public import Mathlib.Order.Prod.Lex.Basic
public import Mathlib.GroupTheory.Perm.Sign

/-!
# Young symmetrizer

Public definition file used by the headline theorem statements in `Lieb/Frozen/`.

See Section 1.1 and Section 6.1 of `paper/paper.tex`.
-/

@[expose] public section

namespace Lieb

/-- The Young symmetrizer `c_p = b_p * a_p` in the complex group algebra `ℂ[S_n]` associated to
the canonical row-major numbering of the Young diagram of `p : Nat.Partition n`. -/
noncomputable def youngSymmetrizer {n : ℕ} (p : Nat.Partition n) :
    MonoidAlgebra ℂ (Equiv.Perm (Fin n)) :=
  let μ : YoungDiagram := YoungDiagram.ofPartition p
  let cellsLex : Finset (ℕ ×ₗ ℕ) := μ.cells.map ⟨toLex, toLex.injective⟩
  let e : Fin n ≃o cellsLex :=
    cellsLex.orderIsoOfFin ((Finset.card_map _).trans (YoungDiagram.card_ofPartition p))
  let P : Finset (Equiv.Perm (Fin n)) :=
    Finset.univ.filter fun σ => ∀ i : Fin n, (ofLex (e (σ i)).val).1 = (ofLex (e i).val).1
  let Q : Finset (Equiv.Perm (Fin n)) :=
    Finset.univ.filter fun σ => ∀ i : Fin n, (ofLex (e (σ i)).val).2 = (ofLex (e i).val).2
  let a : MonoidAlgebra ℂ (Equiv.Perm (Fin n)) :=
    ∑ σ ∈ P, MonoidAlgebra.single σ (1 : ℂ)
  let b : MonoidAlgebra ℂ (Equiv.Perm (Fin n)) :=
    ∑ σ ∈ Q, MonoidAlgebra.single σ ((Equiv.Perm.sign σ : ℤ) : ℂ)
  b * a

end Lieb
