/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P2.Def
public import LeanPool.Dart.Proofs.RingProperties.P12.Def
public import LeanPool.Dart.Proofs.RingTheorems.T193
public import LeanPool.Dart.Proofs.RingTheorems.T579

/-! # Database of Ring Theory logic entry 000584 -/

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- DART `LOG_000584` (`app = "ring"`, `active = true`, `variety = 0`, citation `CITE_000678`,
Lam, *Lectures on Modules and Rings*, Theorem 9.30, p. 297): *"ring is subdirectly irreducible
AND ring is strongly regular ===> ring is division ring"*.

`P178` (subdirectly irreducible) and `P12` (strongly regular = von Neumann regular ∧ reduced)
are both `SymmetricRingProperty`s, as is `P2` (division ring), so no `.left`/`.right`
bookkeeping is needed; the statement is literally `P178 R ∧ P12 R → P2 R`.

Lam's Theorem 9.30 itself only states "strongly regular ↔ von Neumann regular ∧ reduced; such a
ring is a subdirect product of division rings" — it does not mention subdirect irreducibility at
all, and the actual argument combining the two hypotheses into a division ring already sits in
this repo as the backward direction of `T193` (`LOG_000193`, "division ring ↔ directly
irreducible ∧ strongly regular"), so this theorem is a two-step chain rather than a fresh proof:

* `T579` (`LOG_000579`): subdirectly irreducible `⟹` directly irreducible, i.e. every *central*
  idempotent of `R` is `0` or `1` (`P38`). (`P178 R → P38 R`.)
* `T193`'s `←` direction: `P38 R ∧ P12 R → P2 R` (given `[Nontrivial R]`), via the helper
  `T193_isUnit_of_directlyIrreducible_of_stronglyRegular`: for `a ≠ 0`, von Neumann regularity
  gives `x` with `a = a * x * a`; both `a * x` and `x * a` are idempotent, hence central by
  reducedness, hence (by direct irreducibility) each is `0` or `1`; ruling out `0` in both cases
  (it would force `a = 0`) leaves `a * x = x * a = 1`, i.e. `a` is a unit.

Chaining these two gives `P178 R ∧ P12 R → P2 R` directly. The only bookkeeping this file adds
is `Nontrivial R`, which `T193` needs as an instance argument: it is extracted from `P178`'s
witness ideal `I ≠ ⊥` (a zero/subsingleton ring has only one two-sided ideal, so `I ≠ ⊥` is
already impossible there). -/
@[dart_ring_theorem]
theorem T584 : P178 R ∧ P12 R → P2 R := by
  rintro ⟨hsi, hp12⟩
  have hR : Nontrivial R := by
    by_contra hnt
    rw [not_nontrivial_iff_subsingleton] at hnt
    obtain ⟨I, hI, -⟩ := hsi
    exact hI (SetLike.ext fun x => by simp [Subsingleton.elim x 0])
  exact T193.mpr ⟨T579 hsi, hp12⟩

end DartLean
