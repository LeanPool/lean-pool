/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P67.Def
public import LeanPool.Dart.Proofs.RingProperties.P168.Def
public import LeanPool.Dart.Proofs.Valuation.AlmostMaximal

/-! # Database of Ring Theory logic entry 000516 -/

@[expose] public section

universe u

namespace DartLean

variable {R : Type u} [Ring R]

/-- DART `LOG_000516`: "ring is FGC ===> ring is Bezout on the left and right".

`P168` (FGC: every finitely generated module is a direct sum of cyclic modules) is
`commutative_only`, so it carries an `IsMulCommutative R`; `P67` (Bézout: every finitely
generated ideal is principal) is a plain `RingProperty`, and DART's side code here is 1
("on the left and right"), i.e. `P67.left R ∧ P67.right R`. Over a commutative ring the two
halves coincide (`RingProperty.right_of_isMulCommutative`), so all the content is in the left
half.

**Proved.** The left half — FGC ⟹ Bézout — is the first half of Brandal, LNM 723,
**Lemma 4.6** (p. 36): given a finitely generated ideal `I`, FGC writes `I` as a direct sum of
cyclic ideals `R aᵢ` (finitely many, since `I` is finitely generated); at each maximal ideal `P`
the localization `R_P` is again FGC (**Lemma 4.1(3)**, `DartLean.isFGCRing_of_isLocalization`) and
hence a valuation ring (**Prop. 4.3** = Gill 1971 / Lafon 1971,
`DartLean.ideal_total_of_isFGCRing`), so at most one `aᵢ` survives in `R_P`; therefore
`I_P = R_P·(∑ aᵢ)` for every `P`, and `I = R·(∑ aᵢ)` by **Lemma 2.1(1)**
(`Ideal.eq_of_localization_maximal`).  All of this lives in
    `DartLean/Slop/Valuation/AlmostMaximal.lean`
as `DartLean.isBezout_of_isFGCRing`.

It is *not* Warfield's theorem: Warfield, Proc. AMS 25 (1970), characterizes rings whose finitely
*presented* modules are *summands* of sums of cyclics, which is only the local/Prüfer half and does
not give Bézout. It is also *not* a formal consequence of a single decomposition: a finitely
generated ideal that happens to be a direct sum of cyclic submodules need not be principal (in
`k[x,y]/(xy)`, `(x,y) = Rx ⊕ Ry` is a direct sum of two cyclics and is not principal — that ring is
simply not FGC); the FGC hypothesis really is used at the *localizations*.
-/
@[dart_ring_theorem]
theorem T516 : P168 R → P67.left R ∧ P67.right R := by
  intro h
  dsimp [P168] at h
  obtain ⟨hcomm, hfgc⟩ := h
  let : CommRing R := IsMulCommutative.instCommRing
  have hleft : P67.left R := isBezout_of_isFGCRing hfgc
  exact ⟨hleft, RingProperty.right_of_isMulCommutative hcomm hleft⟩

end DartLean
