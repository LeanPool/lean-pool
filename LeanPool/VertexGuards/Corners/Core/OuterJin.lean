/-
Copyright (c) 2026 Nicholas Amirsoleimani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicholas Amirsoleimani
-/
module

public import LeanPool.VertexGuards.Corners.Core.OuterA

/-! # The smallest fragment is not a Z: the results

Lemma 8.1; the proofs are in `OuterA`. A fragment is given with the kind `κ` of what lies behind
its second link `y`; `.jin c` means that it is a Z, and then `κ.jins = 1`. -/

@[expose] public section

noncomputable section

namespace VertexGuards
namespace Reg

variable {D V : Type} [DecidableEq D] {r : Rule V} {S : Reg D V} {d c x y : D} {k : ℕ}
  {X : Finset D} {v : V} {κ : Gate D} {A : Finset V}

/-! ## A fragment Z -/

/-- the special vertex `a = org y` of a Z has charge 2, and no other convex vertex uses it in
Lemma 7.4. The triangles of `X` at `a` are `t` and `J` -/
theorem MinSide.jin_a (M : Min r S d k) (h : MinSide r S d X x y (.jin c)) :
    S.net X (S.org y) = 2 ∧ ∀ v A, v ≠ S.org y → S.Pay X v A → S.org y ∉ A := h.net_a M

/-- The only critical pair in a Z is the reflex pair that defines it. So φ(X) = 0 and r(X) ≤ 1. If
r(X) = 1,
the other neighbor of `t` is plain; if there is a pair as in case (iii) of Lemma 7.4, then r(X) =
0 -/
theorem MinSide.jin_flags (M : Min r S d k) (h : MinSide r S d X x y (.jin c)) :
    S.phi X = 0 ∧ S.DD X ≤ 1 ∧ (S.DD X = 1 → S.HasWT (S.nb c)) ∧ (∀ v, ¬ S.Unc d X v) ∧
      ∀ v, S.mir.Unc d X v → S.DD X = 0 := h.jin_none M

/-- **Lemma 8.1**: the smallest fragment is not a Z. The vertices other than `p` and `a` have
together the charge r(X), which is at most 1. But a third convex vertex has a share in a charge of
2, or it
has charge 1 and r(X) = 0 -/
theorem MinSide.not_jin (M : Min r S d k) (h : MinSide r S d X x y κ) : κ.jins = 0 := h.no_jin M

end Reg
end VertexGuards
