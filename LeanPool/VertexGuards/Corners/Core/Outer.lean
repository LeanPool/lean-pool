/-
Copyright (c) 2026 Nicholas Amirsoleimani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicholas Amirsoleimani
-/
module

public import LeanPool.VertexGuards.Corners.Core.OuterJin
public import LeanPool.VertexGuards.Corners.Core.OuterTwo
public import LeanPool.VertexGuards.Corners.Core.OuterD

/-! # The smallest fragment is inner and not a Z (Section 8)

The results are `MinSide.not_jin` in `OuterJin`, which is Lemma 8.1, and `MinSide.inner`, which is
Lemma 8.3. So `X` is an M_j or an inner A. Here `X` is given with its orientation: behind its link
`x` lies a plain triangle; behind its link `y` lies a plain triangle for the kind `.wall`, the
junction `J` of
a reflex pair for the kind `.jout c`, and if the kind is `.jin c`, then `X` is a Z. The proofs are
in
`OuterA`, `OuterB`, `OuterC`, and `OuterD`, and Lemma 8.2 is in `OuterTwo`. -/

@[expose] public section

noncomputable section

namespace VertexGuards
namespace Reg

variable {D V : Type} [DecidableEq D] {r : Rule V} {S : Reg D V} {d c x y : D} {k : ℕ}
  {X : Finset D} {v : V} {κ : Gate D} {A : Finset V}

/-! ## Outer fragments -/

/-- there is no critical pair in an outer fragment, so the sum of its charges is 4 + λ(X);
Lemmas 7.2 and 7.3 -/
theorem MinSide.outer_sum (M : Min r S d k) (h : MinSide r S d X x y κ)
    (ho : ¬ S.Inn X (S.org x)) : ∑ v ∈ S.nms X, S.net X v = 4 + S.lam X := h.sum_outer M ho

/-- case (iii) of Lemma 7.4 does not occur in an outer fragment, in neither orientation: its
junction would be `J`, and this contradicts Lemma 5.8 -/
theorem MinSide.outer_unc (M : Min r S d k) (h : MinSide r S d X x y κ) (hκ : κ.jins = 0)
    (ho : ¬ S.Inn X (S.org x)) (v : V) : ¬ S.Unc d X v ∧ ¬ S.mir.Unc d X v := h.unc_outer M hκ ho v

/-- the two copies of `p` have together a charge of at least 2 + λ(X); equation (8.1) -/
theorem MinSide.outer_net_p (M : Min r S d k) (h : MinSide r S d X x y κ)
    (ho : ¬ S.Inn X (S.org x)) :
    2 + (S.lam X : ℤ) ≤ S.net X (S.org x) ∧ S.lam X ≤ 2 := h.net_outer M ho

/-- There is a loaded wall `q` in `X` such that every vertex other than `p` and the ends of `q`
has charge 0.
The triangles of `X` at both links to the rest are plain, and their walls end at `p`;
equation (8.2) -/
theorem MinSide.outer_ends (M : Min r S d k) (h : MinSide r S d X x y κ) (hκ : κ.jins = 0)
    (ho : ¬ S.Inn X (S.org x)) :
    ∃ q ∈ X, 0 < S.dm q ∧ S.WT (S.pv x) ∧ S.WT (S.nx y) ∧ (S.res X).tot (S.org x) < 1 ∧
      ∀ v ∈ S.nms X, v ≠ S.org x → v ≠ S.org q → v ≠ S.dst q → S.net X v = 0 := h.ends_outer M hκ ho

/-- **Lemma 8.3**: the smallest fragment is inner, if it is not a Z -/
theorem MinSide.inner (M : Min r S d k) (h : MinSide r S d X x y κ) (hκ : κ.jins = 0) :
    S.Inn X (S.org x) := h.is_inner M hκ

end Reg
end VertexGuards
