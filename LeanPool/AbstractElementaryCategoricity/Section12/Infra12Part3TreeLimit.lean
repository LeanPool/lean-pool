/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section12.Infra12Part3TreeLimitRef
public import LeanPool.AbstractElementaryCategoricity.Section11.Claim1112Bounded

/-!
- result: Lemma 12.3 (Joint boundary comparisons)
- source: source/openai-tex/build/sections/12-geometric-boundaries.tex:172-178
- step: (t2) a limit level ℓ (ℓ.card < µ) over a stage of strict height ℓ: unions along each branch
  and in the reference chain (the chain-union property over Iio ℓ), with the union of the boundary
  maps (well defined by commutation and injectivity, onto by the cover clause); no reference step
  or test is needed at a limit.
- excerpt: aec.tex 4716 "At a limit i ≤ ε, take unions along each branch and in the reference
  chain. The lower-dimensional working scheme has the chain and common-upper-bound properties, and
  these unions have size µ. The coherent boundary maps have unions which are onto the reference
  boundary: each previous reference vertex was already the image of the corresponding branch
  vertex. Thus the invariant persists."
- note: stub (Dec 15), REPAIR OF STUB DECOMPOSITION: piece of `infra_12_3_up_tree` (t0 stages
  `StrictTree` in Section12/StrictTree.lean; t1 successor top level `infra_12_3_tree_succ`; t2
  limit top level `infra_12_3_tree_limit`; t3 recursion: root `infra_12_3_tree_root`, adding a top
  level `infra_12_3_tree_extend`, unions of chains of stages `infra_12_3_tree_union`, Zorn
  `infra_12_3_tree_zorn`; t4 reading the stage of strict height succ ε as a BranchTree
  `infra_12_3_tree_out`, and the assembly); no hypothesis beyond `infra_12_3_up_tree`'s own. Split
  (Dec 15, REPAIR OF STUB DECOMPOSITION) into `infra_12_3_tree_limit_face` (union of a coherent
  family of isomorphisms on one face), `infra_12_3_tree_limit_bunion` (the union of the boundary
  maps, a prescribed boundary isomorphism), `infra_12_3_tree_limit_branch` (the union along each
  branch) and `infra_12_3_tree_limit_ref` (the union of the reference chain), with this assembly:
  the levels below ℓ are indexed by ℓ.ToType (in the systems' universe; Set.Iio ℓ is not) through
  `limIdx` (StrictTree.lean); the inclusion of level i into a union is the stage inclusion into
  level `limIdx (ToType.mk ⟨i, _⟩)` followed by the union arrow, so no casts are needed; the copy
  of f is the image of the root copy; the reference step and the tests are vacuous since a limit is
  not a successor.
-/
@[expose] public section

namespace AEC
section

universe u

open FirstOrder Cardinal


theorem infra_12_3_tree_limit (K : AbstractElementaryClass.{u}) (D : MinimalData K)
    (SD : StableDiagram K) {m : ℕ} {L Q : Set (Finset (Fin m))} {μ : Cardinal.{u}}
    {α β : Type u} {X : GeometricSystem K m L} {PX : X.IsPointed D}
    {f : α → (X.vertex Finset.univ).carrier} (hlim : ChainUnionAt D m L μ)
    {ℓ : Ordinal.{u}} (T : StrictTree K D SD L Q μ ℓ β X PX f) (hℓ : Order.IsSuccLimit ℓ)
    (hcard : ℓ.card < μ) : Nonempty T.TopData := by
  classical
  have hcomp : ∀ {A B C : GeometricSystem K m L} (p : GeometricArrow K A B)
      (q : GeometricArrow K B C) t x, (p.compArrow q).onVertex t x =
        q.onVertex t (p.onVertex t x) := by
    intro A B C p q t x; rw [GeometricArrow.compArrow_onVertex]; rfl
  have hcompP : ∀ {A B C : GeometricSystem K m L} {PA : A.IsPointed D} {PB : B.IsPointed D}
      {PC : C.IsPointed D} {p : GeometricArrow K A B} {q : GeometricArrow K B C},
      p.IsPointed PA PB → q.IsPointed PB PC → (p.compArrow q).IsPointed PA PC := by
    intro A B C PA PB PC p q hp hq t
    rw [GeometricArrow.compArrow_onVertex, FirstOrder.Language.Embedding.comp_assoc, hp t, hq t]
  have hℓ0 : (0 : Ordinal.{u}) < ℓ := pos_iff_ne_zero.2 hℓ.ne_bot
  choose U PU hU g hgP hgc hgcov using infra_12_3_tree_limit_branch K D SD hlim T hℓ hcard
  obtain ⟨R, PR, hR, gR, hgRP, hgRc, hgRcov⟩ := infra_12_3_tree_limit_ref K D SD hlim T hℓ hcard
  let κ : ∀ {i : Ordinal.{u}}, i < ℓ → ℓ.ToType := fun {i} hi => Ordinal.ToType.mk ⟨i, hi⟩
  have hκ : ∀ {i : Ordinal.{u}} (hi : i < ℓ), i ≤ limIdx (κ hi) := by
    intro i hi; simp [κ, limIdx]
  let incC : ∀ {i : Ordinal.{u}} (hi : i < ℓ) (η : Set.Iio ℓ → Bool),
      GeometricArrow K (T.C i hi (branchRestrict hi.le η)) (U η) := fun {i} hi η =>
    (T.incC (hκ hi) (limIdx_lt (κ hi)) (branchRestrict (limIdx_lt (κ hi)).le η)).compArrow
      (g η (κ hi))
  let incR : ∀ {i : Ordinal.{u}} (hi : i < ℓ), GeometricArrow K (T.R i hi) R := fun {i} hi =>
    (T.incR (hκ hi) (limIdx_lt (κ hi))).compArrow (gR (κ hi))
  -- the arrow from level i agrees with the route through any level above i
  have hinc : ∀ {i : Ordinal.{u}} (hi : i < ℓ) (η : Set.Iio ℓ → Bool) (k : ℓ.ToType)
      (hk : i ≤ limIdx k) t x, (incC hi η).onVertex t x =
        (g η k).onVertex t ((T.incC hk (limIdx_lt k) (branchRestrict (limIdx_lt k).le
          η)).onVertex t x) := by
    intro i hi η k hk t x
    change ((T.incC (hκ hi) (limIdx_lt (κ hi)) (branchRestrict (limIdx_lt (κ hi)).le η)).compArrow
      (g η (κ hi))).onVertex t x = _
    refine (hcomp _ _ t x).trans ?_
    rcases le_total (κ hi) k with h | h
    · exact (hgc η (κ hi) k h t _).symm.trans (congrArg ((g η k).onVertex t)
        (T.incC_comp (hκ hi) (limIdx_le h) (limIdx_lt k) (branchRestrict (limIdx_lt k).le η) t x))
    · exact (congrArg ((g η (κ hi)).onVertex t) (T.incC_comp hk (limIdx_le h) (limIdx_lt (κ hi))
        (branchRestrict (limIdx_lt (κ hi)).le η) t x).symm).trans (hgc η k (κ hi) h t _)
  have hincR : ∀ {i : Ordinal.{u}} (hi : i < ℓ) (k : ℓ.ToType) (hk : i ≤ limIdx k) t x,
      (incR hi).onVertex t x = (gR k).onVertex t ((T.incR hk (limIdx_lt k)).onVertex t x) := by
    intro i hi k hk t x
    change ((T.incR (hκ hi) (limIdx_lt (κ hi))).compArrow (gR (κ hi))).onVertex t x = _
    refine (hcomp _ _ t x).trans ?_
    rcases le_total (κ hi) k with h | h
    · exact (hgRc (κ hi) k h t _).symm.trans (congrArg ((gR k).onVertex t)
        (T.incR_comp (hκ hi) (limIdx_le h) (limIdx_lt k) t x))
    · exact (congrArg ((gR (κ hi)).onVertex t)
        (T.incR_comp hk (limIdx_le h) (limIdx_lt (κ hi)) t x).symm).trans (hgRc k (κ hi) h t _)
  have hincC_comp : ∀ {i j : Ordinal.{u}} (hij : i ≤ j) (hj : j < ℓ) (η : Set.Iio ℓ → Bool)
      (t : Finset (Fin m))
      (x : ((T.C i (hij.trans_lt hj) (branchRestrict (hij.trans hj.le) η)).vertex t).carrier),
      (incC hj η).onVertex t ((T.incC hij hj (branchRestrict hj.le η)).onVertex t x) =
        (incC (hij.trans_lt hj) η).onVertex t x := by
    intro i j hij hj η t x
    exact (hinc hj η (κ hj) (hκ hj) t _).trans ((congrArg ((g η (κ hj)).onVertex t)
      (T.incC_comp hij (hκ hj) (limIdx_lt (κ hj)) (branchRestrict (limIdx_lt (κ hj)).le η) t
        x)).trans
      (hinc (hij.trans_lt hj) η (κ hj) (hij.trans (hκ hj)) t x).symm)
  have hincR_comp : ∀ {i j : Ordinal.{u}} (hij : i ≤ j) (hj : j < ℓ) (t : Finset (Fin m))
      (x : ((T.R i (hij.trans_lt hj)).vertex t).carrier),
      (incR hj).onVertex t ((T.incR hij hj).onVertex t x) =
        (incR (hij.trans_lt hj)).onVertex t x := by
    intro i j hij hj t x
    exact (hincR hj (κ hj) (hκ hj) t _).trans ((congrArg ((gR (κ hj)).onVertex t)
      (T.incR_comp hij (hκ hj) (limIdx_lt (κ hj)) t x)).trans
      (hincR (hij.trans_lt hj) (κ hj) (hij.trans (hκ hj)) t x).symm)
  -- the unions of the boundary maps
  have hB : ∀ η : Set.Iio ℓ → Bool, ∃ B : PrescribedBoundaryIso K (U η) R,
      ∀ k (s : Finset (Fin m)) (hs : s ≠ Finset.univ) x,
        B.onFace s hs ((g η k).onVertex s x) =
          (gR k).onVertex s ((T.b (limIdx k) (limIdx_lt k)
            (branchRestrict (limIdx_lt k).le η)).onFace s hs x) := by
    intro η
    have : Nonempty ℓ.ToType := ⟨κ hℓ0⟩
    exact infra_12_3_tree_limit_bunion K (fun i j h => T.branchInc η h) (fun i j h => T.refInc h)
      (g η) gR (hgc η) hgRc (hgcov η) hgRcov
      (fun k => T.b (limIdx k) (limIdx_lt k) (branchRestrict (limIdx_lt k).le η))
      (fun i j h s hs x => T.b_comm (limIdx_le h) (limIdx_lt j)
        (branchRestrict (limIdx_lt j).le η) s hs x)
  choose B hBg using hB
  refine ⟨{
    C := U
    R := R
    PC := PU
    PR := PR
    C_uniform := hU
    R_uniform := hR
    incC := incC
    incR := incR
    incC_pointed := fun {i} hi η => hcompP (T.incC_pointed _ _ _) (hgP η (κ hi))
    incR_pointed := fun {i} hi => hcompP (T.incR_pointed _ _) (hgRP (κ hi))
    incC_comp := hincC_comp
    incR_comp := hincR_comp
    copyF := fun η a => (incC hℓ0 η).onVertex Finset.univ (T.copyF 0 hℓ0 (branchRestrict hℓ0.le
      η) a)
    copyF_inc := ?_
    b := B
    b_pointed := ?_
    b_comm := ?_
    R_step := fun i h => absurd h (hℓ.succ_ne i)
    testFace := fun i h => absurd h (hℓ.succ_ne i)
    test := fun i h => absurd h (hℓ.succ_ne i)
    test_same := fun i h => absurd h (hℓ.succ_ne i)
    splits := fun i h => absurd h (hℓ.succ_ne i) }⟩
  · intro i hi η a
    have h0i : (0 : Ordinal.{u}) ≤ i := zero_le
    rw [← T.copyF_inc h0i hi (branchRestrict hi.le η) a]
    exact hincC_comp h0i hi η Finset.univ _
  · intro η s hs a
    have h1 := DFunLike.congr_fun (hgP η (κ hℓ0) s) a
    have h2 := DFunLike.congr_fun (hgRP (κ hℓ0) s) a
    simp only [FirstOrder.Language.Embedding.comp_apply] at h1 h2
    rw [← h1, hBg, ← h2]
    congr 1
    exact T.b_pointed _ _ _ s hs a
  · intro i hi η s hs x
    show (B η).onFace s hs ((incC hi η).onVertex s x) = (incR hi).onVertex s _
    exact (congrArg ((B η).onFace s hs) (hinc hi η (κ hi) (hκ hi) s x)).trans
      ((hBg η (κ hi) s hs _).trans ((congrArg ((gR (κ hi)).onVertex s)
        (T.b_comm (hκ hi) (limIdx_lt (κ hi)) (branchRestrict (limIdx_lt (κ hi)).le η) s hs x)).trans
        (hincR hi (κ hi) (hκ hi) s _).symm))

end
end AEC
