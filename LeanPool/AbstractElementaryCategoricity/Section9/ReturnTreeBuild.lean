/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section9.ReturnTree
public import LeanPool.AbstractElementaryCategoricity.Section9.ReturnTreeNode
public import LeanPool.AbstractElementaryCategoricity.Section9.ReturnTreeSkeleton
public import LeanPool.AbstractElementaryCategoricity.Section7.Infra79sLiftBase
public import LeanPool.AbstractElementaryCategoricity.Section7.Infra72DifferingTest
public import LeanPool.AbstractElementaryCategoricity.Section6.Infra67sRealizeLarger

/-!
# The return tree (Lemma 9.5 type claim, text.md:103-155)

Boundary completion in the dimension of `C` gives the type claim: a boundary map between two
extensions of one object, agreeing with them on its boundary, preserves the Galois type over
that object of every bounded boundary list.

The proof is the return-tree argument. A parameter list witnessing a difference of the two
types is carried along a binary tree of height `ε`, the least cardinal with `2 ^ ε > χ`. Every
split installs one common image of the two boundary copies of the test list, so two branches are
separated at their first divergence. The orbit bound of Lemma 6.1 allows at most `χ` leaves.

VARIATION FROM THE PAPER. Instead of an increasing accumulator of level `μ` shared by all nodes,
every accumulator piece is a level-`μ` subobject of one fixed object `Big` at a larger level
`ν`, placed there by Corollary 6.7 (`infra_67s_realize_larger`). Nodes on different branches do
not interact, and the tree is a function of the path (`ReturnTreeNode.lean`,
`ReturnTreeSkeleton.lean`). The orbit bound is applied in `Big` at level `ν`.
-/

@[expose] public section

namespace AEC
section

universe u

open FirstOrder Cardinal

/-- The cardinal bookkeeping of the return tree (text.md:107-111): an arity bound `σ`, a
counting bound `χ = χ ^ σ` above the label count, and a well-order `E` of the least length `ε`
with `2 ^ ε > χ`. All proper initial segments of `E` have at most `χ` subsets. -/
theorem returnTree_cardinals {μ : Cardinal.{u}} (hμ : μ.IsStrongLimit) (h0 : ℵ₀ < μ)
    (b₀ κβ κι : Cardinal.{u}) (hb : b₀ < μ) (hβ : κβ < μ) (hι : κι < μ) :
    ∃ σ χ : Cardinal.{u}, ℵ₀ ≤ σ ∧ κβ ≤ σ ∧ κι ≤ σ ∧ χ ^ σ = χ ∧ b₀ + σ < χ ∧ χ < μ ∧
      ∃ (E : Type u) (_ : LinearOrder E) (_ : WellFoundedLT E),
        #(WithBot E) ≤ μ ∧ #(Σ i : E, Set.Iio i → Bool) ≤ χ ∧ χ < #(E → Bool) := by
  let σ : Cardinal.{u} := max (max κβ κι) ℵ₀
  have hσ0 : ℵ₀ ≤ σ := le_max_right _ _
  have hσ : σ < μ := max_lt (max_lt hβ hι) h0
  let τ₀ : Cardinal.{u} := b₀ + σ
  have hστ : σ ≤ τ₀ := self_le_add_left σ b₀
  have hτ0 : ℵ₀ ≤ τ₀ := hσ0.trans hστ
  have hτ : τ₀ < μ := Cardinal.add_lt_of_lt h0.le hb hσ
  let χ : Cardinal.{u} := 2 ^ τ₀
  have hχ : χ < μ := hμ.isStrongPrelimit hτ
  have hτχ : τ₀ < χ := Cardinal.cantor τ₀
  have hχ0 : ℵ₀ ≤ χ := hτ0.trans hτχ.le
  have hpow : χ ^ σ = χ := by
    change (2 ^ τ₀) ^ σ = 2 ^ τ₀
    rw [← Cardinal.power_mul,
      Cardinal.mul_eq_left hτ0 hστ (Cardinal.aleph0_pos.trans_le hσ0).ne']
  let S : Set Cardinal.{u} := {κ | χ < 2 ^ κ}
  have hχS : χ ∈ S := Cardinal.cantor χ
  let ε : Cardinal.{u} := sInf S
  have hεS : χ < 2 ^ ε := csInf_mem (s := S) ⟨χ, hχS⟩
  have hεχ : ε ≤ χ := csInf_le' hχS
  have hmin : ∀ κ, κ < ε → 2 ^ κ ≤ χ := fun κ hκ =>
    le_of_not_gt fun h => (not_lt_of_ge (csInf_le' (s := S) h)) hκ
  let E : Type u := ε.ord.ToType
  have hE : #E = ε := Cardinal.mk_ord_toType ε
  refine ⟨σ, χ, hσ0, (le_max_left _ _).trans (le_max_left _ _),
    (le_max_right _ _).trans (le_max_left _ _), hpow, hτχ, hχ, E, inferInstance, inferInstance,
    ?_, ?_, ?_⟩
  · change #(Option E) ≤ μ
    rw [Cardinal.mk_option, hE]
    exact (Cardinal.add_lt_of_lt h0.le (hεχ.trans_lt hχ)
      (Cardinal.one_lt_aleph0.trans h0)).le
  · rw [Cardinal.mk_sigma]
    calc
      Cardinal.sum (fun i : E => #(Set.Iio i → Bool)) ≤ Cardinal.sum (fun _ : E => χ) := by
        apply Cardinal.sum_le_sum
        intro i
        have : #(Set.Iio i → Bool) = 2 ^ #(Set.Iio i) := by simp
        rw [this]
        refine hmin _ ((Cardinal.mk_Iio_lt i ?_).trans_le hE.le)
        rw [hE, Ordinal.type_toType]
      _ = #E * χ := Cardinal.sum_const' E χ
      _ ≤ χ * χ := mul_le_mul' (hE.le.trans hεχ) le_rfl
      _ = χ := Cardinal.mul_eq_self hχ0
  · have : #(E → Bool) = 2 ^ ε := by simp [hE]
    rw [this]
    exact hεS

/-- **The type claim from completion** (text.md:101-155). At sufficiently closed levels of a
marked cube scheme with boundary completion, let `a : X → Y`, `b : X → Z` be arrows and
`h : ∂Y → ∂Z` a mark-preserving boundary map with `h ∘ ∂a = ∂b`. Every bounded list `t` of
boundary occurrences of `Y` has the same Galois type over `X` as its image under `h`. -/
theorem CubeScheme.boundary_type_of_completion {K : AbstractElementaryClass.{u}}
    [CategoricalUnbounded K] {n : ℕ} (C : CubeScheme K n) (hC : C.IsMarked) :
    ∃ T, EligibleSubclass C.W.eligible T ∧
      ∀ μ (hμ : μ ∈ C.W.eligible), μ ∈ T → C.BoundaryCompletionAt hμ →
        ∀ (X Y Z : C.W.Object μ hμ)
        (a : SystemArrow K _ (C.W.asSystem hμ X) (C.W.asSystem hμ Y))
        (b : SystemArrow K _ (C.W.asSystem hμ X) (C.W.asSystem hμ Z))
        (ha : C.W.permitted (X := X) (Y := Y) a)
        (hb : C.W.permitted (X := X) (Y := Z) b)
        (h : BoundaryMap K (C.faces hμ Y) (C.faces hμ Z)), h.PreservesMarks C →
        (∀ s (hs : IsProper s) x, h.onFace hs (a.onVertex ⟨s⟩ x) = b.onVertex ⟨s⟩ x) →
        ∀ {ι : Type u} (t : ι → Occurrence K _ (C.W.asSystem hμ Y))
          (ht : ∀ i, IsProper (t i).1.down), #ι < μ →
          SameGaloisType (asTuple a ha t)
            (asTuple b hb (fun i => C.boundaryOcc Z _ (h.onFace (ht i) (t i).2)))
            (Equiv.refl _) (Equiv.refl _) := by
  classical
  obtain ⟨TR, hTR, hreal⟩ :=
    infra_67s_realize_larger C.W hC.package C.W.eligible hC.eligible
  obtain ⟨tail⟩ := infra_72_testing_tail C.W hC.package C.W.eligible hC.eligible
  obtain ⟨TA, hTA, hamal⟩ :=
    infra_79s_amalgam_subclass C.W hC.package C.W.eligible hC.eligible
  obtain ⟨pd⟩ := hC.package.presentations.exists_data
  let b₀ : Cardinal.{u} := #(Σ v, pd.fs.Lab v)
  refine ⟨eligibleTail ((TR ∩ tail.T) ∩ TA) (Order.succ b₀),
    ((hTR.inter tail.subclass).inter hTA).tail _, ?_⟩
  intro μ hμ hμT complete X Y Z a b ha hb h hm hover ι t ht hι
  have hμR : μ ∈ TR := hμT.1.1.1
  have hμtail : μ ∈ tail.T := hμT.1.1.2
  have hμA : μ ∈ TA := hμT.1.2
  have hb₀ : b₀ < μ := (Order.lt_succ b₀).trans_le hμT.2
  have h0 : ℵ₀ < μ := (tail.mem hμtail).2.1
  have hsl := (hC.working μ hμ).strongLimit
  by_contra hne
  -- a bounded parameter list witnessing the difference
  obtain ⟨β, f₀, hβ, hdiff⟩ := infra_72_differing_test hC.package tail hμtail
    (asTuple a ha t)
    (asTuple b hb (fun i => C.boundaryOcc Z _ (h.onFace (ht i) (t i).2)))
    (Equiv.refl _) (Equiv.refl _) rfl rfl hι hne
  have hβμ : #β < μ :=
    hβ.trans_lt ((tail.mem hμtail).2.2 _ (le_max_right _ _) (max_lt hι h0))
  let d0 : ι ⊕ β → Occurrence K (cubeShape.{u} n) (C.W.asSystem hμ Y) :=
    Sum.elim t (fun j => a.mapOcc (f₀ j))
  let d1 : ι ⊕ β → Occurrence K (cubeShape.{u} n) (C.W.asSystem hμ Z) :=
    Sum.elim (fun i => C.boundaryOcc Z _ (h.onFace (ht i) (t i).2)) (fun j => b.mapOcc (f₀ j))
  have hL : alignJoint (Equiv.refl _) (typeJoint (p := asTuple a ha t) f₀) = d0 := by
    funext s
    cases s <;> rfl
  have hR : alignJoint (Equiv.refl _) (typeJoint
      (p := asTuple b hb (fun i => C.boundaryOcc Z _ (h.onFace (ht i) (t i).2))) f₀) = d1 := by
    funext s
    cases s <;> rfl
  have hdiff' : ¬ C.W.DiagramEq (X := Y) (Y := Z) d0 d1 := fun hD =>
    hdiff ((congrArg₂ (fun u v => C.W.DiagramEq (X := Y) (Y := Z) u v) hL hR).mpr hD)
  -- cardinals
  obtain ⟨σ, χ, hσ0, hβσ, hισ, hpow, hbσ, hχμ, E, _, _, hEμ, hEχ, hχE⟩ :=
    returnTree_cardinals hsl h0 b₀ #β #ι hb₀ hβμ hι
  have hσχ : σ ≤ χ := (self_le_add_left σ b₀).trans hbσ.le
  have hχ0 : ℵ₀ ≤ χ := hσ0.trans hσχ
  have hsum : #(ι ⊕ β) < μ := by
    rw [mk_sum, lift_id, lift_id]
    exact Cardinal.add_lt_of_lt h0.le hι hβμ
  -- the large object receiving every world and accumulator piece
  obtain ⟨ν, hμν, hνR⟩ := hTR.2.1 (Order.succ μ)
  have hν : ν ∈ C.W.eligible := hTR.1 hνR
  have hlt : μ < ν := (Order.lt_succ μ).trans_le hμν
  obtain ⟨Big, ι₀, hι₀⟩ := C.W.liftBase hC.package hμ hν hlt X
  have hrealμ : ∀ (A B : C.W.Object μ hμ)
      (f : SystemArrow K (cubeShape.{u} n) (C.W.asSystem hμ A) (C.W.asSystem hμ B))
      (i : SystemArrow K (cubeShape.{u} n) (C.W.asSystem hμ A) (C.W.asSystem hν Big)),
      C.W.permitted (X := A) (Y := B) f → C.W.permitted (X := A) (Y := Big) i →
      ∃ g : SystemArrow K (cubeShape.{u} n) (C.W.asSystem hμ B) (C.W.asSystem hν Big),
        C.W.permitted (X := B) (Y := Big) g ∧ f.comp g = i :=
    fun A B f i hf hi => hreal μ ν hμR hνR hμ hν hlt A B Big f i hf hi
  -- the split operation
  let root : ReturnNode C hμ hν Big β := ReturnNode.root X ι₀ f₀
  have hroot : root.Valid f₀ := ReturnNode.root_valid hC X ι₀ hι₀ f₀
  have split := fun (nd : ReturnNode C hμ hν Big β) (hv : nd.Valid f₀) =>
    ReturnNode.split hC complete (hamal μ hμA hμ) hrealμ a b ha hb h hm hover t ht f₀ hβμ nd hv
  obtain ⟨-, -, τ₀, -⟩ := split root hroot
  have ex : ∀ nd : ReturnNode C hμ hν Big β, ∃ (nd₀ nd₁ : ReturnNode C hμ hν Big β)
      (τ : ι → Occurrence K (cubeShape.{u} n) (C.W.asSystem hν Big)), nd.Valid f₀ →
        nd₀.Valid f₀ ∧ nd₁.Valid f₀ ∧ nd.le nd₀ ∧ nd.le nd₁ ∧
          nd₀.Carries Y d0 τ ∧ nd₁.Carries Z d1 τ := by
    intro nd
    by_cases hv : nd.Valid f₀
    · obtain ⟨nd₀, nd₁, τ, hh⟩ := split nd hv
      exact ⟨nd₀, nd₁, τ, fun _ => hh⟩
    · exact ⟨root, root, τ₀, fun hv' => (hv hv').elim⟩
  choose c0 c1 test hsplit using ex
  let child : ReturnNode C hμ hν Big β → Bool → ReturnNode C hμ hν Big β :=
    fun nd b => cond b (c1 nd) (c0 nd)
  -- the tree
  obtain ⟨node, leaf, hnode, hleaf, hchildleaf⟩ :=
    returnTree_skeleton (N := ReturnNode C hμ hν Big β) ReturnNode.le ReturnNode.le_refl
      (fun _ _ _ => ReturnNode.le_trans) (fun nd => nd.Valid f₀) root hroot child
      (fun nd b hv => by
        obtain ⟨hv0, hv1, hle0, hle1, -, -⟩ := hsplit nd hv
        cases b
        · exact ⟨hv0, hle0⟩
        · exact ⟨hv1, hle1⟩)
      μ (fun I _ _ hI nd hv hmono => ReturnNode.chain_union hC hlt.le f₀ hβμ hI nd hv hmono)
      E hEμ
  -- full arrows of the leaf worlds
  have exG := fun η => ReturnNode.complete_leaf complete hrealμ (leaf η) (hleaf η)
  choose G hG hGq using exG
  let xs : (E → Bool) → β → Occurrence K (cubeShape.{u} n) (C.W.asSystem hν Big) :=
    fun η j => (G η).mapOcc ((leaf η).f j)
  let tests : (Σ i : E, Set.Iio i → Bool) → ι →
      Occurrence K (cubeShape.{u} n) (C.W.asSystem hν Big) :=
    fun s => test (node s.1 s.2)
  have hpar : #((Σ i : E, Set.Iio i → Bool) × ι) ≤ χ := by
    rw [mk_prod, lift_id, lift_id]
    exact (mul_le_mul' hEχ (hισ.trans hσχ)).trans (Cardinal.mul_eq_self hχ0).le
  have hbound : #(E → Bool) ≤ χ := by
    apply C.returnTree_orbit_bound_of_splits pd σ χ b₀ hσ0 hpow hbσ le_rfl (hχμ.trans hlt) Big
      hβσ hpar xs tests
    intro i p η θ hpη hpθ hηi hθi hD
    obtain rfl : p = fun j => η j.val := funext hpη
    have hnd := hnode i (fun j => η j.val)
    obtain ⟨hv0, hv1, -, -, hc0, hc1⟩ := hsplit _ hnd
    have hl0 : (c0 (node i (fun j => η j.val))).le (leaf η) := by
      have := hchildleaf η i
      rw [hηi] at this
      exact this
    have hl1 : (c1 (node i (fun j => η j.val))).le (leaf θ) := by
      have := hchildleaf θ i
      rw [hθi, ← (funext hpθ : (fun j : Set.Iio i => η j.val) = fun j => θ j.val)] at this
      exact this
    have D0 := (hc0.mono hl0 hv0.1 (hleaf η).1 hsum).diagram hsum (hsum.trans hlt)
      (G η) (hG η) (hGq η)
    have D1 := (hc1.mono hl1 hv1.1 (hleaf θ).1 hsum).diagram hsum (hsum.trans hlt)
      (G θ) (hG θ) (hGq θ)
    have hD' := (General.diagEq_sumComm _ _ _ _).mp hD
    exact hdiff' (C.W.diagram_trans _ _ _ _ _ _ (C.W.diagram_symm _ _ _ _ D0)
      (C.W.diagram_trans _ _ _ _ _ _ hD' D1))
  exact (not_le_of_gt hχE) hbound

end
end AEC
