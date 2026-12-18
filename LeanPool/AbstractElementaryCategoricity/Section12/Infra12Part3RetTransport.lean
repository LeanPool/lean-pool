/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section12.UpperTree
public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part10TbExchange
public import LeanPool.AbstractElementaryCategoricity.Section11.GLObjectCode
public import LeanPool.AbstractElementaryCategoricity.Section11.Repiece

/-!
- result: Lemma 12.3 (Joint boundary comparisons)
- source: source/openai-tex/build/sections/12-geometric-boundaries.tex:142-150
- step: (c2) transport of the children along the return isomorphism: precomposing the two child
  arrows with ψ : C ≃ X (re-piecing each child by the exchanged pieces, Lemma 11.4) gives children
  of C for the copy g(f) of f, with the same tests, identification and opposite comparisons.
- excerpt: aec.tex 4708 "For each η ∈ i2, an isomorphism X⁻ ≃ C_η can be chosen to take f to f_η.
  Indeed arrows along the branch preserve its bounded diagram, and equality of bounded diagrams in
  the working scheme is implemented by an isomorphism. Transport the minus and plus extensions
  along this return isomorphism, using e on the plus base. They give children C_{η⌢0} and C_{η⌢1}
  over C_η, with opposite comparisons to f_η and with the given identification between their proper
  upper vertices."; 4360 "Replacing H_s by any basis of the same flat over its lower span"
- note: proved (Dec 15): `imageWitnessEmb` (ψ-images of C's pieces) and `infra_11_10_tb_exchange`
  re-piece each child; the child arrows are precomposed with ψ, which returns g(f) to f, so tests,
  identification and opposite comparisons are those of the given children. Statement completed with
  `C.UniformAt µ` (REPAIR OF STUB DECOMPOSITION: the use in `infra_12_3_up_return` has it; needed
  for rank µ at the labels outside Q). Split (Dec 15), REPAIR OF STUB DECOMPOSITION: piece of
  `infra_12_3_up_return` (split into the return isomorphism and the transport of the children along
  it); no hypothesis beyond `infra_12_3_up_return`'s own. INTERPRETATION: ψ need not carry the
  named pieces of C onto those of X, so each transported child is the old child re-pieced by the
  ψ-images of C's pieces together with its complementary pieces over X (Lemma 11.4 exchange, as in
  `infra_11_10_tb_transport`).
-/
@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

theorem infra_12_3_ret_transport (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    {D : MinimalData K} (hD : D.ProductAxioms) (hls0 : ls K ≤ D.lam0) (SD : StableDiagram K)
    {m : ℕ} {L Q : Set (Finset (Fin m))} {μ : Cardinal.{u}} (hμ : ℵ₀ ≤ μ) {α β : Type u}
    {X C : GeometricSystem K m L} {PX : X.IsPointed D} {PC : C.IsPointed D} (hC : C.UniformAt μ)
    (f : α → (X.vertex Finset.univ).carrier) (ch0 : BranchChildren D SD Q μ β PX f)
    (g : GeometricArrow K X C) (ψ : PointedSystemEmb PC PX)
    (hψb : ∀ t, Function.Bijective (ψ.onVertex t))
    (hψf : ∀ a, ψ.onVertex Finset.univ (g.onVertex Finset.univ (f a)) = f a) :
    Nonempty (BranchChildren D SD Q μ β PC (fun a => g.onVertex Finset.univ (f a))) := by
  classical
  have hcC : C.LargeVertices D := fun t => by
    rw [← D.card_eq]; exact Cardinal.mk_le_of_injective (PC.copy t).injective
  have hR : X.IsWitnessingPartition (fun s hs => ψ.onVertex s '' C.piece s hs) :=
    GLObjectCode.imageWitnessEmb hD hls0 hcC ψ hψb PC.piece_witnessing
  let ex : ∀ c, ∀ s, s ∈ L → Set ((ch0.child c).vertex s).carrier := fun c s hs =>
    (ch0.child c).piece s hs \ (ch0.inc c).onVertex s '' X.piece s hs
  have hpe : ∀ c, IsPieceExtension (ch0.inc c) (ex c) := fun c s hs =>
    ⟨Set.disjoint_sdiff_right, Set.union_sdiff_cancel ((ch0.inc c).extends_piece s hs)⟩
  have hex := fun c => infra_11_10_tb_exchange K hD hls0 PX (ch0.P c) (ch0.inc c)
    (ch0.inc_pointed c) (ex c) (hpe c) _ hR
  let N : ∀ c, ∀ s, s ∈ L → Set ((ch0.child c).vertex s).carrier := fun c s hs =>
    (ch0.inc c).onVertex s '' (ψ.onVertex s '' C.piece s hs) ∪ ex c s hs
  let child' : Bool → GeometricSystem K m L := fun c => (ch0.child c).repiece (N c)
  let P' : ∀ c, (child' c).IsPointed D := fun c => (ch0.P c).repiece (N c) (hex c).1
  let incE : ∀ c, PointedSystemEmb PC (P' c) := fun c =>
    { onVertex := fun t => ((ch0.inc c).onVertex t).comp (ψ.onVertex t)
      onVertex_strong := fun t =>
        K.strong_trans _ _ (ψ.onVertex_strong t) ((ch0.inc c).onVertex_strong t)
      comm := fun {s t} hst => by
        ext x
        change (ch0.inc c).onVertex t (ψ.onVertex t (C.le hst x)) =
          (ch0.child c).le hst ((ch0.inc c).onVertex s (ψ.onVertex s x))
        rw [show ψ.onVertex t (C.le hst x) = X.le hst (ψ.onVertex s x) from
          DFunLike.congr_fun (ψ.comm hst) x]
        exact DFunLike.congr_fun ((ch0.inc c).comm hst) _
      pointed := fun t => by
        ext a
        change (ch0.inc c).onVertex t (ψ.onVertex t (PC.copy t a)) = (ch0.P c).copy t a
        rw [show ψ.onVertex t (PC.copy t a) = PX.copy t a from DFunLike.congr_fun (ψ.pointed t) a]
        exact DFunLike.congr_fun (ch0.inc_pointed c t) a }
  have himg : ∀ c s (hs : s ∈ L), (incE c).onVertex s '' C.piece s hs =
      (ch0.inc c).onVertex s '' (ψ.onVertex s '' C.piece s hs) := fun c s hs => by
    rw [← Set.image_comp]; rfl
  let inc' : ∀ c, GeometricArrow K C (child' c) := fun c =>
    (incE c).toGeometricArrow hD hls0 hcC (fun s hs => by
      erw [himg c s hs]; exact Set.subset_union_left)
  have hcp : ∀ c s (hs : s ∈ L), (inc' c).complementaryPiece s hs = ex c s hs := fun c s hs => by
    change N c s hs \ (incE c).onVertex s '' C.piece s hs = _
    erw [himg c s hs]
    exact Set.union_sdiff_cancel_left (Set.disjoint_iff.mp ((hex c).2 s hs))
  have e : ∀ c, (fun a => (inc' c).onVertex Finset.univ (g.onVertex Finset.univ (f a))) =
      fun a => (ch0.inc c).onVertex Finset.univ (f a) := fun c => funext fun a => by
    change (ch0.inc c).onVertex _ (ψ.onVertex _ (g.onVertex _ (f a))) = _
    rw [hψf]
  refine ⟨{
    child := child'
    P := P'
    uniform := fun c => ⟨(ch0.uniform c).1, fun s hs => ?_⟩
    inc := inc'
    inc_pointed := fun c => (incE c).pointed
    inc_step := fun c => ?_
    testFace := ch0.testFace
    test := ch0.test
    ident :=
      { onFace := ch0.ident.onFace
        onFace_strong := ch0.ident.onFace_strong
        comm := ch0.ident.comm }
    ident_pointed := fun s hs a => ch0.ident_pointed s hs a
    ident_inc := fun s hs x => ch0.ident_inc s hs (ψ.onVertex s x)
    ident_test := ch0.ident_test
    opposite := ?_ }⟩
  · change #(N c s hs) = μ
    have hA : #((ch0.inc c).onVertex s '' (ψ.onVertex s '' C.piece s hs)) = μ := by
      rw [Cardinal.mk_image_eq ((ch0.inc c).onVertex s).injective,
        Cardinal.mk_image_eq (ψ.onVertex s).injective, C.piece_card, hC.2 s hs]
    have hB : #(ex c s hs) ≤ μ :=
      (Cardinal.mk_le_mk_of_subset Set.sdiff_subset).trans
        (((ch0.child c).piece_card s hs).trans ((ch0.uniform c).2 s hs)).le
    apply le_antisymm
    · calc #(N c s hs) ≤ _ + _ := Cardinal.mk_union_le _ _
        _ ≤ μ + μ := add_le_add hA.le hB
        _ = μ := Cardinal.add_eq_self hμ
    · exact hA.symm.le.trans (Cardinal.mk_le_mk_of_subset Set.subset_union_left)
  · obtain ⟨h1, h2, h3, h4⟩ := ch0.inc_step c
    refine ⟨h1, h2, fun s hs hq => ?_, fun s hs hq => ?_⟩
    · rw [GeometricArrow.complementaryRank, hcp]; exact h3 s hs hq
    · rw [GeometricArrow.complementaryRank, hcp]; exact h4 s hs hq
  · show TopListsDiffer SD (child' false) (child' true)
      (topTestList _ (fun a => (inc' false).onVertex Finset.univ (g.onVertex Finset.univ (f a)))
        ch0.testFace (ch0.test false))
      (topTestList _ (fun a => (inc' true).onVertex Finset.univ (g.onVertex Finset.univ (f a)))
        ch0.testFace (ch0.test true))
    rw [e false, e true]
    have := ch0.opposite
    unfold TopListsDiffer topTestList at this ⊢
    exact this

end
end AEC
