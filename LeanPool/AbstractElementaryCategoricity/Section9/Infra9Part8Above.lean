/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section9.ResultsSupport
public import LeanPool.AbstractElementaryCategoricity.Section9.Infra9Part7Above
public import LeanPool.AbstractElementaryCategoricity.Section9.DesignatedTesting
public import LeanPool.AbstractElementaryCategoricity.Section9.ExactBackAndForth

/-!
- result: Theorem 9.8 (Exact boundary lifting)
- source: source/openai-tex/build/sections/09-marked-boundaries.tex:675-680
- step: For each finite n, at further sufficiently closed levels every boundary isomorphism $h
  \colon \partial J \overset{\simeq}{\longrightarrow} \partial K$ between $C_n$-objects at the same
  level extends to an isomorphism $J \simeq K$ onto the given target.
- excerpt: For each finite n, at further sufficiently closed levels every boundary isomorphism $h
  \colon \partial J \overset{\simeq}{\longrightarrow} \partial K$ between $C_n$-objects at the same
  level extends to an isomorphism $J \simeq K$ onto the given target. All the prescribed marks and
  bounded named data are preserved.

Proof (text.md:230-252). Condition (BF), `D_J(a, u) = D_K(a', h(u))` for every bounded boundary
tuple `u`, is `DesignatedC` for the boundary parameters of `J` and their images under `h`.

* The empty match satisfies (BF) by Lemma 9.5 (`CubeScheme.BoundaryJointAt`).
* The forth step is `CubeScheme.exact_step`: Lemma 9.7 gives fixing data `c` for the enlarged
  tuple at the testing bound; (BF) on `c` and homogeneity (`diagram_iso`) give `H : J ≃ K`;
  `α = (∂H)⁻¹ h` (`BoundaryMap.factor`) is a boundary automorphism fixing `c`, which gives (BT)
  for tests of size at most the bound. Theorem 9.6 (`BoundaryCompletionAt`) embeds `J` into a
  same-level extension `K*` of `K` over `h`; Proposition 6.3 on the designated boundary sorts of
  a well-ordered chart of `K` (`DesignatedTestAt`) upgrades the comparison of `j(z)` and `H(z)`
  in `K*` to all bounded boundary tests, and preservation along the two arrows into `K*`
  returns it to `J` and `K` (`WorkingScheme.diagramEq_of_common_extension`).
* The back step is the forth step for `h⁻¹` (`ExactStepAt.back`).
* The alternating `ω`-sequence and its union are `exact_back_and_forth`.

The boundary isomorphism is required to preserve the proper-vertex marks: its face maps are
isomorphisms of the projected marked schemes (Definition 9.4), and the clause is necessary for
the conclusion (`BoundaryMap.preservesMarks_of_completion`).
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- **Lemma 9.7 at one level**: every bounded tuple has bounded boundary fixing data for the
boundary tests of a given bounded size. -/
def CubeScheme.FixingAt {K : AbstractElementaryClass.{u}} {n : ℕ} (C : CubeScheme K n)
    {μ : Cardinal.{u}} (hμ : μ ∈ C.W.eligible) : Prop :=
  ∀ (J : C.W.Object μ hμ) {α : Type u}
    (z : α → Occurrence K (cubeShape.{u} n) (C.W.asSystem hμ J)) (σ : Cardinal.{u}),
    #α < μ → aleph0 ≤ σ → σ < μ →
    ∃ (β : Type u) (a : β → BoundaryElt (C.faces hμ J)), #β < μ ∧
      ∀ (h : BoundaryMap K (C.faces hμ J) (C.faces hμ J)), IsBoundaryIso h →
        (∀ i, h.onFace (a i).1.property (a i).2 = (a i).2) →
        ∀ {ι : Type u} (t : ι → BoundaryElt (C.faces hμ J)), #ι ≤ σ →
          C.W.DiagramEq (X := J) (Y := J)
            (Sum.elim z (fun k => C.boundaryOcc J (t k).1.val (t k).2))
            (Sum.elim z (fun k => C.boundaryOcc J (t k).1.val (h.onFace (t k).1.property (t k).2)))

/-- The inverse of a mark-preserving boundary isomorphism preserves marks. -/
theorem BoundaryMap.PreservesMarks.of_leftInverse {K : AbstractElementaryClass.{u}} {n : ℕ}
    {C : CubeScheme K n} {μ : Cardinal.{u}} {hμ : μ ∈ C.W.eligible} {J Kf : C.W.Object μ hμ}
    {h : BoundaryMap K (C.faces hμ J) (C.faces hμ Kf)}
    {g : BoundaryMap K (C.faces hμ Kf) (C.faces hμ J)} (hm : h.PreservesMarks C)
    (hg : ∀ {s : Set (Fin n)} (hs : IsProper s) x, h.onFace hs (g.onFace hs x) = x) :
    g.PreservesMarks C := by
  obtain ⟨σ, hσ⟩ := hm
  have move : ∀ (o : Occurrence K _ (C.W.asSystem hμ Kf)) (hp : IsProper o.1.down)
      (o' : Occurrence K _ (C.W.asSystem hμ J)) (hp' : IsProper o'.1.down),
      C.boundaryOcc Kf _ (h.onFace hp' o'.2) = o →
      C.boundaryOcc J _ (g.onFace hp o.2) = o' := by
    rintro o hp ⟨⟨s⟩, x⟩ hp' rfl
    exact congrArg (Sigma.mk _) ((h.onFace hp').injective (hg hp' _))
  refine ⟨σ.symm, fun i => ?_⟩
  have hj := hσ (σ.symm i)
  rw [Equiv.apply_symm_apply] at hj
  exact ⟨hj.1.symm, move _ i.property _ (σ.symm i).property hj.2⟩

/-- **The forth step of Theorem 9.8** (text.md:234-250): a match satisfying (BF) extends over
every bounded list of `J`, with images in `K` itself. -/
theorem CubeScheme.exact_step {K : AbstractElementaryClass.{u}} {n : ℕ} (C : CubeScheme K n)
    {μ : Cardinal.{u}} {hμ : μ ∈ C.W.eligible} (hμ0 : ℵ₀ < μ)
    {G : Cardinal.{u} → Cardinal.{u}} (hGle : ∀ σ, σ ≤ G σ)
    (hGμ : ∀ σ, ℵ₀ ≤ σ → σ < μ → G σ < μ)
    (test : DesignatedTestAt C.W {v | IsProper v.down} hμ G)
    (compl : C.BoundaryCompletionAt hμ) (fix : C.FixingAt hμ)
    (J Kf : C.W.Object μ hμ) (h : BoundaryMap K (C.faces hμ J) (C.faces hμ Kf))
    (hiso : IsBoundaryIso h) (hm : h.PreservesMarks C) :
    ExactStepAt C.W J Kf (fun x : BoundaryElt (C.faces hμ J) => C.boundaryOcc J x.1.val x.2)
      (fun x : BoundaryElt (C.faces hμ J) => C.boundaryOcc Kf x.1.val
        (h.onFace x.1.property x.2)) := by
  classical
  intro α γ a a' z hα hγ hCa
  let pJ : BoundaryElt (C.faces hμ J) → Occurrence K _ (C.W.asSystem hμ J) :=
    fun x => C.boundaryOcc J x.1.val x.2
  let pK : BoundaryElt (C.faces hμ J) → Occurrence K _ (C.W.asSystem hμ Kf) :=
    fun x => C.boundaryOcc Kf x.1.val (h.onFace x.1.property x.2)
  have hμinf : ℵ₀ ≤ μ := hμ0.le
  have hsum : ∀ {a b : Type u}, #a < μ → #b < μ → #(a ⊕ b) < μ := by
    intro a b ha hb
    rw [mk_sum, lift_id, lift_id]
    exact add_lt_of_lt hμinf ha hb
  let w : α ⊕ γ → Occurrence K _ (C.W.asSystem hμ J) := Sum.elim a z
  have hαγ : #(α ⊕ γ) < μ := hsum hα hγ
  -- the testing bound for a tuple of the length of the enlarged match
  let σ₀ : Cardinal.{u} := max #(α ⊕ γ) ℵ₀
  have hσ₀ : ℵ₀ ≤ σ₀ := le_max_right _ _
  have hσ₀μ : σ₀ < μ := max_lt hαγ hμ0
  have hσμ : G σ₀ < μ := hGμ σ₀ hσ₀ hσ₀μ
  -- fixing data for the enlarged tuple (Lemma 9.7)
  obtain ⟨β, c, hβ, hfix⟩ := fix J w (G σ₀) hαγ (hσ₀.trans (hGle _)) hσμ
  -- homogeneity: a full isomorphism carrying `a` to `a'` and `c` to `h(c)`
  obtain ⟨H, hH, hHv⟩ := (C.W.diagram_iso J Kf _ _ (hsum hα hβ)).1 (hCa c hβ)
  have hHp := C.W.structural_iso J Kf H hH
  have hHb := C.W.isStructIso_bijective J Kf H hH
  have hHa : ∀ i, a' i = H.mapOcc (a i) := fun i => hHv (Sum.inl i)
  have hHc : ∀ i, H.onVertex ⟨(c i).1.val⟩ (c i).2 = h.onFace (c i).1.property (c i).2 := fun i =>
    (eq_of_heq (Sigma.mk.inj_iff.mp (hHv (Sum.inr i))).2).symm
  -- the boundary automorphism `α = (∂H)⁻¹ h`
  obtain ⟨am, ham⟩ := BoundaryMap.factor h (C.boundaryMap H)
    (fun {s} hs x => (hHb ⟨s⟩).2 (h.onFace hs x))
  have ham' : ∀ {s : Set (Fin n)} (hs : IsProper s) x,
      H.onVertex ⟨s⟩ (am.onFace hs x) = h.onFace hs x := fun hs x => ham hs x
  have hamiso : IsBoundaryIso am := by
    intro s hs
    refine ⟨(am.onFace hs).injective, fun y => ?_⟩
    obtain ⟨x, hx⟩ := (hiso hs).2 (H.onVertex ⟨s⟩ y)
    exact ⟨x, (H.onVertex ⟨s⟩).injective ((ham' hs x).trans hx)⟩
  have hamfix : ∀ i, am.onFace (c i).1.property (c i).2 = (c i).2 := fun i =>
    (H.onVertex ⟨(c i).1.val⟩).injective ((ham' _ _).trans (hHc i).symm)
  let z' : γ → Occurrence K _ (C.W.asSystem hμ Kf) := fun i => H.mapOcc (z i)
  let w' : α ⊕ γ → Occurrence K _ (C.W.asSystem hμ Kf) := Sum.elim a' z'
  have hw' : ∀ i, H.mapOcc (w i) = w' i := by
    rintro (i | i)
    · exact (hHa i).symm
    · rfl
  refine ⟨z', ?_⟩
  -- (BT): the comparison for boundary tests of size at most the testing bound
  have hsmall : ∀ {ι : Type u} (t : ι → BoundaryElt (C.faces hμ J)), #ι ≤ G σ₀ →
      C.W.DiagramEq (X := J) (Y := Kf) (Sum.elim w (fun k => pJ (t k)))
        (Sum.elim w' (fun k => pK (t k))) := by
    intro ι t hι
    have h1 := hfix am hamiso hamfix t hι
    have hlen : #((α ⊕ γ) ⊕ ι) < μ := hsum hαγ (hι.trans_lt hσμ)
    have h2 := C.W.diagramEq_mapOcc J Kf H hHp
      (Sum.elim w (fun k => C.boundaryOcc J (t k).1.val
        (am.onFace (t k).1.property (t k).2))) hlen hlen
    refine C.W.diagramEq_congr (C.W.diagram_trans _ _ _ _ _ _ h1 h2) (fun _ => rfl) ?_
    rintro (i | k)
    · exact hw' i
    · exact congrArg (Sigma.mk _) (ham' (t k).1.property (t k).2)
  -- Theorem 9.6: `J` embeds over `h` into a same-level extension of `Kf`
  obtain ⟨Star, toJ, toK, htoJ, htoK, hcomm⟩ := compl J Kf h hm
  have hcommOcc : ∀ x : BoundaryElt (C.faces hμ J), toJ.mapOcc (pJ x) = toK.mapOcc (pK x) :=
    fun x => congrArg (Sigma.mk _) (hcomm x.1.val x.1.property x.2)
  -- Proposition 6.3 on the boundary sorts of `Kf`, for the tuples `j(w)` and `H(w)` in `K*`
  have hall : ∀ {β' : Type u} (t : β' → Occurrence K _ (C.W.asSystem hμ Kf)),
      (∀ b, (t b).1 ∈ {v : (cubeShape.{u} n).Vertex | IsProper v.down}) → #β' < μ →
      C.W.DiagramEq (X := Star) (Y := Star)
        (Sum.elim (fun i => toK.mapOcc (t i)) (fun i => toJ.mapOcc (w i)))
        (Sum.elim (fun i => toK.mapOcc (t i)) (fun i => toK.mapOcc (w' i))) :=
    test Kf Star Star toK toK htoK htoK hσ₀ hσ₀μ (le_max_left _ _)
    (fun i => toJ.mapOcc (w i)) (fun i => toK.mapOcc (w' i)) (by
      intro β' t ht hβ'
      have hu : ∀ b, ∃ x : BoundaryElt (C.faces hμ J), pK x = t b := by
        intro b
        obtain ⟨x, hx⟩ := (hiso (ht b)).2 (t b).2
        exact ⟨⟨⟨(t b).1.down, ht b⟩, x⟩, Sigma.ext rfl (heq_of_eq hx)⟩
      choose u hu using hu
      have hlen : #((α ⊕ γ) ⊕ β') < μ := hsum hαγ (hβ'.trans_lt hσμ)
      have h1 := hsmall u hβ'
      have h2 := C.W.diagramEq_mapOcc J Star toJ htoJ (Sum.elim w (fun k => pJ (u k))) hlen hlen
      have h3 := C.W.diagramEq_mapOcc Kf Star toK htoK (Sum.elim w' (fun k => pK (u k)))
        hlen hlen
      have h4 := C.W.diagram_trans _ _ _ _ _ _ (C.W.diagram_symm _ _ _ _ h2)
        (C.W.diagram_trans _ _ _ _ _ _ h1 h3)
      have h5 : C.W.DiagramEq (X := Star) (Y := Star)
          (Sum.elim (fun i => toJ.mapOcc (w i)) (fun k => toK.mapOcc (t k)))
          (Sum.elim (fun i => toK.mapOcc (w' i)) (fun k => toK.mapOcc (t k))) := by
        refine C.W.diagramEq_congr h4 ?_ ?_
        · rintro (i | k)
          · rfl
          · exact (hcommOcc (u k)).trans (congrArg toK.mapOcc (hu k))
        · rintro (i | k)
          · rfl
          · exact congrArg toK.mapOcc (hu k)
      exact C.W.diagramEq_swap h5)
  -- preservation along the two arrows into `K*` returns the comparison to `J` and `Kf`
  intro β' u hβ'
  have hfin := hall (fun b => pK (u b)) (fun b => (u b).1.property) hβ'
  have hlen : #(β' ⊕ (α ⊕ γ)) < μ := hsum hβ' hαγ
  have h6 : C.W.DiagramEq (X := Star) (Y := Star)
      (fun i => toJ.mapOcc (Sum.elim (fun b => pJ (u b)) w i))
      (fun i => toK.mapOcc (Sum.elim (fun b => pK (u b)) w' i)) := by
    refine C.W.diagramEq_congr hfin ?_ ?_
    · rintro (b | i)
      · exact (hcommOcc (u b)).symm
      · rfl
    · rintro (b | i) <;> rfl
  exact C.W.diagramEq_swap
    (C.W.diagramEq_of_common_extension J Kf Star toJ htoJ toK htoK _ _ hlen hlen hlen h6)

theorem infra_9_8_above (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K] (n : ℕ)
    (C : CubeScheme K n)
    (hC : C.IsMarked) {W : WorkingScheme K oneVertexShape} {r : StationaryPrescription K _ W}
    {p : StationaryPrescription K _ C.W} (hIter : CubeScheme.IteratedIncrement W r n C p) :
    ∃ T, ∃ hT : EligibleSubclass C.W.eligible T,
      ∀ μ (hμ : μ ∈ T) (J Kf : C.W.Object μ (hT.1 hμ))
        (h : BoundaryMap K (C.faces _ J) (C.faces _ Kf)),
        IsBoundaryIso h → h.PreservesMarks C →
        ∃ e : SystemArrow K (cubeShape.{u} n) (C.W.asSystem _ J) (C.W.asSystem _ Kf),
          C.W.IsStructIso (X := J) (Y := Kf) e ∧
          ∀ (s : Set (Fin n)) (hs : IsProper s) (x : ((C.faces _ J).obj s).carrier),
            e.onVertex ⟨s⟩ x = h.onFace hs x := by
  classical
  cases n with
  | zero =>
      refine ⟨C.W.eligible, hC.eligible, ?_⟩
      intro μ hμ J Kf h hh hmarks
      have hμinf : ℵ₀ ≤ μ := (hC.working μ hμ).infinite
      have hμpos : 0 < μ := aleph0_pos.trans_le hμinf
      let xs : PEmpty.{u + 1} → Occurrence K (cubeShape.{u} 0) (C.W.asSystem hμ J) :=
        fun i => PEmpty.elim i
      let ys : PEmpty.{u + 1} → Occurrence K (cubeShape.{u} 0) (C.W.asSystem hμ Kf) :=
        fun i => PEmpty.elim i
      have hdiag : C.W.DiagramEq (X := J) (Y := Kf) xs ys :=
        C.W.diagram_empty J Kf
      have hα : #(PEmpty.{u + 1}) < μ := by simpa using hμpos
      obtain ⟨e, he, _⟩ := (C.W.diagram_iso J Kf xs ys hα).mp hdiag
      refine ⟨e, he, ?_⟩
      intro s hs x
      apply False.elim
      apply hs
      ext i
      exact Fin.elim0 i
  | succ n =>
      obtain ⟨T₁, hT₁, H₁⟩ := infra_9_5_9_6_paired K hIter hC
      obtain ⟨T₂, hT₂, H₂⟩ := infra_9_7_above K (n + 1) C hC hIter
      obtain ⟨G, T₃, hT₃, hGle, H₃⟩ :=
        designated_testing C.W hC.package hC.eligible {v | IsProper v.down}
      obtain ⟨T₄, hT₄, H₄⟩ := exact_back_and_forth C.W hC.package hC.eligible
      have hT : EligibleSubclass C.W.eligible (((T₁ ∩ T₂) ∩ T₃) ∩ T₄) :=
        ((hT₁.inter hT₂).inter hT₃).inter hT₄
      refine ⟨((T₁ ∩ T₂) ∩ T₃) ∩ T₄, hT, ?_⟩
      intro μ hμT J Kf h hiso hm
      have hμ : μ ∈ C.W.eligible := hT.1 hμT
      obtain ⟨hjoint, hcompl⟩ := H₁ μ hμ hμT.1.1.1
      obtain ⟨hμ0, hGμ, htest⟩ := H₃ μ hμ hμT.1.2
      have hfix : C.FixingAt hμ := fun J α z σ hα hσ hσμ => H₂ μ hμT.1.1.2 J z σ hα hσ hσμ
      -- the inverse boundary isomorphism
      obtain ⟨g, hg⟩ := BoundaryMap.factor (C.boundaryMap (SystemArrow.refl (C.W.asSystem hμ Kf))) h
        (fun {s} hs x => (hiso hs).2 x)
      have hhg : ∀ {s : Set (Fin (n + 1))} (hs : IsProper s) x,
          h.onFace hs (g.onFace hs x) = x := fun hs x => hg hs x
      have hgh : ∀ {s : Set (Fin (n + 1))} (hs : IsProper s) x,
          g.onFace hs (h.onFace hs x) = x := fun hs x => (h.onFace hs).injective (hhg hs _)
      have hgiso : IsBoundaryIso g := fun {s} hs =>
        ⟨(g.onFace hs).injective, fun y => ⟨h.onFace hs y, hgh hs y⟩⟩
      have hgm : g.PreservesMarks C := hm.of_leftInverse hhg
      have forth : ExactStepAt C.W J Kf
          (fun x : BoundaryElt (C.faces hμ J) => C.boundaryOcc J x.1.val x.2)
          (fun x : BoundaryElt (C.faces hμ J) =>
            C.boundaryOcc Kf x.1.val (h.onFace x.1.property x.2)) :=
        C.exact_step hμ0 hGle hGμ htest hcompl hfix J Kf h hiso hm
      have forth' : ExactStepAt C.W Kf J
          (fun y : BoundaryElt (C.faces hμ Kf) => C.boundaryOcc Kf y.1.val y.2)
          (fun y : BoundaryElt (C.faces hμ Kf) =>
            C.boundaryOcc J y.1.val (g.onFace y.1.property y.2)) :=
        C.exact_step hμ0 hGle hGμ htest hcompl hfix Kf J g hgiso hgm
      have back : ExactBackStepAt C.W J Kf
          (fun x : BoundaryElt (C.faces hμ J) => C.boundaryOcc J x.1.val x.2)
          (fun x : BoundaryElt (C.faces hμ J) =>
            C.boundaryOcc Kf x.1.val (h.onFace x.1.property x.2)) := forth'.back
        (fun y : BoundaryElt (C.faces hμ Kf) =>
          ⟨(⟨y.1, g.onFace y.1.property y.2⟩ : BoundaryElt (C.faces hμ J)), rfl,
            congrArg (C.boundaryOcc Kf y.1.val) (hhg y.1.property y.2)⟩)
        (fun x : BoundaryElt (C.faces hμ J) =>
          ⟨(⟨x.1, h.onFace x.1.property x.2⟩ : BoundaryElt (C.faces hμ Kf)),
            congrArg (C.boundaryOcc J x.1.val) (hgh x.1.property x.2), rfl⟩)
      obtain ⟨e, he, hsurj, hext⟩ := H₄ μ hμ hμT.2 J Kf _ _ forth back
        (fun u hβ => hjoint J Kf h hm (fun i => u i) hβ)
      refine ⟨e, (hC.componentwiseIso J Kf e).2
        ⟨he, fun v => ⟨(e.onVertex v).injective, hsurj v⟩⟩, fun s hs x => ?_⟩
      exact eq_of_heq (Sigma.mk.inj_iff.mp (hext ⟨⟨s, hs⟩, x⟩)).2

end
end AEC
