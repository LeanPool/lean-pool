/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section9.DesignatedCompletion

/-!
# Back-and-forth onto a given target (Theorem 9.8, text.md:230-252)

"We build a back-and-forth sequence of matches `a ↦ a'` of bounded tuples, maintaining
`D_J(a, u) = D_K(a', h(u))` for every bounded boundary tuple `u` (BF). ... Apply this
extension step alternately to `J, K` with `h`, and to `K, J` with `h⁻¹`. Their level has
countable cofinality, so countably many bounded enlargements can exhaust both systems. In each
vertex choose increasing smaller strong submodels whose enumerations are included in these
tuples. The union assignment is onto in every component and is an arrow by the working-package
map criterion ... If an entry lies on the boundary, its equality test with that boundary entry
in (BF) forces its image to be exactly the image under `h`."

Generic in a working package `W`. Condition (BF) is `DesignatedC` for the two given objects.
Unlike the completion of Theorem 9.6 (`designated_completion_at`), the target is not enlarged.
-/

@[expose] public section

namespace AEC
section

universe u

open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}} {W : WorkingScheme K S}
  {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible}

/-- **The forth step into the given target**: a match satisfying (BF) extends over every
bounded list of the source, inside the target itself. -/
def ExactStepAt (W : WorkingScheme K S) {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible}
    (J Kf : W.Object μ hμ) {P : Type u} (pJ : P → Occurrence K S (W.asSystem hμ J))
    (pK : P → Occurrence K S (W.asSystem hμ Kf)) : Prop :=
  ∀ {α γ : Type u} (d : α → Occurrence K S (W.asSystem hμ J))
    (d' : α → Occurrence K S (W.asSystem hμ Kf))
    (c : γ → Occurrence K S (W.asSystem hμ J)), #α < μ → #γ < μ →
    DesignatedC W J Kf pJ pK d d' →
    ∃ c' : γ → Occurrence K S (W.asSystem hμ Kf),
      DesignatedC W J Kf pJ pK (Sum.elim d c) (Sum.elim d' c')

/-- **The back step**: a match satisfying (BF) extends over every bounded list of the target. -/
def ExactBackStepAt (W : WorkingScheme K S) {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible}
    (J Kf : W.Object μ hμ) {P : Type u} (pJ : P → Occurrence K S (W.asSystem hμ J))
    (pK : P → Occurrence K S (W.asSystem hμ Kf)) : Prop :=
  ∀ {α γ : Type u} (d : α → Occurrence K S (W.asSystem hμ J))
    (d' : α → Occurrence K S (W.asSystem hμ Kf))
    (c' : γ → Occurrence K S (W.asSystem hμ Kf)), #α < μ → #γ < μ →
    DesignatedC W J Kf pJ pK d d' →
    ∃ c : γ → Occurrence K S (W.asSystem hμ J),
      DesignatedC W J Kf pJ pK (Sum.elim d c) (Sum.elim d' c')

section Basic

variable {J Kf : W.Object μ hμ} {P : Type u} {pJ : P → Occurrence K S (W.asSystem hμ J)}
  {pK : P → Occurrence K S (W.asSystem hμ Kf)}

private theorem sum_lt (hμ : μ ∈ W.eligible) {a b : Type u} (ha : #a < μ) (hb : #b < μ) :
    #(a ⊕ b) < μ := by
  rw [mk_sum, lift_id, lift_id]
  exact add_lt_of_lt (W.eligible_infinite μ hμ) ha hb

private theorem pempty_lt (hμ : μ ∈ W.eligible) : #PEmpty.{u + 1} < μ := by
  rw [mk_eq_zero]
  exact aleph0_pos.trans_le (W.eligible_infinite μ hμ)

private theorem punit_lt (hμ : μ ∈ W.eligible) : #PUnit.{u + 1} < μ :=
  (mk_lt_aleph0 (α := PUnit.{u + 1})).trans_le (W.eligible_infinite μ hμ)

/-- (BF) is symmetric in the two objects. -/
theorem DesignatedC.symm {α : Type u} {d : α → Occurrence K S (W.asSystem hμ J)}
    {d' : α → Occurrence K S (W.asSystem hμ Kf)} (h : DesignatedC W J Kf pJ pK d d') :
    DesignatedC W Kf J pK pJ d' d :=
  fun u hβ => W.diagram_symm _ _ _ _ (h u hβ)

/-- (BF) may be read through another parametrization of the same matched parameters. -/
theorem DesignatedC.reparam {α : Type u} {d : α → Occurrence K S (W.asSystem hμ J)}
    {d' : α → Occurrence K S (W.asSystem hμ Kf)} (h : DesignatedC W J Kf pJ pK d d')
    {Q : Type u} {qJ : Q → Occurrence K S (W.asSystem hμ J)}
    {qK : Q → Occurrence K S (W.asSystem hμ Kf)}
    (hq : ∀ q, ∃ p, pJ p = qJ q ∧ pK p = qK q) :
    DesignatedC W J Kf qJ qK d d' := by
  choose r hrJ hrK using hq
  intro β u hβ
  refine W.diagramEq_congr (h (fun i => r (u i)) hβ) ?_ ?_
  · rintro (i | i)
    · rfl
    · exact hrJ (u i)
  · rintro (i | i)
    · rfl
    · exact hrK (u i)

/-- (BF) passes to sublists and reindexings of the matched lists. -/
theorem DesignatedC.comp_map {α β : Type u} {d : α → Occurrence K S (W.asSystem hμ J)}
    {d' : α → Occurrence K S (W.asSystem hμ Kf)} (h : DesignatedC W J Kf pJ pK d d')
    (φ : β → α) (hα : #α < μ) (hβ : #β < μ) :
    DesignatedC W J Kf pJ pK (fun b => d (φ b)) (fun b => d' (φ b)) := by
  intro γ u hγ
  have h' := General.diagEq_comp_map (W := W) (fun x : β ⊕ γ => Sum.map φ id x) _ _
    (sum_lt hμ hα hγ) (sum_lt hμ hβ hγ) (h u hγ)
  refine W.diagramEq_congr h' ?_ ?_ <;> rintro (i | i) <;> rfl

/-- Equal entries of the source list are matched with equal entries of the target list. -/
theorem DesignatedC.entry_eq {α : Type u} {d : α → Occurrence K S (W.asSystem hμ J)}
    {d' : α → Occurrence K S (W.asSystem hμ Kf)} (h : DesignatedC W J Kf pJ pK d d')
    (hα : #α < μ) {i j : α} (hij : d i = d j) : d' i = d' j :=
  General.diagEq_entry_eq _ _ (sum_lt hμ hα (pempty_lt hμ))
    (h (fun i : PEmpty.{u + 1} => i.elim) (pempty_lt hμ))
    (i := Sum.inl i) (j := Sum.inl j) hij

/-- An entry of the source list which is a parameter is matched with the image of that
parameter (text.md:252). -/
theorem DesignatedC.param_eq {α : Type u} {d : α → Occurrence K S (W.asSystem hμ J)}
    {d' : α → Occurrence K S (W.asSystem hμ Kf)} (h : DesignatedC W J Kf pJ pK d d')
    (hα : #α < μ) {i : α} {p : P} (hip : d i = pJ p) : d' i = pK p :=
  General.diagEq_entry_eq _ _ (sum_lt hμ hα (punit_lt hμ))
    (h (fun _ : PUnit.{u + 1} => p) (punit_lt hμ))
    (i := Sum.inl i) (j := Sum.inr PUnit.unit) hip

/-- The matched lists have equal diagrams. -/
theorem DesignatedC.diagramEq {α : Type u} {d : α → Occurrence K S (W.asSystem hμ J)}
    {d' : α → Occurrence K S (W.asSystem hμ Kf)} (h : DesignatedC W J Kf pJ pK d d') :
    W.DiagramEq (X := J) (Y := Kf) d d' :=
  (W.diagram_restrict J Kf _ _ _ _ (h (fun i : PEmpty.{u + 1} => i.elim) (pempty_lt hμ))).1

/-- The empty match satisfies (BF) when the parameters and their images have equal bounded
diagrams (Lemma 9.5 in the application). -/
theorem DesignatedC.empty
    (joint : ∀ {β : Type u} (u : β → P), #β < μ →
      W.DiagramEq (X := J) (Y := Kf) (fun i => pJ (u i)) (fun i => pK (u i))) :
    DesignatedC W J Kf pJ pK (fun i : PEmpty.{u + 1} => i.elim)
      (fun i : PEmpty.{u + 1} => i.elim) := by
  intro β u hβ
  have h := General.diagEq_comp_map (W := W)
    (fun x : PEmpty.{u + 1} ⊕ β => Sum.elim (fun i : PEmpty.{u + 1} => i.elim) id x)
    _ _ hβ (sum_lt hμ (pempty_lt hμ) hβ) (joint u hβ)
  refine W.diagramEq_congr h ?_ ?_ <;> rintro (i | i) <;> first | exact i.elim | rfl

/-- The back step from the forth step of the reversed problem, whose parameters are the
images of the given ones (`h⁻¹` in the application). -/
theorem ExactStepAt.back {Q : Type u} {qK : Q → Occurrence K S (W.asSystem hμ Kf)}
    {qJ : Q → Occurrence K S (W.asSystem hμ J)} (forth : ExactStepAt W Kf J qK qJ)
    (hq : ∀ q, ∃ p, pJ p = qJ q ∧ pK p = qK q) (hp : ∀ p, ∃ q, qJ q = pJ p ∧ qK q = pK p) :
    ExactBackStepAt W J Kf pJ pK := by
  intro α γ d d' c' hα hγ hC
  have h1 : DesignatedC W J Kf qJ qK d d' := hC.reparam hq
  have h2 : DesignatedC W Kf J qK qJ d' d := h1.symm
  obtain ⟨c, hc⟩ := forth d' d c' hα hγ h2
  have h3 : DesignatedC W J Kf qJ qK (Sum.elim d c) (Sum.elim d' c') := hc.symm
  exact ⟨c, h3.reparam hp⟩

end Basic

/-- A stage of the back-and-forth: images `wK` of a list `xs` of `J` and preimages `wJ` of a
list `ys` of `Kf` such that the resulting match satisfies (BF). -/
structure ExactStage (W : WorkingScheme K S) {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible}
    (J Kf : W.Object μ hμ) {P : Type u} (pJ : P → Occurrence K S (W.asSystem hμ J))
    (pK : P → Occurrence K S (W.asSystem hμ Kf)) {α α' : Type u}
    (xs : α → Occurrence K S (W.asSystem hμ J))
    (ys : α' → Occurrence K S (W.asSystem hμ Kf)) where
  /-- The tuple realized exactly in the fixed stage object. -/
  wK : α → Occurrence K S (W.asSystem hμ Kf)
  /-- The tuple realized exactly in the comparison stage object. -/
  wJ : α' → Occurrence K S (W.asSystem hμ J)
  hC : DesignatedC W J Kf pJ pK (Sum.elim xs wJ) (Sum.elim wK ys)

section Stages

variable {J Kf : W.Object μ hμ} {P : Type u} {pJ : P → Occurrence K S (W.asSystem hμ J)}
  {pK : P → Occurrence K S (W.asSystem hμ Kf)}

/-- One forth step followed by one back step, coherent with the previous stage. -/
theorem ExactStage.next (forth : ExactStepAt W J Kf pJ pK) (back : ExactBackStepAt W J Kf pJ pK)
    {α α' β β' : Type u} {xs : α → Occurrence K S (W.asSystem hμ J)}
    {ys : α' → Occurrence K S (W.asSystem hμ Kf)} (st : ExactStage W J Kf pJ pK xs ys)
    (hα : #α < μ) (hα' : #α' < μ)
    (xs' : β → Occurrence K S (W.asSystem hμ J)) (ys' : β' → Occurrence K S (W.asSystem hμ Kf))
    (hβ : #β < μ) (hβ' : #β' < μ)
    (e : α → β) (he : ∀ i, xs' (e i) = xs i) (e' : α' → β') (he' : ∀ i, ys' (e' i) = ys i) :
    ∃ st' : ExactStage W J Kf pJ pK xs' ys',
      (∀ i, st'.wK (e i) = st.wK i) ∧ (∀ i, st'.wJ (e' i) = st.wJ i) := by
  have h1 : #(α ⊕ α') < μ := sum_lt hμ hα hα'
  have h2 : #((α ⊕ α') ⊕ β) < μ := sum_lt hμ h1 hβ
  have h3 : #(((α ⊕ α') ⊕ β) ⊕ β') < μ := sum_lt hμ h2 hβ'
  obtain ⟨wK, hforth⟩ := forth _ _ xs' h1 hβ st.hC
  obtain ⟨wJ, hback⟩ := back _ _ ys' h2 hβ' hforth
  refine ⟨⟨wK, wJ, ?_⟩, fun i => ?_, fun i => ?_⟩
  · intro δ u hδ
    refine W.diagramEq_congr (DesignatedC.comp_map hback
      (fun x : β ⊕ β' => Sum.elim (fun b => Sum.inl (Sum.inr b)) (fun b => Sum.inr b) x)
      h3 (sum_lt hμ hβ hβ') u hδ) ?_ ?_ <;> rintro ((i | i) | i) <;> rfl
  · exact hback.entry_eq h3 (i := Sum.inl (Sum.inr (e i)))
      (j := Sum.inl (Sum.inl (Sum.inl i))) (he i)
  · have hs : DesignatedC W Kf J pK pJ _ _ := hback.symm
    exact hs.entry_eq h3 (i := Sum.inr (e' i))
      (j := Sum.inl (Sum.inl (Sum.inr i))) (he' i)

/-- The `ω`-sequence of stages along two increasing sequences of bounded lists. -/
theorem ExactStage.exists_chain (forth : ExactStepAt W J Kf pJ pK)
    (back : ExactBackStepAt W J Kf pJ pK)
    (joint : ∀ {β : Type u} (u : β → P), #β < μ →
      W.DiagramEq (X := J) (Y := Kf) (fun i => pJ (u i)) (fun i => pK (u i)))
    {α α' : ℕ → Type u} (xs : ∀ n, α n → Occurrence K S (W.asSystem hμ J))
    (ys : ∀ n, α' n → Occurrence K S (W.asSystem hμ Kf))
    (hα : ∀ n, #(α n) < μ) (hα' : ∀ n, #(α' n) < μ)
    (e : ∀ n, α n → α (n + 1)) (he : ∀ n i, xs (n + 1) (e n i) = xs n i)
    (e' : ∀ n, α' n → α' (n + 1)) (he' : ∀ n i, ys (n + 1) (e' n i) = ys n i) :
    ∃ stage : ∀ n, ExactStage W J Kf pJ pK (xs n) (ys n),
      (∀ n i, (stage (n + 1)).wK (e n i) = (stage n).wK i) ∧
      ∀ n i, (stage (n + 1)).wJ (e' n i) = (stage n).wJ i := by
  classical
  have hempty : DesignatedC W J Kf pJ pK (fun i : PEmpty.{u + 1} => i.elim)
      (fun i : PEmpty.{u + 1} => i.elim) := DesignatedC.empty joint
  have hinit : DesignatedC W J Kf pJ pK
      (Sum.elim (fun i : PEmpty.{u + 1} => i.elim) (fun i : PEmpty.{u + 1} => i.elim))
      (Sum.elim (fun i : PEmpty.{u + 1} => i.elim) (fun i : PEmpty.{u + 1} => i.elim)) := by
    intro β u hβ
    refine W.diagramEq_congr (DesignatedC.comp_map hempty
      (fun x : PEmpty.{u + 1} ⊕ PEmpty.{u + 1} => Sum.elim id id x) (pempty_lt hμ)
      (sum_lt hμ (pempty_lt hμ) (pempty_lt hμ)) u hβ) ?_ ?_ <;> rintro ((i | i) | i) <;>
        first | exact i.elim | rfl
  let init : ExactStage W J Kf pJ pK (fun i : PEmpty.{u + 1} => i.elim)
      (fun i : PEmpty.{u + 1} => i.elim) := ⟨fun i => i.elim, fun i => i.elim, hinit⟩
  obtain ⟨st0, -⟩ := init.next forth back (pempty_lt hμ) (pempty_lt hμ) (xs 0) (ys 0)
    (hα 0) (hα' 0) (fun i => i.elim) (fun i => i.elim) (fun i => i.elim) (fun i => i.elim)
  have hnext : ∀ n (st : ExactStage W J Kf pJ pK (xs n) (ys n)),
      ∃ st' : ExactStage W J Kf pJ pK (xs (n + 1)) (ys (n + 1)),
        (∀ i, st'.wK (e n i) = st.wK i) ∧ (∀ i, st'.wJ (e' n i) = st.wJ i) := fun n st =>
    st.next forth back (hα n) (hα' n) (xs (n + 1)) (ys (n + 1)) (hα (n + 1)) (hα' (n + 1))
      (e n) (he n) (e' n) (he' n)
  choose F hFK hFJ using hnext
  let stage : ∀ n, ExactStage W J Kf pJ pK (xs n) (ys n) := fun n =>
    Nat.rec (motive := fun n => ExactStage W J Kf pJ pK (xs n) (ys n)) st0
      (fun n st => F n st) n
  exact ⟨stage, fun n => hFK n (stage n), fun n => hFJ n (stage n)⟩

end Stages

/-- **Back-and-forth at one level** (text.md:252): alternate the two extension steps along
vertexwise exhaustions of both objects by smaller strong submodels and take the union. The
result is an arrow onto the given target extending the matched parameters. -/
theorem exact_back_and_forth_at (hW : IsWorkingPackage W) {T5 : Set Cardinal.{u}}
    (C : General.LevelClosure W T5) (hμC : μ ∈ C.tail) (hμ0 : ℵ₀ < μ)
    (J Kf : W.Object μ hμ) {P : Type u}
    (pJ : P → Occurrence K S (W.asSystem hμ J)) (pK : P → Occurrence K S (W.asSystem hμ Kf))
    (forth : ExactStepAt W J Kf pJ pK) (back : ExactBackStepAt W J Kf pJ pK)
    (joint : ∀ {β : Type u} (u : β → P), #β < μ →
      W.DiagramEq (X := J) (Y := Kf) (fun i => pJ (u i)) (fun i => pK (u i))) :
    ∃ f : SystemArrow K S (W.asSystem hμ J) (W.asSystem hμ Kf),
      W.permitted (X := J) (Y := Kf) f ∧ (∀ v, Function.Surjective (f.onVertex v)) ∧
      ∀ p, f.mapOcc (pJ p) = pK p := by
  classical
  have h0 : #PEmpty.{u + 1} < μ := pempty_lt hμ
  -- exhaustions of both objects by increasing `ω`-sequences of bounded lists
  obtain ⟨M, j, ι, hj, -, hι, hjcov, -, hcard⟩ :=
    General.infra_615_scheme_vertex_tower C hμC hμ0 (B := J)
      (d := fun i : PEmpty.{u + 1} => i.elim) h0
  obtain ⟨M', j', ι', -, -, hι', hjcov', -, hcard'⟩ :=
    General.infra_615_scheme_vertex_tower C hμC hμ0 (B := Kf)
      (d := fun i : PEmpty.{u + 1} => i.elim) h0
  let α : ℕ → Type u := fun n => Σ v : S.Vertex, (M v n).carrier
  let xs : ∀ n, α n → Occurrence K S (W.asSystem hμ J) := fun n p => ⟨p.1, j p.1 n p.2⟩
  let e : ∀ n, α n → α (n + 1) := fun n p => ⟨p.1, ι p.1 n p.2⟩
  have he : ∀ n i, xs (n + 1) (e n i) = xs n i := fun n i =>
    congrArg (Sigma.mk i.1) (hι i.1 n i.2)
  let α' : ℕ → Type u := fun n => Σ v : S.Vertex, (M' v n).carrier
  let ys : ∀ n, α' n → Occurrence K S (W.asSystem hμ Kf) := fun n p => ⟨p.1, j' p.1 n p.2⟩
  let e' : ∀ n, α' n → α' (n + 1) := fun n p => ⟨p.1, ι' p.1 n p.2⟩
  have he' : ∀ n i, ys (n + 1) (e' n i) = ys n i := fun n i =>
    congrArg (Sigma.mk i.1) (hι' i.1 n i.2)
  obtain ⟨stage, hwK, hwJ⟩ :=
    ExactStage.exists_chain forth back joint xs ys hcard hcard' e he e' he'
  have hlen : ∀ n, #(α n ⊕ α' n) < μ := fun n => sum_lt hμ (hcard n) (hcard' n)
  -- later stages extend earlier ones
  have liftJ : ∀ n m, n ≤ m → ∀ i : α n, ∃ i' : α m,
      xs m i' = xs n i ∧ (stage m).wK i' = (stage n).wK i := by
    intro n m hnm
    induction m, hnm using Nat.le_induction with
    | base => exact fun i => ⟨i, rfl, rfl⟩
    | succ m _ ih =>
      intro i
      obtain ⟨i', h1, h2⟩ := ih i
      exact ⟨e m i', (he m i').trans h1, (hwK m i').trans h2⟩
  have liftK : ∀ n m, n ≤ m → ∀ i : α' n, ∃ i' : α' m,
      ys m i' = ys n i ∧ (stage m).wJ i' = (stage n).wJ i := by
    intro n m hnm
    induction m, hnm using Nat.le_induction with
    | base => exact fun i => ⟨i, rfl, rfl⟩
    | succ m _ ih =>
      intro i
      obtain ⟨i', h1, h2⟩ := ih i
      exact ⟨e' m i', (he' m i').trans h1, (hwJ m i').trans h2⟩
  -- each stage is carried by a structural isomorphism
  have hiso : ∀ n, ∃ φ : SystemArrow K S (W.asSystem hμ J) (W.asSystem hμ Kf),
      W.IsStructIso (X := J) (Y := Kf) φ ∧
      ∀ i, (stage n).wK i = ⟨(xs n i).1, φ.onVertex (xs n i).1 (xs n i).2⟩ := by
    intro n
    have hd : W.DiagramEq (X := J) (Y := Kf) (Sum.elim (xs n) (stage n).wJ)
        (Sum.elim (stage n).wK (ys n)) := DesignatedC.diagramEq (stage n).hC
    obtain ⟨φ, hφ, hφv⟩ := (W.diagram_iso J Kf _ _ (hlen n)).1 hd
    exact ⟨φ, hφ, fun i => hφv (Sum.inl i)⟩
  choose φ hφ hφw using hiso
  have hφstep : ∀ v n (x : (M v n).carrier),
      (φ (n + 1)).onVertex v (j v (n + 1) (ι v n x)) = (φ n).onVertex v (j v n x) := by
    intro v n x
    have h1 := hwK n ⟨v, x⟩
    rw [hφw (n + 1), hφw n] at h1
    exact eq_of_heq (Sigma.mk.inj_iff.mp h1).2
  -- vertexwise glue
  have hglue : ∀ v, ∃ F : Language.Embedding K.τ ((W.asSystem hμ J).obj v).carrier
      ((W.asSystem hμ Kf).obj v).carrier,
      K.Strong F ∧ ∀ n x, F (j v n x) = (φ n).onVertex v (j v n x) := by
    intro v
    exact exists_strong_of_nat_exhaustion ((W.asSystem hμ J).inK v)
      ((W.asSystem hμ Kf).inK v) (M v) (j v) (hj v) (fun n x => ⟨ι v n x, hι v n x⟩)
      (hjcov v) (fun n => ((φ n).onVertex v).comp (j v n))
      (fun n => K.strong_trans _ _ (hj v n) ((φ n).onVertex_strong v)) (by
        intro n x y hxy
        have hy : y = ι v n x := (j v (n + 1)).injective (hxy.trans (hι v n x).symm)
        subst hy
        exact hφstep v n x)
  choose Fv hFvS hFv using hglue
  have hmono : ∀ v n m, n ≤ m → ∀ x, ∃ y, j v m y = j v n x := by
    intro v n m hnm
    induction m, hnm using Nat.le_induction with
    | base => exact fun x => ⟨x, rfl⟩
    | succ m _ ih =>
      intro x
      obtain ⟨y, hy⟩ := ih x
      exact ⟨ι v m y, (hι v m y).trans hy⟩
  have hFv' : ∀ v n m, n ≤ m → ∀ x, Fv v (j v n x) = (φ m).onVertex v (j v n x) := by
    intro v n m hnm x
    obtain ⟨y, hy⟩ := hmono v n m hnm x
    rw [← hy]
    exact hFv v m y
  let f : SystemArrow K S (W.asSystem hμ J) (W.asSystem hμ Kf) :=
    { onVertex := Fv
      onVertex_strong := hFvS
      comm := by
        intro a b h
        ext x
        obtain ⟨n1, x1, hx1⟩ := hjcov a x
        obtain ⟨n2, y2, hy2⟩ := hjcov b ((W.asSystem hμ J).edge h x)
        have hc := DFunLike.congr_fun ((φ (max n1 n2)).comm h) x
        simp only [Language.Embedding.comp_apply] at hc ⊢
        rw [← hy2, hFv' b n2 (max n1 n2) (le_max_right _ _) y2, hy2, hc, ← hx1,
          hFv' a n1 (max n1 n2) (le_max_left _ _) x1] }
  have hfxs : ∀ n i, f.mapOcc (xs n i) = (stage n).wK i := fun n i =>
    (congrArg (Sigma.mk i.1) (hFv i.1 n i.2)).trans (hφw n i).symm
  have hcov : ∀ o : Occurrence K S (W.asSystem hμ J), ∃ n i, xs n i = o := by
    rintro ⟨v, b⟩
    obtain ⟨n, x, hx⟩ := hjcov v b
    exact ⟨n, ⟨v, x⟩, congrArg (Sigma.mk v) hx⟩
  have hcov' : ∀ o : Occurrence K S (W.asSystem hμ Kf), ∃ n i, ys n i = o := by
    rintro ⟨v, b⟩
    obtain ⟨n, x, hx⟩ := hjcov' v b
    exact ⟨n, ⟨v, x⟩, congrArg (Sigma.mk v) hx⟩
  refine ⟨f, ?_, ?_, ?_⟩
  · -- the map criterion of the working package (Definition 5.2(4))
    refine hW.2.2.2.1.exhaustion J Kf f xs hcard (fun n => ⟨e n, he n⟩) hcov (fun n => ?_)
    have hd : W.DiagramEq (X := J) (Y := Kf) (Sum.elim (xs n) (stage n).wJ)
        (Sum.elim (stage n).wK (ys n)) := DesignatedC.diagramEq (stage n).hC
    have h := (W.diagram_restrict J Kf _ _ _ _ hd).1
    exact W.diagramEq_congr h (fun _ => rfl) (fun i => (hfxs n i).symm)
  · -- onto: every entry of the target is the image of its chosen preimage
    intro v y
    obtain ⟨n, i', hi'⟩ := hcov' ⟨v, y⟩
    obtain ⟨m, i, hi⟩ := hcov ((stage n).wJ i')
    obtain ⟨a, ha1, ha2⟩ := liftJ m (max n m) (le_max_right _ _) i
    obtain ⟨b, hb1, hb2⟩ := liftK n (max n m) (le_max_left _ _) i'
    have hab : Sum.elim (xs (max n m)) (stage (max n m)).wJ (Sum.inl a) =
        Sum.elim (xs (max n m)) (stage (max n m)).wJ (Sum.inr b) :=
      (ha1.trans hi).trans hb2.symm
    have hk := DesignatedC.entry_eq (stage (max n m)).hC (hlen _) hab
    have hx : f.mapOcc ((stage n).wJ i') = ⟨v, y⟩ := by
      rw [← hi, ← ha1, hfxs]
      exact hk.trans (hb1.trans hi')
    generalize (stage n).wJ i' = o at hx
    obtain ⟨w, x⟩ := o
    obtain ⟨rfl, hxy⟩ := Sigma.mk.inj_iff.mp hx
    exact ⟨x, eq_of_heq hxy⟩
  · -- boundary entries go to their images
    intro p
    obtain ⟨n, i, hi⟩ := hcov (pJ p)
    rw [← hi, hfxs]
    exact DesignatedC.param_eq (stage n).hC (hlen n) (i := Sum.inl i) hi

/-- **Back-and-forth onto the given target** at sufficiently closed levels: the levels of
countable cofinality at which both objects are exhausted by countably many bounded lists
containing strong submodel enumerations. -/
theorem exact_back_and_forth (W : WorkingScheme K S) (hW : IsWorkingPackage W)
    [CategoricalUnbounded K] (hE : EligibleSubclass W.eligible W.eligible) :
    ∃ T, EligibleSubclass W.eligible T ∧
      ∀ μ (hμ : μ ∈ W.eligible), μ ∈ T →
        ∀ (J Kf : W.Object μ hμ) {P : Type u}
        (pJ : P → Occurrence K S (W.asSystem hμ J))
        (pK : P → Occurrence K S (W.asSystem hμ Kf)),
        ExactStepAt W J Kf pJ pK → ExactBackStepAt W J Kf pJ pK →
        (∀ {β : Type u} (u : β → P), #β < μ →
          W.DiagramEq (X := J) (Y := Kf) (fun i => pJ (u i)) (fun i => pK (u i))) →
        ∃ f : SystemArrow K S (W.asSystem hμ J) (W.asSystem hμ Kf),
          W.permitted (X := J) (Y := Kf) f ∧ (∀ v, Function.Surjective (f.onVertex v)) ∧
          ∀ p, f.mapOcc (pJ p) = pK p := by
  classical
  let Pd := singleModelDataOfCategorical K
  let C : General.LevelClosure W W.eligible := ⟨Pd, fun κ =>
    ⟨_, (infra_78_closedTowerT_sup_mem Pd W.eligible hE.2.1 hE.2.2 κ).1,
      (infra_78_closedTowerT_sup_mem Pd W.eligible hE.2.1 hE.2.2 κ).2⟩⟩
  let G : Cardinal.{u} → Cardinal.{u} := fun σ => σ
  have hS : EligibleSubclass W.eligible (testingClosed C G) := by
    refine ⟨fun μ hμ => hμ.1.1, fun κ => ?_, testingClosed_countablySupClosed C hE.2.2 G⟩
    obtain ⟨μ, hκ, hcl, h0, hgμ⟩ := general_closedTail_under C.P W.eligible hE.2.1 hE.2.2 G κ
    exact ⟨μ, hκ, hcl, h0, hgμ⟩
  refine ⟨testingClosed C G, hS, ?_⟩
  intro μ hμ hμT J Kf P pJ pK forth back joint
  exact exact_back_and_forth_at hW C hμT.1 hμT.2.1 J Kf pJ pK forth back joint

end
end AEC
