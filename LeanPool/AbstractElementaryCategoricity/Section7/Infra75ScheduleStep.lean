/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section7.Infra75BaseMatch

/-!
One step of a Proposition 7.5(2) schedule: a Galois match of size below the level stays a match,
and stays below the level, after the one-step images of its entries under the specified arrows
are appended.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

theorem infra_75_edge_index_small {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {μ : Cardinal.{u}} (hinf : ℵ₀ ≤ μ)
    {Y : SystemObject K S} {bIdx ι : Type u}
    (b : bIdx → Occurrence K S Y) (c : ι → Occurrence K S Y)
    (hb : #bIdx < μ) (hι : #ι < μ) :
    let full := seqJoint b c
    let κ := Σ k : bIdx ⊕ ι, {j : S.Vertex // S.specified (full k).1 j}
    #κ < μ ∧ #(ι ⊕ κ) < μ := by
  intro full κ
  have hsum : #(bIdx ⊕ ι) < μ := by
    rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
    exact Cardinal.add_lt_of_lt hinf hb hι
  have : Finite S.Vertex := S.vertexFinite
  have hV : #S.Vertex < μ := (Cardinal.mk_lt_aleph0 S.Vertex).trans_le hinf
  let toProd : κ → (bIdx ⊕ ι) × S.Vertex := fun p => ⟨p.1, p.2.val⟩
  have hinj : Function.Injective toProd := by
    intro p q h
    have hk : p.1 = q.1 := congrArg Prod.fst h
    have hj : p.2.val = q.2.val := congrArg Prod.snd h
    cases p with
    | mk k s =>
      cases q with
      | mk k' s' =>
        cases hk
        cases s with
        | mk j hs =>
          cases s' with
          | mk j' hs' =>
            cases hj
            rfl
  have hprod : #((bIdx ⊕ ι) × S.Vertex) < μ := by
    rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id]
    exact Cardinal.mul_lt_of_lt hinf hsum hV
  have hκ : #κ < μ := lt_of_le_of_lt (Cardinal.mk_le_of_injective hinj) hprod
  refine ⟨hκ, ?_⟩
  rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
  exact Cardinal.add_lt_of_lt hinf hι hκ

/-- Appending every one-step edge image keeps the match and the size bound. -/
theorem infra_75_append_edges {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible}
    (hinf : ℵ₀ ≤ μ)
    {X Y Y₂ : W.Object μ hμ}
    (incl : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ Y))
    (hincl : W.permitted (X := X) (Y := Y) incl)
    (incl₂ : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ Y₂))
    (hincl₂ : W.permitted (X := X) (Y := Y₂) incl₂)
    {bIdx ι : Type u}
    (b : bIdx → Occurrence K S (W.asSystem hμ Y))
    (b₂ : bIdx → Occurrence K S (W.asSystem hμ Y₂))
    (c : ι → Occurrence K S (W.asSystem hμ Y))
    (c₂ : ι → Occurrence K S (W.asSystem hμ Y₂))
    (hb : #bIdx < μ) (hι : #ι < μ)
    (hmatch : SameGaloisType (asTuple incl hincl (seqJoint b c))
      (asTuple incl₂ hincl₂ (seqJoint b₂ c₂)) (Equiv.refl _) (Equiv.refl _)) :
    let full := seqJoint b c
    let κ := Σ k : bIdx ⊕ ι, {j : S.Vertex // S.specified (full k).1 j}
    let edgeY : κ → Occurrence K S (W.asSystem hμ Y) :=
      fun p => ⟨p.2.val, (W.asSystem hμ Y).edge p.2.property (full p.1).2⟩
    let full₂ := seqJoint b₂ c₂
    let hvtx : ∀ k, (full k).1 = (full₂ k).1 :=
      sameGalois_vertex incl hincl incl₂ hincl₂ full full₂ hmatch
    let edgeY₂ : κ → Occurrence K S (W.asSystem hμ Y₂) :=
      fun p => ⟨p.2.val,
        (W.asSystem hμ Y₂).edge
          (show S.specified (full₂ p.1).1 p.2.val from hvtx p.1 ▸ p.2.property)
          (full₂ p.1).2⟩
    #κ < μ ∧ #(ι ⊕ κ) < μ ∧
      SameGaloisType
        (asTuple incl hincl (seqJoint b (seqJoint c edgeY)))
        (asTuple incl₂ hincl₂ (seqJoint b₂ (seqJoint c₂ edgeY₂)))
        (Equiv.refl _) (Equiv.refl _) := by
  intro full κ edgeY full₂ hvtx edgeY₂
  refine ⟨(infra_75_edge_index_small (Y := W.asSystem hμ Y) hinf b c hb hι).1,
    (infra_75_edge_index_small (Y := W.asSystem hμ Y) hinf b c hb hι).2, ?_⟩
  simpa [full, κ, edgeY, full₂, hvtx, edgeY₂] using
    match_append_edges W incl hincl incl₂ hincl₂ b b₂ c c₂ hmatch

/-- Appending any tuple from the base, pushed along both arrows, keeps the match and the
size bound. Old entries stay at `Sum.inl`. -/
theorem infra_75_append_base_chunk {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible}
    (hinf : ℵ₀ ≤ μ)
    {X Y Y₂ : W.Object μ hμ}
    (incl : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ Y))
    (hincl : W.permitted (X := X) (Y := Y) incl)
    (incl₂ : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ Y₂))
    (hincl₂ : W.permitted (X := X) (Y := Y₂) incl₂)
    {bIdx ι κ : Type u}
    (b : bIdx → Occurrence K S (W.asSystem hμ Y))
    (b₂ : bIdx → Occurrence K S (W.asSystem hμ Y₂))
    (c : ι → Occurrence K S (W.asSystem hμ Y))
    (c₂ : ι → Occurrence K S (W.asSystem hμ Y₂))
    (p : κ → Occurrence K S (W.asSystem hμ X))
    (hι : #ι < μ) (hκ : #κ < μ)
    (hmatch : SameGaloisType (asTuple incl hincl (seqJoint b c))
      (asTuple incl₂ hincl₂ (seqJoint b₂ c₂)) (Equiv.refl _) (Equiv.refl _)) :
    let push : κ → Occurrence K S (W.asSystem hμ Y) :=
      fun i => ⟨(p i).1, incl.onVertex (p i).1 (p i).2⟩
    let push₂ : κ → Occurrence K S (W.asSystem hμ Y₂) :=
      fun i => ⟨(p i).1, incl₂.onVertex (p i).1 (p i).2⟩
    #(ι ⊕ κ) < μ ∧
      SameGaloisType
        (asTuple incl hincl (seqJoint b (seqJoint c push)))
        (asTuple incl₂ hincl₂ (seqJoint b₂ (seqJoint c₂ push₂)))
        (Equiv.refl _) (Equiv.refl _) ∧
      ∀ i, seqJoint c push (Sum.inl i) = c i ∧
        seqJoint c₂ push₂ (Sum.inl i) = c₂ i := by
  intro push push₂
  refine ⟨?_, match_append_base W incl hincl incl₂ hincl₂ b b₂ c c₂ hmatch p, ?_⟩
  · rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
    exact Cardinal.add_lt_of_lt hinf hι hκ
  · intro i
    exact ⟨rfl, rfl⟩

/-- A forth step appends a chosen bounded list from the first object and returns some matching
list on the second. Old entries stay at `Sum.inl`. -/
theorem infra_75_append_forth {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (T : Set Cardinal.{u}) (hT : EligibleSubclass W.eligible T)
    (hforth : ForthStep W T hT) {μ : Cardinal.{u}} (hμT : μ ∈ T)
    (hinf : ℵ₀ ≤ μ)
    {X Y Y₂ : W.Object μ (hT.1 hμT)}
    (incl : SystemArrow K S (W.asSystem _ X) (W.asSystem _ Y))
    (hincl : W.permitted (X := X) (Y := Y) incl)
    (incl₂ : SystemArrow K S (W.asSystem _ X) (W.asSystem _ Y₂))
    (hincl₂ : W.permitted (X := X) (Y := Y₂) incl₂)
    {bIdx ι κ : Type u}
    (b : bIdx → Occurrence K S (W.asSystem _ Y))
    (b₂ : bIdx → Occurrence K S (W.asSystem _ Y₂))
    (hb : #bIdx < μ)
    (hAll : AllDominated incl hincl bIdx b)
    (hAll₂ : AllDominated incl₂ hincl₂ bIdx b₂)
    (hGal : SameGaloisType (asTuple incl hincl b) (asTuple incl₂ hincl₂ b₂)
      (Equiv.refl bIdx) (Equiv.refl bIdx))
    (c : ι → Occurrence K S (W.asSystem _ Y))
    (c₂ : ι → Occurrence K S (W.asSystem _ Y₂))
    (d : κ → Occurrence K S (W.asSystem _ Y))
    (hι : #ι < μ) (hκ : #κ < μ)
    (hmatch : SameGaloisType (asTuple incl hincl (seqJoint b c))
      (asTuple incl₂ hincl₂ (seqJoint b₂ c₂)) (Equiv.refl _) (Equiv.refl _)) :
    ∃ e : κ → Occurrence K S (W.asSystem _ Y₂),
      #(ι ⊕ κ) < μ ∧
        SameGaloisType
          (asTuple incl hincl (seqJoint b (seqJoint c d)))
          (asTuple incl₂ hincl₂ (seqJoint b₂ (seqJoint c₂ e)))
          (Equiv.refl _) (Equiv.refl _) ∧
        ∀ i, seqJoint c d (Sum.inl i) = c i ∧ seqJoint c₂ e (Sum.inl i) = c₂ i := by
  obtain ⟨e, he⟩ :=
    hforth μ hμT incl hincl incl₂ hincl₂ b b₂ hb hAll hAll₂ hGal c c₂ d hι hκ hmatch
  refine ⟨e, ?_, he, fun i => ⟨rfl, rfl⟩⟩
  rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
  exact Cardinal.add_lt_of_lt hinf hι hκ

/-- A back step appends a chosen bounded list from the second object and returns some matching
list on the first. Old entries stay at `Sum.inl`. -/
theorem infra_75_append_back {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (T : Set Cardinal.{u}) (hT : EligibleSubclass W.eligible T)
    (hback : BackStep W T hT) {μ : Cardinal.{u}} (hμT : μ ∈ T)
    (hinf : ℵ₀ ≤ μ)
    {X Y Y₂ : W.Object μ (hT.1 hμT)}
    (incl : SystemArrow K S (W.asSystem _ X) (W.asSystem _ Y))
    (hincl : W.permitted (X := X) (Y := Y) incl)
    (incl₂ : SystemArrow K S (W.asSystem _ X) (W.asSystem _ Y₂))
    (hincl₂ : W.permitted (X := X) (Y := Y₂) incl₂)
    {bIdx ι κ : Type u}
    (b : bIdx → Occurrence K S (W.asSystem _ Y))
    (b₂ : bIdx → Occurrence K S (W.asSystem _ Y₂))
    (hb : #bIdx < μ)
    (hAll : AllDominated incl hincl bIdx b)
    (hAll₂ : AllDominated incl₂ hincl₂ bIdx b₂)
    (hGal : SameGaloisType (asTuple incl hincl b) (asTuple incl₂ hincl₂ b₂)
      (Equiv.refl bIdx) (Equiv.refl bIdx))
    (c : ι → Occurrence K S (W.asSystem _ Y))
    (c₂ : ι → Occurrence K S (W.asSystem _ Y₂))
    (d : κ → Occurrence K S (W.asSystem _ Y₂))
    (hι : #ι < μ) (hκ : #κ < μ)
    (hmatch : SameGaloisType (asTuple incl hincl (seqJoint b c))
      (asTuple incl₂ hincl₂ (seqJoint b₂ c₂)) (Equiv.refl _) (Equiv.refl _)) :
    ∃ e : κ → Occurrence K S (W.asSystem _ Y),
      #(ι ⊕ κ) < μ ∧
        SameGaloisType
          (asTuple incl hincl (seqJoint b (seqJoint c e)))
          (asTuple incl₂ hincl₂ (seqJoint b₂ (seqJoint c₂ d)))
          (Equiv.refl _) (Equiv.refl _) ∧
        ∀ i, seqJoint c e (Sum.inl i) = c i ∧ seqJoint c₂ d (Sum.inl i) = c₂ i := by
  obtain ⟨e, he⟩ :=
    hback μ hμT incl hincl incl₂ hincl₂ b b₂ hb hAll hAll₂ hGal c c₂ d hι hκ hmatch
  refine ⟨e, ?_, he, fun i => ⟨rfl, rfl⟩⟩
  rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
  exact Cardinal.add_lt_of_lt hinf hι hκ

/-- The occurrences in an object of level `μ` number at most `μ`. -/
theorem infra_75_occ_le {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) {μ : Cardinal.{u}} (hμ : μ ∈ W.eligible)
    (hinf : ℵ₀ ≤ μ) (X : W.Object μ hμ) :
    #(Occurrence K S (W.asSystem hμ X)) ≤ μ := by
  rw [Cardinal.mk_sigma]
  have hpt : (sum fun v => #(((W.asSystem hμ X).obj v).carrier)) =
      sum fun _ : S.Vertex => μ := by
    congr
    funext v
    simpa [Model.card] using W.vertex_card hμ X v
  rw [hpt, Cardinal.sum_const']
  have : Finite S.Vertex := S.vertexFinite
  by_cases hV : Nonempty S.Vertex
  · have hpos : #S.Vertex ≠ 0 := Cardinal.mk_ne_zero_iff.mpr hV
    have hle : #S.Vertex ≤ μ := (Cardinal.mk_lt_aleph0 S.Vertex).le.trans hinf
    rw [Cardinal.mul_eq_right hinf hle hpos]
  · have hE : IsEmpty S.Vertex := not_nonempty_iff.mp hV
    have h0 : #S.Vertex = 0 := Cardinal.mk_eq_zero_iff.mpr hE
    simp []

/-- Equal occurrences have equal images under a specified arrow. -/
theorem occurrence_edge_eq {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {sys : SystemObject K S} {o o' : Occurrence K S sys} (ho : o = o')
    {j : S.Vertex} (hs : S.specified o.1 j) (hs' : S.specified o'.1 j) :
    sys.edge hs o.2 = sys.edge hs' o'.2 := by
  rcases o with ⟨v, x⟩
  rcases o' with ⟨v', x'⟩
  have hv : v = v' := congrArg Sigma.fst ho
  cases hv
  have hx : x = x' := eq_of_heq (Sigma.ext_iff.mp ho).2
  subst hx
  exact congrArg (fun h => sys.edge h x) (Subsingleton.elim hs hs')

/-- A type of cardinality at most `μ`, with `cf μ = ℵ₀`, is an increasing union of sets of
cardinality below `μ`. -/
theorem infra_75_exhaust {α : Type u} {μ : Cardinal.{u}} (hα : #α ≤ μ)
    (hinf : ℵ₀ ≤ μ) (hcof : Ordinal.cof μ.ord = ℵ₀) :
    ∃ A : ℕ → Set α,
      (∀ n, #(↥(A n)) < μ) ∧ (∀ n, A n ⊆ A (n + 1)) ∧ (∀ x, ∃ n, x ∈ A n) := by
  rcases lt_or_eq_of_le hα with hlt | heq
  · refine ⟨fun _ => Set.univ, ?_, fun _ _ hx => hx, fun x => ⟨0, ⟨⟩⟩⟩
    intro _
    simpa [Cardinal.mk_univ] using hlt
  · obtain ⟨A, hA, hmono, hcov⟩ := exists_countable_set_exhaustion (X := α) heq hinf hcof
    refine ⟨A, ?_, hmono, hcov⟩
    intro n
    simpa using hA n

/-- One schedule stage. The new index is the old one, then the three chunks, then the edge
images. `Sum.inl` four times is the old entry. -/
theorem infra_75_one_stage {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (T : Set Cardinal.{u}) (hT : EligibleSubclass W.eligible T)
    (hforth : ForthStep W T hT) (hback : BackStep W T hT)
    {μ : Cardinal.{u}} (hμT : μ ∈ T) (hinf : ℵ₀ ≤ μ)
    {X Y Y₂ : W.Object μ (hT.1 hμT)}
    (incl : SystemArrow K S (W.asSystem _ X) (W.asSystem _ Y))
    (hincl : W.permitted (X := X) (Y := Y) incl)
    (incl₂ : SystemArrow K S (W.asSystem _ X) (W.asSystem _ Y₂))
    (hincl₂ : W.permitted (X := X) (Y := Y₂) incl₂)
    {bIdx ι κX κY κ₂ : Type u}
    (b : bIdx → Occurrence K S (W.asSystem _ Y))
    (b₂ : bIdx → Occurrence K S (W.asSystem _ Y₂))
    (hb : #bIdx < μ)
    (hAll : AllDominated incl hincl bIdx b)
    (hAll₂ : AllDominated incl₂ hincl₂ bIdx b₂)
    (hGal : SameGaloisType (asTuple incl hincl b) (asTuple incl₂ hincl₂ b₂)
      (Equiv.refl bIdx) (Equiv.refl bIdx))
    (c : ι → Occurrence K S (W.asSystem _ Y))
    (c₂ : ι → Occurrence K S (W.asSystem _ Y₂))
    (hι : #ι < μ)
    (hmatch : SameGaloisType (asTuple incl hincl (seqJoint b c))
      (asTuple incl₂ hincl₂ (seqJoint b₂ c₂)) (Equiv.refl _) (Equiv.refl _))
    (p : κX → Occurrence K S (W.asSystem _ X)) (hκX : #κX < μ)
    (d : κY → Occurrence K S (W.asSystem _ Y)) (hκY : #κY < μ)
    (d₂ : κ₂ → Occurrence K S (W.asSystem _ Y₂)) (hκ₂ : #κ₂ < μ) :
    ∃ (ι' : Type u) (c' : ι' → Occurrence K S (W.asSystem _ Y))
      (c₂' : ι' → Occurrence K S (W.asSystem _ Y₂)),
      #ι' < μ ∧
        SameGaloisType (asTuple incl hincl (seqJoint b c'))
          (asTuple incl₂ hincl₂ (seqJoint b₂ c₂')) (Equiv.refl _) (Equiv.refl _) ∧
        ∃ embed : ι → ι',
          (∀ i, c' (embed i) = c i ∧ c₂' (embed i) = c₂ i) ∧
          (∀ i, ∃ j,
            c' j = ⟨(p i).1, incl.onVertex (p i).1 (p i).2⟩ ∧
            c₂' j = ⟨(p i).1, incl₂.onVertex (p i).1 (p i).2⟩) ∧
          (∀ i, ∃ j, c' j = d i) ∧
          (∀ i, ∃ j, c₂' j = d₂ i) ∧
          ∀ (k : bIdx ⊕ ι) {j : S.Vertex}
            (hs : S.specified (seqJoint b c k).1 j),
            ∃ t,
              c' t = ⟨j, (W.asSystem _ Y).edge hs (seqJoint b c k).2⟩ ∧
              c₂' t = ⟨j, (W.asSystem _ Y₂).edge
                ((sameGalois_vertex incl hincl incl₂ hincl₂ (seqJoint b c) (seqJoint b₂ c₂)
                  hmatch k) ▸ hs)
                (seqJoint b₂ c₂ k).2⟩ := by
  let push : κX → Occurrence K S (W.asSystem _ Y) :=
    fun i => ⟨(p i).1, incl.onVertex (p i).1 (p i).2⟩
  let push₂ : κX → Occurrence K S (W.asSystem _ Y₂) :=
    fun i => ⟨(p i).1, incl₂.onVertex (p i).1 (p i).2⟩
  have hBase :
      #(ι ⊕ κX) < μ ∧
        SameGaloisType
          (asTuple incl hincl (seqJoint b (seqJoint c push)))
          (asTuple incl₂ hincl₂ (seqJoint b₂ (seqJoint c₂ push₂)))
          (Equiv.refl _) (Equiv.refl _) ∧
        ∀ i, seqJoint c push (Sum.inl i) = c i ∧
          seqJoint c₂ push₂ (Sum.inl i) = c₂ i :=
    infra_75_append_base_chunk W hinf incl hincl incl₂ hincl₂ b b₂ c c₂ p hι hκX hmatch
  obtain ⟨eY, hcardY, hgalY, hembedY⟩ :=
    infra_75_append_forth W T hT hforth hμT hinf incl hincl incl₂ hincl₂ b b₂ hb hAll hAll₂
      hGal (seqJoint c push) (seqJoint c₂ push₂) d hBase.1 hκY hBase.2.1
  obtain ⟨e₂, hcardB, hgalB, hembedB⟩ :=
    infra_75_append_back W T hT hback hμT hinf incl hincl incl₂ hincl₂ b b₂ hb hAll hAll₂
      hGal (seqJoint (seqJoint c push) d) (seqJoint (seqJoint c₂ push₂) eY) d₂ hcardY hκ₂ hgalY
  let cB := seqJoint (seqJoint (seqJoint c push) d) e₂
  let cB₂ := seqJoint (seqJoint (seqJoint c₂ push₂) eY) d₂
  let ιB := ((ι ⊕ κX) ⊕ κY) ⊕ κ₂
  have hEdge :=
    infra_75_append_edges W hinf incl hincl incl₂ hincl₂ b b₂ cB cB₂ hb hcardB hgalB
  let κE := Σ k : bIdx ⊕ ιB, {j : S.Vertex // S.specified (seqJoint b cB k).1 j}
  let edgeY : κE → Occurrence K S (W.asSystem _ Y) :=
    fun q => ⟨q.2.val, (W.asSystem _ Y).edge q.2.property (seqJoint b cB q.1).2⟩
  let full₂ := seqJoint b₂ cB₂
  let hvtx :=
    sameGalois_vertex incl hincl incl₂ hincl₂ (seqJoint b cB) full₂ hgalB
  let edgeY₂ : κE → Occurrence K S (W.asSystem _ Y₂) :=
    fun q => ⟨q.2.val,
      (W.asSystem _ Y₂).edge (show S.specified (full₂ q.1).1 q.2.val from hvtx q.1 ▸ q.2.property)
        (full₂ q.1).2⟩
  have hUse :
      #κE < μ ∧ #(ιB ⊕ κE) < μ ∧
        SameGaloisType
          (asTuple incl hincl (seqJoint b (seqJoint cB edgeY)))
          (asTuple incl₂ hincl₂ (seqJoint b₂ (seqJoint cB₂ edgeY₂)))
          (Equiv.refl _) (Equiv.refl _) :=
    hEdge
  refine ⟨ιB ⊕ κE, seqJoint cB edgeY, seqJoint cB₂ edgeY₂, hUse.2.1, hUse.2.2, ?_⟩
  refine ⟨fun i => Sum.inl (Sum.inl (Sum.inl (Sum.inl i))), ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    constructor
    · simp [seqJoint, cB, hembedB]
    · simp [seqJoint, cB₂, hembedB]
  · intro i
    refine ⟨Sum.inl (Sum.inl (Sum.inl (Sum.inr i))), ?_⟩
    constructor
    · simp [seqJoint, cB, push]
    · simp [seqJoint, cB₂, push₂]
  · intro i
    refine ⟨Sum.inl (Sum.inl (Sum.inr i)), ?_⟩
    simp [seqJoint, cB]
  · intro i
    refine ⟨Sum.inl (Sum.inr i), ?_⟩
    simp [seqJoint, cB₂]
  · intro k j hs
    let hv :=
      sameGalois_vertex incl hincl incl₂ hincl₂ (seqJoint b c) (seqJoint b₂ c₂) hmatch k
    let kB : bIdx ⊕ ιB :=
      match k with
      | Sum.inl i => Sum.inl i
      | Sum.inr i => Sum.inr (Sum.inl (Sum.inl (Sum.inl i)))
    have hocc : seqJoint b cB kB = seqJoint b c k := by
      cases k with
      | inl i => rfl
      | inr i =>
        have hstep : cB (Sum.inl (Sum.inl (Sum.inl i))) = c i := by
          unfold cB
          rw [(hembedB (Sum.inl (Sum.inl i))).1]
          rw [(hembedY (Sum.inl i)).1]
          exact (hBase.2.2 i).1
        simpa [seqJoint, kB] using hstep
    have hocc₂ : seqJoint b₂ cB₂ kB = seqJoint b₂ c₂ k := by
      cases k with
      | inl i => rfl
      | inr i =>
        have hstep : cB₂ (Sum.inl (Sum.inl (Sum.inl i))) = c₂ i := by
          unfold cB₂
          rw [(hembedB (Sum.inl (Sum.inl i))).2]
          rw [(hembedY (Sum.inl i)).2]
          exact (hBase.2.2 i).2
        simpa [seqJoint, kB] using hstep
    let hs' : S.specified (seqJoint b cB kB).1 j :=
      (congrArg Sigma.fst hocc).symm ▸ hs
    refine ⟨Sum.inr ⟨kB, ⟨j, hs'⟩⟩, ?_, ?_⟩
    · have hY :=
        occurrence_edge_eq (sys := W.asSystem _ Y) hocc.symm hs hs'
      simp only [seqJoint]
      unfold edgeY
      exact congrArg
        (fun z : ((W.asSystem _ Y).obj j).carrier =>
          (⟨j, z⟩ : Occurrence K S (W.asSystem _ Y))) hY.symm
    · have hs₂ : S.specified (seqJoint b₂ c₂ k).1 j := hv ▸ hs
      have hs₂' : S.specified (seqJoint b₂ cB₂ kB).1 j :=
        (congrArg Sigma.fst hocc₂).symm ▸ hs₂
      have hY₂ :=
        occurrence_edge_eq (sys := W.asSystem _ Y₂) hocc₂.symm hs₂ hs₂'
      have hspec : (hvtx kB ▸ hs') = hs₂' := Subsingleton.elim _ _
      simp only [seqJoint]
      unfold edgeY₂
      rw [hspec]
      exact congrArg
        (fun z : ((W.asSystem _ Y₂).obj j).carrier =>
          (⟨j, z⟩ : Occurrence K S (W.asSystem _ Y₂))) hY₂.symm

end
end AEC
