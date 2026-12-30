/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section6.General615
public import LeanPool.AbstractElementaryCategoricity.Section5.Results

/-!
# The instance `G = F` of Proposition 6.15's presentation data (Corollary 6.16)

For `G = F` the orders at which `G(J)` is an object are the padded orders (Lemma 5.4, aec.tex 2152:
"Consequently F (I) is an object whenever I has eligible cardinality µ and contains a well-ordered
subset of
cardinality µ. We call such an order padded. Order embeddings between padded orders induce arrows,
also
between different eligible levels. If the diagram conditions of the package hold, diagrams on
bounded term
lists in padded orders are natural as well."). The strips are built from padded orders, as aec.tex
3345
does ("We may take J, Z, and a further order W, to be padded dense orders. Padding means that the
order has a
well-ordered subset of its own cardinality. In addition, W has many disjoint convex substrips, each
of the
level size."), so every `S ∪ V` used at aec.tex 4828 is padded.
-/

universe u

open Cardinal FirstOrder

namespace AEC.General

variable {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}

@[expose] public section

/-- Padding transfers along an order embedding into an order of the same cardinality (Lemma 5.4:
"Their images are well-ordered; if necessary, enlarge each image by a padding subset in the
target"). This
is the `adm_mono` field of the presentation data for `G = F`. -/
theorem isPadded_of_embedding {I J : Type u} [LinearOrder I] [LinearOrder J] (hI : IsPadded I)
    (f : I ↪o J) (h : #J = #I) : IsPadded J := by
  obtain ⟨s, hs, hwf⟩ := hI.padded
  refine ⟨⟨f '' s, ?_, ?_⟩⟩
  · rw [Cardinal.mk_image_eq f.injective, hs, h]
  · let g : ↥(f '' s) → ↥s := fun x =>
      ⟨Classical.choose x.property, (Classical.choose_spec x.property).1⟩
    have hg : ∀ x : ↥(f '' s), f (g x) = x := fun x => (Classical.choose_spec x.property).2
    have hrel : RelEmbedding ((· < ·) : ↥(f '' s) → ↥(f '' s) → Prop) ((· < ·) : ↥s → ↥s → Prop) :=
      { toFun := g
        inj' := fun x y hxy => Subtype.ext (by rw [← hg x, ← hg y, hxy])
        map_rel_iff' := fun {x y} => by
          change (g x : I) < (g y : I) ↔ (x : J) < (y : J)
          rw [← f.lt_iff_lt, hg x, hg y] }
    exact hrel.wellFounded hwf


end

section DirectedUnions

variable {W : WorkingScheme K S} {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible}
  {I : Type u} [Preorder I]

private abbrev UnionArr {ν : Cardinal.{u}} {hν : ν ∈ W.eligible}
    (X : W.Object μ hμ) (Y : W.Object ν hν) :=
  SystemArrow K S (W.asSystem hμ X) (W.asSystem hν Y)

private abbrev UnionElt (X : W.Object μ hμ) (v : S.Vertex) :=
  ((W.asSystem hμ X).obj v).carrier

local infixr:80 " ≫ₛ " => SystemArrow.comp

private structure UnionDiagram (W : WorkingScheme K S) {μ : Cardinal.{u}} (hμ : μ ∈ W.eligible)
    (I : Type u) [Preorder I] where
  obj : I → W.Object μ hμ
  map : ∀ {i j : I}, i ≤ j → UnionArr (obj i) (obj j)
  perm : ∀ {i j : I} (h : i ≤ j), W.permitted _ _ (map h)
  id_map : ∀ i, map (le_refl i) = SystemArrow.refl _
  comp_map : ∀ {i j k : I} (h : i ≤ j) (h' : j ≤ k), map h ≫ₛ map h' = map (h.trans h')

variable (D : UnionDiagram W hμ I)

/-- A union of the subdiagram on `s`, including its factorization property at larger levels. -/
private structure PartUnion (s : Set I) where
  obj : W.Object μ hμ
  incl : ∀ i ∈ s, UnionArr (D.obj i) obj
  perm : ∀ i hi, W.permitted _ _ (incl i hi)
  comm : ∀ {i j} (hi : i ∈ s) (hj : j ∈ s) (h : i ≤ j), D.map h ≫ₛ incl j hj = incl i hi
  joint : ∀ v (x : UnionElt obj v), ∃ i hi y, (incl i hi).onVertex v y = x
  factor : ∀ {ν : Cardinal.{u}} (hν : ν ∈ W.eligible) (Z : W.Object ν hν)
    (f : ∀ i ∈ s, UnionArr (D.obj i) Z), (∀ i hi, W.permitted _ _ (f i hi)) →
    (∀ {i j} (hi : i ∈ s) (hj : j ∈ s) (h : i ≤ j), D.map h ≫ₛ f j hj = f i hi) →
    μ ≤ ν → ∃ g : UnionArr obj Z, W.permitted _ _ g ∧ ∀ i hi, incl i hi ≫ₛ g = f i hi

private theorem PartUnion.hom_ext {s : Set I} (B : PartUnion D s)
    {ν : Cardinal.{u}} {hν : ν ∈ W.eligible} {Z : W.Object ν hν} {f g : UnionArr B.obj Z}
    (h : ∀ i hi, B.incl i hi ≫ₛ f = B.incl i hi ≫ₛ g) : f = g := by
  apply SystemArrow.ext
  intro v
  ext x
  obtain ⟨i, hi, y, rfl⟩ := B.joint v x
  exact congrArg (fun a => a.onVertex v y) (h i hi)

/-- Small ambient sets into which the vertex diagrams embed compatibly. These continue to
bound every directed subdiagram, even if its indices miss the chosen global representatives. -/
private structure UnionTags where
  carrier : S.Vertex → Type u
  small : ∀ v, #(carrier v) ≤ μ
  tag : ∀ i v, UnionElt (D.obj i) v ↪ carrier v
  comm : ∀ {i j} (h : i ≤ j) v x, tag j v ((D.map h).onVertex v x) = tag i v x

private def UnionCover : Prop :=
  ∀ v, ∃ A : Set (Σ i, UnionElt (D.obj i) v), #A ≤ μ ∧
    ∀ i x, ∃ p ∈ A, ∃ (k : I) (hik : i ≤ k) (hpk : p.1 ≤ k),
      (D.map hik).onVertex v x = (D.map hpk).onVertex v p.2

private def UnionDiagram.vertex [Nonempty I] [IsDirectedOrder I] (v : S.Vertex) :
    DirectedSystem K.τ where
  ι := I
  nonempty := inferInstance
  rel := (· ≤ ·)
  refl := le_refl
  trans := le_trans
  directed := exists_ge_ge
  obj i := (W.asSystem hμ (D.obj i)).obj v
  map h := (D.map h).onVertex v
  map_refl i := by rw [D.id_map]; rfl
  map_trans h h' := by rw [← D.comp_map h h']; rfl

private theorem unionTags_of_cover [Nonempty I] [IsDirectedOrder I] (hc : UnionCover D) :
    Nonempty (UnionTags D) := by
  let L (v : S.Vertex) := algebraicLimit (D.vertex v)
  refine ⟨⟨fun v => (L v).obj.carrier, ?_, fun i v => ((L v).canon i).toEmbedding, ?_⟩⟩
  · intro v
    obtain ⟨A, hA, ha⟩ := hc v
    refine (mk_le_of_surjective (f := fun p : A => (L v).canon p.val.1 p.val.2) ?_).trans hA
    intro x
    obtain ⟨i, y, rfl⟩ := (L v).joint x
    obtain ⟨p, hp, k, hik, hpk, heq⟩ := ha i y
    refine ⟨⟨p, hp⟩, ?_⟩
    exact (directLimitHg _ (L v) _ _ hpk p.2).symm.trans
      ((congrArg ((L v).canon k) heq.symm).trans (directLimitHg _ (L v) _ _ hik y))
  · intro i j h v x
    exact directLimitHg _ (L v) _ _ h x

private theorem UnionTags.cover [IsDirectedOrder I] (T : UnionTags D) : UnionCover D := by
  classical
  intro v
  let f (p : Σ i, UnionElt (D.obj i) v) := T.tag p.1 v p.2
  let rep (x : Set.range f) := Classical.choose x.property
  have hr (x : Set.range f) : f (rep x) = x := Classical.choose_spec x.property
  refine ⟨Set.range rep, mk_range_le.trans ((mk_set_le _).trans (T.small v)), fun i x => ?_⟩
  let z : Set.range f := ⟨f ⟨i, x⟩, ⟨⟨i, x⟩, rfl⟩⟩
  obtain ⟨k, hi, hp⟩ := exists_ge_ge i (rep z).1
  refine ⟨rep z, ⟨z, rfl⟩, k, hi, hp, (T.tag k v).injective ?_⟩
  rw [T.comm, T.comm]
  exact (hr z).symm

private theorem PartUnion.tag (T : UnionTags D) {s : Set I} (B : PartUnion D s)
    (hd : DirectedOn (· ≤ ·) s) (v : S.Vertex) :
    ∃ t : UnionElt B.obj v ↪ T.carrier v, ∀ i hi x,
      t ((B.incl i hi).onVertex v x) = T.tag i v x := by
  classical
  have eq_iff {i j} (hi : i ∈ s) (hj : j ∈ s) (x : UnionElt (D.obj i) v)
      (y : UnionElt (D.obj j) v) :
      (B.incl i hi).onVertex v x = (B.incl j hj).onVertex v y ↔ T.tag i v x = T.tag j v y := by
    obtain ⟨k, hk, hik, hjk⟩ := hd i hi j hj
    have h₁ := congrArg (fun a => a.onVertex v x) (B.comm hi hk hik)
    have h₂ := congrArg (fun a => a.onVertex v y) (B.comm hj hk hjk)
    rw [← h₁, ← h₂, ← T.comm hik, ← T.comm hjk]
    exact ((B.incl k hk).onVertex v).injective.eq_iff.trans (T.tag k v).injective.eq_iff.symm
  choose i hi y hy using B.joint v
  let t (x : UnionElt B.obj v) := T.tag (i x) v (y x)
  refine ⟨⟨t, fun {a b} h => (hy a).symm.trans (((eq_iff (hi a) (hi b) _ _).2 h).trans (hy b))⟩,
    fun j hj x => (eq_iff _ _ _ _).1 (hy _)⟩

/-- Glue unions of nested directed subfamilies. The maps between stages are the unique
factorizations of their inclusions, and the same uniqueness glues maps into any ambient object. -/
private theorem union_of_nested (hW : HasChainUnions W) (T : UnionTags D)
    {s : Set I} {C : Type u} [LinearOrder C] [Nonempty C] (t : C → Set I)
    (hm : Monotone t) (hsub : ∀ c, t c ⊆ s) (hcov : ∀ i ∈ s, ∃ c, i ∈ t c)
    (hd : ∀ c, DirectedOn (· ≤ ·) (t c)) (B : ∀ c, PartUnion D (t c)) :
    Nonempty (PartUnion D s) := by
  classical
  have steps (a b : C) (h : a ≤ b) := (B a).factor hμ (B b).obj
    (fun i hi => (B b).incl i (hm h hi)) (fun i hi => (B b).perm i (hm h hi))
    (fun hi hj hij => (B b).comm (hm h hi) (hm h hj) hij) le_rfl
  choose step hperm hstep using steps
  let F : UnionDiagram W hμ C :=
    { obj := fun c => (B c).obj
      map := fun {a b} h => step a b h
      perm := fun {a b} h => hperm a b h
      id_map := fun a => PartUnion.hom_ext D (B a) (fun i hi => by
        rw [hstep]; rfl)
      comp_map := fun {a b c} hab hbc => PartUnion.hom_ext D (B a) (fun i hi => by
        rw [← SystemArrow.comp_assoc, hstep, hstep, hstep]) }
  choose tag htag using fun c v => (B c).tag D T (hd c) v
  let FT : UnionTags F :=
    { carrier := T.carrier
      small := T.small
      tag := tag
      comm := fun {a b} h v x => by
        obtain ⟨i, hi, y, rfl⟩ := (B a).joint v x
        change tag b v (((B a).incl i hi ≫ₛ step a b h).onVertex v y) = _
        rw [hstep, htag, htag] }
  obtain ⟨U, into, hp, hc, hj, hf⟩ := hW.union hμ C F.obj (fun _ _ h => F.map h)
    (fun _ _ h => F.perm h) F.id_map (fun _ _ _ h h' => F.comp_map h h') (FT.cover F)
  have later {a b} (h : a ≤ b) {i} (hi : i ∈ t a) :
      (B a).incl i hi ≫ₛ into a = (B b).incl i (hm h hi) ≫ₛ into b := by
    rw [← hc a b h, ← SystemArrow.comp_assoc]
    exact congrArg (· ≫ₛ into b) (hstep a b h i hi)
  choose stage mem using hcov
  let incl (i : I) (hi : i ∈ s) := (B (stage i hi)).incl i (mem i hi) ≫ₛ into (stage i hi)
  have through {a i} (hi : i ∈ t a) : incl i (hsub a hi) = (B a).incl i hi ≫ₛ into a :=
    (later (le_max_left (stage i _) a) (mem i _)).trans ((later (le_max_right _ a) hi).symm)
  refine ⟨⟨U, incl, fun i hi => W.comp _ _ ((B _).perm _ _) (hp _), ?_, ?_, ?_⟩⟩
  · intro i j hi hj hij
    let c := max (stage i hi) (stage j hj)
    have hi' : i ∈ t c := hm (le_max_left _ _) (mem i hi)
    have hj' : j ∈ t c := hm (le_max_right _ _) (mem j hj)
    rw [through hi', through hj', ← SystemArrow.comp_assoc, (B c).comm hi' hj' hij]
  · intro v x
    obtain ⟨c, y, rfl⟩ := hj v x
    obtain ⟨i, hi, z, rfl⟩ := (B c).joint v y
    exact ⟨i, hsub c hi, z, congrArg (fun a => a.onVertex v z) (through hi)⟩
  · intro ν hν Z f fp fc hμν
    have lifts (c : C) := (B c).factor hν Z (fun i hi => f i (hsub c hi))
      (fun i hi => fp i (hsub c hi)) (fun hi hj h => fc (hsub c hi) (hsub c hj) h) hμν
    choose g gp hg using lifts
    obtain ⟨q, hq, eq⟩ := hf hν Z g gp (fun a b h => PartUnion.hom_ext D (B a) (fun i hi => by
      change (B a).incl i hi ≫ₛ step a b h ≫ₛ g b = _
      rw [← SystemArrow.comp_assoc, hstep, hg, hg])) hμν
    refine ⟨q, hq, fun i hi => ?_⟩
    dsimp only [incl]
    rw [SystemArrow.comp_assoc, eq, hg]

/-- A subdiagram with a greatest member already has its union. -/
private theorem union_of_top {s : Set I} (m : I) (hm : m ∈ s) (ht : ∀ i ∈ s, i ≤ m) :
    Nonempty (PartUnion D s) := by
  refine ⟨⟨D.obj m, fun i hi => D.map (ht i hi), fun i hi => D.perm (ht i hi),
    fun _ hj h => D.comp_map h (ht _ hj), ?_, ?_⟩⟩
  · intro v x
    exact ⟨m, hm, x, by rw [D.id_map]; rfl⟩
  · intro ν hν Z f hp hc _
    exact ⟨f m hm, hp m hm, fun i hi => hc hi hm (ht i hi)⟩

private theorem union_of_countable (hW : HasChainUnions W) (T : UnionTags D)
    {s : Set I} (hn : s.Nonempty) (hd : DirectedOn (· ≤ ·) s) (hs : #s ≤ ℵ₀) :
    Nonempty (PartUnion D s) := by
  classical
  have := hn.to_subtype
  have := hd.isDirectedOrder
  by_cases hfin : #s < ℵ₀
  · have := mk_lt_aleph0_iff.mp hfin
    obtain ⟨m, hm⟩ := (Set.finite_univ (α := s)).exists_le
    exact union_of_top D m.val m.property (fun i hi => hm ⟨i, hi⟩ trivial)
  have := mk_le_aleph0_iff.mp hs
  obtain ⟨e, he⟩ := exists_surjective_nat s
  choose up hl hr using fun i j : s => exists_ge_ge i j
  let j : ℕ → s := Nat.rec (e 0) (fun n prev => up prev (e (n + 1)))
  have hj : Monotone j := monotone_nat_of_le_succ (fun n => hl (j n) (e (n + 1)))
  have hej (n : ℕ) : e n ≤ j n := by
    cases n with
    | zero => exact le_rfl
    | succ n => exact hr _ _
  let t (n : ULift.{u} ℕ) : Set I := s ∩ Set.Iic (j n.down).val
  have top (n : ULift.{u} ℕ) : (j n.down).val ∈ t n := ⟨(j n.down).property, le_rfl⟩
  apply union_of_nested D hW T t (fun a b h _ hi => ⟨hi.1, hi.2.trans (hj h)⟩)
    (fun _ _ hi => hi.1) _ (fun n _ hi _ hk => ⟨_, top n, hi.2, hk.2⟩)
    (fun n => Classical.choice (union_of_top D _ (top n) (fun _ hi => hi.2)))
  intro i hi
  obtain ⟨n, hn⟩ := he ⟨i, hi⟩
  exact ⟨⟨n⟩, hi, show (⟨i, hi⟩ : s) ≤ j n from hn ▸ hej n⟩

omit [Preorder I] in
/-- Close small seeds under the chosen binary upper bound. Each stage costs at most
`max #seed ℵ₀`, also when the cardinal of the full index set is singular. -/
private theorem directed_hulls (up : I → I → I) :
    ∃ hull : Set I → Set I, Monotone hull ∧ (∀ s, s ⊆ hull s) ∧
      (∀ s, ∀ i ∈ hull s, ∀ j ∈ hull s, up i j ∈ hull s) ∧
      (∀ {s t}, s ⊆ t → (∀ i ∈ t, ∀ j ∈ t, up i j ∈ t) → hull s ⊆ t) ∧
      ∀ s, #(hull s) ≤ max (#s) ℵ₀ := by
  let step (s : Set I) := s ∪ Set.image2 up s s
  have hm : Monotone step := fun _ _ h => Set.union_subset_union h (Set.image2_subset h h)
  let st (s : Set I) (n : ℕ) := step^[n] s
  have hs (s : Set I) : Monotone (st s) :=
    monotone_nat_of_le_succ fun n => by
      change step^[n] s ⊆ step^[n + 1] s
      rw [Function.iterate_succ_apply']; exact Set.subset_union_left
  let hull (s : Set I) := ⋃ n : ULift.{u} ℕ, st s n.down
  refine ⟨hull, fun _ _ h => Set.iUnion_mono (fun n => hm.iterate n.down h),
    fun s => Set.subset_iUnion (fun n : ULift.{u} ℕ => st s n.down) ⟨0⟩, ?_, ?_, ?_⟩
  · intro s i hi j hj
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hi
    obtain ⟨m, hm'⟩ := Set.mem_iUnion.mp hj
    refine Set.mem_iUnion.mpr ⟨⟨max n.down m.down + 1⟩, ?_⟩
    change up i j ∈ step^[(max n.down m.down).succ] s
    rw [Function.iterate_succ_apply']
    exact Or.inr (Set.mem_image2_of_mem (hs s (le_max_left _ _) hn) (hs s (le_max_right _ _) hm'))
  · intro s t hst ht
    apply Set.iUnion_subset
    intro n
    exact (hm.iterate n.down hst).trans (show step^[n.down] t ⊆ t by
      induction n.down with
      | zero => exact Set.Subset.rfl
      | succ k ih =>
        rw [Function.iterate_succ_apply']
        exact (hm ih).trans (Set.union_subset Set.Subset.rfl (Set.image2_subset_iff.mpr ht)))
  · intro s
    let b := max (#s) ℵ₀
    have hb : ℵ₀ ≤ b := le_max_right _ _
    have hst (n : ℕ) : #(st s n) ≤ b := by
      induction n with
      | zero => exact le_max_left _ _
      | succ n ih =>
        change #(step^[n + 1] s) ≤ b
        rw [Function.iterate_succ_apply']
        exact (mk_union_le _ _).trans ((add_le_add ih
          (mk_image2_le.trans ((mul_le_mul' ih ih).trans_eq (mul_eq_self hb)))).trans_eq
            (add_eq_self hb))
    have hω : #(ULift.{u} ℕ) ≤ b := by simpa using hb
    exact (mk_iUnion_le (fun n : ULift.{u} ℕ => st s n.down)).trans
      ((mul_le_mul' hω (ciSup_le' (fun n : ULift.{u} ℕ => hst n.down))).trans_eq (mul_eq_self hb))

private theorem union_by_cardinal [Nonempty I] [IsDirectedOrder I] (hW : HasChainUnions W)
    (T : UnionTags D) : Nonempty (PartUnion D Set.univ) := by
  classical
  choose up hl hr using fun i j : I => exists_ge_ge i j
  obtain ⟨hull, hm, hseed, hclosed, hleast, hsmall⟩ := directed_hulls up
  have aux (κ : Cardinal.{u}) : ∀ s : Set I, #s = κ → s.Nonempty →
      (∀ i ∈ s, ∀ j ∈ s, up i j ∈ s) → Nonempty (PartUnion D s) := by
    induction κ using WellFoundedLT.induction with
    | ind κ ih =>
      intro s hκ hne hs
      have dir {p : Set I} (hp : ∀ i ∈ p, ∀ j ∈ p, up i j ∈ p) : DirectedOn (· ≤ ·) p :=
        fun i hi j hj => ⟨up i j, hp _ hi _ hj, hl _ _, hr _ _⟩
      by_cases hc : κ ≤ ℵ₀
      · exact union_of_countable D hW T hne (dir hs) (hκ.le.trans hc)
      have hbig := lt_of_not_ge hc
      let C := κ.ord.ToType
      obtain ⟨e⟩ := Cardinal.eq.mp ((mk_ord_toType κ).trans hκ.symm)
      have : Nonempty C := e.nonempty_congr.mpr hne.to_subtype
      let seed (c : C) : Set I := (fun z => (e z).val) '' Set.Iic c
      let t (c : C) := hull (seed c)
      have hmem (c : C) : (e c).val ∈ t c :=
        hseed _ (Set.mem_image_of_mem _ (Set.mem_Iic.mpr (le_refl c)))
      have hcard (c : C) : #(t c) < κ := by
        have hi := mk_Iio_lt c (by rw [mk_ord_toType, Ordinal.type_toType])
        rw [mk_ord_toType] at hi
        have hic : #(Set.Iic c) < κ := by
          rw [← Set.insert_Iio]
          exact mk_insert_le.trans_lt (addOne_lt_of_infinite hbig.le hi)
        exact (hsmall _).trans_lt (max_lt (mk_image_le.trans_lt hic) hbig)
      apply union_of_nested D hW T t (fun _ _ h => hm (Set.image_mono (Set.Iic_subset_Iic.mpr h)))
        (fun c => hleast (fun _ ⟨x, _, hx⟩ => hx ▸ (e x).property) hs) _
        (fun c => dir (hclosed (seed c))) (fun c => Classical.choice
          (ih _ (hcard c) (t c) rfl ⟨_, hmem c⟩ (hclosed _)))
      intro i hi
      obtain ⟨c, hc'⟩ := e.surjective ⟨i, hi⟩
      exact ⟨c, (show (e c).val = i from congrArg Subtype.val hc') ▸ hmem c⟩
  exact aux _ Set.univ rfl Set.univ_nonempty (fun _ _ _ _ => trivial)

end DirectedUnions

@[expose] public section

/-- **Directed unions (`general_54_directed_union`).** Lemma 5.4 (aec.tex 2150): "Every nonempty
  directed family of
inclusion subobjects at that level, whose union has total cardinality µ, has an object as its
union, with arrow
inclusions and the common-upper-bound conclusion, including into an eligible larger level." Proof
(2154): induction
on the cardinality of the index set; finite and countable families reduce to a member or a cofinal
sequence;
uncountable `τ`: a continuous increasing union of directed subfamilies of size `< τ`, a chain of
arrows by the
common-upper-bound part, and the chain clause of Definition 5.2(1). -/
theorem general_54_directed_union (W : WorkingScheme K S) (hW : IsWorkingPackage W)
    {μ : Cardinal.{u}}
    (hμ : μ ∈ W.eligible) (index : Type u) [Preorder index] [IsDirected index (· ≤ ·)]
      [Nonempty index]
    (obj : index → W.Object μ hμ)
    (le : ∀ i j : index, i ≤ j → SystemArrow K S (W.asSystem hμ (obj i)) (W.asSystem hμ (obj j)))
    (le_arrow : ∀ i j h, W.permitted (X := obj i) (Y := obj j) (le i j h))
    (hid : ∀ i, le i i le_rfl = SystemArrow.refl _)
    (hcomp : ∀ i j k (hij : i ≤ j) (hjk : j ≤ k),
      SystemArrow.comp (le i j hij) (le j k hjk) = le i k (hij.trans hjk))
    (hcov : ∀ v, ∃ A : Set (Σ i, ((W.asSystem hμ (obj i)).obj v).carrier), #A ≤ μ ∧
      ∀ i (x : ((W.asSystem hμ (obj i)).obj v).carrier), ∃ p, p ∈ A ∧ ∃ (k : index) (hik : i ≤ k)
        (hpk : p.1 ≤ k), (le i k hik).onVertex v x = (le p.1 k hpk).onVertex v p.2) :
    ∃ U : W.Object μ hμ,
      ∃ incl : (i : index) → SystemArrow K S (W.asSystem hμ (obj i)) (W.asSystem hμ U),
        (∀ i, W.permitted (X := obj i) (Y := U) (incl i)) ∧
        (∀ i j (h : i ≤ j), SystemArrow.comp (le i j h) (incl j) = incl i) ∧
        (∀ v (x : ((W.asSystem hμ U).obj v).carrier), ∃ i y, (incl i).onVertex v y = x) ∧
        ∀ {ν : Cardinal.{u}} (hν : ν ∈ W.eligible) (Z : W.Object ν hν)
          (toZ : (i : index) → SystemArrow K S (W.asSystem hμ (obj i)) (W.asSystem hν Z)),
          (∀ i, W.permitted (X := obj i) (Y := Z) (toZ i)) →
          (∀ i j (h : i ≤ j), SystemArrow.comp (le i j h) (toZ j) = toZ i) →
          μ ≤ ν →
          ∃ toU : SystemArrow K S (W.asSystem hμ U) (W.asSystem hν Z),
            W.permitted (X := U) (Y := Z) toU ∧ ∀ i, SystemArrow.comp (incl i) toU = toZ i := by
  let D : UnionDiagram W hμ index := ⟨obj, fun {i j} h => le i j h,
    fun {i j} h => le_arrow i j h, hid, fun {i j k} h h' => hcomp i j k h h'⟩
  obtain ⟨T⟩ := unionTags_of_cover D hcov
  obtain ⟨B⟩ := union_by_cardinal D hW.1 T
  refine ⟨B.obj, fun i => B.incl i trivial, fun i => B.perm i trivial,
    fun i j h => B.comm trivial trivial h, ?_, ?_⟩
  · intro v x
    obtain ⟨i, _, y, hy⟩ := B.joint v x
    exact ⟨i, y, hy⟩
  · intro ν hν Z f hp hc hμν
    obtain ⟨g, hg, hf⟩ := B.factor hν Z (fun i _ => f i) (fun i _ => hp i)
      (fun {i j} _ _ h => hc i j h) hμν
    exact ⟨g, hg, fun i => hf i trivial⟩

/-- **Well-ordered subsets of a padded order (`general_54_wellOrdered_directed`).** Lemma 5.4
  (aec.tex 2160): "Fix a
well-ordered subset J₀ ⊆ I of size µ. Let J consist of all well-ordered subsets of I of size µ. A
union of two
well-ordered subsets is well-ordered ... Thus J is directed under inclusion. Every finite subset of
I is contained
in a member, namely its union with J₀." -/
theorem general_54_wellOrdered_directed {I : Type u} [LinearOrder I] [IsPadded I] (F0 : Set I)
    (hF0 : F0.Finite)
    (J₁ J₂ : Set I) (h₁ : #J₁ = #I ∧ WellFounded ((· < ·) : J₁ → J₁ → Prop))
    (h₂ : #J₂ = #I ∧ WellFounded ((· < ·) : J₂ → J₂ → Prop)) :
    (∃ J : Set I, #J = #I ∧ WellFounded ((· < ·) : J → J → Prop) ∧ F0 ⊆ J) ∧
    (#↥(J₁ ∪ J₂) = #I ∧ WellFounded ((· < ·) : ↥(J₁ ∪ J₂) → ↥(J₁ ∪ J₂) → Prop)) := by
  refine ⟨?_, le_antisymm (mk_set_le _) (h₁.1 ▸ mk_le_mk_of_subset Set.subset_union_left),
    wellFounded_union_subtype h₁.2 h₂.2⟩
  obtain ⟨J₀, hc, hwf⟩ := IsPadded.padded (I := I)
  refine ⟨J₀ ∪ F0, le_antisymm (mk_set_le _) (hc ▸ mk_le_mk_of_subset Set.subset_union_left),
    wellFounded_union_subtype hwf (subtype_wf_of_isWF hF0.isWF), Set.subset_union_right⟩

/-- The presentation of a padded order `I` of eligible size `µ` (Lemma 5.4): an object `X`
  identified with
`F(I)` (`e`, compatible with the specified maps), receiving the presentations `P.pres J` of the
well-ordered
subsets `J ⊆ I` of size `µ` by permitted arrows that are substitution along `J ⊆ I` (`sub`), with
the
common-upper-bound property (`factor`): coherent permitted arrows from all `P.pres J` into an
object at an
eligible level `ν ≥ µ` factor through `X` by a permitted arrow. -/
structure PaddedPresentation {W : WorkingScheme K S} (P : TermPresentationData W) {μ : Cardinal.{u}}
    (hμ : μ ∈ W.eligible) (I : Type u) [LinearOrder I] [Nonempty I] (hI : #I = μ) where
  /-- The scheme object realized by the padded order. -/
  X : W.Object μ hμ
  /-- The isomorphism at each vertex from the template model to the realized system. -/
  e : ∀ v, ((W.template.present I).obj v).carrier ≃[K.τ] ((W.asSystem hμ X).obj v).carrier
  e_edge : ∀ {i j : S.Vertex} (h : S.specified i j) (x : ((W.template.present I).obj i).carrier),
    (W.asSystem hμ X).edge h (e i x) = e j ((W.template.present I).edge h x)
  /-- The subpresentation on a well-founded subset of the padded order of the required size. -/
  sub : ∀ (J : Set I) [WellFoundedLT ↥J] [Nonempty ↥J] (hJ : #J = μ),
    SystemArrow K S (W.asSystem hμ (P.pres hμ ↥J hJ)) (W.asSystem hμ X)
  sub_permitted : ∀ (J : Set I) [WellFoundedLT ↥J] [Nonempty ↥J] (hJ : #J = μ),
    W.permitted (X := P.pres hμ ↥J hJ) (Y := X) (sub J hJ)
  sub_e : ∀ (J : Set I) [WellFoundedLT ↥J] [Nonempty ↥J] (hJ : #J = μ) v x,
    (sub J hJ).onVertex v (P.e hμ ↥J hJ v x) =
      e v ((W.template.onOrder (OrderEmbedding.subtype (· ∈ J))).onVertex v x)
  factor : ∀ {ν : Cardinal.{u}} (hν : ν ∈ W.eligible) (Z : W.Object ν hν)
    (toZ : ∀ (J : Set I) [WellFoundedLT ↥J] [Nonempty ↥J] (hJ : #J = μ),
      SystemArrow K S (W.asSystem hμ (P.pres hμ ↥J hJ)) (W.asSystem hν Z)),
    (∀ (J : Set I) [WellFoundedLT ↥J] [Nonempty ↥J] (hJ : #J = μ),
      W.permitted (X := P.pres hμ ↥J hJ) (Y := Z) (toZ J hJ)) →
    (∀ (J J' : Set I) [WellFoundedLT ↥J] [Nonempty ↥J] [WellFoundedLT ↥J'] [Nonempty ↥J']
      (hJ : #J = μ)
      (hJ' : #J' = μ) (h : J ⊆ J') v x,
      (toZ J hJ).onVertex v (P.e hμ ↥J hJ v x) =
        (toZ J' hJ').onVertex v (P.e hμ ↥J' hJ' v
          ((W.template.onOrder (setInclusionOrderEmbed h)).onVertex v x))) →
    μ ≤ ν →
    ∃ toU : SystemArrow K S (W.asSystem hμ X) (W.asSystem hν Z),
      W.permitted (X := X) (Y := Z) toU ∧
      ∀ (J : Set I) [WellFoundedLT ↥J] [Nonempty ↥J] (hJ : #J = μ),
        SystemArrow.comp (sub J hJ) toU = toZ J hJ

section PaddedPieces

/-- A well-founded suborder of full cardinality. -/
abbrev WellFoundedPiece (I : Type u) [LinearOrder I] :=
  {J : Set I // #J = #I ∧ WellFoundedLT ↥J}

variable {I : Type u} [LinearOrder I]

local instance (J : WellFoundedPiece I) : WellFoundedLT ↥J.val := J.property.2

local instance [Nonempty I] (J : WellFoundedPiece I) : Nonempty ↥J.val :=
  mk_ne_zero_iff.mp (by rw [J.property.1]; exact mk_ne_zero I)

private theorem piece_contains [IsPadded I] (s : Finset I) :
    ∃ J : WellFoundedPiece I, (s : Set I) ⊆ J.val := by
  obtain ⟨J, hc, hw⟩ := IsPadded.padded (I := I)
  obtain ⟨T, ht, hw', hs⟩ :=
    (general_54_wellOrdered_directed s s.finite_toSet J J ⟨hc, hw⟩ ⟨hc, hw⟩).1
  exact ⟨⟨T, ht, hw'⟩, hs⟩

local instance [IsPadded I] : Nonempty (WellFoundedPiece I) :=
  ⟨(piece_contains (∅ : Finset I)).choose⟩

local instance [IsPadded I] : IsDirectedOrder (WellFoundedPiece I) where
  directed J J' := by
    obtain ⟨hc, hw⟩ := (general_54_wellOrdered_directed ∅ Set.finite_empty J.val J'.val
      ⟨J.property.1, J.property.2⟩ ⟨J'.property.1, J'.property.2⟩).2
    exact ⟨⟨_, hc, hw⟩, Set.subset_union_left, Set.subset_union_right⟩

/-- It suffices to take one full-sized piece for each finite support. Its charts jointly
cover the template, even though the family of *all* full-sized pieces may be much larger. -/
private theorem piece_cover [Nonempty I] {W : WorkingScheme K S} (P : TermPresentationData W)
    (piece : Finset I → WellFoundedPiece I) (hs : ∀ s : Finset I, (s : Set I) ⊆ (piece s).val)
    (v : S.Vertex)
    (x : ((W.template.present I).obj v).carrier) :
    ∃ s y, (W.template.onOrder (OrderEmbedding.subtype (· ∈ (piece s).val))).onVertex v y = x := by
  classical
  obtain ⟨t, rfl⟩ := P.fs.realize_surjective v x
  let s := Finset.univ.image t.pos
  let t' : SupportTerm (P.fs.Lab v) (P.fs.arity v) ↥(piece s).val :=
    ⟨t.label, fun a => ⟨t.pos a, hs s (Finset.mem_image_of_mem _ (Finset.mem_univ a))⟩,
      fun _ _ h => t.increasing h⟩
  refine ⟨s, P.fs.realize v t', ?_⟩
  rw [P.fs.realize_map]
  rfl

/-- Two jointly covering cocones of embeddings identify their vertices by a unique chart
comparison; on a component it just takes one canonical embedding to the other. -/
private theorem compare_piece_limits {τ : Tau.{u}} (D : DirectedSystem τ) (A B : DirectLimit D) :
    ∃ e : A.obj.carrier ≃[τ] B.obj.carrier, ∀ i x, e (A.canon i x) = B.canon i x := by
  let a := directLimitEquivAlgebraic D A
  let b := directLimitEquivAlgebraic D B
  refine ⟨b.comp a.symm, fun i x => ?_⟩
  change b (a.symm (A.canon i x)) = _
  rw [← directLimitEquivAlgebraic_canon D A i x]
  exact (congrArg b (a.symm_apply_apply _)).trans (directLimitEquivAlgebraic_canon D B i x)

/-- **Padded presentations are objects (`general_54_padded_object`).** Lemma 5.4 (aec.tex 2152):
  "Consequently F (I)
is an object whenever I has eligible cardinality µ and contains a well-ordered subset of
cardinality µ." Proof (2160):
"The finite-support description of the template identifies ⋃ F (I) = ⋃_{J∈J} F (J). The union has
cardinality µ,
and the directed assertion applies." -/
theorem general_54_padded_object (W : WorkingScheme K S) (hW : IsWorkingPackage W)
    (P : TermPresentationData W) {μ : Cardinal.{u}} (hμ : μ ∈ W.eligible) (I : Type u)
      [LinearOrder I]
    [Nonempty I] [IsPadded I] (hI : #I = μ) : Nonempty (PaddedPresentation P hμ I hI) := by
  classical
  let card (J : WellFoundedPiece I) : #J.val = μ := J.property.1.trans hI
  let obj (J : WellFoundedPiece I) := P.pres hμ ↥J.val (card J)
  let chart (J : WellFoundedPiece I) := P.e hμ ↥J.val (card J)
  let ins (J : WellFoundedPiece I) := W.template.onOrder (OrderEmbedding.subtype (· ∈ J.val))
  have arrows (i j : WellFoundedPiece I) (h : i ≤ j) :=
    P.arrow hμ hμ ↥i.val ↥j.val (card i) (card j) (setInclusionOrderEmbed h)
  choose arr perm spec using arrows
  let D : UnionDiagram W hμ (WellFoundedPiece I) :=
    { obj := obj
      map := fun {i j} h => arr i j h
      perm := fun {i j} h => perm i j h
      id_map := fun i => by
        apply SystemArrow.ext
        intro v
        ext y
        obtain ⟨x, rfl⟩ := (chart i v).surjective y
        rw [spec]
        exact congrArg (chart i v) (W.template.onOrder_id v x)
      comp_map := fun {i j k} h h' => by
        apply SystemArrow.ext
        intro v
        ext y
        obtain ⟨x, rfl⟩ := (chart i v).surjective y
        change (arr j k h').onVertex v ((arr i j h).onVertex v _) = _
        rw [spec, spec, spec, ← W.template.onOrder_comp]
        rfl }
  -- The charts into `F(I)` form a cocone; the finite-support subfamily bounds its cardinal.
  let tag (i : WellFoundedPiece I) (v : S.Vertex) :=
    ((ins i).onVertex v).comp (chart i v).symm.toEmbedding
  have tag_chart (i : WellFoundedPiece I) v x : tag i v (chart i v x) = (ins i).onVertex v x :=
    congrArg ((ins i).onVertex v) ((chart i v).symm_apply_apply x)
  have compat {i j : WellFoundedPiece I} (h : i ≤ j) v x :
      tag j v ((D.map h).onVertex v x) = tag i v x := by
    obtain ⟨y, rfl⟩ := (chart i v).surjective x
    change tag j v ((arr i j h).onVertex v _) = _
    rw [spec, tag_chart, tag_chart]
    exact (W.template.onOrder_comp (setInclusionOrderEmbed h)
      (OrderEmbedding.subtype (· ∈ j.val)) v y).symm
  choose piece hs using piece_contains (I := I)
  have joint v (x : ((W.template.present I).obj v).carrier) : ∃ s y, tag (piece s) v y = x := by
    obtain ⟨s, y, rfl⟩ := piece_cover P piece hs v x
    exact ⟨s, chart _ v y, tag_chart _ _ _⟩
  have hμinf := W.eligible_infinite μ hμ
  have : Infinite I := aleph0_le_mk_iff.mp (hI ▸ hμinf)
  let T : UnionTags D :=
    { carrier := fun v => ((W.template.present I).obj v).carrier
      tag := fun i v => (tag i v).toEmbedding
      comm := compat
      small := fun v => by
        let f (z : Σ s, UnionElt (obj (piece s)) v) := tag (piece z.1) v z.2
        refine (mk_le_of_surjective (f := f) (fun x => ?_)).trans ?_
        · obtain ⟨s, y, hy⟩ := joint v x
          exact ⟨⟨s, y⟩, hy⟩
        · rw [mk_sigma]
          simp_rw [show ∀ s, #(UnionElt (obj (piece s)) v) = μ from
            fun s => W.vertex_card hμ (obj (piece s)) v]
          rw [sum_const', mk_finset_of_infinite, hI, mul_eq_self hμinf] }
  obtain ⟨U, incl, hp, hc, hj, hf⟩ := general_54_directed_union W hW hμ (WellFoundedPiece I) obj
    (fun _ _ h => D.map h) (fun _ _ h => D.perm h) D.id_map (fun _ _ _ h h' => D.comp_map h h')
    (T.cover D)
  let A (v : S.Vertex) : DirectLimit (D.vertex v) :=
    { obj := (W.template.present I).obj v
      canon := fun i => tag i v
      compat := fun h => by ext x; exact compat h v x
      joint := fun x => by obtain ⟨s, y, hy⟩ := joint v x; exact ⟨piece s, y, hy⟩ }
  let B (v : S.Vertex) : DirectLimit (D.vertex v) :=
    { obj := (W.asSystem hμ U).obj v
      canon := fun i => (incl i).onVertex v
      compat := fun {i j} h => congrArg (fun a => a.onVertex v) (hc i j h)
      joint := hj v }
  choose e he using fun v => compare_piece_limits (D.vertex v) (A v) (B v)
  have glued (i : WellFoundedPiece I) v x : e v ((ins i).onVertex v x) =
    (incl i).onVertex v (chart i v x) := by
    rw [← tag_chart]
    exact he v i _
  let idx (J : Set I) [WellFoundedLT ↥J] (hJ : #J = μ) : WellFoundedPiece I :=
    ⟨J, hJ.trans hI.symm, ‹_›⟩
  refine ⟨⟨U, e, ?_, fun J _ _ hJ => incl (idx J hJ), fun J _ _ hJ => hp (idx J hJ),
    fun J _ _ hJ v x => (glued (idx J hJ) v x).symm, ?_⟩⟩
  · intro v w h x
    obtain ⟨s, y, rfl⟩ := piece_cover P piece hs v x
    let i := piece s
    change (W.asSystem hμ U).edge h (e v ((ins i).onVertex v y)) =
      e w ((W.template.present I).edge h ((ins i).onVertex v y))
    have h₁ := DFunLike.congr_fun ((ins i).comm h) y
    have h₂ := DFunLike.congr_fun ((incl i).comm h) (chart i v y)
    simp only [Language.Embedding.comp_apply] at h₁ h₂
    rw [glued, ← h₁, glued, ← h₂, P.e_edge]
  · intro ν hν Z toZ hperm hcomm hμν
    obtain ⟨g, hg, fac⟩ := hf hν Z (fun i => toZ i.val (card i))
      (fun i => hperm i.val (card i)) (fun i j h => by
        apply SystemArrow.ext
        intro v
        ext y
        obtain ⟨x, rfl⟩ := (chart i v).surjective y
        change (toZ j.val (card j)).onVertex v ((arr i j h).onVertex v _) = _
        rw [spec]
        exact (hcomm i.val j.val (card i) (card j) h v x).symm) hμν
    exact ⟨g, hg, fun J _ _ hJ => fac (idx J hJ)⟩

end PaddedPieces

/-- **Arrows between padded orders (`general_54_padded_arrow`).** Lemma 5.4 (aec.tex 2152): "Order
  embeddings
between padded orders induce arrows, also between different eligible levels." Proof (2162): "For an
order embedding
I → I', first restrict to well-ordered suborders of the source. Their images are well-ordered; if
necessary, enlarge
each image by a padding subset in the target. The known order arrows and the common-upper-bound
assertion give the
induced map on the total union as an arrow." -/
theorem general_54_padded_arrow (W : WorkingScheme K S) (_hW : IsWorkingPackage W)
    (P : TermPresentationData W) {μ ν : Cardinal.{u}} (hμ : μ ∈ W.eligible) (hν : ν ∈ W.eligible)
    (I J : Type u) [LinearOrder I] [LinearOrder J] [Nonempty I] [Nonempty J] [IsPadded I]
      [IsPadded J]
    (hI : #I = μ) (hJ : #J = ν)
    (A : PaddedPresentation P hμ I hI) (B : PaddedPresentation P hν J hJ) (f : I ↪o J) :
    ∃ arr : SystemArrow K S (W.asSystem hμ A.X) (W.asSystem hν B.X),
      W.permitted (X := A.X) (Y := B.X) arr ∧
      ∀ v x, arr.onVertex v (A.e v x) = B.e v ((W.template.onOrder f).onVertex v x) := by
  classical
  have hμν : μ ≤ ν := by
    rw [← hI, ← hJ]; exact Cardinal.mk_le_of_injective f.injective
  obtain ⟨T, hTc, hTwf⟩ := IsPadded.padded (I := J)
  -- the well-ordered target of a well-ordered `J0 ⊆ I`: its image, padded by `T`
  let J1 : Set I → Set J := fun J0 => (f '' J0) ∪ T
  have inst1 : ∀ (J0 : Set I) [WellFoundedLT ↥J0], WellFoundedLT ↥(J1 J0) := fun J0 _ =>
    (wellFounded_union_subtype (wellFounded_image_orderEmbed f (wellFounded_lt (α := ↥J0))) hTwf :)
  have hJ1 : ∀ J0 : Set I, #(J1 J0) = ν := fun J0 =>
    le_antisymm (hJ ▸ mk_set_le _) (hJ ▸ hTc ▸ mk_le_mk_of_subset Set.subset_union_right)
  have inst2 : ∀ J0 : Set I, Nonempty ↥(J1 J0) := fun J0 => by
    rw [← Cardinal.mk_ne_zero_iff, hJ1 J0, ← hJ]; exact Cardinal.mk_ne_zero J
  let fJ : ∀ J0 : Set I, ↥J0 ↪o ↥(J1 J0) := fun J0 =>
    OrderEmbedding.ofStrictMono (fun x => ⟨f x, Or.inl ⟨x, x.property, rfl⟩⟩)
      (fun _ _ h => f.strictMono h)
  have harr : ∀ (J0 : Set I) [WellFoundedLT ↥J0] [Nonempty ↥J0] (hJ0 : #J0 = μ), ∃ arr :
      SystemArrow K S (W.asSystem hμ (P.pres hμ ↥J0 hJ0))
        (W.asSystem hν (@TermPresentationData.pres _ _ W P ν hν ↥(J1 J0) _ (inst1 J0) (inst2 J0)
          (hJ1 J0))),
      W.permitted (X := P.pres hμ ↥J0 hJ0)
        (Y := @TermPresentationData.pres _ _ W P ν hν ↥(J1 J0) _ (inst1 J0) (inst2 J0)
          (hJ1 J0)) arr ∧
      ∀ v x, arr.onVertex v (P.e hμ ↥J0 hJ0 v x) =
        @TermPresentationData.e _ _ W P ν hν ↥(J1 J0) _ (inst1 J0) (inst2 J0) (hJ1 J0) v
          ((W.template.onOrder (fJ J0)).onVertex v x) := fun J0 _ _ hJ0 => by
    have := inst1 J0; have := inst2 J0
    exact P.arrow hμ hν ↥J0 ↥(J1 J0) hJ0 (hJ1 J0) (fJ J0)
  let toZ : ∀ (J0 : Set I) [WellFoundedLT ↥J0] [Nonempty ↥J0] (hJ0 : #J0 = μ),
      SystemArrow K S (W.asSystem hμ (P.pres hμ ↥J0 hJ0)) (W.asSystem hν B.X) :=
    fun J0 _ _ hJ0 => SystemArrow.comp (Classical.choose (harr J0 hJ0))
      (@PaddedPresentation.sub _ _ W P ν hν J _ _ hJ B (J1 J0) (inst1 J0) (inst2 J0) (hJ1 J0))
  have hspec : ∀ (J0 : Set I) [WellFoundedLT ↥J0] [Nonempty ↥J0] (hJ0 : #J0 = μ) v x,
      (toZ J0 hJ0).onVertex v (P.e hμ ↥J0 hJ0 v x) =
        B.e v ((W.template.onOrder f).onVertex v
          ((W.template.onOrder (OrderEmbedding.subtype (· ∈ J0))).onVertex v x)) := by
    intro J0 _ _ hJ0 v x
    have := inst1 J0; have := inst2 J0
    change (B.sub (J1 J0) (hJ1 J0)).onVertex v ((Classical.choose (harr J0 hJ0)).onVertex v _) = _
    rw [(Classical.choose_spec (harr J0 hJ0)).2, B.sub_e, ← W.template.onOrder_comp,
      ← W.template.onOrder_comp]
    rfl
  obtain ⟨toU, htoU, hfac⟩ := A.factor hν B.X toZ
    (fun J0 _ _ hJ0 => by
      have := inst1 J0; have := inst2 J0
      exact W.comp _ _ (Classical.choose_spec (harr J0 hJ0)).1 (B.sub_permitted _ _))
    (fun J0 J0' _ _ _ _ hJ0 hJ0' h v x => by
      rw [hspec, hspec, ← W.template.onOrder_comp (setInclusionOrderEmbed h)]
      rfl)
    hμν
  refine ⟨toU, htoU, fun v x => ?_⟩
  obtain ⟨t, rfl⟩ := P.fs.realize_surjective v x
  obtain ⟨Tp, hTpc, hTpwf⟩ := IsPadded.padded (I := I)
  let J0 : Set I := Tp ∪ Set.range t.pos
  have : WellFoundedLT ↥J0 :=
    (wellFounded_union_subtype hTpwf (subtype_wf_of_isWF (Set.finite_range t.pos).isWF) :)
  have hJ0 : #J0 = μ :=
    le_antisymm (hI ▸ mk_set_le _) (hI ▸ hTpc ▸ mk_le_mk_of_subset Set.subset_union_left)
  have : Nonempty ↥J0 := by
    rw [← Cardinal.mk_ne_zero_iff, hJ0, ← hI]; exact Cardinal.mk_ne_zero I
  let t0 : SupportTerm (P.fs.Lab v) (P.fs.arity v) ↥J0 :=
    ⟨t.label, fun a => ⟨t.pos a, Or.inr ⟨a, rfl⟩⟩, fun _ _ h => t.increasing h⟩
  have hx : (W.template.onOrder (OrderEmbedding.subtype (· ∈ J0))).onVertex v (P.fs.realize v t0) =
      P.fs.realize v t := by
    rw [P.fs.realize_map]
    rfl
  rw [← hx, ← A.sub_e J0 hJ0, ← hspec J0 hJ0, ← hfac J0 hJ0]
  rfl

/-- **Naturality on padded orders (`general_54_padded_natural`).** Lemma 5.4 (aec.tex 2152): "If
  the diagram
conditions of the package hold, diagrams on bounded term lists in padded orders are natural as
well." Proof (2164):
"two occurrences of the same bounded support pattern in orders can be identified by amalgamating
the orders over that
suborder ... Append a well-order of sufficiently large eligible cardinality to make the amalgam
padded. The two order
arrows identify the term lists there. Diagram preservation proves their naturalness." -/
theorem general_54_padded_natural (W : WorkingScheme K S) (hW : IsWorkingPackage W)
    (P : TermPresentationData W) {μ ν : Cardinal.{u}} (hμ : μ ∈ W.eligible) (hν : ν ∈ W.eligible)
    (I J : Type u) [LinearOrder I] [LinearOrder J] [Nonempty I] [Nonempty J] [IsPadded I]
      [IsPadded J]
    (hI : #I = μ) (hJ : #J = ν)
    (A : PaddedPresentation P hμ I hI) (B : PaddedPresentation P hν J hJ)
    {α : Type u} (hαμ : #α < μ) (hαν : #α < ν) (v : α → S.Vertex)
    (t : ∀ i, SupportTerm (P.fs.Lab (v i)) (P.fs.arity (v i)) I) (U : Set I)
    (hU : ∀ i a, (t i).pos a ∈ U) (ρ : ↥U ↪o J) :
    W.DiagramEq (X := A.X) (Y := B.X)
      (fun i => ⟨v i, A.e (v i) (P.fs.realize (v i) (t i))⟩)
      (fun i => ⟨v i, B.e (v i) (P.fs.realize (v i)
        ⟨(t i).label, fun a => ρ ⟨(t i).pos a, hU i a⟩,
          ρ.strictMono.comp ((t i).increasing.codRestrict (fun a => hU i a))⟩)⟩) := by
  classical
  -- amalgamate `I` and `J` over the positions `U` (identified by `ρ`)
  obtain ⟨L0, _, F0, H0, hFH⟩ := exists_linearOrder_amalgam
    (OrderEmbedding.subtype (fun x : I => x ∈ U)) ρ
  let L : Set L0 := Set.range F0 ∪ Set.range H0
  let F : I ↪o ↥L :=
    OrderEmbedding.ofStrictMono (fun x => ⟨F0 x, Or.inl ⟨x, rfl⟩⟩) (fun _ _ h => F0.strictMono h)
  let H : J ↪o ↥L :=
    OrderEmbedding.ofStrictMono (fun x => ⟨H0 x, Or.inr ⟨x, rfl⟩⟩) (fun _ _ h => H0.strictMono h)
  -- "Append a well-order of sufficiently large eligible cardinality to make the amalgam padded."
  obtain ⟨κ, hκ, hκel⟩ := W.eligible_unbounded (max #↥L ℵ₀)
  let M : Type u := ↥L ⊕ₗ κ.ord.ToType
  have : Nonempty M := ⟨toLex (Sum.inl (F (Classical.arbitrary I)))⟩
  have hM : #M = κ := by
    change #(↥L ⊕ κ.ord.ToType) = κ
    rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id, Cardinal.mk_ord_toType]
    exact Cardinal.add_eq_right ((le_max_right _ _).trans hκ) ((le_max_left _ _).trans hκ)
  let inr : κ.ord.ToType ↪o M := OrderEmbedding.ofStrictMono (fun x => toLex (Sum.inr x))
    (fun _ _ h => Sum.Lex.inr_lt_inr_iff.mpr h)
  let inl : ↥L ↪o M := OrderEmbedding.ofStrictMono (fun x => toLex (Sum.inl x))
    (fun _ _ h => Sum.Lex.inl_lt_inl_iff.mpr h)
  have : IsPadded M := ⟨⟨inr '' Set.univ, by
      rw [Cardinal.mk_image_eq inr.injective, Cardinal.mk_univ, Cardinal.mk_ord_toType, hM],
    wellFounded_image_orderEmbed inr (subtype_wf_of_isWF (Set.isWF_univ_iff.2 wellFounded_lt))⟩⟩
  obtain ⟨C⟩ := general_54_padded_object W hW P hκel M hM
  let fI : I ↪o M := F.trans inl
  let fJ : J ↪o M := H.trans inl
  have hμκ : μ ≤ κ := by rw [← hI, ← hM]; exact Cardinal.mk_le_of_injective fI.injective
  have hνκ : ν ≤ κ := by rw [← hJ, ← hM]; exact Cardinal.mk_le_of_injective fJ.injective
  obtain ⟨a1, ha1, hs1⟩ := general_54_padded_arrow W hW P hμ hκel I M hI hM A C fI
  obtain ⟨a2, ha2, hs2⟩ := general_54_padded_arrow W hW P hν hκel J M hJ hM B C fJ
  have d1 := W.diagram_preserved A.X C.X a1 ha1
    (fun i => (⟨v i, A.e (v i) (P.fs.realize (v i) (t i))⟩ : Occurrence K S _)) hαμ (hαμ.trans_le
      hμκ)
  have d2 := W.diagram_preserved B.X C.X a2 ha2
    (fun i => (⟨v i, B.e (v i) (P.fs.realize (v i)
        ⟨(t i).label, fun a => ρ ⟨(t i).pos a, hU i a⟩,
          ρ.strictMono.comp ((t i).increasing.codRestrict (fun a => hU i a))⟩)⟩ : Occurrence K S _))
    hαν (hαν.trans_le hνκ)
  have hmid : (fun i => (⟨v i, a1.onVertex (v i) (A.e (v i) (P.fs.realize (v i) (t i)))⟩ :
        Occurrence K S (W.asSystem hκel C.X))) =
      fun i => ⟨v i, a2.onVertex (v i) (B.e (v i) (P.fs.realize (v i)
        ⟨(t i).label, fun a => ρ ⟨(t i).pos a, hU i a⟩,
          ρ.strictMono.comp ((t i).increasing.codRestrict (fun a => hU i a))⟩))⟩ := by
    funext i
    rw [hs1, hs2, P.fs.realize_map, P.fs.realize_map]
    congr 3
    refine SupportTerm.ext_of_label_eq rfl (fun a => ?_)
    change toLex (Sum.inl (F ((t i).pos a))) = toLex (Sum.inl (H (ρ ⟨(t i).pos a, hU i a⟩)))
    congr 2
    exact Subtype.ext (hFH ⟨(t i).pos a, hU i a⟩)
  rw [hmid] at d1
  exact W.diagram_trans _ _ _ _ _ _ d1 (W.diagram_symm _ _ _ _ d2)

/-- **The presentation data for `G = F` (`general_presentationData_F`).** For a working package
  `W`, across
the eligible levels (`NaturalPresentation`), the template `F = W.template` with its finite-support
labels is presentation data in
the sense of Proposition 6.15 with `Adm` = padding: `F(J)` is an object for padded `J` of size `µ`,
order
embeddings of padded orders give arrows (also between eligible levels), and diagrams of term lists
in padded orders are natural (Lemma 5.4,
aec.tex 2152). `adm_mono` is `isPadded_of_embedding`. -/
theorem general_presentationData_F (W : WorkingScheme K S) (hW : IsWorkingPackage W) :
    ∃ fs : W.template.FiniteSupport, Nonempty (NaturalPresentation W fs (fun J _ =>
      IsPadded J)) := by
  obtain ⟨P⟩ := hW.presentations.exists_data
  have hA : ∀ {μ : Cardinal.{u}} (hμ : μ ∈ W.eligible) (I : Type u) [LinearOrder I] [Nonempty I]
      [Fact (IsPadded I)] (hI : #I = μ), Nonempty (PaddedPresentation P hμ I hI) := by
    intro μ hμ I _ _ h hI
    have : IsPadded I := h.out
    exact general_54_padded_object W hW P hμ I hI
  let A := fun {μ : Cardinal.{u}} (hμ : μ ∈ W.eligible) (I : Type u) [LinearOrder I] [Nonempty I]
      [Fact (IsPadded I)] (hI : #I = μ) => Classical.choice (hA hμ I hI)
  refine ⟨P.fs, ⟨{
    adm_mono := fun I J _ _ hI f h => isPadded_of_embedding hI f h
    adm_padded := fun _ _ h => h
    pres := fun hμ I _ _ _ hI => (A hμ I hI).X
    e := fun hμ I _ _ _ hI v => (A hμ I hI).e v
    e_edge := fun hμ I _ _ _ hI _ _ h x => (A hμ I hI).e_edge h x
    arrow := fun hμ hν I J _ _ _ _ hI' hJ' f hI hJ => by
      have : IsPadded I := hI'.out
      have : IsPadded J := hJ'.out
      exact general_54_padded_arrow W hW P hμ hν I J hI hJ (A hμ I hI) (A hν J hJ) f
    natural := fun hμ hν J J' _ _ _ _ hJa hJa' hJ hJ' α hαμ hαν v t U hU ρ => by
      have : IsPadded J := hJa.out
      have : IsPadded J' := hJa'.out
      exact general_54_padded_natural W hW P hμ hν J J' hJ hJ' (A hμ J hJ)
        (A hν J' hJ') hαμ hαν v t U hU ρ }⟩⟩

end
end AEC.General
