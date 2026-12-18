/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section11.TiledRank
public import LeanPool.AbstractElementaryCategoricity.Section11.LargestActiveLabel

/-!
# The tiled system of Proposition 11.6 (aec.tex 4406-4410)

For a pointed order template `T` and tiled orders `d`, the vertices `X_s = E(I_s)` carry their
intrinsic point matroids (Theorem 10.5, `pointMatroid`) through the copy of `M₀` on the initial
order. Before any system is assembled, the piece `H_s` is chosen as a base of the contraction of
`P(X_s)` by the closure of the images of proper lower point sets (aec.tex 4408 "Choose a relative
basis H_s of P(X_s) over the union of its proper lower P-sets for every active s").

The transfer lemma `TiledSys.transfer` moves a finite family of elements of vertices into a single
vertex `s`, keeping the elements of vertices below `s` fixed and placing every other element in a
proper lower vertex of `s`, with the same joint independence (aec.tex 4408 "A finite
dependence... remains a dependence after the finite move"; 4418). It yields the joint independence
and disjointness of the pieces (`TiledSys.joint_indep`, `TiledSys.topE_ne`) by strong induction,
and the spanning of every point set by the pieces below it (`TiledSys.E_subset_closure_pieces`).

These assemble into the tiled system `TiledSys.tsys`, pointed by `TiledSys.tsysP` and presented by
the tiled orders through `TiledSys.tsysPres`, whose pieces are relative bases
(`TiledSys.tsys_isRelBasis`) and whose vertices have size `μ` (`TiledSys.tobj_card_eq`,
aec.tex 4406 "All I_s have size µ, since they contain all buffers").
-/

@[expose] public section

namespace AEC
section

universe u

open FirstOrder Cardinal

/-- An independent subset of `C` together with a set independent in `M ／ C` is independent. -/
theorem Matroid.indep_union_of_contract_indep {α : Type*} {M : _root_.Matroid α} {I C J : Set α}
    (hI : M.Indep I) (hIC : I ⊆ C) (hCE : C ⊆ M.E) (hJ : (M.contract C).Indep J) :
    M.Indep (J ∪ I) := by
  obtain ⟨B, hB, hIB⟩ := hI.subset_isBasis_of_subset hIC hCE
  exact (hB.contract_indep_iff.mp hJ).1.subset (Set.union_subset_union_right _ hIB)

namespace TiledSys

variable {K : AbstractElementaryClass.{u}} {D : MinimalData K} (T : PointedOrderTemplate D)

/-- The copy of `M₀` in `E(I)` through an order embedding of the initial order. -/
noncomputable def tcopy {I : Type u} [LinearOrder I] [Nonempty I] (j : T.J₀ ↪o I) :
    Language.Embedding K.τ D.M0.carrier (T.E.obj I).carrier :=
  (T.E.map j).comp T.copy

theorem tcopy_strong {I : Type u} [LinearOrder I] [Nonempty I] (j : T.J₀ ↪o I) :
    K.Strong (tcopy T j) :=
  K.strong_trans _ _ T.copy_strong (T.E.map_strong j)

theorem tobj_mem {I : Type u} [LinearOrder I] [Nonempty I] (j : T.J₀ ↪o I) :
    K.Mem (T.E.obj I) :=
  K.strong_mem_cod _ (T.E.map_strong j)

theorem tobj_card {I : Type u} [LinearOrder I] [Nonempty I] (j : T.J₀ ↪o I) :
    D.lam0 ≤ Model.card (T.E.obj I) := by
  rw [← D.card_eq]
  exact mk_le_of_injective (tcopy T j).injective

theorem map_map {I J P : Type u} [LinearOrder I] [LinearOrder J] [LinearOrder P] [Nonempty I]
    [Nonempty J] [Nonempty P] (f : I ↪o J) (g : J ↪o P) (x : (T.E.obj I).carrier) :
    T.E.map g (T.E.map f x) = T.E.map (f.trans g) x := by
  rw [T.E.map_comp]
  rfl

theorem tcopy_trans {I J : Type u} [LinearOrder I] [LinearOrder J] [Nonempty I] [Nonempty J]
    (j : T.J₀ ↪o I) (g : I ↪o J) : (T.E.map g).comp (tcopy T j) = tcopy T (j.trans g) := by
  ext a
  exact map_map T j g (T.copy a)

variable [CategoricalUnbounded K] (hD : D.ProductAxioms) (hls0 : ls K ≤ D.lam0)

/-- The intrinsic point matroid of `E(I)` (Theorem 10.5), pointed through `j`. -/
noncomputable def tmat {I : Type u} [LinearOrder I] [Nonempty I] (j : T.J₀ ↪o I) :
    _root_.Matroid (T.E.obj I).carrier :=
  pointMatroid K D hD (T.E.obj I) (tcopy T j) (tobj_mem T j) (tcopy_strong T j) (tobj_card T j)
    hls0

/-- Along an order embedding over the initial order, the point matroid is the comap. -/
theorem tmat_comap {I J : Type u} [LinearOrder I] [LinearOrder J] [Nonempty I] [Nonempty J]
    (g : I ↪o J) (j : T.J₀ ↪o I) (j' : T.J₀ ↪o J) (h : j.trans g = j') :
    tmat T hD hls0 j = (tmat T hD hls0 j').comap (T.E.map g) :=
  pointMatroid_comap K D hD hls0 _ _ _ _ _ (tobj_mem T j) (tobj_mem T j') (tcopy_strong T j)
    (tcopy_strong T j') (T.E.map_strong g) (by rw [tcopy_trans, h]) (tobj_card T j)
    (tobj_card T j')

variable {T} {n : ℕ} {L : Set (Finset (Fin n))} {σ : ActiveLabel L ↪ ℕ}
  (d : TiledOrders T.J₀ σ)

omit [CategoricalUnbounded K] in
theorem incl_self {s : Finset (Fin n)} (h : s ⊆ s) :
    d.incl h = (OrderIso.refl (d.Vertex s)).toOrderEmbedding := by
  ext p
  rfl

omit [CategoricalUnbounded K] in
theorem map_incl_self {s : Finset (Fin n)} (h : s ⊆ s) (y : (T.E.obj (d.Vertex s)).carrier) :
    T.E.map (d.incl h) y = y := by
  rw [incl_self d h, T.E.map_id]
  rfl

omit [CategoricalUnbounded K] in
theorem incl_trans {s t u : Finset (Fin n)} (hst : s ⊆ t) (htu : t ⊆ u) :
    (d.incl hst).trans (d.incl htu) = d.incl (hst.trans htu) := by
  ext p
  rfl

omit [CategoricalUnbounded K] in
theorem initIncl_incl {s t : Finset (Fin n)} (h : s ⊆ t) :
    (d.initIncl s).trans (d.incl h) = d.initIncl t := by
  ext j
  rfl

/-- The point matroid of the vertex `X_s = E(I_s)`. -/
noncomputable def vmat (s : Finset (Fin n)) : _root_.Matroid (T.E.obj (d.Vertex s)).carrier :=
  tmat T hD hls0 (d.initIncl s)

theorem vmat_comap {s t : Finset (Fin n)} (h : s ⊆ t) :
    vmat hD hls0 d s = (vmat hD hls0 d t).comap (T.E.map (d.incl h)) :=
  tmat_comap T hD hls0 (d.incl h) _ _ (initIncl_incl d h)

theorem map_incl_mem {s t : Finset (Fin n)} (h : s ⊆ t) {z : (T.E.obj (d.Vertex s)).carrier}
    (hz : z ∈ (vmat hD hls0 d s).E) : T.E.map (d.incl h) z ∈ (vmat hD hls0 d t).E := by
  rw [vmat_comap hD hls0 d h, _root_.Matroid.comap_ground_eq] at hz
  exact hz

/-- The images in `X_s` of the point sets of proper lower vertices. -/
def lowerPts (s : Finset (Fin n)) : Set (T.E.obj (d.Vertex s)).carrier :=
  {y | ∃ r, ∃ hrs : r ⊂ s, ∃ z, z ∈ (vmat hD hls0 d r).E ∧ T.E.map (d.incl (le_of_lt hrs)) z = y}

/-- The closure of the proper lower point sets in `X_s` (the relative span). -/
noncomputable def lowerCl (s : Finset (Fin n)) : Set (T.E.obj (d.Vertex s)).carrier :=
  (vmat hD hls0 d s).closure (lowerPts hD hls0 d s)

/-- The piece `H_s`: a base of `P(X_s)` contracted by the relative span (aec.tex 4408). -/
noncomputable def tpiece (s : Finset (Fin n)) : Set (T.E.obj (d.Vertex s)).carrier :=
  ((vmat hD hls0 d s).contract (lowerCl hD hls0 d s)).exists_isBase.choose

theorem tpiece_isBase (s : Finset (Fin n)) :
    ((vmat hD hls0 d s).contract (lowerCl hD hls0 d s)).IsBase (tpiece hD hls0 d s) :=
  ((vmat hD hls0 d s).contract (lowerCl hD hls0 d s)).exists_isBase.choose_spec

theorem lowerPts_subset (s : Finset (Fin n)) : lowerPts hD hls0 d s ⊆ (vmat hD hls0 d s).E := by
  rintro _ ⟨r, hrs, z, hz, rfl⟩
  exact map_incl_mem hD hls0 d _ hz

theorem lowerPts_subset_cl (s : Finset (Fin n)) :
    lowerPts hD hls0 d s ⊆ lowerCl hD hls0 d s :=
  (vmat hD hls0 d s).subset_closure _ (lowerPts_subset hD hls0 d s)

theorem lowerCl_subset (s : Finset (Fin n)) : lowerCl hD hls0 d s ⊆ (vmat hD hls0 d s).E :=
  (vmat hD hls0 d s).closure_subset_ground _

theorem tpiece_subset (s : Finset (Fin n)) :
    tpiece hD hls0 d s ⊆ (vmat hD hls0 d s).E \ lowerCl hD hls0 d s := by
  have h := (tpiece_isBase hD hls0 d s).subset_ground
  rwa [_root_.Matroid.contract_ground] at h

theorem tpiece_subset_E (s : Finset (Fin n)) : tpiece hD hls0 d s ⊆ (vmat hD hls0 d s).E :=
  fun _ hy => (tpiece_subset hD hls0 d s hy).1

/-- The piece and the relative span together span `P(X_s)`. -/
theorem E_subset_closure (s : Finset (Fin n)) :
    (vmat hD hls0 d s).E ⊆
      (vmat hD hls0 d s).closure (tpiece hD hls0 d s ∪ lowerCl hD hls0 d s) := by
  intro x hx
  by_cases hxl : x ∈ lowerCl hD hls0 d s
  · exact (vmat hD hls0 d s).mem_closure_of_mem' (Or.inr hxl) hx
  · have h1 : x ∈ ((vmat hD hls0 d s).contract (lowerCl hD hls0 d s)).E := by
      rw [_root_.Matroid.contract_ground]
      exact ⟨hx, hxl⟩
    rw [← (tpiece_isBase hD hls0 d s).closure_eq, _root_.Matroid.contract_closure_eq] at h1
    exact h1.1

end TiledSys

theorem lexSum_cases {α β : Type*} (p : α ⊕ₗ β) :
    (∃ a, p = toLex (Sum.inl a)) ∨ ∃ b, p = toLex (Sum.inr b) := by
  rcases hp : ofLex p with a | b
  · exact Or.inl ⟨a, by rw [← hp]; rfl⟩
  · exact Or.inr ⟨b, by rw [← hp]; rfl⟩

namespace TiledOrders

variable {J₀ : Type u} [LinearOrder J₀] {n : ℕ} {L : Set (Finset (Fin n))}
  {σ : ActiveLabel L ↪ ℕ} {d d' : TiledOrders J₀ σ}

/-- Restriction of an embedding of concatenated orders to retained suborders. -/
def vRestrict (ρ : d.Pos ↪o d'.Pos) {u v : Finset (Fin n)}
    (h : ∀ p, d.Retained u p → d'.Retained v (ρ p)) : d.Vertex u ↪o d'.Vertex v where
  toFun p := ⟨ρ p.1, h p.1 p.2⟩
  inj' p q hpq := Subtype.ext (ρ.injective (by simpa using congrArg Subtype.val hpq))
  map_rel_iff' := ρ.le_iff_le

omit [LinearOrder J₀] in
theorem tileOf_init (j : J₀) : d.tileOf (Pos.init j) = none := rfl

omit [LinearOrder J₀] in
theorem tileOf_buf (i : SlotLabel σ) (b : d.buffer i) : d.tileOf (Pos.buf i b) = none := rfl

omit [LinearOrder J₀] in
theorem tileOf_til (i : SlotLabel σ) (x : d.tile i) : d.tileOf (Pos.til i x) = some i := rfl

/-- A position of the block (buffer followed by tile) of the label `i`. -/
def blkPos {d : TiledOrders J₀ σ} (i : SlotLabel σ) (q : d.buffer i ⊕ₗ d.tile i) : d.Pos :=
  toLex (Sum.inr (toLex ⟨i, q⟩))

omit [LinearOrder J₀] in
theorem blkPos_injective (i : SlotLabel σ) : Function.Injective (blkPos (d := d) i) := by
  intro q q' h
  have h1 := Sum.inr_injective (toLex.injective h)
  have h2 := toLex.injective h1
  obtain ⟨-, h3⟩ := Sigma.mk.inj h2
  exact eq_of_heq h3

omit [LinearOrder J₀] in
theorem buf_eq_blkPos (i : SlotLabel σ) (b : d.buffer i) :
    (Pos.buf i b : d.Pos) = blkPos i (toLex (Sum.inl b)) := rfl

omit [LinearOrder J₀] in
theorem til_eq_blkPos (i : SlotLabel σ) (x : d.tile i) :
    (Pos.til i x : d.Pos) = blkPos i (toLex (Sum.inr x)) := rfl

/-- The embedding of concatenated orders given by blockwise embeddings, fixing `J₀`. -/
def relocMap (r : ∀ i, (d.buffer i ⊕ₗ d.tile i) ↪o (d'.buffer i ⊕ₗ d'.tile i)) :
    d.Pos ↪o d'.Pos :=
  sumLexEmb (OrderIso.refl J₀).toOrderEmbedding (sigmaLexEmb r)

theorem relocMap_init (r : ∀ i, (d.buffer i ⊕ₗ d.tile i) ↪o (d'.buffer i ⊕ₗ d'.tile i))
    (j : J₀) : relocMap r (Pos.init j) = Pos.init j := rfl

theorem relocMap_blkPos (r : ∀ i, (d.buffer i ⊕ₗ d.tile i) ↪o (d'.buffer i ⊕ₗ d'.tile i))
    (i : SlotLabel σ) (q : d.buffer i ⊕ₗ d.tile i) :
    relocMap r (blkPos i q) = blkPos i (r i q) := rfl

/-- **Finite relocation** (aec.tex 4408, 4418). For tiled orders at `μ ≥ ℵ₀`, a finite set `A`
of positions and a set of axes `s`, there are tiled orders `dz` with finite blocks, an inclusion
`eι : dz ↪ d` hitting `A` at every vertex, and an embedding `ρ` of the concatenated orders fixing
the initial order, agreeing with `eι` on the positions retained in `s`, and with values retained in
`s`: the positions of each tile not below `s` are moved into the preceding buffer, extending the
identity on the finitely many buffer positions (density and absence of endpoints suffice). -/
theorem exists_relocation {μ : Cardinal.{u}} (hd : d.IsAt μ) (hμ : ℵ₀ ≤ μ)
    (s : Finset (Fin n)) (A : Finset d.Pos) :
    ∃ (dz : TiledOrders J₀ σ) (eι : Embedding dz d) (ρ : dz.Pos ↪o d.Pos),
      (∀ (u : Finset (Fin n)) (q : d.Vertex u), q.1 ∈ A →
        ∃ q' : dz.Vertex u, eι.vertexMap u q' = q) ∧
      (∀ j, ρ (Pos.init j) = Pos.init j) ∧
      (∀ p i, d.tileOf (ρ p) = some i → dz.tileOf p = some i ∧ i.1 ⊆ s) ∧
      (∀ p, dz.Retained s p → ρ p = eι.posMap p) := by
  classical
  let Bs : ∀ i, Finset (d.buffer i) := fun i =>
    A.preimage (Pos.buf (d := d) i) (Pos.buf_injective i).injOn
  let Ts : ∀ i, Finset (d.tile i) := fun i =>
    A.preimage (Pos.til (d := d) i) (Pos.til_injective i).injOn
  let dz : TiledOrders J₀ σ :=
    ⟨fun i => ↥(Ts i), fun i => ↥(Bs i), fun i => inferInstance, fun i => inferInstance⟩
  let eι : Embedding dz d :=
    ⟨fun i => OrderEmbedding.subtype _, fun i => OrderEmbedding.subtype _⟩
  let blk : ∀ i, (dz.buffer i ⊕ₗ dz.tile i) ↪o (d.buffer i ⊕ₗ d.tile i) := fun i =>
    sumLexEmb (eι.onBuffer i) (eι.onTile i)
  let Z : ∀ i, Finset (d.buffer i ⊕ₗ d.tile i) := fun i =>
    A.preimage (blkPos i) (blkPos_injective i).injOn
  have hZ : ∀ i p, blk i p ∈ Z i := by
    intro i p
    rcases lexSum_cases p with ⟨b, rfl⟩ | ⟨x, rfl⟩
    · have hb : Pos.buf i b.1 ∈ A := Finset.mem_preimage.mp b.2
      exact Finset.mem_preimage.mpr hb
    · have hx : Pos.til i x.1 ∈ A := Finset.mem_preimage.mp x.2
      exact Finset.mem_preimage.mpr hx
  let inlE : ∀ i, d.buffer i ↪o (d.buffer i ⊕ₗ d.tile i) := fun i =>
    OrderEmbedding.ofMapLEIff (fun b => toLex (Sum.inl b)) (fun _ _ => Sum.Lex.inl_le_inl_iff)
  have hψ : ∀ i, ∃ ψ : ↥(Z i) ↪o d.buffer i,
      ∀ (z : ↥(Z i)) (b : d.buffer i), inlE i b = z.1 → ψ z = b := by
    intro i
    have : DenselyOrdered (d.buffer i) := (hd.2 i).1
    have : NoMinOrder (d.buffer i) := (hd.2 i).2.1
    have : NoMaxOrder (d.buffer i) := (hd.2 i).2.2.1
    have : Nonempty (d.buffer i) := by
      rw [← Cardinal.mk_ne_zero_iff, (hd.2 i).2.2.2]
      exact (Cardinal.aleph0_pos.trans_le hμ).ne'
    exact exists_block_ext (inlE i) (Z i)
  choose ψ hψ using hψ
  let toZ : ∀ i, (dz.buffer i ⊕ₗ dz.tile i) ↪o ↥(Z i) := fun i =>
    OrderEmbedding.ofMapLEIff (fun p => ⟨blk i p, hZ i p⟩) (fun _ _ => (blk i).le_iff_le)
  obtain ⟨r, hr_in, hr_out⟩ : ∃ r : ∀ i, (dz.buffer i ⊕ₗ dz.tile i) ↪o (d.buffer i ⊕ₗ d.tile i),
      (∀ i, i.1 ⊆ s → r i = blk i) ∧
      (∀ i, ¬ i.1 ⊆ s → r i = (toZ i).trans ((ψ i).trans (inlE i))) :=
    ⟨fun i => if i.1 ⊆ s then blk i else (toZ i).trans ((ψ i).trans (inlE i)),
      fun i h => ite_eq_left h, fun i h => ite_eq_right h⟩
  have hbuf : ∀ i (b : dz.buffer i), relocMap r (Pos.buf i b) = Pos.buf i b.1 := by
    intro i b
    rw [buf_eq_blkPos, relocMap_blkPos]
    by_cases hi : i.1 ⊆ s
    · rw [hr_in i hi]
      rfl
    · rw [hr_out i hi]
      change blkPos i (inlE i (ψ i (toZ i (toLex (Sum.inl b))))) = _
      rw [hψ i (toZ i (toLex (Sum.inl b))) b.1 rfl]
      rfl
  have htil_in : ∀ i (x : dz.tile i), i.1 ⊆ s → relocMap r (Pos.til i x) = Pos.til i x.1 := by
    intro i x hi
    rw [til_eq_blkPos, relocMap_blkPos, hr_in i hi]
    rfl
  have htil_out : ∀ i (x : dz.tile i), ¬ i.1 ⊆ s →
      ∃ b, relocMap r (Pos.til i x) = Pos.buf i b := by
    intro i x hi
    rw [til_eq_blkPos, relocMap_blkPos, hr_out i hi]
    exact ⟨ψ i (toZ i (toLex (Sum.inr x))), rfl⟩
  refine ⟨dz, eι, relocMap r, ?_, fun j => relocMap_init r j, ?_, ?_⟩
  · have hret : ∀ (u : Finset (Fin n)) (p : dz.Pos) (q : d.Pos), eι.posMap p = q →
        d.Retained u q → dz.Retained u p := by
      intro u p q hq hret i hi
      apply hret i
      rw [← hq, Embedding.tileOf_posMap]
      exact hi
    intro u q hq
    obtain ⟨p, hp⟩ : ∃ p : dz.Pos, eι.posMap p = q.1 := by
      rcases Pos.cases' q.1 with ⟨j, hj⟩ | ⟨i, b, hb⟩ | ⟨i, x, hx⟩
      · exact ⟨Pos.init j, by rw [hj]; rfl⟩
      · have hbB : b ∈ Bs i := by
          rw [Finset.mem_preimage]; rw [hb] at hq; exact hq
        exact ⟨Pos.buf i ⟨b, hbB⟩, by rw [hb]; rfl⟩
      · have hxT : x ∈ Ts i := by
          rw [Finset.mem_preimage]; rw [hx] at hq; exact hq
        exact ⟨Pos.til i ⟨x, hxT⟩, by rw [hx]; rfl⟩
    exact ⟨⟨p, hret u p q.1 hp q.2⟩, Subtype.ext hp⟩
  · intro p i hi
    rcases Pos.cases' p with ⟨j, rfl⟩ | ⟨i', b, rfl⟩ | ⟨i', x, rfl⟩
    · rw [relocMap_init, tileOf_init] at hi
      cases hi
    · rw [hbuf, tileOf_buf] at hi
      cases hi
    · by_cases hi' : i'.1 ⊆ s
      · rw [htil_in i' x hi', tileOf_til] at hi
        cases hi
        exact ⟨rfl, hi'⟩
      · obtain ⟨b, hb⟩ := htil_out i' x hi'
        rw [hb, tileOf_buf] at hi
        cases hi
  · intro p hp
    rcases Pos.cases' p with ⟨j, rfl⟩ | ⟨i, b, rfl⟩ | ⟨i, x, rfl⟩
    · rfl
    · rw [hbuf, Embedding.posMap_buf]
      rfl
    · rw [htil_in i x (hp i rfl), Embedding.posMap_til]
      rfl

end TiledOrders

namespace TiledSys

variable {K : AbstractElementaryClass.{u}} {D : MinimalData K} {T : PointedOrderTemplate D}
  {n : ℕ} {L : Set (Finset (Fin n))} {σ : ActiveLabel L ↪ ℕ} (d : TiledOrders T.J₀ σ)

/-- Elements of the vertices `X_r`, tagged by their vertex. -/
abbrev Elt : Type u := Σ r : Finset (Fin n), (T.E.obj (d.Vertex r)).carrier

/-- The image of a tagged element in the top vertex `X_{univ}`. -/
noncomputable def topE (e : Elt d) : (T.E.obj (d.Vertex Finset.univ)).carrier :=
  T.E.map (d.incl (Finset.subset_univ e.1)) e.2

variable [CategoricalUnbounded K] (hD : D.ProductAxioms) (hls0 : ls K ≤ D.lam0)

/-- **Transfer** (aec.tex 4408 "a finite dependence ... remains a dependence after the finite
move", 4418). A finite family of points of vertices moves into the vertex `s` along a finite
relocation of positions: points of vertices below `s` stay where they are, the others land in proper
lower point sets of `s`, equal images in the top vertex stay equal, and joint independence in the
top vertex is preserved and reflected. -/
theorem transfer {μ : Cardinal.{u}} (hd : d.IsAt μ) (hμ : ℵ₀ ≤ μ) (s : Finset (Fin n))
    {ι : Type*} [Finite ι] (x : ι → Elt d)
    (hE : ∀ k, (x k).2 ∈ (vmat hD hls0 d (x k).1).E) :
    ∃ f : ι → (T.E.obj (d.Vertex s)).carrier,
      (∀ k (h : (x k).1 ⊆ s), f k = T.E.map (d.incl h) (x k).2) ∧
      (∀ k, ¬ s ⊆ (x k).1 → f k ∈ lowerPts hD hls0 d s) ∧
      (∀ k k', topE d (x k) = topE d (x k') → f k = f k') ∧
      (∀ Q : Set ι, (vmat hD hls0 d Finset.univ).Indep (topE d '' (x '' Q)) ↔
        (vmat hD hls0 d s).Indep (f '' Q)) := by
  classical
  let := Fintype.ofFinite ι
  choose τ hτ using fun k => T.E.realize_surjective (x k).2
  let A : Finset d.Pos :=
    Finset.univ.biUnion fun k => Finset.univ.image fun a => ((τ k).pos a).1
  obtain ⟨dz, eι, ρ, hits, hinit, htile, hagree⟩ := TiledOrders.exists_relocation hd hμ s A
  have hmem : ∀ k a, (τ k).pos a ∈ Set.range (eι.vertexMap (x k).1) := by
    intro k a
    obtain ⟨q', hq'⟩ := hits (x k).1 ((τ k).pos a) (Finset.mem_biUnion.mpr
      ⟨k, Finset.mem_univ _, Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩⟩)
    exact ⟨q', hq'⟩
  obtain ⟨z, hz⟩ : ∃ z : ∀ k, (T.E.obj (dz.Vertex (x k).1)).carrier,
      ∀ k, T.E.map (eι.vertexMap (x k).1) (z k) = (x k).2 := by
    refine ⟨fun k => T.E.realize (SupportTerm.liftTerm _ (τ k) (hmem k)), fun k => ?_⟩
    rw [OrderPresentation.realize_mapTerm, SupportTerm.mapTerm_liftTerm, hτ]
  let ρs : dz.Vertex Finset.univ ↪o d.Vertex s :=
    TiledOrders.vRestrict ρ (fun p _ i hi => (htile p i hi).2)
  have hρs : (dz.initIncl Finset.univ).trans ρs = d.initIncl s := by
    ext j
    exact Subtype.ext (hinit j)
  obtain ⟨g, hg⟩ : ∃ g : ι → (T.E.obj (dz.Vertex Finset.univ)).carrier,
      ∀ k, g k = T.E.map (dz.incl (Finset.subset_univ (x k).1)) (z k) := ⟨_, fun _ => rfl⟩
  obtain ⟨f, hf⟩ : ∃ f : ι → (T.E.obj (d.Vertex s)).carrier, ∀ k, f k = T.E.map ρs (g k) :=
    ⟨_, fun _ => rfl⟩
  have htop : ∀ k, topE d (x k) = T.E.map (eι.vertexMap Finset.univ) (g k) := by
    intro k
    unfold topE
    rw [hg, ← hz k, map_map, map_map, TiledOrders.Embedding.vertexMap_incl]
  have hm1 : tmat T hD hls0 (dz.initIncl Finset.univ) =
      (vmat hD hls0 d Finset.univ).comap (T.E.map (eι.vertexMap Finset.univ)) :=
    tmat_comap T hD hls0 _ _ _ (eι.vertexMap_initIncl Finset.univ)
  have hm2 : tmat T hD hls0 (dz.initIncl Finset.univ) =
      (vmat hD hls0 d s).comap (T.E.map ρs) :=
    tmat_comap T hD hls0 _ _ _ hρs
  refine ⟨f, fun k h => ?_, fun k hk => ?_, fun k k' hkk => ?_, fun Q => ?_⟩
  · have hφ : (dz.incl (Finset.subset_univ (x k).1)).trans ρs =
        (eι.vertexMap (x k).1).trans (d.incl h) := by
      ext p
      exact Subtype.ext (hagree p.1 (p.2.mono h))
    rw [hf, hg, ← hz k, map_map, map_map, hφ]
  · have hsub : (x k).1 ∩ s ⊆ s := Finset.inter_subset_right
    have hrs : (x k).1 ∩ s ⊂ s := Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq => hk (by
      rw [← heq]
      exact Finset.inter_subset_left)⟩
    let ρv : dz.Vertex (x k).1 ↪o d.Vertex ((x k).1 ∩ s) :=
      TiledOrders.vRestrict ρ (fun p hp i hi =>
        Finset.subset_inter (hp i (htile p i hi).1) (htile p i hi).2)
    have hv1 : (dz.initIncl (x k).1).trans ρv = d.initIncl ((x k).1 ∩ s) := by
      ext j
      exact Subtype.ext (hinit j)
    have hv2 : ρv.trans (d.incl (le_of_lt hrs)) =
        (dz.incl (Finset.subset_univ (x k).1)).trans ρs := by
      ext p
      rfl
    have hzE : z k ∈ (tmat T hD hls0 (dz.initIncl (x k).1)).E := by
      rw [tmat_comap T hD hls0 _ _ _ (eι.vertexMap_initIncl (x k).1),
        _root_.Matroid.comap_ground_eq, Set.mem_preimage, hz k]
      exact hE k
    rw [tmat_comap T hD hls0 _ _ _ hv1, _root_.Matroid.comap_ground_eq, Set.mem_preimage] at hzE
    refine ⟨(x k).1 ∩ s, hrs, T.E.map ρv (z k), hzE, ?_⟩
    rw [hf, hg, map_map, map_map, hv2]
  · rw [htop k, htop k'] at hkk
    have hgk := (T.E.map (eι.vertexMap Finset.univ)).injective hkk
    rw [hf, hf, hgk]
  · have h1 : topE d '' (x '' Q) = T.E.map (eι.vertexMap Finset.univ) '' (g '' Q) := by
      rw [Set.image_image, Set.image_image]
      exact Set.image_congr (fun k _ => htop k)
    have h2 : f '' Q = T.E.map ρs '' (g '' Q) := by
      rw [Set.image_image]
      exact Set.image_congr (fun k _ => hf k)
    rw [h1, h2, ← Matroid.indep_comap_image (T.E.map (eι.vertexMap Finset.univ)).injective,
      ← Matroid.indep_comap_image (T.E.map ρs).injective, ← hm1, ← hm2]

/-- **Joint independence of the pieces** (aec.tex 4408-4410). Finitely many points of pieces are
jointly independent in the top vertex. By strong induction on the family: the move into the
largest vertex `s` of the family keeps the points of `H_s` in place and sends every other point
into a proper lower point set of `s`, where the remaining points are independent by induction;
`H_s` is independent over the relative span of `s`. -/
theorem joint_indep {μ : Cardinal.{u}} (hd : d.IsAt μ) (hμ : ℵ₀ ≤ μ) (P : Finset (Elt d))
    (hP : ∀ e ∈ P, e.2 ∈ tpiece hD hls0 d e.1) :
    (vmat hD hls0 d Finset.univ).Indep (topE d '' (P : Set (Elt d))) := by
  classical
  induction P using Finset.strongInduction with
  | H P ih =>
    rcases P.eq_empty_or_nonempty with hP0 | hne
    · rw [hP0, Finset.coe_empty, Set.image_empty]
      exact _root_.Matroid.empty_indep _
    obtain ⟨⟨s, y₀⟩, he₀, hmax⟩ := P.exists_max_image (fun e => e.1.card) hne
    obtain ⟨f, hfa, hfb, -, hfd⟩ := transfer d hD hls0 hd hμ s (Subtype.val : ↥P → Elt d)
      (fun k => tpiece_subset_E hD hls0 d _ (hP k.1 k.2))
    have hU : (Subtype.val : ↥P → Elt d) '' Set.univ = (P : Set (Elt d)) := by
      ext e
      constructor
      · rintro ⟨k, -, rfl⟩
        exact k.2
      · intro he
        exact ⟨⟨e, he⟩, Set.mem_univ _, rfl⟩
    rw [← hU, hfd]
    have hold : (vmat hD hls0 d s).Indep (f '' {k : ↥P | k.1.1 ≠ s}) := by
      rw [← hfd]
      have hfil : (Subtype.val : ↥P → Elt d) '' {k : ↥P | k.1.1 ≠ s} =
          ((P.filter fun e => e.1 ≠ s : Finset (Elt d)) : Set (Elt d)) := by
        ext e
        constructor
        · rintro ⟨k, hk, rfl⟩
          exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨k.2, hk⟩)
        · intro he
          rw [Finset.mem_coe, Finset.mem_filter] at he
          exact ⟨⟨e, he.1⟩, he.2, rfl⟩
      rw [hfil]
      exact ih _ (Finset.filter_ssubset.mpr ⟨⟨s, y₀⟩, he₀, fun h => h rfl⟩)
        (fun e he => hP e (Finset.mem_of_mem_filter e he))
    have hold_sub : f '' {k : ↥P | k.1.1 ≠ s} ⊆ lowerCl hD hls0 d s := by
      rintro _ ⟨k, hk, rfl⟩
      have hk' : k.1.1 ≠ s := hk
      refine lowerPts_subset_cl hD hls0 d s (hfb k fun h => hk' ?_)
      exact (Finset.eq_of_subset_of_card_le h (hmax k.1 k.2)).symm
    have hnew : ((vmat hD hls0 d s).contract (lowerCl hD hls0 d s)).Indep
        (f '' {k : ↥P | k.1.1 = s}) := by
      refine (tpiece_isBase hD hls0 d s).indep.subset ?_
      rintro _ ⟨⟨⟨r, y⟩, hk⟩, hr, rfl⟩
      change r = s at hr
      subst hr
      have hy := hP _ hk
      rw [hfa ⟨⟨_, y⟩, hk⟩ (Finset.Subset.refl _), map_incl_self]
      exact hy
    refine (AEC.Matroid.indep_union_of_contract_indep hold hold_sub
      (lowerCl_subset hD hls0 d s) hnew).subset ?_
    rintro _ ⟨k, -, rfl⟩
    by_cases hks : k.1.1 = s
    · exact Or.inl ⟨k, hks, rfl⟩
    · exact Or.inr ⟨k, hks, rfl⟩

/-- A point of the piece `H_s` is not identified in the top vertex with a point of a vertex not
above `s`: the move into `s` sends the latter into a proper lower point set of `s`, which lies in
the relative span that `H_s` avoids. -/
theorem topE_ne {μ : Cardinal.{u}} (hd : d.IsAt μ) (hμ : ℵ₀ ≤ μ) {s t : Finset (Fin n)}
    (hst : ¬ s ⊆ t) {y : (T.E.obj (d.Vertex s)).carrier} (hy : y ∈ tpiece hD hls0 d s)
    {y' : (T.E.obj (d.Vertex t)).carrier} (hy' : y' ∈ (vmat hD hls0 d t).E) :
    topE d ⟨s, y⟩ ≠ topE d ⟨t, y'⟩ := by
  intro heq
  obtain ⟨f, hfa, hfb, hfc, -⟩ := transfer d hD hls0 hd hμ s
    (fun b : Bool => cond b (⟨s, y⟩ : Elt d) ⟨t, y'⟩)
    (fun b => by cases b; exacts [hy', tpiece_subset_E hD hls0 d s hy])
  have ha : f true = T.E.map (d.incl (Finset.Subset.refl s)) y := hfa true (Finset.Subset.refl s)
  rw [map_incl_self] at ha
  have hb : f false ∈ lowerPts hD hls0 d s := hfb false hst
  have hc : f true = f false := hfc true false heq
  have hyl : y ∈ lowerPts hD hls0 d s := by
    rw [← ha, hc]
    exact hb
  exact (tpiece_subset hD hls0 d s hy).2 (lowerPts_subset_cl hD hls0 d s hyl)

/-- Distinct pieces have disjoint images in the top vertex (aec.tex 4410). -/
theorem pieces_disjoint {μ : Cardinal.{u}} (hd : d.IsAt μ) (hμ : ℵ₀ ≤ μ)
    {s t : Finset (Fin n)} (hne : s ≠ t) :
    Disjoint (T.E.map (d.incl (Finset.subset_univ s)) '' tpiece hD hls0 d s)
      (T.E.map (d.incl (Finset.subset_univ t)) '' tpiece hD hls0 d t) := by
  rw [Set.disjoint_left]
  rintro _ ⟨y, hy, rfl⟩ ⟨y', hy', heq⟩
  by_cases hst : s ⊆ t
  · have hts : ¬ t ⊆ s := fun h => hne (Finset.Subset.antisymm hst h)
    exact topE_ne d hD hls0 hd hμ hts hy' (tpiece_subset_E hD hls0 d s hy) heq
  · exact topE_ne d hD hls0 hd hμ hst hy (tpiece_subset_E hD hls0 d t hy') heq.symm

/-- Finite sets of points of the pieces in the top vertex are finitely independent. -/
theorem piece_indep {μ : Cardinal.{u}} (hd : d.IsAt μ) (hμ : ℵ₀ ≤ μ)
    (F : Set (T.E.obj (d.Vertex Finset.univ)).carrier) (hF : F.Finite)
    (hsub : F ⊆ {y | ∃ s, ∃ _ : s ∈ L, ∃ z, z ∈ tpiece hD hls0 d s ∧
      T.E.map (d.incl (Finset.subset_univ s)) z = y}) :
    pointIndep D (T.E.obj (d.Vertex Finset.univ)) (tcopy T (d.initIncl Finset.univ)) F := by
  have hsub' : F ⊆ topE d '' {e : Elt d | e.2 ∈ tpiece hD hls0 d e.1} := by
    intro y hy
    obtain ⟨s, -, z, hz, rfl⟩ := hsub hy
    exact ⟨⟨s, z⟩, hz, rfl⟩
  obtain ⟨G, hGsub, hGfin, hGF⟩ :=
    (Set.exists_subset_image_finite_and (p := fun G => G = F)).mp ⟨F, hsub', hF, rfl⟩
  have hGF' : topE d '' G = F := hGF
  have hind := joint_indep d hD hls0 hd hμ hGfin.toFinset
    (fun e he => hGsub ((Set.Finite.mem_toFinset hGfin).mp he))
  rw [Set.Finite.coe_toFinset, hGF'] at hind
  have h' : PointIndepSet D (T.E.obj (d.Vertex Finset.univ))
      (tcopy T (d.initIncl Finset.univ)) F := hind
  exact h'.2 F subset_rfl hF

/-- The images in `X_t` of the pieces `H_s`, `s ≤ t` active. -/
def piecesBelow (t : Finset (Fin n)) : Set (T.E.obj (d.Vertex t)).carrier :=
  {y | ∃ s, ∃ _ : s ∈ L, ∃ hst : s ⊆ t, ∃ z, z ∈ tpiece hD hls0 d s ∧ T.E.map (d.incl hst) z = y}

theorem piecesBelow_subset (t : Finset (Fin n)) :
    piecesBelow d hD hls0 t ⊆ (vmat hD hls0 d t).E := by
  rintro _ ⟨s, -, hst, z, hz, rfl⟩
  exact map_incl_mem hD hls0 d hst (tpiece_subset_E hD hls0 d s hz)

theorem piecesBelow_mono {u t : Finset (Fin n)} (h : u ⊆ t) :
    T.E.map (d.incl h) '' piecesBelow d hD hls0 u ⊆ piecesBelow d hD hls0 t := by
  rintro _ ⟨_, ⟨s, hs, hsu, z, hz, rfl⟩, rfl⟩
  exact ⟨s, hs, hsu.trans h, z, hz, by rw [map_map, incl_trans]⟩

theorem map_mem_closure {r t : Finset (Fin n)} (h : r ⊆ t) {S : Set (T.E.obj (d.Vertex r)).carrier}
    {z : (T.E.obj (d.Vertex r)).carrier} (hz : z ∈ (vmat hD hls0 d r).closure S) :
    T.E.map (d.incl h) z ∈ (vmat hD hls0 d t).closure (T.E.map (d.incl h) '' S) := by
  rw [vmat_comap hD hls0 d h] at hz
  exact Matroid.image_closure_comap _ _ S ⟨z, hz, rfl⟩

/-- **Spanning** (aec.tex 4410 "every P(X_s) is spanned by the pieces below s"). By strong
induction on `t`: an active `t` is spanned by `H_t` together with its relative span, which is
spanned by the pieces below the proper lower vertices; an inactive `t` is the image of its largest
active lower vertex. -/
theorem E_subset_closure_pieces (hL : Admissible n L) (t : Finset (Fin n)) :
    (vmat hD hls0 d t).E ⊆ (vmat hD hls0 d t).closure (piecesBelow d hD hls0 t) := by
  induction t using Finset.strongInduction with
  | H t ih =>
    obtain ⟨u, hu⟩ := hL.exists_largest t
    by_cases hut : u = t
    · have htL : t ∈ L := hut ▸ hu.1
      refine (E_subset_closure hD hls0 d t).trans
        ((vmat hD hls0 d t).closure_subset_closure_of_subset_closure ?_)
      rintro y (hy | hy)
      · exact (vmat hD hls0 d t).subset_closure _ (piecesBelow_subset d hD hls0 t)
          ⟨t, htL, Finset.Subset.refl t, y, hy, map_incl_self d _ y⟩
      · refine (vmat hD hls0 d t).closure_subset_closure_of_subset_closure ?_ hy
        rintro _ ⟨r, hrt, z, hz, rfl⟩
        exact (vmat hD hls0 d t).closure_subset_closure
          (piecesBelow_mono d hD hls0 (le_of_lt hrt))
          (map_mem_closure d hD hls0 (le_of_lt hrt) (ih r hrt hz))
    · have hut' : u ⊂ t := Finset.ssubset_iff_subset_ne.mpr ⟨hu.2.1, hut⟩
      let g' : d.Vertex t ↪o d.Vertex u :=
        TiledOrders.vRestrict (OrderIso.refl d.Pos).toOrderEmbedding
          (fun p hp i hi => hu.2.2 i.1 i.2 (hp i hi))
      have hg : g'.trans (d.incl hu.2.1) = d.incl (Finset.Subset.refl t) := by
        ext p
        rfl
      have hsurj : ∀ x, T.E.map (d.incl hu.2.1) (T.E.map g' x) = x := by
        intro x
        rw [map_map, hg, map_incl_self]
      intro x hx
      have hx' : T.E.map g' x ∈ (vmat hD hls0 d u).E := by
        rw [vmat_comap hD hls0 d hu.2.1, _root_.Matroid.comap_ground_eq, Set.mem_preimage, hsurj]
        exact hx
      rw [← hsurj x]
      exact (vmat hD hls0 d t).closure_subset_closure (piecesBelow_mono d hD hls0 hu.2.1)
        (map_mem_closure d hD hls0 hu.2.1 (ih u hut' hx'))

/-- The point set of `X_t` is the point closure of the pieces below `t`. -/
theorem span_eq (hL : Admissible n L) (t : Finset (Fin n)) :
    {x | InPointSet D (T.E.obj (d.Vertex t)) (tcopy T (d.initIncl t)) x} =
      PointClosureOf (pointIndep D (T.E.obj (d.Vertex t)) (tcopy T (d.initIncl t)))
        (piecesBelow d hD hls0 t) := by
  rw [pointClosureOf_pointIndep D hD _ _ (tobj_mem T (d.initIncl t)),
    ← infra_pm_closure K D hD (T.E.obj (d.Vertex t)) (tcopy T (d.initIncl t))
      (tobj_mem T (d.initIncl t)) (tcopy_strong T (d.initIncl t)) (tobj_card T (d.initIncl t))
      hls0 (piecesBelow_subset d hD hls0 t)]
  exact Set.Subset.antisymm (E_subset_closure_pieces d hD hls0 hL t)
    ((vmat hD hls0 d t).closure_subset_ground _)

/-! ### The tiled system and its presentation -/

omit [CategoricalUnbounded K] in
/-- Every vertex contains the buffers, so has size at least `μ` (aec.tex 4406). -/
theorem vertex_card_ge (hL : Admissible n L) {μ : Cardinal.{u}} (hd : d.IsAt μ)
    (s : Finset (Fin n)) : μ ≤ #(d.Vertex s) := by
  let i : SlotLabel σ := ⟨∅, hL.empty_mem⟩
  let b : d.buffer i → d.Vertex s := fun y => ⟨TiledOrders.Pos.buf i y, fun _ h => by cases h⟩
  rw [← (hd.2 i).2.2.2]
  exact mk_le_of_injective (f := b) fun _ _ h => TiledOrders.Pos.buf_injective i
    (congrArg (fun q : d.Vertex s => q.1) h)


/-- **The tiled system** (aec.tex 4406-4410): the vertices `X_s = E(I_s)` with the literal
inclusions, the point structure of Theorem 10.5 through the copy of `M₀` on the initial order,
and the pieces `H_s`. -/
noncomputable def tsys (hL : Admissible n L) (μ : Cardinal.{u}) : GeometricSystem K n L where
  admissible := hL
  level := μ
  vertex s := T.E.obj (d.Vertex s)
  inK s := tobj_mem T (d.initIncl s)
  le h := T.E.map (d.incl h)
  le_strong _ := T.E.map_strong _
  le_refl s := by
    show T.E.map (d.incl (Finset.Subset.refl s)) = _
    rw [incl_self d, T.E.map_id]
  le_trans hst htu := by
    show T.E.map (d.incl (hst.trans htu)) = (T.E.map (d.incl htu)).comp (T.E.map (d.incl hst))
    rw [← incl_trans d hst htu, T.E.map_comp]
  indep t := pointIndep D (T.E.obj (d.Vertex t)) (tcopy T (d.initIncl t))
  inP t := {x | InPointSet D (T.E.obj (d.Vertex t)) (tcopy T (d.initIncl t)) x}
  piece s _ := tpiece hD hls0 d s
  pieceRank s _ := #(tpiece hD hls0 d s)
  piece_card _ _ := rfl
  span t := span_eq d hD hls0 hL t

/-- The tiled system is pointed by the copies of `M₀` through the initial order ("coherence gives
the required strong inclusion of M_0", aec.tex 4406), with disjoint and jointly independent
pieces (aec.tex 4410). -/
noncomputable def tsysP (hL : Admissible n L) {μ : Cardinal.{u}} (hd : d.IsAt μ) (hμ : ℵ₀ ≤ μ)
    (hbig : D.diagramBound ≤ μ) :
    (tsys d hD hls0 hL μ).IsPointed D where
  copy t := tcopy T (d.initIncl t)
  copy_strong t := tcopy_strong T (d.initIncl t)
  copy_delta t := D.Delta_strong _ _ _ _ (K.strong_mem_cod _ T.copy_strong)
    (tobj_mem T (d.initIncl t)) (T.E.map_strong _) T.copy_delta
  copy_comm h := (tcopy_trans T _ _).trans (congrArg (tcopy T) (initIncl_incl d h))
  inP_eq _ := rfl
  indep_eq _ _ := Iff.rfl
  piece_disjoint _ _ _ _ hne := TiledSys.pieces_disjoint d hD hls0 hd hμ hne
  piece_indep F hF hsub := TiledSys.piece_indep d hD hls0 hd hμ F hF hsub
  root_diagram := T.toPlacement.hasDiagram_extend (T.copy_diagram inferInstance) (d.initIncl ∅)
    (R := Σₗ i : SlotLabel σ, (d.buffer i ⊕ₗ d.tile i))
    (OrderEmbedding.subtype (d.Retained ∅)) (fun _ => rfl)
    ((hbig.trans (vertex_card_ge d hL hd ∅)).trans T.E.card_lower)

/-- The tiled orders present the tiled system, through the identity of the vertices. -/
noncomputable def tsysPres (hL : Admissible n L) {μ : Cardinal.{u}} (hd : d.IsAt μ)
    (hμ : ℵ₀ ≤ μ) (hbig : D.diagramBound ≤ μ) : TiledPresentation T d (tsysP d hD hls0 hL hd hμ
      hbig) where
  iso _ := Language.Equiv.refl K.τ _
  comm _ _ := rfl
  pointed _ _ := rfl

theorem tsys_large (hL : Admissible n L) (μ : Cardinal.{u}) :
    (tsys d hD hls0 hL μ).LargeVertices D :=
  fun t => tobj_card T (d.initIncl t)

/-- The piece `H_s` is a relative basis of the tiled system at `s` (aec.tex 4408 "Choose a
relative basis H_s of P(X_s) over the union of its proper lower P-sets"). -/
theorem tsys_isRelBasis (hL : Admissible n L) {μ : Cardinal.{u}} (hd : d.IsAt μ) (hμ : ℵ₀ ≤ μ)
    (hbig : D.diagramBound ≤ μ)
    (s : Finset (Fin n)) : (tsys d hD hls0 hL μ).IsRelBasis s (tpiece hD hls0 d s) := by
  have hR : RelativeSpan K (tsys d hD hls0 hL μ) s = lowerCl hD hls0 d s :=
    (tsys d hD hls0 hL μ).relativeSpan_eq_closure hD hls0 (tsysP d hD hls0 hL hd hμ hbig)
      (tsys_large d hD hls0 hL μ) s
  refine ⟨((tsysP d hD hls0 hL hd hμ hbig).indepOver_iff hD hls0 (tsys_large d hD hls0 hL μ) s
    _).mpr ?_, ?_⟩
  · rw [hR]
    exact (tpiece_isBase hD hls0 d s).indep
  · rw [hR, (tsysP d hD hls0 hL hd hμ hbig).pcl_eq hD hls0 (tsys_large d hD hls0 hL μ) s
      (Set.union_subset (tpiece_subset_E hD hls0 d s) (lowerCl_subset hD hls0 d s))]
    exact Set.Subset.antisymm (E_subset_closure hD hls0 d s)
      ((vmat hD hls0 d s).closure_subset_ground _)

omit [CategoricalUnbounded K] in
/-- The vertex models have size `μ` (aec.tex 4406 "All I_s have size µ, since they contain all
buffers. The models have size µ"). -/
theorem tobj_card_eq (hL : Admissible n L) {μ : Cardinal.{u}} (hd : d.IsAt μ) (hμ : ℵ₀ ≤ μ)
    (hJ : #T.J₀ ≤ μ) (hls : ls K ≤ μ) (s : Finset (Fin n)) :
    Model.card (T.E.obj (d.Vertex s)) = μ := by
  refine le_antisymm ?_ ((vertex_card_ge d hL hd s).trans T.E.card_lower)
  calc Model.card (T.E.obj (d.Vertex s)) ≤ #(d.Vertex s) + T.E.ell := T.E.card_upper
    _ ≤ μ := add_le_of_le hμ (d.vertex_card_le hd hμ hJ s) (T.E.ell_eq ▸ hls)

end TiledSys

end
end AEC
