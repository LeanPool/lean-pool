/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section11.TiledIsomorphism
public import LeanPool.AbstractElementaryCategoricity.Section3.Results

/-!
# Joint support records for tiled systems

A slot record records equality, order and all occupied cuts. Joint records keep
the tuple indices and term labels fixed, and refer to shared buffer/tile indices
across vertices. The initial positions are named literally.
-/

@[expose] public section

namespace AEC

universe u
open Cardinal

/-- The equality, strict order, and occupied-cut data for positions in one slot. -/
structure SlotRecord (ι : Type u) where
  /-- The equality relation recorded between support positions. -/
  eq : ι → ι → Prop
  /-- The strict order recorded between support positions. -/
  lt : ι → ι → Prop
  /-- Which cuts between sets of support positions are occupied in the slot. -/
  occupied : Set ι → Set ι → Prop

/-- Whether a placement has the equalities, inequalities, and occupied cuts of a slot record. -/
def SlotRecord.Realizes {ι I : Type u} [LinearOrder I] (r : SlotRecord ι)
    (p : ι → I) : Prop :=
  (∀ i j, r.eq i j ↔ p i = p j) ∧
  (∀ i j, r.lt i j ↔ p i < p j) ∧
  ∀ l h, r.occupied l h ↔ Occupied (p '' l) (p '' h)

/-- Extract the slot record of a family of actual positions. -/
def SlotRecord.ofPlacement {ι I : Type u} [LinearOrder I] (p : ι → I) : SlotRecord ι :=
  ⟨fun i j => p i = p j, fun i j => p i < p j,
    fun l h => Occupied (p '' l) (p '' h)⟩

theorem SlotRecord.realizes_ofPlacement {ι I : Type u} [LinearOrder I] (p : ι → I) :
    (SlotRecord.ofPlacement p).Realizes p :=
  ⟨fun _ _ => Iff.rfl, fun _ _ => Iff.rfl, fun _ _ => Iff.rfl⟩

theorem SlotRecord.exists_orderIso {ι I : Type u} [LinearOrder I]
    (r : SlotRecord ι) (δ : Ordinal.{u}) (θ : Cardinal.{u})
    (hδ : Order.IsSuccLimit δ) (hθ : ℵ₀ ≤ θ) (hcf : θ < Ordinal.cof δ)
    (hι : #ι ≤ θ) (e : HOrder δ ≃o I)
    (p q : ι → I) (hp : r.Realizes p) (hq : r.Realizes q) :
    ∃ f : I ≃o I, ∀ i, f (p i) = q i := by
  let x : ULift.{u + 1} ι → HOrder δ := fun i => e.symm (p i.down)
  let y : ULift.{u + 1} ι → HOrder δ := fun i => e.symm (q i.down)
  have hdiag : SameOrderDiagram x y := by
    constructor
    · intro i j
      change e.symm (p i.down) = e.symm (p j.down) ↔
        e.symm (q i.down) = e.symm (q j.down)
      simp only [e.symm.injective.eq_iff]
      exact (hp.1 _ _).symm.trans (hq.1 _ _)
    · intro i j
      change e.symm (p i.down) < e.symm (p j.down) ↔
        e.symm (q i.down) < e.symm (q j.down)
      simp only [e.symm.lt_iff_lt]
      exact (hp.2.1 _ _).symm.trans (hq.2.1 _ _)
  have himg (z : ι → I) (s : Set (ULift.{u + 1} ι)) :
      (fun i => e.symm (z i.down)) '' s = e.symm '' (z '' (ULift.down '' s)) := by
    simp only [Set.image_image]
  have hocc : SameSlotOccupancy x y := by
    intro l h _ _
    change Occupied ((fun i => e.symm (p i.down)) '' l)
      ((fun i => e.symm (p i.down)) '' h) ↔
      Occupied ((fun i => e.symm (q i.down)) '' l)
        ((fun i => e.symm (q i.down)) '' h)
    rw [himg, himg, himg, himg]
    rw [← occupied_orderIso e.symm, ← occupied_orderIso e.symm]
    exact (hp.2.2 _ _).symm.trans (hq.2.2 _ _)
  have hi : #(ULift.{u + 1} ι) ≤ lift.{u + 1} θ := by
    rw [mk_uLift]
    exact lift_le.mpr hι
  obtain ⟨f, hf⟩ := (theorem_3_5 δ θ hδ hθ (lift_lt.mpr hcf) hi x y).mp ⟨hdiag, hocc⟩
  refine ⟨e.symm.trans (f.trans e), fun i => ?_⟩
  change e (f (e.symm (p i))) = q i
  have h := hf ⟨i⟩
  change f (e.symm (p i)) = e.symm (q i) at h
  rw [h, OrderIso.apply_symm_apply]

variable {K : AbstractElementaryClass.{u}} {D : MinimalData K}
  (T : PointedOrderTemplate D) {n : ℕ} {L : Set (Finset (Fin n))}
  (σ : ActiveLabel L ↪ ℕ)

/-- The labels and slotwise support records specifying a tuple in a tiled presentation. -/
structure TiledRecord where
  /-- The coordinate index type of the recorded tuple. -/
  index : Type u
  /-- The face at which each recorded coordinate is realized. -/
  vertex : index → Finset (Fin n)
  /-- The term label representing a coordinate. -/
  label : index → T.E.lab
  /-- The positions of the record in each buffer slot. -/
  bufferIndex : SlotLabel σ → Type u
  /-- The positions of the record in each tile slot. -/
  tileIndex : SlotLabel σ → Type u
  /-- The comparison data on the recorded positions of each buffer. -/
  bufferRecord : ∀ i, SlotRecord (bufferIndex i)
  /-- The comparison data on the recorded positions of each tile. -/
  tileRecord : ∀ i, SlotRecord (tileIndex i)
  /-- The slot and position selected by each argument of each labeled term. -/
  arg : ∀ j, Fin (T.E.arity (label j)) →
    T.J₀ ⊕ (Σ i, bufferIndex i ⊕ tileIndex i)

namespace TiledRecord

variable {T σ} (r : TiledRecord T σ) {d : TiledOrders T.J₀ σ}

/-- Assemble the slotwise placements into the ordered arguments of the tuple terms. -/
def place (b : ∀ i, r.bufferIndex i → d.buffer i)
    (t : ∀ i, r.tileIndex i → d.tile i) :
    T.J₀ ⊕ (Σ i, r.bufferIndex i ⊕ r.tileIndex i) → d.Pos
  | .inl j => TiledOrders.Pos.init j
  | .inr ⟨i, .inl k⟩ => TiledOrders.Pos.buf i (b i k)
  | .inr ⟨i, .inr k⟩ => TiledOrders.Pos.til i (t i k)

/-- A slotwise placement and corresponding term positions realizing a record in actual tiled
orders. -/
structure Realization (d : TiledOrders T.J₀ σ) where
  /-- The realized support positions in each buffer. -/
  buffer : ∀ i, r.bufferIndex i → d.buffer i
  /-- The realized support positions in each tile. -/
  tile : ∀ i, r.tileIndex i → d.tile i
  buffer_realizes : ∀ i, (r.bufferRecord i).Realizes (buffer i)
  tile_realizes : ∀ i, (r.tileRecord i).Realizes (tile i)
  /-- The assembled term arguments in the appropriate vertex order of each coordinate. -/
  pos : ∀ j, Fin (T.E.arity (r.label j)) → d.Vertex (r.vertex j)
  increasing : ∀ j, StrictMono (pos j)
  arg_eq : ∀ j k, (pos j k).val = r.place buffer tile (r.arg j k)

/-- Preserve a chosen record under a single tiled embedding. There is no claim
that independent choices of canonical records commute with the embedding. -/
def Realization.map {d' : TiledOrders T.J₀ σ} (a : r.Realization d)
    (e : TiledOrders.Embedding d d')
    (hb : ∀ i (l h : Set (r.bufferIndex i)),
      Occupied (a.buffer i '' l) (a.buffer i '' h) ↔
        Occupied ((fun k => e.onBuffer i (a.buffer i k)) '' l)
          ((fun k => e.onBuffer i (a.buffer i k)) '' h))
    (ht : ∀ i (l h : Set (r.tileIndex i)),
      Occupied (a.tile i '' l) (a.tile i '' h) ↔
        Occupied ((fun k => e.onTile i (a.tile i k)) '' l)
          ((fun k => e.onTile i (a.tile i k)) '' h)) : r.Realization d' where
  buffer i k := e.onBuffer i (a.buffer i k)
  tile i k := e.onTile i (a.tile i k)
  buffer_realizes i := ⟨fun j k => (a.buffer_realizes i).1 j k |>.trans
      (e.onBuffer i).injective.eq_iff.symm,
    fun j k => (a.buffer_realizes i).2.1 j k |>.trans (e.onBuffer i).lt_iff_lt.symm,
    fun l h => ((a.buffer_realizes i).2.2 l h).trans (hb i l h)⟩
  tile_realizes i := ⟨fun j k => (a.tile_realizes i).1 j k |>.trans
      (e.onTile i).injective.eq_iff.symm,
    fun j k => (a.tile_realizes i).2.1 j k |>.trans (e.onTile i).lt_iff_lt.symm,
    fun l h => ((a.tile_realizes i).2.2 l h).trans (ht i l h)⟩
  pos j k := e.vertexMap (r.vertex j) (a.pos j k)
  increasing j := (e.vertexMap (r.vertex j)).strictMono.comp (a.increasing j)
  arg_eq j k := by
    change e.posMap (a.pos j k).val = _
    rw [a.arg_eq]
    rcases r.arg j k with x | ⟨i, x | x⟩ <;> rfl


/-- Equal joint records in Hausdorff-order presentations give one actual system
isomorphism matching the tuple with its original indexing. -/
theorem exists_matching_arrows {X : GeometricSystem K n L} {PX : X.IsPointed D}
    (pX : TiledPresentation T d PX) {μ : Cardinal.{u}}
    (ha : Prop116Arrows T n L μ μ) (hd : d.IsAt μ)
    (δ : Ordinal.{u}) (θ : Cardinal.{u})
    (hδ : Order.IsSuccLimit δ) (hθ : ℵ₀ ≤ θ) (hcf : θ < Ordinal.cof δ)
    (eb : ∀ i, HOrder δ ≃o d.buffer i) (et : ∀ i, HOrder δ ≃o d.tile i)
    (hb : ∀ i, #(r.bufferIndex i) ≤ θ) (ht : ∀ i, #(r.tileIndex i) ≤ θ)
    (a c : r.Realization d) :
    ∃ (f g : PointedSystemMap PX PX),
      (∀ s x, g.onVertex s (f.onVertex s x) = x) ∧
      (∀ s x, f.onVertex s (g.onVertex s x) = x) ∧
      ∀ j, f.onVertex (r.vertex j)
        ((pX.iso (r.vertex j)).symm (T.E.realize ⟨r.label j, a.pos j, a.increasing j⟩)) =
        (pX.iso (r.vertex j)).symm (T.E.realize ⟨r.label j, c.pos j, c.increasing j⟩) := by
  classical
  choose b hbm using fun i => (r.bufferRecord i).exists_orderIso δ θ hδ hθ hcf
    (hb i) (eb i) (a.buffer i) (c.buffer i) (a.buffer_realizes i) (c.buffer_realizes i)
  choose t htm using fun i => (r.tileRecord i).exists_orderIso δ θ hδ hθ hcf
    (ht i) (et i) (a.tile i) (c.tile i) (a.tile_realizes i) (c.tile_realizes i)
  apply pX.exists_inverse_arrows_matching pX ha ha hd hd b t
    r.vertex r.label a.pos c.pos a.increasing c.increasing
  intro j k
  apply Subtype.ext
  change (TiledOrders.Embedding.ofSlotIso b t).posMap (a.pos j k).val = (c.pos j k).val
  rw [a.arg_eq, c.arg_eq]
  rcases r.arg j k with x | ⟨i, x | x⟩
  · rfl
  · change TiledOrders.Pos.buf i (b i (a.buffer i x)) = TiledOrders.Pos.buf i (c.buffer i x)
    rw [hbm]
  · change TiledOrders.Pos.til i (t i (a.tile i x)) = TiledOrders.Pos.til i (c.tile i x)
    rw [htm]

end TiledRecord

/-- A small palette for a fixed tuple index type. Slot indices are subsets of the
term occurrences, so the palette does not mention a receiving order or level. -/
structure TiledRecordCode (ι : Type u) where
  /-- The coded face of each tuple coordinate. -/
  vertex : ι → Finset (Fin n)
  /-- The coded term label of each tuple coordinate. -/
  label : ι → T.E.lab
  /-- The argument indices coded as positions in each buffer. -/
  bufferIndex : SlotLabel σ → Set (Σ j, Fin (T.E.arity (label j)))
  /-- The argument indices coded as positions in each tile. -/
  tileIndex : SlotLabel σ → Set (Σ j, Fin (T.E.arity (label j)))
  /-- The comparison data recovered on the coded buffer arguments. -/
  bufferRecord : ∀ i, SlotRecord (bufferIndex i)
  /-- The comparison data recovered on the coded tile arguments. -/
  tileRecord : ∀ i, SlotRecord (tileIndex i)
  /-- The assignment of each coded argument to its recorded slot and position. -/
  arg : ∀ j, Fin (T.E.arity (label j)) →
    T.J₀ ⊕ (Σ i, bufferIndex i ⊕ tileIndex i)

/-- Interpret the coded slot indices and arguments as a tiled record. -/
def TiledRecordCode.toRecord {ι : Type u} (c : TiledRecordCode T σ ι) :
    TiledRecord T σ :=
  ⟨ι, c.vertex, c.label, fun i => c.bufferIndex i, fun i => c.tileIndex i,
    c.bufferRecord, c.tileRecord, c.arg⟩

theorem TiledRecordCode.index_bounds {ι : Type u} (c : TiledRecordCode T σ ι)
    {θ : Cardinal.{u}} (hθ : ℵ₀ ≤ θ) (hι : #ι ≤ θ) :
    (∀ i, #(c.toRecord.bufferIndex i) ≤ θ) ∧
      ∀ i, #(c.toRecord.tileIndex i) ≤ θ := by
  have hargs : #(Σ j, Fin (T.E.arity (c.label j))) ≤ θ := by
    let f : (Σ j, Fin (T.E.arity (c.label j))) → ι × ULift.{u} ℕ :=
      fun p => (p.1, ⟨p.2.val⟩)
    have hf : Function.Injective f := by
      rintro ⟨i, k⟩ ⟨j, l⟩ h
      have hij : i = j := congrArg Prod.fst h
      subst j
      have hkl : k = l := Fin.ext (congrArg (fun p => p.2.down) h)
      subst l
      rfl
    calc
      #(Σ j, Fin (T.E.arity (c.label j))) ≤ #(ι × ULift.{u} ℕ) :=
        Cardinal.mk_le_of_injective hf
      _ = #ι * ℵ₀ := by simp
      _ ≤ θ * θ := mul_le_mul' hι hθ
      _ = θ := Cardinal.mul_eq_self hθ
  exact ⟨fun _ => (Cardinal.mk_subtype_le _).trans hargs,
    fun _ => (Cardinal.mk_subtype_le _).trans hargs⟩

namespace TiledRecordOfTerms

variable {T σ} {d : TiledOrders T.J₀ σ} {ι : Type u}
  (v : ι → Finset (Fin n)) (lab : ι → T.E.lab)
  (xs : ∀ j, Fin (T.E.arity (lab j)) → d.Vertex (v j))

/-- The indices of arguments whose term positions lie in the indicated buffer. -/
def BufferIndex (i : SlotLabel σ) :=
  {p : Σ j, Fin (T.E.arity (lab j)) //
    ∃ b : d.buffer i, (xs p.1 p.2).val = TiledOrders.Pos.buf i b}

/-- The indices of arguments whose term positions lie in the indicated tile. -/
def TileIndex (i : SlotLabel σ) :=
  {p : Σ j, Fin (T.E.arity (lab j)) //
    ∃ t : d.tile i, (xs p.1 p.2).val = TiledOrders.Pos.til i t}

/-- Read a term argument coded in the buffer as its position in the buffer order. -/
noncomputable def buffer (i : SlotLabel σ) (p : BufferIndex v lab xs i) : d.buffer i :=
  Classical.choose p.property

/-- Read a term argument coded in the tile as its position in the tile order. -/
noncomputable def tile (i : SlotLabel σ) (p : TileIndex v lab xs i) : d.tile i :=
  Classical.choose p.property

/-- Duplicate occurrences remain linked by the slot equality relation. -/
noncomputable def code : TiledRecordCode T σ ι where
  vertex := v
  label := lab
  bufferIndex i := {p | ∃ b : d.buffer i, (xs p.1 p.2).val = TiledOrders.Pos.buf i b}
  tileIndex i := {p | ∃ t : d.tile i, (xs p.1 p.2).val = TiledOrders.Pos.til i t}
  bufferRecord i := SlotRecord.ofPlacement (buffer v lab xs i)
  tileRecord i := SlotRecord.ofPlacement (tile v lab xs i)
  arg j k :=
    match hp : (xs j k).val with
    | .inl x => .inl x
    | .inr ⟨i, .inl b⟩ => .inr ⟨i, .inl ⟨⟨j, k⟩, ⟨b, hp⟩⟩⟩
    | .inr ⟨i, .inr t⟩ => .inr ⟨i, .inr ⟨⟨j, k⟩, ⟨t, hp⟩⟩⟩

/-- Extract the tiled record of the specified term positions. -/
noncomputable def record : TiledRecord T σ := (code v lab xs).toRecord

/-- The realization of that record by the original families of increasing term positions. -/
noncomputable def realization (hx : ∀ j, StrictMono (xs j)) :
    (record v lab xs).Realization d where
  buffer := buffer v lab xs
  tile := tile v lab xs
  buffer_realizes i := SlotRecord.realizes_ofPlacement _
  tile_realizes i := SlotRecord.realizes_ofPlacement _
  pos := xs
  increasing := hx
  arg_eq j k := by
    change (xs j k).val =
      (record v lab xs).place (buffer v lab xs) (tile v lab xs) _
    dsimp only [record, code, TiledRecordCode.toRecord]
    split
    · assumption
    · exact Classical.choose_spec (show ∃ b, (xs j k).val = TiledOrders.Pos.buf _ b from ⟨_, ‹_›⟩)
    · exact Classical.choose_spec (show ∃ t, (xs j k).val = TiledOrders.Pos.til _ t from ⟨_, ‹_›⟩)

theorem index_bounds {θ : Cardinal.{u}} (hθ : ℵ₀ ≤ θ) (hι : #ι ≤ θ) :
    (∀ i, #((record v lab xs).bufferIndex i) ≤ θ) ∧
      ∀ i, #((record v lab xs).tileIndex i) ≤ θ :=
  (code v lab xs).index_bounds T σ hθ hι

end TiledRecordOfTerms
end AEC
