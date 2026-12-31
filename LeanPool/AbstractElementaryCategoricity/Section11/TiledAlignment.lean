/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section11.TiledOrbitBound

/-!
# One shrinking map for all tiles and buffers

Proposition 11.7 (`text.md:118`): unite the ordinal supports first, and use the same shrinking
of `H(β)` in every slot. The support-covering map is also the occupancy-preserving map.
Preservation below concerns every realization of a chosen record, not a choice of canonical
records made independently in the source and target.
-/

@[expose] public section

namespace AEC
section

universe u
open Cardinal Set

theorem shared_horder_shrink
    (θ a μ : Cardinal.{u}) (β : Ordinal.{u})
    (hθ : ℵ₀ ≤ θ) (ha : Order.succ θ ≤ a) (hμ : a < μ)
    (hβ : AdditivelyIndecomposable β) (hβcard : β.card = μ)
    (hcofβ : a < Ordinal.cof β)
    (Deltas : Set Ordinal.{u})
    (hspec : ∀ δ ∈ Deltas, AdditivelyIndecomposable δ ∧ δ.card = a ∧
      θ < Ordinal.cof δ ∧ δ < (Order.succ a).ord)
    (hcofinal : ∀ η : Ordinal.{u}, η < (Order.succ a).ord →
      ∃ δ ∈ Deltas, η ≤ δ)
    (S : Set β.ToType) (hS : #S ≤ a) :
    ∃ δ ∈ Deltas, δ.card = a ∧ θ < Ordinal.cof δ ∧
      ∃ φ : HOrder δ ↪o HOrder β,
        (∀ x : HOrder β,
          (∀ i ∈ hSupport x, Ordinal.ToType.mk (asIio i) ∈ S) →
          x ∈ Set.range φ) ∧
        ∀ {ι : Type u} (_hι : #ι ≤ θ) (xs : ι → HOrder δ) (lower upper : Set ι),
          Occupied (xs '' lower) (xs '' upper) ↔
            Occupied ((fun i => φ (xs i)) '' lower) ((fun i => φ (xs i)) '' upper) := by
  have haleph : ℵ₀ ≤ a := hθ.trans ((Order.lt_succ θ).le.trans ha)
  have hμβ : μ.ord ≤ β := by
    have h := Cardinal.ord_card_le β
    rwa [hβcard] at h
  have hβord : a.ord < β := (Cardinal.ord_lt_ord.mpr hμ).trans_le hμβ
  obtain ⟨T0, hST0, hT0card, hpat, _, _⟩ :=
    lemma_3_7 θ a β hθ ha hβord hcofβ S hS
  obtain ⟨δ, hδmem, hotp, hδind, hδcard, hδcof⟩ :=
    exists_profile_delta (θ := θ) haleph Deltas hspec hcofinal T0 hT0card
  obtain ⟨eT0, bT0, hbT0⟩ := exists_otp_embedding (β := β) (δ := δ) T0 hotp
  have hδlt : δ < β :=
    (hspec δ hδmem).2.2.2.trans_le
      ((Cardinal.ord_le_ord.mpr (Order.succ_le_of_lt hμ)).trans hμβ)
  obtain ⟨α, _, hαδ, hT0lt⟩ :=
    exists_segment_base haleph hcofβ hβ hδlt T0 hT0card
  obtain ⟨T, hT0T, ⟨eT⟩, hmem⟩ :=
    exists_extended_iso hδind α hαδ T0 hT0lt ⟨eT0, bT0, hbT0⟩
  have hpatT :
      ∀ {ι : Type u} (_hι : #ι ≤ θ) (p : ι → β.ToType), (∀ i, p i ∈ T) →
        ∀ {n : ℕ} (q : Fin n → β.ToType), ∃ q' : Fin n → β.ToType,
          (∀ k, q' k ∈ T) ∧ SameOrderDiagram (Sum.elim p q) (Sum.elim p q') :=
    extended_pattern (θ := θ) (β := β) (δ := δ)
      hθ hδcof α hαδ T0 hT0lt hpat T hmem
  let φ : HOrder δ ↪o HOrder β := horderPush (segmentPosition eT)
  refine ⟨δ, hδmem, hδcard, hδcof, φ, ?_, ?_⟩
  · intro x hx
    obtain ⟨w, hw⟩ := horder_supported_pull (segmentPosition eT) x (by
      intro g hg i hi
      have him : i ∈ hSupport x := by
        simp only [hSupport, Finset.mem_biUnion]
        exact ⟨g, hg, hi⟩
      exact segmentPosition_of_mem eT i (hT0T (hST0 (hx i him))))
    exact ⟨w, hw⟩
  · intro ι hι xs lower upper
    exact extended_occupancy T hpatT eT hθ hι xs lower upper

theorem softPush_occupied {δ β : Ordinal.{u}} {I J : Type u}
    [LinearOrder I] [LinearOrder J] (eδ : HOrder δ ≃o I) (eβ : HOrder β ≃o J)
    (φ : HOrder δ ↪o HOrder β) {θ : Cardinal.{u}}
    (hocc : ∀ {ι : Type u}, #ι ≤ θ → ∀ (xs : ι → HOrder δ) (l h : Set ι),
      Occupied (xs '' l) (xs '' h) ↔
        Occupied ((fun i => φ (xs i)) '' l) ((fun i => φ (xs i)) '' h))
    {ι : Type u} (hι : #ι ≤ θ) (xs : ι → I) (l h : Set ι) :
    Occupied (xs '' l) (xs '' h) ↔
      Occupied ((fun i => softPush eδ eβ φ (xs i)) '' l)
        ((fun i => softPush eδ eβ φ (xs i)) '' h) := by
  calc
    _ ↔ Occupied ((fun i => eδ.symm (xs i)) '' l) ((fun i => eδ.symm (xs i)) '' h) := by
      simpa only [Set.image_image] using occupied_orderIso eδ.symm (xs '' l) (xs '' h)
    _ ↔ Occupied ((fun i => φ (eδ.symm (xs i))) '' l)
        ((fun i => φ (eδ.symm (xs i))) '' h) := hocc hι _ l h
    _ ↔ _ := by
      change Occupied _ _ ↔
        Occupied ((fun i => eβ (φ (eδ.symm (xs i)))) '' l)
          ((fun i => eβ (φ (eδ.symm (xs i)))) '' h)
      simpa only [Set.image_image] using
        occupied_orderIso eβ ((fun i => φ (eδ.symm (xs i))) '' l)
          ((fun i => φ (eδ.symm (xs i))) '' h)

namespace TiledOrders

variable {J₀ : Type u} [LinearOrder J₀] {n : ℕ} {L : Set (Finset (Fin n))}
  {σ : ActiveLabel L ↪ ℕ}

/-- Preservation of the occupancy of cuts determined by bounded subsets of the tiled orders. -/
def Embedding.PreservesSmallOccupancy {d d' : TiledOrders J₀ σ}
    (e : Embedding d d') (θ : Cardinal.{u}) : Prop :=
  (∀ i {ι : Type u}, #ι ≤ θ → ∀ (xs : ι → d.buffer i) (l h : Set ι),
    Occupied (xs '' l) (xs '' h) ↔
      Occupied ((fun j => e.onBuffer i (xs j)) '' l) ((fun j => e.onBuffer i (xs j)) '' h)) ∧
  ∀ i {ι : Type u}, #ι ≤ θ → ∀ (xs : ι → d.tile i) (l h : Set ι),
    Occupied (xs '' l) (xs '' h) ↔
      Occupied ((fun j => e.onTile i (xs j)) '' l) ((fun j => e.onTile i (xs j)) '' h)

/-- Every small copy of `H(δ)` has the order properties required of a tile. -/
theorem horderCopy_properties {δ : Ordinal.{u}} (hδ : Order.IsSuccLimit δ)
    {I : Type u} [LinearOrder I] (e : HOrder δ ≃o I) :
    DenselyOrdered I ∧ NoMinOrder I ∧ NoMaxOrder I ∧ #I = δ.card := by
  refine ⟨⟨fun a b hab => ?_⟩, ⟨fun a => ?_⟩, ⟨fun a => ?_⟩, mk_of_horderIso hδ e⟩
  · obtain ⟨z, ha, hb⟩ := HOrder.dense (e.symm a) (e.symm b) (e.symm.lt_iff_lt.mpr hab)
    exact ⟨e z, by simpa using e.strictMono ha, by simpa using e.strictMono hb⟩
  · obtain ⟨z, hz⟩ := HOrder.noBot (e.symm a)
    exact ⟨e z, by simpa using e.strictMono hz⟩
  · obtain ⟨z, hz⟩ := HOrder.noTop (e.symm a)
    exact ⟨e z, by simpa using e.strictMono hz⟩

/-- The support positions of a tuple in the tile and buffer orders of its presentation. -/
noncomputable def positionSupport {β : Ordinal.{u}} (d : TiledOrders J₀ σ)
    (eb : ∀ i, HOrder β ≃o d.buffer i) (et : ∀ i, HOrder β ≃o d.tile i)
    (p : d.Pos) : Finset β.ToType := by
  classical
  exact match ofLex p with
  | .inl _ => ∅
  | .inr q => match ofLex (ofLex q).2 with
    | .inl x => (hSupport ((eb (ofLex q).1).symm x)).image (fun i => Ordinal.ToType.mk (asIio i))
    | .inr x => (hSupport ((et (ofLex q).1).symm x)).image (fun i => Ordinal.ToType.mk (asIio i))

/-- One ordinal support set controls all requested positions, whatever their slots. -/
theorem exists_aligned_embedding
    (θ a μ : Cardinal.{u}) (β : Ordinal.{u})
    (hθ : ℵ₀ ≤ θ) (ha : Order.succ θ ≤ a) (hμ : a < μ)
    (hβ : AdditivelyIndecomposable β) (hβcard : β.card = μ) (hcofβ : a < Ordinal.cof β)
    (Deltas : Set Ordinal.{u})
    (hspec : ∀ δ ∈ Deltas, AdditivelyIndecomposable δ ∧ δ.card = a ∧
      θ < Ordinal.cof δ ∧ δ < (Order.succ a).ord)
    (hcofinal : ∀ η : Ordinal.{u}, η < (Order.succ a).ord → ∃ δ ∈ Deltas, η ≤ δ)
    (d : TiledOrders J₀ σ)
    (eb : ∀ i, HOrder β ≃o d.buffer i) (et : ∀ i, HOrder β ≃o d.tile i)
    {χ : Type u} (p : χ → d.Pos) (hχ : #χ ≤ a) :
    ∃ δ ∈ Deltas, ∃ (d' : TiledOrders J₀ σ) (e : Embedding d' d),
      d'.IsAt a ∧
      (∀ i, Nonempty (HOrder δ ≃o d'.buffer i)) ∧
      (∀ i, Nonempty (HOrder δ ≃o d'.tile i)) ∧
      (∀ j, p j ∈ Set.range e.posMap) ∧ e.PreservesSmallOccupancy θ := by
  classical
  have hinf : ℵ₀ ≤ a := hθ.trans ((Order.le_succ θ).trans ha)
  let S : Set β.ToType := ⋃ j, (d.positionSupport eb et (p j) : Set β.ToType)
  have hS : #S ≤ a := by
    calc
      #S ≤ Cardinal.sum (fun j => #(d.positionSupport eb et (p j) : Set β.ToType)) :=
        Cardinal.mk_iUnion_le_sum_mk
      _ ≤ Cardinal.sum (fun _ : χ => a) := Cardinal.sum_le_sum _ _ fun j =>
        (d.positionSupport eb et (p j)).finite_toSet.mk_lt_aleph0.le.trans hinf
      _ = #χ * a := Cardinal.sum_const' _ _
      _ ≤ a * a := mul_le_mul' hχ le_rfl
      _ = a := Cardinal.mul_eq_self hinf
  obtain ⟨δ, hδmem, hδcard, hδcof, φ, hcover, hocc⟩ :=
    shared_horder_shrink θ a μ β hθ ha hμ hβ hβcard hcofβ Deltas hspec hcofinal S hS
  have hδlim : Order.IsSuccLimit δ :=
    Ordinal.one_lt_cof_iff.1 ((one_le_aleph0.trans hθ).trans_lt hδcof)
  obtain ⟨I, linI, _, eI, hI⟩ := horderSmallCopy hδlim hδcard
  let d' : TiledOrders J₀ σ := ⟨fun _ => I, fun _ => I, fun _ => linI, fun _ => linI⟩
  let e : Embedding d' d :=
    ⟨fun i => softPush eI (eb i) φ, fun i => softPush eI (et i) φ⟩
  have hprop := horderCopy_properties hδlim eI
  have hat : d'.IsAt a :=
    ⟨fun _ => ⟨hprop.1, hprop.2.1, hprop.2.2.1, hI⟩,
      fun _ => ⟨hprop.1, hprop.2.1, hprop.2.2.1, hI⟩⟩
  have hpos (q : d.Pos) (hq : (d.positionSupport eb et q : Set β.ToType) ⊆ S) :
      q ∈ Set.range e.posMap := by
    rcases q with j | ⟨i, b | t⟩
    · exact ⟨Pos.init j, rfl⟩
    · obtain ⟨x, hx⟩ := hcover ((eb i).symm b) (fun k hk =>
        hq (Finset.mem_image.mpr ⟨k, hk, rfl⟩))
      refine ⟨Pos.buf i (eI x), ?_⟩
      change Pos.buf i ((eb i) (φ (eI.symm (eI x)))) = Pos.buf i b
      rw [OrderIso.symm_apply_apply, hx, OrderIso.apply_symm_apply]
    · obtain ⟨x, hx⟩ := hcover ((et i).symm t) (fun k hk =>
        hq (Finset.mem_image.mpr ⟨k, hk, rfl⟩))
      refine ⟨Pos.til i (eI x), ?_⟩
      change Pos.til i ((et i) (φ (eI.symm (eI x)))) = Pos.til i t
      rw [OrderIso.symm_apply_apply, hx, OrderIso.apply_symm_apply]
  refine ⟨δ, hδmem, d', e, hat, fun _ => ⟨eI⟩, fun _ => ⟨eI⟩,
    fun j => hpos (p j) (fun _ hz => Set.mem_iUnion.mpr ⟨j, hz⟩), ?_⟩
  exact ⟨fun i _ hι xs l h => softPush_occupied eI (eb i) φ hocc hι xs l h,
    fun i _ hι xs l h => softPush_occupied eI (et i) φ hocc hι xs l h⟩

end TiledOrders

variable {K : AbstractElementaryClass.{u}} {D : MinimalData K}
  {T : PointedOrderTemplate D} {n : ℕ} {L : Set (Finset (Fin n))}
  {σ : ActiveLabel L ↪ ℕ} {d d' : TiledOrders T.J₀ σ}
  {X Y : GeometricSystem K n L} {PX : X.IsPointed D} {PY : Y.IsPointed D}

/-- All bounded tuples use the same system arrow and retain every chosen joint record. -/
theorem TiledRecordCode.RealizesTuple.map {θ : Cardinal.{u}} (hθ : ℵ₀ ≤ θ)
    (pX : TiledPresentation T d PX) (pY : TiledPresentation T d' PY)
    (e : TiledOrders.Embedding d d') (he : e.PreservesSmallOccupancy θ)
    (f : PointedSystemMap PX PY)
    (hf : ∀ s x, pY.iso s (f.onVertex s x) = T.E.map (e.vertexMap s) (pX.iso s x))
    {ι : Type u} (hι : #ι ≤ θ) (c : TiledRecordCode T σ ι)
    (xs : ι → Σ s, (X.vertex s).carrier) (hx : c.RealizesTuple pX xs) :
    c.RealizesTuple pY (fun j => ⟨(xs j).1, f.onVertex (xs j).1 (xs j).2⟩) := by
  obtain ⟨a, hxs⟩ := hx
  obtain ⟨hb, ht⟩ := c.index_bounds T σ hθ hι
  let b := a.map c.toRecord e (fun i => he.1 i (hb i) (a.buffer i))
    (fun i => he.2 i (ht i) (a.tile i))
  refine ⟨b, fun j => ?_⟩
  have hi := congrArg (fun z : Σ s, (X.vertex s).carrier =>
    (⟨z.1, f.onVertex z.1 z.2⟩ : Σ s, (Y.vertex s).carrier)) (hxs j)
  refine hi.trans ?_
  apply congrArg (Sigma.mk (c.vertex j))
  apply (pY.iso (c.vertex j)).injective
  rw [hf]
  simp only [FirstOrder.Language.Equiv.apply_symm_apply]
  exact T.E.realize_map (e.vertexMap (c.vertex j)) ⟨c.label j, a.pos j, a.increasing j⟩

end
end AEC
