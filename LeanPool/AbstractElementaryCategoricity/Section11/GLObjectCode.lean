/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section11.TiledRich
public import LeanPool.AbstractElementaryCategoricity.Section11.Lemma115Union
public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part5GlueSystem
public import LeanPool.AbstractElementaryCategoricity.Section10.Infra10Part9ChainRoot
public import LeanPool.AbstractElementaryCategoricity.Section11.Proposition116

/-!
# Small codes for the objects of `G_L`

Proposition 11.7, proof (`text.md:114`): categoricity makes every object isomorphic to a tiled
presentation. The witnessing partition is not named in the paper's system structure. Transport
it to a fixed categorical representative to obtain a small type of codes that also remembers
the chosen pieces. No diagram or working-package hypothesis is used here.
-/

@[expose] public section

namespace AEC
namespace GLObjectCode

open FirstOrder Cardinal
universe u

variable {K : AbstractElementaryClass.{u}} [CategoricalUnbounded K] {D : MinimalData K}
  {n : ℕ} {L : Set (Finset (Fin n))} {X Y : GeometricSystem K n L}
  {PX : X.IsPointed D} {PY : Y.IsPointed D}

private def seeds (Z : GeometricSystem K n L)
    (R : ∀ s, s ∈ L → Set (Z.vertex s).carrier) (t : Finset (Fin n)) :=
  {y | ∃ s, ∃ hs : s ∈ L, ∃ hst : s ⊆ t, ∃ z, z ∈ R s hs ∧ Z.le hst z = y}

/-- Unlike `GeometricArrow.witnessing_image`, this does not assume preservation of named
pieces: the categorical isomorphism is only a `PointedSystemMap`. -/
theorem imageWitnessEmb (hD : D.ProductAxioms) (hls : ls K ≤ D.lam0) (large : X.LargeVertices D)
    (f : PointedSystemEmb PX PY) (bij : ∀ t, Function.Bijective (f.onVertex t))
    {R : ∀ s, s ∈ L → Set (X.vertex s).carrier} (hR : X.IsWitnessingPartition R) :
    Y.IsWitnessingPartition (fun s hs => f.onVertex s '' R s hs) := by
  let R' := fun s (hs : s ∈ L) => f.onVertex s '' R s hs
  have comm {s t : Finset (Fin n)} (h : s ⊆ t) (x : (X.vertex s).carrier) :
      f.onVertex t (X.le h x) = Y.le h (f.onVertex s x) := DFunLike.congr_fun (f.comm h) x
  have lower (t) : seeds Y R' t = f.onVertex t '' seeds X R t := by
    ext y
    constructor
    · rintro ⟨s, hs, h, _, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨_, ⟨s, hs, h, x, hx, rfl⟩, comm h x⟩
    · rintro ⟨_, ⟨s, hs, h, x, hx, rfl⟩, rfl⟩
      exact ⟨s, hs, h, _, ⟨x, hx, rfl⟩, (comm h x).symm⟩
  have ind (t) (A : Set (X.vertex t).carrier) :
      X.indep t A ↔ Y.indep t (f.onVertex t '' A) := by
    rw [PX.indep_eq, PY.indep_eq]
    exact pointIndep_map_iff K D hD _ _ _ _ _ (X.inK t) (Y.inK t) (PX.copy_strong t)
      (f.onVertex_strong t) (f.pointed t) (large t) hls A
  refine ⟨?_, ?_, ?_⟩
  · intro s hs t ht ne
    apply Set.disjoint_left.mpr
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩ ⟨_, ⟨y, hy, rfl⟩, eq⟩
    rw [← comm, ← comm] at eq
    exact Set.disjoint_left.mp (hR.1 s hs t ht ne) ⟨_, hx, rfl⟩
      ⟨_, hy, (f.onVertex _).injective eq⟩
  · intro F hF sub
    let g := f.onVertex Finset.univ
    have im : g '' (g ⁻¹' F) = F := Set.image_preimage_eq F (bij _).2
    rw [← im]
    apply (ind _ _).mp
    apply hR.2.1 _ (hF.preimage g.injective.injOn)
    intro x hx
    obtain ⟨s, hs, _, ⟨z, hz, rfl⟩, eq⟩ := sub hx
    exact ⟨s, hs, z, hz, g.injective ((comm _ z).trans eq)⟩
  · intro t
    change Y.inP t = PointClosureOf (Y.indep t) (seeds Y R' t)
    rw [lower]
    let e := Equiv.ofBijective (f.onVertex t) (bij t)
    have he := Glue115.PointClosureOf.image_equiv e (ind t) (seeds X R t)
    change PointClosureOf (Y.indep t) (f.onVertex t '' seeds X R t) =
      f.onVertex t '' PointClosureOf (X.indep t) (seeds X R t) at he
    rw [he, ← show X.inP t = PointClosureOf (X.indep t) (seeds X R t) from hR.2.2 t]
    rw [PX.inP_eq, PY.inP_eq]
    ext y
    constructor
    · intro hy
      obtain ⟨x, hx, hp⟩ := inPointSet_reflect D (Y.inK t) _ (bij t) (f.pointed t) hy
      exact ⟨x, hp, hx⟩
    · rintro ⟨x, hx, rfl⟩
      exact inPointSet_map D _ (f.onVertex_strong t) (f.pointed t) hx

theorem imageWitness (hD : D.ProductAxioms) (hls : ls K ≤ D.lam0) (large : X.LargeVertices D)
    (f : PointedSystemMap PX PY) (bij : ∀ t, Function.Bijective (f.onVertex t))
    {R : ∀ s, s ∈ L → Set (X.vertex s).carrier} (hR : X.IsWitnessingPartition R) :
    Y.IsWitnessingPartition (fun s hs => f.onVertex s '' R s hs) :=
  imageWitnessEmb hD hls large ⟨f.onVertex, f.onVertex_strong, f.comm, f.pointed⟩ bij hR

/-- The type of codes representing geometric data of the given system. -/
def Code (Y : GeometricSystem K n L) : Type u :=
  {R : ∀ s, s ∈ L → Set (Y.vertex s).carrier // Y.IsWitnessingPartition R}

theorem realize (hD : D.ProductAxioms) (hls : ls K ≤ D.lam0) {μ : Cardinal.{u}}
    (hμ : D.lam0 ≤ μ) (cat : GLCategoricalAt D n L μ)
    (hX : X.UniformAt μ) (hY : Y.UniformAt μ) (PX : X.IsPointed D) (PY : Y.IsPointed D) :
    ∃ (c : Code Y) (φ : GeometricArrow K X (Y.repiece c.val)),
      (Y.repiece c.val).UniformAt μ ∧ φ.IsPointed PX (PY.repiece c.val c.property) ∧
      (∀ t, Function.Bijective (φ.onVertex t)) ∧
      ∀ s (hs : s ∈ L), φ.onVertex s '' X.piece s hs = (Y.repiece c.val).piece s hs := by
  obtain ⟨f, bij⟩ := cat X Y PX PY hX hY
  let R := fun s (hs : s ∈ L) => f.onVertex s '' X.piece s hs
  have hw : Y.IsWitnessingPartition R :=
    imageWitness hD hls (hX.largeVertices hμ) f bij PX.piece_witnessing
  let g : PointedSystemEmb PX (PY.repiece R hw) :=
    ⟨f.onVertex, f.onVertex_strong, f.comm, f.pointed⟩
  let φ := g.toGeometricArrow hD hls (hX.largeVertices hμ) (fun _ _ => Set.Subset.rfl)
  refine ⟨⟨R, hw⟩, φ, ⟨hY.1, ?_⟩, f.pointed, bij, fun _ _ => rfl⟩
  intro s hs
  change #(f.onVertex s '' X.piece s hs) = μ
  rw [mk_image_eq (f.onVertex s).injective, X.piece_card, hX.2 s hs]

/-- The repaired realization clause, at every sufficiently large categorical level. -/
theorem exists_objects (hD : D.ProductAxioms) (hD0 : D.LamClosed) (hls : ls K ≤ D.lam0)
    (hL : Admissible n L) :
    ∃ μ₀ : Cardinal.{u}, ∀ μ, μ₀ ≤ μ → ℵ₀ ≤ μ → GLCategoricalAt D n L μ →
      ∃ (Obj : Type u) (face : Obj → GeometricSystem K n L)
        (point : ∀ i, (face i).IsPointed D), Nonempty Obj ∧
        (∀ i, (face i).UniformAt μ ∧ ∀ s, Model.card ((face i).vertex s) = μ) ∧
        ∀ (X : GeometricSystem K n L) (PX : X.IsPointed D), X.UniformAt μ →
          ∃ (i : Obj) (φ : GeometricArrow K X (face i)), φ.IsPointed PX (point i) ∧
            (∀ t, Function.Bijective (φ.onVertex t)) ∧
            ∀ s (hs : s ∈ L), φ.onVertex s '' X.piece s hs = (face i).piece s hs := by
  obtain ⟨T, b, levels, _⟩ := proposition_11_6 K D hD hD0 hls hL
  refine ⟨max b D.lam0, fun μ hμ hinf cat => ?_⟩
  obtain ⟨pres, _, _, order⟩ := levels μ ((le_max_left ..).trans hμ) hinf
  obtain ⟨I, inst, hd, hmin, hmax, hcard, _⟩ := order
  obtain ⟨f, hf⟩ := Countable.exists_injective_nat (ActiveLabel L)
  let σ : ActiveLabel L ↪ ℕ := ⟨f, hf⟩
  let d : TiledOrders T.J₀ σ := ⟨fun _ => I, fun _ => I, fun _ => inst, fun _ => inst⟩
  obtain ⟨Y, PY, hY, cards, _⟩ := pres σ d
    ⟨fun _ => ⟨hd, hmin, hmax, hcard⟩, fun _ => ⟨hd, hmin, hmax, hcard⟩⟩
  let Obj := {c : Code Y // (Y.repiece c.val).UniformAt μ}
  have covered (X : GeometricSystem K n L) (PX : X.IsPointed D) (hX : X.UniformAt μ) :=
    realize hD hls ((le_max_right ..).trans hμ) cat hX hY PX PY
  refine ⟨Obj, fun i => Y.repiece i.val.val, fun i => PY.repiece i.val.val i.val.property,
    ?_, fun i => ⟨i.property, cards⟩, ?_⟩
  · obtain ⟨c, _, hc, _⟩ := covered Y PY hY
    exact ⟨⟨c, hc⟩⟩
  · intro X PX hX
    obtain ⟨c, φ, hc, hφ⟩ := covered X PX hX
    exact ⟨⟨c, hc⟩, φ, hφ⟩

end GLObjectCode

open FirstOrder

/-- Inverting a categorical system isomorphism does not require the named pieces to match. -/
theorem PointedSystemMap.exists_inverse {K : AbstractElementaryClass.{u}} [CategoricalUnbounded K]
    {D : MinimalData K} (hD : D.ProductAxioms) (hls : ls K ≤ D.lam0)
    {n : ℕ} {L : Set (Finset (Fin n))} {X Y : GeometricSystem K n L}
    {PX : X.IsPointed D} {PY : Y.IsPointed D} (large : X.LargeVertices D)
    (f : PointedSystemMap PX PY) (bij : ∀ t, Function.Bijective (f.onVertex t)) :
    ∃ g : PointedSystemMap PY PX,
      (∀ t x, g.onVertex t (f.onVertex t x) = x) ∧
      (∀ t y, f.onVertex t (g.onVertex t y) = y) := by
  let e : ∀ t, (X.vertex t).carrier ≃[K.τ] (Y.vertex t).carrier := fun t =>
    { toEquiv := Equiv.ofBijective _ (bij t)
      map_fun' := fun a x => (f.onVertex t).map_fun a x
      map_rel' := fun r x => (f.onVertex t).map_rel r x }
  have hr : ∀ t y, f.onVertex t ((e t).symm y) = y := fun t y => (e t).apply_symm_apply y
  have hl : ∀ t x, (e t).symm (f.onVertex t x) = x := fun t x => (e t).symm_apply_apply x
  refine ⟨{
    onVertex := fun t => (e t).symm.toEmbedding
    onVertex_strong := fun t => strong_of_equiv K (e t).symm (Y.inK t)
    comm := ?_
    pointed := ?_
    extends_witness := ?_ }, hl, hr⟩
  · intro s t h
    ext y
    apply (f.onVertex t).injective
    have hc := DFunLike.congr_fun (f.comm h) ((e s).symm y)
    simp only [FirstOrder.Language.Embedding.comp_apply] at hc ⊢
    change f.onVertex t ((e t).symm (Y.le h y)) =
      f.onVertex t (X.le h ((e s).symm y))
    rw [hr, hc, hr]
  · intro t
    ext m
    change (e t).symm (PY.copy t m) = PX.copy t m
    rw [← DFunLike.congr_fun (f.pointed t) m]
    exact hl t _
  · refine ⟨fun s hs => f.onVertex s '' X.piece s hs, X.piece,
      GLObjectCode.imageWitness hD hls large f bij PX.piece_witnessing,
      PX.piece_witnessing, ?_⟩
    rintro s hs _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    change (e s).symm (f.onVertex s x) ∈ X.piece s hs
    rwa [hl]

end AEC
