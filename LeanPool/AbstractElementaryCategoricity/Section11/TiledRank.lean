/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section11.TiledMoveGeom
import LeanPool.AbstractElementaryCategoricity.Section8.LabLang83
import LeanPool.AbstractElementaryCategoricity.Section10.Infra10Part5RelClosed

/-! # Tiled rank -/

@[expose] public section

namespace AEC
universe u
open FirstOrder Cardinal

namespace TiledOrders

variable {J₀ : Type u} [LinearOrder J₀] {n : ℕ}
  {L : Set (Finset (Fin n))} {σ : ActiveLabel L ↪ ℕ}
  (d : TiledOrders J₀ σ) (t : SlotLabel σ)

/-- In the vertex of `t`, keep just `U` from its own tile; keep all other positions. -/
def cut (U : Set (d.tile t)) : Set (d.Vertex t.val) :=
  {p | ∀ x, p.val = Pos.til t x → x ∈ U}

/-- Include the order obtained by cutting a tile in the full vertex order. -/
def cutVertex (U : Set (d.tile t)) : d.cut t U ↪o d.Vertex t.val :=
  OrderEmbedding.subtype (fun p => p ∈ d.cut t U)

/-- Include one cut order in another when its retained tile subset is contained in the second. -/
def cutIncl {U V : Set (d.tile t)} (h : U ⊆ V) : d.cut t U ↪o d.cut t V :=
  OrderEmbedding.ofStrictMono (fun p => ⟨p.val, fun x e => h (p.property x e)⟩) (fun _ _ h => h)

/-- Include the common initial order in a cut vertex order. -/
def cutInit (U : Set (d.tile t)) : J₀ ↪o d.cut t U :=
  OrderEmbedding.ofStrictMono (fun j => ⟨d.initIncl t.val j,
    fun x e => (Pos.init_ne_til j t x e).elim⟩) (fun _ _ h => (d.initIncl t.val).strictMono h)

instance cutNonempty [Nonempty J₀] (U : Set (d.tile t)) : Nonempty (d.cut t U) :=
  ⟨d.cutInit t U (Classical.arbitrary J₀)⟩

/-- Include a proper lower vertex order in the selected cut order. -/
def cutLower (U : Set (d.tile t)) {s : Finset (Fin n)} (hs : s ⊂ t.val) :
    d.Vertex s ↪o d.cut t U :=
  OrderEmbedding.ofStrictMono (fun p => ⟨d.incl hs.le p, fun x e =>
    (hs.not_ge (p.property t (by change p.val = Pos.til t x at e; rw [e]; rfl))).elim⟩)
    (fun _ _ h => (d.incl hs.le).strictMono h)

theorem cutIncl_not_surjective {U V : Set (d.tile t)} (h : U ⊆ V)
    {x : d.tile t} (hx : x ∈ V) (hn : x ∉ U) :
    ¬ Function.Surjective (d.cutIncl t h) := by
  have hr : d.Retained t.val (Pos.til t x) := by
    intro i hi
    obtain rfl : t = i := Option.some.inj hi
    rfl
  let z : d.cut t V := ⟨⟨Pos.til t x, hr⟩, fun y e => (Pos.til_injective t e) ▸ hx⟩
  intro sur
  obtain ⟨p, hp⟩ := sur z
  exact hn (p.property x (congrArg (fun q : d.cut t V => q.val.val) hp))

omit [LinearOrder J₀] in
theorem cut_card_ge {μ} (hd : d.IsAt μ) (U : Set (d.tile t)) : μ ≤ #(d.cut t U) := by
  let b : d.buffer t → d.cut t U := fun y => ⟨⟨Pos.buf t y, fun _ h => by cases h⟩,
    fun x h => (Pos.buf_ne_til t t y x h).elim⟩
  rw [← (hd.2 t).2.2.2]
  exact mk_le_of_injective (f := b) fun _ _ h => Pos.buf_injective t
    (congrArg (fun q : d.cut t U => q.val.val) h)

omit [LinearOrder J₀] in
theorem vertex_card_le {μ : Cardinal.{u}} (hd : d.IsAt μ) (hμ : ℵ₀ ≤ μ) (h₀ : #J₀ ≤ μ)
    (s : Finset (Fin n)) : #(d.Vertex s) ≤ μ := by
  refine (mk_subtype_le _).trans ?_
  change #(J₀ ⊕ (Σ i : SlotLabel σ, (d.buffer i ⊕ d.tile i))) ≤ μ
  rw [mk_sum, lift_id, lift_id, mk_sigma]
  apply add_le_of_le hμ h₀
  refine (sum_le_sum _ (fun _ => μ) fun i => ?_).trans ?_
  · rw [mk_sum, lift_id, lift_id, (hd.1 i).2.2.2, (hd.2 i).2.2.2]
    exact add_le_of_le hμ le_rfl le_rfl
  · rw [sum_const, lift_uzero]
    apply mul_le_of_le hμ _ le_rfl
    exact (lift_lt_aleph0.mpr (mk_lt_aleph0 (ActiveLabel L))).le.trans hμ

end TiledOrders

namespace TiledPresentation

variable {K : AbstractElementaryClass.{u}} {D : MinimalData K}
  {T : PointedOrderTemplate D} {n : ℕ} {L : Set (Finset (Fin n))}
  {σ : ActiveLabel L ↪ ℕ} {d : TiledOrders T.J₀ σ} {X : GeometricSystem K n L}
  {PX : X.IsPointed D} (p : TiledPresentation T d PX) (t : SlotLabel σ)

/-- The pointed model presented by the order with the selected tile cut. -/
def cutModel (U : Set (d.tile t)) : PointedModel K D where
  M := T.E.obj (d.cut t U)
  copy := (T.E.map (d.cutInit t U)).comp T.copy
  copy_strong := K.strong_trans _ _ T.copy_strong (T.E.map_strong _)
  hasDiagram := D.Delta_strong _ _ _ _ (K.strong_mem_cod _ T.copy_strong)
    (K.strong_mem_cod _ (T.E.map_strong (d.cutInit t U))) (T.E.map_strong _) T.copy_delta

/-- The canonical map from the presented cut model to the full face model. -/
def cutMap (U : Set (d.tile t)) :
    Language.Embedding K.τ (cutModel (T := T) t U).M.carrier (X.vertex t.val).carrier :=
  (p.iso t.val).symm.toEmbedding.comp (T.E.map (d.cutVertex t U))

theorem cutMap_strong (U : Set (d.tile t)) : K.Strong (p.cutMap t U) :=
  K.strong_trans _ _ (T.E.map_strong (d.cutVertex t U)) (strong_of_equiv K (p.iso t.val).symm
    (K.strong_mem_cod _ (strong_of_equiv K (p.iso t.val) (X.inK t.val))))

theorem cutMap_pointed (U : Set (d.tile t)) :
    (p.cutMap t U).comp (cutModel (T := T) t U).copy = PX.copy t.val := by
  ext a
  apply (p.iso t.val).injective
  change p.iso t.val ((p.iso t.val).symm _) = _
  rw [Language.Equiv.apply_symm_apply, p.pointed]
  exact (DFunLike.congr_fun (T.E.map_comp (d.cutInit t U) (d.cutVertex t U)) (T.copy a)).symm

theorem cutMap_incl {U V : Set (d.tile t)} (h : U ⊆ V) (y) :
    p.cutMap t V (T.E.map (d.cutIncl t h) y) = p.cutMap t U y :=
  congrArg (p.iso t.val).symm (DFunLike.congr_fun (T.E.map_comp (d.cutIncl t h)
    (d.cutVertex t V)) y).symm

theorem cutIncl_pointed {U V : Set (d.tile t)} (h : U ⊆ V) :
    (T.E.map (d.cutIncl t h)).comp (cutModel (T := T) t U).copy = (cutModel (T := T) t V).copy := by
  ext a
  exact (DFunLike.congr_fun (T.E.map_comp (d.cutInit t U) (d.cutIncl t h)) (T.copy a)).symm

/-- The point image inside the original vertex, not the whole term-model image. -/
def cutPoints (U : Set (d.tile t)) : Set (X.vertex t.val).carrier :=
  let A := cutModel (T := T) t U
  p.cutMap t U '' {a | InPointSet D A.M A.copy a}

theorem cutPoints_ground (U : Set (d.tile t)) : p.cutPoints t U ⊆ X.inP t.val := by
  rintro _ ⟨x, hx, rfl⟩
  rw [PX.inP_eq]
  exact inPointSet_map D _ (p.cutMap_strong t U) (p.cutMap_pointed t U) hx

theorem cutPoints_mono {U V : Set (d.tile t)} (h : U ⊆ V) : p.cutPoints t U ⊆ p.cutPoints t V := by
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨_, inPointSet_map D _ (T.E.map_strong _) (cutIncl_pointed (T := T) t h) hx,
    p.cutMap_incl t h x⟩

/-- If the tile gains a position, the model map is proper. At a no-proper-pair
level the point image therefore grows too, inside the original vertex. -/
theorem cutPoints_gain {U V : Set (d.tile t)} (h : U ⊆ V) {z : d.tile t} (hz : z ∈ V) (hn : z ∉ U)
    (noPair : let A := cutModel (T := T) t U
              let B := cutModel (T := T) t V
              let f := T.E.map (d.cutIncl t h)
              (∀ y, InPointSet D B.M B.copy y ↔ ∃ x, InPointSet D A.M A.copy x ∧ f x = y) →
                Function.Bijective f) :
    ∃ x ∈ p.cutPoints t V, x ∉ p.cutPoints t U := by
  classical
  by_contra! same
  have bij := noPair fun y => ⟨fun hy => by
    obtain ⟨x, hx, eq⟩ := same (p.cutMap t V y) ⟨y, hy, rfl⟩
    exact ⟨x, hx, (p.cutMap t V).injective ((p.cutMap_incl t h x).trans eq)⟩,
    fun ⟨x, hx, eq⟩ => eq ▸ inPointSet_map D _ (T.E.map_strong _) (cutIncl_pointed (T := T) t h) hx⟩
  apply d.cutIncl_not_surjective t h hz hn
  intro i
  exact Lab83.skeleton_mem_range (E := T.E) _ (bij.2 (T.E.skeleton i))

theorem lower_mem_cutPoints (U : Set (d.tile t)) {s : Finset (Fin n)} (hs : s ⊂ t.val)
    {x : (X.vertex s).carrier} (hx : x ∈ X.inP s) : X.le hs.le x ∈ p.cutPoints t U := by
  let f := (T.E.map (d.cutLower t U hs)).comp (p.iso s).toEmbedding
  have hf : K.Strong f := K.strong_trans _ _ (strong_of_equiv K (p.iso s) (X.inK s))
    (T.E.map_strong _)
  have sq (y) : p.cutMap t U (f y) = X.le hs.le y := by
    apply (p.iso t.val).injective
    change p.iso t.val ((p.iso t.val).symm _) = _
    rw [Language.Equiv.apply_symm_apply, p.comm]
    exact (DFunLike.congr_fun (T.E.map_comp (d.cutLower t U hs) (d.cutVertex t U)) (p.iso s y)).symm
  have cp : f.comp (PX.copy s) = (cutModel (T := T) t U).copy := by
    ext a
    apply (p.cutMap t U).injective
    exact (sq _).trans ((DFunLike.congr_fun (PX.copy_comm hs.le) a).trans
      (DFunLike.congr_fun (p.cutMap_pointed t U) a).symm)
  rw [PX.inP_eq] at hx
  exact ⟨f x, inPointSet_map D f hf cp hx, sq x⟩

theorem cutPoints_closed (hD : D.ProductAxioms) (hls0 : ls K ≤ D.lam0)
    (hX : X.LargeVertices D) (U : Set (d.tile t)) :
    (PX.mat hD hls0 hX t.val).closure (p.cutPoints t U) ⊆ p.cutPoints t U := by
  let A := cutModel (T := T) t U
  have hcard : D.lam0 ≤ Model.card A.M := D.card_eq ▸ mk_le_of_injective A.copy.injective
  have hg := p.cutPoints_ground t U
  rw [PX.inP_eq] at hg
  rw [GeometricSystem.IsPointed.mat, infra_pm_closure _ _ _ _ _ _ _ _ _ hg]
  intro x hx
  exact infra_10_5_rel_closed K D hD _ _ (X.inK _) (PX.copy_strong _) (hX _) hls0 A.M A.copy
    (p.cutMap t U) (K.strong_mem_dom _ (p.cutMap_strong t U)) A.copy_strong
    (p.cutMap_strong t U) (p.cutMap_pointed t U) hcard hx

end TiledPresentation
end AEC
