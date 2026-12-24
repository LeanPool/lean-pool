/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section10.Infra10Part9ChainExtend

/-!
- result: Theorem 10.9 (No proper pair with unchanged points at one level)
- source: source/openai-tex/build/sections/10-geometry.tex:415-418
- step: We work in the pointed scheme also naming this list, with its fixed joint diagram. Write
  $ C_{n} $ for its n-fold marked iteration with the root prescription r, as in Theorem 9.3.
- note: the distinguished copy of `M₀` in the root of every `C_n` object. It is a fixed name of the
  pointed scheme, so it is a root mark of `C_0`, and the lower-layer marks of `C_{n+1}` carry it
  to the root of every later object (`rootCopyAt`). Permitted arrows preserve marks, so they carry
  the copy (`rootCopyAt_natural`). Comparing occurrences in the top vertex ("top calculus") reads
  the root copy of an object through its upper layer (`top_root_upper`).
-/

@[expose] public section

namespace AEC
section

universe u

open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}}

theorem FaceFamily.sigma_incl_eq {n : ℕ} (F : FaceFamily K n) {s t : Set (Fin n)} (h : s ⊆ t)
    (hst : s = t) (x : (F.obj s).carrier) :
    (⟨s, x⟩ : Σ s : Set (Fin n), (F.obj s).carrier) = ⟨t, F.incl h x⟩ := by
  subst hst
  rw [F.incl_refl]
  rfl

theorem FaceFamily.incl_bijective_of_eq {n : ℕ} (F : FaceFamily K n) {s t : Set (Fin n)}
    (h : s ⊆ t) (hst : s = t) : Function.Bijective (F.incl h) := by
  subst hst
  rw [F.incl_refl]
  exact ⟨fun _ _ h => h, fun y => ⟨y, rfl⟩⟩

/-- A bijective strong map of pointed models reflects P-points. -/
theorem inPointSet_reflect (D : MinimalData K) {M N : Model K.τ} (hN : K.Mem N)
    (g : Language.Embedding K.τ M.carrier N.carrier) (hbij : Function.Bijective g)
    {c : Language.Embedding K.τ D.M0.carrier M.carrier}
    {c' : Language.Embedding K.τ D.M0.carrier N.carrier} (hc : g.comp c = c')
    {y : N.carrier} (hy : InPointSet D N c' y) : ∃ x, g x = y ∧ InPointSet D M c x := by
  let e := embeddingEquivOfSurjective g hbij.2
  obtain ⟨x, rfl⟩ := hbij.2 y
  refine ⟨x, rfl, ?_⟩
  have hx : e.symm (g x) = x := e.symm_apply_apply x
  rw [← hx]
  refine inPointSet_map D e.symm.toEmbedding (strong_of_equiv K e.symm hN) ?_ hy
  ext a
  rw [← hc]
  exact e.symm_apply_apply (c a)

/-- The index-tracking form of the freshness transfer: a tuple of the same Galois type as a tuple
whose `k`-th entry is new has a new `k`-th entry. -/
theorem fresh_index_of_sameType {S : SystemShape.{u}} {W : WorkingScheme K S} {μ : Cardinal.{u}}
    {hμ : μ ∈ W.eligible} {X : W.Object μ hμ} {t q : TupleOver K S W hμ X} {ι : Type u}
    {e : t.idx ≃ ι} {d : q.idx ≃ ι} (h : SameGaloisType t q e d) (k : ι)
    (hq : q.val (d.symm k) ∉ Set.range q.incl.mapOcc) :
    t.val (e.symm k) ∉ Set.range t.incl.mapOcc := by
  obtain ⟨_, _, _, f, g, _, _, hbase, hval⟩ := h
  have he : f.mapOcc (t.val (e.symm k)) = g.mapOcc (q.val (d.symm k)) := hval k
  rintro ⟨x, hx⟩
  apply hq
  refine ⟨x, mapOcc_injective g ?_⟩
  rw [← he, ← hx]
  exact congrArg (Sigma.mk x.1) (DFunLike.congr_fun (hbase x.1) x.2).symm

namespace CubeScheme

variable {n : ℕ} {Dc : CubeScheme K (n + 1)} {C : CubeScheme K n}

theorem Layer.lower_root (L : Layer Dc C false) : (L.vmap ⟨∅⟩).down = ∅ := by
  rw [L.face]
  simp [layerFace]

theorem Layer.upper_root (L : Layer Dc C true) : (L.vmap ⟨∅⟩).down = {Fin.last n} := by
  rw [L.face]
  simp [layerFace]

theorem Layer.upper_top (L : Layer Dc C true) : (L.vmap ⟨Set.univ⟩).down = Set.univ := by
  rw [L.face]
  ext i
  induction i using Fin.lastCases <;> simp [layerFace]

/-- **Top calculus for a layer.** The top image of a layer occurrence, read in the successor
object, is its top image in the layer carried by the comparison isomorphism at the top. -/
theorem Layer.top_pullOcc {upper : Bool} (L : Layer Dc C upper) {μ : Cardinal.{u}}
    {hμ : μ ∈ Dc.W.eligible} (A : Dc.W.Object μ hμ)
    (o : Occurrence K (cubeShape.{u} n) (C.W.asSystem (L.levels hμ) (L.obj A))) :
    (Dc.faces hμ A).top (occOf (L.pullOcc A o)) =
      (Dc.faces hμ A).incl (Set.subset_univ _)
        ((L.iso A ⟨Set.univ⟩).symm ((C.faces _ (L.obj A)).top (occOf o))) := by
  obtain ⟨⟨v⟩, m⟩ := o
  have he := L.edge A (Set.subset_univ v) ((L.iso A ⟨v⟩).symm m)
  rw [Language.Equiv.apply_symm_apply] at he
  change (Dc.faces hμ A).incl _ ((L.iso A ⟨v⟩).symm m) =
    (Dc.faces hμ A).incl _ ((L.iso A ⟨Set.univ⟩).symm ((C.faces _ (L.obj A)).incl _ m))
  have h3 : ∀ y, L.iso A ⟨Set.univ⟩ y = (C.faces _ (L.obj A)).incl (Set.subset_univ v) m →
      (L.iso A ⟨Set.univ⟩).symm ((C.faces _ (L.obj A)).incl (Set.subset_univ v) m) = y := by
    intro y hy
    rw [← hy]
    exact (L.iso A ⟨Set.univ⟩).symm_apply_apply y
  rw [h3 _ he]
  exact (FaceFamily.incl_apply_trans _ _ _ _).symm

/-- **Top calculus for the vertical edge.** A lower-layer occurrence and its image under the
vertical inclusion have the same top image. -/
theorem AxisMark.top_pullOcc {L : Layer Dc C false} {U : Layer Dc C true}
    {p : StationaryPrescription K _ C.W} {μ : Cardinal.{u}} {hμ : μ ∈ Dc.W.eligible}
    {A : Dc.W.Object μ hμ} (m : AxisMark L U p A)
    (o : Occurrence K (cubeShape.{u} n) (C.W.asSystem (L.levels hμ) (L.obj A))) :
    (Dc.faces hμ A).top (occOf (L.pullOcc A o)) =
      (Dc.faces hμ A).top (occOf (U.pullOcc A (m.incl.mapOcc o))) := by
  obtain ⟨⟨v⟩, x⟩ := o
  have hv := m.vertical v ((L.iso A ⟨v⟩).symm x)
  rw [Language.Equiv.apply_symm_apply] at hv
  change (Dc.faces hμ A).top ⟨_, (L.iso A ⟨v⟩).symm x⟩ =
    (Dc.faces hμ A).top ⟨_, (U.iso A ⟨v⟩).symm (m.incl.onVertex ⟨v⟩ x)⟩
  have h3 : ∀ y, U.iso A ⟨v⟩ y = m.incl.onVertex ⟨v⟩ x →
      (U.iso A ⟨v⟩).symm (m.incl.onVertex ⟨v⟩ x) = y := by
    intro y hy
    rw [← hy]
    exact (U.iso A ⟨v⟩).symm_apply_apply y
  rw [h3 _ hv]
  exact (FaceFamily.top_incl _ _ _).symm

end CubeScheme

namespace NamedChainAt

variable [CategoricalUnbounded K] {D : MinimalData K} {lam : Cardinal.{u}}
  (N : NamedChainAt K D lam)

/-- **The distinguished copy of `M₀` in the root of a `C_n` object.** In `C_0` it is the named
copy; in `C_{n+1}` it is the copy of the lower layer, read at the root. -/
def rootCopyAt : ∀ (n : ℕ) {μ : Cardinal.{u}} {hμ : μ ∈ (N.ch.C n).W.eligible}
    (X : (N.ch.C n).W.Object μ hμ),
    Language.Embedding K.τ D.M0.carrier (((N.ch.C n).faces hμ X).obj ∅).carrier
  | 0, _, _, X => N.copy X
  | n + 1, _, hμ, A =>
    (((N.ch.C (n + 1)).faces hμ A).incl (N.ch.step n).lower.lower_root.subset).comp
      (((N.ch.step n).lower.iso A ⟨∅⟩).symm.toEmbedding.comp
        (rootCopyAt n ((N.ch.step n).lower.obj A)))

theorem rootCopyAt_strong : ∀ (n : ℕ) {μ : Cardinal.{u}} {hμ : μ ∈ (N.ch.C n).W.eligible}
    (X : (N.ch.C n).W.Object μ hμ), K.Strong (N.rootCopyAt n X)
  | 0, _, _, X => N.copy_strong X
  | n + 1, _, hμ, A =>
    K.strong_trans _ _
      (K.strong_trans _ _ (rootCopyAt_strong n _)
        (strong_of_equiv K _ (((N.ch.C n).faces _ ((N.ch.step n).lower.obj A)).inK ∅)))
      (((N.ch.C (n + 1)).faces hμ A).incl_strong _)

theorem rootCopyAt_delta : ∀ (n : ℕ) {μ : Cardinal.{u}} {hμ : μ ∈ (N.ch.C n).W.eligible}
    (X : (N.ch.C n).W.Object μ hμ),
    D.Delta (((N.ch.C n).faces hμ X).obj ∅) (N.rootCopyAt n X)
  | 0, _, _, X => N.copy_delta X
  | n + 1, _, hμ, A => by
    have h := D.Delta_strong _ _ _
      ((((N.ch.C (n + 1)).faces hμ A).incl (N.ch.step n).lower.lower_root.subset).comp
        ((N.ch.step n).lower.iso A ⟨∅⟩).symm.toEmbedding)
      (((N.ch.C n).faces _ ((N.ch.step n).lower.obj A)).inK ∅)
      (((N.ch.C (n + 1)).faces hμ A).inK ∅)
      (K.strong_trans _ _
        (strong_of_equiv K _ (((N.ch.C n).faces _ ((N.ch.step n).lower.obj A)).inK ∅))
        (((N.ch.C (n + 1)).faces hμ A).incl_strong _))
      (rootCopyAt_delta n ((N.ch.step n).lower.obj A))
    exact h

/-- The copy of `M₀` consists of root marks of kind `nameKind`. -/
theorem rootCopyAt_mark : ∀ (n : ℕ) {μ : Cardinal.{u}} {hμ : μ ∈ (N.ch.C n).W.eligible}
    (X : (N.ch.C n).W.Object μ hμ) (a : D.M0.carrier),
    ∃ i, N.ch.kind n X i = Sum.inl (N.nameLabel a) ∧
      (N.ch.C n).markData.dat X i = ⟨⟨∅⟩, N.rootCopyAt n X a⟩
  | 0, _, _, X, a => by
    obtain ⟨i, hl, hd⟩ := N.copy_mark X a
    exact ⟨i, by rw [CubeChain.kind_zero, hl], hd⟩
  | n + 1, _, hμ, A, a => by
    obtain ⟨i, hk, hd⟩ := rootCopyAt_mark n ((N.ch.step n).lower.obj A) a
    refine ⟨((N.ch.step n).markIdx A).symm (.inl i), by rw [CubeChain.kind_lower, hk], ?_⟩
    rw [((N.ch.step n).mark_lower A i).1, hd]
    apply CubeScheme.occOf_injective
    exact FaceFamily.sigma_incl_eq ((N.ch.C (n + 1)).faces hμ A) _
      (N.ch.step n).lower.lower_root _

/-- A root mark of kind `nameKind a` is the copy of `a`. -/
theorem dat_root_eq {n : ℕ} {μ : Cardinal.{u}} {hμ : μ ∈ (N.ch.C n).W.eligible}
    (X : (N.ch.C n).W.Object μ hμ) (i : (N.ch.C n).markData.idx X) (a : D.M0.carrier)
    (hk : N.ch.kind n X i = Sum.inl (N.nameLabel a))
    (hv : ((N.ch.C n).markData.dat X i).1 = ⟨∅⟩) :
    (N.ch.C n).markData.dat X i = ⟨⟨∅⟩, N.rootCopyAt n X a⟩ := by
  obtain ⟨j, hkj, hdj⟩ := N.rootCopyAt_mark n X a
  have hij : i = j := CubeChain.mark_ext X i j (by rw [hv, hdj]) (hk.trans hkj.symm)
  subst hij
  exact hdj

/-- **Permitted arrows carry the copy of `M₀`.** -/
theorem rootCopyAt_natural {n : ℕ} {μ ν : Cardinal.{u}} {hμ : μ ∈ (N.ch.C n).W.eligible}
    {hν : ν ∈ (N.ch.C n).W.eligible} (X : (N.ch.C n).W.Object μ hμ)
    (Y : (N.ch.C n).W.Object ν hν)
    (f : SystemArrow K (cubeShape.{u} n) ((N.ch.C n).W.asSystem hμ X)
      ((N.ch.C n).W.asSystem hν Y))
    (hf : (N.ch.C n).W.permitted (X := X) (Y := Y) f) (a : D.M0.carrier) :
    f.onVertex ⟨∅⟩ (N.rootCopyAt n X a) = N.rootCopyAt n Y a := by
  obtain ⟨-, σ, hσ⟩ := ((N.ch.marked n).arrows X Y f).1 hf
  obtain ⟨i, hk, hd⟩ := N.rootCopyAt_mark n X a
  have hY := N.dat_root_eq Y (σ i) a
    ((CubeChain.kind_eq_of_lab n Y X _ _ (hσ i).1).trans hk)
    (by rw [← (hσ i).2, hd]; rfl)
  have h := (hσ i).2
  rw [hd, hY] at h
  exact eq_of_heq (Sigma.mk.inj_iff.1 h).2

/-- The root copy of a successor object, read in the top through its upper layer. -/
theorem top_root_pull (n : ℕ) {μ : Cardinal.{u}} {hμ : μ ∈ (N.ch.C (n + 1)).W.eligible}
    (A : (N.ch.C (n + 1)).W.Object μ hμ) (a : D.M0.carrier) :
    ((N.ch.C (n + 1)).faces hμ A).top ⟨∅, N.rootCopyAt (n + 1) A a⟩ =
      ((N.ch.C (n + 1)).faces hμ A).top (CubeScheme.occOf ((N.ch.step n).upper.pullOcc A
        ⟨⟨∅⟩, N.rootCopyAt n ((N.ch.step n).upper.obj A) a⟩)) := by
  have h1 : ((N.ch.C (n + 1)).faces hμ A).top ⟨∅, N.rootCopyAt (n + 1) A a⟩ =
      ((N.ch.C (n + 1)).faces hμ A).top (CubeScheme.occOf ((N.ch.step n).lower.pullOcc A
        ⟨⟨∅⟩, N.rootCopyAt n ((N.ch.step n).lower.obj A) a⟩)) :=
    FaceFamily.top_incl _ _ _
  rw [h1, ((N.ch.step n).axis A).top_pullOcc]
  have h2 : ((N.ch.step n).axis A).incl.mapOcc
      ⟨⟨∅⟩, N.rootCopyAt n ((N.ch.step n).lower.obj A) a⟩ =
      ⟨⟨∅⟩, N.rootCopyAt n ((N.ch.step n).upper.obj A) a⟩ :=
    congrArg (Sigma.mk _) (N.rootCopyAt_natural _ _ _ ((N.ch.step n).axis A).permitted a)
  rw [h2]

theorem top_root_upper (n : ℕ) {μ : Cardinal.{u}} {hμ : μ ∈ (N.ch.C (n + 1)).W.eligible}
    (A : (N.ch.C (n + 1)).W.Object μ hμ) (a : D.M0.carrier) :
    ((N.ch.C (n + 1)).faces hμ A).top ⟨∅, N.rootCopyAt (n + 1) A a⟩ =
      ((N.ch.C (n + 1)).faces hμ A).incl (Set.subset_univ _)
        (((N.ch.step n).upper.iso A ⟨Set.univ⟩).symm
          (((N.ch.C n).faces _ ((N.ch.step n).upper.obj A)).top
            ⟨∅, N.rootCopyAt n ((N.ch.step n).upper.obj A) a⟩)) := by
  rw [N.top_root_pull n A a, (N.ch.step n).upper.top_pullOcc]
  rfl

end NamedChainAt

end
end AEC
