/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section8.MarkedPair
public import LeanPool.AbstractElementaryCategoricity.Section8.ReflectGeneral
public import LeanPool.AbstractElementaryCategoricity.Section7.Infra79sRename

/-! # Infra86 pair system -/

@[expose] public section

namespace AEC
section

universe u

open FirstOrder

variable {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
  {W : WorkingScheme K S} {P : StationaryPrescription K S W}

/-- The two components and inclusion of a marked pair as a doubled system. -/
def MarkedPair.asDoubled (M : MarkedPair K S W P) : SystemObject K S.doubled where
  obj
    | Sum.inl v => (W.asSystem M.hμ M.X).obj v
    | Sum.inr v => (W.asSystem M.hμ M.Y).obj v
  inK
    | Sum.inl v => (W.asSystem M.hμ M.X).inK v
    | Sum.inr v => (W.asSystem M.hμ M.Y).inK v
  edge {i j} h :=
    match i, j, h with
    | Sum.inl i, Sum.inr j, h => by
        have : i = j := h
        subst this
        exact M.incl.onVertex i
    | Sum.inl _, Sum.inl _, h => (W.asSystem M.hμ M.X).edge h
    | Sum.inr _, Sum.inr _, h => (W.asSystem M.hμ M.Y).edge h
    | Sum.inr _, Sum.inl _, h => False.elim h
  edge_strong {i j} h :=
    match i, j, h with
    | Sum.inl i, Sum.inr j, h => by
        have : i = j := h
        subst this
        exact M.incl.onVertex_strong i
    | Sum.inl _, Sum.inl _, h => (W.asSystem M.hμ M.X).edge_strong h
    | Sum.inr _, Sum.inr _, h => (W.asSystem M.hμ M.Y).edge_strong h
    | Sum.inr _, Sum.inl _, h => False.elim h

/-- A marked arrow acts on both copies of the doubled system. -/
def MarkedArrow.asDoubled {M N : MarkedPair K S W P} (f : MarkedArrow K S W P M N) :
    SystemArrow K S.doubled M.asDoubled N.asDoubled where
  onVertex
    | Sum.inl v => f.onX.onVertex v
    | Sum.inr v => f.onY.onVertex v
  onVertex_strong
    | Sum.inl v => f.onX.onVertex_strong v
    | Sum.inr v => f.onY.onVertex_strong v
  comm {i j} h :=
    match i, j, h with
    | Sum.inl i, Sum.inr j, h => by
        have : i = j := h
        subst this
        exact congrArg (fun a => a.onVertex i) f.comm
    | Sum.inl _, Sum.inl _, h => f.onX.comm h
    | Sum.inr _, Sum.inr _, h => f.onY.comm h
    | Sum.inr _, Sum.inl _, h => False.elim h

/-- The lower component of an arrow of doubled systems. -/
def MarkedPair.lowerArrow {M N : MarkedPair K S W P}
    (f : SystemArrow K S.doubled M.asDoubled N.asDoubled) :
    SystemArrow K S (W.asSystem M.hμ M.X) (W.asSystem N.hμ N.X) where
  onVertex v := f.onVertex (Sum.inl v)
  onVertex_strong v := f.onVertex_strong (Sum.inl v)
  comm {i j} h := f.comm (i := Sum.inl i) (j := Sum.inl j) h

/-- The upper component of an arrow of doubled systems. -/
def MarkedPair.upperArrow {M N : MarkedPair K S W P}
    (f : SystemArrow K S.doubled M.asDoubled N.asDoubled) :
    SystemArrow K S (W.asSystem M.hμ M.Y) (W.asSystem N.hμ N.Y) where
  onVertex v := f.onVertex (Sum.inr v)
  onVertex_strong v := f.onVertex_strong (Sum.inr v)
  comm {i j} h := f.comm (i := Sum.inr i) (j := Sum.inr j) h

/-- An arrow of doubled systems is the doubled form of a marked arrow once its
components are permitted and it carries the marks. -/
def MarkedPair.markedArrow {M N : MarkedPair K S W P}
    (f : SystemArrow K S.doubled M.asDoubled N.asDoubled)
    (hX : W.permitted (X := M.X) (Y := N.X) (MarkedPair.lowerArrow f))
    (hY : W.permitted (X := M.Y) (Y := N.Y) (MarkedPair.upperArrow f))
    (σ : M.bIdx ≃ N.bIdx)
    (hmark : ∀ i, (MarkedPair.upperArrow f).mapOcc (M.b i) = N.b (σ i)) :
    MarkedArrow K S W P M N where
  onX := MarkedPair.lowerArrow f
  onY := MarkedPair.upperArrow f
  onX_arrow := hX
  onY_arrow := hY
  comm := by
    apply SystemArrow.ext
    intro v
    ext x
    exact DFunLike.congr_fun (f.comm (i := Sum.inl v) (j := Sum.inr v) rfl) x
  markMap := σ
  preserves_mark := hmark

theorem MarkedPair.markedArrow_asDoubled {M N : MarkedPair K S W P}
    (f : SystemArrow K S.doubled M.asDoubled N.asDoubled)
    (hX : W.permitted (X := M.X) (Y := N.X) (MarkedPair.lowerArrow f))
    (hY : W.permitted (X := M.Y) (Y := N.Y) (MarkedPair.upperArrow f))
    (σ : M.bIdx ≃ N.bIdx)
    (hmark : ∀ i, (MarkedPair.upperArrow f).mapOcc (M.b i) = N.b (σ i)) :
    (MarkedPair.markedArrow f hX hY σ hmark).asDoubled = f := by
  apply SystemArrow.ext
  intro v
  cases v <;> rfl

theorem MarkedArrow.asDoubled_comp {M N Q : MarkedPair K S W P}
    (f : MarkedArrow K S W P M N) (g : MarkedArrow K S W P N Q) :
    (infra82MarkedCompGeneral f g).asDoubled = SystemArrow.comp f.asDoubled g.asDoubled := by
  apply SystemArrow.ext
  intro v
  cases v <;> rfl

/-- A doubled system arrow is permitted exactly when it comes from a marked arrow. -/
def MarkedPair.doubledPermitted {M N : MarkedPair K S W P}
    (f : SystemArrow K S.doubled M.asDoubled N.asDoubled) : Prop :=
  ∃ a : MarkedArrow K S W P M N, a.asDoubled = f

theorem MarkedPair.doubledPermitted_refl (M : MarkedPair K S W P) :
    MarkedPair.doubledPermitted (SystemArrow.refl M.asDoubled) := by
  let f : MarkedArrow K S W P M M :=
    ⟨SystemArrow.refl _, SystemArrow.refl _, W.structural_iso _ _ _ (W.isStructIso_refl _),
      W.structural_iso _ _ _ (W.isStructIso_refl _), by
        apply SystemArrow.ext
        intro v
        ext x
        rfl, Equiv.refl _, fun _ => rfl⟩
  refine ⟨f, ?_⟩
  apply SystemArrow.ext
  intro v
  cases v <;> rfl

theorem MarkedPair.doubledPermitted_comp {M N Q : MarkedPair K S W P}
    {f : SystemArrow K S.doubled M.asDoubled N.asDoubled}
    {g : SystemArrow K S.doubled N.asDoubled Q.asDoubled}
    (hf : MarkedPair.doubledPermitted f) (hg : MarkedPair.doubledPermitted g) :
    MarkedPair.doubledPermitted (SystemArrow.comp f g) := by
  obtain ⟨a, rfl⟩ := hf
  obtain ⟨b, rfl⟩ := hg
  exact ⟨infra82MarkedCompGeneral a b, MarkedArrow.asDoubled_comp a b⟩

theorem MarkedPair.doubledPermitted_coherent {M N Q : MarkedPair K S W P}
    (xy : SystemArrow K S.doubled M.asDoubled N.asDoubled)
    (xz : SystemArrow K S.doubled M.asDoubled Q.asDoubled)
    (yz : SystemArrow K S.doubled N.asDoubled Q.asDoubled)
    (hxz : MarkedPair.doubledPermitted xz) (hyz : MarkedPair.doubledPermitted yz)
    (h : ∀ v, (yz.onVertex v).comp (xy.onVertex v) = xz.onVertex v) :
    MarkedPair.doubledPermitted xy := by
  obtain ⟨a, rfl⟩ := hxz
  obtain ⟨b, rfl⟩ := hyz
  have hX : W.permitted (X := M.X) (Y := N.X) (MarkedPair.lowerArrow xy) :=
    W.coherent (MarkedPair.lowerArrow xy) a.onX b.onX a.onX_arrow b.onX_arrow
      (fun v => h (Sum.inl v))
  have hY : W.permitted (X := M.Y) (Y := N.Y) (MarkedPair.upperArrow xy) :=
    W.coherent (MarkedPair.upperArrow xy) a.onY b.onY a.onY_arrow b.onY_arrow
      (fun v => h (Sum.inr v))
  let σ := a.markMap.trans b.markMap.symm
  have hmark : ∀ i, (MarkedPair.upperArrow xy).mapOcc (M.b i) = N.b (σ i) := by
    intro i
    apply b.onY.mapOcc_injective
    have hc : b.onY.mapOcc ((MarkedPair.upperArrow xy).mapOcc (M.b i)) =
        a.onY.mapOcc (M.b i) :=
      SystemArrow.mapOcc_of_comp_eq (MarkedPair.upperArrow xy) a.onY b.onY
        (fun v => h (Sum.inr v)) (M.b i)
    have ha : a.onY.mapOcc (M.b i) = Q.b (a.markMap i) := a.preserves_mark i
    have hb : b.onY.mapOcc (N.b (σ i)) = Q.b (b.markMap (σ i)) :=
      b.preserves_mark (σ i)
    rw [hc, ha, hb]
    simp [σ]
  exact ⟨MarkedPair.markedArrow xy hX hY σ hmark,
    MarkedPair.markedArrow_asDoubled xy hX hY σ hmark⟩

/-- The inverse of a vertexwise bijective marked arrow is again a marked arrow. -/
noncomputable def MarkedArrow.inverse {M N : MarkedPair K S W P}
    (f : MarkedArrow K S W P M N)
    (hX : ∀ v, Function.Bijective (f.onX.onVertex v))
    (hY : ∀ v, Function.Bijective (f.onY.onVertex v)) : MarkedArrow K S W P N M where
  onX := infra79sInvArrow f.onX hX
  onY := infra79sInvArrow f.onY hY
  onX_arrow := by
    apply W.coherent _ (SystemArrow.refl _) f.onX
      (W.structural_iso _ _ _ (W.isStructIso_refl _)) f.onX_arrow
    intro v
    ext x
    exact infra_79s_invArrow_right f.onX hX v x
  onY_arrow := by
    apply W.coherent _ (SystemArrow.refl _) f.onY
      (W.structural_iso _ _ _ (W.isStructIso_refl _)) f.onY_arrow
    intro v
    ext x
    exact infra_79s_invArrow_right f.onY hY v x
  comm := by
    apply SystemArrow.ext
    intro v
    ext x
    apply (hY v).injective
    have hc := DFunLike.congr_fun (congrArg (fun a => a.onVertex v) f.comm)
      ((infra79sInvArrow f.onX hX).onVertex v x)
    change f.onY.onVertex v (M.incl.onVertex v
      ((infra79sInvArrow f.onX hX).onVertex v x)) =
      N.incl.onVertex v (f.onX.onVertex v ((infra79sInvArrow f.onX hX).onVertex v x)) at hc
    rw [infra_79s_invArrow_right] at hc
    change f.onY.onVertex v ((infra79sInvArrow f.onY hY).onVertex v (N.incl.onVertex v x)) =
      f.onY.onVertex v (M.incl.onVertex v ((infra79sInvArrow f.onX hX).onVertex v x))
    rw [infra_79s_invArrow_right]
    exact hc.symm
  markMap := f.markMap.symm
  preserves_mark i := by
    have h := f.preserves_mark (f.markMap.symm i)
    rw [Equiv.apply_symm_apply] at h
    rw [← h]
    rcases M.b (f.markMap.symm i) with ⟨v, x⟩
    change (⟨v, (infra79sInvArrow f.onY hY).onVertex v (f.onY.onVertex v x)⟩ :
      Occurrence K S (W.asSystem M.hμ M.Y)) = ⟨v, x⟩
    rw [infra_79s_invArrow_left]

theorem MarkedArrow.inverse_mapOcc_left {M N : MarkedPair K S W P}
    (f : MarkedArrow K S W P M N)
    (hX : ∀ v, Function.Bijective (f.onX.onVertex v))
    (hY : ∀ v, Function.Bijective (f.onY.onVertex v))
    (x : Occurrence K S.doubled M.asDoubled) :
    (f.inverse hX hY).asDoubled.mapOcc (f.asDoubled.mapOcc x) = x := by
  rcases x with ⟨v, x⟩
  cases v with
  | inl v =>
    exact congrArg (Sigma.mk (Sum.inl v)) (infra_79s_invArrow_left f.onX hX v x)
  | inr v =>
    exact congrArg (Sigma.mk (Sum.inr v)) (infra_79s_invArrow_left f.onY hY v x)

/-- Read a doubled occurrence in the upper component; the original vertex tag must
be kept separately when comparing doubled lists. -/
def MarkedPair.toUpper (M : MarkedPair K S W P) :
    Occurrence K S.doubled M.asDoubled → Occurrence K S (W.asSystem M.hμ M.Y)
  | ⟨Sum.inl v, x⟩ => ⟨v, M.incl.onVertex v x⟩
  | ⟨Sum.inr v, x⟩ => ⟨v, x⟩

theorem MarkedArrow.toUpper_map {M N : MarkedPair K S W P} (f : MarkedArrow K S W P M N)
    (x : Occurrence K S.doubled M.asDoubled) :
    N.toUpper (f.asDoubled.mapOcc x) = f.onY.mapOcc (M.toUpper x) := by
  rcases x with ⟨v, x⟩
  cases v with
  | inl v =>
    have h := DFunLike.congr_fun (congrArg (fun a => a.onVertex v) f.comm) x
    change (⟨v, N.incl.onVertex v (f.onX.onVertex v x)⟩ :
      Occurrence K S (W.asSystem N.hμ N.Y)) =
      ⟨v, f.onY.onVertex v (M.incl.onVertex v x)⟩
    exact congrArg (Sigma.mk v) h.symm
  | inr _ => rfl

/-- The upper image together with the original doubled vertex determines an occurrence. -/
theorem MarkedPair.toUpper_injective_on_tag (M : MarkedPair K S W P)
    {x y : Occurrence K S.doubled M.asDoubled}
    (htag : x.1 = y.1) (hupper : M.toUpper x = M.toUpper y) : x = y := by
  rcases x with ⟨v, x⟩
  rcases y with ⟨w, y⟩
  cases htag
  cases v with
  | inl v =>
    have h : M.incl.onVertex v x = M.incl.onVertex v y :=
      eq_of_heq (Sigma.mk.inj_iff.mp hupper).2
    rw [(M.incl.onVertex v).injective h]
  | inr v =>
    have h : x = y := eq_of_heq (Sigma.mk.inj_iff.mp hupper).2
    rw [h]

/-- A doubled orbit retains lower/upper tags while comparing the upper images and marks. -/
def DoubledPairOrbitEq (M N : MarkedPair K S W P) {ι : Type u}
    (xs : ι → Occurrence K S.doubled M.asDoubled)
    (ys : ι → Occurrence K S.doubled N.asDoubled) : Prop :=
  (∀ i, (xs i).1 = (ys i).1) ∧
    ∃ σ : M.bIdx ≃ N.bIdx, PairOrbitEq M N σ (fun i => M.toUpper (xs i))
      (fun i => N.toUpper (ys i))

/-- The doubled orbit is exactly an isomorphism of marked pairs matching the lists. -/
theorem doubledPairOrbitEq_iff_iso (M N : MarkedPair K S W P) {ι : Type u}
    (xs : ι → Occurrence K S.doubled M.asDoubled)
    (ys : ι → Occurrence K S.doubled N.asDoubled) :
    DoubledPairOrbitEq M N xs ys ↔
      ∃ f : MarkedArrow K S W P M N,
        (∀ v, Function.Bijective (f.onX.onVertex v)) ∧
        (∀ v, Function.Bijective (f.onY.onVertex v)) ∧
        ∀ i, f.asDoubled.mapOcc (xs i) = ys i := by
  constructor
  · rintro ⟨htag, σ, f, _, hX, hY, hupper⟩
    refine ⟨f, hX, hY, fun i => N.toUpper_injective_on_tag (htag i) ?_⟩
    rw [f.toUpper_map]
    exact hupper i
  · rintro ⟨f, hX, hY, hmap⟩
    refine ⟨fun i => ?_, f.markMap, f, rfl, hX, hY, fun i => ?_⟩
    · exact congrArg Sigma.fst (hmap i)
    · rw [← f.toUpper_map, hmap i]

theorem DoubledPairOrbitEq.refl (M : MarkedPair K S W P) {ι : Type u}
    (xs : ι → Occurrence K S.doubled M.asDoubled) : DoubledPairOrbitEq M M xs xs := by
  let f : MarkedArrow K S W P M M :=
    ⟨SystemArrow.refl _, SystemArrow.refl _, W.structural_iso _ _ _ (W.isStructIso_refl _),
      W.structural_iso _ _ _ (W.isStructIso_refl _), by
        apply SystemArrow.ext
        intro v
        ext x
        rfl, Equiv.refl _, fun _ => rfl⟩
  apply (doubledPairOrbitEq_iff_iso M M xs xs).mpr
  refine ⟨f, fun _ => Function.bijective_id, fun _ => Function.bijective_id, ?_⟩
  intro i
  rcases xs i with ⟨v, x⟩
  cases v <;> rfl

theorem DoubledPairOrbitEq.symm {M N : MarkedPair K S W P} {ι : Type u}
    {xs : ι → Occurrence K S.doubled M.asDoubled}
    {ys : ι → Occurrence K S.doubled N.asDoubled} (h : DoubledPairOrbitEq M N xs ys) :
    DoubledPairOrbitEq N M ys xs := by
  obtain ⟨f, hX, hY, hmap⟩ := (doubledPairOrbitEq_iff_iso M N xs ys).mp h
  apply (doubledPairOrbitEq_iff_iso N M ys xs).mpr
  refine ⟨f.inverse hX hY, fun v => (infra79sVertexEquiv f.onX hX v).symm.bijective,
    fun v => (infra79sVertexEquiv f.onY hY v).symm.bijective, ?_⟩
  intro i
  rw [← hmap i]
  rcases xs i with ⟨v, x⟩
  cases v with
  | inl v =>
    change (⟨Sum.inl v, (infra79sInvArrow f.onX hX).onVertex v (f.onX.onVertex v x)⟩ :
      Occurrence K S.doubled M.asDoubled) = ⟨Sum.inl v, x⟩
    exact congrArg (Sigma.mk (Sum.inl v)) (infra_79s_invArrow_left f.onX hX v x)
  | inr v =>
    change (⟨Sum.inr v, (infra79sInvArrow f.onY hY).onVertex v (f.onY.onVertex v x)⟩ :
      Occurrence K S.doubled M.asDoubled) = ⟨Sum.inr v, x⟩
    exact congrArg (Sigma.mk (Sum.inr v)) (infra_79s_invArrow_left f.onY hY v x)

theorem DoubledPairOrbitEq.trans {M N Q : MarkedPair K S W P} {ι : Type u}
    {xs : ι → Occurrence K S.doubled M.asDoubled}
    {ys : ι → Occurrence K S.doubled N.asDoubled}
    {zs : ι → Occurrence K S.doubled Q.asDoubled}
    (hxy : DoubledPairOrbitEq M N xs ys) (hyz : DoubledPairOrbitEq N Q ys zs) :
    DoubledPairOrbitEq M Q xs zs := by
  obtain ⟨f, fX, fY, hf⟩ := (doubledPairOrbitEq_iff_iso M N xs ys).mp hxy
  obtain ⟨g, gX, gY, hg⟩ := (doubledPairOrbitEq_iff_iso N Q ys zs).mp hyz
  apply (doubledPairOrbitEq_iff_iso M Q xs zs).mpr
  refine ⟨infra82MarkedCompGeneral f g, fun v => (gX v).comp (fX v),
    fun v => (gY v).comp (fY v), ?_⟩
  intro i
  rw [MarkedArrow.asDoubled_comp, SystemArrow.mapOcc_comp, hf i, hg i]

theorem DoubledPairOrbitEq.reindex {M N : MarkedPair K S W P} {ι κ : Type u}
    (e : ι ≃ κ) (xs : ι → Occurrence K S.doubled M.asDoubled)
    (ys : ι → Occurrence K S.doubled N.asDoubled) :
    DoubledPairOrbitEq M N xs ys ↔
      DoubledPairOrbitEq M N (fun i => xs (e.symm i)) (fun i => ys (e.symm i)) := by
  simp only [doubledPairOrbitEq_iff_iso]
  constructor
  · rintro ⟨f, hX, hY, h⟩
    exact ⟨f, hX, hY, fun i => h (e.symm i)⟩
  · rintro ⟨f, hX, hY, h⟩
    refine ⟨f, hX, hY, fun i => ?_⟩
    simpa using h (e i)

theorem DoubledPairOrbitEq.restrict {M N : MarkedPair K S W P} {ι κ : Type u}
    (xs : ι → Occurrence K S.doubled M.asDoubled)
    (ys : ι → Occurrence K S.doubled N.asDoubled)
    (xs' : κ → Occurrence K S.doubled M.asDoubled)
    (ys' : κ → Occurrence K S.doubled N.asDoubled)
    (h : DoubledPairOrbitEq M N (Sum.elim xs xs') (Sum.elim ys ys')) :
    DoubledPairOrbitEq M N xs ys ∧ DoubledPairOrbitEq M N xs' ys' := by
  obtain ⟨f, hX, hY, hmap⟩ := (doubledPairOrbitEq_iff_iso M N _ _).mp h
  exact ⟨(doubledPairOrbitEq_iff_iso M N xs ys).mpr ⟨f, hX, hY, fun i => hmap (Sum.inl i)⟩,
    (doubledPairOrbitEq_iff_iso M N xs' ys').mpr ⟨f, hX, hY, fun i => hmap (Sum.inr i)⟩⟩

end
end AEC
