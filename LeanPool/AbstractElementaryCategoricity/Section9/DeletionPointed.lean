/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section9.DeletionMarks
import LeanPool.AbstractElementaryCategoricity.Section8.Lemma82StepsSupport
import LeanPool.AbstractElementaryCategoricity.Section8.Infra82MarkTypeIsoGeneral

/-! # Deletion pointed -/

@[expose] public section

namespace AEC
universe u
open FirstOrder Cardinal

namespace SchemeProjection

variable {K : AbstractElementaryClass.{u}} {S S' : SystemShape.{u}}
  {C : WorkingScheme K S} {D : WorkingScheme K S'} (P : SchemeProjection C D)

/-- Read an occurrence at a retained vertex in the original system. -/
def readOcc {μ} {hμ : μ ∈ C.eligible} (X : C.Object μ hμ)
    (o : Occurrence K S' (D.asSystem _ (P.obj X))) : Occurrence K S (C.asSystem hμ X) :=
  ⟨P.vmap o.1, (P.iso X o.1).symm o.2⟩

theorem readOcc_injective {μ} {hμ : μ ∈ C.eligible} (X : C.Object μ hμ) (cmp : P.Comparison) :
    Function.Injective (P.readOcc X) := by
  rintro ⟨v,x⟩ ⟨w,y⟩ h
  obtain rfl : v = w := P.vmap_injective cmp X (congrArg Sigma.fst h)
  exact congrArg (Sigma.mk v) ((P.iso X v).symm.injective (eq_of_heq (Sigma.mk.inj h).2))

theorem readOcc_arr {μ ν} {hμ : μ ∈ C.eligible} {hν : ν ∈ C.eligible}
    {X : C.Object μ hμ} {Y : C.Object ν hν}
    (f : SystemArrow K S (C.asSystem hμ X) (C.asSystem hν Y)) (hf : C.permitted X Y f) (o) :
    P.readOcc Y ((P.arr X Y f hf).mapOcc o) = f.mapOcc (P.readOcc X o) := by
  obtain ⟨v,x⟩ := o
  apply congrArg (Sigma.mk (P.vmap v))
  exact (congrArg (P.iso Y v).symm (P.arr_apply X Y f hf v x)).trans ((P.iso Y
    v).symm_apply_apply _)

theorem match_base_list (cmp : P.Comparison) {μ} {hμ : μ ∈ C.eligible} (X Y : C.Object μ hμ)
    (g : SystemArrow K S' (D.asSystem _ (P.obj X)) (D.asSystem _ (P.obj Y)))
    (hg : D.permitted (P.obj X) (P.obj Y) g) {α : Type u}
    (z : α → Occurrence K S' (D.asSystem _ (P.obj X))) (hz : #α < μ) :
    ∃ (f : SystemArrow K S (C.asSystem _ X) (C.asSystem _ Y)) (hi : C.IsStructIso X Y f),
      ∀ j, (P.arr X Y f (C.structural_iso X Y f hi)).mapOcc (z j) = g.mapOcc (z j) := by
  let w := fun j => g.mapOcc (z j)
  have d := D.diagram_preserved _ _ g hg z hz hz
  have hd := (cmp X Y (P.unproj z) (P.unproj w) hz hz).mpr (by rwa [P.proj_unproj, P.proj_unproj])
  obtain ⟨f, hi, hm⟩ := (C.diagram_iso X Y _ _ hz).mp hd
  refine ⟨f, hi, fun j => P.readOcc_injective Y cmp ?_⟩
  exact (P.readOcc_arr f _ (z j)).trans (hm j).symm

end SchemeProjection

namespace CubeScheme

variable {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}} {W : WorkingScheme K S}

/-- Sufficiency in the pointed isomorphism test at a single level. The joint type
identification itself implies the agreement on entries lying in the base. -/
def PointedAt (p : StationaryPrescription K _ W) (μ : Cardinal.{u}) : Prop :=
  ∀ (M N : MarkedPair K _ W p), M.μ = μ → N.μ = μ →
    ∀ (f : SystemArrow K _ (W.asSystem M.hμ M.X) (W.asSystem N.hμ N.X))
      (hf : W.permitted M.X N.X f), (∀ v, Function.Bijective (f.onVertex v)) →
      ∀ (σ : M.bIdx ≃ N.bIdx) {β : Type u}
      (c : β → Occurrence K _ (W.asSystem _ M.Y)) (c' : β → Occurrence K _ (W.asSystem _ N.Y)),
      #β < μ → SameGaloisType (asTuple M.incl M.incl_arrow (Sum.elim c M.b))
        (markedJointOver M N f hf σ c') (Equiv.refl _) (Equiv.refl _) →
      ∃ a : MarkedArrow K _ W p M N, a.onX = f ∧ a.markMap = σ ∧
        (∀ v, Function.Bijective (a.onY.onVertex v)) ∧ ∀ j, a.onY.mapOcc (c j) = c' j

theorem pointedLevels {n} {C : CubeScheme K n} (m : C.IsMarked)
    (p : StationaryPrescription K _ C.W) (iso : p.CommutesWithIso) :
    ∃ T, EligibleSubclass C.W.eligible T ∧ ∀ μ ∈ T, PointedAt p μ := by
  obtain ⟨T, hT, test⟩ := infra_82_pointed_eligible C.W p m.package m.arrows iso
    m.componentwiseIso m.eligible
  refine ⟨T, hT, ?_⟩
  intro μ u M N hM hN f hf bij σ β c c' hc h
  apply (test M N f (hM ▸ u) (hN ▸ u) bij hf σ c c' (hc.trans_le hM.ge)).mpr
  refine ⟨?_, h⟩
  obtain ⟨_, _, _, l, r, _, _, comm, vals⟩ := h
  intro j x hx
  apply r.mapOcc_injective
  have v : l.mapOcc (c j) = r.mapOcc (c' j) := vals (.inl j)
  rw [← v, hx]
  exact congrArg (Sigma.mk x.1) (DFunLike.congr_fun (comm x.1) x.2)

namespace DeletionSquare

variable {n : ℕ} {D : CubeScheme K n} {C : CubeScheme K (n + 1)} {E : CubeScheme K (n + 2)}
  {p : StationaryPrescription K _ C.W} {q : StationaryPrescription K _ D.W} {L : Type u}
  {kd : MarkKinds C (L ⊕ ULift.{u} ℕ)} {kd' : MarkKinds D (L ⊕ ULift.{u} ℕ)} {i : Fin (n + 1)}
  {W₀ : WorkingScheme K oneVertexShape} {r : StationaryPrescription K _ W₀}
  {P : AxisDeletion C D i p q kd kd'} {lo : Increment D C q} {up : Increment C E p}
  {it : IteratedIncrement W₀ r (n + 1) C p} (G : DeletionSquare P lo up it)
  {μ : Cardinal.{u}} {hμ : μ ∈ E.W.eligible} (A B : E.W.Object μ hμ)

/-- Lift the indicated entries, not the entire projected arrow. One full base isomorphism
matches the lower entries and an isolating fragment for the joint upper tuple with the mark. -/
theorem lift_pair_lists (pointed : PointedAt p μ) (reflects :
    P.toSchemeProjection.ReflectsTypesAt μ)
    (d : MarkedArrow K _ D.W q (G.pair A) (G.pair B))
    (pos : d.markMap = (p.arity _ (up.lower.obj A)).trans (p.arity _ (up.lower.obj B)).symm)
    {α β : Type u} (z : α → Occurrence K _ (D.W.asSystem _ (G.pair A).X))
    (c : β → Occurrence K _ (D.W.asSystem _ (G.pair A).Y)) (hz : #α < μ) (hc : #β < μ) :
    ∃ a : MarkedArrow K _ C.W p (up.axis A).pair (up.axis B).pair, a.markMap = d.markMap ∧
      (∀ w, Function.Bijective (a.onX.onVertex w)) ∧ (∀ w, Function.Bijective (a.onY.onVertex w)) ∧
      (∀ j, a.onX.mapOcc (P.readOcc _ (z j)) = P.readOcc _ (d.onX.mapOcc (z j))) ∧
      ∀ j, a.onY.mapOcc (P.readOcc _ (c j)) = P.readOcc _ (d.onY.mapOcc (c j)) := by
  let M := (up.axis A).pair
  let N := (up.axis B).pair
  let π := P.toSchemeProjection
  let σ := d.markMap
  let c' := fun j => d.onY.mapOcc (c j)
  let src : π.RetainedOver M.hμ M.X :=
    ⟨μ, M.hμ, M.Y, M.incl, M.incl_arrow, M.bIdx ⊕ β, Sum.elim (P.retainedMark it M) (π.unproj c)⟩
  let dst : π.RetainedOver N.hμ N.X :=
    ⟨μ, N.hμ, N.Y, N.incl, N.incl_arrow, M.bIdx ⊕ β,
      Sum.elim (fun j => P.retainedMark it N (σ j)) (π.unproj c')⟩
  have vs (j : M.bIdx ⊕ β) : src.toProj.val j = seqJoint (G.pair A).b c j := by
    rcases j with j | j
    · rfl
    · exact congrFun (π.proj_unproj c) j
  have vt (j : M.bIdx ⊕ β) : d.onY.mapOcc (src.toProj.val j) = dst.toProj.val j := by
    rw [vs]
    rcases j with j | j
    · exact d.preserves_mark j
    · exact (congrFun (π.proj_unproj c') j).symm
  obtain ⟨γ, Z, hZ, isolates⟩ := (G.pair A).dominated β c hc
  have hcard := WorkingScheme.sum_mk_lt_of_lt (C.W.eligible_infinite μ M.hμ) hz hZ
  obtain ⟨f, fi, matchBase⟩ := π.match_base_list P.comparison M.X N.X d.onX d.onX_arrow (Sum.elim
    z Z) hcard
  have hf := C.W.structural_iso M.X N.X f fi
  let g := P.arr M.X N.X f hf
  have hg := P.arr_permitted M.X N.X f hf
  let dst' := dst.restrict π f hf
  let t := dst.toProj.restrict g hg
  let e := Equiv.refl (M.bIdx ⊕ β)
  have hs : #(M.bIdx ⊕ β) < μ := by
    have : Finite M.bIdx := Finite.of_equiv _ (M.realEq.trans (p.arity _ M.X)).symm
    exact WorkingScheme.sum_mk_lt_of_lt (C.W.eligible_infinite μ M.hμ)
      ((lt_aleph0_of_finite _).trans_le (C.W.eligible_infinite μ M.hμ)) hc
  have joint : SameGaloisType src.toProj t e e := by
    let m := asTuple (G.pair A).incl (G.pair A).incl_arrow (seqJoint (G.pair A).b c)
    have margFull := infra_82_mark_type_iso_general G.src p it.commutesWithIso M N rfl
      (G.ready hμ).sourceAmalg f hf (C.W.isStructIso_bijective M.X N.X f fi)
    let x := src.marginal π e
    let y := dst'.marginal π e
    have hxy : SameGaloisType x.toFull y.toFull (Equiv.refl M.bIdx) (Equiv.refl M.bIdx) := by
      obtain ⟨ρ, hρ, H, l, r, hl, hr, sq, vals⟩ := margFull
      refine ⟨ρ, hρ, H, l, r, hl, hr, sq, fun j => ?_⟩
      have hv : l.mapOcc (M.b j) = r.mapOcc (N.b (σ j)) := by
        let mpos := p.arity _ M.X
        let npos := p.arity _ N.X
        have h := vals (npos.symm (mpos j))
        change l.mapOcc (M.b (mpos.symm (npos (npos.symm (mpos j))))) =
          r.mapOcc (N.b (npos.symm (mpos j))) at h
        erw [npos.apply_symm_apply, mpos.symm_apply_apply] at h
        change l.mapOcc (M.b j) = r.mapOcc (N.b (d.markMap j))
        rw [pos]
        exact h
      exact (congrArg l.mapOcc (congrFun (P.full_retainedMark it M) j)).trans
        (hv.trans (congrArg r.mapOcc (congrFun (P.full_retainedMark it N) (σ j))).symm)
    have hxy' := π.sameGaloisType_toProj P.comparison x y _ _ hxy
    have mr : SameGaloisType (m.marginal e) (t.marginal e) (Equiv.refl M.bIdx) (Equiv.refl _) := by
      obtain ⟨ρ, hρ, H, l, r, hl, hr, sq, vals⟩ := hxy'
      refine ⟨ρ, hρ, H, l, r, hl, hr, fun w => ?_, vals⟩
      have eq := π.arr_comp _ _ _ f N.incl hf N.incl_arrow
      exact (sq w).trans (congrArg (fun F => (r.onVertex w).comp (F.onVertex w)) eq)
    have bound := WorkingScheme.sum_mk_lt_of_lt (C.W.eligible_infinite μ M.hμ) hs hZ
    have hd := D.W.diagram_preserved _ _ d.onY d.onY_arrow (alignJoint e (typeJoint (p :=
      m) Z)) bound bound
    have deq : D.W.DiagramEq m.host t.host (alignJoint e (typeJoint (p := m) Z))
        (alignJoint e (typeJoint (p := t) Z)) := by
      refine (congrArg (D.W.DiagramEq m.host t.host _) (funext fun j => ?_)).mp hd
      rcases j with j | j
      · exact (congrArg d.onY.mapOcc (vs j)).symm.trans (vt j)
      · have sq := congrArg (fun F => F.mapOcc (Z j)) d.comm
        exact sq.trans (congrArg (G.pair B).incl.mapOcc (matchBase (.inr j)).symm)
    obtain ⟨ρ, hρ, H, l, r, hl, hr, sq, vals⟩ := isolates t e rfl mr deq
    exact ⟨ρ, hρ, H, l, r, hl, hr, sq, fun j => (congrArg l.mapOcc (vs j)).trans (vals j)⟩
  have lifted := reflects M.hμ M.X src dst' e rfl rfl hs
    ((π.sameGaloisType_toProj_restrict f hf dst (t := src.toProj) e (Equiv.refl _)).mpr joint)
  have full : SameGaloisType (asTuple M.incl M.incl_arrow (Sum.elim (fun j =>
    π.readOcc M.Y (c j)) M.b))
      (markedJointOver M N f hf σ (fun j =>
        π.readOcc N.Y (c' j))) (Equiv.refl _) (Equiv.refl _) := by
    obtain ⟨ρ, hρ, H, l, r, hl, hr, sq, vals⟩ := lifted
    refine ⟨ρ, hρ, H, l, r, hl, hr, sq, fun j => ?_⟩
    rcases j with j | j
    · exact vals (.inr j)
    · exact (congrArg l.mapOcc (congrFun (P.full_retainedMark it M) j)).symm.trans
        ((vals (.inl j)).trans (congrArg r.mapOcc (congrFun (P.full_retainedMark it N) (σ j))))
  obtain ⟨a, ha, hp, hb, hv⟩ := pointed M N rfl rfl f hf (C.W.isStructIso_bijective _ _ _ fi)
    σ _ _ hc full
  refine ⟨a, hp, ha ▸ C.W.isStructIso_bijective _ _ _ fi, hb, fun j => ?_, hv⟩
  rw [ha]
  exact (π.readOcc_arr f hf (z j)).symm.trans (congrArg (π.readOcc N.X) (matchBase (.inl j)))

end DeletionSquare
end CubeScheme
end AEC
