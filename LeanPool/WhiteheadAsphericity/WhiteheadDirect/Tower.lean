/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.Consequences

/-!
# The map assertion along towers

This proof follows the last paragraph of the direct argument. A
nullhomotopy lifts along a cover. For a subcomplex, lift the map into
the preimage of that subcomplex in a contractible cover of the relevant
component of the previous stage. Apply the original map theorem there.
-/

@[expose] public section

open Topology CyclicTowers.Topology
open scoped unitInterval

namespace WhiteheadDirect
universe u

variable {A B : Stage.{u}}

/-- Any covering suffices for the map assertion. At the final time the
lift takes values in a single fiber and hence is constant. -/
theorem NullMaps.cover (h : NullMaps B) {p : C(A.carrier, B.carrier)}
    (hp : IsCoveringMap p) : NullMaps A := by
  intro P fin conn a none f
  let : ConnectedSpace P.carrier := conn
  obtain ⟨z,⟨H⟩⟩ := h P fin conn a none (p.comp f)
  have h0 : ∀ x, H (0,x) = p (f x) := H.apply_zero
  let L := hp.liftHomotopy H.toContinuousMap f h0
  have last (x : P.carrier) : p (L (1,x)) = z :=
    (congrFun (hp.liftHomotopy_lifts H.toContinuousMap f h0) (1,x)).trans (H.apply_one x)
  refine ⟨L (1,a),⟨⟨L,hp.liftHomotopy_zero H.toContinuousMap f h0,?_⟩⟩⟩
  intro x
  exact hp.const_of_comp (g := fun y => L (1,y))
    (L.continuous.comp (continuous_const.prodMk continuous_id))
    (fun y w => (last y).trans (last w).symm) x a

/-- View the subcomplex inside the CW structure on the whole subtype
of the preceding stage. This construction keeps its cell indices. -/
private noncomputable def inside (B : Stage.{u}) (S : CWComplex.Subcomplex B.carrier) :
    letI := B.internal
    CWComplex.Subcomplex (Set.univ : Set B.carrier) := by
  letI := B.internal
  refine { carrier := Subtype.val ⁻¹' (S : Set B.ambient)
           «I» := S.I
           closed' := S.closed.preimage continuous_subtype_val
           union' := ?_ }
  rw [Set.empty_union, ← CWComplex.Subcomplex.union (E := S)]
  ext x
  simp only [Set.mem_preimage,Set.mem_iUnion]
  constructor
  · rintro ⟨n,i,hi⟩
    exact ⟨n,i,show x ∈ B.cell i.val from (B.internal_openCell i.val) ▸ hi⟩
  · rintro ⟨n,i,hi⟩
    refine ⟨n,i,?_⟩
    rw [B.internal_openCell i.val]
    exact hi

/-- No surjectivity of the pointed cover over other components is needed.
The source is connected, and the composite into the previous stage kills
its fundamental group. -/
theorem DirectTheorem.sub_nullMaps (h : DirectTheorem.{u}) (hb : NullMaps B)
    (S : CWComplex.Subcomplex B.carrier) : NullMaps (B.sub S) := by
  intro P fin conn a none f
  let : ConnectedSpace P.carrier := conn
  let : LocallyPathConnectedSpace P.carrier := P.localPathConnected
  let : PathConnectedSpace P.carrier := .of_locallyPathConnectedSpace
  let := B.internal
  let g := (B.embedding S).comp f
  have hg := hb P fin conn a none g
  obtain ⟨E,_,p,hp,hc,e,he⟩ := pointed_cover (X := B.carrier) B.dim (g a) (hb.piTwo (g a))
  have small : (FundamentalGroup.map g a).range ≤
      (FundamentalGroup.mapOfEq (⟨p,hp.continuous⟩ : C(E,B.carrier)) he).range := by
    rintro _ ⟨v,rfl⟩
    rw [fundamentalGroup_map_eq_one hg a v]
    exact Subgroup.one_mem _
  obtain ⟨l,⟨-,hl⟩,-⟩ := hp.existsUnique_continuousMap_lifts_of_range_le (f := g) he small
  let T := inside B S
  have mem (x : P.carrier) : l x ∈ p ⁻¹' (T : Set B.carrier) := by
    change p (l x) ∈ (T : Set B.carrier)
    rw [show p (l x) = g x from congrFun hl x]
    exact (f x).property
  let up : C(P.carrier,p ⁻¹' (T : Set B.carrier)) :=
    ⟨fun x => ⟨l x,mem x⟩,l.continuous.subtype_mk _⟩
  let down : C(p ⁻¹' (T : Set B.carrier),(B.sub S).carrier) :=
    ⟨fun u => ⟨(p u.val).val,u.property⟩,
      (continuous_subtype_val.comp (hp.continuous.comp continuous_subtype_val)).subtype_mk _⟩
  have recover : down.comp up = f :=
    ContinuousMap.ext fun x => Subtype.ext
      (congrArg (fun y : B.carrier => y.val) (congrFun hl x))
  have null := lifted_subcomplex hp B.dim T
    (fun Y [TopologicalSpace Y] => ∀ k : C(P.carrier,Y), k.Nullhomotopic)
    (fun D hd => h D hd P fin conn a none) up
  rw [← recover]
  exact null.comp_right down

/-- Each composite tower preserves the finite-source conclusion.
The covering argument did not use any hypothesis on the deck group. -/
theorem DirectTheorem.transfer_tower (h : DirectTheorem.{u})
    {q : C(A.carrier, B.carrier)} (t : Tower A B q) : NullMaps B → NullMaps A := by
  induction t with
  | id => exact fun hb => hb
  | sub B S => exact fun hb => h.sub_nullMaps hb S
  | cover A B p hp _ => exact fun hb => hb.cover hp.1
  | comp _ _ ip iq => exact fun hb => ip (iq hb)

theorem DirectTheorem.tower_nullMaps (h : DirectTheorem.{u})
    {q : C(A.carrier, B.carrier)} (t : Tower A B q) (hb : IsSubcomplexOfContractible B) :
    NullMaps A :=
  h.transfer_tower t (h B hb)

end WhiteheadDirect
