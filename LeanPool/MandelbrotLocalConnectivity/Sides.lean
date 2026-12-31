/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import Mathlib.Analysis.Complex.CoveringMap
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Topology.Separation.Connected
meta import Mathlib.Tactic.Linarith
meta import Mathlib.Tactic.NormNum
public import TauCeti.Analysis.Complex.PlaneSeparation.JordanCurve
public import TauCeti.Analysis.Normed.Module.Ball.Exterior

/-!
# Two sides

Rules for "it stays on its side" and "an arc cuts the region in two", used for the plane topology
of rays and crosscuts.

* `RayL.janiszewski`: Janiszewski's theorem, from Tau Ceti (release v4.36.0).
* `spread`: a connected set that meets a component of an open set lies in it, if it does not leave
  the open set near this component.
* `Two W U V`: `U` and `V` are the two sides in `W`; `Two.stays`, `Two.no_cross`,
  `Two.stays_near`: a connected set stays on its side.
* **`crosscut`**: a crosscut of the complement of a full continuum has two sides.
* `full_union`, `full_union_pt`, `full_iUnion`, `full_iff`, `arc_full`, `unbounded_of_log`: when a
  compact set does not separate the plane ("full"); all from Tau Ceti.
* `compl_closedBall`, `compl_ball`, `link`, `exists_log2`: small tools.
-/

@[expose] public section

open Set Filter Topology Metric Complex

namespace MLC.Fib

/--
PROVED (`RayL.janiszewski`; textbook plane topology): **Janiszewski's theorem** [Jan13, Theorem
B], in the form: if two continua have a union that does not separate the plane, their intersection
is connected or empty.
-/
def Janiszewski : Prop :=
  ∀ P Q : Set ℂ,
    IsCompact P →
      IsCompact Q →
        IsPreconnected P →
          IsPreconnected Q → IsPreconnected (P ∪ Q)ᶜ → IsPreconnected (P ∩ Q)

end MLC.Fib

namespace MLC.RayL

/--
**Janiszewski's theorem** in the form used here: if the union of two continua does not separate
the plane, their intersection is connected or empty. Proved in Tau Ceti.
-/
theorem janiszewski : Fib.Janiszewski := fun _ _ hP hQ hPc hQc h =>
  by
  by_contra hcon
  exact
    TauCeti.not_isPreconnected_compl_union_of_not_isPreconnected_inter hP.isClosed
      hQ.isClosed hPc hQc (hP.isBounded.subset Set.inter_subset_left) hcon h

end MLC.RayL

namespace MLC.Sides

/-- two points whose components share a point are in one component -/
theorem same {X : Type*} [TopologicalSpace X] {O : Set X} {w x z : X} (hz : z ∈ O)
    (h : w ∈ connectedComponentIn O z) (h' : w ∈ connectedComponentIn O x) :
    z ∈ connectedComponentIn O x :=
  by
  rw [connectedComponentIn_eq h', ← connectedComponentIn_eq h]
  exact mem_connectedComponentIn hz

/--
**Spreading.** A connected set `W` that meets a component `N` of an open set `O` lies in `N`, if
no point of `W` outside `O` is in the closure of `N`.
-/
theorem spread {X : Type*} [TopologicalSpace X] [LocallyConnectedSpace X] {O W : Set X}
    {x : X} (hO : IsOpen O) (hW : IsPreconnected W)
    (hm : (W ∩ connectedComponentIn O x).Nonempty)
    (hb : ∀ w ∈ W, w ∉ O → w ∉ closure (connectedComponentIn O x)) :
    W ⊆ connectedComponentIn O x :=
  by
  refine hW.subset_of_closure_inter_subset hO.connectedComponentIn hm fun w ⟨hc, hw⟩ => ?_
  have hwO : w ∈ O := by_contra fun h => hb w hw h hc
  obtain ⟨z, h1, h2⟩ :=
    mem_closure_iff.1 hc _ hO.connectedComponentIn (mem_connectedComponentIn hwO)
  exact same hwO h1 h2

/-- `U` and `V` are the two sides in `W`. -/
structure Two {X : Type*} [TopologicalSpace X] (W U V : Set X) : Prop where
  opnl : IsOpen U
  opnr : IsOpen V
  disj : Disjoint U V
  cover : U ∪ V = W

namespace Two
variable {X : Type*} [TopologicalSpace X] {W U V K : Set X}

theorem symm (h : Two W U V) : Two W V U :=
  ⟨h.opnr, h.opnl, h.disj.symm, by rw [union_comm, h.cover]⟩

/-- **It stays on its side.** -/
theorem stays (h : Two W U V) (hK : IsPreconnected K) (hW : K ⊆ W) (hm : (K ∩ U).Nonempty) :
    K ⊆ U :=
  hK.subset_left_of_subset_union h.opnl h.opnr h.disj (h.cover ▸ hW) hm

/-- **It does not cross.** -/
theorem no_cross (h : Two W U V) (hK : IsPreconnected K) (hW : K ⊆ W) {a b : X} (ha : a ∈ K)
    (haU : a ∈ U) (hb : b ∈ K) (hbV : b ∈ V) : False :=
  disjoint_left.1 h.disj (h.stays hK hW ⟨a, ha, haU⟩ hb) hbV
/-- **It stays on the side where it comes near.** -/
theorem stays_near {ι : Type*} {F : Filter ι} [F.NeBot] {g : ι → X} {l : Filter X}
    (h : Two W U V) (hU : ∀ᶠ w in l, w ∈ U) (hK : IsPreconnected K) (hW : K ⊆ W)
    (hg : Tendsto g F l) (hgK : ∀ᶠ y in F, g y ∈ K) : K ⊆ U :=
  let ⟨_, h1, h2⟩ := ((hg.eventually hU).and hgK).exists
  h.stays hK hW ⟨_, h2, h1⟩
end Two

/--
**A crosscut has two sides.** `P` is a full continuum and `Q` a continuum that meets it in a
disconnected set (for example an arc with its two ends on `P`). `A` and `B` are connected, and
near every point of `Q` outside `P` there are only points
of `P ∪ Q`, `A` and `B`. Then the complement of `P ∪ Q` has two sides, one with `A` and one with
`B`.
-/
theorem crosscut (hJ : Fib.Janiszewski) {P Q A B : Set ℂ} (cP : IsCompact P)
    (pP : IsPreconnected P) (fP : IsPreconnected Pᶜ) (cQ : IsCompact Q)
    (pQ : IsPreconnected Q) (hPQ : ¬IsPreconnected (P ∩ Q)) (pA : IsPreconnected A)
    (pB : IsPreconnected B) (nA : A.Nonempty) (nB : B.Nonempty) (hA : A ⊆ (P ∪ Q)ᶜ)
    (hB : B ⊆ (P ∪ Q)ᶜ) (near : ∀ q ∈ Q, q ∉ P → ∀ᶠ z in 𝓝 q, z ∉ P ∪ Q → z ∈ A ∪ B) :
    ∃ U V, Two (P ∪ Q)ᶜ U V ∧ A ⊆ U ∧ B ⊆ V :=
  by
  obtain ⟨a, ha⟩ := nA
  obtain ⟨b, hb⟩ := nB
  set W := (P ∪ Q)ᶜ with hW
  have oW : IsOpen W := (cP.union cQ).isClosed.isOpen_compl
  have sA : A ⊆ connectedComponentIn W a := pA.subset_connectedComponentIn ha hA
  have sB : B ⊆ connectedComponentIn W b := pB.subset_connectedComponentIn hb hB
  have cov : ∀ z ∈ W, z ∈ connectedComponentIn W a ∪ connectedComponentIn W b := fun z hz =>
    by
    by_contra hn
    have off : ∀ w ∈ connectedComponentIn W z, w ∉ A ∪ B := fun w hw h =>
      hn (h.imp (fun h => same hz hw (sA h)) fun h => same hz hw (sB h))
    have h1 : Pᶜ ⊆ connectedComponentIn W z :=
      spread oW fP ⟨z, fun h => hz (.inl h), mem_connectedComponentIn hz⟩ fun w hw hwW hc =>
        by
        obtain ⟨u, h2, h3⟩ :=
          mem_closure_iff_nhds.1 hc _ (near w ((not_not.1 hwW).resolve_left hw) hw)
        exact off u h3 (h2 (connectedComponentIn_subset _ _ h3))
    have h2 : Q ⊆ P := fun q hq =>
      by_contra fun h => connectedComponentIn_subset _ _ (h1 h) (.inr hq)
    exact hPQ (by rwa [inter_eq_self_of_subset_right h2])
  refine
    ⟨_, _,
      ⟨oW.connectedComponentIn, oW.connectedComponentIn, disjoint_left.2 fun w h1 h2 => ?_,
        Subset.antisymm
          (union_subset (connectedComponentIn_subset _ _) (connectedComponentIn_subset _ _))
          cov⟩,
      sA, sB⟩
  have e : connectedComponentIn W a = connectedComponentIn W b :=
    (connectedComponentIn_eq h1).trans (connectedComponentIn_eq h2).symm
  have h3 : W = connectedComponentIn W b :=
    Subset.antisymm (fun z hz => (cov z hz).elim (fun h => e ▸ h) id)
      (connectedComponentIn_subset _ _)
  exact
    hPQ
      (hJ P Q cP cQ pP pQ
        (show IsPreconnected W by rw [h3]; exact isPreconnected_connectedComponentIn))

/--
**Two full compact sets with a connected (or empty) intersection have a full union.** From
Janiszewski's first theorem, in Tau Ceti.
-/
theorem full_union {A B : Set ℂ} (hA : IsCompact A) (hB : IsCompact B)
    (fA : IsPreconnected Aᶜ) (fB : IsPreconnected Bᶜ) (h : IsPreconnected (A ∩ B)) :
    IsPreconnected (A ∪ B)ᶜ :=
  isPreconnected_of_forall_pair fun x hx y hy =>
    by
    rw [compl_union] at hx hy
    exact
      ⟨_, connectedComponentIn_subset _ x, mem_connectedComponentIn (by rwa [compl_union]),
        TauCeti.janiszewski hA.isClosed hB.isClosed hA.isBounded hB.isBounded h
          (fA.subset_connectedComponentIn hx.1 subset_rfl hy.1)
          (fB.subset_connectedComponentIn hx.2 subset_rfl hy.2),
        isPreconnected_connectedComponentIn⟩

/-- two full compact sets with one common point have a full union -/
theorem full_union_pt {A B : Set ℂ} {a : ℂ} (hA : IsCompact A) (hB : IsCompact B)
    (fA : IsPreconnected Aᶜ) (fB : IsPreconnected Bᶜ) (h : A ∩ B ⊆ { a }) :
    IsPreconnected (A ∪ B)ᶜ :=
  full_union hA hB fA fB (subsingleton_singleton.anti h).isPreconnected

/-- a finite disjoint union of full compact sets is full -/
theorem full_iUnion {ι : Type*} [Finite ι] {B : ι → Set ℂ} (h1 : ∀ i, IsCompact (B i))
    (h2 : ∀ i, IsPreconnected (B i)ᶜ) (h3 : ∀ i j, i ≠ j → Disjoint (B i) (B j)) :
    IsPreconnected (⋃ i, B i)ᶜ := by
  classical
  have := Fintype.ofFinite ι
  have key : ∀ s : Finset ι, IsPreconnected (⋃ i ∈ s, B i)ᶜ := fun s => by
    induction s using Finset.induction_on with
    | empty => simpa using isPreconnected_univ
    | insert i s hi ih =>
      rw [Finset.set_biUnion_insert]
      exact
        full_union (h1 i) (s.isCompact_biUnion fun j _ => h1 j) (h2 i) ih
          (by
            rw [(disjoint_iUnion₂_right.2 fun j hj =>
                  h3 i j fun e => hi (e ▸ hj)).inter_eq];
            exact isPreconnected_empty)
  simpa using key Finset.univ

/-- a compact set without holes is full -/
lemma full_iff {B : Set ℂ} (hB : IsCompact B) (h : TauCeti.filledHull B ⊆ B) :
    IsPreconnected Bᶜ :=
  by
  have h1 :=
    TauCeti.isConnected_compl_filledHull (E := ℂ)
      (by rw [Complex.rank_real_complex]; norm_num) hB.isBounded
  rw [h.antisymm TauCeti.subset_filledHull] at h1; exact h1.isPreconnected

/--
**A criterion of Eilenberg.** If `z - p` has a continuous logarithm on the compact set `K`, then
`p` is not in a bounded component of the complement of `K`.
-/
theorem unbounded_of_log {K : Set ℂ} (hK : IsCompact K) {p : ℂ} (_hp : p ∉ K) {l : ℂ → ℂ}
    (hl : ContinuousOn l K) (he : ∀ z ∈ K, exp (l z) = z - p) :
    ¬Bornology.IsBounded (connectedComponentIn Kᶜ p) := fun hb =>
  (TauCeti.hasContinuousLogOn_sub_iff_notMem_filledHull hK.isClosed hK.isBounded).1
    (TauCeti.hasContinuousLogOn_iff.2 ⟨l, hl, he⟩) (TauCeti.mem_filledHull_iff.2 hb)

/-- an arc does not separate the plane -/
theorem arc_full {γ : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b) (hγ : ContinuousOn γ (Icc a b))
    (hi : InjOn γ (Icc a b)) : IsPreconnected (γ '' Icc a b)ᶜ :=
  by
  rcases hab.eq_or_lt with rfl | hlt
  · rw [Icc_self, image_singleton];
    exact
      (isConnected_compl_singleton_of_one_lt_rank (by simp [Complex.rank_real_complex])
          _).isPreconnected
  let e := iccHomeoI a b hlt
  let p : Path (γ (e.symm 0)) (γ (e.symm 1)) :=
    ⟨⟨fun t => γ (e.symm t), hγ.domRestrict.comp e.symm.continuous⟩, rfl, rfl⟩
  have hp : range p = γ '' Icc a b := by
    rw [show (p : unitInterval → ℂ) = (Icc a b).domRestrict γ ∘ e.symm from rfl,
      e.symm.surjective.range_comp, range_domRestrict]
  rw [← hp];
  exact
    (p.isConnected_compl_range_of_injective fun s t h =>
        e.symm.injective (Subtype.ext (hi (e.symm s).property
            (e.symm t).property h))).isPreconnected

/-- two points are not connected -/
theorem two_points {X : Type*} [TopologicalSpace X] [T1Space X] {F : Set X} {x y : X}
    (h : F ⊆ { x, y }) (hx : x ∈ F) (hy : y ∈ F) (hne : x ≠ y) : ¬IsPreconnected F :=
  fun hF => hF.infinite_of_nontrivial ⟨x, hx, y, hy, hne⟩ ((toFinite { x, y }).subset h)

/-- in an open set, two points of a connected set are joined by a compact connected set -/
theorem link {W C : Set ℂ} (hW : IsOpen W) (hC : IsPreconnected C) (h : C ⊆ W) {a b : ℂ}
    (ha : a ∈ C) (hb : b ∈ C) : ∃ K ⊆ W, IsCompact K ∧ IsPreconnected K ∧ a ∈ K ∧ b ∈ K :=
  by
  obtain ⟨p, hp⟩ :=
    (hW.connectedComponentIn.isConnected_iff_isPathConnected.1
          (isConnected_connectedComponentIn_iff.2 (h ha))).joinedIn
      _ (mem_connectedComponentIn (h ha)) _ (hC.subset_connectedComponentIn ha h hb)
  exact
    ⟨range p, by rintro _ ⟨x, rfl⟩; exact connectedComponentIn_subset _ _ (hp x),
      isCompact_range p.continuous, isPreconnected_range p.continuous, ⟨0, p.source⟩, 1,
      p.target⟩

/-- an integer strictly between two consecutive ones -/
theorem noint {x x' : ℝ} (h : x < x') (h' : x' < x + 1) (n : ℤ) : x' ≠ x + n := fun e => by
  have h1 : (0 : ℤ) < n := by exact_mod_cast (by linarith : (0 : ℝ) < n)
  have h2 : n < (1 : ℤ) := by exact_mod_cast (by linarith : (n : ℝ) < 1)
  omega

/-- the complement of a closed disk is connected -/
theorem compl_closedBall (x : ℂ) (r : ℝ) : IsConnected (closedBall x r)ᶜ :=
  (TauCeti.isPathConnected_compl_closedBall (by simp [Complex.rank_real_complex]) x r).isConnected

/-- the complement of an open disk is connected -/
theorem compl_ball (x : ℂ) {r : ℝ} (hr : 0 < r) : IsPreconnected (ball x r)ᶜ := by
  rw [← interior_closedBall x hr.ne', ← closure_compl];
  exact (compl_closedBall x r).isPreconnected.closure

/-- a function without zeros on the plane has a logarithm -/
lemma exists_log2 {H : ℝ × ℝ → ℂ} (hH : Continuous H) (h0 : ∀ x, H x ≠ 0) :
    ∃ L : ℝ × ℝ → ℂ, Continuous L ∧ ∀ x, exp (L x) = H x :=
  by
  obtain ⟨L, ⟨-, hL⟩, -⟩ :=
    isCoveringMapOn_exp.existsUnique_continuousMap_lifts (⟨H, hH⟩ : C(ℝ × ℝ, ℂ)) (a₀ :=
      (0, 0)) (e₀ := log (H (0, 0))) (exp_log (h0 _)) (fun x => h0 x)
  exact ⟨L, L.continuous, fun x => congrFun hL x⟩

end MLC.Sides
