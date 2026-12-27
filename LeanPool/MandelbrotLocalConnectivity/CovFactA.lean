/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import Mathlib.Topology.Subpath
public import LeanPool.MandelbrotLocalConnectivity.SurfaceCoverCountA

/-! # Existence of coverings (Hatcher, Proposition 1.36)

Let `Y` be path connected, locally path connected and semilocally simply connected, `y ∈ Y`, `Γ ≤
π₁(Y, y)`. The covering is built as a fiber bundle whose fiber is the discrete set `F` of the
cosets of `Γ`.
Each point `i` has an open path connected neighborhood `U i`, and classes `A i x` of paths from
`y` to `x ∈ U i` that change inside `U i` by paths in `U i`. The coordinate change from `i` to `j`
over `x` is the right multiplication
by the class of `A i x · (A j x)⁻¹`; it is locally constant in `x`. -/

@[expose] public section

open Set Filter Topology CategoryTheory unitInterval

noncomputable section

namespace MLC.CovF
variable {Y : Type} [TopologicalSpace Y]

/-- the points of `Y` as objects of the fundamental groupoid -/
abbrev pt (x : Y) : FundamentalGroupoid Y := ⟨x⟩

/-- the class of a path as an arrow -/
abbrev cl {a b : Y} (γ : Path a b) : pt a ⟶ pt b := Path.Homotopic.Quotient.mk γ

lemma cl_trans {a b c : Y} (γ : Path a b) (δ : Path b c) : cl (γ.trans δ) = cl γ ≫ cl δ := rfl

lemma cl_surj {a b : Y} (g : pt a ⟶ pt b) : ∃ γ : Path a b, cl γ = g :=
  Path.Homotopic.Quotient.mk_surjective g

/-- neighborhoods and classes of paths -/
structure Sys (y : Y) where
  /-- The neighborhood chosen for each point of the base space. -/
  U : Y → Set Y
  isOpen : ∀ i, IsOpen (U i)
  mem : ∀ i, i ∈ U i
  /-- The path classes from the base point used as local sections of the covering. -/
  A : ∀ (_ x : Y), pt y ⟶ pt x
  loc : ∀ i x x', x ∈ U i → ∀ s : Path x x', range s ⊆ U i → A i x' = A i x ≫ cl s

lemma exists_sys [PathConnectedSpace Y] [LocallyPathConnectedSpace Y]
    (hs : ∀ y : Y, ∃ U ∈ 𝓝 y, ∀ γ : Path y y, range γ ⊆ U → γ.Homotopic (.refl y)) (y : Y) :
    Nonempty (Sys y) := by
  classical
  choose V hV hVl using hs
  have hw :
    ∀ i x,
      ∃ w : Path i x, x ∈ pathComponentIn (interior (V i)) i → ∀ t, w t ∈ interior (V i) :=
    fun i x => by
    by_cases hx : x ∈ pathComponentIn (interior (V i)) i
    · exact ⟨JoinedIn.somePath hx, fun _ => JoinedIn.somePath_mem hx⟩
    · exact ⟨PathConnectedSpace.somePath i x, fun h => absurd h hx⟩
  choose w hw using hw
  refine
    ⟨⟨fun i => pathComponentIn (interior (V i)) i, fun i =>
        isOpen_interior.pathComponentIn _, fun i =>
        mem_pathComponentIn_self (mem_interior_iff_mem_nhds.2 (hV i)), fun i x =>
        cl (PathConnectedSpace.somePath y i) ≫ cl (w i x), fun i x x' hx s hsU => ?_⟩⟩
  have hx' : x' ∈ pathComponentIn (interior (V i)) i := hsU ⟨1, s.target⟩
  have h1 : cl (((w i x).trans s).trans (w i x').symm) = 𝟙 _ :=
    Path.Homotopic.Quotient.eq.2
      (hVl i _
        (by
          rw [Path.trans_range, Path.trans_range, Path.symm_range]
          refine union_subset (union_subset ?_ fun z hz => ?_) ?_
          · rintro _ ⟨t, rfl⟩; exact interior_subset (hw i x hx t)
          · exact interior_subset (pathComponentIn_subset (hsU hz))
          · rintro _ ⟨t, rfl⟩; exact interior_subset (hw i x' hx' t)))
  have h2 : (cl (w i x) ≫ cl s) ≫ inv (cl (w i x')) = 𝟙 _ := by
    rw [← h1, ← Groupoid.inv_eq_inv]; rfl
  rw [IsIso.comp_inv_eq, Category.id_comp] at h2
  rw [Category.assoc, h2]

variable {y : Y} (Γ : Subgroup (FundamentalGroup Y y))

/-- the relation of the cosets of `Γ` -/
def rel : Setoid (pt y ⟶ pt y)
    where
  r a b := (End.of (a ≫ inv b) : FundamentalGroup Y y) ∈ Γ
  iseqv := by
    refine ⟨fun a => ?_, fun {a b} h => ?_, fun {a b c} h k => ?_⟩
    · rw [IsIso.hom_inv_id]; exact Γ.one_mem
    · have := Γ.inv_mem h
      rwa [show (End.of (a ≫ inv b) : FundamentalGroup Y y)⁻¹ = End.of (b ≫ inv a) from
          inv_eq_of_mul_eq_one_left
            (by change End.of ((a ≫ inv b) ≫ b ≫ inv a) = End.of (𝟙 _); simp)] at
        this
    · have := Γ.mul_mem k h
      rwa [show
          (End.of (b ≫ inv c) : FundamentalGroup Y y) * End.of (a ≫ inv b) =
            End.of (a ≫ inv c)
          from by change End.of ((a ≫ inv b) ≫ b ≫ inv c) = _; simp] at
        this

/-- the fiber -/
def F : Type := Quotient (rel Γ)

instance : TopologicalSpace (F Γ) := ⊥
instance : DiscreteTopology (F Γ) := ⟨rfl⟩

/-- the coset of a class -/
def co (g : pt y ⟶ pt y) : F Γ := Quotient.mk (rel Γ) g

variable {Γ}

lemma co_eq {a b : pt y ⟶ pt y} :
    co Γ a = co Γ b ↔ (End.of (a ≫ inv b) : FundamentalGroup Y y) ∈ Γ :=
  Quotient.eq (r := rel Γ)

variable (Γ) in
/-- right multiplication -/
def act (u : pt y ⟶ pt y) : F Γ → F Γ :=
  Quotient.map' (s₁ := rel Γ) (s₂ := rel Γ) (· ≫ u) fun a b (h : _ ∈ Γ) =>
    by
    change _ ∈ Γ
    rwa [show (a ≫ u) ≫ inv (b ≫ u) = a ≫ inv b by simp]

@[simp] lemma act_co (u g : pt y ⟶ pt y) : act Γ u (co Γ g) = co Γ (g ≫ u) := rfl

lemma co_surj (v : F Γ) : ∃ g, co Γ g = v := Quotient.exists_rep v

variable (S : Sys y)

/-- inside `U i ∩ U j` the coordinate change does not vary along paths -/
lemma trans_loc {i j x x' : Y} (hi : x ∈ S.U i) (hj : x ∈ S.U j) (s : Path x x')
    (h1 : range s ⊆ S.U i) (h2 : range s ⊆ S.U j) :
    S.A i x' ≫ inv (S.A j x') = S.A i x ≫ inv (S.A j x) := by
  rw [S.loc i x x' hi s h1, S.loc j x x' hj s h2]; simp

variable (Γ) in
/-- the bundle -/
def core [LocallyPathConnectedSpace Y] : FiberBundleCore Y Y (F Γ)
    where
  baseSet := S.U
  isOpen_baseSet := S.isOpen
  indexAt := id
  mem_baseSet_at := S.mem
  coordChange i j x := act Γ (S.A i x ≫ inv (S.A j x))
  coordChange_self i x _ v := by obtain ⟨g, rfl⟩ := co_surj v; simp
  continuousOn_coordChange i
    j := by
    rintro ⟨x, v⟩ ⟨⟨hi, hj⟩, -⟩
    have hO : S.U i ∩ S.U j ∈ 𝓝 x := ((S.isOpen i).inter (S.isOpen j)).mem_nhds ⟨hi, hj⟩
    obtain ⟨W, ⟨hW, hWp, hWs⟩, -⟩ :=
      (pathConnected_subset_basis ((S.isOpen i).inter (S.isOpen j)) ⟨hi, hj⟩).mem_iff.1 hO
    refine
      ContinuousAt.continuousWithinAt
        (continuousAt_const.congr (f := fun _ => act Γ (S.A i x ≫ inv (S.A j x)) v) ?_)
    rw [nhds_prod_eq, nhds_discrete (F Γ)]
    filter_upwards [prod_mem_prod hW (mem_pure.2 (mem_singleton v))] with ⟨x', v'⟩ ⟨h1, h2⟩
    obtain ⟨s, hs⟩ := hWp.joinedIn x (mem_of_mem_nhds hW) x' h1
    have hr : range s ⊆ S.U i ∩ S.U j := by rintro _ ⟨t, rfl⟩; exact hWs (hs t)
    rw [mem_singleton_iff.1 h2,
      trans_loc S hi hj s (hr.trans inter_subset_left) (hr.trans inter_subset_right)]
  coordChange_comp i j k x _ v := by obtain ⟨g, rfl⟩ := co_surj v; simp

variable [LocallyPathConnectedSpace Y]

variable (Γ) in
/-- the point over `x` that belongs to a class of paths from `y` to `x` -/
def ep {x : Y} (g : pt y ⟶ pt x) : (core Γ S).TotalSpace := ⟨x, co Γ (g ≫ inv (S.A x x))⟩

lemma ep_surj (e : (core Γ S).TotalSpace) : ∃ g : pt y ⟶ pt e.proj, ep Γ S g = e := by
  obtain ⟨x, v⟩ := e
  obtain ⟨g, rfl⟩ := co_surj v
  exact ⟨g ≫ S.A x x, by simp [ep]⟩

lemma cov : IsCoveringMap (core Γ S).proj := FiberBundle.isCoveringMap

/-- the initial part of a path -/
def ini {x : Y} (γ : Path y x) (t : I) : Path y (γ t) := (γ.subpath 0 t).cast γ.source.symm rfl

omit [LocallyPathConnectedSpace Y] in
lemma cast_hom {a a' b : Y} (h : a' = a) {p q : Path a b} (H : p.Homotopic q) :
    (p.cast h rfl).Homotopic (q.cast h rfl) := by subst h; exact H

omit [LocallyPathConnectedSpace Y] in
lemma ini_trans {x : Y} (γ : Path y x) (t s : I) :
    cl (ini γ s) = cl (ini γ t) ≫ cl (γ.subpath t s) :=
  by
  have h := cast_hom γ.source.symm (Path.Homotopic.subpath_trans_subpath γ 0 t s)
  exact (Path.Homotopic.Quotient.eq.2 h).symm

/-- the lift of a path -/
theorem exists_lift {x : Y} (γ : Path y x) :
    ∃ δ : Path (ep Γ S (𝟙 (pt y))) (ep Γ S (cl γ)), ∀ t, (δ t).proj = γ t :=
  by
  set E : I → (core Γ S).TotalSpace := fun t => ep Γ S (cl (ini γ t)) with hE
  have hc : Continuous E :=
    continuous_iff_continuousAt.2 fun t =>
      by
      refine
        ((core Γ S).localTriv (γ t)).continuousAt_of_comp_left
          (γ.continuous.continuousAt (x := t)) (S.mem _) ?_
      have h1 : ∀ᶠ s in 𝓝 t, uIcc t s ⊆ γ ⁻¹' S.U (γ t) :=
        ((tendsto_const_nhds (x := t)).uIcc tendsto_id).eventually
          (eventually_smallSets_subset.2
            (γ.continuous.continuousAt.preimage_mem_nhds ((S.isOpen _).mem_nhds (S.mem _))))
      refine
        (γ.continuous.continuousAt.prodMk
              (continuousAt_const (y := co Γ (cl (ini γ t) ≫ inv (S.A (γ t) (γ t)))))).congr
          ?_
      filter_upwards [h1] with s hs
      have h2 : range (γ.subpath t s) ⊆ S.U (γ t) := by
        rw [Path.range_subpath]
        exact image_subset_iff.2 hs
      change
        (γ s, _) =
          (γ s,
            act Γ (S.A (γ s) (γ s) ≫ inv (S.A (γ t) (γ s)))
              (co Γ (cl (ini γ s) ≫ inv (S.A (γ s) (γ s)))))
      rw [act_co, ini_trans γ t s, S.loc (γ t) (γ t) (γ s) (S.mem _) _ h2]
      simp
  have key :
    ∀ (x' : Y) (h : x' = x) (δ : Path y x'),
      (∀ t, δ t = γ t) → ep Γ S (cl δ) = ep Γ S (cl γ) :=
    by rintro x' rfl δ h; congr 2; exact Path.ext (funext h)
  have key0 :
    ∀ (x' : Y) (h : x' = y) (δ : Path y x'),
      (∀ t, δ t = y) → ep Γ S (cl δ) = ep Γ S (𝟙 (pt y)) :=
    by rintro x' rfl δ h; congr 1; exact congrArg cl (Path.ext (funext h) : δ = Path.refl _)
  exact
    ⟨⟨⟨E, hc⟩, key0 _ γ.source _ fun t => by simp [ini, Path.subpath],
        key _ γ.target _ fun t => by simp [ini, Path.subpath]⟩,
      fun t => rfl⟩

lemma ep_eq_one {g : pt y ⟶ pt y} :
    ep Γ S g = ep Γ S (𝟙 (pt y)) ↔ (End.of g : FundamentalGroup Y y) ∈ Γ :=
  (Bundle.TotalSpace.mk_inj (E := (core Γ S).Fiber)).trans (co_eq.trans (by simp))

omit [LocallyPathConnectedSpace Y] in
/-- the induced homomorphism on the class of a loop -/
lemma map_cl {Z : Type} [TopologicalSpace Z] (p : C(Z, Y)) {z : Z} {y : Y} (h : p z = y)
    (δ : Path z z) :
    FundamentalGroup.mapOfEq p h (FundamentalGroup.fromPath (.mk δ)) =
      End.of (cl ((δ.map p.continuous).cast h.symm h.symm)) :=
  FundamentalGroup.mapOfEq_apply p h _

end MLC.CovF

namespace MLC.SCov
open MLC.CovF

/-- **Existence of coverings** -/
theorem covFact : CovFact := fun Y _ _ _ hs y Γ =>
  by
  obtain ⟨S⟩ := exists_sys hs y
  have hC := cov (Γ := Γ) S
  refine
    ⟨(core Γ S).TotalSpace, inferInstance, ⟨_, hC.continuous⟩, ep Γ S (𝟙 (pt y)), rfl, ?_,
      hC, ?_⟩
  · refine ⟨⟨ep Γ S (𝟙 (pt y))⟩, ?_⟩
    have h : ∀ e : (core Γ S).TotalSpace, Joined (ep Γ S (𝟙 (pt y))) e := fun e =>
      by
      obtain ⟨g, hg⟩ := ep_surj S e
      obtain ⟨γ, rfl⟩ := cl_surj g
      obtain ⟨δ, -⟩ := exists_lift (Γ := Γ) S γ
      rw [← hg]; exact ⟨δ⟩
    exact fun a b => (h a).symm.trans (h b)
  · ext g
    constructor
    · rintro ⟨q, rfl⟩
      obtain ⟨q⟩ := q
      obtain ⟨δ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective q
      obtain ⟨δ', h'⟩ := exists_lift (Γ := Γ) S (δ.map hC.continuous)
      have h1 : (δ : I → (core Γ S).TotalSpace) = δ' :=
        hC.eq_of_comp_eq δ.continuous δ'.continuous (funext fun t => (h' t).symm) 0
          (by rw [δ.source, δ'.source])
      have h2 : ep Γ S (cl (δ.map hC.continuous)) = ep Γ S (𝟙 (pt y)) := by
        rw [← δ'.target, ← h1, δ.target]
      have h3 := map_cl ⟨_, hC.continuous⟩ (z := ep Γ S (𝟙 (pt y))) (y := y) rfl δ
      exact (congrArg (· ∈ Γ) h3).mpr ((ep_eq_one S).1 h2)
    · intro hg
      obtain ⟨g⟩ := g
      obtain ⟨γ, rfl⟩ := cl_surj g
      obtain ⟨δ, h⟩ := exists_lift (Γ := Γ) S γ
      refine ⟨FundamentalGroup.fromPath (.mk (δ.cast rfl ((ep_eq_one S).2 hg).symm)), ?_⟩
      refine (map_cl ⟨_, hC.continuous⟩ (z := ep Γ S (𝟙 (pt y))) (y := y) rfl _).trans ?_
      exact congrArg (fun γ => End.of (cl γ)) (Path.ext (funext h))

end MLC.SCov

end
