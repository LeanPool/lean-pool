/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.CyclicTowers.CWLocal

/-!
# A finite two-cell model of the cubical sphere

Write D for the unit disk in the sup norm on pairs of reals. The map
x ↦ (1 - ‖x‖, (1 - ‖x‖) • x) models the quotient collapsing the whole
boundary of D. Its image is Hausdorff. The two charts give a genuine
finite CW structure in the same universe as the target of the map test.
-/

@[expose] public section

open Set Metric Topology CyclicTowers.Topology
open OAI.EilenbergGanea.CWCover
open scoped unitInterval Topology.Homotopy
noncomputable section
namespace WhiteheadDirect.TwoSphere
universe u

/-- The two-dimensional coordinate space of the defining disk. -/
abbrev V := Fin 2 → ℝ
/-- The product of a radial coordinate and the disk coordinate space, lifted to the required
universe. -/
abbrev Ambient := ULift.{u} (ℝ × V)

/-- The point where the entire disk boundary is identified. -/
def pole : Ambient.{u} := ⟨0, 0⟩

/-- Multiply a disk point by its distance in norm from the boundary and remember the scale. -/
def fold (x : V) : Ambient.{u} := ⟨1 - ‖x‖, (1 - ‖x‖) • x⟩

theorem fold_continuous : Continuous fold.{u} :=
  continuous_uliftUp.comp ((continuous_const.sub continuous_norm).prodMk
    ((continuous_const.sub continuous_norm).smul continuous_id))

theorem fold_boundary {x : V} (hx : x ∈ sphere 0 1) : fold.{u} x = pole := by
  rw [mem_sphere, dist_zero_right] at hx
  simp [fold, hx, pole]

theorem height_ne {x : V} (hx : x ∈ ball 0 1) : 1 - ‖x‖ ≠ 0 := by
  rw [mem_ball, dist_zero_right] at hx
  exact sub_ne_zero.mpr hx.ne'

theorem fold_ne_pole {x : V} (hx : x ∈ ball 0 1) : fold.{u} x ≠ pole :=
  fun he => height_ne hx (congrArg (fun y : Ambient.{u} => y.down.1) he)

/-- Recover the disk coordinates by dividing by the nonzero scale away from the pole. -/
def read (z : Ambient.{u}) : V := z.down.1⁻¹ • z.down.2

theorem read_fold {x : V} (hx : x ∈ ball 0 1) : read (fold.{u} x) = x :=
  inv_smul_smul₀ (height_ne hx) _

/-- The nonzero-dimensional cell. -/
def face : PartialEquiv V Ambient.{u} where
  toFun := fold
  invFun := read
  source := ball 0 1
  target := fold '' ball 0 1
  map_source' := fun x hx => ⟨x, hx, rfl⟩
  map_target' := by
    rintro _ ⟨x, hx, rfl⟩
    rwa [read_fold hx]
  left_inv' := fun _ hx => read_fold hx
  right_inv' := by
    rintro _ ⟨x, hx, rfl⟩
    rw [read_fold hx]

theorem face_inverse : ContinuousOn face.{u}.symm face.target := by
  refine ((continuous_fst.comp continuous_uliftDown).continuousOn.inv₀ ?_).smul
    (continuous_snd.comp continuous_uliftDown).continuousOn
  rintro _ ⟨x, hx, rfl⟩
  exact height_ne hx

/-- The vertex to which the boundary is attached. -/
def vertex : PartialEquiv (Fin 0 → ℝ) Ambient.{u} where
  toFun := fun _ => pole
  invFun := fun _ => 0
  source := ball 0 1
  target := {pole}
  map_source' := fun _ _ => rfl
  map_target' := fun _ _ => by simp
  left_inv' := fun _ _ => Subsingleton.elim _ _
  right_inv' := fun _ hy => hy.symm

/-- The dimension indices of the CW sphere, with one vertex and one two-cell. -/
inductive Cell : ℕ → Type u where
  | point : Cell 0
  | disk : Cell 2

/-- The characteristic partial equivalence of the vertex or two-cell. -/
def chart : (n : ℕ) → Cell.{u} n → PartialEquiv (Fin n → ℝ) Ambient.{u}
  | _, .point => vertex
  | _, .disk => face

theorem no_cell (n : ℕ) (hn : 2 < n) : IsEmpty (Cell.{u} n) := by
  constructor
  intro i
  cases i <;> omega

theorem eventually_empty : ∀ᶠ n in Filter.atTop, IsEmpty (Cell.{u} n) :=
  Filter.eventually_atTop.mpr ⟨3, fun n hn => no_cell n hn⟩

theorem finite_cells (n : ℕ) : Finite (Cell.{u} n) := by
  let : Subsingleton (Cell.{u} n) := by
    constructor
    intro i j
    cases i <;> cases j <;> rfl
  infer_instance

/-- The image of the folded disk in the ambient product. -/
def carrier : Set Ambient.{u} := fold '' closedBall 0 1

/-- The finite CW structure on the folded sphere. -/
@[instance_reducible] def cw : CWComplex carrier.{u} := by
  refine CWComplex.mkFinite _ Cell chart eventually_empty finite_cells ?_ ?_ ?_ ?_ ?_ ?_
  · intro n i
    cases i <;> rfl
  · intro n i
    cases i
    · exact continuous_const.continuousOn
    · exact fold_continuous.continuousOn
  · intro n i
    cases i
    · exact continuous_const.continuousOn
    · exact face_inverse
  · rintro ⟨n,i⟩ _ ⟨m,j⟩ _ h
    cases i <;> cases j
    · exact (h rfl).elim
    · apply Set.disjoint_left.mpr
      rintro _ ⟨_,_,rfl⟩ ⟨x,hx,he⟩
      exact fold_ne_pole hx he
    · apply Set.disjoint_left.mpr
      rintro _ ⟨x,hx,rfl⟩ ⟨_,_,he⟩
      exact fold_ne_pole hx he.symm
    · exact (h rfl).elim
  · intro n i
    cases i
    · intro x hx
      rw [Subsingleton.elim x 0, mem_sphere, dist_self] at hx
      exact (zero_ne_one hx).elim
    · intro x hx
      refine mem_iUnion.mpr ⟨0, mem_iUnion.mpr ⟨by decide, mem_iUnion.mpr ⟨Cell.point, ?_⟩⟩⟩
      exact ⟨0, by simp, (fold_boundary hx).symm⟩
  · apply Set.Subset.antisymm
    · apply iUnion_subset
      intro n
      apply iUnion_subset
      intro i
      cases i
      · rintro _ ⟨_, _, rfl⟩
        have h : (1 : V) ∈ sphere 0 1 := by simp
        exact ⟨1, sphere_subset_closedBall h, fold_boundary h⟩
      · exact Set.Subset.rfl
    · exact fun _ hx => mem_iUnion.mpr ⟨2, mem_iUnion.mpr ⟨Cell.disk, hx⟩⟩

/-- The folded sphere packaged as a CW stage of dimension at most two. -/
def stage : Stage.{u} :=
  { ambient := Ambient, carrier := carrier, cw := cw, dim := no_cell }

theorem finite : CWComplex.Finite stage.{u}.carrier where
  eventually_isEmpty_cell := eventually_empty
  finite_cell := finite_cells

/-- Send a point of the coordinate disk to its folded image in the sphere. -/
def quotient : C(Disk 2, stage.{u}.carrier) :=
  ⟨fun x => ⟨fold x.val, x.val, x.property, rfl⟩,
    (fold_continuous.comp continuous_subtype_val).subtype_mk _⟩

theorem quotient_map : IsQuotientMap quotient.{u} := by
  refine IsQuotientMap.of_surjective_continuous ?_ quotient.continuous
  rintro ⟨_,x,hx,rfl⟩
  exact ⟨⟨x,hx⟩, rfl⟩

theorem connected : ConnectedSpace stage.{u}.carrier :=
  quotient_map.surjective.connectedSpace quotient.continuous

theorem same_fiber {x y : Disk 2} (he : quotient.{u} x = quotient y) :
    x = y ∨ x.val ∈ sphere 0 1 ∧ y.val ∈ sphere 0 1 := by
  have he' : fold.{u} x.val = fold y.val := congrArg Subtype.val he
  have hh : 1 - ‖x.val‖ = 1 - ‖y.val‖ :=
    congrArg (fun z : Ambient.{u} => z.down.1) he'
  have hn : ‖x.val‖ = ‖y.val‖ := by linarith
  by_cases hx : ‖x.val‖ = 1
  · right
    simp [← hn, hx]
  · have hx' : x.val ∈ ball 0 1 := by
      have h := x.property
      rw [mem_closedBall, dist_zero_right] at h
      rw [mem_ball, dist_zero_right]
      exact lt_of_le_of_ne h hx
    have hy' : y.val ∈ ball 0 1 := by
      rw [mem_ball, dist_zero_right, ← hn]
      simpa only [mem_ball, dist_zero_right] using hx'
    exact Or.inl (Subtype.ext ((read_fold hx').symm.trans
      ((congrArg read he').trans (read_fold hy'))))

/-- The boundary sphere of the coordinate disk. -/
abbrev Rim := sphere (0 : V) 1

/-- View a point of the boundary sphere as a point of the disk. -/
def rimMap : C(Rim, Disk 2) :=
  ⟨fun x => ⟨x.val, sphere_subset_closedBall x.property⟩,
    continuous_subtype_val.subtype_mk _⟩

theorem rim_connected : PathConnectedSpace Rim := by
  apply isPathConnected_iff_pathConnectedSpace.mp
  apply isPathConnected_sphere _ _ zero_le_one
  apply Module.one_lt_rank_of_one_lt_finrank
  simp [V]

theorem rim_image (a b : Rim) : quotient.{u} (rimMap a) = quotient (rimMap b) :=
  Subtype.ext ((fold_boundary a.property).trans (fold_boundary b.property).symm)

/-- In every covering, a lift of the characteristic disk descends to a
section, because the whole boundary is connected and lies over one point. -/
theorem section_of_cover {E : Type*} [TopologicalSpace E]
    {p : E → stage.{u}.carrier} (hp : IsCoveringMap p) (hs : Function.Surjective p) :
    ∃ s : C(stage.{u}.carrier, E), ∀ z, p (s z) = z := by
  obtain ⟨e, he⟩ := hs (quotient (diskCenter 2))
  obtain ⟨g, ⟨_, hg⟩, _⟩ :=
    OAI.EilenbergGanea.CoverTopology.existsUnique_lift_contractible hp quotient _ e he
  have hf : Function.FactorsThrough g quotient.{u} := by
    intro x y heq
    rcases same_fiber heq with heq | ⟨hx,hy⟩
    · exact congrArg g heq
    let := rim_connected
    refine hp.const_of_comp (g.comp rimMap).continuous ?_ ⟨x.val,hx⟩ ⟨y.val,hy⟩
    intro a b
    exact (congrFun hg (rimMap a)).trans
      ((rim_image a b).trans (congrFun hg (rimMap b)).symm)
  refine ⟨quotient_map.lift g hf, ?_⟩
  intro z
  obtain ⟨x, rfl⟩ := quotient_map.surjective z
  exact (congrArg p (DFunLike.congr_fun (quotient_map.lift_comp g hf) x)).trans
    (congrFun hg x)

/-- A connected covering with a section has only one sheet. -/
theorem covering_injective {E : Type*} [TopologicalSpace E] [PreconnectedSpace E]
    {p : E → stage.{u}.carrier} (hp : IsCoveringMap p) (hs : Function.Surjective p) :
    Function.Injective p := by
  obtain ⟨s, hs⟩ := section_of_cover hp hs
  let a := quotient.{u} (diskCenter 2)
  have he : s ∘ p = id :=
    hp.eq_of_comp_eq (s.continuous.comp hp.continuous) continuous_id
      (funext fun x => hs (p x)) (s a) (congrArg s (hs a))
  exact Function.LeftInverse.injective (fun x => congrFun he x)

/-- Realize a putative epimorphism by its ordinary character covering.
Freeness of deck translation contradicts the preceding one-sheet result. -/
theorem no_epi (x : stage.{u}.carrier) : ¬ MapsOntoZ (FundamentalGroup stage.carrier x) := by
  rintro ⟨χ,hχ⟩
  let : ConnectedSpace stage.{u}.carrier := connected
  obtain ⟨E, _, p, ⟨hp, hs, hc, D, h0, _, hd, hu⟩, e, _, _⟩ :=
    topologicalCovers stage x χ hχ
  let := hc
  have h1 : D 1 e = e := covering_injective hp hs (hd 1 e)
  exact zero_ne_one ((hu e e rfl).unique (h0 e) h1)

end WhiteheadDirect.TwoSphere
