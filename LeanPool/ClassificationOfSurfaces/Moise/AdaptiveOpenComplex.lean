/-
Copyright (c) 2026 ClassificationOfSurfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryan McCorvie, Jack McCarthy
-/
module

public import LeanPool.ClassificationOfSurfaces.Moise.OpenMidpointComplex
public import LeanPool.ClassificationOfSurfaces.Moise.LocallyFiniteTriangulation

/-!
# Adaptive midpoint tiles in an open polyhedron

Select the first triangle in each midpoint-descendant chain whose complete carrier lies in an
open set.  These triangles cover the open set and form a locally finite hierarchical tiling.
Their edges need not yet form a conforming simplicial complex: a coarse edge may contain several
edges of finer adjacent tiles.  The next layer resolves precisely those hanging vertices.
-/

@[expose] public section

open scoped BigOperators

namespace LeanEval
namespace Topology
namespace ClassificationOfSurfaces
namespace Moise

namespace IntrinsicTwoComplex

variable (K : IntrinsicTwoComplex) (U : Set K.realization)

/-- A maximal face at midpoint level `n`. -/
abbrev LevelFace (n : ℕ) := (K.safeSubdivision n).refined.Face

/-- The carrier of a level face, transported back to the original realization. -/
noncomputable def levelFaceCarrier {n : ℕ} (t : K.LevelFace n) : Set K.realization :=
  (K.safeSubdivision n).homeo ''
    (K.safeSubdivision n).refined.faceCarrier t.val

theorem isCompact_levelFaceCarrier {n : ℕ} (t : K.LevelFace n) :
    IsCompact (K.levelFaceCarrier t) :=
  ((K.safeSubdivision n).refined.faceCarrier_closed t.val).isCompact.image
    (K.safeSubdivision n).homeo.continuous

/-- A hereditary rule selecting sufficiently small level faces inside `U`.

The default rule is simple containment in `U`.  A stricter local rule can be installed as a
local instance, allowing the conforming adaptive fan construction to be reused for open-cover,
oscillation, separation, and boundary-control requirements. -/
class AdaptiveSafety (K : IntrinsicTwoComplex) (U : Set K.realization) where
  /-- The `safe` declaration. -/
  safe : {n : ℕ} → K.LevelFace n → Prop
  carrier_subset : ∀ {n : ℕ} {t : K.LevelFace n}, safe t →
    K.levelFaceCarrier t ⊆ U
  hereditary : ∀ {n m : ℕ} {s : K.LevelFace n} {t : K.LevelFace m},
    K.levelFaceCarrier t ⊆ K.levelFaceCarrier s → safe s → safe t

/-- The original safety rule: a face is safe exactly when its carrier lies in `U`.  Its low
priority lets a quantitative chart-control rule override it locally without changing any of the
adaptive combinatorial APIs. -/
instance (priority := 100) defaultAdaptiveSafety : AdaptiveSafety K U where
  safe t := K.levelFaceCarrier t ⊆ U
  carrier_subset ht := ht
  hereditary hts hs := hts.trans hs

/-- The active safety predicate. -/
def LevelFace.IsSafe [AdaptiveSafety K U] {n : ℕ} (t : K.LevelFace n) : Prop :=
  AdaptiveSafety.safe (K := K) (U := U) t

theorem levelFace_isSafe_iff {n : ℕ} (t : K.LevelFace n) :
    @LevelFace.IsSafe K U (defaultAdaptiveSafety K U) n t ↔
      t.val ∈ K.safeFaces U n := by
  classical
  change (K.levelFaceCarrier t ⊆ U) ↔ _
  rw [safeFaces, Finset.mem_filter]
  constructor
  · intro ht
    refine ⟨t.property, ?_⟩
    intro x hx
    exact ht ⟨x, hx, rfl⟩
  · rintro ⟨-, ht⟩
    rintro z ⟨x, hx, rfl⟩
    exact ht x hx

/-- The chosen parent one level above an iterated midpoint face. -/
noncomputable def levelParentFace (n : ℕ) (t : K.LevelFace (n + 1)) : K.LevelFace n := by
  let R := K.safeSubdivision n
  change R.refined.midpointComplex.Face at t
  exact R.refined.midpointParentFace t

/-- Local attainability hypotheses for an adaptive safety rule.  The first field guarantees
coverage.  The second says that sufficiently fine children meeting a fixed neighborhood have a
safe parent; this is exactly the condition that makes first-safe faces locally finite. -/
class AdaptiveSafety.IsAdmissible [AdaptiveSafety K U] : Prop where
  exists_safe : IsOpen U → ∀ {p : K.realization}, p ∈ U →
    ∃ (n : ℕ) (t : K.LevelFace n),
      LevelFace.IsSafe K U t ∧ p ∈ K.levelFaceCarrier t
  locally_parent_safe : IsOpen U → ∀ p : U,
    ∃ ε : ℝ, 0 < ε ∧ ∃ N : ℕ,
      ∀ n : ℕ, N ≤ n → ∀ t : K.LevelFace (n + 1),
        (K.levelFaceCarrier t ∩ Metric.ball p.val (ε / 2)).Nonempty →
          LevelFace.IsSafe K U (K.levelParentFace n t)

theorem levelFaceCarrier_subset_parent (n : ℕ) (t : K.LevelFace (n + 1)) :
    K.levelFaceCarrier t ⊆ K.levelFaceCarrier (K.levelParentFace n t) := by
  let R := K.safeSubdivision n
  change R.refined.midpointComplex.Face at t
  rintro z ⟨x, hx, rfl⟩
  let p : R.refined.realization := R.refined.midpointHomeomorph x
  refine ⟨p, ?_, rfl⟩
  exact R.refined.midpointEval_mem_parentFace
    (R.refined.midpointParentFace t) (R.refined.midpointFace_mem_parent t) x hx

/-- Every point of a level face lies in a child face at the next midpoint level whose entire
transported carrier remains in the parent carrier. -/
theorem exists_levelFace_succ_containing {n : ℕ} (t : K.LevelFace n)
    {p : K.realization} (hp : p ∈ K.levelFaceCarrier t) :
    ∃ u : K.LevelFace (n + 1),
      p ∈ K.levelFaceCarrier u ∧
        K.levelFaceCarrier u ⊆ K.levelFaceCarrier t := by
  let R := K.safeSubdivision n
  obtain ⟨x, hxt, hxp⟩ := hp
  obtain ⟨y, s, hsOver, hys, heval⟩ :=
    R.refined.exists_midpoint_preimage_in_face t x hxt
  have hsFace : s ∈ R.refined.midpointComplex.faces := by
    change s ∈ R.refined.midpointFaces
    rw [IntrinsicTwoComplex.midpointFaces]
    exact Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ _, hsOver⟩
  let u : K.LevelFace (n + 1) := by
    change R.refined.midpointComplex.Face
    exact ⟨s, hsFace⟩
  refine ⟨u, ?_, ?_⟩
  · refine ⟨y, hys, ?_⟩
    change R.homeo (R.refined.midpointHomeomorph y) = p
    rw [R.refined.midpointHomeomorph_apply]
    have hxy : R.refined.midpointEval y = x := Subtype.ext heval
    rw [hxy]
    exact hxp
  · rintro q ⟨z, hzu, rfl⟩
    let w : R.refined.realization := R.refined.midpointEval z
    refine ⟨w, ?_, rfl⟩
    exact R.refined.midpointEval_mem_parentFace t hsOver z hzu

/-- Containment in an open set is an admissible adaptive safety rule. -/
instance (priority := 100) defaultAdaptiveSafety_admissible :
    @AdaptiveSafety.IsAdmissible K U (defaultAdaptiveSafety K U) := by
  refine { exists_safe := ?_, locally_parent_safe := ?_ }
  · intro hU p hp
    classical
    obtain ⟨n, hn⟩ := K.mem_safeStageSupport_of_mem U hU hp
    obtain ⟨x, hx⟩ := hn
    rcases x.property.2 with ⟨t, ht, hxt⟩
    let q : (K.safeSubdivision n).refined.realization :=
      (K.safeSubdivision n).refined.restrictFacesInclusion
        (fun s ↦ s ∈ K.safeFaces U n) x
    have htParts := (@Finset.mem_filter _ (fun t ↦ t ∈ K.safeFaces U n)
      (K.safeFacesDecidablePred U n) _ _).mp ht
    let T : K.LevelFace n := ⟨t, htParts.1⟩
    refine ⟨n, T, ?_, q, hxt, hx⟩
    change K.levelFaceCarrier T ⊆ U
    rintro z ⟨y, hy, rfl⟩
    exact (Finset.mem_filter.mp htParts.2).2 y hy
  · intro hU p
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU p.val p.property
    have hε2 : 0 < ε / 2 := half_pos hε
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε2
      (by norm_num : (1 / 2 : ℝ) < 1)
    refine ⟨ε, hε, N, ?_⟩
    intro n hNn t hinter
    change K.levelFaceCarrier (K.levelParentFace n t) ⊆ U
    obtain ⟨z, hzFace, hzBall⟩ := hinter
    have hzParent : z ∈ K.levelFaceCarrier (K.levelParentFace n t) :=
      K.levelFaceCarrier_subset_parent n t hzFace
    have hpow : (1 / 2 : ℝ) ^ n < ε / 2 := by
      exact (pow_le_pow_of_le_one (by norm_num) (by norm_num) hNn).trans_lt hN
    intro y hy
    apply hball
    rw [Metric.mem_ball]
    calc
      dist y p.val ≤ dist y z + dist z p.val := dist_triangle _ _ _
      _ ≤ (1 / 2 : ℝ) ^ n + dist z p.val := by
        gcongr
        obtain ⟨y', hy', rfl⟩ := hy
        obtain ⟨z', hz', hz'eq⟩ := hzParent
        have hz'eq' : (K.safeSubdivision n).homeo z' = z := hz'eq
        rw [← hz'eq']
        exact K.iteratedMidpointSubdivision_meshLE n
          (K.levelParentFace n t).val (K.levelParentFace n t).property y' hy' z' hz'
      _ < ε / 2 + ε / 2 := add_lt_add hpow hzBall
      _ = ε := by ring

variable [AdaptiveSafety K U]

/-- Iterating the preceding child-cover lemma gives a face at every later level through a
chosen point, with carrier contained in the original face. -/
theorem exists_levelFace_add_containing (n k : ℕ) (t : K.LevelFace n)
    {p : K.realization} (hp : p ∈ K.levelFaceCarrier t) :
    ∃ u : K.LevelFace (n + k),
      p ∈ K.levelFaceCarrier u ∧
        K.levelFaceCarrier u ⊆ K.levelFaceCarrier t := by
  induction k with
  | zero => exact ⟨t, hp, Set.Subset.rfl⟩
  | succ k ih =>
      obtain ⟨s, hps, hst⟩ := ih
      obtain ⟨u, hpu, hus⟩ := K.exists_levelFace_succ_containing s hps
      have hcarrier : K.levelFaceCarrier u ⊆ K.levelFaceCarrier t := hus.trans hst
      simpa only [Nat.add_assoc] using ⟨u, hpu, hcarrier⟩

/-- A level face is exactly the union of its faces at any prescribed later midpoint level.
The descendant condition is stated geometrically, which avoids choosing a combinatorial parent
for faces meeting an old edge. -/
theorem levelFaceCarrier_eq_iUnion_descendants (n k : ℕ) (t : K.LevelFace n) :
    K.levelFaceCarrier t =
      ⋃ u : K.LevelFace (n + k),
        ⋃ (_ : K.levelFaceCarrier u ⊆ K.levelFaceCarrier t),
          K.levelFaceCarrier u := by
  apply Set.Subset.antisymm
  · intro p hp
    obtain ⟨u, hpu, hut⟩ := K.exists_levelFace_add_containing n k t hp
    exact Set.mem_iUnion.mpr ⟨u, Set.mem_iUnion.mpr ⟨hut, hpu⟩⟩
  · intro p hp
    obtain ⟨u, hp⟩ := Set.mem_iUnion.mp hp
    obtain ⟨hut, hpu⟩ := Set.mem_iUnion.mp hp
    exact hut hpu

/-- Exact intersection formula for two transported faces at the same midpoint level. -/
theorem levelFaceCarrier_inter {n : ℕ} (s t : K.LevelFace n) :
    K.levelFaceCarrier s ∩ K.levelFaceCarrier t =
      (K.safeSubdivision n).homeo ''
        (K.safeSubdivision n).refined.faceCarrier (s.val ∩ t.val) := by
  rw [levelFaceCarrier, levelFaceCarrier,
    ← Set.image_inter (K.safeSubdivision n).homeo.injective,
    (K.safeSubdivision n).refined.faceCarrier_inter]

/-- Distinct maximal faces at one level share at most two vertices. -/
theorem card_inter_levelFace_le_two {n : ℕ} {s t : K.LevelFace n}
    (hst : s ≠ t) : (s.val ∩ t.val).card ≤ 2 := by
  by_contra hcard
  have hthree : (s.val ∩ t.val).card = 3 := by
    have hle : (s.val ∩ t.val).card ≤ s.val.card := Finset.card_le_card Finset.inter_subset_left
    rw [(K.safeSubdivision n).refined.faces_card s.val s.property] at hle
    omega
  have hstSets : s.val = t.val := by
    have hleft : s.val ∩ t.val = s.val :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by
        rw [(K.safeSubdivision n).refined.faces_card s.val s.property, hthree])
    have hright : s.val ∩ t.val = t.val :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by
        rw [(K.safeSubdivision n).refined.faces_card t.val t.property, hthree])
    exact hleft.symm.trans hright
  exact hst (Subtype.ext hstSets)

/-- A barycentric realization point supported on one face vertex is that face's canonical
vertex point. -/
theorem eq_facePoint_of_mem_faceCarrier_singleton (t : K.Face)
    (v : {v // v ∈ t.val}) (x : K.realization)
    (hx : x ∈ K.faceCarrier ({v.val} : Finset K.Vertex)) :
    x = K.facePoint t v := by
  have hxv : x.val v.val = 1 := by
    have hsum := x.property.1.2
    rw [Finset.sum_eq_single v.val] at hsum
    · exact hsum
    · intro w _ hwv
      exact hx w (by simp [hwv])
    · intro hv
      exact False.elim (hv (Finset.mem_univ v.val))
  apply Subtype.ext
  funext w
  by_cases hwv : w = v.val
  · subst w
    rw [K.facePoint_val]
    simp [hxv]
  · rw [K.facePoint_val]
    simp [hwv, hx w (by simp [hwv])]

/-- Two two-vertex subfaces of a triangle which share a nonvertex point are equal. -/
theorem eq_of_card_two_of_mem_faceCarriers_not_vertex (t : K.Face)
    {e d : Finset K.Vertex} (het : e ⊆ t.val) (_ : d ⊆ t.val)
    (hecard : e.card = 2) (hdcard : d.card = 2)
    {x : K.realization} (hxe : x ∈ K.faceCarrier e)
    (hxd : x ∈ K.faceCarrier d)
    (hxNot : ∀ v : {v // v ∈ t.val}, x ≠ K.facePoint t v) :
    e = d := by
  by_contra hed
  have hinterLe : (e ∩ d).card ≤ 1 := by
    by_contra hnot
    have hinterTwo : (e ∩ d).card = 2 := by
      have hle : (e ∩ d).card ≤ e.card :=
        Finset.card_le_card Finset.inter_subset_left
      omega
    have hinterE : e ∩ d = e :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by
        rw [hecard, hinterTwo])
    have hinterD : e ∩ d = d :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by
        rw [hdcard, hinterTwo])
    exact hed (hinterE.symm.trans hinterD)
  have hxinter : x ∈ K.faceCarrier (e ∩ d) := by
    rw [← K.faceCarrier_inter e d]
    exact ⟨hxe, hxd⟩
  have hinterNonempty : (e ∩ d).Nonempty := by
    rw [← Finset.ne_empty_iff_nonempty]
    intro hempty
    rw [hempty, K.faceCarrier_empty] at hxinter
    exact hxinter
  have hinterOne : (e ∩ d).card = 1 := by
    have := Finset.card_pos.mpr hinterNonempty
    omega
  obtain ⟨v, hv⟩ := Finset.card_eq_one.mp hinterOne
  have hvt : v ∈ t.val := het (Finset.inter_subset_left (by
    rw [hv]
    exact Finset.mem_singleton_self v))
  apply hxNot ⟨v, hvt⟩
  apply K.eq_facePoint_of_mem_faceCarrier_singleton t ⟨v, hvt⟩ x
  rwa [hv] at hxinter

theorem LevelFace.IsSafe.child {n : ℕ} {t : K.LevelFace (n + 1)}
    (ht : LevelFace.IsSafe K U (K.levelParentFace n t)) :
    LevelFace.IsSafe K U t := by
  exact AdaptiveSafety.hereditary (K := K) (U := U)
    (K.levelFaceCarrier_subset_parent n t) ht

/-- Relative interior of a transported level face, expressed by positive barycentric
coordinates on all three face vertices. -/
noncomputable def levelFaceRelInterior {n : ℕ} (t : K.LevelFace n) : Set K.realization :=
  (K.safeSubdivision n).homeo ''
    {x : (K.safeSubdivision n).refined.realization |
      x ∈ (K.safeSubdivision n).refined.faceCarrier t.val ∧
        ∀ v ∈ t.val, 0 < x.val v}

theorem levelFaceRelInterior_subset_carrier {n : ℕ} (t : K.LevelFace n) :
    K.levelFaceRelInterior t ⊆ K.levelFaceCarrier t := by
  rintro z ⟨x, hx, rfl⟩
  exact ⟨x, hx.1, rfl⟩

/-- Midpoint subdivision sends a child's relative interior into its parent's relative
interior. -/
theorem levelFaceRelInterior_subset_parent (n : ℕ) (t : K.LevelFace (n + 1)) :
    K.levelFaceRelInterior t ⊆
      K.levelFaceRelInterior (K.levelParentFace n t) := by
  let R := K.safeSubdivision n
  change R.refined.midpointComplex.Face at t
  rintro z ⟨x, hx, rfl⟩
  let p : R.refined.realization := R.refined.midpointHomeomorph x
  refine ⟨p, ⟨?_, ?_⟩, rfl⟩
  · exact R.refined.midpointEval_mem_parentFace
      (R.refined.midpointParentFace t) (R.refined.midpointFace_mem_parent t) x hx.1
  · intro v hv
    exact R.refined.midpointEvalAffine_pos_on_parent
      (R.refined.midpointParentFace t) (R.refined.midpointFace_mem_parent t)
      hx.1 x.property.1.1 hx.2 hv

/-- At a fixed midpoint level, the relative interior of one maximal face misses the carrier of
every distinct maximal face. -/
theorem disjoint_levelFaceRelInterior_levelFaceCarrier {n : ℕ}
    {t u : K.LevelFace n} (htu : t ≠ u) :
    Disjoint (K.levelFaceRelInterior t) (K.levelFaceCarrier u) := by
  rw [Set.disjoint_left]
  rintro z ⟨x, hx, rfl⟩ ⟨y, hy, hyx⟩
  have hxy : x = y := (K.safeSubdivision n).homeo.injective hyx.symm
  have hnsub : ¬t.val ⊆ u.val := by
    intro hsub
    apply htu
    apply Subtype.ext
    exact Finset.eq_of_subset_of_card_le hsub (by
      rw [(K.safeSubdivision n).refined.faces_card t.val t.property,
        (K.safeSubdivision n).refined.faces_card u.val u.property])
  obtain ⟨v, hvt, hvu⟩ := Finset.not_subset.mp hnsub
  have hyzero : y.val v = 0 := hy v hvu
  have hcoord : x.val v = y.val v := congrFun (congrArg Subtype.val hxy) v
  linarith [hx.2 v hvt]

/-- The ancestor at level `n` of a face at level `n + k`. -/
noncomputable def levelAncestor (n : ℕ) :
    (k : ℕ) → K.LevelFace (n + k) → K.LevelFace n
  | 0, t => t
  | k + 1, t => levelAncestor n k (K.levelParentFace (n + k) t)

@[simp] theorem levelAncestor_zero (n : ℕ) (t : K.LevelFace n) :
    K.levelAncestor n 0 t = t := rfl

@[simp] theorem levelAncestor_succ (n k : ℕ) (t : K.LevelFace (n + (k + 1))) :
    K.levelAncestor n (k + 1) t =
      K.levelAncestor n k (K.levelParentFace (n + k) t) := rfl

theorem levelFaceCarrier_subset_ancestor (n k : ℕ)
    (t : K.LevelFace (n + k)) :
    K.levelFaceCarrier t ⊆ K.levelFaceCarrier (K.levelAncestor n k t) := by
  induction k with
  | zero => exact Set.Subset.rfl
  | succ k ih =>
      exact (K.levelFaceCarrier_subset_parent (n + k) t).trans
        (ih (K.levelParentFace (n + k) t))

theorem levelFaceRelInterior_subset_ancestor (n k : ℕ)
    (t : K.LevelFace (n + k)) :
    K.levelFaceRelInterior t ⊆ K.levelFaceRelInterior (K.levelAncestor n k t) := by
  induction k with
  | zero => exact Set.Subset.rfl
  | succ k ih =>
      exact (K.levelFaceRelInterior_subset_parent (n + k) t).trans
        (ih (K.levelParentFace (n + k) t))

theorem LevelFace.IsSafe.ancestor_child {n k : ℕ} {t : K.LevelFace (n + k)}
    (ht : LevelFace.IsSafe K U (K.levelAncestor n k t)) :
    LevelFace.IsSafe K U t := by
  exact AdaptiveSafety.hereditary (K := K) (U := U)
    (K.levelFaceCarrier_subset_ancestor n k t) ht

/-- A first-safe face is safe, but at a positive level its chosen parent is not safe. -/
def LevelFace.IsFirstSafe : {n : ℕ} → K.LevelFace n → Prop
  | 0, t => LevelFace.IsSafe K U t
  | n + 1, t => LevelFace.IsSafe K U t ∧
      ¬LevelFace.IsSafe K U (K.levelParentFace n t)

theorem LevelFace.IsFirstSafe.safe {n : ℕ} {t : K.LevelFace n}
    (ht : LevelFace.IsFirstSafe K U t) : LevelFace.IsSafe K U t := by
  cases n with
  | zero => exact ht
  | succ _ => exact ht.1

/-- A later first-safe face cannot meet the relative interior of an earlier first-safe face.
If its ancestor were the earlier face, that safe ancestor would make its immediate parent safe;
otherwise the fixed-level face-to-face property separates them. -/
theorem disjoint_firstSafeRelInterior_laterCarrier {n k : ℕ}
    {t : K.LevelFace n} {u : K.LevelFace (n + (k + 1))}
    (ht : LevelFace.IsFirstSafe K U t)
    (hu : LevelFace.IsFirstSafe K U u) :
    Disjoint (K.levelFaceRelInterior t) (K.levelFaceCarrier u) := by
  let p := K.levelParentFace (n + k) u
  by_cases hancestor : K.levelAncestor n k p = t
  · have hpSafe : LevelFace.IsSafe K U p := by
      apply LevelFace.IsSafe.ancestor_child K U
      rw [hancestor]
      exact ht.safe
    exact False.elim (hu.2 hpSafe)
  · exact (K.disjoint_levelFaceRelInterior_levelFaceCarrier
      (fun h ↦ hancestor h.symm)).mono_right
      (K.levelFaceCarrier_subset_ancestor n (k + 1) u)

/-- The relative interior of a later first-safe face also misses the entire earlier carrier. -/
theorem disjoint_laterFirstSafeRelInterior_firstSafeCarrier {n k : ℕ}
    {t : K.LevelFace n} {u : K.LevelFace (n + (k + 1))}
    (ht : LevelFace.IsFirstSafe K U t)
    (hu : LevelFace.IsFirstSafe K U u) :
    Disjoint (K.levelFaceRelInterior u) (K.levelFaceCarrier t) := by
  let p := K.levelParentFace (n + k) u
  by_cases hancestor : K.levelAncestor n k p = t
  · have hpSafe : LevelFace.IsSafe K U p := by
      apply LevelFace.IsSafe.ancestor_child K U
      rw [hancestor]
      exact ht.safe
    exact False.elim (hu.2 hpSafe)
  · exact (K.disjoint_levelFaceRelInterior_levelFaceCarrier hancestor).mono_left
      (K.levelFaceRelInterior_subset_ancestor n (k + 1) u)

theorem LevelFace.isFirstSafe_of_minimal {n : ℕ} (t : K.LevelFace n)
    {p : K.realization} (hsafe : LevelFace.IsSafe K U t)
    (hp : p ∈ K.levelFaceCarrier t)
    (hminimal : ∀ m < n, ¬∃ u : K.LevelFace m,
      LevelFace.IsSafe K U u ∧ p ∈ K.levelFaceCarrier u) :
    LevelFace.IsFirstSafe K U t := by
  cases n with
  | zero => exact hsafe
  | succ m =>
      refine ⟨hsafe, ?_⟩
      intro hparent
      apply hminimal m (Nat.lt_succ_self m)
      exact ⟨K.levelParentFace m t, hparent,
        K.levelFaceCarrier_subset_parent m t hp⟩

/-- The countable type of first-safe adaptive triangles. -/
abbrev AdaptiveFace (K : IntrinsicTwoComplex) (U : Set K.realization)
    [AdaptiveSafety K U] :=
  Σ n : ℕ, {t : K.LevelFace n // LevelFace.IsFirstSafe K U t}

/-- One common midpoint level dominating a finite family of adaptive tiles. -/
noncomputable def adaptiveFaceCommonLevel
    (F : Finset (K.AdaptiveFace U)) : ℕ :=
  F.sup fun t ↦ t.1

theorem adaptiveFace_level_le_commonLevel
    (F : Finset (K.AdaptiveFace U)) {t : K.AdaptiveFace U} (ht : t ∈ F) :
    t.1 ≤ K.adaptiveFaceCommonLevel U F := by
  exact Finset.le_sup (f := fun u : K.AdaptiveFace U ↦ u.1) ht

/-- Carrier of one adaptive triangle in the original realization. -/
noncomputable def adaptiveFaceCarrier (t : K.AdaptiveFace U) : Set K.realization :=
  K.levelFaceCarrier t.2.val

/-- Every tile in a finite adaptive family is a union of faces of the family's common midpoint
level.  This is the finite source-subcomplex reduction used in the Radó crossing weld. -/
theorem adaptiveFaceCarrier_eq_iUnion_commonLevel_descendants
    (F : Finset (K.AdaptiveFace U)) {t : K.AdaptiveFace U} (ht : t ∈ F) :
    K.adaptiveFaceCarrier U t =
      ⋃ u : K.LevelFace (K.adaptiveFaceCommonLevel U F),
        ⋃ (_ : K.levelFaceCarrier u ⊆ K.adaptiveFaceCarrier U t),
          K.levelFaceCarrier u := by
  have hle := K.adaptiveFace_level_le_commonLevel U F ht
  have h := K.levelFaceCarrier_eq_iUnion_descendants t.1
    (K.adaptiveFaceCommonLevel U F - t.1) t.2.val
  rw [Nat.add_sub_of_le hle] at h
  exact h

theorem adaptiveFaceCarrier_subset (t : K.AdaptiveFace U) :
    K.adaptiveFaceCarrier U t ⊆ U := by
  rcases t with ⟨(_ | n), t⟩
  · exact AdaptiveSafety.carrier_subset (K := K) (U := U) t.property
  · exact AdaptiveSafety.carrier_subset (K := K) (U := U) t.property.1

/-- Relative interior of one adaptive face. -/
noncomputable def adaptiveFaceRelInterior (t : K.AdaptiveFace U) : Set K.realization :=
  K.levelFaceRelInterior t.2.val

/-- Distinct first-safe adaptive faces meet only on their relative boundaries. -/
theorem disjoint_adaptiveFaceRelInterior_carrier
    {s t : K.AdaptiveFace U} (hst : s ≠ t) :
    Disjoint (K.adaptiveFaceRelInterior U s) (K.adaptiveFaceCarrier U t) := by
  rcases s with ⟨n, s⟩
  rcases t with ⟨m, t⟩
  rcases lt_trichotomy n m with hnm | hnm | hmn
  · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt hnm
    have hmk : m = n + (k + 1) := by omega
    subst m
    exact K.disjoint_firstSafeRelInterior_laterCarrier U s.property t.property
  · subst m
    have hfaces : s.val ≠ t.val := by
      intro hfaces
      apply hst
      apply Sigma.ext
      · rfl
      · exact heq_of_eq (Subtype.ext hfaces)
    exact K.disjoint_levelFaceRelInterior_levelFaceCarrier hfaces
  · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt hmn
    have hnk : n = m + (k + 1) := by omega
    subst n
    exact K.disjoint_laterFirstSafeRelInterior_firstSafeCarrier U t.property s.property

variable [AdaptiveSafety.IsAdmissible (K := K) (U := U)]

/-- Some safe level face contains every point of the open set. -/
theorem exists_safeLevelFace_containing (hU : IsOpen U)
    {p : K.realization} (hp : p ∈ U) :
    ∃ (n : ℕ) (t : K.LevelFace n),
      LevelFace.IsSafe K U t ∧ p ∈ K.levelFaceCarrier t := by
  exact AdaptiveSafety.IsAdmissible.exists_safe (K := K) (U := U) hU hp

/-- The least midpoint level at which a safe face carries `p`. -/
noncomputable def firstSafeLevel (hU : IsOpen U) (p : U) : ℕ :=
  by
    classical
    exact Nat.find (K.exists_safeLevelFace_containing U hU p.property)

theorem exists_firstSafeLevelFace (hU : IsOpen U) (p : U) :
    ∃ t : K.LevelFace (K.firstSafeLevel U hU p),
      LevelFace.IsSafe K U t ∧ p.val ∈ K.levelFaceCarrier t :=
  by
    classical
    exact Nat.find_spec (K.exists_safeLevelFace_containing U hU p.property)

/-- A chosen least-level safe face through `p`. -/
noncomputable def firstSafeFace (hU : IsOpen U) (p : U) :
    K.LevelFace (K.firstSafeLevel U hU p) :=
  Classical.choose (K.exists_firstSafeLevelFace U hU p)

theorem firstSafeFace_isSafe (hU : IsOpen U) (p : U) :
    LevelFace.IsSafe K U (K.firstSafeFace U hU p) :=
  (Classical.choose_spec (K.exists_firstSafeLevelFace U hU p)).1

theorem mem_firstSafeFaceCarrier (hU : IsOpen U) (p : U) :
    p.val ∈ K.levelFaceCarrier (K.firstSafeFace U hU p) :=
  (Classical.choose_spec (K.exists_firstSafeLevelFace U hU p)).2

theorem firstSafeFace_isFirstSafe (hU : IsOpen U) (p : U) :
    LevelFace.IsFirstSafe K U (K.firstSafeFace U hU p) := by
  classical
  have hsafe := K.firstSafeFace_isSafe U hU p
  have hpface := K.mem_firstSafeFaceCarrier U hU p
  apply LevelFace.isFirstSafe_of_minimal K U _ hsafe hpface
  intro m hm
  exact Nat.find_min (K.exists_safeLevelFace_containing U hU p.property) hm

/-- The first-safe adaptive triangles cover the whole open set. -/
theorem iUnion_adaptiveFaceCarrier (hU : IsOpen U) :
    (⋃ t : K.AdaptiveFace U, K.adaptiveFaceCarrier U t) = U := by
  apply Set.Subset.antisymm
  · intro p hp
    obtain ⟨t, ht⟩ := Set.mem_iUnion.mp hp
    exact K.adaptiveFaceCarrier_subset U t ht
  · intro p hp
    let q : U := ⟨p, hp⟩
    let t : K.AdaptiveFace U :=
      ⟨K.firstSafeLevel U hU q,
        ⟨K.firstSafeFace U hU q, K.firstSafeFace_isFirstSafe U hU q⟩⟩
    exact Set.mem_iUnion.mpr ⟨t, K.mem_firstSafeFaceCarrier U hU q⟩

/-- The transported diameter of every level-`n` face is at most `2⁻ⁿ`. -/
theorem dist_le_pow_of_mem_levelFaceCarrier {n : ℕ} (t : K.LevelFace n)
    {x y : K.realization} (hx : x ∈ K.levelFaceCarrier t)
    (hy : y ∈ K.levelFaceCarrier t) :
    dist x y ≤ (1 / 2 : ℝ) ^ n := by
  obtain ⟨x', hx', rfl⟩ := hx
  obtain ⟨y', hy', rfl⟩ := hy
  exact K.iteratedMidpointSubdivision_meshLE n t.val t.property x' hx' y' hy'

omit [AdaptiveSafety K U] in
/-- If a child face meets a half-radius ball and its parent mesh is below that half-radius,
then the parent is already safe. -/
theorem parent_isSafe_of_inter_ball {n : ℕ} (t : K.LevelFace (n + 1))
    {p : K.realization} {ε : ℝ} (_ : 0 < ε)
    (hball : Metric.ball p ε ⊆ U)
    (hmesh : (1 / 2 : ℝ) ^ n < ε / 2)
    (hinter : (K.levelFaceCarrier t ∩ Metric.ball p (ε / 2)).Nonempty) :
    @LevelFace.IsSafe K U (defaultAdaptiveSafety K U) n
      (K.levelParentFace n t) := by
  obtain ⟨z, hzFace, hzBall⟩ := hinter
  have hzParent : z ∈ K.levelFaceCarrier (K.levelParentFace n t) :=
    K.levelFaceCarrier_subset_parent n t hzFace
  intro y hy
  apply hball
  rw [Metric.mem_ball]
  calc
    dist y p ≤ dist y z + dist z p := dist_triangle _ _ _
    _ ≤ (1 / 2 : ℝ) ^ n + dist z p :=
      add_le_add (K.dist_le_pow_of_mem_levelFaceCarrier
        (K.levelParentFace n t) hy hzParent) le_rfl
    _ < ε / 2 + ε / 2 := add_lt_add hmesh hzBall
    _ = ε := by ring

omit [AdaptiveSafety.IsAdmissible K U] in
/-- Only finitely many adaptive faces occur below a fixed midpoint level. -/
theorem finite_adaptiveFace_level_lt (N : ℕ) :
    {t : K.AdaptiveFace U | t.1 < N}.Finite := by
  classical
  let encode : {t : K.AdaptiveFace U // t.1 < N} →
      Σ i : Fin N, K.LevelFace i.val :=
    fun t ↦ ⟨⟨t.val.1, t.property⟩, t.val.2.val⟩
  have hencode : Function.Injective encode := by
    rintro ⟨⟨sn, s⟩, hs⟩ ⟨⟨tn, t⟩, ht⟩ hst
    dsimp only [encode] at hst
    have hnFin : (⟨sn, hs⟩ : Fin N) = ⟨tn, ht⟩ :=
      (Sigma.mk.inj_iff.mp hst).1
    have hn : sn = tn := congrArg (fun i : Fin N ↦ (i : ℕ)) hnFin
    subst tn
    have hface : s = t := Subtype.ext (eq_of_heq (Sigma.mk.inj_iff.mp hst).2)
    subst t
    rfl
  let : Finite {t : K.AdaptiveFace U // t.1 < N} :=
    Finite.of_injective encode hencode
  exact Set.finite_coe_iff.mp
    (show Finite {t : K.AdaptiveFace U // t.1 < N} from inferInstance)

/-- Carrier of an adaptive face in the open subspace itself. -/
noncomputable def adaptiveFaceCarrierInOpen (t : K.AdaptiveFace U) : Set U :=
  Subtype.val ⁻¹' K.adaptiveFaceCarrier U t

/-- The first-safe adaptive triangle family is locally finite in the open set. -/
theorem locallyFinite_adaptiveFaceCarrierInOpen (hU : IsOpen U) :
    LocallyFinite (K.adaptiveFaceCarrierInOpen U) := by
  classical
  intro p
  obtain ⟨ε, hε, N, hparent⟩ :=
    AdaptiveSafety.IsAdmissible.locally_parent_safe (K := K) (U := U) hU p
  have hε2 : 0 < ε / 2 := half_pos hε
  let V : Set U := Subtype.val ⁻¹' Metric.ball p.val (ε / 2)
  refine ⟨V, ?_, ?_⟩
  · exact (Metric.isOpen_ball.preimage continuous_subtypeVal).mem_nhds
      (Metric.mem_ball_self hε2)
  · apply (K.finite_adaptiveFace_level_lt U (N + 1)).subset
    intro t ht
    simp only [Set.mem_ofPred_eq]
    by_contra hlevel
    have hNlevel : N + 1 ≤ t.1 := Nat.le_of_not_gt hlevel
    rcases t with ⟨(_ | n), t⟩
    · change N + 1 ≤ 0 at hNlevel
      omega
    · change N + 1 ≤ n + 1 at hNlevel
      have hNn : N ≤ n := by omega
      obtain ⟨q, hqFace, hqV⟩ := ht
      have hinter :
          (K.levelFaceCarrier t.val ∩ Metric.ball p.val (ε / 2)).Nonempty :=
        ⟨q.val, hqFace, hqV⟩
      exact t.property.2 (hparent n hNn t.val hinter)

/-! ## Finite boundary data on each adaptive tile -/

/-- The geometric point represented by one vertex of a level face. -/
noncomputable def levelFaceVertexPoint {n : ℕ} (t : K.LevelFace n)
    (v : {v // v ∈ t.val}) : K.realization :=
  (K.safeSubdivision n).homeo
    ((K.safeSubdivision n).refined.facePoint t v)

theorem levelFaceVertexPoint_mem_carrier {n : ℕ} (t : K.LevelFace n)
    (v : {v // v ∈ t.val}) :
    K.levelFaceVertexPoint t v ∈ K.levelFaceCarrier t :=
  ⟨(K.safeSubdivision n).refined.facePoint t v,
    (K.safeSubdivision n).refined.facePoint_mem_faceCarrier t v, rfl⟩

/-- A vertex occurrence on an adaptive tile.  Geometrically equal occurrences on adjacent
tiles are deliberately not quotiented here; `boundaryVertices` takes their finite image as
actual points. -/
abbrev AdaptiveVertexOccurrence (t : K.AdaptiveFace U) :=
  {v // v ∈ t.2.val.val}

/-- The `adaptiveVertexPoint` declaration. -/
noncomputable def adaptiveVertexPoint (t : K.AdaptiveFace U)
    (v : K.AdaptiveVertexOccurrence U t) : K.realization :=
  K.levelFaceVertexPoint t.2.val v

omit [AdaptiveSafety.IsAdmissible K U] in
theorem adaptiveVertexPoint_mem_carrier (t : K.AdaptiveFace U)
    (v : K.AdaptiveVertexOccurrence U t) :
    K.adaptiveVertexPoint U t v ∈ K.adaptiveFaceCarrier U t :=
  K.levelFaceVertexPoint_mem_carrier t.2.val v

omit [AdaptiveSafety.IsAdmissible K U] in
theorem isCompact_adaptiveFaceCarrierInOpen (t : K.AdaptiveFace U) :
    IsCompact (K.adaptiveFaceCarrierInOpen U t) := by
  let e : {x // x ∈ K.adaptiveFaceCarrier U t} → U :=
    fun x ↦ ⟨x.val, K.adaptiveFaceCarrier_subset U t x.property⟩
  have he : Continuous e := by
    apply Continuous.subtype_mk
    exact continuous_subtypeVal
  have hrange : Set.range e = K.adaptiveFaceCarrierInOpen U t := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact y.property
    · intro hx
      exact ⟨⟨x.val, hx⟩, Subtype.ext rfl⟩
  rw [← hrange]
  let : CompactSpace {x // x ∈ K.adaptiveFaceCarrier U t} :=
    isCompact_iff_compactSpace.mp (K.isCompact_levelFaceCarrier t.2.val)
  exact isCompact_range he

/-- Adaptive tiles touching a fixed tile. -/
def TouchingFace (t : K.AdaptiveFace U) :=
  {u : K.AdaptiveFace U //
    (K.adaptiveFaceCarrierInOpen U u ∩ K.adaptiveFaceCarrierInOpen U t).Nonempty}

theorem finite_touchingFace (hU : IsOpen U) (t : K.AdaptiveFace U) :
    Finite (K.TouchingFace U t) := by
  exact Set.finite_coe_iff.mpr
    ((K.locallyFinite_adaptiveFaceCarrierInOpen U hU).finite_nonempty_inter_compact
      (K.isCompact_adaptiveFaceCarrierInOpen U t))

/-- Every tile touches itself. -/
noncomputable def selfTouchingFace (t : K.AdaptiveFace U) : K.TouchingFace U t := by
  refine ⟨t, ?_⟩
  obtain ⟨v, hv⟩ : t.2.val.val.Nonempty := by
    rw [← Finset.ne_empty_iff_nonempty]
    intro hempty
    have := (K.safeSubdivision t.1).refined.faces_card t.2.val.val t.2.val.property
    rw [hempty] at this
    simp at this
  let p := K.adaptiveVertexPoint U t ⟨v, hv⟩
  have hp : p ∈ K.adaptiveFaceCarrier U t :=
    K.adaptiveVertexPoint_mem_carrier U t ⟨v, hv⟩
  exact ⟨⟨p, K.adaptiveFaceCarrier_subset U t hp⟩, hp, hp⟩

/-- All vertex occurrences belonging to tiles which touch `t`. -/
abbrev TouchingVertexOccurrence (t : K.AdaptiveFace U) :=
  Σ u : K.TouchingFace U t, K.AdaptiveVertexOccurrence U u.val

/-- The finite set of all touching-tile vertices which lie in `t`.  It contains the original
three corners of `t` and every hanging midpoint introduced by a finer neighboring tile. -/
noncomputable def boundaryVertices (hU : IsOpen U) (t : K.AdaptiveFace U) :
    Finset K.realization := by
  classical
  letI : Finite (K.TouchingFace U t) := K.finite_touchingFace U hU t
  letI : Fintype (K.TouchingFace U t) := Fintype.ofFinite _
  let point : K.TouchingVertexOccurrence U t → K.realization :=
    fun v ↦ K.adaptiveVertexPoint U v.1.val v.2
  exact (Finset.univ.image point).filter fun p ↦ p ∈ K.adaptiveFaceCarrier U t

theorem mem_boundaryVertices_iff (hU : IsOpen U) (t : K.AdaptiveFace U)
    (p : K.realization) :
    p ∈ K.boundaryVertices U hU t ↔
      p ∈ K.adaptiveFaceCarrier U t ∧
        ∃ (u : K.TouchingFace U t) (v : K.AdaptiveVertexOccurrence U u.val),
          K.adaptiveVertexPoint U u.val v = p := by
  classical
  let : Finite (K.TouchingFace U t) := K.finite_touchingFace U hU t
  let : Fintype (K.TouchingFace U t) := Fintype.ofFinite _
  simp only [boundaryVertices, Finset.mem_filter, Finset.mem_image, Finset.mem_univ,
    true_and]
  constructor
  · rintro ⟨⟨v, rfl⟩, hp⟩
    exact ⟨hp, v.1, v.2, rfl⟩
  · rintro ⟨hp, u, v, rfl⟩
    exact ⟨⟨⟨u, v⟩, rfl⟩, hp⟩

/-- On the overlap of two adaptive tiles, their finite sets of collected boundary marks agree
pointwise.  Indeed a vertex occurrence whose tile touches one of the two tiles at the shared
point also touches the other there. -/
theorem mem_boundaryVertices_iff_of_mem_adaptiveFaceCarrier_inter
    (hU : IsOpen U) (s t : K.AdaptiveFace U) {p : K.realization}
    (hps : p ∈ K.adaptiveFaceCarrier U s)
    (hpt : p ∈ K.adaptiveFaceCarrier U t) :
    p ∈ K.boundaryVertices U hU s ↔
      p ∈ K.boundaryVertices U hU t := by
  constructor
  · intro hp
    obtain ⟨-, u, v, huv⟩ := (K.mem_boundaryVertices_iff U hU s p).mp hp
    rw [K.mem_boundaryVertices_iff U hU t p]
    refine ⟨hpt, ⟨u.val, ?_⟩, v, huv⟩
    let q : U := ⟨p, K.adaptiveFaceCarrier_subset U t hpt⟩
    refine ⟨q, ?_, hpt⟩
    change p ∈ K.adaptiveFaceCarrier U u.val
    rw [← huv]
    exact K.adaptiveVertexPoint_mem_carrier U u.val v
  · intro hp
    obtain ⟨-, u, v, huv⟩ := (K.mem_boundaryVertices_iff U hU t p).mp hp
    rw [K.mem_boundaryVertices_iff U hU s p]
    refine ⟨hps, ⟨u.val, ?_⟩, v, huv⟩
    let q : U := ⟨p, K.adaptiveFaceCarrier_subset U s hps⟩
    refine ⟨q, ?_, hps⟩
    change p ∈ K.adaptiveFaceCarrier U u.val
    rw [← huv]
    exact K.adaptiveVertexPoint_mem_carrier U u.val v

omit [AdaptiveSafety.IsAdmissible K U] in
/-- Distinct first-safe tiles meet only in the relative boundary of each tile. -/
theorem adaptiveFaceCarrier_inter_subset_relativeBoundaries
    {s t : K.AdaptiveFace U} (hst : s ≠ t) :
    K.adaptiveFaceCarrier U s ∩ K.adaptiveFaceCarrier U t ⊆
      (K.adaptiveFaceCarrier U s \ K.adaptiveFaceRelInterior U s) ∩
        (K.adaptiveFaceCarrier U t \ K.adaptiveFaceRelInterior U t) := by
  rintro p ⟨hps, hpt⟩
  refine ⟨⟨hps, ?_⟩, hpt, ?_⟩
  · exact fun hpInt ↦ Set.disjoint_left.mp
      (K.disjoint_adaptiveFaceRelInterior_carrier U hst) hpInt hpt
  · exact fun hpInt ↦ Set.disjoint_left.mp
      (K.disjoint_adaptiveFaceRelInterior_carrier U (fun h ↦ hst h.symm)) hpInt hps

theorem levelFaceVertexPoint_not_mem_relInterior {n : ℕ} (t : K.LevelFace n)
    (v : {v // v ∈ t.val}) :
    K.levelFaceVertexPoint t v ∉ K.levelFaceRelInterior t := by
  intro hvInt
  obtain ⟨x, hx, heq⟩ := hvInt
  have hsource : (K.safeSubdivision n).refined.facePoint t v = x :=
    (K.safeSubdivision n).homeo.injective heq.symm
  have hone : 1 < t.val.card := by
    rw [(K.safeSubdivision n).refined.faces_card t.val t.property]
    omega
  obtain ⟨w, hwt, hwv⟩ := Finset.exists_mem_ne hone v.val
  have hzero : ((K.safeSubdivision n).refined.facePoint t v).val w = 0 := by
    rw [(K.safeSubdivision n).refined.facePoint_val t v]
    simp only [ne_eq, hwv, not_false_eq_true, Pi.single_eq_of_ne]
  have hcoord := congrFun (congrArg Subtype.val hsource) w
  linarith [hx.2 w hwt]

omit [AdaptiveSafety.IsAdmissible K U] in
theorem adaptiveVertexPoint_not_mem_relInterior (t : K.AdaptiveFace U)
    (v : K.AdaptiveVertexOccurrence U t) :
    K.adaptiveVertexPoint U t v ∉ K.adaptiveFaceRelInterior U t :=
  K.levelFaceVertexPoint_not_mem_relInterior t.2.val v

/-- Every collected touching vertex lies on the relative boundary of the fixed tile. -/
theorem boundaryVertices_not_mem_relInterior (hU : IsOpen U)
    (t : K.AdaptiveFace U) {p : K.realization}
    (hp : p ∈ K.boundaryVertices U hU t) :
    p ∉ K.adaptiveFaceRelInterior U t := by
  obtain ⟨-, u, v, huv⟩ := (K.mem_boundaryVertices_iff U hU t p).mp hp
  by_cases hut : u.val = t
  · have hvNot := K.adaptiveVertexPoint_not_mem_relInterior U u.val v
    intro hpInt
    apply hvNot
    have hsets : K.adaptiveFaceRelInterior U u.val =
        K.adaptiveFaceRelInterior U t := congrArg (K.adaptiveFaceRelInterior U) hut
    have hpIntU : p ∈ K.adaptiveFaceRelInterior U u.val := by
      rw [hsets]
      exact hpInt
    rw [huv]
    exact hpIntU
  · have hdisjoint := K.disjoint_adaptiveFaceRelInterior_carrier U
      (s := t) (t := u.val) (fun h ↦ hut h.symm)
    intro hpInt
    exact Set.disjoint_left.mp hdisjoint hpInt
      (huv ▸ K.adaptiveVertexPoint_mem_carrier U u.val v)

/-- All three original corners of a tile occur in its resolved boundary vertex set. -/
theorem adaptiveVertexPoint_mem_boundaryVertices (hU : IsOpen U)
    (t : K.AdaptiveFace U) (v : K.AdaptiveVertexOccurrence U t) :
    K.adaptiveVertexPoint U t v ∈ K.boundaryVertices U hU t := by
  rw [K.mem_boundaryVertices_iff U hU t]
  refine ⟨K.adaptiveVertexPoint_mem_carrier U t v,
    K.selfTouchingFace U t, ?_⟩
  refine ⟨⟨v.val, ?_⟩, rfl⟩
  change v.val ∈ t.2.val.val
  exact v.property

/-- Carrier of one cyclic edge of a level face. -/
noncomputable def levelFaceEdgeCarrier {n : ℕ} (t : K.LevelFace n) (i : ZMod 3) :
    Set K.realization :=
  (K.safeSubdivision n).homeo ''
    (K.safeSubdivision n).refined.faceCarrier
      ((K.safeSubdivision n).refined.faceEdge t i).val

theorem levelFaceEdgeCarrier_subset {n : ℕ} (t : K.LevelFace n) (i : ZMod 3) :
    K.levelFaceEdgeCarrier t i ⊆ K.levelFaceCarrier t := by
  rintro p ⟨x, hx, rfl⟩
  refine ⟨x, ?_, rfl⟩
  intro v hvt
  exact hx v (fun hve ↦ hvt
    ((K.safeSubdivision n).refined.faceEdge_subset_face t i hve))

/-- Every point of a closed level face outside its relative interior lies on a cyclic edge. -/
theorem exists_levelFaceEdge_of_mem_not_relInterior {n : ℕ} (t : K.LevelFace n)
    {p : K.realization} (hp : p ∈ K.levelFaceCarrier t)
    (hpInt : p ∉ K.levelFaceRelInterior t) :
    ∃ i : ZMod 3, p ∈ K.levelFaceEdgeCarrier t i := by
  classical
  obtain ⟨x, hxt, rfl⟩ := hp
  have hzero : ∃ v ∈ t.val, x.val v = 0 := by
    by_contra h
    have hpos : ∀ v ∈ t.val, 0 < x.val v := by
      intro v hv
      exact lt_of_le_of_ne (x.property.1.1 v) (fun hz ↦ h ⟨v, hv, hz.symm⟩)
    exact hpInt ⟨x, ⟨hxt, hpos⟩, rfl⟩
  obtain ⟨v, hvt, hxv⟩ := hzero
  let e0 : Finset (K.safeSubdivision n).refined.Vertex := t.val.erase v
  have heCard : e0.card = 2 := by
    dsimp only [e0]
    rw [Finset.card_erase_of_mem hvt,
      (K.safeSubdivision n).refined.faces_card t.val t.property]
  have heMem : e0 ∈ (K.safeSubdivision n).refined.edges := by
    change e0 ∈ (K.safeSubdivision n).refined.faces.biUnion
      (fun s ↦ s.powersetCard 2)
    exact Finset.mem_biUnion.mpr
      ⟨t.val, t.property, Finset.mem_powersetCard.mpr ⟨Finset.erase_subset _ _, heCard⟩⟩
  let e : (K.safeSubdivision n).refined.Edge := ⟨e0, heMem⟩
  obtain ⟨i, hi⟩ := (K.safeSubdivision n).refined.exists_faceEdge_eq_of_subset
    t e (Finset.erase_subset _ _)
  refine ⟨i, x, ?_, rfl⟩
  rw [hi]
  intro w hw
  by_cases hwt : w ∈ t.val
  · have hwv : w = v := by
      by_contra hne
      exact hw (Finset.mem_erase.mpr ⟨hne, hwt⟩)
    simpa only [hwv] using hxv
  · exact hxt w hwt

/-- Resolved boundary vertices lying on one cyclic edge. -/
noncomputable def boundaryEdgeVertices (hU : IsOpen U) (t : K.AdaptiveFace U)
    (i : ZMod 3) : Finset K.realization := by
  classical
  exact (K.boundaryVertices U hU t).filter fun p ↦
    p ∈ K.levelFaceEdgeCarrier t.2.val i

theorem mem_boundaryEdgeVertices_iff (hU : IsOpen U) (t : K.AdaptiveFace U)
    (i : ZMod 3) (p : K.realization) :
    p ∈ K.boundaryEdgeVertices U hU t i ↔
      p ∈ K.boundaryVertices U hU t ∧
        p ∈ K.levelFaceEdgeCarrier t.2.val i := by
  classical
  exact Finset.mem_filter

/-- Barycentric parameter along a cyclic level-face edge, from vertex `i` to vertex `i+1`. -/
noncomputable def levelFaceEdgeParameter {n : ℕ} (t : K.LevelFace n)
    (i : ZMod 3) (p : K.realization) : ℝ :=
  ((K.safeSubdivision n).homeo.symm p).val
    ((K.safeSubdivision n).refined.faceVertex t (i + 1))

theorem levelFaceEdgeParameter_injOn {n : ℕ} (t : K.LevelFace n) (i : ZMod 3) :
    Set.InjOn (K.levelFaceEdgeParameter t i) (K.levelFaceEdgeCarrier t i) := by
  intro p hp q hq hpq
  obtain ⟨x, hx, hxp⟩ := hp
  obtain ⟨y, hy, hyq⟩ := hq
  have hxEq : (K.safeSubdivision n).homeo.symm p = x := by
    rw [← hxp]
    exact (K.safeSubdivision n).homeo.symm_apply_apply x
  have hyEq : (K.safeSubdivision n).homeo.symm q = y := by
    rw [← hyq]
    exact (K.safeSubdivision n).homeo.symm_apply_apply y
  have hsecond : x.val ((K.safeSubdivision n).refined.faceVertex t (i + 1)) =
      y.val ((K.safeSubdivision n).refined.faceVertex t (i + 1)) := by
    simpa only [levelFaceEdgeParameter, hxEq, hyEq] using hpq
  have hfirst : x.val ((K.safeSubdivision n).refined.faceVertex t i) =
      y.val ((K.safeSubdivision n).refined.faceVertex t i) := by
    have hxsum : (∑ v ∈ ((K.safeSubdivision n).refined.faceEdge t i).val, x.val v) = 1 := by
      calc
        _ = ∑ v, x.val v := by
          apply Finset.sum_subset (Finset.subset_univ _)
          intro v _ hv
          exact hx v hv
        _ = 1 := x.property.1.2
    have hysum : (∑ v ∈ ((K.safeSubdivision n).refined.faceEdge t i).val, y.val v) = 1 := by
      calc
        _ = ∑ v, y.val v := by
          apply Finset.sum_subset (Finset.subset_univ _)
          intro v _ hv
          exact hy v hv
        _ = 1 := y.property.1.2
    simp only [(K.safeSubdivision n).refined.faceEdge_val,
      Finset.sum_insert,
      Finset.mem_singleton,
      (K.safeSubdivision n).refined.faceVertex_ne_next t i,
      not_false_eq_true,
      Finset.sum_singleton] at hxsum hysum
    linarith
  have hxy : x = y := by
    apply Subtype.ext
    funext v
    by_cases hvi : v = (K.safeSubdivision n).refined.faceVertex t i
    · simpa only [hvi] using hfirst
    by_cases hvj : v = (K.safeSubdivision n).refined.faceVertex t (i + 1)
    · simpa only [hvj] using hsecond
    have hvEdge : v ∉ ((K.safeSubdivision n).refined.faceEdge t i).val := by
      simp only [(K.safeSubdivision n).refined.faceEdge_val, Finset.mem_insert,
        Finset.mem_singleton]
      exact fun h ↦ h.elim hvi hvj
    rw [hx v hvEdge, hy v hvEdge]
  apply (K.safeSubdivision n).homeo.symm.injective
  calc
    (K.safeSubdivision n).homeo.symm p = x := hxEq
    _ = y := hxy
    _ = (K.safeSubdivision n).homeo.symm q := hyEq.symm

/-- A resolved vertex on one adaptive edge. -/
abbrev BoundaryEdgeVertex (hU : IsOpen U) (t : K.AdaptiveFace U) (i : ZMod 3) :=
  {p // p ∈ K.boundaryEdgeVertices U hU t i}

theorem boundaryEdgeParameter_injective (hU : IsOpen U) (t : K.AdaptiveFace U)
    (i : ZMod 3) : Function.Injective
      (fun p : K.BoundaryEdgeVertex U hU t i ↦
        K.levelFaceEdgeParameter t.2.val i p.val) := by
  intro p q hpq
  apply Subtype.ext
  apply K.levelFaceEdgeParameter_injOn t.2.val i
  · exact (K.mem_boundaryEdgeVertices_iff U hU t i p.val).mp p.property |>.2
  · exact (K.mem_boundaryEdgeVertices_iff U hU t i q.val).mp q.property |>.2
  · exact hpq

/-- The parameter order on the finite set of vertices of one resolved edge. -/
def boundaryEdgeVertexLE (hU : IsOpen U) (t : K.AdaptiveFace U) (i : ZMod 3)
    (p q : K.BoundaryEdgeVertex U hU t i) : Prop :=
  K.levelFaceEdgeParameter t.2.val i p.val ≤
    K.levelFaceEdgeParameter t.2.val i q.val

noncomputable instance boundaryEdgeVertexLEDecidable (hU : IsOpen U)
    (t : K.AdaptiveFace U) (i : ZMod 3) :
    DecidableRel (K.boundaryEdgeVertexLE U hU t i) :=
  fun p q ↦ inferInstanceAs (Decidable
    (K.levelFaceEdgeParameter t.2.val i p.val ≤
      K.levelFaceEdgeParameter t.2.val i q.val))

instance boundaryEdgeVertexLE_total (hU : IsOpen U)
    (t : K.AdaptiveFace U) (i : ZMod 3) :
    Std.Total (K.boundaryEdgeVertexLE U hU t i) :=
  ⟨fun p q ↦ le_total
    (K.levelFaceEdgeParameter t.2.val i p.val)
    (K.levelFaceEdgeParameter t.2.val i q.val)⟩

instance boundaryEdgeVertexLE_antisymm (hU : IsOpen U)
    (t : K.AdaptiveFace U) (i : ZMod 3) :
    Std.Antisymm (K.boundaryEdgeVertexLE U hU t i) :=
  ⟨fun _ _ hpq hqp ↦ K.boundaryEdgeParameter_injective U hU t i
    (le_antisymm hpq hqp)⟩

instance boundaryEdgeVertexLE_isTrans (hU : IsOpen U)
    (t : K.AdaptiveFace U) (i : ZMod 3) :
    IsTrans (K.BoundaryEdgeVertex U hU t i)
      (K.boundaryEdgeVertexLE U hU t i) :=
  ⟨fun _ _ _ hpq hqr ↦ hpq.trans hqr⟩

/-- Canonically ordered vertices on one resolved adaptive edge. -/
noncomputable def boundaryEdgeVertexList (hU : IsOpen U) (t : K.AdaptiveFace U)
    (i : ZMod 3) : List K.realization := by
  classical
  exact ((K.boundaryEdgeVertices U hU t i).attach.sort
    (K.boundaryEdgeVertexLE U hU t i)).map Subtype.val

theorem mem_boundaryEdgeVertexList_iff (hU : IsOpen U) (t : K.AdaptiveFace U)
    (i : ZMod 3) (p : K.realization) :
    p ∈ K.boundaryEdgeVertexList U hU t i ↔
      p ∈ K.boundaryEdgeVertices U hU t i := by
  classical
  simp only [boundaryEdgeVertexList, List.mem_map, Finset.mem_sort,
    Finset.mem_attach]
  constructor
  · rintro ⟨q, -, rfl⟩
    exact q.property
  · intro hp
    exact ⟨⟨p, hp⟩, trivial, rfl⟩

theorem boundaryEdgeVertexList_nodup (hU : IsOpen U) (t : K.AdaptiveFace U)
    (i : ZMod 3) : (K.boundaryEdgeVertexList U hU t i).Nodup := by
  classical
  unfold boundaryEdgeVertexList
  exact (Finset.sort_nodup _ (K.boundaryEdgeVertexLE U hU t i)).map
    Subtype.val_injective

theorem boundaryEdgeVertexList_pairwise_parameter_le (hU : IsOpen U)
    (t : K.AdaptiveFace U) (i : ZMod 3) :
    (K.boundaryEdgeVertexList U hU t i).Pairwise
      (fun p q ↦ K.levelFaceEdgeParameter t.2.val i p ≤
        K.levelFaceEdgeParameter t.2.val i q) := by
  classical
  unfold boundaryEdgeVertexList
  simp only [List.pairwise_map]
  apply (Finset.pairwise_sort
    (K.boundaryEdgeVertices U hU t i).attach
    (K.boundaryEdgeVertexLE U hU t i)).imp
  intro p q hpq
  exact hpq

/-- A monotone finite list with at least two entries covers every parameter between its
endpoints by one of its consecutive intervals. -/
theorem exists_adjacent_get_of_pairwise_le {α : Type*} (L : List α) (f : α → ℝ)
    (hlength : 2 ≤ L.length)
    (hpair : L.Pairwise fun a b ↦ f a ≤ f b) {r : ℝ}
    (hfirst : f (L.get ⟨0, by omega⟩) ≤ r)
    (hlast : r ≤ f (L.get ⟨L.length - 1, by omega⟩)) :
    ∃ j : Fin (L.length - 1),
      f (L.get ⟨j.val, by omega⟩) ≤ r ∧
        r ≤ f (L.get ⟨j.val + 1, by omega⟩) := by
  classical
  let A : Finset (Fin L.length) :=
    Finset.univ.filter fun k ↦ f (L.get k) ≤ r
  have hA : A.Nonempty := by
    refine ⟨⟨0, by omega⟩, ?_⟩
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hfirst
  let k : Fin L.length := A.max' hA
  have hkA : k ∈ A := Finset.max'_mem A hA
  have hkLower : f (L.get k) ≤ r := by
    simpa only [A, Finset.mem_filter, Finset.mem_univ, true_and] using hkA
  by_cases hkLast : k.val = L.length - 1
  · let prev : Fin L.length := ⟨L.length - 2, by omega⟩
    let last : Fin L.length := ⟨L.length - 1, by omega⟩
    have hklastFin : k = last := Fin.ext hkLast
    rw [hklastFin] at hkLower
    let j : Fin (L.length - 1) := ⟨L.length - 2, by omega⟩
    refine ⟨j, ?_, ?_⟩
    · have hprev : f (L.get prev) ≤ f (L.get last) := by
        apply hpair.rel_get_of_lt
        exact Fin.mk_lt_mk.mpr (by omega)
      simpa only [j, prev, last] using hprev.trans hkLower
    · have hjNext : (⟨j.val + 1, by omega⟩ : Fin L.length) = last := by
        apply Fin.ext
        dsimp only [j, last]
        omega
      rw [hjNext]
      simpa only [last] using hlast
  · have hkBeforeLast : k.val < L.length - 1 := by omega
    let j : Fin (L.length - 1) := ⟨k.val, hkBeforeLast⟩
    let kNext : Fin L.length := ⟨k.val + 1, by omega⟩
    have hkNextUpper : r ≤ f (L.get kNext) := by
      apply le_of_not_ge
      intro hkNextLower
      have hkNextA : kNext ∈ A := by
        simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
        exact hkNextLower
      have hle : kNext ≤ k := Finset.le_max' A kNext hkNextA
      change k.val + 1 ≤ k.val at hle
      omega
    refine ⟨j, ?_, ?_⟩
    · simpa only [j] using hkLower
    · simpa only [j, kNext] using hkNextUpper

/-- The first corner of a cyclic adaptive edge. -/
noncomputable def adaptiveEdgeFirstCorner (t : K.AdaptiveFace U) (i : ZMod 3) :
    K.realization :=
  K.levelFaceVertexPoint t.2.val
    ⟨(K.safeSubdivision t.1).refined.faceVertex t.2.val i,
      (K.safeSubdivision t.1).refined.faceVertex_mem t.2.val i⟩

/-- The second corner of a cyclic adaptive edge. -/
noncomputable def adaptiveEdgeSecondCorner (t : K.AdaptiveFace U) (i : ZMod 3) :
    K.realization :=
  K.levelFaceVertexPoint t.2.val
    ⟨(K.safeSubdivision t.1).refined.faceVertex t.2.val (i + 1),
      (K.safeSubdivision t.1).refined.faceVertex_mem t.2.val (i + 1)⟩

theorem adaptiveEdgeFirstCorner_mem_boundaryEdgeVertices (hU : IsOpen U)
    (t : K.AdaptiveFace U) (i : ZMod 3) :
    K.adaptiveEdgeFirstCorner U t i ∈ K.boundaryEdgeVertices U hU t i := by
  rw [K.mem_boundaryEdgeVertices_iff U hU t i]
  constructor
  · exact K.adaptiveVertexPoint_mem_boundaryVertices U hU t
      ⟨(K.safeSubdivision t.1).refined.faceVertex t.2.val i,
        (K.safeSubdivision t.1).refined.faceVertex_mem t.2.val i⟩
  · refine ⟨(K.safeSubdivision t.1).refined.facePoint t.2.val
      ⟨(K.safeSubdivision t.1).refined.faceVertex t.2.val i,
        (K.safeSubdivision t.1).refined.faceVertex_mem t.2.val i⟩, ?_, rfl⟩
    exact ((K.safeSubdivision t.1).refined.vertexPoint_mem_faceCarrier_iff
      ⟨(K.safeSubdivision t.1).refined.faceVertex t.2.val i,
        t.2.val.val, t.2.val.property,
        (K.safeSubdivision t.1).refined.faceVertex_mem t.2.val i⟩
      ((K.safeSubdivision t.1).refined.faceEdge t.2.val i).val).mpr (by
      rw [(K.safeSubdivision t.1).refined.faceEdge_val]
      simp)

theorem adaptiveEdgeSecondCorner_mem_boundaryEdgeVertices (hU : IsOpen U)
    (t : K.AdaptiveFace U) (i : ZMod 3) :
    K.adaptiveEdgeSecondCorner U t i ∈ K.boundaryEdgeVertices U hU t i := by
  rw [K.mem_boundaryEdgeVertices_iff U hU t i]
  constructor
  · exact K.adaptiveVertexPoint_mem_boundaryVertices U hU t
      ⟨(K.safeSubdivision t.1).refined.faceVertex t.2.val (i + 1),
        (K.safeSubdivision t.1).refined.faceVertex_mem t.2.val (i + 1)⟩
  · refine ⟨(K.safeSubdivision t.1).refined.facePoint t.2.val
      ⟨(K.safeSubdivision t.1).refined.faceVertex t.2.val (i + 1),
        (K.safeSubdivision t.1).refined.faceVertex_mem t.2.val (i + 1)⟩, ?_, rfl⟩
    exact ((K.safeSubdivision t.1).refined.vertexPoint_mem_faceCarrier_iff
      ⟨(K.safeSubdivision t.1).refined.faceVertex t.2.val (i + 1),
        t.2.val.val, t.2.val.property,
        (K.safeSubdivision t.1).refined.faceVertex_mem t.2.val (i + 1)⟩
      ((K.safeSubdivision t.1).refined.faceEdge t.2.val i).val).mpr (by
      rw [(K.safeSubdivision t.1).refined.faceEdge_val]
      simp)

omit [AdaptiveSafety.IsAdmissible K U] in
theorem adaptiveEdgeFirstCorner_ne_second (t : K.AdaptiveFace U) (i : ZMod 3) :
    K.adaptiveEdgeFirstCorner U t i ≠ K.adaptiveEdgeSecondCorner U t i := by
  intro h
  have hvne := (K.safeSubdivision t.1).refined.faceVertex_ne_next t.2.val i
  have hsource := (K.safeSubdivision t.1).homeo.injective h
  have hcoord := congrArg (fun x : (K.safeSubdivision t.1).refined.realization ↦
    x.val ((K.safeSubdivision t.1).refined.faceVertex t.2.val i)) hsource
  simp only [(K.safeSubdivision t.1).refined.facePoint_val,
    Pi.single_apply, ite_eq_right hvne] at hcoord
  norm_num at hcoord

theorem two_le_boundaryEdgeVertices_card (hU : IsOpen U)
    (t : K.AdaptiveFace U) (i : ZMod 3) :
    2 ≤ (K.boundaryEdgeVertices U hU t i).card := by
  rw [Nat.succ_le_iff]
  apply Finset.one_lt_card.mpr
  exact ⟨K.adaptiveEdgeFirstCorner U t i,
    K.adaptiveEdgeFirstCorner_mem_boundaryEdgeVertices U hU t i,
    K.adaptiveEdgeSecondCorner U t i,
    K.adaptiveEdgeSecondCorner_mem_boundaryEdgeVertices U hU t i,
    K.adaptiveEdgeFirstCorner_ne_second U t i⟩

theorem two_le_boundaryEdgeVertexList_length (hU : IsOpen U)
    (t : K.AdaptiveFace U) (i : ZMod 3) :
    2 ≤ (K.boundaryEdgeVertexList U hU t i).length := by
  rw [← List.toFinset_card_of_nodup
    (K.boundaryEdgeVertexList_nodup U hU t i)]
  rw [show (K.boundaryEdgeVertexList U hU t i).toFinset =
      K.boundaryEdgeVertices U hU t i by
    ext p
    simp only [List.mem_toFinset, K.mem_boundaryEdgeVertexList_iff U hU t i]]
  exact K.two_le_boundaryEdgeVertices_card U hU t i

omit [AdaptiveSafety.IsAdmissible K U] in
@[simp] theorem levelFaceEdgeParameter_adaptiveEdgeFirstCorner
    (t : K.AdaptiveFace U) (i : ZMod 3) :
    K.levelFaceEdgeParameter t.2.val i
      (K.adaptiveEdgeFirstCorner U t i) = 0 := by
  simp [levelFaceEdgeParameter, adaptiveEdgeFirstCorner, levelFaceVertexPoint,
    (K.safeSubdivision t.1).refined.faceVertex_ne_next t.2.val i]

omit [AdaptiveSafety.IsAdmissible K U] in
@[simp] theorem levelFaceEdgeParameter_adaptiveEdgeSecondCorner
    (t : K.AdaptiveFace U) (i : ZMod 3) :
    K.levelFaceEdgeParameter t.2.val i
      (K.adaptiveEdgeSecondCorner U t i) = 1 := by
  simp [levelFaceEdgeParameter, adaptiveEdgeSecondCorner, levelFaceVertexPoint]

theorem levelFaceEdgeParameter_mem_Icc {n : ℕ} (t : K.LevelFace n)
    (i : ZMod 3) {p : K.realization}
    (hp : p ∈ K.levelFaceEdgeCarrier t i) :
    K.levelFaceEdgeParameter t i p ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨x, hx, rfl⟩ := hp
  rw [levelFaceEdgeParameter, (K.safeSubdivision n).homeo.symm_apply_apply]
  exact mem_Icc_of_mem_stdSimplex x.property.1 _

theorem boundaryEdgeVertexList_first_parameter (hU : IsOpen U)
    (t : K.AdaptiveFace U) (i : ZMod 3) :
    K.levelFaceEdgeParameter t.2.val i
      ((K.boundaryEdgeVertexList U hU t i).get ⟨0, by
        have := K.two_le_boundaryEdgeVertexList_length U hU t i
        omega⟩) = 0 := by
  let L := K.boundaryEdgeVertexList U hU t i
  let first : Fin L.length := ⟨0, by
    dsimp only [L]
    have := K.two_le_boundaryEdgeVertexList_length U hU t i
    omega⟩
  have hfirstEdge : L.get first ∈ K.levelFaceEdgeCarrier t.2.val i :=
    ((K.mem_boundaryEdgeVertices_iff U hU t i _).mp
      ((K.mem_boundaryEdgeVertexList_iff U hU t i _).mp
        (List.get_mem L first))).2
  have hnonneg := (K.levelFaceEdgeParameter_mem_Icc t.2.val i hfirstEdge).1
  have hcornerL : K.adaptiveEdgeFirstCorner U t i ∈ L :=
    (K.mem_boundaryEdgeVertexList_iff U hU t i _).mpr
      (K.adaptiveEdgeFirstCorner_mem_boundaryEdgeVertices U hU t i)
  obtain ⟨k, hk⟩ := List.get_of_mem hcornerL
  have hle : K.levelFaceEdgeParameter t.2.val i (L.get first) ≤ 0 := by
    by_cases hkfirst : k = first
    · subst k
      simpa only [L, first, hk] using
        K.levelFaceEdgeParameter_adaptiveEdgeFirstCorner U t i |>.le
    · have hlt : first < k := by
        have hk0 : k.val ≠ 0 := by
          intro hk0
          apply hkfirst
          apply Fin.ext
          simpa only [first] using hk0
        change 0 < k.val
        omega
      have hpair := K.boundaryEdgeVertexList_pairwise_parameter_le U hU t i
      have := hpair.rel_get_of_lt hlt
      rw [hk, K.levelFaceEdgeParameter_adaptiveEdgeFirstCorner U t i] at this
      exact this
  apply le_antisymm hle hnonneg

theorem boundaryEdgeVertexList_last_parameter (hU : IsOpen U)
    (t : K.AdaptiveFace U) (i : ZMod 3) :
    K.levelFaceEdgeParameter t.2.val i
      ((K.boundaryEdgeVertexList U hU t i).get
        ⟨(K.boundaryEdgeVertexList U hU t i).length - 1, by
          have := K.two_le_boundaryEdgeVertexList_length U hU t i
          omega⟩) = 1 := by
  let L := K.boundaryEdgeVertexList U hU t i
  let last : Fin L.length := ⟨L.length - 1, by
    dsimp only [L]
    have := K.two_le_boundaryEdgeVertexList_length U hU t i
    omega⟩
  have hlastEdge : L.get last ∈ K.levelFaceEdgeCarrier t.2.val i :=
    ((K.mem_boundaryEdgeVertices_iff U hU t i _).mp
      ((K.mem_boundaryEdgeVertexList_iff U hU t i _).mp
        (List.get_mem L last))).2
  have hupper := (K.levelFaceEdgeParameter_mem_Icc t.2.val i hlastEdge).2
  have hcornerL : K.adaptiveEdgeSecondCorner U t i ∈ L :=
    (K.mem_boundaryEdgeVertexList_iff U hU t i _).mpr
      (K.adaptiveEdgeSecondCorner_mem_boundaryEdgeVertices U hU t i)
  obtain ⟨k, hk⟩ := List.get_of_mem hcornerL
  have hle : 1 ≤ K.levelFaceEdgeParameter t.2.val i (L.get last) := by
    by_cases hklast : k = last
    · subst k
      simpa only [L, last, hk] using
        K.levelFaceEdgeParameter_adaptiveEdgeSecondCorner U t i |>.ge
    · have hlt : k < last := by
        have hkne : k.val ≠ L.length - 1 := by
          intro hkne
          apply hklast
          apply Fin.ext
          simpa only [last] using hkne
        change k.val < L.length - 1
        omega
      have hpair := K.boundaryEdgeVertexList_pairwise_parameter_le U hU t i
      have := hpair.rel_get_of_lt hlt
      rw [hk, K.levelFaceEdgeParameter_adaptiveEdgeSecondCorner U t i] at this
      exact this
  apply le_antisymm hupper hle

/-- The equal-weight point of the standard simplex on an intrinsic face. -/
noncomputable def faceCenterSimplex (t : K.Face) :
    stdSimplex ℝ {v // v ∈ t.val} := by
  let x : {v // v ∈ t.val} → ℝ := fun _ ↦ 1 / 3
  refine ⟨x, ?_, ?_⟩
  · intro v
    dsimp only [x]
    norm_num
  · change ∑ _ : {v // v ∈ t.val}, (1 / 3 : ℝ) = 1
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe,
      K.faces_card t.val t.property]
    norm_num

@[simp] theorem faceCenterSimplex_apply (t : K.Face) (v : {v // v ∈ t.val}) :
    K.faceCenterSimplex t v = 1 / 3 := rfl

/-- The barycentric center of an arbitrary level face, transported to the original
realization. -/
noncomputable def levelFaceCenter {n : ℕ} (t : K.LevelFace n) : K.realization :=
  (K.safeSubdivision n).homeo
    ((K.safeSubdivision n).refined.faceStandardMap t
      ((K.safeSubdivision n).refined.faceCenterSimplex t))

theorem levelFaceCenter_mem_relInterior {n : ℕ} (t : K.LevelFace n) :
    K.levelFaceCenter t ∈ K.levelFaceRelInterior t := by
  refine ⟨(K.safeSubdivision n).refined.faceStandardMap t
      ((K.safeSubdivision n).refined.faceCenterSimplex t), ?_, rfl⟩
  constructor
  · intro v hv
    rw [(K.safeSubdivision n).refined.faceStandardMap_val]
    exact extendFaceCoordinates_of_notMem t.val _ hv
  · intro v hv
    rw [(K.safeSubdivision n).refined.faceStandardMap_val,
      extendFaceCoordinates_of_mem t.val _ hv]
    norm_num

theorem levelFaceCenter_mem_carrier {n : ℕ} (t : K.LevelFace n) :
    K.levelFaceCenter t ∈ K.levelFaceCarrier t :=
  K.levelFaceRelInterior_subset_carrier t
    (K.levelFaceCenter_mem_relInterior t)

/-- If a later-level edge meets an earlier face at a point which is not a later-level vertex,
and the two face interiors are disjoint, then the whole later edge lies in the earlier face.
This is the no-crossing fact for nested midpoint subdivisions. -/
theorem levelFaceEdgeCarrier_subset_of_common_not_vertex (n k : ℕ)
    (s : K.LevelFace n) (t : K.LevelFace (n + k)) (i : ZMod 3)
    {p : K.realization}
    (hdisjoint : Disjoint (K.levelFaceRelInterior t) (K.levelFaceCarrier s))
    (hps : p ∈ K.levelFaceCarrier s)
    (hpt : p ∈ K.levelFaceEdgeCarrier t i)
    (hpNot : ∀ v : {v // v ∈ t.val},
      p ≠ K.levelFaceVertexPoint t v) :
    K.levelFaceEdgeCarrier t i ⊆ K.levelFaceCarrier s := by
  obtain ⟨r, hpr, hrs⟩ := K.exists_levelFace_add_containing n k s hps
  have hrt : r ≠ t := by
    intro hrt
    subst r
    exact Set.disjoint_left.mp hdisjoint
      (K.levelFaceCenter_mem_relInterior t)
      (hrs (K.levelFaceCenter_mem_carrier t))
  have hptCarrier : p ∈ K.levelFaceCarrier t :=
    K.levelFaceEdgeCarrier_subset t i hpt
  have hpBoth : p ∈ K.levelFaceCarrier r ∩ K.levelFaceCarrier t :=
    ⟨hpr, hptCarrier⟩
  rw [K.levelFaceCarrier_inter r t] at hpBoth
  obtain ⟨q, hqe, hqp⟩ := hpBoth
  let R := K.safeSubdivision (n + k)
  let e : Finset R.refined.Vertex := r.val ∩ t.val
  let d : Finset R.refined.Vertex := (R.refined.faceEdge t i).val
  have hecardLe : e.card ≤ 2 := K.card_inter_levelFace_le_two hrt
  have heNonempty : e.Nonempty := by
    rw [← Finset.ne_empty_iff_nonempty]
    intro he
    have : q ∈ R.refined.faceCarrier (∅ : Finset R.refined.Vertex) := by
      simpa only [e, he] using hqe
    rw [R.refined.faceCarrier_empty] at this
    exact this
  have hecard : e.card = 2 := by
    have hepos : 0 < e.card := Finset.card_pos.mpr heNonempty
    have hcases : e.card = 1 ∨ e.card = 2 := by omega
    rcases hcases with hone | htwo
    · obtain ⟨v, hv⟩ := Finset.card_eq_one.mp hone
      have hvt : v ∈ t.val := Finset.inter_subset_right (by
        change v ∈ e
        rw [hv]
        exact Finset.mem_singleton_self v)
      have hqSingle : q ∈ R.refined.faceCarrier ({v} : Finset R.refined.Vertex) := by
        simpa only [e, hv] using hqe
      have hqv := R.refined.eq_facePoint_of_mem_faceCarrier_singleton t ⟨v, hvt⟩ q hqSingle
      exact False.elim (hpNot ⟨v, hvt⟩ (by
        calc
          p = R.homeo q := hqp.symm
          _ = R.homeo (R.refined.facePoint t ⟨v, hvt⟩) := congrArg R.homeo hqv
          _ = K.levelFaceVertexPoint t ⟨v, hvt⟩ := rfl))
    · exact htwo
  obtain ⟨y, hyd, hyp⟩ := hpt
  have hqy : q = y := R.homeo.injective (hqp.trans hyp.symm)
  have hqd : q ∈ R.refined.faceCarrier d := by
    simpa only [d, hqy] using hyd
  have hdcard : d.card = 2 := R.refined.card_of_mem_edges (R.refined.faceEdge t i).property
  have hed : e = d := by
    apply R.refined.eq_of_card_two_of_mem_faceCarriers_not_vertex t
      Finset.inter_subset_right (R.refined.faceEdge_subset_face t i)
      hecard hdcard hqe hqd
    intro v hqv
    apply hpNot v
    calc
      p = R.homeo q := hqp.symm
      _ = R.homeo (R.refined.facePoint t v) := congrArg R.homeo hqv
      _ = K.levelFaceVertexPoint t v := rfl
  rintro z ⟨x, hxd, rfl⟩
  apply hrs
  refine ⟨x, ?_, rfl⟩
  have hxe : x ∈ R.refined.faceCarrier e := by
    rw [hed]
    exact hxd
  intro v hvr
  exact hxe v (fun hve ↦ hvr (Finset.inter_subset_left hve))

/-- Adaptive-tile specialization of nested-edge no crossing.  At a common point which is not a
resolved vertex of the later tile, the later edge is contained in the earlier tile. -/
theorem adaptiveFace_edgeCarrier_subset_of_level_le_of_common_not_boundaryVertex
    (hU : IsOpen U) {s t : K.AdaptiveFace U} (hst : s ≠ t)
    (hlevel : s.1 ≤ t.1) (i : ZMod 3) {p : K.realization}
    (hps : p ∈ K.adaptiveFaceCarrier U s)
    (hpt : p ∈ K.levelFaceEdgeCarrier t.2.val i)
    (hpNot : p ∉ K.boundaryVertices U hU t) :
    K.levelFaceEdgeCarrier t.2.val i ⊆ K.adaptiveFaceCarrier U s := by
  rcases s with ⟨n, s⟩
  rcases t with ⟨m, t⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hlevel
  apply K.levelFaceEdgeCarrier_subset_of_common_not_vertex n k s.val t.val i
  · exact K.disjoint_adaptiveFaceRelInterior_carrier U
      (s := ⟨n + k, t⟩) (t := ⟨n, s⟩) (fun h ↦ hst h.symm)
  · exact hps
  · exact hpt
  · intro v hpv
    apply hpNot
    rw [hpv]
    exact K.adaptiveVertexPoint_mem_boundaryVertices U hU ⟨n + k, t⟩ v

/-- The barycentric center of one adaptive tile, transported to the original realization. -/
noncomputable def adaptiveFaceCenter (t : K.AdaptiveFace U) : K.realization :=
  (K.safeSubdivision t.1).homeo
    ((K.safeSubdivision t.1).refined.faceStandardMap t.2.val
      ((K.safeSubdivision t.1).refined.faceCenterSimplex t.2.val))

omit [AdaptiveSafety.IsAdmissible K U] in
theorem adaptiveFaceCenter_mem_relInterior (t : K.AdaptiveFace U) :
    K.adaptiveFaceCenter U t ∈ K.adaptiveFaceRelInterior U t := by
  refine ⟨(K.safeSubdivision t.1).refined.faceStandardMap t.2.val
      ((K.safeSubdivision t.1).refined.faceCenterSimplex t.2.val), ?_, rfl⟩
  constructor
  · intro v hv
    rw [(K.safeSubdivision t.1).refined.faceStandardMap_val]
    exact extendFaceCoordinates_of_notMem t.2.val.val _ hv
  · intro v hv
    rw [(K.safeSubdivision t.1).refined.faceStandardMap_val,
      extendFaceCoordinates_of_mem t.2.val.val _ hv]
    norm_num

omit [AdaptiveSafety.IsAdmissible K U] in
theorem adaptiveFaceCenter_mem_carrier (t : K.AdaptiveFace U) :
    K.adaptiveFaceCenter U t ∈ K.adaptiveFaceCarrier U t :=
  K.levelFaceRelInterior_subset_carrier t.2.val
    (K.adaptiveFaceCenter_mem_relInterior U t)

theorem adaptiveFaceCenter_ne_boundaryVertex (hU : IsOpen U)
    (t : K.AdaptiveFace U) {p : K.realization}
    (hp : p ∈ K.boundaryVertices U hU t) :
    K.adaptiveFaceCenter U t ≠ p := by
  intro h
  exact K.boundaryVertices_not_mem_relInterior U hU t hp
    (h ▸ K.adaptiveFaceCenter_mem_relInterior U t)

/-- One of the consecutive intervals in the ordered subdivision of an adaptive edge. -/
abbrev AdaptiveEdgeInterval (hU : IsOpen U) (t : K.AdaptiveFace U) (i : ZMod 3) :=
  Fin ((K.boundaryEdgeVertexList U hU t i).length - 1)

/-- First endpoint of a resolved adaptive-edge interval. -/
noncomputable def adaptiveEdgeIntervalFirst (hU : IsOpen U)
    (t : K.AdaptiveFace U) (i : ZMod 3)
    (j : K.AdaptiveEdgeInterval U hU t i) : K.realization :=
  (K.boundaryEdgeVertexList U hU t i).get
    ⟨j.val, by
      have hj := j.isLt
      omega⟩

/-- Second endpoint of a resolved adaptive-edge interval. -/
noncomputable def adaptiveEdgeIntervalSecond (hU : IsOpen U)
    (t : K.AdaptiveFace U) (i : ZMod 3)
    (j : K.AdaptiveEdgeInterval U hU t i) : K.realization :=
  (K.boundaryEdgeVertexList U hU t i).get
    ⟨j.val + 1, by
      have hj := j.isLt
      omega⟩

theorem adaptiveEdgeIntervalFirst_mem_boundaryEdgeVertices (hU : IsOpen U)
    (t : K.AdaptiveFace U) (i : ZMod 3)
    (j : K.AdaptiveEdgeInterval U hU t i) :
    K.adaptiveEdgeIntervalFirst U hU t i j ∈
      K.boundaryEdgeVertices U hU t i := by
  rw [← K.mem_boundaryEdgeVertexList_iff U hU t i]
  exact List.get_mem _ _

theorem adaptiveEdgeIntervalSecond_mem_boundaryEdgeVertices (hU : IsOpen U)
    (t : K.AdaptiveFace U) (i : ZMod 3)
    (j : K.AdaptiveEdgeInterval U hU t i) :
    K.adaptiveEdgeIntervalSecond U hU t i j ∈
      K.boundaryEdgeVertices U hU t i := by
  rw [← K.mem_boundaryEdgeVertexList_iff U hU t i]
  exact List.get_mem _ _

theorem adaptiveEdgeIntervalFirst_ne_second (hU : IsOpen U)
    (t : K.AdaptiveFace U) (i : ZMod 3)
    (j : K.AdaptiveEdgeInterval U hU t i) :
    K.adaptiveEdgeIntervalFirst U hU t i j ≠
      K.adaptiveEdgeIntervalSecond U hU t i j := by
  intro h
  have hn := K.boundaryEdgeVertexList_nodup U hU t i
  have hij := hn.injective_get h
  have hval := congrArg Fin.val hij
  simp only at hval
  omega

/-- Consecutive vertices in the resolved edge order have strictly increasing edge parameter. -/
theorem adaptiveEdgeInterval_parameter_lt (hU : IsOpen U)
    (t : K.AdaptiveFace U) (i : ZMod 3)
    (j : K.AdaptiveEdgeInterval U hU t i) :
    K.levelFaceEdgeParameter t.2.val i
        (K.adaptiveEdgeIntervalFirst U hU t i j) <
      K.levelFaceEdgeParameter t.2.val i
        (K.adaptiveEdgeIntervalSecond U hU t i j) := by
  let a : Fin (K.boundaryEdgeVertexList U hU t i).length :=
    ⟨j.val, by
      have hj := j.isLt
      omega⟩
  let b : Fin (K.boundaryEdgeVertexList U hU t i).length :=
    ⟨j.val + 1, by
      have hj := j.isLt
      omega⟩
  have hab : a < b := by
    exact Nat.lt_succ_self j.val
  have hle := (K.boundaryEdgeVertexList_pairwise_parameter_le U hU t i).rel_get_of_lt hab
  have hne : K.levelFaceEdgeParameter t.2.val i
        (K.adaptiveEdgeIntervalFirst U hU t i j) ≠
      K.levelFaceEdgeParameter t.2.val i
        (K.adaptiveEdgeIntervalSecond U hU t i j) := by
    intro heq
    exact K.adaptiveEdgeIntervalFirst_ne_second U hU t i j
      (K.levelFaceEdgeParameter_injOn t.2.val i
        ((K.mem_boundaryEdgeVertices_iff U hU t i _).mp
          (K.adaptiveEdgeIntervalFirst_mem_boundaryEdgeVertices U hU t i j)).2
        ((K.mem_boundaryEdgeVertices_iff U hU t i _).mp
          (K.adaptiveEdgeIntervalSecond_mem_boundaryEdgeVertices U hU t i j)).2
        heq)
  exact lt_of_le_of_ne hle hne

/-- Every parameter on an adaptive edge lies between the parameters of two consecutive
resolved boundary vertices. -/
theorem exists_adaptiveEdgeInterval_parameter_mem_Icc (hU : IsOpen U)
    (t : K.AdaptiveFace U) (i : ZMod 3) {r : ℝ}
    (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    ∃ j : K.AdaptiveEdgeInterval U hU t i,
      r ∈ Set.Icc
        (K.levelFaceEdgeParameter t.2.val i
          (K.adaptiveEdgeIntervalFirst U hU t i j))
        (K.levelFaceEdgeParameter t.2.val i
          (K.adaptiveEdgeIntervalSecond U hU t i j)) := by
  let L := K.boundaryEdgeVertexList U hU t i
  have hlength : 2 ≤ L.length :=
    K.two_le_boundaryEdgeVertexList_length U hU t i
  have hfirst : K.levelFaceEdgeParameter t.2.val i
      (L.get ⟨0, by omega⟩) ≤ r := by
    change K.levelFaceEdgeParameter t.2.val i
      ((K.boundaryEdgeVertexList U hU t i).get ⟨0, by
        have := K.two_le_boundaryEdgeVertexList_length U hU t i
        omega⟩) ≤ r
    rw [K.boundaryEdgeVertexList_first_parameter U hU t i]
    exact hr.1
  have hlast : r ≤ K.levelFaceEdgeParameter t.2.val i
      (L.get ⟨L.length - 1, by omega⟩) := by
    change r ≤ K.levelFaceEdgeParameter t.2.val i
      ((K.boundaryEdgeVertexList U hU t i).get
        ⟨(K.boundaryEdgeVertexList U hU t i).length - 1, by
          have := K.two_le_boundaryEdgeVertexList_length U hU t i
          omega⟩)
    rw [K.boundaryEdgeVertexList_last_parameter U hU t i]
    exact hr.2
  obtain ⟨j, hj⟩ := exists_adjacent_get_of_pairwise_le (r := r) L
    (K.levelFaceEdgeParameter t.2.val i)
    hlength
    (K.boundaryEdgeVertexList_pairwise_parameter_le U hU t i)
    hfirst hlast
  refine ⟨j, ?_⟩
  have hjlt : j.val < (K.boundaryEdgeVertexList U hU t i).length - 1 := by
    simpa only [L] using j.isLt
  change K.levelFaceEdgeParameter t.2.val i
      ((K.boundaryEdgeVertexList U hU t i).get ⟨j.val, by
        omega⟩) ≤ r ∧
    r ≤ K.levelFaceEdgeParameter t.2.val i
      ((K.boundaryEdgeVertexList U hU t i).get ⟨j.val + 1, by
        omega⟩)
  exact hj

/-- No resolved boundary mark lies strictly between the two consecutive marks of an adaptive
edge interval. -/
theorem not_parameter_mem_Ioo_adaptiveEdgeInterval (hU : IsOpen U)
    (t : K.AdaptiveFace U) (i : ZMod 3)
    (j : K.AdaptiveEdgeInterval U hU t i)
    {p : K.realization} (hp : p ∈ K.boundaryEdgeVertices U hU t i) :
    K.levelFaceEdgeParameter t.2.val i p ∉ Set.Ioo
      (K.levelFaceEdgeParameter t.2.val i
        (K.adaptiveEdgeIntervalFirst U hU t i j))
      (K.levelFaceEdgeParameter t.2.val i
        (K.adaptiveEdgeIntervalSecond U hU t i j)) := by
  let L := K.boundaryEdgeVertexList U hU t i
  let a : Fin L.length := ⟨j.val, by
    have hj := j.isLt
    dsimp only [L]
    omega⟩
  let b : Fin L.length := ⟨j.val + 1, by
    have hj := j.isLt
    dsimp only [L]
    omega⟩
  have hab : a < b := by
    exact Nat.lt_succ_self j.val
  have hpL : p ∈ L :=
    (K.mem_boundaryEdgeVertexList_iff U hU t i p).mpr hp
  obtain ⟨k, hk⟩ := List.get_of_mem hpL
  have hpair := K.boundaryEdgeVertexList_pairwise_parameter_le U hU t i
  intro hpBetween
  by_cases hka : k ≤ a
  · have hle : K.levelFaceEdgeParameter t.2.val i (L.get k) ≤
        K.levelFaceEdgeParameter t.2.val i (L.get a) := by
      rcases hka.eq_or_lt with hka | hka
      · rw [hka]
      · exact hpair.rel_get_of_lt hka
    have hpa : K.levelFaceEdgeParameter t.2.val i p ≤
        K.levelFaceEdgeParameter t.2.val i
          (K.adaptiveEdgeIntervalFirst U hU t i j) := by
      simpa only [hk, adaptiveEdgeIntervalFirst, L, a] using hle
    exact (not_lt_of_ge hpa) hpBetween.1
  · have hbk : b ≤ k := by
      have : a.val < k.val := Nat.lt_of_not_ge hka
      change j.val < k.val at this
      change j.val + 1 ≤ k.val
      omega
    have hle : K.levelFaceEdgeParameter t.2.val i (L.get b) ≤
        K.levelFaceEdgeParameter t.2.val i (L.get k) := by
      rcases hbk.eq_or_lt with hbk | hbk
      · rw [hbk]
      · exact hpair.rel_get_of_lt hbk
    have hbp : K.levelFaceEdgeParameter t.2.val i
          (K.adaptiveEdgeIntervalSecond U hU t i j) ≤
        K.levelFaceEdgeParameter t.2.val i p := by
      simpa only [hk, adaptiveEdgeIntervalSecond, L, b] using hle
    exact (not_lt_of_ge hbp) hpBetween.2

/-- The countable family of fan triangles before identifying their shared geometric edges. -/
abbrev AdaptiveFanFace (hU : IsOpen U) :=
  Σ t : K.AdaptiveFace U, Σ i : ZMod 3, K.AdaptiveEdgeInterval U hU t i

/-- The finite family of all resolved fan triangles over one adaptive tile. -/
noncomputable def adaptiveFanFacesOver (hU : IsOpen U)
    (t : K.AdaptiveFace U) : Finset (K.AdaptiveFanFace U hU) :=
  ((Finset.univ : Finset (ZMod 3)).sigma fun i ↦
      (Finset.univ : Finset (K.AdaptiveEdgeInterval U hU t i))).map
    ⟨fun p ↦ ⟨t, p⟩, by
      intro p q hpq
      exact eq_of_heq (Sigma.mk.inj_iff.mp hpq).2⟩

theorem mem_adaptiveFanFacesOver_iff (hU : IsOpen U)
    (t : K.AdaptiveFace U) (f : K.AdaptiveFanFace U hU) :
    f ∈ K.adaptiveFanFacesOver U hU t ↔ f.1 = t := by
  classical
  constructor
  · intro hf
    obtain ⟨p, -, hp⟩ := Finset.mem_map.mp hf
    exact (congrArg Sigma.fst hp).symm
  · intro hft
    subst t
    apply Finset.mem_map.mpr
    exact ⟨f.2, by simp, rfl⟩

/-- The `adaptiveFanFaceVertices` declaration. -/
noncomputable def adaptiveFanFaceVertices (hU : IsOpen U)
    (f : K.AdaptiveFanFace U hU) : Finset K.realization :=
  {K.adaptiveFaceCenter U f.1,
    K.adaptiveEdgeIntervalFirst U hU f.1 f.2.1 f.2.2,
    K.adaptiveEdgeIntervalSecond U hU f.1 f.2.1 f.2.2}

theorem adaptiveFanFaceVertices_card (hU : IsOpen U)
    (f : K.AdaptiveFanFace U hU) :
    (K.adaptiveFanFaceVertices U hU f).card = 3 := by
  have hp := K.adaptiveEdgeIntervalFirst_mem_boundaryEdgeVertices U hU
    f.1 f.2.1 f.2.2
  have hq := K.adaptiveEdgeIntervalSecond_mem_boundaryEdgeVertices U hU
    f.1 f.2.1 f.2.2
  have hcp : K.adaptiveFaceCenter U f.1 ≠
      K.adaptiveEdgeIntervalFirst U hU f.1 f.2.1 f.2.2 :=
    K.adaptiveFaceCenter_ne_boundaryVertex U hU f.1
      ((K.mem_boundaryEdgeVertices_iff U hU f.1 f.2.1 _).mp hp).1
  have hcq : K.adaptiveFaceCenter U f.1 ≠
      K.adaptiveEdgeIntervalSecond U hU f.1 f.2.1 f.2.2 :=
    K.adaptiveFaceCenter_ne_boundaryVertex U hU f.1
      ((K.mem_boundaryEdgeVertices_iff U hU f.1 f.2.1 _).mp hq).1
  have hpq := K.adaptiveEdgeIntervalFirst_ne_second U hU
    f.1 f.2.1 f.2.2
  simp [adaptiveFanFaceVertices, hcp, hcq, hpq]

end IntrinsicTwoComplex

end Moise
end ClassificationOfSurfaces
end Topology
end LeanEval
