/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
module

public import LeanPool.Kepler.Graphs.StaticPeel.JordanPeelBase
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.IntervalCases

/-!
# Tame Fgraph Bridge

Stage M3.3: Direct `TamePlanarHypermap` → `tameTightS7_fgraph` Bridge.
  Proves directly from `StaticTamePlanarHypermap H` (+ integer `S7` witness for general `maxFace ≤
  6`,
  or directly from real `Tame13a` when `maxFace ≤ 4`) + `isRestricted_to_staticFgraph` that `L`
  satisfies `tameTightS7_fgraph L` — with ZERO `Graph`, ZERO `GoodGraphV4`, ZERO `PlaneGraphs`,
  ZERO `TameCorr*`, ZERO `Jcajydu*`, and ZERO banned imports!
  True Standard Three: ZERO `sorry`, ZERO `admit`, ZERO `axiom`, ZERO `native_decide`.
-/

@[expose] public section

namespace Kepler.Text.Tame.Static

open Kepler.Text
open Kepler.Assembly
open Kepler.Graphs
open Kepler.Graphs.StaticCert

/-! ## §1 Verbatim `TamePlanarHypermap` & `AdmissibleS7Hypermap` over `Hypermap` (`Part01`) -/

/-- Finite-support real set sum (matches `Kepler.Text.setSum` verbatim). -/
noncomputable def staticSetSum {α : Type*} (s : Set α) (f : α → ℝ) : ℝ := by
  classical
  exact if h : s.Finite then ∑ x ∈ h.toFinset, f x else 0

/-- Finite-support natural set sum (matches `TameCorrFloor.nsum` verbatim). -/
noncomputable def staticNsum {α : Type*} (s : Set α) (f : α → ℕ) : ℕ := by
  classical
  exact if h : s.Finite then ∑ x ∈ h.toFinset, f x else 0

/-- Total face-weight threshold used in the static tameness conditions. -/
def staticTgt : ℝ := 1.541
/-- Minimum triangular face-weight sum at a vertex with five triangles and one exceptional face. -/
def staticATame : ℝ := 0.63

/-- Minimum admissible weight of a single face as a function of its size. -/
def staticDTame (n : ℕ) : ℝ :=
  if n = 3 then 0 else
    if n = 4 then 0.206 else
      if n = 5 then 0.4819 else
        if n = 6 then 0.712 else staticTgt

/-- Minimum incident weight at a vertex with specified triangle and quadrilateral counts. -/
def staticBTame (p q : ℕ) : ℝ :=
  if p = 0 ∧ q = 3 then 0.618 else if p = 0 ∧ q = 4 then 0.97 else
    if p = 1 ∧ q = 2 then 0.656 else if p = 1 ∧ q = 3 then 0.618 else
      if p = 2 ∧ q = 1 then 0.797 else if p = 2 ∧ q = 2 then 0.412 else
        if p = 2 ∧ q = 3 then 1.2851 else if p = 3 ∧ q = 1 then 0.311 else
          if p = 3 ∧ q = 2 then 0.817 else if p = 4 ∧ q = 0 then 0.347 else
            if p = 4 ∧ q = 1 then 0.366 else if p = 5 ∧ q = 0 then 0.04 else
              if p = 5 ∧ q = 1 then 1.136 else if p = 6 ∧ q = 0 then 0.686 else
                if p = 7 ∧ q = 0 then 1.450 else staticTgt

/-- A dart's edge and its node share only that dart. -/
def StaticNoLoops {α : Type*} [DecidableEq α] (H : Hypermap α) : Prop :=
  ∀ x y, x ∈ H.edge y → x ∈ H.node y → x = y

/-- Faces incident to the node of the given dart whose sizes satisfy the predicate. -/
def StaticMeetingNodeSet {α : Type*} [DecidableEq α]
    (H : Hypermap α) (P : ℕ → Prop) (x : α) : Set (Set α) :=
  {F | ∃ y ∈ H.darts, F = H.face y ∧ P (H.face y).ncard ∧ y ∈ H.node x}

/-- All faces incident to the node of the given dart. -/
def StaticFaceMeetingNode {α : Type*} [DecidableEq α] (H : Hypermap α) (x : α) : Set (Set α) :=
  StaticMeetingNodeSet H (fun _ => True) x

/-- Triangular faces incident to the node of the given dart. -/
def StaticTriMeetingNode {α : Type*} [DecidableEq α] (H : Hypermap α) (x : α) : Set (Set α) :=
  StaticMeetingNodeSet H (fun n => n = 3) x

/-- Quadrilateral faces incident to the node of the given dart. -/
def StaticQuadMeetingNode {α : Type*} [DecidableEq α] (H : Hypermap α) (x : α) : Set (Set α) :=
  StaticMeetingNodeSet H (fun n => n = 4) x

/-- Pentagonal faces incident to the node of the given dart. -/
def StaticPentMeetingNode {α : Type*} [DecidableEq α] (H : Hypermap α) (x : α) : Set (Set α) :=
  StaticMeetingNodeSet H (fun n => n = 5) x

/-- Hexagonal faces incident to the node of the given dart. -/
def StaticHexMeetingNode {α : Type*} [DecidableEq α] (H : Hypermap α) (x : α) : Set (Set α) :=
  StaticMeetingNodeSet H (fun n => n = 6) x

/-- Incident faces with at most four darts. -/
def StaticTQMeetingNode {α : Type*} [DecidableEq α] (H : Hypermap α) (x : α) : Set (Set α) :=
  StaticMeetingNodeSet H (fun n => n ≤ 4) x

/-- Incident faces with at least five darts. -/
def StaticExceptMeetingNode {α : Type*} [DecidableEq α] (H : Hypermap α) (x : α) : Set (Set α) :=
  StaticMeetingNodeSet H (fun n => 5 ≤ n) x

/-- Counts of triangular, quadrilateral and exceptional faces incident to a node. -/
noncomputable def staticTypeOfNode {α : Type*} [DecidableEq α] (H : Hypermap α) (x : α) :
    ℕ × ℕ × ℕ :=
  ((StaticTriMeetingNode H x).ncard,
   (StaticQuadMeetingNode H x).ncard,
   (StaticExceptMeetingNode H x).ncard)

/-- Every face weight meets the lower bound for its size. -/
def StaticAdm1 {α : Type*} [DecidableEq α] (H : Hypermap α) (w : Set α → ℝ) : Prop :=
  ∀ x ∈ H.darts, staticDTame (H.face x).ncard ≤ w (H.face x)

/-- Each node with only triangle and quadrilateral incidences meets its profile weight bound. -/
def StaticAdm2 {α : Type*} [DecidableEq α] (H : Hypermap α) (w : Set α → ℝ) : Prop :=
  ∀ x ∈ H.darts, (StaticExceptMeetingNode H x).ncard = 0 →
    staticBTame (StaticTriMeetingNode H x).ncard (StaticQuadMeetingNode H x).ncard ≤
      staticSetSum (StaticFaceMeetingNode H x) w

/-- The triangle weights at a node of profile (5, 0, 1) meet the exceptional profile bound. -/
def StaticAdm3 {α : Type*} [DecidableEq α] (H : Hypermap α) (w : Set α → ℝ) : Prop :=
  ∀ x ∈ H.darts, staticTypeOfNode H x = (5, 0, 1) →
    staticATame ≤ staticSetSum (StaticTriMeetingNode H x) w

/-- All three face and node weight conditions for static tameness. -/
def StaticAdmissibleWeight {α : Type*} [DecidableEq α] (H : Hypermap α) (w : Set α → ℝ) : Prop :=
  StaticAdm1 H w ∧ StaticAdm2 H w ∧ StaticAdm3 H w

/-- Verbatim `TamePlanarHypermap` (`tame_defs.hl:180-184`, `TameLp/Part01.lean:459`)
defined directly over `Hypermap` from `Hypermap/Part01.lean` with ZERO banned imports. -/
def StaticTamePlanarHypermap {α : Type*} [DecidableEq α] (H : Hypermap α) : Prop :=
  (H.Plain ∧ H.Planar) ∧
  (H.Connected ∧ H.Simple) ∧
  H.EdgeNondegenerate ∧
  StaticNoLoops H ∧
  StaticIsNoDoubleJoins H ∧
  (3 ≤ H.numberOfFaces) ∧
  (∀ x ∈ H.darts, 3 ≤ (H.face x).ncard ∧ (H.face x).ncard ≤ 6) ∧
  (H.numberOfNodes = 13 ∨ H.numberOfNodes = 14 ∨ H.numberOfNodes = 15) ∧
  (∀ x ∈ H.darts, 3 ≤ (H.node x).ncard) ∧
  (∀ x ∈ H.darts, (H.node x).ncard ≤ 7) ∧
  (∀ x ∈ H.darts,
    (5 ≤ (H.face x).ncard ∧ (H.node x).ncard = 6 → staticTypeOfNode H x = (5, 0, 1)) ∧
    (5 ≤ (H.face x).ncard → (H.node x).ncard ≤ 6)) ∧
  (∃ w : Set α → ℝ, StaticAdmissibleWeight H w ∧ staticSetSum H.faceSet w < staticTgt)

/-- Integer `S7` admissibility interface on `H` (drop-in compatible with `admissibleS7_hypermap`
in `Kepler.Text.Tame.Tight.VertexStarLP`). -/
def AdmissibleS7Hypermap {α : Type*} [DecidableEq α] (H : Hypermap α) (wH : Set α → ℕ) : Prop :=
  (∀ x ∈ H.darts, squanderFace (H.face x).ncard ≤ wH (H.face x)) ∧
  (∀ x ∈ H.darts, (StaticExceptMeetingNode H x).ncard = 0 →
    squanderVertex (StaticTriMeetingNode H x).ncard (StaticQuadMeetingNode H x).ncard ≤
      staticNsum (StaticFaceMeetingNode H x) wH) ∧
  (∀ x ∈ H.darts, staticTypeOfNode H x = (5, 0, 1) →
    excessTCount ≤ staticNsum (StaticTriMeetingNode H x) wH) ∧
  (∀ x ∈ H.darts, staticTypeOfNode H x = (2, 0, 1) →
    1734 ≤ staticNsum (StaticTriMeetingNode H x) wH) ∧
  (∀ x ∈ H.darts, staticTypeOfNode H x = (4, 0, 1) →
    535 ≤ staticNsum (StaticTriMeetingNode H x) wH) ∧
  (∀ x ∈ H.darts, staticTypeOfNode H x = (3, 1, 1) →
    3164 ≤ staticNsum (StaticTQMeetingNode H x) wH) ∧
  (∀ x ∈ H.darts, staticTypeOfNode H x = (2, 2, 1) →
    7667 ≤ staticNsum (StaticTQMeetingNode H x) wH) ∧
  (∀ x ∈ H.darts, staticTypeOfNode H x = (2, 1, 2) →
    2664 ≤ staticNsum (StaticTQMeetingNode H x) wH) ∧
  (∀ x ∈ H.darts,
    squanderVertexS7 (StaticTriMeetingNode H x).ncard (StaticQuadMeetingNode H x).ncard
      (StaticPentMeetingNode H x).ncard (StaticHexMeetingNode H x).ncard ≤
      staticNsum (StaticFaceMeetingNode H x) wH) ∧
  staticNsum H.faceSet wH < squanderTarget

/-! ## §2 `StaticTamePlanarHypermap → StaticIsRestricted` -/

theorem staticTamePlanar_isRestricted {α : Type*} [DecidableEq α]
    {H : Hypermap α} (htp : StaticTamePlanarHypermap H) :
    StaticIsRestricted H := by
  obtain ⟨⟨hplain, hplanar⟩, ⟨hconn, hsimp⟩, hedge, _, hndj, ht8, ht9a, _, ht11a, _, _, _⟩ := htp
  refine ⟨?_, hplanar, hplain, hconn, hsimp, hndj, hedge, ?_, fun x hx => (ht9a x hx).1⟩
  · intro hempty
    have hfs : H.faceSet = ∅ := by
      ext F; simp only [Hypermap.faceSet, Set.mem_empty_iff_false, iff_false]
      rintro ⟨x, hx, _⟩; rw [hempty] at hx; simp at hx
    have h0 : H.numberOfFaces = 0 := by unfold Hypermap.numberOfFaces; rw [hfs, Set.ncard_empty]
    omega
  · intro x hx hfix
    have horb : H.node x = {x} := by
      ext y; constructor
      · rintro ⟨k, rfl⟩
        have hpow : ∀ n, (H.nodeMap ^ n) x = x := by
          intro n; induction n with
          | zero => simp
          | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, hfix]
        exact hpow k
      · intro hy; rw [Set.mem_singleton_iff.mp hy]; exact H.mem_node_self x
    have h1 := ht11a x hx
    rw [horb, Set.ncard_singleton] at h1; omega

/-! ## §3 Hypermap `Iso` Transport of `StaticTamePlanarHypermap` & `AdmissibleS7Hypermap` -/

private theorem staticMeetingNodeSet_subset_faceSet {α : Type*} [DecidableEq α]
    (H : Hypermap α) (P : ℕ → Prop) (x : α) :
    StaticMeetingNodeSet H P x ⊆ H.faceSet := by
  rintro F ⟨y, hy, rfl, _, _⟩; exact ⟨y, hy, rfl⟩

private theorem staticMeetingNodeSet_finite {α : Type*} [DecidableEq α]
    (H : Hypermap α) (P : ℕ → Prop) (x : α) :
    (StaticMeetingNodeSet H P x).Finite :=
  H.faceSet_finite.subset (staticMeetingNodeSet_subset_faceSet H P x)

private theorem image_injOn_of_bij {α β : Type*} {f : α → β} {S : Set α} {T : Set β}
    (hbij : Set.BijOn f S T) {A : Set (Set α)} (hsub : ∀ X ∈ A, X ⊆ S) :
    Set.InjOn (fun X : Set α => f '' X) A := by
  intro X hX Y hY hXY
  dsimp only at hXY
  ext a; constructor
  · intro ha
    have hfa : f a ∈ f '' Y := hXY ▸ ⟨a, ha, rfl⟩
    obtain ⟨b, hb, hba⟩ := hfa
    exact (hbij.2.1 (hsub Y hY hb) (hsub X hX ha) hba) ▸ hb
  · intro ha
    have hfa : f a ∈ f '' X := hXY.symm ▸ ⟨a, ha, rfl⟩
    obtain ⟨b, hb, hba⟩ := hfa
    exact (hbij.2.1 (hsub X hX hb) (hsub Y hY ha) hba) ▸ hb

private theorem iso_meetingNodeSet_image {α β : Type*} [DecidableEq α] [DecidableEq β]
    {H : Hypermap α} {G : Hypermap β} {f : α → β}
    (hbij : Set.BijOn f ↑H.darts ↑G.darts)
    (hcomm : ∀ x ∈ H.darts, G.edgeMap (f x) = f (H.edgeMap x) ∧
      G.nodeMap (f x) = f (H.nodeMap x) ∧ G.faceMap (f x) = f (H.faceMap x))
    {x : α} (hx : x ∈ H.darts) (P : ℕ → Prop) :
    StaticMeetingNodeSet G P (f x) = (fun F : Set α => f '' F) '' StaticMeetingNodeSet H P x := by
  have hn : ∀ a ∈ H.darts, G.nodeMap (f a) = f (H.nodeMap a) := fun a ha => (hcomm a ha).2.1
  have hf : ∀ a ∈ H.darts, G.faceMap (f a) = f (H.faceMap a) := fun a ha => (hcomm a ha).2.2
  have hface_img : ∀ a ∈ H.darts, G.face (f a) = f '' H.face a :=
    fun a ha => iso_orbit_image H.faceMap_permutes hf ha
  have hface_card : ∀ a ∈ H.darts, (G.face (f a)).ncard = (H.face a).ncard := fun a ha => by
    rw [hface_img a ha, (hbij.2.1.mono (H.face_subset_darts ha)).ncard_image]
  have hnode_img : G.node (f x) = f '' H.node x := iso_orbit_image H.nodeMap_permutes hn hx
  ext S; constructor
  · rintro ⟨z, hz, rfl, hPz, hzn⟩
    obtain ⟨y, hy, rfl⟩ := hbij.2.2 hz
    rw [hnode_img] at hzn
    obtain ⟨y', hy', hyy'⟩ := hzn
    have hy_eq : y' = y := hbij.2.1 (H.node_subset_darts hx hy') hy hyy'
    subst hy_eq
    refine ⟨H.face y', ⟨y', hy, rfl, ?_, hy'⟩, (hface_img y' hy).symm⟩
    rwa [← hface_card y' hy]
  · rintro ⟨F, ⟨y, hy, rfl, hPy, hyn⟩, rfl⟩
    refine ⟨f y, hbij.1 hy, (hface_img y hy).symm, ?_, ?_⟩
    · rwa [hface_card y hy]
    · rw [hnode_img]; exact ⟨y, hyn, rfl⟩

private theorem iso_faceSet_image' {α β : Type*} [DecidableEq α] [DecidableEq β]
    {H : Hypermap α} {G : Hypermap β} {f : α → β}
    (hbij : Set.BijOn f ↑H.darts ↑G.darts)
    (hf : ∀ x ∈ H.darts, G.faceMap (f x) = f (H.faceMap x)) :
    G.faceSet = (fun F : Set α => f '' F) '' H.faceSet := by
  ext S; constructor
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨y, hy, rfl⟩ := hbij.2.2 hz
    exact ⟨H.face y, ⟨y, hy, rfl⟩, (iso_orbit_image H.faceMap_permutes hf hy).symm⟩
  · rintro ⟨F, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨f y, hbij.1 hy, iso_orbit_image H.faceMap_permutes hf hy⟩

private theorem iso_nodeSet_image' {α β : Type*} [DecidableEq α] [DecidableEq β]
    {H : Hypermap α} {G : Hypermap β} {f : α → β}
    (hbij : Set.BijOn f ↑H.darts ↑G.darts)
    (hn : ∀ x ∈ H.darts, G.nodeMap (f x) = f (H.nodeMap x)) :
    G.nodeSet = (fun N : Set α => f '' N) '' H.nodeSet := by
  ext S; constructor
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨y, hy, rfl⟩ := hbij.2.2 hz
    exact ⟨H.node y, ⟨y, hy, rfl⟩, (iso_orbit_image H.nodeMap_permutes hn hy).symm⟩
  · rintro ⟨N, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨f y, hbij.1 hy, iso_orbit_image H.nodeMap_permutes hn hy⟩

private theorem staticNsum_image {α β : Type*} {g : α → β} {A : Set α}
    (hfin : A.Finite) (hinj : Set.InjOn g A) (w : β → ℕ) :
    staticNsum (g '' A) w = staticNsum A (w ∘ g) := by
  classical
  have hfin' : (g '' A).Finite := hfin.image g
  simp only [staticNsum, hfin', hfin, ↓reduceDIte]
  have htf : hfin'.toFinset = hfin.toFinset.image g := by
    ext y; simp [Set.Finite.mem_toFinset]
  rw [htf, Finset.sum_image (fun a ha b hb => hinj (hfin.mem_toFinset.mp ha) (hfin.mem_toFinset.mp
    hb))]
  rfl

private theorem natWeightPreimage_apply {α β : Type*} [DecidableEq α] [DecidableEq β]
    {H : Hypermap α} {G : Hypermap β} {f : α → β}
    (hbij : Set.BijOn f ↑H.darts ↑G.darts) {S : Set α} (hS : S ⊆ ↑H.darts) (w : Set α → ℕ) :
    w {x : α | x ∈ H.darts ∧ f x ∈ f '' S} = w S := by
  congr 1; ext x; constructor
  · rintro ⟨hx, ⟨y, hy, hxy⟩⟩; exact (hbij.2.1 (hS hy) hx hxy) ▸ hy
  · intro hx; exact ⟨hS hx, ⟨x, hx, rfl⟩⟩

/-! ## §4 Floor Discretization of Real `Tame13a` Weight for `maxFace ≤ 4` -/

/-- Clean non-empty finite-set floor-sum bound: if `s.Nonempty`, `B ≤ ∑ w`, and `N + s.card ≤ 10000
* B + 1`
with strict inequality `N + s.card < 10000 * B + 1` (or equivalently `N + s.card - 1 < 10000 * B`),
then
`N ≤ ∑ x ∈ s, Nat.floor (10000 * w x)`! -/
private theorem floor_sum_ge_of_real {ι : Type*} {s : Finset ι} (hne : s.Nonempty)
    {w : ι → ℝ} {B : ℝ} (hB : B ≤ ∑ x ∈ s, w x) {N : ℕ}
    (hstrict : (N : ℝ) + (s.card : ℝ) < 10000 * B + 1) :
    N ≤ ∑ x ∈ s, Nat.floor (10000 * w x) := by
  have h1 : ∑ x ∈ s, (10000 * w x) < ∑ x ∈ s, ((Nat.floor (10000 * w x) : ℝ) + 1) :=
    Finset.sum_lt_sum_of_nonempty hne fun x _ => Nat.lt_floor_add_one (10000 * w x)
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one] at h1
  have h2 : 10000 * B ≤ ∑ x ∈ s, (10000 * w x) := by rw [← Finset.mul_sum]; linarith
  have hlt_real : (N : ℝ) < ((∑ x ∈ s, Nat.floor (10000 * w x) : ℕ) : ℝ) + 1 := by
    rw [Nat.cast_sum]; linarith
  have hlt_nat : N < (∑ x ∈ s, Nat.floor (10000 * w x)) + 1 := by exact_mod_cast hlt_real
  omega

/-- For any `StaticTamePlanarHypermap H` with `∀ x ∈ H.darts, (H.face x).ncard ≤ 4`,
the uniform floor discretization `wH F := Nat.floor (10000 * w F)` of the `Tame13a` weight `w`
satisfies `AdmissibleS7Hypermap H wH`! -/
theorem admissibleS7Hypermap_of_tamePlanar_le4 {α : Type*} [DecidableEq α]
    {H : Hypermap α} (htp : StaticTamePlanarHypermap H)
    (hle4 : ∀ x ∈ H.darts, (H.face x).ncard ≤ 4) :
    ∃ wH : Set α → ℕ, AdmissibleS7Hypermap H wH := by
  obtain ⟨_, ⟨_, hsimp⟩, _, _, _, _, ht9a, _, ht11a, ht11b, _, ⟨w, ⟨hadm1, hadm2, _⟩, htot⟩⟩ := htp
  let wH : Set α → ℕ := fun F => Nat.floor (10000 * w F)
  have hw_nn : ∀ F ∈ H.faceSet, 0 ≤ w F := by
    rintro F ⟨x, hx, rfl⟩
    have h1 := hadm1 x hx
    have h3 := (ht9a x hx).1
    have h4 := hle4 x hx
    have hd_nn : 0 ≤ staticDTame (H.face x).ncard := by
      unfold staticDTame
      by_cases h3' : (H.face x).ncard = 3
      · simp only [h3', ↓reduceIte]; rfl
      · simp only [↓reduceIte, show (H.face x).ncard = 4 by omega]; norm_num
    exact le_trans hd_nn h1
  have hno_meet : ∀ P : ℕ → Prop, (∀ n, P n → 5 ≤ n) → ∀ x ∈ H.darts,
      StaticMeetingNodeSet H P x = ∅ := by
    intro P hP x _
    ext F; simp only [StaticMeetingNodeSet, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨y, hy, _, hPy, _⟩
    have := hle4 y hy; have := hP _ hPy; omega
  have hno_exc : ∀ x ∈ H.darts, StaticExceptMeetingNode H x = ∅ :=
    hno_meet _ (fun _ h => h)
  have hno_pent : ∀ x ∈ H.darts, StaticPentMeetingNode H x = ∅ :=
    hno_meet _ (fun _ h => by omega)
  have hno_hex : ∀ x ∈ H.darts, StaticHexMeetingNode H x = ∅ :=
    hno_meet _ (fun _ h => by omega)
  have hcard_face_eq_node : ∀ x ∈ H.darts,
      (StaticFaceMeetingNode H x).ncard = (H.node x).ncard := by
    intro x hx
    have hbij : Set.InjOn H.face (H.node x) := by
      intro y hy z hz hyz
      have hyD : y ∈ H.darts := H.node_subset_darts hx hy
      have hz_in_fy : z ∈ H.face y := hyz ▸ H.mem_face_self z
      have hz_in_ny : z ∈ H.node y := by
        have hny : H.node y = H.node x := orbitMap_eq_of_mem H.nodeMap_permutes hy
        rwa [hny]
      have hinter : z ∈ H.node y ∩ H.face y := ⟨hz_in_ny, hz_in_fy⟩
      rw [hsimp y hyD] at hinter
      exact (Set.mem_singleton_iff.mp hinter).symm
    have himg : StaticFaceMeetingNode H x = H.face '' H.node x := by
      ext F; simp only [StaticFaceMeetingNode, StaticMeetingNodeSet, Set.mem_ofPred_eq,
        Set.mem_image]
      constructor
      · rintro ⟨y, _, rfl, _, hyn⟩; exact ⟨y, hyn, rfl⟩
      · rintro ⟨y, hyn, rfl⟩; exact ⟨y, H.node_subset_darts hx hyn, rfl, trivial, hyn⟩
    rw [himg, hbij.ncard_image]
  have hcard_sum_tq : ∀ x ∈ H.darts,
      (StaticTriMeetingNode H x).ncard + (StaticQuadMeetingNode H x).ncard =
        (StaticFaceMeetingNode H x).ncard := by
    intro x hx
    have hdisj : Disjoint (StaticTriMeetingNode H x) (StaticQuadMeetingNode H x) := by
      rw [Set.disjoint_left]
      rintro F ⟨y, _, rfl, h3, _⟩ ⟨z, _, heq, h4, _⟩; rw [heq] at h3; omega
    have hunion : StaticTriMeetingNode H x ∪ StaticQuadMeetingNode H x = StaticFaceMeetingNode H x
      := by
      ext F; constructor
      · rintro (⟨y, hy, rfl, _, hyn⟩ | ⟨y, hy, rfl, _, hyn⟩) <;> exact ⟨y, hy, rfl, trivial, hyn⟩
      · rintro ⟨y, hy, rfl, _, hyn⟩
        have h3 := (ht9a y hy).1; have h4 := hle4 y hy
        by_cases h : (H.face y).ncard = 3
        · left; exact ⟨y, hy, rfl, h, hyn⟩
        · right; exact ⟨y, hy, rfl, by omega, hyn⟩
    rw [← hunion, Set.ncard_union_eq hdisj (staticMeetingNodeSet_finite H _ x)
      (staticMeetingNodeSet_finite H _ x)]
  -- Core Adm2 integer bound for all `x ∈ H.darts`!
  have hadm2_nat : ∀ x ∈ H.darts,
      squanderVertex (StaticTriMeetingNode H x).ncard (StaticQuadMeetingNode H x).ncard ≤
        staticNsum (StaticFaceMeetingNode H x) wH := by
    intro x hx
    have he0 : (StaticExceptMeetingNode H x).ncard = 0 := by rw [hno_exc x hx, Set.ncard_empty]
    have hreal := hadm2 x hx he0
    have hfin := staticMeetingNodeSet_finite H (fun _ => True) x
    set p := (StaticTriMeetingNode H x).ncard
    set q := (StaticQuadMeetingNode H x).ncard
    have hpq_eq : p + q = hfin.toFinset.card := by
      rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
      exact hcard_sum_tq x hx
    have hdeg3 : 3 ≤ p + q := by
      rw [hcard_sum_tq x hx, hcard_face_eq_node x hx]; exact ht11a x hx
    have hdeg7 : p + q ≤ 7 := by
      rw [hcard_sum_tq x hx, hcard_face_eq_node x hx]; exact ht11b x hx
    have hne : hfin.toFinset.Nonempty := Finset.card_pos.mp (by omega)
    -- Also note `staticSetSum (StaticFaceMeetingNode H x) w < staticTgt`!
    have hsub_lt : staticSetSum (StaticFaceMeetingNode H x) w < staticTgt := by
      unfold StaticFaceMeetingNode
      simp only [staticSetSum, hfin, H.faceSet_finite, ↓reduceDIte] at htot ⊢
      have hsub_fs : hfin.toFinset ⊆ H.faceSet_finite.toFinset := by
        intro F hF
        rw [Set.Finite.mem_toFinset] at hF ⊢
        exact staticMeetingNodeSet_subset_faceSet H _ x hF
      have hle_sum : ∑ F ∈ hfin.toFinset, w F ≤ ∑ F ∈ H.faceSet_finite.toFinset, w F :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub_fs fun F hF _ =>
          hw_nn F (H.faceSet_finite.mem_toFinset.mp hF)
      linarith
    have hbt_lt : staticBTame p q < staticTgt := lt_of_le_of_lt hreal hsub_lt
    unfold StaticFaceMeetingNode at hreal ⊢
    simp only [staticNsum, hfin, ↓reduceDIte]
    simp only [staticSetSum, hfin, ↓reduceDIte] at hreal
    -- Check all 15 valid `(p, q)` entries (all others have `staticBTame p q = staticTgt`,
    -- contradicting `hbt_lt`)!
    have hcase : (squanderVertex p q : ℝ) + (hfin.toFinset.card : ℝ) < 10000 * staticBTame p q + 1
      := by
      have hcard_eq : (hfin.toFinset.card : ℝ) = (p : ℝ) + (q : ℝ) := by exact_mod_cast hpq_eq.symm
      rw [hcard_eq]
      -- Enumerate `(p, q)` with `p ≤ 7` and `q ≤ 7` (`p + q ≤ 7`)!
      have hp7 : p ≤ 7 := by omega
      have hq7 : q ≤ 7 := by omega
      interval_cases p <;> interval_cases q <;> try omega
      all_goals
        first
        | (norm_num [squanderVertex, staticBTame]; done)
        | norm_num [staticBTame, staticTgt] at hbt_lt
    exact floor_sum_ge_of_real hne hreal hcase
  have hexc_absurd : ∀ {x p q r B}, x ∈ H.darts → staticTypeOfNode H x = (p, q, r) → r ≠ 0 → B := by
    intro x p q r _ hx htype hne
    have h0 : (StaticExceptMeetingNode H x).ncard = 0 := by rw [hno_exc x hx, Set.ncard_empty]
    have h1 := congrArg (fun t : ℕ × ℕ × ℕ => t.2.2) htype
    dsimp only [staticTypeOfNode] at h1; omega
  refine ⟨wH, ?_, ?_, fun x hx hty => hexc_absurd hx hty (by omega),
    fun x hx hty => hexc_absurd hx hty (by omega),
    fun x hx hty => hexc_absurd hx hty (by omega),
    fun x hx hty => hexc_absurd hx hty (by omega),
    fun x hx hty => hexc_absurd hx hty (by omega),
    fun x hx hty => hexc_absurd hx hty (by omega), ?_, ?_⟩
  · -- Adm1
    intro x hx
    have h1 := hadm1 x hx
    have h3 := (ht9a x hx).1; have h4 := hle4 x hx
    have hcases : (H.face x).ncard = 3 ∨ (H.face x).ncard = 4 := by omega
    rcases hcases with h | h <;> rw [h] at h1 ⊢
    · simp [squanderFace]
    · simp only [squanderFace, staticDTame] at h1 ⊢
      have hge : (2058 : ℝ) ≤ 10000 * w (H.face x) := by norm_num at h1; linarith
      exact Nat.le_floor hge
  · -- Adm2
    intro x hx _; exact hadm2_nat x hx
  · -- S7 Tot (reduces to Adm2 since `r5 = r6 = 0`!)
    intro x hx
    have hr5 : (StaticPentMeetingNode H x).ncard = 0 := by rw [hno_pent x hx, Set.ncard_empty]
    have hr6 : (StaticHexMeetingNode H x).ncard = 0 := by rw [hno_hex x hx, Set.ncard_empty]
    rw [hr5, hr6]
    simp only [squanderVertexS7, Nat.add_zero]
    exact hadm2_nat x hx
  · -- Total weight `< 15410`
    simp only [staticNsum, H.faceSet_finite, ↓reduceDIte]
    simp only [staticSetSum, H.faceSet_finite, ↓reduceDIte] at htot
    have hle : ((∑ F ∈ H.faceSet_finite.toFinset, Nat.floor (10000 * w F) : ℕ) : ℝ) ≤
        ∑ F ∈ H.faceSet_finite.toFinset, (10000 * w F) := by
      rw [Nat.cast_sum]
      exact Finset.sum_le_sum fun F hF =>
        Nat.floor_le (mul_nonneg (by norm_num) (hw_nn F (H.faceSet_finite.mem_toFinset.mp hF)))
    rw [← Finset.mul_sum] at hle
    have hlt_real : ((∑ F ∈ H.faceSet_finite.toFinset, Nat.floor (10000 * w F) : ℕ) : ℝ) < (15410 :
      ℝ) := by
      unfold staticTgt at htot; linarith
    exact_mod_cast hlt_real

/-! ## §5 Direct `HL L hL` ↔ `fgraph ℕ` Transport (`tameTightS7_fgraph_of_hypermap_s7`) -/

private theorem goodList_nodup {L : fgraph ℕ} (hL : GoodList L) : L.Nodup := by
  have hnd := List.nodup_flatten.mp hL.1
  rw [List.nodup_iff_injective_getElem]
  intro ⟨i, hi⟩ ⟨j, hj⟩ hij
  by_contra hne
  have hne_val : i ≠ j := fun h => hne (Fin.ext h)
  have hpw := List.pairwise_iff_getElem.mp hnd.2
  have hi' : i < (L.map listPairs).length := by simpa only [List.length_map] using hi
  have hj' : j < (L.map listPairs).length := by simpa only [List.length_map] using hj
  have hdisj : ∀ x ∈ (L.map listPairs)[i]'hi', x ∉ (L.map listPairs)[j]'hj' := by
    rcases Nat.lt_or_gt_of_ne hne_val with hlt | hgt
    · exact fun x hx1 hx2 => hpw i j hi' hj' hlt hx1 hx2
    · exact fun x hx1 hx2 => hpw j i hj' hi' hgt hx2 hx1
  have hfne : L[i]'hi ≠ [] := hL.2.1 _ (List.getElem_mem hi)
  have hlp_ne : listPairs (L[i]'hi) ≠ [] :=
    List.length_pos_iff_ne_nil.mp (by
      rw [listPairs_length]
      exact List.length_pos_iff_ne_nil.mpr hfne)
  obtain ⟨d, hd⟩ := List.exists_mem_of_ne_nil _ hlp_ne
  exact hdisj d (by simpa using hd) (by simpa [hij] using hd)

private theorem mem_vertsF_iff {L : fgraph ℕ} {v : ℕ} :
    v ∈ vertsF L ↔ ∃ f ∈ L, v ∈ f := by
  simp [vertsF, List.mem_eraseDups, List.mem_flatten]

private theorem listPairs_fst_mem {f : List ℕ} {v : ℕ} (hv : v ∈ f) :
    ∃ d ∈ listPairs f, d.1 = v := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hv
  have hlp := listPairs_getElem hi
  refine ⟨(f[i]'hi, f[(i + 1) % f.length]'(Nat.mod_lt _ (by omega))), ?_, rfl⟩
  rw [← hlp]; exact List.getElem_mem _

private theorem mem_of_mem_listPairs_fst {f : List ℕ} {d : ℕ × ℕ} (hd : d ∈ listPairs f) :
    d.1 ∈ f := by
  obtain ⟨i, hi, heq⟩ := List.mem_iff_getElem.mp hd
  have hiF : i < f.length := by rw [← listPairs_length]; exact hi
  have hfst := congrArg Prod.fst (heq.symm.trans (listPairs_getElem hiF))
  dsimp only at hfst
  rw [hfst]
  exact List.getElem_mem hiF

private theorem listPairs_set_inj {L : fgraph ℕ} (hL : GoodList L) :
    Set.InjOn (fun f : List ℕ => ({d : ℕ × ℕ | d ∈ listPairs f} : Set (ℕ × ℕ))) {f | f ∈ L} := by
  intro f₁ hf₁ f₂ hf₂ heq
  have hne : f₁ ≠ [] := hL.2.1 f₁ hf₁
  have hlp_ne : listPairs f₁ ≠ [] :=
    List.length_pos_iff_ne_nil.mp (by
      rw [listPairs_length]
      exact List.length_pos_iff_ne_nil.mpr hne)
  obtain ⟨d, hd1⟩ := List.exists_mem_of_ne_nil _ hlp_ne
  have hd2 : d ∈ listPairs f₂ := by
    dsimp only at heq
    have : d ∈ ({x : ℕ × ℕ | x ∈ listPairs f₂} : Set (ℕ × ℕ)) := heq ▸ hd1
    exact this
  have hpl : listPairs f₁ = listPairs f₂ :=
    flatten_nodup_inj hL.1 (List.mem_map.mpr ⟨f₁, hf₁, rfl⟩) (List.mem_map.mpr ⟨f₂, hf₂, rfl⟩) hd1
      hd2
  rw [← listPairs_map_fst f₁, ← listPairs_map_fst f₂, hpl]

private theorem list_sum_eq_staticNsum {α : Type*} {l : List α} (hnd : l.Nodup) (g : α → ℕ) :
    (l.map g).sum = staticNsum {x | x ∈ l} g := by
  classical
  have hfin : ({x | x ∈ l} : Set α).Finite := Set.Finite.ofFinset l.toFinset (fun _ =>
    List.mem_toFinset)
  simp only [staticNsum, hfin, ↓reduceDIte]
  have htf : hfin.toFinset = l.toFinset := by ext x; simp
  rw [htf, List.sum_toFinset _ hnd]

private theorem tameBridgeTransport {α : Type*} [DecidableEq α]
    {H : Hypermap α} (htp : StaticTamePlanarHypermap H)
    {wH : Set α → ℕ}
    {L : fgraph ℕ} {hL : GoodList L} (hUniq : AllUniq L) (hGN : GoodListNodesStatic L hL)
    {f : α → ℕ × ℕ} (hbij : Set.BijOn f H.darts (HL L hL).darts)
    (hcomm : ∀ x ∈ H.darts,
      (HL L hL).edgeMap (f x) = f (H.edgeMap x) ∧
      (HL L hL).nodeMap (f x) = f (H.nodeMap x) ∧
      (HL L hL).faceMap (f x) = f (H.faceMap x)) :
    let wG : Set (ℕ × ℕ) → ℕ := fun F => wH {x : α | x ∈ H.darts ∧ f x ∈ F}
    let wL : List ℕ → ℕ := fun face => wG {d : ℕ × ℕ | d ∈ listPairs face}
    (∀ x ∈ H.darts, ∀ (P : ℕ → Prop),
      staticNsum (StaticMeetingNodeSet (HL L hL) P (f x)) wG =
        staticNsum (StaticMeetingNodeSet H P x) wH) ∧
    (staticNsum (HL L hL).faceSet wG = staticNsum H.faceSet wH) ∧
    (∀ {v : ℕ} {dv : ℕ × ℕ}, dv ∈ listOfDarts L → dv.1 = v →
      ∀ (P : ℕ → Prop) [DecidablePred P],
      (((facesAtF L v).filter fun l => decide (P l.length)).map wL).sum =
        staticNsum (StaticMeetingNodeSet (HL L hL) P dv) wG) ∧
    (∀ v ∈ vertsF L, ∃ x ∈ H.darts, f x ∈ listOfDarts L ∧ (f x).1 = v) ∧
    (∀ {v x}, x ∈ H.darts → f x ∈ listOfDarts L → (f x).1 = v →
      triF L v = (StaticTriMeetingNode H x).ncard) ∧
    (∀ {v x}, x ∈ H.darts → f x ∈ listOfDarts L → (f x).1 = v →
      quadF L v = (StaticQuadMeetingNode H x).ncard) ∧
    (∀ {v x}, x ∈ H.darts → f x ∈ listOfDarts L → (f x).1 = v →
      pentF L v = (StaticPentMeetingNode H x).ncard) ∧
    (∀ {v x}, x ∈ H.darts → f x ∈ listOfDarts L → (f x).1 = v →
      hexF L v = (StaticHexMeetingNode H x).ncard) ∧
    (∀ {v x}, x ∈ H.darts → f x ∈ listOfDarts L → (f x).1 = v →
      exceptF L v = (StaticExceptMeetingNode H x).ncard) ∧
    (∀ {v x}, x ∈ H.darts → f x ∈ listOfDarts L → (f x).1 = v →
      vertextypeF L v = staticTypeOfNode H x) ∧
    (∀ {v x}, x ∈ H.darts → f x ∈ listOfDarts L → (f x).1 = v →
      degF L v = (H.node x).ncard) := by
  intro wG wL
  have hn : ∀ x ∈ H.darts, (HL L hL).nodeMap (f x) = f (H.nodeMap x) := fun x hx => (hcomm x hx).2.1
  have hf : ∀ x ∈ H.darts, (HL L hL).faceMap (f x) = f (H.faceMap x) := fun x hx => (hcomm x hx).2.2
  -- Transport `wH` to `wG : Set (ℕ × ℕ) → ℕ` and `wL : List ℕ → ℕ`!
  -- Helper: `staticNsum` of `wG` on `StaticMeetingNodeSet (HL L hL) P (f x)` equals `staticNsum` of
  -- `wH` on `H`!
  have hmeet_card : ∀ x ∈ H.darts, ∀ (P : ℕ → Prop),
      (StaticMeetingNodeSet (HL L hL) P (f x)).ncard = (StaticMeetingNodeSet H P x).ncard := by
    intro x hx P
    rw [iso_meetingNodeSet_image hbij hcomm hx P]
    exact (image_injOn_of_bij hbij fun F hF => by
      obtain ⟨y, hy, rfl, _, _⟩ := hF; exact H.face_subset_darts hy).ncard_image
  have hmeet_sum : ∀ x ∈ H.darts, ∀ (P : ℕ → Prop),
      staticNsum (StaticMeetingNodeSet (HL L hL) P (f x)) wG =
        staticNsum (StaticMeetingNodeSet H P x) wH := by
    intro x hx P
    rw [iso_meetingNodeSet_image hbij hcomm hx P]
    have hfin := staticMeetingNodeSet_finite H P x
    have hinj : Set.InjOn (fun F : Set α => f '' F) (StaticMeetingNodeSet H P x) :=
      image_injOn_of_bij hbij fun F hF => by
        obtain ⟨y, hy, rfl, _, _⟩ := hF; exact H.face_subset_darts hy
    rw [staticNsum_image hfin hinj wG]
    simp only [staticNsum, hfin, ↓reduceDIte]
    refine Finset.sum_congr rfl fun F hF => ?_
    obtain ⟨y, hy, rfl, _, _⟩ := hfin.mem_toFinset.mp hF
    exact natWeightPreimage_apply hbij (H.face_subset_darts hy) wH
  have hfaceSet_sum : staticNsum (HL L hL).faceSet wG = staticNsum H.faceSet wH := by
    rw [iso_faceSet_image' hbij hf]
    have hfin := H.faceSet_finite
    have hinj : Set.InjOn (fun F : Set α => f '' F) H.faceSet :=
      image_injOn_of_bij hbij fun F hF => by
        obtain ⟨y, hy, rfl⟩ := hF; exact H.face_subset_darts hy
    rw [staticNsum_image hfin hinj wG]
    simp only [staticNsum, hfin, ↓reduceDIte]
    refine Finset.sum_congr rfl fun F hF => ?_
    obtain ⟨y, hy, rfl⟩ := hfin.mem_toFinset.mp hF
    exact natWeightPreimage_apply hbij (H.face_subset_darts hy) wH
  -- Helper: `StaticMeetingNodeSet (HL L hL) P d_v` equals `(fun l => {d | d ∈ listPairs l}) '' {l |
  -- l ∈ (facesAtF L v).filter (fun l => decide (P l.length))}`!
  have hmeet_list_img : ∀ {v : ℕ} {dv : ℕ × ℕ}, dv ∈ listOfDarts L → dv.1 = v →
      ∀ (P : ℕ → Prop) [DecidablePred P],
      StaticMeetingNodeSet (HL L hL) P dv =
        (fun l : List ℕ => {d : ℕ × ℕ | d ∈ listPairs l}) ''
          {l : List ℕ | l ∈ (facesAtF L v).filter fun l => decide (P l.length)} := by
    intro v dv hdvL hdv1 P _
    ext F; constructor
    · rintro ⟨y, hyD, rfl, hPy, hyn⟩
      have hyL : y ∈ listOfDarts L := (mem_darts_HL_iff hL).mp hyD
      have hy1 : y.1 = v := (node_fst_eq hL hGN hdvL hyn).trans hdv1
      obtain ⟨l, hlL, hylp⟩ := rxMemListDarts.mp hyL
      have hfl : (HL L hL).face y = {d : ℕ × ℕ | d ∈ listPairs l} :=
        face_HL_eq_listPairs hL hlL (hUniq l hlL) hylp
      have hlen : ((HL L hL).face y).ncard = l.length := by
        rw [hfl]; exact listPairs_set_ncard hL hlL
      refine ⟨l, ?_, hfl.symm⟩
      simp only [Set.mem_ofPred_eq, List.mem_filter, facesAtF, List.contains_eq_mem,
        decide_eq_true_eq]
      exact ⟨⟨hlL, hy1 ▸ mem_of_mem_listPairs_fst hylp⟩, hlen ▸ hPy⟩
    · rintro ⟨l, hl, rfl⟩
      simp only [Set.mem_ofPred_eq, List.mem_filter, facesAtF, List.contains_eq_mem,
        decide_eq_true_eq] at hl
      obtain ⟨⟨hlL, hvl⟩, hPl⟩ := hl
      obtain ⟨y, hylp, hy1⟩ := listPairs_fst_mem hvl
      have hyL : y ∈ listOfDarts L := rxMemListDarts.mpr ⟨l, hlL, hylp⟩
      have hfl : (HL L hL).face y = {d : ℕ × ℕ | d ∈ listPairs l} :=
        face_HL_eq_listPairs hL hlL (hUniq l hlL) hylp
      have hyn : y ∈ (HL L hL).node dv := by
        rw [node_HL_eq_fiber hL hGN hdvL]; exact ⟨hyL, hy1.trans hdv1.symm⟩
      refine ⟨y, (mem_darts_HL_iff hL).mpr hyL, hfl.symm, ?_, hyn⟩
      rw [hfl, listPairs_set_ncard hL hlL]; exact hPl
  have hmeet_list_card : ∀ {v : ℕ} {dv : ℕ × ℕ}, dv ∈ listOfDarts L → dv.1 = v →
      ∀ (P : ℕ → Prop) [DecidablePred P],
      ((facesAtF L v).filter fun l => decide (P l.length)).length =
        (StaticMeetingNodeSet (HL L hL) P dv).ncard := by
    intro v dv hdvL hdv1 P _
    rw [hmeet_list_img hdvL hdv1 P]
    have hsub : {l : List ℕ | l ∈ (facesAtF L v).filter fun l => decide (P l.length)} ⊆ {l | l ∈ L}
      := by
      intro l hl
      simp only [Set.mem_ofPred_eq, List.mem_filter, facesAtF] at hl; exact hl.1.1
    rw [((listPairs_set_inj hL).mono hsub).ncard_image]
    have hnd : ((facesAtF L v).filter fun l => decide (P l.length)).Nodup :=
      ((goodList_nodup hL).filter _).filter _
    have hcoe : {l : List ℕ | l ∈ (facesAtF L v).filter fun l => decide (P l.length)} =
        ↑((facesAtF L v).filter fun l => decide (P l.length)).toFinset := by ext l; simp
    rw [hcoe, Set.ncard_coe_finset, List.toFinset_card_of_nodup hnd]
  have hmeet_list_sum : ∀ {v : ℕ} {dv : ℕ × ℕ}, dv ∈ listOfDarts L → dv.1 = v →
      ∀ (P : ℕ → Prop) [DecidablePred P],
      (((facesAtF L v).filter fun l => decide (P l.length)).map wL).sum =
        staticNsum (StaticMeetingNodeSet (HL L hL) P dv) wG := by
    intro v dv hdvL hdv1 P _
    rw [hmeet_list_img hdvL hdv1 P]
    have hnd : ((facesAtF L v).filter fun l => decide (P l.length)).Nodup :=
      ((goodList_nodup hL).filter _).filter _
    have hfin : ({l : List ℕ | l ∈ (facesAtF L v).filter fun l => decide (P l.length)} : Set (List
      ℕ)).Finite :=
      Set.Finite.ofFinset _ (fun _ => List.mem_toFinset)
    have hsub : {l : List ℕ | l ∈ (facesAtF L v).filter fun l => decide (P l.length)} ⊆ {l | l ∈ L}
      := by
      intro l hl; simp only [Set.mem_ofPred_eq, List.mem_filter, facesAtF] at hl; exact hl.1.1
    rw [staticNsum_image hfin ((listPairs_set_inj hL).mono hsub) wG, list_sum_eq_staticNsum hnd wL]
    rfl
  -- Also note: `degF L v = (HL L hL).node dv |>.ncard` (via `Simple` on `HL L hL`)!
  have hG_simp : (HL L hL).Simple :=
    (iso_preserves_staticIsRestricted ⟨f, hbij, hcomm⟩ (staticTamePlanar_isRestricted htp)).simple
  have hdeg_eq_node : ∀ {v : ℕ} {dv : ℕ × ℕ}, dv ∈ listOfDarts L → dv.1 = v →
      degF L v = ((HL L hL).node dv).ncard := by
    intro v dv hdvL hdv1
    have h1 := hmeet_list_card hdvL hdv1 (fun _ => True)
    have hfilt : (facesAtF L v).filter (fun _ => decide True) = facesAtF L v := by simp
    rw [hfilt] at h1
    change (facesAtF L v).length = _
    rw [h1]
    have hdvD : dv ∈ (HL L hL).darts := (mem_darts_HL_iff hL).mpr hdvL
    have hinj : Set.InjOn (HL L hL).face ((HL L hL).node dv) := by
      intro y hy z hz hyz
      have hyD := (HL L hL).node_subset_darts hdvD hy
      have hny : (HL L hL).node y = (HL L hL).node dv := orbitMap_eq_of_mem (HL L
        hL).nodeMap_permutes hy
      have hinter : z ∈ (HL L hL).node y ∩ (HL L hL).face y := ⟨hny ▸ hz, hyz ▸ (HL L
        hL).mem_face_self z⟩
      rw [hG_simp y hyD] at hinter
      exact (Set.mem_singleton_iff.mp hinter).symm
    have himg : StaticMeetingNodeSet (HL L hL) (fun _ => True) dv = (HL L hL).face '' (HL L hL).node
      dv := by
      ext F; simp only [StaticMeetingNodeSet, Set.mem_ofPred_eq, Set.mem_image]
      constructor
      · rintro ⟨y, _, rfl, _, hyn⟩; exact ⟨y, hyn, rfl⟩
      · rintro ⟨y, hyn, rfl⟩; exact ⟨y, (HL L hL).node_subset_darts hdvD hyn, rfl, trivial, hyn⟩
    rw [himg, hinj.ncard_image]
  -- Helper: given `v ∈ vertsF L`, pull back to a dart `x ∈ H.darts` with `(f x).1 = v`!
  have hv_to_x : ∀ v ∈ vertsF L, ∃ x ∈ H.darts, f x ∈ listOfDarts L ∧ (f x).1 = v := by
    intro v hv
    obtain ⟨l, hlL, hvl⟩ := mem_vertsF_iff.mp hv
    obtain ⟨d, hdlp, hd1⟩ := listPairs_fst_mem hvl
    have hdL : d ∈ listOfDarts L := rxMemListDarts.mpr ⟨l, hlL, hdlp⟩
    obtain ⟨x, hx, hfx⟩ := hbij.2.2 ((mem_darts_HL_iff hL).mpr hdL)
    exact ⟨x, hx, hfx ▸ hdL, hfx ▸ hd1⟩
  -- Helper: match `triF`, `quadF`, `pentF`, `hexF`, `exceptF`, `degF`, `facesAtF` sums with `H`!
  have htri_eq : ∀ {v x}, x ∈ H.darts → f x ∈ listOfDarts L → (f x).1 = v →
      triF L v = (StaticTriMeetingNode H x).ncard := fun {v x} hx hfxL hfx1 => by
    have h1 := hmeet_list_card hfxL hfx1 (fun n => n = 3)
    have h2 := hmeet_card x hx (fun n => n = 3)
    unfold triF StaticTriMeetingNode
    rw [← h2, ← h1]; congr 2
  have hquad_eq : ∀ {v x}, x ∈ H.darts → f x ∈ listOfDarts L → (f x).1 = v →
      quadF L v = (StaticQuadMeetingNode H x).ncard := fun {v x} hx hfxL hfx1 => by
    have h1 := hmeet_list_card hfxL hfx1 (fun n => n = 4)
    have h2 := hmeet_card x hx (fun n => n = 4)
    unfold quadF StaticQuadMeetingNode
    rw [← h2, ← h1]; congr 2
  have hpent_eq : ∀ {v x}, x ∈ H.darts → f x ∈ listOfDarts L → (f x).1 = v →
      pentF L v = (StaticPentMeetingNode H x).ncard := fun {v x} hx hfxL hfx1 => by
    have h1 := hmeet_list_card hfxL hfx1 (fun n => n = 5)
    have h2 := hmeet_card x hx (fun n => n = 5)
    unfold pentF StaticPentMeetingNode
    rw [← h2, ← h1]; congr 2
  have hhex_eq : ∀ {v x}, x ∈ H.darts → f x ∈ listOfDarts L → (f x).1 = v →
      hexF L v = (StaticHexMeetingNode H x).ncard := fun {v x} hx hfxL hfx1 => by
    have h1 := hmeet_list_card hfxL hfx1 (fun n => n = 6)
    have h2 := hmeet_card x hx (fun n => n = 6)
    unfold hexF StaticHexMeetingNode
    rw [← h2, ← h1]; congr 2
  have hexcept_eq : ∀ {v x}, x ∈ H.darts → f x ∈ listOfDarts L → (f x).1 = v →
      exceptF L v = (StaticExceptMeetingNode H x).ncard := fun {v x} hx hfxL hfx1 => by
    have h1 := hmeet_list_card hfxL hfx1 (fun n => 5 ≤ n)
    have h2 := hmeet_card x hx (fun n => 5 ≤ n)
    unfold exceptF StaticExceptMeetingNode
    rw [← h2, ← h1]; congr 2
  have hvtype_eq : ∀ {v x}, x ∈ H.darts → f x ∈ listOfDarts L → (f x).1 = v →
      vertextypeF L v = staticTypeOfNode H x := fun {v x} hx hfxL hfx1 => by
    simp only [vertextypeF, staticTypeOfNode, htri_eq hx hfxL hfx1, hquad_eq hx hfxL hfx1,
      hexcept_eq hx hfxL hfx1]
  have hdeg_H : ∀ {v x}, x ∈ H.darts → f x ∈ listOfDarts L → (f x).1 = v →
      degF L v = (H.node x).ncard := fun {v x} hx hfxL hfx1 => by
    have hni : (HL L hL).node (f x) = f '' H.node x := iso_orbit_image H.nodeMap_permutes hn hx
    rw [hdeg_eq_node hfxL hfx1, hni, (hbij.2.1.mono (H.node_subset_darts hx)).ncard_image]
  exact ⟨hmeet_sum, hfaceSet_sum, hmeet_list_sum, hv_to_x, htri_eq, hquad_eq,
    hpent_eq, hhex_eq, hexcept_eq, hvtype_eq, hdeg_H⟩

private theorem transportFaceWeight {α : Type*} [DecidableEq α]
    {H : Hypermap α} {L : fgraph ℕ} {hL : GoodList L} {f : α → ℕ × ℕ}
    (hbij : Set.BijOn f H.darts (HL L hL).darts)
    (hf : ∀ x ∈ H.darts, (HL L hL).faceMap (f x) = f (H.faceMap x))
    {face : List ℕ} (hface : face ∈ L) (hUniq : face.Nodup)
    {x : α} (hx : x ∈ H.darts) (hfx : f x ∈ listPairs face) (wH : Set α → ℕ) :
    wH {y : α | y ∈ H.darts ∧ f y ∈ listPairs face} = wH (H.face x) := by
  change wH {y | y ∈ H.darts ∧ f y ∈ ({d | d ∈ listPairs face} : Set (ℕ × ℕ))} = wH (H.face x)
  have hface_eq := face_HL_eq_listPairs hL hface hUniq hfx
  have himage : (HL L hL).face (f x) = f '' H.face x :=
    iso_orbit_image H.faceMap_permutes hf hx
  rw [← hface_eq, himage]
  exact natWeightPreimage_apply hbij (H.face_subset_darts hx) wH

/-- **Stage M3.3 General `S7` Bridge (`tameTightS7_fgraph_of_hypermap_s7`)**:
Transports `StaticTamePlanarHypermap H` + `AdmissibleS7Hypermap H wH` along `H.Iso (HL L hL)`
directly to **`tameTightS7_fgraph L`** (ZERO `Graph`, ZERO `GoodGraphV4`, ZERO `PlaneGraphs`,
drop-in compatible with `TextCapstoneTight` / `admissibleS7_hypermap` for ALL families
`Tri`/`Quad`/`Pent`/`Hex`!). -/
theorem tameTightS7_fgraph_of_hypermap_s7_with_w {α : Type*} [DecidableEq α]
    {H : Hypermap α} (htp : StaticTamePlanarHypermap H)
    {wH : Set α → ℕ} (hadmS7 : AdmissibleS7Hypermap H wH)
    {L : fgraph ℕ} {hL : GoodList L} (hUniq : AllUniq L) (hGN : GoodListNodesStatic L hL)
    {f : α → ℕ × ℕ} (hbij : Set.BijOn f H.darts (HL L hL).darts)
    (hcomm : ∀ x ∈ H.darts,
      (HL L hL).edgeMap (f x) = f (H.edgeMap x) ∧
      (HL L hL).nodeMap (f x) = f (H.nodeMap x) ∧
      (HL L hL).faceMap (f x) = f (H.faceMap x)) :
    tame9aF L ∧ tame10F L ∧ tame11aF L ∧ tame11bF L ∧ tame12oF L ∧
      ∃ wL : List ℕ → ℕ, admissibleS7F wL L ∧ (L.map wL).sum < squanderTarget ∧
        (∀ face ∈ L, ∀ x ∈ H.darts, f x ∈ listPairs face → wL face = wH (H.face x)) := by
  have hn : ∀ x ∈ H.darts, (HL L hL).nodeMap (f x) = f (H.nodeMap x) := fun x hx => (hcomm x hx).2.1
  have hf : ∀ x ∈ H.darts, (HL L hL).faceMap (f x) = f (H.faceMap x) := fun x hx => (hcomm x hx).2.2
  let wG : Set (ℕ × ℕ) → ℕ := fun F => wH {x : α | x ∈ H.darts ∧ f x ∈ F}
  let wL : List ℕ → ℕ := fun face => wG {d : ℕ × ℕ | d ∈ listPairs face}
  obtain ⟨hmeet_sum, hfaceSet_sum, hmeet_list_sum, hv_to_x, htri_eq, hquad_eq,
    hpent_eq, hhex_eq, hexcept_eq, hvtype_eq, hdeg_H⟩ :=
    tameBridgeTransport htp (wH := wH) hUniq hGN hbij hcomm
  obtain ⟨_, _, _, _, _, _, ht9a, ht10, ht11a, ht11b, ht12o, _⟩ := htp
  obtain ⟨hA1, hA2, hA3, hAT1, hAT2, hAQ1, hAQ2, hAQ3, hATot, hATotal⟩ := hadmS7
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- `tame9aF L`
    intro face hface
    have hfne : face ≠ [] := hL.2.1 face hface
    have hlp_ne : listPairs face ≠ [] :=
      List.length_pos_iff_ne_nil.mp (by
        rw [listPairs_length]
        exact List.length_pos_iff_ne_nil.mpr hfne)
    obtain ⟨d, hdlp⟩ := List.exists_mem_of_ne_nil _ hlp_ne
    have hdL : d ∈ listOfDarts L := rxMemListDarts.mpr ⟨face, hface, hdlp⟩
    obtain ⟨x, hx, hfx⟩ := hbij.2.2 ((mem_darts_HL_iff hL).mpr hdL)
    have hfc : (H.face x).ncard = face.length := by
      have h1 : (HL L hL).face (f x) = f '' H.face x := iso_orbit_image H.faceMap_permutes hf hx
      rw [← (hbij.2.1.mono (H.face_subset_darts hx)).ncard_image, ← h1, hfx,
        face_HL_eq_listPairs hL hface (hUniq face hface) hdlp, listPairs_set_ncard hL hface]
    rw [← hfc]; exact ht9a x hx
  · -- `tame10F L` (`13 ≤ (vertsF L).length ≤ 15`)
    have hv_card : (vertsF L).length = H.numberOfNodes := by
      have hG_nodes : (HL L hL).numberOfNodes = H.numberOfNodes := by
        unfold Hypermap.numberOfNodes
        rw [iso_nodeSet_image' hbij hn]
        exact (image_injOn_of_bij hbij fun N hN => by
          obtain ⟨y, hy, rfl⟩ := hN; exact H.node_subset_darts hy).ncard_image
      rw [← hG_nodes]
      unfold Hypermap.numberOfNodes
      let fib : ℕ → Set (ℕ × ℕ) := fun v => {d : ℕ × ℕ | d ∈ listOfDarts L ∧ d.1 = v}
      have himg : (HL L hL).nodeSet = fib '' {v | v ∈ vertsF L} := by
        ext N; constructor
        · rintro ⟨d, hdD, rfl⟩
          have hdL : d ∈ listOfDarts L := (mem_darts_HL_iff hL).mp hdD
          obtain ⟨l, hlL, hdlp⟩ := rxMemListDarts.mp hdL
          refine ⟨d.1, mem_vertsF_iff.mpr ⟨l, hlL, mem_of_mem_listPairs_fst hdlp⟩, ?_⟩
          exact (node_HL_eq_fiber hL hGN hdL).symm
        · rintro ⟨v, hv, rfl⟩
          obtain ⟨l, hlL, hvl⟩ := mem_vertsF_iff.mp hv
          obtain ⟨d, hdlp, hd1⟩ := listPairs_fst_mem hvl
          have hdL : d ∈ listOfDarts L := rxMemListDarts.mpr ⟨l, hlL, hdlp⟩
          refine ⟨d, (mem_darts_HL_iff hL).mpr hdL, ?_⟩
          change (HL L hL).node d = fib v
          rw [node_HL_eq_fiber hL hGN hdL, hd1]
      have hinj : Set.InjOn fib {v | v ∈ vertsF L} := by
        intro u hu v hv huv
        obtain ⟨l, hlL, hul⟩ := mem_vertsF_iff.mp hu
        obtain ⟨d, hdlp, hd1⟩ := listPairs_fst_mem hul
        have hd_in : d ∈ fib v := huv ▸ ⟨rxMemListDarts.mpr ⟨l, hlL, hdlp⟩, hd1⟩
        exact hd1.symm.trans hd_in.2
      rw [himg, hinj.ncard_image]
      have hcoe : {v | v ∈ vertsF L} = ↑(vertsF L).toFinset := by ext v; simp
      rw [hcoe, Set.ncard_coe_finset]
      exact (List.toFinset_card_of_nodup (vertsF_nodup L)).symm
    simp only [tame10F]; rw [hv_card]; rcases ht10 with h | h | h <;> omega
  · -- `tame11aF L`
    intro v hv; obtain ⟨x, hx, hfxL, hfx1⟩ := hv_to_x v hv
    rw [hdeg_H hx hfxL hfx1]; exact ht11a x hx
  · -- `tame11bF L`
    intro v hv; obtain ⟨x, hx, hfxL, hfx1⟩ := hv_to_x v hv
    rw [hdeg_H hx hfxL hfx1]; exact ht11b x hx
  · -- `tame12oF L`
    intro v hv hexc
    obtain ⟨x, hx, hfxL, hfx1⟩ := hv_to_x v hv
    -- `exceptF L v ≠ 0` implies there exists a face `l ∈ L` with `v ∈ l` and `5 ≤ l.length`,
    -- giving a dart `y ∈ H.node x` with `5 ≤ (H.face y).ncard`!
    have hpos : 0 < (StaticExceptMeetingNode H x).ncard := by
      rw [← hexcept_eq hx hfxL hfx1]; omega
    obtain ⟨F, ⟨y, hy, rfl, h5, hyn⟩⟩ := (Set.ncard_pos (staticMeetingNodeSet_finite H _ x)).mp hpos
    have hny_eq : H.node y = H.node x := orbitMap_eq_of_mem H.nodeMap_permutes hyn
    have hty_eq : staticTypeOfNode H y = staticTypeOfNode H x := by
      simp only [staticTypeOfNode, StaticTriMeetingNode, StaticQuadMeetingNode,
        StaticExceptMeetingNode,
        StaticMeetingNodeSet, hny_eq]
    rw [hdeg_H hx hfxL hfx1, hvtype_eq hx hfxL hfx1, ← hny_eq, ← hty_eq]
    exact ⟨(ht12o y hy).2 h5, fun h6 => (ht12o y hy).1 ⟨h5, h6⟩⟩
  · -- `tame13aS7F L` with witness `wL`!
    refine ⟨wL, ⟨?_, ?_, ?_, ⟨?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_⟩, ?_, ?_⟩
    · -- `admissible1F`
      intro face hface
      have hfne : face ≠ [] := hL.2.1 face hface
      have hlp_ne : listPairs face ≠ [] :=
        List.length_pos_iff_ne_nil.mp (by
          rw [listPairs_length]
          exact List.length_pos_iff_ne_nil.mpr hfne)
      obtain ⟨d, hdlp⟩ := List.exists_mem_of_ne_nil _ hlp_ne
      have hdL : d ∈ listOfDarts L := rxMemListDarts.mpr ⟨face, hface, hdlp⟩
      obtain ⟨x, hx, hfx⟩ := hbij.2.2 ((mem_darts_HL_iff hL).mpr hdL)
      have hfl : (HL L hL).face (f x) = {e | e ∈ listPairs face} := by
        rw [hfx]; exact face_HL_eq_listPairs hL hface (hUniq face hface) hdlp
      have hfc : (H.face x).ncard = face.length := by
        have hfi : (HL L hL).face (f x) = f '' H.face x := iso_orbit_image H.faceMap_permutes hf hx
        rw [← (hbij.2.1.mono (H.face_subset_darts hx)).ncard_image, ← hfi, hfl, listPairs_set_ncard
          hL hface]
      have hw_eq : wL face = wH (H.face x) :=
        transportFaceWeight hbij hf hface (hUniq face hface) hx (hfx ▸ hdlp) wH
      rw [← hfc, hw_eq]; exact hA1 x hx
    · -- `admissible2F`
      intro v hv he0
      obtain ⟨x, hx, hfxL, hfx1⟩ := hv_to_x v hv
      rw [hexcept_eq hx hfxL hfx1] at he0
      rw [htri_eq hx hfxL hfx1, hquad_eq hx hfxL hfx1]
      have hs := hmeet_list_sum hfxL hfx1 (fun _ => True)
      simp only [decide_true, List.filter_true] at hs
      rw [hs, hmeet_sum x hx]; exact hA2 x hx he0
    · -- `admissible3F`
      intro v hv hty
      obtain ⟨x, hx, hfxL, hfx1⟩ := hv_to_x v hv
      rw [hvtype_eq hx hfxL hfx1] at hty
      have hs := hmeet_list_sum hfxL hfx1 (fun n => n = 3)
      have hfilt : (facesAtF L v).filter (fun l => Nat.beq l.length 3) =
          (facesAtF L v).filter (fun l => decide (l.length = 3)) := by
        congr 1
      rw [hfilt, hs, hmeet_sum x hx]; exact hA3 x hx hty
    · -- `admissibleTriS7F` (2,0,1)
      intro v hv hty
      obtain ⟨x, hx, hfxL, hfx1⟩ := hv_to_x v hv
      rw [hvtype_eq hx hfxL hfx1] at hty
      have hs := hmeet_list_sum hfxL hfx1 (fun n => n = 3)
      have hfilt : (facesAtF L v).filter (fun l => Nat.beq l.length 3) =
          (facesAtF L v).filter (fun l => decide (l.length = 3)) := by
        congr 1
      rw [hfilt, hs, hmeet_sum x hx]; exact hAT1 x hx hty
    · -- `admissibleTriS7F` (4,0,1)
      intro v hv hty
      obtain ⟨x, hx, hfxL, hfx1⟩ := hv_to_x v hv
      rw [hvtype_eq hx hfxL hfx1] at hty
      have hs := hmeet_list_sum hfxL hfx1 (fun n => n = 3)
      have hfilt : (facesAtF L v).filter (fun l => Nat.beq l.length 3) =
          (facesAtF L v).filter (fun l => decide (l.length = 3)) := by
        congr 1
      rw [hfilt, hs, hmeet_sum x hx]; exact hAT2 x hx hty
    · -- `admissibleTQS7F` (3,1,1)
      intro v hv hty
      obtain ⟨x, hx, hfxL, hfx1⟩ := hv_to_x v hv
      rw [hvtype_eq hx hfxL hfx1] at hty
      have hs := hmeet_list_sum hfxL hfx1 (fun n => n ≤ 4)
      have hfilt : (facesAtF L v).filter (fun l => Nat.ble l.length 4) =
          (facesAtF L v).filter (fun l => decide (l.length ≤ 4)) := by
        congr 1
      rw [hfilt, hs, hmeet_sum x hx]; exact hAQ1 x hx hty
    · -- `admissibleTQS7F` (2,2,1)
      intro v hv hty
      obtain ⟨x, hx, hfxL, hfx1⟩ := hv_to_x v hv
      rw [hvtype_eq hx hfxL hfx1] at hty
      have hs := hmeet_list_sum hfxL hfx1 (fun n => n ≤ 4)
      have hfilt : (facesAtF L v).filter (fun l => Nat.ble l.length 4) =
          (facesAtF L v).filter (fun l => decide (l.length ≤ 4)) := by
        congr 1
      rw [hfilt, hs, hmeet_sum x hx]; exact hAQ2 x hx hty
    · -- `admissibleTQS7F` (2,1,2)
      intro v hv hty
      obtain ⟨x, hx, hfxL, hfx1⟩ := hv_to_x v hv
      rw [hvtype_eq hx hfxL hfx1] at hty
      have hs := hmeet_list_sum hfxL hfx1 (fun n => n ≤ 4)
      have hfilt : (facesAtF L v).filter (fun l => Nat.ble l.length 4) =
          (facesAtF L v).filter (fun l => decide (l.length ≤ 4)) := by
        congr 1
      rw [hfilt, hs, hmeet_sum x hx]; exact hAQ3 x hx hty
    · -- `admissibleTotS7F`
      intro v hv
      obtain ⟨x, hx, hfxL, hfx1⟩ := hv_to_x v hv
      rw [htri_eq hx hfxL hfx1, hquad_eq hx hfxL hfx1, hpent_eq hx hfxL hfx1, hhex_eq hx hfxL hfx1]
      have hs := hmeet_list_sum hfxL hfx1 (fun _ => True)
      simp only [decide_true, List.filter_true] at hs
      rw [hs, hmeet_sum x hx]; exact hATot x hx
    · -- Total weight `(L.map wL).sum < squanderTarget`
      have hL_faceSet : (HL L hL).faceSet = (fun l : List ℕ => {d : ℕ × ℕ | d ∈ listPairs l}) '' {l
        | l ∈ L} := by
        ext F; constructor
        · rintro ⟨d, hdD, rfl⟩
          obtain ⟨l, hlL, hdlp⟩ := rxMemListDarts.mp ((mem_darts_HL_iff hL).mp hdD)
          exact ⟨l, hlL, (face_HL_eq_listPairs hL hlL (hUniq l hlL) hdlp).symm⟩
        · rintro ⟨l, hlL, rfl⟩
          have hlp_ne : listPairs l ≠ [] :=
            List.length_pos_iff_ne_nil.mp (by
              rw [listPairs_length]
              exact List.length_pos_iff_ne_nil.mpr (hL.2.1 l hlL))
          obtain ⟨d, hdlp⟩ := List.exists_mem_of_ne_nil _ hlp_ne
          exact ⟨d, (mem_darts_HL_iff hL).mpr (rxMemListDarts.mpr ⟨l, hlL, hdlp⟩),
            face_HL_eq_listPairs hL hlL (hUniq l hlL) hdlp⟩
      have hfinL : ({l | l ∈ L} : Set (List ℕ)).Finite :=
        Set.Finite.ofFinset L.toFinset (fun _ => List.mem_toFinset)
      have hsum_eq : (L.map wL).sum = staticNsum H.faceSet wH := by
        rw [← hfaceSet_sum, hL_faceSet, staticNsum_image hfinL (listPairs_set_inj hL) wG,
          list_sum_eq_staticNsum (goodList_nodup hL) wL]
        rfl
      rw [hsum_eq]; exact hATotal
    · intro face hface x hx hfx
      exact transportFaceWeight hbij hf hface (hUniq face hface) hx hfx wH


theorem tameTightS7_fgraph_of_hypermap_s7 {α : Type*} [DecidableEq α]
    {H : Hypermap α} (htp : StaticTamePlanarHypermap H)
    {wH : Set α → ℕ} (hadmS7 : AdmissibleS7Hypermap H wH)
    {L : fgraph ℕ} {hL : GoodList L} (hUniq : AllUniq L) (hGN : GoodListNodesStatic L hL)
    (hiso : H.Iso (HL L hL)) :
    tameTightS7_fgraph L := by
  obtain ⟨f, hbij, hcomm⟩ := hiso
  obtain ⟨h9, h10, h11a, h11b, h12o, wL, hwA, hwLt, _⟩ :=
    tameTightS7_fgraph_of_hypermap_s7_with_w htp hadmS7 hUniq hGN hbij hcomm
  exact ⟨h9, h10, h11a, h11b, h12o, wL, hwA, hwLt⟩

/-- **Stage M3.3 Direct `maxFace ≤ 4` Bridge (`tameTightS7_fgraph_of_tamePlanar_le4`)**:
For `Tri` and `Quad` (`∀ x ∈ H.darts, (H.face x).ncard ≤ 4`), `StaticTamePlanarHypermap H`
directly implies `tameTightS7_fgraph L` with ZERO extra `S7` witness and ZERO banned imports! -/
theorem tameTightS7_fgraph_of_tamePlanar_le4 {α : Type*} [DecidableEq α]
    {H : Hypermap α} (htp : StaticTamePlanarHypermap H)
    (hle4 : ∀ x ∈ H.darts, (H.face x).ncard ≤ 4)
    {L : fgraph ℕ} {hL : GoodList L} (hUniq : AllUniq L) (hGN : GoodListNodesStatic L hL)
    (hiso : H.Iso (HL L hL)) :
    tameTightS7_fgraph L := by
  obtain ⟨wH, hadm⟩ := admissibleS7Hypermap_of_tamePlanar_le4 htp hle4
  exact tameTightS7_fgraph_of_hypermap_s7 htp hadm hUniq hGN hiso

/-- **Combined M3.1 + M3.3 Extraction (`tamePlanar_le4_to_staticFgraph`)**:
From ANY `StaticTamePlanarHypermap H` with `∀ x ∈ H.darts, (H.face x).ncard ≤ maxFace` (`maxFace ≤
4`),
extracts `L : fgraph ℕ` with `GoodList L`, `AllUniq L`, `GoodListNodesStatic L hL`,
`H.Iso (HL L hL)`, `StaticIsRestricted (HL L hL)`, `tameTightS7_fgraph L`, and `∀ F ∈ L, F.length ≤
maxFace`! -/
theorem tamePlanar_le4_to_staticFgraph {α : Type*} [DecidableEq α]
    {H : Hypermap α} (htp : StaticTamePlanarHypermap H)
    {maxFace : ℕ} (hmf4 : maxFace ≤ 4) (hmaxF_H : ∀ x ∈ H.darts, (H.face x).ncard ≤ maxFace) :
    ∃ (L : fgraph ℕ) (hL : GoodList L),
      AllUniq L ∧ GoodListNodesStatic L hL ∧
      H.Iso (HL L hL) ∧
      StaticIsRestricted (HL L hL) ∧
      tameTightS7_fgraph L ∧
      (∀ F ∈ L, F.length ≤ maxFace) := by
  have hres := staticTamePlanar_isRestricted htp
  obtain ⟨L, hL, hUniq, hGN, hiso, hresL⟩ := isRestricted_to_staticFgraph H hres
  have htameL := tameTightS7_fgraph_of_tamePlanar_le4 htp
    (fun x hx => le_trans (hmaxF_H x hx) hmf4) hUniq hGN hiso
  refine ⟨L, hL, hUniq, hGN, hiso, hresL, htameL, fun face hface => ?_⟩
  obtain ⟨f, hbij, hcomm⟩ := hiso
  have hlp_ne : listPairs face ≠ [] :=
    List.length_pos_iff_ne_nil.mp (by
      rw [listPairs_length]
      exact List.length_pos_iff_ne_nil.mpr (hL.2.1 face hface))
  obtain ⟨d, hdlp⟩ := List.exists_mem_of_ne_nil _ hlp_ne
  obtain ⟨x, hx, hfx⟩ := hbij.2.2 ((mem_darts_HL_iff hL).mpr (rxMemListDarts.mpr ⟨face, hface,
    hdlp⟩))
  have hfc : (H.face x).ncard = face.length := by
    have hfi : (HL L hL).face (f x) = f '' H.face x :=
      iso_orbit_image H.faceMap_permutes (fun a ha => (hcomm a ha).2.2) hx
    rw [← (hbij.2.1.mono (H.face_subset_darts hx)).ncard_image, ← hfi, hfx,
      face_HL_eq_listPairs hL hface (hUniq face hface) hdlp, listPairs_set_ncard hL hface]
  rw [← hfc]; exact hmaxF_H x hx

end Kepler.Text.Tame.Static
