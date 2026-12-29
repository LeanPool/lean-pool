/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AiryBridgeGraph
public import LeanPool.KPZDirectedLandscape.PathLaws.Convergence.CompactBoxPathGluing
public import Mathlib.Topology.LocallyFinite
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap

/-! Closed-cover gluing for the physical mesh in DOV Definition D:bridge-rep. -/

@[expose] public section

open Set Filter Topology
open PathLaws.LastPassage.AiryBridgeGraph

namespace PathLaws.LastPassage.AiryBridgeCellGluing

noncomputable section

variable {X ι : Type*} [MetricSpace X] [Finite ι] (S : ι → Set X)
variable (hc : ∀ i, IsClosed (S i)) (hu : ⋃ i, S i = univ)

/-- The finite closed-cover lift used in DOV Definition D:bridge-rep. -/
def closedGlue (f : {f : ∀ i, C(S i, ℝ) // PathLaws.Compatible S f}) : C(X, ℝ) :=
  ⟨Set.liftCover S (fun i => f.val i) f.property hu, by
    -- Closed pasting applies because a finite cover is locally finite.
    apply (locallyFinite_of_finite S).continuous hu hc
    intro i
    rw [continuousOn_iff_continuous_domRestrict]
    have he : (fun x : S i => Set.liftCover S (fun i => f.val i) f.property hu x) = f.val i := by
      funext x
      exact Set.liftCover_coe x
    change Continuous (fun x : S i => Set.liftCover S (fun i => f.val i) f.property hu x)
    rw [he]
    exact (f.val i).continuous⟩

/-- The DOV Definition D:bridge-rep closed-cover lift recovers each cell path. -/
theorem closedGlue_apply (f : {f : ∀ i, C(S i, ℝ) // PathLaws.Compatible S f})
    (i : ι) (x : S i) : closedGlue S hc hu f x = f.val i x := by
  -- The cover lift agrees with its prescribed value on every member.
  change Set.liftCover S (fun i => f.val i) f.property hu x = f.val i x
  exact Set.liftCover_coe x

/-- The DOV Definition D:bridge-rep closed-cover lift is measurable. -/
theorem measurable_closedGlue [SecondCountableTopology X] [LocallyCompactSpace X] :
    Measurable (closedGlue S hc hu) := by
  -- At each fixed point, choose a deterministic covering cell and evaluate there.
  apply ContinuousMap.measurable_iff_eval.mpr
  intro x
  have hx : x ∈ ⋃ i, S i := by rw [hu]; trivial
  obtain ⟨i, hi⟩ := mem_iUnion.mp hx
  have he : (fun f => closedGlue S hc hu f x) =
      (fun f : {f : ∀ i, C(S i, ℝ) // PathLaws.Compatible S f} => f.val i ⟨x, hi⟩) := by
    funext f
    exact closedGlue_apply S hc hu f i ⟨x, hi⟩
  rw [he]
  exact (ContinuousMap.measurable_eval (⟨x, hi⟩ : S i)).comp
    ((measurable_pi_apply i).comp measurable_subtypeVal)

/-- Consecutive intervals cover an initial segment of an ordered mesh
(DOV Definition D:bridge-rep). -/
theorem exists_mesh_interval (a : ℕ → ℝ) (n : ℕ)
    (x : ℝ) (hx0 : a 0 ≤ x) (hxn : x ≤ a n) (hn : 0 < n) :
    ∃ r : Fin n, a r.val ≤ x ∧ x ≤ a (r.val + 1) := by
  -- Choose the greatest cell start at or before the observation time.
  classical
  let P : ℕ → Prop := fun k => a k ≤ x
  let r := Nat.findGreatest P (n - 1)
  have hr : r ≤ n - 1 := Nat.findGreatest_le _
  have hstart : a r ≤ x := Nat.findGreatest_spec (P := P) (n := n - 1) (Nat.zero_le _) hx0
  refine ⟨⟨r, by omega⟩, hstart, ?_⟩
  by_cases hlast : r + 1 = n
  · simpa [hlast] using hxn
  · have hbound : r + 1 ≤ n - 1 := by omega
    have hnext : ¬ P (r + 1) := Nat.findGreatest_is_greatest (by omega) hbound
    exact le_of_lt (lt_of_not_ge hnext)

/-- The closed physical cell of DOV Definition D:bridge-rep. -/
def cell (t : ℝ) (ℓ : ℕ) (r : Fin ℓ) : Set (Icc (0 : ℝ) t) :=
  {x | meshTime t ℓ ⟨r.val, by omega⟩ ≤ x.val ∧
    x.val ≤ meshTime t ℓ ⟨r.val + 1, by omega⟩}

/-- Each physical cell is closed in the interval of DOV Definition D:bridge-rep. -/
theorem isClosed_cell (t : ℝ) (ℓ : ℕ) (r : Fin ℓ) : IsClosed (cell t ℓ r) := by
  -- Both endpoint inequalities define closed sets.
  exact (isClosed_le continuous_const continuous_subtypeVal).inter
    (isClosed_le continuous_subtypeVal continuous_const)

/-- The cells in DOV Definition D:bridge-rep cover the whole physical interval. -/
theorem cell_cover (t : ℝ) (ℓ : ℕ) (hℓ : 0 < ℓ) :
    ⋃ r, cell t ℓ r = univ := by
  -- Consecutive cells cover every point, including the terminal node.
  apply eq_univ_of_forall
  intro x
  have hℓr : (ℓ : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hℓ)
  let a : ℕ → ℝ := fun k => (k : ℝ) * t / ℓ
  have h0 : a 0 ≤ x.val := by simpa [a] using x.property.1
  have hn : x.val ≤ a ℓ := by simpa [a, hℓr] using x.property.2
  obtain ⟨r, hr, hr'⟩ := exists_mesh_interval a ℓ x.val h0 hn hℓ
  exact mem_iUnion.mpr ⟨r, by simpa [cell, meshTime, a] using And.intro hr hr'⟩

/-- Ordered cells of the positive DOV mesh can overlap only at a shared node
(DOV Definition D:bridge-rep). -/
theorem cell_overlap (t : ℝ) (ht : 0 < t) (ℓ : ℕ) (hℓ : 0 < ℓ)
    (r s : Fin ℓ) (hrs : r.val < s.val) (x : Icc (0 : ℝ) t)
    (hr : x ∈ cell t ℓ r) (hs : x ∈ cell t ℓ s) :
    s.val = r.val + 1 ∧
      x.val = meshTime t ℓ ⟨s.val, by omega⟩ := by
  -- Strict increase rules out an intervening mesh node.
  have hd : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
  have hgap : r.val + 1 ≤ s.val := by omega
  have hle : meshTime t ℓ ⟨r.val + 1, by omega⟩ ≤
      meshTime t ℓ ⟨s.val, by omega⟩ := by
    unfold meshTime
    apply (div_le_div_iff_of_pos_right hd).2
    have hc : ((r.val + 1 : ℕ) : ℝ) ≤ (s.val : ℝ) := by exact_mod_cast hgap
    exact mul_le_mul_of_nonneg_right hc (le_of_lt ht)
  have heq : x.val = meshTime t ℓ ⟨s.val, by omega⟩ := by
    have hrr := hr.2
    have hss := hs.1
    linarith
  have hnot : ¬ r.val + 1 < s.val := by
    intro hlt
    have hm : meshTime t ℓ ⟨r.val + 1, by omega⟩ <
        meshTime t ℓ ⟨s.val, by omega⟩ := by
      unfold meshTime
      apply (div_lt_div_iff_of_pos_right hd).2
      have hc : ((r.val + 1 : ℕ) : ℝ) < (s.val : ℝ) := by exact_mod_cast hlt
      exact mul_lt_mul_of_pos_right hc ht
    have hrr := hr.2
    rw [heq] at hrr
    linarith
  exact ⟨by omega, heq⟩

/-- Adjacent cell paths agree at their common physical mesh node
(DOV Definition D:bridge-rep). -/
def AdjacentMatching (t : ℝ) (ℓ : ℕ) (f : ∀ r, C(cell t ℓ r, ℝ)) : Prop :=
  ∀ (r s : Fin ℓ), s.val = r.val + 1 →
    ∀ (x : Icc (0 : ℝ) t) (hr : x ∈ cell t ℓ r) (hs : x ∈ cell t ℓ s),
      x.val = meshTime t ℓ ⟨s.val, by omega⟩ → f r ⟨x, hr⟩ = f s ⟨x, hs⟩

/-- Adjacent endpoint matching supplies all overlap equalities in
DOV Definition D:bridge-rep. -/
theorem compatible_of_adjacentMatching (t : ℝ) (ht : 0 < t) (ℓ : ℕ) (hℓ : 0 < ℓ)
    (f : ∀ r, C(cell t ℓ r, ℝ)) (hf : AdjacentMatching t ℓ f) :
    PathLaws.Compatible (cell t ℓ) f := by
  -- Equal indices are immediate; distinct intersecting cells are consecutive.
  intro r s x hr hs
  rcases lt_trichotomy r.val s.val with h | h | h
  · obtain ⟨hn, hx⟩ := cell_overlap t ht ℓ hℓ r s h x hr hs
    exact hf r s hn x hr hs hx
  · have hrs : r = s := Fin.ext h
    subst s
    rfl
  · obtain ⟨hn, hx⟩ := cell_overlap t ht ℓ hℓ s r h x hs hr
    exact (hf s r hn x hs hr hx).symm

/-- The continuous concatenation of the cell paths in DOV Definition D:bridge-rep. -/
def concatenate (t : ℝ) (ht : 0 < t) (ℓ : ℕ) (hℓ : 0 < ℓ)
    (f : {f : ∀ r, C(cell t ℓ r, ℝ) // AdjacentMatching t ℓ f}) : C(Icc (0 : ℝ) t, ℝ) :=
  closedGlue (cell t ℓ) (isClosed_cell t ℓ) (cell_cover t ℓ hℓ)
    ⟨f.val, compatible_of_adjacentMatching t ht ℓ hℓ f.val f.property⟩

/-- The concatenation in DOV Definition D:bridge-rep recovers each cell path. -/
theorem concatenate_apply (t : ℝ) (ht : 0 < t) (ℓ : ℕ) (hℓ : 0 < ℓ)
    (f : {f : ∀ r, C(cell t ℓ r, ℝ) // AdjacentMatching t ℓ f})
    (r : Fin ℓ) (x : cell t ℓ r) : concatenate t ht ℓ hℓ f x = f.val r x := by
  -- Restrict the closed-cover lift to the prescribed cell.
  exact closedGlue_apply (cell t ℓ) (isClosed_cell t ℓ) (cell_cover t ℓ hℓ) _ r x

/-- The concatenation has the prescribed restriction on every cell
(DOV Definition D:bridge-rep). -/
theorem concatenate_restrict (t : ℝ) (ht : 0 < t) (ℓ : ℕ) (hℓ : 0 < ℓ)
    (f : {f : ∀ r, C(cell t ℓ r, ℝ) // AdjacentMatching t ℓ f}) (r : Fin ℓ) :
    (concatenate t ht ℓ hℓ f).restrict (cell t ℓ r) = f.val r := by
  -- Equality of continuous maps follows from the pointwise cell identity.
  ext x
  exact concatenate_apply t ht ℓ hℓ f r x

/-- At a shared mesh point, the concatenation has both adjacent cell values
(DOV Definition D:bridge-rep). -/
theorem concatenate_shared (t : ℝ) (ht : 0 < t) (ℓ : ℕ) (hℓ : 0 < ℓ)
    (f : {f : ∀ r, C(cell t ℓ r, ℝ) // AdjacentMatching t ℓ f})
    (r s : Fin ℓ) (x : Icc (0 : ℝ) t) (hr : x ∈ cell t ℓ r) (hs : x ∈ cell t ℓ s) :
    concatenate t ht ℓ hℓ f x = f.val r ⟨x, hr⟩ ∧
      concatenate t ht ℓ hℓ f x = f.val s ⟨x, hs⟩ := by
  -- Apply the cell restriction on each side of the node.
  exact ⟨concatenate_apply t ht ℓ hℓ f r ⟨x, hr⟩,
    concatenate_apply t ht ℓ hℓ f s ⟨x, hs⟩⟩

/-- Concatenation is measurable on the legal endpoint-matching input of
DOV Definition D:bridge-rep. -/
theorem measurable_concatenate (t : ℝ) (ht : 0 < t) (ℓ : ℕ) (hℓ : 0 < ℓ) :
    Measurable (concatenate t ht ℓ hℓ) := by
  -- First view adjacent-matching families as compatible families.
  let toCompatible := fun f :
      {f : ∀ r, C(cell t ℓ r, ℝ) // AdjacentMatching t ℓ f} =>
      (⟨f.val, compatible_of_adjacentMatching t ht ℓ hℓ f.val f.property⟩ :
        {f : ∀ r, C(cell t ℓ r, ℝ) // PathLaws.Compatible (cell t ℓ) f})
  have htoCompatible : Measurable toCompatible := by
    apply Measurable.subtype_mk
    exact measurable_subtypeVal
  -- Closed-glue measurability already handles evaluation at fixed times.
  change Measurable (closedGlue (cell t ℓ) (isClosed_cell t ℓ)
    (cell_cover t ℓ hℓ) ∘ toCompatible)
  exact (measurable_closedGlue (cell t ℓ) (isClosed_cell t ℓ)
    (cell_cover t ℓ hℓ)).comp htoCompatible

/-- Every node of the positive mesh lies in the physical interval (DOV Definition D:bridge-rep). -/
theorem meshTime_mem (t : ℝ) (ht : 0 < t) (ℓ : ℕ) (hℓ : 0 < ℓ)
    (r : Fin (ℓ + 1)) : meshTime t ℓ r ∈ Icc (0 : ℝ) t := by
  -- The index lies between zero and the terminal index.
  have hd : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
  have hr : (r.val : ℝ) ≤ ℓ := by exact_mod_cast (Nat.le_of_lt_succ r.isLt)
  constructor
  · exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (le_of_lt ht)) (le_of_lt hd)
  · unfold meshTime
    apply (div_le_iff₀ hd).2
    nlinarith

/-- The nested cell and its literal physical interval are canonically homeomorphic
(DOV Definition D:bridge-rep). -/
def cellHomeomorph (t : ℝ) (ht : 0 < t) (ℓ : ℕ) (hℓ : 0 < ℓ) (r : Fin ℓ) :
    cell t ℓ r ≃ₜ Icc (meshTime t ℓ r.castSucc) (meshTime t ℓ r.succ) where
  toFun x := ⟨x.val.val, x.property⟩
  invFun x := ⟨⟨x.val, ⟨le_trans (meshTime_mem t ht ℓ hℓ r.castSucc).1 x.property.1,
    le_trans x.property.2 (meshTime_mem t ht ℓ hℓ r.succ).2⟩⟩, x.property⟩
  left_inv x := by cases x with | mk x hx => cases x; rfl
  right_inv x := by cases x; rfl
  continuous_toFun := (continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _
  continuous_invFun := (continuous_subtypeVal.subtype_mk _).subtype_mk _

/-- Precompose physical interval paths with the canonical cell equivalence
(DOV Definition D:bridge-rep). -/
def physicalCells (t : ℝ) (ht : 0 < t) (ℓ : ℕ) (hℓ : 0 < ℓ)
    (f : ∀ r : Fin ℓ, C(Icc (meshTime t ℓ r.castSucc) (meshTime t ℓ r.succ), ℝ)) :
    ∀ r, C(cell t ℓ r, ℝ) :=
  fun r => (f r).comp ⟨cellHomeomorph t ht ℓ hℓ r, (cellHomeomorph t ht ℓ hℓ r).continuous_toFun⟩

/-- Physical interval paths induce measurable cell paths by precomposition
(DOV Definition D:bridge-rep). -/
theorem measurable_physicalCells (t : ℝ) (ht : 0 < t) (ℓ : ℕ) (hℓ : 0 < ℓ) :
    Measurable (physicalCells t ht ℓ hℓ) := by
  -- Each cell coordinate is continuous-map precomposition after projection.
  apply measurable_pi_iff.mpr
  intro r
  let e : C(cell t ℓ r, Icc (meshTime t ℓ r.castSucc) (meshTime t ℓ r.succ)) :=
    ⟨cellHomeomorph t ht ℓ hℓ r, (cellHomeomorph t ht ℓ hℓ r).continuous_toFun⟩
  have hpre : Continuous (fun g : C(Icc (meshTime t ℓ r.castSucc)
      (meshTime t ℓ r.succ), ℝ) => g.comp e) := ContinuousMap.continuous_precomp e
  have hcoord : Continuous (fun f : ∀ r : Fin ℓ,
      C(Icc (meshTime t ℓ r.castSucc) (meshTime t ℓ r.succ), ℝ) => f r) :=
    continuous_apply r
  have hmap : Continuous (fun f : ∀ r : Fin ℓ,
      C(Icc (meshTime t ℓ r.castSucc) (meshTime t ℓ r.succ), ℝ) => (f r).comp e) :=
    hpre.comp hcoord
  exact hmap.measurable

/-- Physical paths concatenate with exact recovery on every physical cell
(DOV Definition D:bridge-rep). -/
theorem concatenate_physical_restrict (t : ℝ) (ht : 0 < t) (ℓ : ℕ) (hℓ : 0 < ℓ)
    (f : ∀ r : Fin ℓ, C(Icc (meshTime t ℓ r.castSucc) (meshTime t ℓ r.succ), ℝ))
    (hf : AdjacentMatching t ℓ (physicalCells t ht ℓ hℓ f)) (r : Fin ℓ) :
    ((concatenate t ht ℓ hℓ ⟨physicalCells t ht ℓ hℓ f, hf⟩).restrict (cell t ℓ r)).comp
      ⟨(cellHomeomorph t ht ℓ hℓ r).symm, (cellHomeomorph t ht ℓ hℓ r).continuous_invFun⟩ = f r
        := by
  -- Restriction recovers the precomposed path, and the equivalences cancel.
  rw [concatenate_restrict]
  ext x
  change f r (cellHomeomorph t ht ℓ hℓ r ((cellHomeomorph t ht ℓ hℓ r).symm x)) = f r x
  rw [Homeomorph.apply_symm_apply]

/-- Physical paths concatenate measurably on their legal adjacent-matching
subtype (DOV Definition D:bridge-rep). -/
theorem measurable_concatenate_physical (t : ℝ) (ht : 0 < t) (ℓ : ℕ) (hℓ : 0 < ℓ) :
    Measurable (fun f : {f : ∀ r : Fin ℓ,
      C(Icc (meshTime t ℓ r.castSucc) (meshTime t ℓ r.succ), ℝ) //
      AdjacentMatching t ℓ (physicalCells t ht ℓ hℓ f)} =>
      concatenate t ht ℓ hℓ ⟨physicalCells t ht ℓ hℓ f, f.property⟩) := by
  -- First map physical paths into the legal cell-path subtype.
  have hsub : Measurable (fun f : {f : ∀ r : Fin ℓ,
      C(Icc (meshTime t ℓ r.castSucc) (meshTime t ℓ r.succ), ℝ) //
      AdjacentMatching t ℓ (physicalCells t ht ℓ hℓ f)} =>
      (⟨physicalCells t ht ℓ hℓ f.val, f.property⟩ :
        {g : ∀ r, C(cell t ℓ r, ℝ) // AdjacentMatching t ℓ g})) := by
    apply Measurable.subtype_mk
    exact (measurable_physicalCells t ht ℓ hℓ).comp measurable_subtypeVal
  -- Compose that map with measurable concatenation on the legal subtype.
  exact (measurable_concatenate t ht ℓ hℓ).comp hsub

/-- A mesh node as a point of the physical time interval (DOV Definition D:bridge-rep). -/
def meshNode (t : ℝ) (ht : 0 < t) (ℓ : ℕ) (hℓ : 0 < ℓ) (k : Fin (ℓ + 1)) :
    Icc (0 : ℝ) t := ⟨meshTime t ℓ k, meshTime_mem t ht ℓ hℓ k⟩

/-- At each cell's left mesh node, concatenation reads its physical path
(DOV Definition D:bridge-rep). -/
theorem concatenate_physical_left (t : ℝ) (ht : 0 < t) (ℓ : ℕ) (hℓ : 0 < ℓ)
    (f : ∀ r : Fin ℓ, C(Icc (meshTime t ℓ r.castSucc) (meshTime t ℓ r.succ), ℝ))
    (hf : AdjacentMatching t ℓ (physicalCells t ht ℓ hℓ f)) (r : Fin ℓ) :
    concatenate t ht ℓ hℓ ⟨physicalCells t ht ℓ hℓ f, hf⟩ (meshNode t ht ℓ hℓ r.castSucc) =
      f r ⟨meshTime t ℓ r.castSucc, le_rfl, le_of_lt (meshTime_lt t ht ℓ hℓ r)⟩ := by
  -- Evaluate the restriction at the left endpoint.
  let x : cell t ℓ r := ⟨meshNode t ht ℓ hℓ r.castSucc,
    ⟨le_rfl, le_of_lt (meshTime_lt t ht ℓ hℓ r)⟩⟩
  exact concatenate_apply t ht ℓ hℓ _ r x

/-- At each cell's right mesh node, concatenation reads its physical path
(DOV Definition D:bridge-rep). -/
theorem concatenate_physical_right (t : ℝ) (ht : 0 < t) (ℓ : ℕ) (hℓ : 0 < ℓ)
    (f : ∀ r : Fin ℓ, C(Icc (meshTime t ℓ r.castSucc) (meshTime t ℓ r.succ), ℝ))
    (hf : AdjacentMatching t ℓ (physicalCells t ht ℓ hℓ f)) (r : Fin ℓ) :
    concatenate t ht ℓ hℓ ⟨physicalCells t ht ℓ hℓ f, hf⟩ (meshNode t ht ℓ hℓ r.succ) =
      f r ⟨meshTime t ℓ r.succ, le_of_lt (meshTime_lt t ht ℓ hℓ r), le_rfl⟩ := by
  -- Evaluate the restriction at the right endpoint.
  let x : cell t ℓ r := ⟨meshNode t ht ℓ hℓ r.succ,
    ⟨le_of_lt (meshTime_lt t ht ℓ hℓ r), le_rfl⟩⟩
  exact concatenate_apply t ht ℓ hℓ _ r x

/-- At every shared mesh node, concatenation reads both adjacent physical paths
(DOV Definition D:bridge-rep). -/
theorem concatenate_physical_shared (t : ℝ) (ht : 0 < t) (ℓ : ℕ) (hℓ : 0 < ℓ)
    (f : ∀ r : Fin ℓ, C(Icc (meshTime t ℓ r.castSucc) (meshTime t ℓ r.succ), ℝ))
    (hf : AdjacentMatching t ℓ (physicalCells t ht ℓ hℓ f)) (r s : Fin ℓ)
    (hrs : s.val = r.val + 1) :
    concatenate t ht ℓ hℓ ⟨physicalCells t ht ℓ hℓ f, hf⟩ (meshNode t ht ℓ hℓ r.succ) =
      f r ⟨meshTime t ℓ r.succ, le_of_lt (meshTime_lt t ht ℓ hℓ r), le_rfl⟩ ∧
    concatenate t ht ℓ hℓ ⟨physicalCells t ht ℓ hℓ f, hf⟩ (meshNode t ht ℓ hℓ r.succ) =
      f s ⟨meshTime t ℓ s.castSucc, le_rfl, le_of_lt (meshTime_lt t ht ℓ hℓ s)⟩ := by
  -- Read each adjacent restriction at its endpoint.
  have he : r.succ = s.castSucc := Fin.ext hrs.symm
  refine ⟨concatenate_physical_right t ht ℓ hℓ f hf r, ?_⟩
  rw [he]
  exact concatenate_physical_left t ht ℓ hℓ f hf s

/-- The concatenation at zero is the first physical path's left endpoint
(DOV Definition D:bridge-rep). -/
theorem concatenate_physical_zero (t : ℝ) (ht : 0 < t) (ℓ : ℕ) (hℓ : 0 < ℓ)
    (f : ∀ r : Fin ℓ, C(Icc (meshTime t ℓ r.castSucc) (meshTime t ℓ r.succ), ℝ))
    (hf : AdjacentMatching t ℓ (physicalCells t ht ℓ hℓ f)) :
    concatenate t ht ℓ hℓ ⟨physicalCells t ht ℓ hℓ f, hf⟩ ⟨0, le_rfl, le_of_lt ht⟩ =
      f ⟨0, hℓ⟩ ⟨meshTime t ℓ (⟨0, hℓ⟩ : Fin ℓ).castSucc, le_rfl,
        le_of_lt (meshTime_lt t ht ℓ hℓ ⟨0, hℓ⟩)⟩ := by
  -- The first mesh time is zero.
  simpa [meshNode, meshTime] using concatenate_physical_left t ht ℓ hℓ f hf ⟨0, hℓ⟩

/-- The concatenation at t is the last physical path's right endpoint
(DOV Definition D:bridge-rep). -/
theorem concatenate_physical_terminal (t : ℝ) (ht : 0 < t) (ℓ : ℕ) (hℓ : 0 < ℓ)
    (f : ∀ r : Fin ℓ, C(Icc (meshTime t ℓ r.castSucc) (meshTime t ℓ r.succ), ℝ))
    (hf : AdjacentMatching t ℓ (physicalCells t ht ℓ hℓ f)) :
    concatenate t ht ℓ hℓ ⟨physicalCells t ht ℓ hℓ f, hf⟩ ⟨t, le_of_lt ht, le_rfl⟩ =
      f ⟨ℓ - 1, by omega⟩ ⟨meshTime t ℓ (⟨ℓ - 1, by omega⟩ : Fin ℓ).succ,
        le_of_lt (meshTime_lt t ht ℓ hℓ ⟨ℓ - 1, by omega⟩), le_rfl⟩ := by
  -- The final mesh time is t.
  have hd : (ℓ : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hℓ)
  have hk : ℓ - 1 + 1 = ℓ := by omega
  simpa [meshNode, meshTime, hk, hd] using
    concatenate_physical_right t ht ℓ hℓ f hf ⟨ℓ - 1, by omega⟩

end
end PathLaws.LastPassage.AiryBridgeCellGluing
