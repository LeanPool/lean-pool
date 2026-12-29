/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module
public import LeanPool.LPPCommonDirection.GeodesicGeometry.Geometry.OneSidedSupportTilts
public import LeanPool.LPPCommonDirection.GeodesicGeometry.Frozen.Definitions.DirectionalBusemannField
public import LeanPool.LPPCommonDirection.GeodesicGeometry.Canonical.JointMeasurability
public import LeanPool.LPPCommonDirection.Busemann.Frozen.StrongExistence.Definitions.BranchAgreement
public import LeanPool.LPPCommonDirection.Busemann.Frozen.StrongExistence.Definitions.OneSidedLimits
public import LeanPool.LPPCommonDirection.Busemann.Process.GradientCoalescingTilts
public import LeanPool.LPPCommonDirection.Busemann.Geometry.CoalescingTiltSidedSample
public import LeanPool.LPPCommonDirection.Busemann.Geometry.ExtremeTiltContinuity
public import LeanPool.LPPCommonDirection.Busemann.Geometry.SupportFaceIntervals
public import LeanPool.LPPCommonDirection.Busemann.Geometry.StrictSupportFaceSeparation
public import LeanPool.LPPCommonDirection.Busemann.Geometry.SupportOrder
public import Mathlib.Topology.Sequences
import LeanPool.LPPCommonDirection.Martin2004.Shape.MartinShapeExpectedRate
import LeanPool.LPPCommonDirection.ProbabilityBasics.Probability.AbsoluteMomentLowerTail
import LeanPool.LPPCommonDirection.ProbabilityBasics.Probability.PositiveMomentTail
import Mathlib.MeasureTheory.Measure.NullMeasurable
import Mathlib.Tactic

/-!
# One-sided limits of directional fields

Support-tilt continuity transfers the one-sided limits of the strong process to
direction-indexed fields. Countably many nonsingleton support faces are handled by branch
agreement, giving the common limit event in Theorem A.1(g) of arXiv:1908.09040v3.
-/
@[expose] public section
open Filter MeasureTheory Set LPPDifferentiability LPPStatements LPP.Busemann
open scoped ENNReal NNReal Topology
namespace LPP.GeodesicGeometry
private def repeatedSupportTilts (g : Quadrant → ℝ) : Set (SupportTilt g) :=
  {h | ∃ ξ η : InteriorDirection, ξ.val.1 < η.val.1 ∧
    ξ ∈ supportFace g h ∧ η ∈ supportFace g h}
private noncomputable def repeatedSupportGap (g : Quadrant → ℝ)
    (h : SupportTilt g) : Set ℝ := by
  classical
  exact if hh : h ∈ repeatedSupportTilts g then
    let ξ := Classical.choose hh
    let η := Classical.choose (Classical.choose_spec hh)
    Ioo (ξ.val.1 : ℝ) (η.val.1 : ℝ)
  else ∅
private def interiorDirectionAt (a : ℝ) (ha0 : 0 < a) (ha1 : a < 1) :
    InteriorDirection :=
  ⟨(⟨a, ha0.le⟩, ⟨1 - a, (sub_pos.mpr ha1).le⟩),
    by exact_mod_cast ha0, by exact_mod_cast (sub_pos.mpr ha1),
    by change a + (1 - a) = 1; ring⟩
private theorem second_coord_le_of_first_coord_le
    (g : Quadrant → ℝ)
    (hhom : ∀ (c : ℝ≥0) (z : Quadrant), g (c • z) = (c : ℝ) * g z)
    (h k : SupportTilt g) (hfirst : h.val.1 ≤ k.val.1) : k.val.2 ≤ h.val.2 := by
  rcases eq_or_lt_of_le hfirst with heq | hlt
  · have hhk : h = k := (supportTilt_coordinate_order g hhom h k).2 heq
    rw [hhk]
  · exact le_of_lt ((supportTilt_coordinate_order g hhom h k).1 hlt).1
private theorem support_tilts_eq_of_two_contacts
    (g : Quadrant → ℝ)
    (hhom : ∀ (c : ℝ≥0) (z : Quadrant), g (c • z) = (c : ℝ) * g z)
    (h k : SupportTilt g) (ξ η : InteriorDirection)
    (hξη : ξ.val.1 < η.val.1)
    (hξ : ξ ∈ supportFace g h) (hη : η ∈ supportFace g h)
    (kξ : ξ ∈ supportFace g k) (kη : η ∈ supportFace g k) : h = k := by
  have hhk := support_first_coord_le_of_direction_lt g hhom ξ η h k hξη hξ kη
  have hkh := support_first_coord_le_of_direction_lt g hhom ξ η k h hξη kξ hη
  exact (supportTilt_coordinate_order g hhom h k).2 (le_antisymm hhk hkh)
private theorem repeatedSupportTilts_countable
    {μ : Measure ℝ}
    (g : Quadrant → ℝ) (hShape : LPPStatements.IsShapeFunction μ g) :
    -- Disjoint open gaps distinguish repeated support faces.
    (repeatedSupportTilts g).Countable := by
  classical
  let gap : SupportTilt g → Set ℝ := repeatedSupportGap g
  have hdisjoint : (repeatedSupportTilts g).PairwiseDisjoint gap := by
    intro h hh k hk hne
    change ∃ ξ η : InteriorDirection, ξ.val.1 < η.val.1 ∧
      ξ ∈ supportFace g h ∧ η ∈ supportFace g h at hh
    change ∃ ξ η : InteriorDirection, ξ.val.1 < η.val.1 ∧
      ξ ∈ supportFace g k ∧ η ∈ supportFace g k at hk
    let ξ₁ := Classical.choose hh
    let ξ₂ := Classical.choose (Classical.choose_spec hh)
    let η₁ := Classical.choose hk
    let η₂ := Classical.choose (Classical.choose_spec hk)
    have hξprops := Classical.choose_spec (Classical.choose_spec hh)
    have hηprops := Classical.choose_spec (Classical.choose_spec hk)
    rcases hξprops with ⟨hξ₁ξ₂, hξ₁, hξ₂⟩
    rcases hηprops with ⟨hη₁η₂, hη₁, hη₂⟩
    have hmemH : h ∈ repeatedSupportTilts g := by
      change ∃ ξ η : InteriorDirection, ξ.val.1 < η.val.1 ∧
        ξ ∈ supportFace g h ∧ η ∈ supportFace g h
      exact hh
    have hmemK : k ∈ repeatedSupportTilts g := by
      change ∃ ξ η : InteriorDirection, ξ.val.1 < η.val.1 ∧
        ξ ∈ supportFace g k ∧ η ∈ supportFace g k
      exact hk
    have hgapH : gap h = Ioo (ξ₁.val.1 : ℝ) (ξ₂.val.1 : ℝ) := by
      dsimp [gap, repeatedSupportGap]
      rw [dite_eq_left hmemH]
    have hgapK : gap k = Ioo (η₁.val.1 : ℝ) (η₂.val.1 : ℝ) := by
      dsimp [gap, repeatedSupportGap]
      rw [dite_eq_left hmemK]
    change Disjoint (gap h) (gap k)
    rw [Set.disjoint_left]
    intro r hrh hrk
    rw [hgapH] at hrh
    rw [hgapK] at hrk
    have hrLower : (ξ₁.val.1 : ℝ) < r ∧ (η₁.val.1 : ℝ) < r := ⟨hrh.1, hrk.1⟩
    have hrUpper : r < (ξ₂.val.1 : ℝ) ∧ r < (η₂.val.1 : ℝ) := ⟨hrh.2, hrk.2⟩
    let u : ℝ := min (ξ₂.val.1 : ℝ) (η₂.val.1 : ℝ)
    let q : ℝ := (r + u) / 2
    have hru : r < u := lt_min hrUpper.1 hrUpper.2
    have hrq : r < q := by dsimp [q]; linarith
    have hqu : q < u := by dsimp [q]; linarith
    have hqxi1 : (ξ₁.val.1 : ℝ) < q := hrLower.1.trans hrq
    have hqeta1 : (η₁.val.1 : ℝ) < q := hrLower.2.trans hrq
    have hqxi2 : q < (ξ₂.val.1 : ℝ) := hqu.trans_le (min_le_left _ _)
    have hqeta2 : q < (η₂.val.1 : ℝ) := hqu.trans_le (min_le_right _ _)
    have hrPos : 0 < r := by
      have h0 : 0 ≤ (ξ₁.val.1 : ℝ) := NNReal.coe_nonneg _
      exact lt_of_le_of_lt h0 hrh.1
    have hrLtOne : r < 1 := by
      have h1 : (ξ₂.val.1 : ℝ) < 1 := by
        have hy : 0 < (ξ₂.val.2 : ℝ) := by exact_mod_cast ξ₂.property.2.1
        linarith only [ξ₂.property.2.2, hy]
      exact hrh.2.trans h1
    have hqPos : 0 < q := hrPos.trans hrq
    have hqLtOne : q < 1 := hqxi2.trans (by
      have hy : 0 < (ξ₂.val.2 : ℝ) := by exact_mod_cast ξ₂.property.2.1
      linarith only [ξ₂.property.2.2, hy])
    let ζr := interiorDirectionAt r hrPos hrLtOne
    let ζq := interiorDirectionAt q hqPos hqLtOne
    have hζrH : ζr ∈ supportFace g h :=
      supportFace_mem_of_between g hShape.2.2.1 hShape.2.1 h ξ₁ ξ₂ ζr hξ₁ hξ₂
        (by exact_mod_cast hrh.1.le) (by exact_mod_cast hrh.2.le)
    have hζrK : ζr ∈ supportFace g k :=
      supportFace_mem_of_between g hShape.2.2.1 hShape.2.1 k η₁ η₂ ζr hη₁ hη₂
        (by exact_mod_cast hrk.1.le) (by exact_mod_cast hrk.2.le)
    have hζqH : ζq ∈ supportFace g h :=
      supportFace_mem_of_between g hShape.2.2.1 hShape.2.1 h ξ₁ ξ₂ ζq hξ₁ hξ₂
        (by exact_mod_cast hqxi1.le) (by exact_mod_cast hqxi2.le)
    have hζqK : ζq ∈ supportFace g k :=
      supportFace_mem_of_between g hShape.2.2.1 hShape.2.1 k η₁ η₂ ζq hη₁ hη₂
        (by exact_mod_cast hqeta1.le) (by exact_mod_cast hqeta2.le)
    have hcoords : ζr.val.1 < ζq.val.1 := by
      change (⟨r, hrPos.le⟩ : ℝ≥0) < ⟨q, hqPos.le⟩
      exact_mod_cast hrq
    exact hne (support_tilts_eq_of_two_contacts g hShape.2.1 h k ζr ζq
      hcoords hζrH hζqH hζrK hζqK)
  have hcount : (repeatedSupportTilts g).Countable :=
    hdisjoint.countable_of_isOpen
      (fun h hh => by
        change IsOpen (repeatedSupportGap g h)
        unfold repeatedSupportGap
        rw [dite_eq_left hh]
        exact isOpen_Ioo)
      (fun h hh => by
        change ∃ ξ η : InteriorDirection, ξ.val.1 < η.val.1 ∧
          ξ ∈ supportFace g h ∧ η ∈ supportFace g h at hh
        let ξ := Classical.choose hh
        let η := Classical.choose (Classical.choose_spec hh)
        have hprops := Classical.choose_spec (Classical.choose_spec hh)
        rcases hprops with ⟨hξη, hξ, hη⟩
        have hξη' : (ξ.val.1 : ℝ) < (η.val.1 : ℝ) := by exact_mod_cast hξη
        have hmem : h ∈ repeatedSupportTilts g := by
          change ∃ ξ η : InteriorDirection, ξ.val.1 < η.val.1 ∧
            ξ ∈ supportFace g h ∧ η ∈ supportFace g h
          exact hh
        have hGap : gap h = Ioo (ξ.val.1 : ℝ) (η.val.1 : ℝ) := by
          dsimp [gap, repeatedSupportGap]
          rw [dite_eq_left hmem]
        rw [hGap]
        exact nonempty_Ioo.mpr hξη')
  exact hcount
private def flatCoalescingTilts
    (μ : Measure ℝ) (g : Quadrant → ℝ) :
    Set (CoalescingTilt μ) := {h | ∃ k : SupportTilt g,
      k ∈ repeatedSupportTilts g ∧ h.val = k.val}
private theorem flatCoalescingTilts_countable
    (μ : Measure ℝ) (g : Quadrant → ℝ)
    (hShape : LPPStatements.IsShapeFunction μ g) :
    (flatCoalescingTilts μ g).Countable := by
  classical
  let F : Set (SupportTilt g) := repeatedSupportTilts g ∩
    {k | k.val ∈ coalescingTilts μ}
  let K := {k : SupportTilt g // k ∈ F}
  have hK : Countable K :=
    (repeatedSupportTilts_countable g hShape).mono
      (by intro k hk; exact hk.1) |>.to_subtype
  let embed : K → CoalescingTilt μ := fun k => ⟨k.val.val, by
    exact k.property.2⟩
  have hRange : (Set.range embed).Countable := Set.countable_range embed
  have hEq : flatCoalescingTilts μ g = Set.range embed := by
    ext h
    constructor
    · rintro ⟨k, hk, hval⟩
      refine ⟨⟨k, ⟨hk, ?_⟩⟩, ?_⟩
      · change k.val ∈ coalescingTilts μ
        rw [← hval]
        exact h.property
      · apply Subtype.ext
        exact hval.symm
    · rintro ⟨k, rfl⟩
      exact ⟨k.val, k.property.1, rfl⟩
  rw [hEq]
  exact hRange
private abbrev StrongOneSidedLimitsAt
    (μ : Measure ℝ)
    (Bm Bp : StrongField μ) (ω : Environment) :=
  ∀ h : CoalescingTilt μ, ∀ x y : Lattice,
    (∀ hs : ℕ → CoalescingTilt μ,
      (∀ n, (hs n).val.1 < h.val.1) → Tendsto hs atTop (𝓝 h) →
        Tendsto (fun n => Bm (hs n) x y ω) atTop (𝓝 (Bm h x y ω)) ∧
        Tendsto (fun n => Bp (hs n) x y ω) atTop (𝓝 (Bm h x y ω))) ∧
    (∀ hs : ℕ → CoalescingTilt μ,
      (∀ n, h.val.1 < (hs n).val.1) → Tendsto hs atTop (𝓝 h) →
        Tendsto (fun n => Bm (hs n) x y ω) atTop (𝓝 (Bp h x y ω)) ∧
        Tendsto (fun n => Bp (hs n) x y ω) atTop (𝓝 (Bp h x y ω)))
private abbrev FlatBranchAgreementAt (μ : Measure ℝ)
    (g : Quadrant → ℝ) (Bm Bp : StrongField μ) (ω : Environment) :=
  ∀ h, h ∈ flatCoalescingTilts μ g → ∀ x y : Lattice, Bm h x y ω = Bp h x y ω
private theorem directional_support_tilt_tendsto_from_left
    (μ : Measure ℝ)
    (g : Quadrant → ℝ) (hShape : LPPStatements.IsShapeFunction μ g)
    (ξ : InteriorDirection) (ξs : ℕ → InteriorDirection)
    (hside : ∀ n, (ξs n).val.1 < ξ.val.1)
    (hlim : Tendsto ξs atTop (𝓝 ξ)) (right : Bool) :
    Tendsto (fun n => oneSidedSupportTilt μ g hShape (ξs n) right) atTop
      -- Extreme-coordinate limits squeeze the inactive endpoint.
      (𝓝 (oneSidedSupportTilt μ g hShape ξ false)) := by
  let hL : InteriorDirection → SupportTilt g := fun q => oneSidedSupportTilt μ g hShape q false
  let hR : InteriorDirection → SupportTilt g := fun q => oneSidedSupportTilt μ g hShape q true
  have hExtreme (q : InteriorDirection) := oneSidedSupportTilt_supports_and_extreme μ g hShape q
  have hLlim := extreme_left_tilt_tendsto_of_tendsto_from_left
    g hShape.1 hShape.2.2.1 hShape.2.1 hL hR hExtreme ξ ξs
    (fun n => (hside n).le) hlim
  cases right with
  | false => exact hLlim
  | true =>
    have hLfirst : Tendsto (fun n => (hL (ξs n)).val.1) atTop
        (𝓝 (hL ξ).val.1) :=
      (continuous_fst.comp continuous_subtypeVal).tendsto _ |>.comp hLlim
    have hLsecond : Tendsto (fun n => (hL (ξs n)).val.2) atTop
        (𝓝 (hL ξ).val.2) :=
      (continuous_snd.comp continuous_subtypeVal).tendsto _ |>.comp hLlim
    have hlowFirst (n : ℕ) : (hL (ξs n)).val.1 ≤ (hR (ξs n)).val.1 :=
      (hExtreme (ξs n)).2.2 (hR (ξs n)) (hExtreme (ξs n)).2.1 |>.1
    have huppFirst (n : ℕ) : (hR (ξs n)).val.1 ≤ (hL ξ).val.1 :=
      support_first_coord_le_of_direction_lt g hShape.2.1 (ξs n) ξ
        (hR (ξs n)) (hL ξ) (hside n) (hExtreme (ξs n)).2.1 (hExtreme ξ).1
    have hRfirst : Tendsto (fun n => (hR (ξs n)).val.1) atTop
        (𝓝 (hL ξ).val.1) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le hLfirst tendsto_const_nhds
        hlowFirst huppFirst
    have hlowSecond (n : ℕ) : (hL ξ).val.2 ≤ (hR (ξs n)).val.2 :=
      second_coord_le_of_first_coord_le g hShape.2.1 (hR (ξs n)) (hL ξ) (huppFirst n)
    have huppSecond (n : ℕ) : (hR (ξs n)).val.2 ≤ (hL (ξs n)).val.2 :=
      second_coord_le_of_first_coord_le g hShape.2.1
        (hL (ξs n)) (hR (ξs n)) (hlowFirst n)
    have hRsecond : Tendsto (fun n => (hR (ξs n)).val.2) atTop
        (𝓝 (hL ξ).val.2) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hLsecond
        hlowSecond huppSecond
    apply tendsto_subtype_rng.mpr
    exact hRfirst.prodMk_nhds hRsecond
private theorem directional_support_tilt_tendsto_from_right
    (μ : Measure ℝ)
    (g : Quadrant → ℝ) (hShape : LPPStatements.IsShapeFunction μ g)
    (ξ : InteriorDirection) (ξs : ℕ → InteriorDirection)
    (hside : ∀ n, ξ.val.1 < (ξs n).val.1)
    (hlim : Tendsto ξs atTop (𝓝 ξ)) (right : Bool) :
    Tendsto (fun n => oneSidedSupportTilt μ g hShape (ξs n) right) atTop
      (𝓝 (oneSidedSupportTilt μ g hShape ξ true)) := by
  let hL : InteriorDirection → SupportTilt g := fun q => oneSidedSupportTilt μ g hShape q false
  let hR : InteriorDirection → SupportTilt g := fun q => oneSidedSupportTilt μ g hShape q true
  have hExtreme (q : InteriorDirection) := oneSidedSupportTilt_supports_and_extreme μ g hShape q
  have hRlim := extreme_right_tilt_tendsto_of_tendsto_from_right
    g hShape.1 hShape.2.2.1 hShape.2.1 hL hR hExtreme ξ ξs
    (fun n => (hside n).le) hlim
  cases right with
  | true => exact hRlim
  | false =>
    have hRfirst : Tendsto (fun n => (hR (ξs n)).val.1) atTop
        (𝓝 (hR ξ).val.1) :=
      (continuous_fst.comp continuous_subtypeVal).tendsto _ |>.comp hRlim
    have hRsecond : Tendsto (fun n => (hR (ξs n)).val.2) atTop
        (𝓝 (hR ξ).val.2) :=
      (continuous_snd.comp continuous_subtypeVal).tendsto _ |>.comp hRlim
    have hlowFirst (n : ℕ) : (hR ξ).val.1 ≤ (hL (ξs n)).val.1 :=
      support_first_coord_le_of_direction_lt g hShape.2.1 ξ (ξs n)
        (hR ξ) (hL (ξs n)) (hside n) (hExtreme ξ).2.1 (hExtreme (ξs n)).1
    have huppFirst (n : ℕ) : (hL (ξs n)).val.1 ≤ (hR (ξs n)).val.1 :=
      (hExtreme (ξs n)).2.2 (hR (ξs n)) (hExtreme (ξs n)).2.1 |>.1
    have hLfirst : Tendsto (fun n => (hL (ξs n)).val.1) atTop
        (𝓝 (hR ξ).val.1) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hRfirst
        hlowFirst huppFirst
    have hlowSecond (n : ℕ) : (hR (ξs n)).val.2 ≤ (hL (ξs n)).val.2 :=
      second_coord_le_of_first_coord_le g hShape.2.1
        (hL (ξs n)) (hR (ξs n)) (huppFirst n)
    have huppSecond (n : ℕ) : (hL (ξs n)).val.2 ≤ (hR ξ).val.2 :=
      second_coord_le_of_first_coord_le g hShape.2.1
        (hR ξ) (hL (ξs n)) (hlowFirst n)
    have hLsecond : Tendsto (fun n => (hL (ξs n)).val.2) atTop
        (𝓝 (hR ξ).val.2) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le hRsecond tendsto_const_nhds
        hlowSecond huppSecond
    apply tendsto_subtype_rng.mpr
    exact hLfirst.prodMk_nhds hLsecond
private theorem strongField_tendsto_of_weak_side
    (μ : Measure ℝ)
    (g : Quadrant → ℝ) (hShape : LPPStatements.IsShapeFunction μ g)
    (Bm Bp : StrongField μ) (ω : Environment)
    (hLimits : StrongOneSidedLimitsAt μ Bm Bp ω)
    (hFlatAgreement : FlatBranchAgreementAt μ g Bm Bp ω)
    (target : CoalescingTilt μ) (targetSupport : SupportTilt g)
    (hTargetValue : target.val = targetSupport.val)
    (hs : ℕ → CoalescingTilt μ) (sourceSupport : ℕ → SupportTilt g)
    (hSourceValue : ∀ n, (hs n).val = (sourceSupport n).val)
    (side : Bool)
    (hweak : ∀ n, if side then target.val.1 ≤ (hs n).val.1
      else (hs n).val.1 ≤ target.val.1)
    (hlim : Tendsto hs atTop (𝓝 target))
    (hFlatOnEquality : ∀ n, hs n = target → targetSupport ∈ repeatedSupportTilts g)
    (x y : Lattice) (sourceRight : Bool) :
    Tendsto (fun n => if sourceRight then Bp (hs n) x y ω else Bm (hs n) x y ω)
      atTop (𝓝 (if side then Bp target x y ω else Bm target x y ω)) := by
  classical
  have hindexEq (n : ℕ) (hcoord : (hs n).val.1 = target.val.1) : hs n = target := by
    have hsupportEq := (supportTilt_coordinate_order g hShape.2.1 (sourceSupport n)
      targetSupport).2 (by rw [hSourceValue n, hTargetValue] at hcoord; exact hcoord)
    apply Subtype.ext
    rw [hSourceValue n, hTargetValue]
    exact congrArg Subtype.val hsupportEq
  by_cases hex : ∃ t : ℕ → CoalescingTilt μ,
      (∀ n, if side then target.val.1 < (t n).val.1
        -- Replace flat-face repeats by a strict approach.
        else (t n).val.1 < target.val.1) ∧ Tendsto t atTop (𝓝 target)
  · obtain ⟨t, ht, htl⟩ := hex
    let patched : ℕ → CoalescingTilt μ := fun n => if hs n = target then t n else hs n
    have hpatchedStrict (n : ℕ) : if side then target.val.1 < (patched n).val.1
        else (patched n).val.1 < target.val.1 := by
      by_cases heq : hs n = target
      · simpa [patched, heq] using ht n
      · have hfirstne : (hs n).val.1 ≠ target.val.1 := by
          intro hcoord
          exact heq (hindexEq n hcoord)
        simp only [patched, heq]
        by_cases hside : side
        · have hle : target.val.1 ≤ (hs n).val.1 := by simpa [hside] using hweak n
          simpa [hside] using lt_of_le_of_ne hle (Ne.symm hfirstne)
        · have hle : (hs n).val.1 ≤ target.val.1 := by simpa [hside] using hweak n
          simpa [hside] using lt_of_le_of_ne hle hfirstne
    have hpatchedLim : Tendsto patched atTop (𝓝 target) := htl.if' hlim
    have htargetFlat (n : ℕ) (heq : hs n = target) : target ∈ flatCoalescingTilts μ g := by
      change ∃ k : SupportTilt g, k ∈ repeatedSupportTilts g ∧ target.val = k.val
      exact ⟨targetSupport, hFlatOnEquality n heq, hTargetValue⟩
    have hpatchedField : Tendsto
        (fun n => if sourceRight then Bp (patched n) x y ω else Bm (patched n) x y ω)
        atTop (𝓝 (if side then Bp target x y ω else Bm target x y ω)) := by
      cases side with
      | false =>
        have hstrict (n : ℕ) : (patched n).val.1 < target.val.1 := by
          simpa using hpatchedStrict n
        have hpair := (hLimits target x y).1 patched hstrict hpatchedLim
        cases sourceRight with
        | false => exact hpair.1
        | true => exact hpair.2
      | true =>
        have hstrict (n : ℕ) : target.val.1 < (patched n).val.1 := by
          simpa using hpatchedStrict n
        have hpair := (hLimits target x y).2 patched hstrict hpatchedLim
        cases sourceRight with
        | false => exact hpair.1
        | true => exact hpair.2
    rw [tendsto_def] at hpatchedField ⊢
    intro U hU
    filter_upwards [hpatchedField U hU] with n hn
    by_cases heq : hs n = target
    · have hagree := hFlatAgreement target (htargetFlat n heq) x y
      have htargetMem : (if side then Bp target x y ω else Bm target x y ω) ∈ U :=
        mem_of_mem_nhds hU
      cases side <;> cases sourceRight <;> simpa [heq, hagree] using htargetMem
    · simpa [patched, heq] using hn
  · have heventEq : ∀ᶠ n in atTop, hs n = target := by
      by_contra hnot
      have hfreq : ∃ᶠ n in atTop, hs n ≠ target := Filter.not_eventually.mp hnot
      obtain ⟨φ, hφ, hbad⟩ := extraction_of_frequently_atTop hfreq
      have hsubLim : Tendsto (hs ∘ φ) atTop (𝓝 target) := hlim.comp hφ.tendsto_atTop
      have hsubStrict (n : ℕ) : if side then target.val.1 < (hs (φ n)).val.1
          else (hs (φ n)).val.1 < target.val.1 := by
        have hfirstne : (hs (φ n)).val.1 ≠ target.val.1 := by
          intro hcoord
          exact hbad n (hindexEq (φ n) hcoord)
        by_cases hside : side
        · have hle : target.val.1 ≤ (hs (φ n)).val.1 := by
            simpa [hside] using hweak (φ n)
          simpa [hside] using lt_of_le_of_ne hle (Ne.symm hfirstne)
        · have hle : (hs (φ n)).val.1 ≤ target.val.1 := by
            simpa [hside] using hweak (φ n)
          simpa [hside] using lt_of_le_of_ne hle hfirstne
      exact hex ⟨hs ∘ φ, hsubStrict, hsubLim⟩
    obtain ⟨n₀, hn₀⟩ := heventEq.exists
    have hflat := hFlatOnEquality n₀ hn₀
    have htargetFlat : target ∈ flatCoalescingTilts μ g := by
      change ∃ k : SupportTilt g,
        k ∈ repeatedSupportTilts g ∧ target.val = k.val
      exact ⟨targetSupport, hflat, hTargetValue⟩
    have hagree := hFlatAgreement target htargetFlat x y
    have hsame : ∀ᶠ n in atTop,
        (if sourceRight then Bp (hs n) x y ω else Bm (hs n) x y ω) =
          (if side then Bp target x y ω else Bm target x y ω) := by
      filter_upwards [heventEq] with n hn
      rw [hn]
      cases side <;> cases sourceRight <;> simp [hagree]
    exact (tendsto_congr' hsame).mpr tendsto_const_nhds
private theorem directional_field_tendsto_on_sequence
    (μ : Measure ℝ)
    (g : Quadrant → ℝ) (hShape : LPPStatements.IsShapeFunction μ g)
    (Bm Bp : StrongField μ) (ω : Environment)
    (hLimits : StrongOneSidedLimitsAt μ Bm Bp ω)
    (hFlatAgreement : FlatBranchAgreementAt μ g Bm Bp ω)
    (ι : InteriorDirection → Bool → CoalescingTilt μ)
    (hι : ∀ ξ b, (ι ξ b).val = (oneSidedSupportTilt μ g hShape ξ b).val)
    (side : Bool)
    (ξ : InteriorDirection) (ξs : ℕ → InteriorDirection)
    (hSide : ∀ n, if side then ξ.val.1 < (ξs n).val.1 else (ξs n).val.1 < ξ.val.1)
    (hξlim : Tendsto ξs atTop (𝓝 ξ))
    (x y : Lattice) (sourceRight : Bool) :
    Tendsto (fun n => if sourceRight then Bp (ι (ξs n) sourceRight) x y ω
      else Bm (ι (ξs n) sourceRight) x y ω) atTop
      (𝓝 (if side then Bp (ι ξ true) x y ω else Bm (ι ξ false) x y ω)) := by
  let target : CoalescingTilt μ := ι ξ side
  let targetSupport : SupportTilt g := oneSidedSupportTilt μ g hShape ξ side
  let hs : ℕ → CoalescingTilt μ := fun n => ι (ξs n) sourceRight
  let ss : ℕ → SupportTilt g := fun n => oneSidedSupportTilt μ g hShape (ξs n) sourceRight
  have hTargetValue : target.val = targetSupport.val := hι ξ side
  have hSourceValue (n : ℕ) : (hs n).val = (ss n).val := hι (ξs n) sourceRight
  -- Use the left or right support squeeze.
  have hSupportLimit : Tendsto ss atTop (𝓝 targetSupport) := by
    cases side with
    | false =>
      simpa [ss, targetSupport] using directional_support_tilt_tendsto_from_left
        μ g hShape ξ ξs (fun n => by simpa using hSide n) hξlim sourceRight
    | true =>
      simpa [ss, targetSupport] using directional_support_tilt_tendsto_from_right
        μ g hShape ξ ξs (fun n => by simpa using hSide n) hξlim sourceRight
  have hIndexLimit : Tendsto hs atTop (𝓝 target) := by
    apply tendsto_subtype_rng.mpr
    convert (continuous_subtypeVal.tendsto targetSupport).comp hSupportLimit using 1
    · funext n
      exact hSourceValue n
    · exact congrArg 𝓝 hTargetValue
  have hssSupports (n : ℕ) : SupportsAt g (ξs n) (ss n).val := by
    cases sourceRight with
    | false => simpa [ss] using (oneSidedSupportTilt_supports_and_extreme μ g hShape (ξs n)).1
    | true => simpa [ss] using (oneSidedSupportTilt_supports_and_extreme μ g hShape (ξs n)).2.1
  have hWeak (n : ℕ) : if side then target.val.1 ≤ (hs n).val.1
      else (hs n).val.1 ≤ target.val.1 := by
    cases side with
    | false =>
      rw [hSourceValue n, hTargetValue]
      exact support_first_coord_le_of_direction_lt g hShape.2.1 (ξs n) ξ
        (ss n) targetSupport (by simpa using hSide n) (hssSupports n)
        (oneSidedSupportTilt_supports_and_extreme μ g hShape ξ |>.1)
    | true =>
      rw [hSourceValue n, hTargetValue]
      exact support_first_coord_le_of_direction_lt g hShape.2.1 ξ (ξs n)
        targetSupport (ss n) (by simpa using hSide n)
        (oneSidedSupportTilt_supports_and_extreme μ g hShape ξ |>.2.1) (hssSupports n)
  have hFlatOnEquality (n : ℕ) (heq : hs n = target) :
      targetSupport ∈ repeatedSupportTilts g := by
    have hraw : (ss n).val = targetSupport.val := by
      have hval := congrArg Subtype.val heq
      rw [hSourceValue n, hTargetValue] at hval
      exact hval
    have hTiltEq : ss n = targetSupport := by
      apply Subtype.ext
      exact hraw
    have hsourceContact : ξs n ∈ supportFace g targetSupport := by
      change SupportsAt g (ξs n) targetSupport.val
      rw [← hTiltEq]
      exact hssSupports n
    have htargetContact : ξ ∈ supportFace g targetSupport := by
      change SupportsAt g ξ targetSupport.val
      cases side with
      | false => exact (oneSidedSupportTilt_supports_and_extreme μ g hShape ξ).1
      | true => exact (oneSidedSupportTilt_supports_and_extreme μ g hShape ξ).2.1
    change ∃ q r : InteriorDirection, q.val.1 < r.val.1 ∧
      q ∈ supportFace g targetSupport ∧ r ∈ supportFace g targetSupport
    cases side with
    | false => exact ⟨ξs n, ξ, by exact_mod_cast hSide n, hsourceContact, htargetContact⟩
    | true => exact ⟨ξ, ξs n, by exact_mod_cast hSide n, htargetContact, hsourceContact⟩
  have hresult := strongField_tendsto_of_weak_side μ g hShape Bm Bp ω hLimits hFlatAgreement
    target targetSupport hTargetValue hs ss hSourceValue side hWeak hIndexLimit
    hFlatOnEquality x y sourceRight
  cases side <;> simpa [hs, target] using hresult
private theorem directional_field_left_tendsto
    (μ : Measure ℝ)
    (g : Quadrant → ℝ) (hShape : LPPStatements.IsShapeFunction μ g)
    (Bm Bp : StrongField μ) (ω : Environment)
    (hLimits : StrongOneSidedLimitsAt μ Bm Bp ω)
    (hFlatAgreement : FlatBranchAgreementAt μ g Bm Bp ω)
    (ι : InteriorDirection → Bool → CoalescingTilt μ)
    (hι : ∀ ξ b, (ι ξ b).val = (oneSidedSupportTilt μ g hShape ξ b).val)
    (ξ : InteriorDirection) (right : Bool) (x y : Lattice) :
    Tendsto (fun ζ => if right then Bp (ι ζ right) x y ω else Bm (ι ζ right) x y ω)
      (nhdsWithin ξ {ζ : InteriorDirection | ζ.val.1 < ξ.val.1})
      (𝓝 (Bm (ι ξ false) x y ω)) := by
  apply tendsto_iff_seq_tendsto.2
  intro ξs hξs
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1
    (tendsto_nhdsWithin_iff.mp hξs).2
  have hξlim : Tendsto ξs atTop (𝓝 ξ) :=
    tendsto_nhds_of_tendsto_nhdsWithin hξs
  have hTail : Tendsto (fun n => ξs (n + N)) atTop (𝓝 ξ) :=
    (tendsto_add_atTop_iff_nat N).2 hξlim
  have hSide (n : ℕ) : (ξs (n + N)).val.1 < ξ.val.1 := hN _ (by omega)
  have hSeq := directional_field_tendsto_on_sequence μ g hShape Bm Bp ω hLimits
    hFlatAgreement ι hι false ξ (fun n => ξs (n + N)) hSide hTail x y right
  exact (tendsto_add_atTop_iff_nat N).1 hSeq
private theorem directional_field_right_tendsto
    (μ : Measure ℝ)
    (g : Quadrant → ℝ) (hShape : LPPStatements.IsShapeFunction μ g)
    (Bm Bp : StrongField μ) (ω : Environment)
    (hLimits : StrongOneSidedLimitsAt μ Bm Bp ω)
    (hFlatAgreement : FlatBranchAgreementAt μ g Bm Bp ω)
    (ι : InteriorDirection → Bool → CoalescingTilt μ)
    (hι : ∀ ξ b, (ι ξ b).val = (oneSidedSupportTilt μ g hShape ξ b).val)
    (ξ : InteriorDirection) (right : Bool) (x y : Lattice) :
    Tendsto (fun ζ => if right then Bp (ι ζ right) x y ω else Bm (ι ζ right) x y ω)
      (nhdsWithin ξ {ζ : InteriorDirection | ξ.val.1 < ζ.val.1})
      (𝓝 (Bp (ι ξ true) x y ω)) := by
  apply tendsto_iff_seq_tendsto.2
  intro ξs hξs
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1
    (tendsto_nhdsWithin_iff.mp hξs).2
  have hξlim : Tendsto ξs atTop (𝓝 ξ) :=
    tendsto_nhds_of_tendsto_nhdsWithin hξs
  have hTail : Tendsto (fun n => ξs (n + N)) atTop (𝓝 ξ) :=
    (tendsto_add_atTop_iff_nat N).2 hξlim
  have hSide (n : ℕ) : ξ.val.1 < (ξs (n + N)).val.1 := hN _ (by omega)
  have hSeq := directional_field_tendsto_on_sequence μ g hShape Bm Bp ω hLimits
    hFlatAgreement ι hι true ξ (fun n => ξs (n + N)) hSide hTail x y right
  exact (tendsto_add_atTop_iff_nat N).1 hSeq
/-- Theorem A.1(g) of arXiv:1908.09040v3: one-sided strong-process tilt limits give the
directional limits on a measurable full event. The countable exceptional set
consists of tilts whose support face contains more than one direction; there
branch agreement handles intervals on which the direction index is constant. -/
theorem exists_canonical_directional_limits_event
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : NotAPointMass μ) (hmoment : HasAbsoluteMomentAbove μ 2)
    (g : Quadrant → ℝ) (hShape : LPPStatements.IsShapeFunction μ g)
    (Bm Bp : StrongField μ)
    (hBranchAgreement : BranchAgreement μ Bm Bp)
    (hOneSidedLimits : OneSidedLimits μ Bm Bp) :
    ∃ ι : InteriorDirection → Bool → CoalescingTilt μ,
      (∀ ξ right, (ι ξ right).val =
        (oneSidedSupportTilt μ g hShape ξ right).val) ∧
      ∃ C : Set Environment, MeasurableSet C ∧ environmentLaw μ C = 1 ∧
        (∀ ω ∈ C, ∀ (ξ : InteriorDirection) (right : Bool) (x y : Lattice),
          Tendsto (fun ζ => directionalBusemannField Bm Bp ι ζ right x y ω)
            (nhdsWithin ξ {ζ : InteriorDirection | ζ.val.1 < ξ.val.1})
            (𝓝 (directionalBusemannField Bm Bp ι ξ false x y ω))) ∧
        (∀ ω ∈ C, ∀ (ξ : InteriorDirection) (right : Bool) (x y : Lattice),
          Tendsto (fun ζ => directionalBusemannField Bm Bp ι ζ right x y ω)
            (nhdsWithin ξ {ζ : InteriorDirection | ξ.val.1 < ζ.val.1})
            (𝓝 (directionalBusemannField Bm Bp ι ξ true x y ω))) := by
  classical
  -- The directional index equals the negative one-sided shape gradient.
  let ι : InteriorDirection → Bool → CoalescingTilt μ :=
    directionalTiltIndex μ hμ hmoment g hShape
  have hι (ξ : InteriorDirection) (right : Bool) :
      (ι ξ right).val = (oneSidedSupportTilt μ g hShape ξ right).val := rfl
  -- Intersect the one-sided limit event with branch agreement at the countably many flat tilts.
  let K : Set (CoalescingTilt μ) := flatCoalescingTilts μ g
  have hKcount : K.Countable := flatCoalescingTilts_countable μ g hShape
  have hFlatAE : ∀ᵐ ω ∂environmentLaw μ,
      ∀ h : {q : CoalescingTilt μ // q ∈ K}, ∀ x y : Lattice,
        Bm h.val x y ω = Bp h.val x y ω := by
    have : Countable {q : CoalescingTilt μ // q ∈ K} := hKcount.to_subtype
    apply ae_all_iff.mpr
    intro h
    exact hBranchAgreement h.val
  have hCommon : ∀ᵐ ω ∂environmentLaw μ,
      StrongOneSidedLimitsAt μ Bm Bp ω ∧
      (∀ h : {q : CoalescingTilt μ // q ∈ K}, ∀ x y : Lattice,
        Bm h.val x y ω = Bp h.val x y ω) := by
    exact hOneSidedLimits.and hFlatAE
  obtain ⟨C, hCae, hCmeas, hCprop⟩ := hCommon.exists_measurable_mem
  refine ⟨ι, hι, C, hCmeas, (mem_ae_iff_prob_eq_one hCmeas).mp hCae, ?_, ?_⟩
  · intro ω hω ξ right x y
    simpa [directionalBusemannField] using directional_field_left_tendsto μ g hShape Bm Bp ω
      (hCprop ω hω).1
      (fun h hh x y => (hCprop ω hω).2 ⟨h, hh⟩ x y) ι hι ξ right x y
  · intro ω hω ξ right x y
    simpa [directionalBusemannField] using directional_field_right_tendsto μ g hShape Bm Bp ω
      (hCprop ω hω).1
      (fun h hh x y => (hCprop ω hω).2 ⟨h, hh⟩ x y) ι hι ξ right x y
end LPP.GeodesicGeometry
