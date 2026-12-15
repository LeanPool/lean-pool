/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import Mathlib.Topology.UnitInterval
public import LeanPool.TopologyByExample.Theorems.DiamondLadders
public import LeanPool.TopologyByExample.Theorems.ScatteredMetricRefinement

/-!
# Diamond construction of a scattered space mapping onto the unit interval

Under `Diamond`, we construct a locally compact, Hausdorff, zero-dimensional, first-countable,
scattered space `Point` together with a continuous surjection `proj : Point → unitInterval`.

Points are triples `(level, coordIdx, copy)` with `coordIdx ≤ level < ω₁` and `copy : ℕ`, with
`proj` sending `(level, coordIdx, copy)` to the `coordIdx`-th point of `[0, 1]` under a fixed
bijection `ω₁ ≃ [0, 1]` obtained from CH (a consequence of `Diamond`).

At each stage `α < ω₁`, the countable layer `layer α = {p | p.level = α}` is adjoined to
`below α = {p | p.level < α}` with pairwise disjoint compact clopen neighbourhood bases whose
tails simultaneously converge to every earlier diamond-guessed closure that is non-compact near
`proj p` in `below α`.

This file constructs the diamond data and specializes the scattered metric refinement to its
projection onto the unit interval.

This file was written by Gemini (Google's AI model) and adapted by Codex (OpenAI's AI model)
working under the direction of David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public noncomputable section

open Set Order Filter Topology TopologicalSpace Function
open scoped Cardinal unitInterval

namespace TopologyByExample.Conj3ScatteredNormalZD

open OrdinalCombinatorics

attribute [local instance] instOrderBotOmegaOne instSuccOrderOmegaOne

/-- Fixed combinatorial data derived from `Diamond`: an enumeration of `[0, 1]` by `ω₁` and a
stationary guessing sequence on `Point` indexed by levels. -/
structure DiamondData where
  /-- Bijection enumerating the unit interval by `ω₁`. -/
  coord : OmegaOne ≃ I
  /-- Guessed subset of `below α` at stage `α`. -/
  guess : OmegaOne → Set Point
  /-- Every guess lies strictly below its stage. -/
  guess_sub : ∀ α, guess α ⊆ below α
  /-- Every subset of `Point` is guessed on a stationary set of levels. -/
  stationary : ∀ S : Set Point, IsStationary {α | guess α = S ∩ below α}

/-- The projection `Point → [0, 1]` determined by `DiamondData`. -/
def DiamondData.proj (D : DiamondData) (p : Point) : I :=
  D.coord p.coordIdx

/-- `Diamond` supplies `DiamondData`. -/
theorem Diamond.exists_diamondData (h : Diamond) : Nonempty DiamondData := by
  obtain ⟨d⟩ := h
  have hmkO : Cardinal.mk OmegaOne = ℵ₁ := by
    simpa only [Nat.cast_zero, zero_add] using RudinDowker.cardinal_index 0
  have hmkI : Cardinal.mk I = ℵ₁ := by
    calc Cardinal.mk I = Cardinal.continuum.{0} := Cardinal.mk_Icc_real zero_lt_one
      _ = ℵ₁ := Diamond.continuum_hypothesis ⟨d⟩
  obtain ⟨coord⟩ := Cardinal.eq.1 (hmkO.trans hmkI.symm)
  obtain ⟨e⟩ := Cardinal.eq.1 (cardinal_point.trans hmkO.symm)
  have hcf : Order.cof OmegaOne ≠ ℵ₀ := cof_omegaOne_ne_aleph0
  have hf1 : ∀ b : OmegaOne, ∃ c : OmegaOne, e '' below b ⊆ Iio c := fun b ↦
    exists_bound_of_countable ((countable_below b).image e)
  have hf2 : ∀ b : OmegaOne, ∃ c : OmegaOne, e ⁻¹' Iio b ⊆ below c := fun b ↦
    exists_bound_below_of_countable ((Set.to_countable (Iio b)).preimage e.injective)
  choose f1 hf1 using hf1
  choose f2 hf2 using hf2
  let C1 : Set OmegaOne := {α | ∀ b < α, max (f1 b) (f2 b) < α}
  have hC1 : IsClub C1 := IsClub.diag hcf fun b ↦ isClub_Ioi (max (f1 b) (f2 b))
  let C : Set OmegaOne := C1 ∩ {α | IsSuccLimit α}
  have hC : IsClub C := hC1.inter hcf isClub_limitStages
  have hCeq : ∀ α ∈ C, e '' below α = Iio α := by
    intro α ⟨hα1, hαlim⟩
    ext y
    constructor
    · rintro ⟨p, hp, rfl⟩
      have hsucc : Order.succ p.level < α := hαlim.succ_lt hp
      have hp' : p ∈ below (Order.succ p.level) := Order.lt_succ p.level
      have hey : e p < f1 (Order.succ p.level) := hf1 _ (mem_image_of_mem e hp')
      exact hey.trans ((le_max_left _ _).trans_lt (hα1 _ hsucc))
    · intro hy
      have hsucc : Order.succ y < α := hαlim.succ_lt hy
      have hy' : y ∈ Iio (Order.succ y) := Order.lt_succ y
      have hep : (e.symm y).level < f2 (Order.succ y) :=
        hf2 _ (show e (e.symm y) ∈ Iio (Order.succ y) by simp)
      refine ⟨e.symm y, hep.trans ((le_max_right _ _).trans_lt (hα1 _ hsucc)), e.apply_symm_apply y⟩
  refine ⟨⟨coord, fun α ↦ e ⁻¹' d.guess α ∩ below α, fun _ ↦ inter_subset_right, fun S D hD ↦ ?_⟩⟩
  obtain ⟨α, hαg, hαD, hαC⟩ := d.stationary (e '' S) (hD.inter hcf hC)
  refine ⟨α, ?_, hαD⟩
  ext p
  simp only [mem_inter_iff, mem_preimage]
  constructor
  · rintro ⟨hp, hpα⟩
    rw [hαg] at hp
    exact ⟨e.injective.mem_set_image.1 hp.1, hpα⟩
  · rintro ⟨hpS, hpα⟩
    refine ⟨?_, hpα⟩
    rw [hαg]
    refine ⟨mem_image_of_mem e hpS, ?_⟩
    rw [← hCeq α hαC]
    exact mem_image_of_mem e hpα

/-- The diamond enumeration and guesses supply the two inputs to the metric refinement. -/
def DiamondData.stageData (D : DiamondData) : CHScattered.StageData I := ⟨D.proj, D.guess⟩

/-! ### Specialization of the neighbourhood recursion to the unit interval -/

/-- `F` is non-compact near `t` in `below α` (relative to `N`) if no finite union of basic
neighbourhoods `N w 0` (`w ∈ below α`) covers `F ∩ proj⁻¹(ball t (1 / (k + 1)))`. -/
abbrev NonCompactNear (D : DiamondData) := CHScattered.NonCompactNear D.stageData

/-- Validity of a neighbourhood family `N` on `below α`. -/
abbrev ValidBelow (D : DiamondData) := CHScattered.ValidBelow D.stageData

/-- Validity of a neighbourhood family `N` on `{p | p.level ≤ α}`. -/
abbrev ValidLe (D : DiamondData) := CHScattered.ValidLe D.stageData

theorem validBelow_of_forall_validLe {D : DiamondData} {N : Point → ℕ → Set Point} {α : OmegaOne}
    (h : ∀ β < α, ValidLe D N β) : ValidBelow D N α :=
  CHScattered.validBelow_of_forall_validLe (D := D.stageData) (N := N) (α := α) h

theorem validBelow_restrictBelow_iff {D : DiamondData} {N : Point → ℕ → Set Point}
    {α : OmegaOne} : ValidBelow D (restrictBelow α N) α ↔ ValidBelow D N α :=
  CHScattered.validBelow_restrictBelow_iff (D := D.stageData) (N := N) (α := α)

theorem exists_disjoint_exhaust_and_ball {D : DiamondData} {N : Point → ℕ → Set Point}
    {α : OmegaOne} (hα : α ≠ ⊥) (hv : ValidBelow D N α) (m j : ℕ) (t : I)
    {a : Point} (ha : a.level < α) (han : a ∉ exhaust N α hα m)
    (hdist : dist (D.proj a) t < 1 / (j + 1 : ℝ)) :
    ∃ k : ℕ, Disjoint (N a k) (exhaust N α hα m) ∧
      ∀ u ∈ N a k, dist (D.proj u) t < 1 / (j + 1 : ℝ) :=
  CHScattered.exists_disjoint_exhaust_and_ball (D := D.stageData) (N := N) (α := α) hα hv m j
    t (a := a) ha han hdist

/-- One step of the `ℕ`-recursion inside a single ordinal stage `α ≠ ⊥`. -/
abbrev stageStepData (D : DiamondData) := CHScattered.stageStepData D.stageData

/-- The `ℕ`-recursion at stage `α ≠ ⊥`, returning `(bound s, choice s)` at step `s`. -/
abbrev stageRec (D : DiamondData) := CHScattered.stageRec D.stageData

/-- The `j`-th chosen piece for the `i`-th point of `layer α` (`α ≠ ⊥`). -/
abbrev stageChoice (D : DiamondData) := CHScattered.stageChoice D.stageData

/-- The `j`-th piece set for the `i`-th point of `layer α` (`α ≠ ⊥`). -/
abbrev stagePiece (D : DiamondData) := CHScattered.stagePiece D.stageData

theorem stageRec_bound_ge (D : DiamondData) (N : Point → ℕ → Set Point) (α : OmegaOne)
    (hα : α ≠ ⊥) (hv : ValidBelow D N α) (s : ℕ) :
    s ≤ (stageRec D N α hα hv s).1 :=
  CHScattered.stageRec_bound_ge D.stageData N α hα hv s

theorem stageRec_bound_strictMono (D : DiamondData) (N : Point → ℕ → Set Point) (α : OmegaOne)
    (hα : α ≠ ⊥) (hv : ValidBelow D N α) :
    StrictMono (fun s ↦ (stageRec D N α hα hv s).1) :=
  CHScattered.stageRec_bound_strictMono D.stageData N α hα hv

theorem stageStepData_spec (D : DiamondData) (N : Point → ℕ → Set Point) (α : OmegaOne)
    (hα : α ≠ ⊥) (hv : ValidBelow D N α) (s : ℕ) :
    let ij := Nat.unpair s
    let z : Point := (layerEquiv α ij.1).val
    let γ : OmegaOne := (enumLe α (Nat.unpair ij.2).1).val
    let F : Set Point := closureBelow N α (D.guess γ)
    let res := stageRec D N α hα hv (s + 1)
    let prevB := (stageRec D N α hα hv s).1
    (∀ a ka, res.2 = some (a, ka) →
      a ∈ F ∧ a.level < α ∧
      Disjoint (N a ka) (exhaust N α hα prevB) ∧
      N a ka ⊆ exhaust N α hα res.1 ∧
      ∀ u ∈ N a ka, dist (D.proj u) (D.proj z) < 1 / (ij.2 + 1 : ℝ)) ∧
    (NonCompactNear D N α F (D.proj z) → ∃ a ka, res.2 = some (a, ka)) :=
  CHScattered.stageStepData_spec D.stageData N α hα hv s

/-- The stage-`α` neighbourhood definition for `p ∈ layer α`, normalized to depend only on `N` on
`below α`. -/
abbrev stageNhd (D : DiamondData) := CHScattered.stageNhd D.stageData

/-- The well-founded recursion defining the basic neighbourhoods at each level `α`. -/
abbrev layerNhd (D : DiamondData) := CHScattered.layerNhd D.stageData

/-- The global basic neighbourhood `N D p k` of a point `p : Point` at radius index `k : ℕ`. -/
abbrev N (D : DiamondData) := CHScattered.N D.stageData

theorem N_eq_stageNhd (D : DiamondData) (p : Point) (k : ℕ) :
    N D p k = stageNhd D (N D) p.level p k :=
  CHScattered.N_eq_stageNhd D.stageData p k

theorem stagePiece_disjoint {D : DiamondData} {N_lt : Point → ℕ → Set Point} {α : OmegaOne}
    {hα : α ≠ ⊥} {hv : ValidBelow D N_lt α} {i₁ j₁ i₂ j₂ : ℕ}
    (hne : (i₁, j₁) ≠ (i₂, j₂)) :
    Disjoint (stagePiece D N_lt α hα hv i₁ j₁) (stagePiece D N_lt α hα hv i₂ j₂) :=
  CHScattered.stagePiece_disjoint (D := D.stageData) (N_lt := N_lt) (α := α) (hα := hα)
    (hv := hv) (i₁ := i₁) (j₁ := j₁) (i₂ := i₂) (j₂ := j₂) hne

/-- All six neighbourhood invariants hold at every ordinal level `α`. -/
theorem validLe_all (D : DiamondData) (α : OmegaOne) : ValidLe D (N D) α :=
  CHScattered.validLe_all D.stageData α

theorem validBelow_all (D : DiamondData) (α : OmegaOne) : ValidBelow D (N D) α :=
  CHScattered.validBelow_all D.stageData α

theorem mem_N (D : DiamondData) (p : Point) (k : ℕ) : p ∈ N D p k :=
  CHScattered.mem_N D.stageData p k

theorem anti_N (D : DiamondData) (p : Point) {k k' : ℕ} (h : k ≤ k') :
    N D p k' ⊆ N D p k :=
  CHScattered.anti_N D.stageData p (k := k) (k' := k') h

theorem sub_below_N (D : DiamondData) (p : Point) (k : ℕ) :
    N D p k ⊆ below p.level ∪ {p} :=
  CHScattered.sub_below_N D.stageData p k

theorem proj_ball_N (D : DiamondData) (p : Point) (k : ℕ) {q : Point} (hq : q ∈ N D p k) :
    dist (D.proj q) (D.proj p) < 1 / (k + 1 : ℝ) :=
  CHScattered.proj_ball_N D.stageData p k (q := q) hq

theorem open_like_N (D : DiamondData) (p : Point) (k : ℕ) {q : Point} (hq : q ∈ N D p k) :
    ∃ m : ℕ, N D q m ⊆ N D p k :=
  CHScattered.open_like_N D.stageData p k (q := q) hq

theorem closed_like_N (D : DiamondData) (p : Point) (k : ℕ) {q : Point} (hq : q ∉ N D p k) :
    ∃ m : ℕ, Disjoint (N D q m) (N D p k) :=
  CHScattered.closed_like_N D.stageData p k (q := q) hq

/-- The diamond-constructed space on `Point` for fixed `DiamondData`. -/
abbrev SpaceOf (D : DiamondData) := CHScattered.SpaceOf D.stageData

/-- The `k`-th basic neighbourhood of `p` viewed as a subset of `SpaceOf D`. -/
abbrev nhdSet (D : DiamondData) := CHScattered.nhdSet D.stageData

/-- The continuous projection `SpaceOf D → [0, 1]`. -/
abbrev projOf (D : DiamondData) := CHScattered.projOf D.stageData

/-- The open initial segment `below α` viewed as a subset of `SpaceOf D`. -/
abbrev belowOf (D : DiamondData) := CHScattered.belowOf D.stageData

/-- The topology on `SpaceOf D`, generated by the neighbourhood bases `nhdSet D p k`. -/
instance instTopologicalSpaceSpaceOf (D : DiamondData) : TopologicalSpace (SpaceOf D) :=
  CHScattered.instTopologicalSpaceSpaceOf D.stageData

theorem isOpen_nhdSet (D : DiamondData) (p : SpaceOf D) (k : ℕ) :
    IsOpen (nhdSet D p k) :=
  CHScattered.isOpen_nhdSet D.stageData p k

theorem isClosed_nhdSet (D : DiamondData) (p : SpaceOf D) (k : ℕ) :
    IsClosed (nhdSet D p k) :=
  CHScattered.isClosed_nhdSet D.stageData p k

theorem isClopen_nhdSet (D : DiamondData) (p : SpaceOf D) (k : ℕ) :
    IsClopen (nhdSet D p k) :=
  CHScattered.isClopen_nhdSet D.stageData p k

theorem nhds_hasBasis_nhdSet (D : DiamondData) (p : SpaceOf D) :
    (𝓝 p).HasBasis (fun _ : ℕ ↦ True) (fun k ↦ nhdSet D p k) :=
  CHScattered.nhds_hasBasis_nhdSet D.stageData p

theorem isOpen_belowOf (D : DiamondData) (α : OmegaOne) :
    IsOpen (belowOf D α) :=
  CHScattered.isOpen_belowOf D.stageData α

theorem continuous_projOf (D : DiamondData) : Continuous (projOf D) :=
  CHScattered.continuous_projOf D.stageData

theorem isCompact_nhdSet (D : DiamondData) (p : SpaceOf D) (k : ℕ) :
    IsCompact (nhdSet D p k) :=
  CHScattered.isCompact_nhdSet D.stageData p k

/-- `SpaceOf D` is Hausdorff. -/
instance instT2SpaceSpaceOf (D : DiamondData) : T2Space (SpaceOf D) :=
  CHScattered.instT2SpaceSpaceOf D.stageData

/-- `SpaceOf D` is zero-dimensional. -/
instance instZeroDimensionalSpaceSpaceOf (D : DiamondData) : ZeroDimensionalSpace (SpaceOf D) :=
  CHScattered.instZeroDimensionalSpaceSpaceOf D.stageData

/-- `SpaceOf D` is scattered. -/
instance instScatteredSpaceSpaceOf (D : DiamondData) : ScatteredSpace (SpaceOf D) :=
  CHScattered.instScatteredSpaceSpaceOf D.stageData

/-- The key diamond-hitting lemma: at stage `α ≠ ⊥`, if `closureBelow (N D) α (D.guess γ)` is
non-compact near `D.proj p` for `p ∈ layer α` and `γ ≤ α`, then every basic neighbourhood
`N D p k` meets `closureBelow (N D) α (D.guess γ)`. -/
theorem hits_closureBelow (D : DiamondData) {α γ : OmegaOne} (hα : α ≠ ⊥) (hγα : γ ≤ α)
    {p : Point} (hp : p.level = α)
    (hnc : NonCompactNear D (N D) α (closureBelow (N D) α (D.guess γ)) (D.proj p))
    (k : ℕ) : (N D p k ∩ closureBelow (N D) α (D.guess γ)).Nonempty :=
  CHScattered.hits_closureBelow D.stageData (α := α) (γ := γ) hα hγα (p := p) hp hnc k

end TopologyByExample.Conj3ScatteredNormalZD
