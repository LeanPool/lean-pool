/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Spaces.MillerBiconnectedSet
public import LeanPool.TopologyByExample.Theorems.CompactBiconnectedObstructions
public import LeanPool.TopologyByExample.Theorems.OpenPartMetacompact
public import LeanPool.TopologyByExample.Theorems.SeparationVariants
public import LeanPool.TopologyByExample.Theorems.T1BiconnectedTPD

/-!
# Biconnectedness-preserving refinements of Miller's planar biconnected set

This file establishes the core reusable infrastructure for modifying Miller's planar biconnected
set (`TopologyByExample.MillerBiconnectedSet`, under CH) while preserving biconnectedness without
a dispersion point, total path disconnectedness, and countable metacompactness:

* `millerOffSeedPoint`: a distinguished point `p₀` of `MillerBiconnectedSet` lying outside the
  countable dense seed `MillerCH.seed`.
* `biconnectedSpace_of_continuous_to_miller`: any connected space admitting a continuous map into
  `MillerBiconnectedSet` that is injective over `MillerCH.seed` and has totally disconnected fibres
  is automatically biconnected.
* `totallyPathDisconnectedSpace_of_continuous_to_miller` and
  `not_stronglyConnectedSpace_of_nontrivial_range_to_miller`: corresponding transfers of total path
  disconnectedness and failure of strong connectedness.
* `MetricAnnuli`: pairwise disjoint concentric open annuli and nested closed balls converging to
  any basepoint in a nontrivial connected metric space, built directly by the intermediate value
  theorem on distance.
* `KModifiedMiller`: the Smirnov / `K`-modification of `MillerBiconnectedSet` along a converging
  sequence, giving a functionally Hausdorff, non-regular, biconnected, dispersion-free, totally
  path disconnected, countably metacompact space under CH.

This file was written by Gemini (Google's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section
noncomputable section

open Set Filter Topology TopologicalSpace Cardinal

namespace TopologyByExample.S2MillerRefinements

/-! ### Strong biconnectedness of Miller's space off its countable seed -/

/-- A distinguished point of `MillerBiconnectedSet` lying outside `MillerCH.seed`. -/
def millerOffSeedPoint (hCH : continuum.{0} = aleph 1) : MillerBiconnectedSet :=
  let enumSep := (MillerCH.exists_separator_enumeration hCH).choose
  let enumTrace := (MillerCH.exists_trace_enumeration hCH).choose
  let _ : OrderBot OmegaOne := WellFoundedLT.toOrderBot OmegaOne
  ⟨(MillerCH.stages enumSep enumTrace ⊥).point, by
    change (MillerCH.stages enumSep enumTrace ⊥).point ∈ millerBiconnectedSet
    rw [MillerBiconnectedSet.millerBiconnectedSet_eq hCH, MillerCH.constructedSet,
      MillerCH.millerSetOf]
    exact Or.inr (mem_range_self ⊥)⟩

/-- The distinguished point `millerOffSeedPoint hCH` lies outside `MillerCH.seed`. -/
theorem millerOffSeedPoint_notMem_seed (hCH : continuum.{0} = aleph 1) :
    (millerOffSeedPoint hCH).val ∉ MillerCH.seed := by
  unfold millerOffSeedPoint
  exact (MillerCH.stages _ _ _).point_notMem_seed

/-- Every pair of nondegenerate preconnected subsets of `MillerBiconnectedSet` must intersect
inside `MillerCH.seed`. Equivalently, no two nondegenerate preconnected subsets can have
intersection disjoint from `MillerCH.seed`. -/
theorem exists_inter_seed_of_preconnected (hCH : continuum.{0} = aleph 1)
    {A B : Set MillerBiconnectedSet}
    (hAc : IsPreconnected A) (hAn : ¬A.Subsingleton)
    (hBc : IsPreconnected B) (hBn : ¬B.Subsingleton) :
    ∃ x ∈ A ∩ B, x.val ∈ MillerCH.seed := by
  by_contra hno
  push Not at hno
  let enumSep := (MillerCH.exists_separator_enumeration hCH).choose
  let enumTrace := (MillerCH.exists_trace_enumeration hCH).choose
  have hTrace : Function.Surjective enumTrace :=
    (MillerCH.exists_trace_enumeration hCH).choose_spec
  let _ : WidelyConnectedSpace MillerBiconnectedSet := MillerBiconnectedSet.widelyConnectedSpace hCH
  have hMd : Dense millerBiconnectedSet := MillerBiconnectedSet.dense hCH
  have hAd : Dense A := WidelyConnectedSpace.dense_of_preconnected A hAc hAn
  have hBd : Dense B := WidelyConnectedSpace.dense_of_preconnected B hBc hBn
  have hM_eq : millerBiconnectedSet = MillerCH.millerSetOf enumSep enumTrace :=
    MillerBiconnectedSet.millerBiconnectedSet_eq hCH
  have hcurve_meets : ∀ a : OmegaOne,
      let S : Set MillerBiconnectedSet :=
        (Subtype.val : MillerBiconnectedSet → MillerPlane.carrier) ⁻¹'
          ((Subtype.val : MillerPlane.carrier → ℝ × ℝ) ⁻¹'
            (MillerCH.stages enumSep enumTrace a).curve.curve)
      (S ∩ A).Nonempty ∧ (S ∩ B).Nonempty := fun a ↦ by
    have hsep : MillerTheory.SeparatingSet
        ((Subtype.val : MillerBiconnectedSet → MillerPlane.carrier) ⁻¹'
          ((Subtype.val : MillerPlane.carrier → ℝ × ℝ) ⁻¹'
            (MillerCH.stages enumSep enumTrace a).curve.curve)) :=
      (MillerCH.stages enumSep enumTrace a).curve.separating_carrier.preimage_subtype hMd
    exact ⟨hsep.inter_nonempty hAc hAd, hsep.inter_nonempty hBc hBd⟩
  have hmem_trace : ∀ (a : OmegaOne) (z : MillerBiconnectedSet),
      z.val.val ∈ (MillerCH.stages enumSep enumTrace a).curve.curve →
        z.val ∈ (enumTrace a).val := fun a z hz ↦ by
    have hzM : z.val ∈ MillerCH.millerSetOf enumSep enumTrace := hM_eq ▸ z.property
    exact MillerCH.mem_trace_of_mem_curve enumSep enumTrace a hzM hz
  let D₁ : Set MillerPlane.carrier :=
    {p : MillerPlane.carrier | ∃ hp : p ∈ millerBiconnectedSet, p ∈ MillerCH.seed ∧
      (⟨p, hp⟩ : MillerBiconnectedSet) ∈ A}
  have hD₁ : D₁ ⊆ MillerCH.seed := fun _ ⟨_, hS, _⟩ ↦ hS
  rcases MillerCH.exists_locallyDense_of_seed_partition D₁ hD₁ with hloc₁ | hloc₂
  · obtain ⟨a, ha⟩ := hTrace ⟨D₁, hD₁, hloc₁⟩
    obtain ⟨z, hzS, hzB⟩ := (hcurve_meets a).2
    have hzD₁ : z.val ∈ D₁ := by
      have h := hmem_trace a z hzS
      rwa [ha] at h
    obtain ⟨hpM, hpS, hpA⟩ := hzD₁
    have heq : (⟨z.val, hpM⟩ : MillerBiconnectedSet) = z := Subtype.ext rfl
    exact hno z ⟨heq ▸ hpA, hzB⟩ hpS
  · obtain ⟨a, ha⟩ := hTrace ⟨MillerCH.seed \ D₁, sdiff_subset, hloc₂⟩
    obtain ⟨z, hzS, hzA⟩ := (hcurve_meets a).1
    have hzD₂ : z.val ∈ MillerCH.seed \ D₁ := by
      have h := hmem_trace a z hzS
      rwa [ha] at h
    exact hzD₂.2 ⟨z.property, hzD₂.1, hzA⟩

/-- **Strong biconnectedness transfer:** any connected space admitting a continuous map to
`MillerBiconnectedSet` that is injective over `MillerCH.seed` and has totally disconnected fibres
is biconnected. -/
theorem biconnectedSpace_of_continuous_to_miller (hCH : continuum.{0} = aleph 1)
    {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    {π : X → MillerBiconnectedSet} (hπ : Continuous π)
    (hseed : ∀ x y : X, π x = π y → (π x).val ∈ MillerCH.seed → x = y)
    (hfiber : ∀ m : MillerBiconnectedSet, IsTotallyDisconnected (π ⁻¹' {m})) :
    BiconnectedSpace X where
  isPreconnected_univ := isPreconnected_univ
  partition_subsingleton A B hAc hBc hdisj _ := by
    by_cases hAs : A.Subsingleton
    · exact Or.inl hAs
    by_cases hBs : B.Subsingleton
    · exact Or.inr hBs
    exfalso
    have hπA_ns : ¬(π '' A).Subsingleton := by
      intro hs
      obtain ⟨a, haA⟩ := Set.not_subsingleton_iff.mp hAs |>.nonempty
      have hAsub : A ⊆ π ⁻¹' {π a} := fun x hxA ↦ hs ⟨x, hxA, rfl⟩ ⟨a, haA, rfl⟩
      exact hAs (fun x hx y hy ↦ hfiber (π a) A hAsub hAc hx hy)
    have hπB_ns : ¬(π '' B).Subsingleton := by
      intro hs
      obtain ⟨b, hbB⟩ := Set.not_subsingleton_iff.mp hBs |>.nonempty
      have hBsub : B ⊆ π ⁻¹' {π b} := fun x hxB ↦ hs ⟨x, hxB, rfl⟩ ⟨b, hbB, rfl⟩
      exact hBs (fun x hx y hy ↦ hfiber (π b) B hBsub hBc hx hy)
    obtain ⟨m, ⟨⟨a, haA, rfl⟩, ⟨b, hbB, hba⟩⟩, hmS⟩ :=
      exists_inter_seed_of_preconnected hCH
        (hAc.image π hπ.continuousOn) hπA_ns
        (hBc.image π hπ.continuousOn) hπB_ns
    have hab : a = b := hseed a b hba.symm hmS
    exact disjoint_left.mp hdisj haA (hab ▸ hbB)

/-- Any space admitting a continuous map to `MillerBiconnectedSet` with totally disconnected fibres
is totally path disconnected. -/
theorem totallyPathDisconnectedSpace_of_continuous_to_miller (hCH : continuum.{0} = aleph 1)
    {X : Type*} [TopologicalSpace X]
    {π : X → MillerBiconnectedSet} (hπ : Continuous π)
    (hfiber : ∀ m : MillerBiconnectedSet, IsTotallyDisconnected (π ⁻¹' {m})) :
    TotallyPathDisconnectedSpace X := by
  let _ : BiconnectedSpace MillerBiconnectedSet := MillerBiconnectedSet.biconnectedSpace hCH
  let _ : TotallyPathDisconnectedSpace MillerBiconnectedSet :=
    totallyPathDisconnectedSpace_of_t1Space_of_biconnectedSpace
  refine ⟨fun x y hxy ↦ ?_⟩
  obtain ⟨γ⟩ := hxy
  have hconst : ∀ t : unitInterval, π (γ t) = π x := fun t ↦ by
    have hjoin : Joined (π x) (π (γ t)) := by
      refine ⟨{
        toFun := fun s ↦ π (γ ⟨s.val * t.val, by
          constructor
          · exact mul_nonneg s.property.1 t.property.1
          · exact (mul_le_mul_of_nonneg_right s.property.2 t.property.1).trans
              (by simpa using t.property.2)⟩)
        continuous_toFun := by
          refine hπ.comp (γ.continuous.comp ?_)
          exact (continuous_subtype_val.mul continuous_const).subtype_mk _
        source' := by simp [γ.source]
        target' := by simp
      }⟩
    exact (TotallyPathDisconnectedSpace.eq_of_joined _ _ hjoin).symm
  have hrange_sub : range γ ⊆ π ⁻¹' {π x} := by
    rintro _ ⟨t, rfl⟩
    exact hconst t
  have hrange_conn : IsPreconnected (range γ) := isPreconnected_range γ.continuous
  exact hfiber (π x) (range γ) hrange_sub hrange_conn ⟨0, γ.source⟩ ⟨1, γ.target⟩

/-- Any space admitting a continuous map to `MillerBiconnectedSet` with nontrivial range is not
strongly connected. -/
theorem not_stronglyConnectedSpace_of_nontrivial_range_to_miller
    {X : Type*} [TopologicalSpace X]
    {π : X → MillerBiconnectedSet} (hπ : Continuous π) (hnt : (range π).Nontrivial) :
    ¬StronglyConnectedSpace X := by
  intro hsc
  obtain ⟨_, ⟨x, rfl⟩, _, ⟨y, rfl⟩, hne⟩ := hnt
  let f : C(X, ℝ) := ⟨fun z ↦ dist (π z) (π x),
    (continuous_dist.comp (hπ.prodMk continuous_const))⟩
  have heq : f x = f y := StronglyConnectedSpace.apply_eq_apply f x y
  dsimp [f] at heq
  rw [dist_self] at heq
  exact hne (dist_eq_zero.mp heq.symm).symm

/-- A finer topology on `MillerBiconnectedSet` that remains connected is automatically biconnected,
functionally Hausdorff, totally path disconnected, and not strongly connected. -/
theorem finer_miller_properties (hCH : continuum.{0} = aleph 1)
    {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    {toMiller : X → MillerBiconnectedSet} (hcont : Continuous toMiller)
    (hinj : Function.Injective toMiller) (hsurj : Function.Surjective toMiller) :
    BiconnectedSpace X ∧ FunctionallyHausdorffSpace X ∧
      TotallyPathDisconnectedSpace X ∧ ¬StronglyConnectedSpace X := by
  have hfiber : ∀ m : MillerBiconnectedSet, IsTotallyDisconnected (toMiller ⁻¹' {m}) := by
    intro m s hs _ x hx y hy
    exact hinj ((hs hx).trans (hs hy).symm)
  have hbic : BiconnectedSpace X :=
    biconnectedSpace_of_continuous_to_miller hCH hcont (fun _ _ h _ ↦ hinj h) hfiber
  have hfh : FunctionallyHausdorffSpace X :=
    FunctionallyHausdorffSpace.of_injective_continuous hinj hcont
  have htpd : TotallyPathDisconnectedSpace X :=
    totallyPathDisconnectedSpace_of_continuous_to_miller hCH hcont hfiber
  have hnt : (range toMiller).Nontrivial := by
    rw [hsurj.range_eq]
    have := MillerBiconnectedSet.nontrivial hCH
    exact Set.nontrivial_univ
  have hnsc : ¬StronglyConnectedSpace X :=
    not_stronglyConnectedSpace_of_nontrivial_range_to_miller hcont hnt
  exact ⟨hbic, hfh, htpd, hnsc⟩

/-! ### Concentric annuli and nested closed balls in a connected metric space -/

/-- Concentric open annuli and nested closed balls converging to a basepoint `p₀` in a connected
nontrivial metric space `M`. -/
structure MetricAnnuli (M : Type*) [MetricSpace M] where
  /-- The accumulation point. -/
  base : M
  /-- A second point distinct from `base`. -/
  other : M
  /-- Distinctness of `base` and `other`. -/
  other_ne : other ≠ base
  /-- The `n`-th centre inside the `n`-th annulus. -/
  center : ℕ → M
  /-- Exact distance of `center n` from `base`. -/
  dist_center : ∀ n : ℕ,
    dist (center n) base =
      (dist other base / (2 * (n : ℝ) + 4) + dist other base / (2 * (n : ℝ) + 3)) / 2

namespace MetricAnnuli

variable {M : Type*} [MetricSpace M]

/-- Build `MetricAnnuli` around any point `p₀` in a connected nontrivial metric space. -/
def ofConnected [PreconnectedSpace M] [Nontrivial M] (p₀ : M) : MetricAnnuli M :=
  let q₀ : M := (exists_ne p₀).choose
  have hq₀ : q₀ ≠ p₀ := (exists_ne p₀).choose_spec
  have hd₀ : 0 < dist q₀ p₀ := dist_pos.mpr hq₀
  have hex : ∀ n : ℕ, ∃ z : M,
      dist z p₀ = (dist q₀ p₀ / (2 * (n : ℝ) + 4) + dist q₀ p₀ / (2 * (n : ℝ) + 3)) / 2 := by
    intro n
    set t : ℝ := (dist q₀ p₀ / (2 * (n : ℝ) + 4) + dist q₀ p₀ / (2 * (n : ℝ) + 3)) / 2
    have h0 : 0 ≤ t := by positivity
    have h1 : t ≤ dist q₀ p₀ := by
      have ha : dist q₀ p₀ / (2 * (n : ℝ) + 4) ≤ dist q₀ p₀ :=
        div_le_self hd₀.le (by linarith)
      have hb : dist q₀ p₀ / (2 * (n : ℝ) + 3) ≤ dist q₀ p₀ :=
        div_le_self hd₀.le (by linarith)
      dsimp [t]
      linarith
    have hcont : Continuous (fun z : M ↦ dist z p₀) :=
      continuous_id.dist continuous_const
    have hconn : IsPreconnected (range (fun z : M ↦ dist z p₀)) :=
      isPreconnected_range hcont
    have hmem0 : (0 : ℝ) ∈ range (fun z : M ↦ dist z p₀) := ⟨p₀, dist_self p₀⟩
    have hmem1 : dist q₀ p₀ ∈ range (fun z : M ↦ dist z p₀) := ⟨q₀, rfl⟩
    exact hconn.ordConnected.out hmem0 hmem1 ⟨h0, h1⟩
  { base := p₀
    other := q₀
    other_ne := hq₀
    center := fun n ↦ (hex n).choose
    dist_center := fun n ↦ (hex n).choose_spec }

@[simp]
theorem ofConnected_base [PreconnectedSpace M] [Nontrivial M] (p₀ : M) :
    (ofConnected p₀).base = p₀ := rfl

variable (A : MetricAnnuli M)

/-- Positive reference distance `dist other base`. -/
def d0 : ℝ := dist A.other A.base

/-- `d0 > 0`. -/
theorem d0_pos : 0 < A.d0 := dist_pos.mpr A.other_ne

/-- Inner radius of the `n`-th open annulus. -/
def innerRad (n : ℕ) : ℝ := A.d0 / (2 * (n : ℝ) + 4)

/-- Outer radius of the `n`-th open annulus. -/
def outerRad (n : ℕ) : ℝ := A.d0 / (2 * (n : ℝ) + 3)

/-- Basic ball radius inside the `n`-th annulus (so `closedBall (center n) (2 * rad n)` stays
inside `annulus n`). -/
def rad (n : ℕ) : ℝ := (A.outerRad n - A.innerRad n) / 6

/-- The `n`-th open annulus around `A.base`. -/
def annulus (n : ℕ) : Set M :=
  {z : M | A.innerRad n < dist z A.base ∧ dist z A.base < A.outerRad n}

theorem innerRad_pos (n : ℕ) : 0 < A.innerRad n :=
  div_pos A.d0_pos (by positivity)

theorem outerRad_pos (n : ℕ) : 0 < A.outerRad n :=
  div_pos A.d0_pos (by positivity)

theorem innerRad_lt_outerRad (n : ℕ) : A.innerRad n < A.outerRad n := by
  unfold innerRad outerRad
  exact div_lt_div_of_pos_left A.d0_pos (by positivity) (by linarith)

theorem rad_pos (n : ℕ) : 0 < A.rad n := by
  unfold rad
  linarith [A.innerRad_lt_outerRad n]

theorem outerRad_succ_lt_innerRad (n : ℕ) : A.outerRad (n + 1) < A.innerRad n := by
  unfold outerRad innerRad
  apply div_lt_div_of_pos_left A.d0_pos (by positivity)
  push_cast
  linarith

theorem outerRad_antitone : Antitone A.outerRad := by
  intro m n hmn
  unfold outerRad
  apply div_le_div_of_nonneg_left A.d0_pos.le (by positivity)
  have h : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmn
  linarith

theorem innerRad_antitone : Antitone A.innerRad := by
  intro m n hmn
  unfold innerRad
  apply div_le_div_of_nonneg_left A.d0_pos.le (by positivity)
  have h : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmn
  linarith

/-- Ratio control: `2 * outerRad n < 3 * innerRad n`, ensuring that any annulus meeting
`ball base (ε / 2)` lies entirely inside `ball base ε`. -/
theorem two_mul_outerRad_lt_three_mul_innerRad (n : ℕ) :
    2 * A.outerRad n < 3 * A.innerRad n := by
  unfold outerRad innerRad
  have hpos1 : (0 : ℝ) < 2 * (n : ℝ) + 3 := by positivity
  have hpos2 : (0 : ℝ) < 2 * (n : ℝ) + 4 := by positivity
  rw [mul_div_assoc', mul_div_assoc', div_lt_div_iff₀ hpos1 hpos2]
  have hd : 0 < A.d0 := A.d0_pos
  nlinarith

theorem isOpen_annulus (n : ℕ) : IsOpen (A.annulus n) :=
  (isOpen_lt continuous_const (continuous_id.dist continuous_const)).inter
    (isOpen_lt (continuous_id.dist continuous_const) continuous_const)

theorem pairwise_disjoint_annulus : Pairwise fun m n ↦ Disjoint (A.annulus m) (A.annulus n) := by
  intro m n hmn
  refine disjoint_left.mpr fun z hzm hzn ↦ ?_
  rcases lt_or_gt_of_ne hmn with hlt | hgt
  · have h1 : A.outerRad n ≤ A.outerRad (m + 1) := A.outerRad_antitone (Nat.succ_le_of_lt hlt)
    have h2 : A.outerRad (m + 1) < A.innerRad m := A.outerRad_succ_lt_innerRad m
    linarith [hzm.1, hzn.2]
  · have h1 : A.outerRad m ≤ A.outerRad (n + 1) := A.outerRad_antitone (Nat.succ_le_of_lt hgt)
    have h2 : A.outerRad (n + 1) < A.innerRad n := A.outerRad_succ_lt_innerRad n
    linarith [hzn.1, hzm.2]

theorem closedBall_two_rad_subset_annulus (n : ℕ) :
    Metric.closedBall (A.center n) (2 * A.rad n) ⊆ A.annulus n := by
  intro z hz
  have hd : dist z (A.center n) ≤ 2 * A.rad n := Metric.mem_closedBall.mp hz
  have hmid : dist (A.center n) A.base = (A.innerRad n + A.outerRad n) / 2 := A.dist_center n
  have hrad : 2 * A.rad n = (A.outerRad n - A.innerRad n) / 3 := by unfold rad; ring
  have hlt : A.innerRad n < A.outerRad n := A.innerRad_lt_outerRad n
  have htri1 : dist (A.center n) A.base ≤ dist (A.center n) z + dist z A.base :=
    dist_triangle (A.center n) z A.base
  have htri2 : dist z A.base ≤ dist z (A.center n) + dist (A.center n) A.base :=
    dist_triangle z (A.center n) A.base
  rw [dist_comm (A.center n) z] at htri1
  exact ⟨by linarith, by linarith⟩

theorem ball_two_rad_subset_annulus (n : ℕ) :
    Metric.ball (A.center n) (2 * A.rad n) ⊆ A.annulus n :=
  Metric.ball_subset_closedBall.trans (A.closedBall_two_rad_subset_annulus n)

theorem center_mem_annulus (n : ℕ) : A.center n ∈ A.annulus n :=
  A.closedBall_two_rad_subset_annulus n (Metric.mem_closedBall_self (by linarith [A.rad_pos n]))

theorem center_ne_base (n : ℕ) : A.center n ≠ A.base := by
  intro h
  have h1 : A.innerRad n < dist (A.center n) A.base := (A.center_mem_annulus n).1
  rw [h, dist_self] at h1
  linarith [A.innerRad_pos n]

theorem center_injective : Function.Injective A.center := by
  intro m n h
  by_contra hne
  exact disjoint_left.mp (A.pairwise_disjoint_annulus hne)
    (A.center_mem_annulus m) (h ▸ A.center_mem_annulus n)

theorem tendsto_outerRad : Tendsto A.outerRad atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt (div_pos hε A.d0_pos)
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_pos (A.outerRad_pos n)]
  have h1 : A.outerRad n < A.d0 / ((N : ℝ) + 1) := by
    unfold outerRad
    apply div_lt_div_of_pos_left A.d0_pos (by positivity)
    have hNn : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have h2 : A.d0 / ((N : ℝ) + 1) < ε := by
    rw [div_eq_mul_one_div]
    calc A.d0 * (1 / ((N : ℝ) + 1)) < A.d0 * (ε / A.d0) :=
          mul_lt_mul_of_pos_left hN A.d0_pos
      _ = ε := mul_div_cancel₀ ε A.d0_pos.ne'
  exact h1.trans h2

theorem tendsto_center : Tendsto A.center atTop (𝓝 A.base) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp A.tendsto_outerRad ε hε
  refine ⟨N, fun n hn ↦ ?_⟩
  have hout : A.outerRad n < ε := by
    have := hN n hn
    rwa [Real.dist_eq, sub_zero, abs_of_pos (A.outerRad_pos n)] at this
  exact (A.center_mem_annulus n).2.trans hout

/-- Every point `z ≠ A.base` has an open neighbourhood meeting only finitely many annuli. -/
theorem eventually_disjoint_annulus {z : M} (hz : z ≠ A.base) :
    ∃ δ > 0, ∃ N : ℕ, ∀ n ≥ N, Disjoint (Metric.ball z δ) (A.annulus n) := by
  let δ : ℝ := dist z A.base / 2
  have hδ : 0 < δ := half_pos (dist_pos.mpr hz)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp A.tendsto_outerRad δ hδ
  refine ⟨δ, hδ, N, fun n hn ↦ disjoint_left.mpr fun w hwB hwA ↦ ?_⟩
  have hout : A.outerRad n < δ := by
    have := hN n hn
    rwa [Real.dist_eq, sub_zero, abs_of_pos (A.outerRad_pos n)] at this
  have htri : dist z A.base ≤ dist z w + dist w A.base := dist_triangle z w A.base
  have hzw : dist z w < δ := by simpa [dist_comm] using Metric.mem_ball.mp hwB
  dsimp [δ] at hzw hout
  linarith [hwA.2]

/-- If `A.annulus n` meets `Metric.ball A.base (ε / 2)`, then
`A.annulus n ⊆ Metric.ball A.base ε`. -/
theorem annulus_subset_ball_of_inter_half {n : ℕ} {ε : ℝ}
    (hne : (A.annulus n ∩ Metric.ball A.base (ε / 2)).Nonempty) :
    A.annulus n ⊆ Metric.ball A.base ε := by
  obtain ⟨w, hwA, hwB⟩ := hne
  have hinner : A.innerRad n < ε / 2 := hwA.1.trans (Metric.mem_ball.mp hwB)
  have hratio : 2 * A.outerRad n < 3 * A.innerRad n := A.two_mul_outerRad_lt_three_mul_innerRad n
  have hε : 0 < ε := by linarith [A.innerRad_pos n]
  intro z hzA
  exact Metric.mem_ball.mpr (hzA.2.trans (by linarith))

end MetricAnnuli

/-! ### Row 7: K-modified Miller biconnected set (`FH ∧ ¬Regular ∧ CM` under CH) -/

namespace KModifiedMiller

/-- The concentric annuli around `millerOffSeedPoint hCH` inside `MillerBiconnectedSet`. -/
def annuli (hCH : continuum.{0} = aleph 1) : MetricAnnuli MillerBiconnectedSet :=
  let _ : PreconnectedSpace MillerBiconnectedSet :=
    (MillerBiconnectedSet.connectedSpace hCH).toPreconnectedSpace
  let _ : Nontrivial MillerBiconnectedSet := MillerBiconnectedSet.nontrivial hCH
  MetricAnnuli.ofConnected (millerOffSeedPoint hCH)

@[simp]
theorem annuli_base (hCH : continuum.{0} = aleph 1) :
    (annuli hCH).base = millerOffSeedPoint hCH := rfl

/-- The converging sequence `K = {center n | n : ℕ}` in `MillerBiconnectedSet`. -/
def seqSet (hCH : continuum.{0} = aleph 1) : Set MillerBiconnectedSet :=
  range (annuli hCH).center

/-- `seqSet` has empty interior in `MillerBiconnectedSet` (its complement is dense). -/
theorem dense_compl_seqSet (hCH : continuum.{0} = aleph 1) :
    Dense (seqSet hCH)ᶜ := by
  let _ : PreconnectedSpace MillerBiconnectedSet :=
    (MillerBiconnectedSet.connectedSpace hCH).toPreconnectedSpace
  let _ : Nontrivial MillerBiconnectedSet := MillerBiconnectedSet.nontrivial hCH
  refine dense_iff_inter_open.mpr fun U hU ⟨x, hxU⟩ ↦ ?_
  by_cases hxK : x ∈ seqSet hCH
  · obtain ⟨n, rfl⟩ := hxK
    let V : Set MillerBiconnectedSet := U ∩ (annuli hCH).annulus n
    have hVo : IsOpen V := hU.inter ((annuli hCH).isOpen_annulus n)
    have hcV : (annuli hCH).center n ∈ V := ⟨hxU, (annuli hCH).center_mem_annulus n⟩
    have hnt : V.Nontrivial := by
      by_contra hnot
      have hsub : V.Subsingleton := Set.not_nontrivial_iff.mp hnot
      have hVeq : V = {(annuli hCH).center n} :=
        Set.Subset.antisymm (fun y hy ↦ hsub hy hcV) (singleton_subset_iff.mpr hcV)
      have hclop : IsClopen ({(annuli hCH).center n} : Set MillerBiconnectedSet) :=
        ⟨isClosed_singleton, hVeq ▸ hVo⟩
      have huniv : ({(annuli hCH).center n} : Set MillerBiconnectedSet) = Set.univ :=
        hclop.eq_univ (singleton_nonempty _)
      obtain ⟨y, hy⟩ := exists_ne ((annuli hCH).center n)
      exact hy (show y ∈ ({(annuli hCH).center n} : Set MillerBiconnectedSet) from huniv ▸ trivial)
    obtain ⟨y, hyV, hyne⟩ := hnt.exists_ne ((annuli hCH).center n)
    refine ⟨y, hyV.1, ?_⟩
    rintro ⟨m, rfl⟩
    have hmn : m = n := by
      by_contra hne
      exact disjoint_left.mp ((annuli hCH).pairwise_disjoint_annulus hne)
        ((annuli hCH).center_mem_annulus m) hyV.2
    exact hyne (congrArg (annuli hCH).center hmn)
  · exact ⟨x, hxU, hxK⟩

/-- The `K`-modified Miller space under CH: the underlying type of `MillerBiconnectedSet`
equipped with the finer topology in which `seqSet hCH` is closed. -/
@[ext]
structure Space (hCH : continuum.{0} = aleph 1) where
  /-- The underlying point of `MillerBiconnectedSet`. -/
  toMiller : MillerBiconnectedSet

/-- The projection `toMiller` is injective. -/
theorem toMiller_injective (hCH : continuum.{0} = aleph 1) :
    Function.Injective (Space.toMiller (hCH := hCH)) :=
  fun _ _ h ↦ Space.ext h

/-- The projection `toMiller` is surjective. -/
theorem toMiller_surjective (hCH : continuum.{0} = aleph 1) :
    Function.Surjective (Space.toMiller (hCH := hCH)) :=
  fun x ↦ ⟨⟨x⟩, rfl⟩

instance instTopologicalSpace (hCH : continuum.{0} = aleph 1) : TopologicalSpace (Space hCH) where
  IsOpen U := ∃ V W : Set MillerBiconnectedSet, IsOpen V ∧ IsOpen W ∧
    Space.mk ⁻¹' U = V ∪ (W \ seqSet hCH)
  isOpen_univ := ⟨univ, ∅, isOpen_univ, isOpen_empty, by simp⟩
  isOpen_inter U₁ U₂ h₁ h₂ := by
    obtain ⟨V₁, W₁, hV₁, hW₁, he₁⟩ := h₁
    obtain ⟨V₂, W₂, hV₂, hW₂, he₂⟩ := h₂
    refine ⟨V₁ ∩ V₂, (V₁ ∩ W₂) ∪ (W₁ ∩ V₂) ∪ (W₁ ∩ W₂),
      hV₁.inter hV₂, ((hV₁.inter hW₂).union (hW₁.inter hV₂)).union (hW₁.inter hW₂), ?_⟩
    rw [preimage_inter, he₁, he₂]
    ext x
    simp only [mem_inter_iff, mem_union, Set.mem_sdiff]
    tauto
  isOpen_sUnion S hS := by
    choose V W hV hW he using fun s : S ↦ hS s.val s.property
    refine ⟨⋃ s : S, V s, ⋃ s : S, W s, isOpen_iUnion hV, isOpen_iUnion hW, ?_⟩
    ext x
    simp only [mem_preimage, mem_sUnion, mem_union, Set.mem_sdiff, mem_iUnion]
    constructor
    · rintro ⟨s, hs, hx⟩
      have hx' : x ∈ V ⟨s, hs⟩ ∪ (W ⟨s, hs⟩ \ seqSet hCH) := he ⟨s, hs⟩ ▸ hx
      rcases hx' with h | ⟨hw, hnot⟩
      · exact Or.inl ⟨⟨s, hs⟩, h⟩
      · exact Or.inr ⟨⟨⟨s, hs⟩, hw⟩, hnot⟩
    · rintro (⟨s, h⟩ | ⟨⟨s, hw⟩, hnot⟩)
      · have hmem : x ∈ Space.mk ⁻¹' s.val := (he s).symm ▸ Or.inl h
        exact ⟨s.val, s.property, hmem⟩
      · have hmem : x ∈ Space.mk ⁻¹' s.val := (he s).symm ▸ Or.inr ⟨hw, hnot⟩
        exact ⟨s.val, s.property, hmem⟩

/-- Characterisation of open sets in `KModifiedMiller.Space hCH`. -/
theorem isOpen_iff {hCH : continuum.{0} = aleph 1} {U : Set (Space hCH)} :
    IsOpen U ↔ ∃ V W : Set MillerBiconnectedSet, IsOpen V ∧ IsOpen W ∧
      Space.mk ⁻¹' U = V ∪ (W \ seqSet hCH) := Iff.rfl

/-- The identity map to `MillerBiconnectedSet` is continuous. -/
theorem continuous_toMiller (hCH : continuum.{0} = aleph 1) :
    Continuous (Space.toMiller (hCH := hCH)) :=
  continuous_def.mpr fun V hV ↦ ⟨V, ∅, hV, isOpen_empty, by ext x; simp⟩

/-- `KModifiedMiller.Space hCH` is nontrivial. -/
theorem nontrivial (hCH : continuum.{0} = aleph 1) : Nontrivial (Space hCH) := by
  obtain ⟨x, y, hxy⟩ := MillerBiconnectedSet.nontrivial hCH
  exact ⟨⟨⟨x⟩, ⟨y⟩, fun h ↦ hxy (congrArg Space.toMiller h)⟩⟩

/-- `KModifiedMiller.Space hCH` is nonempty. -/
theorem nonempty (hCH : continuum.{0} = aleph 1) : Nonempty (Space hCH) := by
  have := nontrivial hCH
  infer_instance

/-- Any open preconnected subset `S` of `MillerBiconnectedSet` remains preconnected in the
`K`-modified topology. -/
theorem isPreconnected_preimage_of_isOpen {hCH : continuum.{0} = aleph 1}
    {S : Set MillerBiconnectedSet} (hSo : IsOpen S) (hSc : IsPreconnected S) :
    IsPreconnected (Space.toMiller (hCH := hCH) ⁻¹' S) := by
  intro U₁ U₂ hU₁ hU₂ hcov hne₁ hne₂
  obtain ⟨V₁, W₁, hV₁, hW₁, he₁⟩ := isOpen_iff.mp hU₁
  obtain ⟨V₂, W₂, hV₂, hW₂, he₂⟩ := isOpen_iff.mp hU₂
  let O₁ : Set MillerBiconnectedSet := V₁ ∪ W₁
  let O₂ : Set MillerBiconnectedSet := V₂ ∪ W₂
  have hO₁ : IsOpen O₁ := hV₁.union hW₁
  have hO₂ : IsOpen O₂ := hV₂.union hW₂
  have hsub₁ : Space.mk ⁻¹' U₁ ⊆ O₁ := by
    rw [he₁]
    exact union_subset_union_right V₁ Set.sdiff_subset
  have hsub₂ : Space.mk ⁻¹' U₂ ⊆ O₂ := by
    rw [he₂]
    exact union_subset_union_right V₂ Set.sdiff_subset
  have hScov : S ⊆ O₁ ∪ O₂ := fun x hxS ↦ by
    rcases hcov (show (⟨x⟩ : Space hCH) ∈ Space.toMiller ⁻¹' S from hxS) with h1 | h2
    · exact Or.inl (hsub₁ h1)
    · exact Or.inr (hsub₂ h2)
  have hSne₁ : (S ∩ O₁).Nonempty := by
    obtain ⟨⟨x⟩, hxS, hxU⟩ := hne₁
    exact ⟨x, hxS, hsub₁ hxU⟩
  have hSne₂ : (S ∩ O₂).Nonempty := by
    obtain ⟨⟨x⟩, hxS, hxU⟩ := hne₂
    exact ⟨x, hxS, hsub₂ hxU⟩
  obtain ⟨x, hxS, hxO₁, hxO₂⟩ := hSc O₁ O₂ hO₁ hO₂ hScov hSne₁ hSne₂
  obtain ⟨y, ⟨hyS, hyO₁, hyO₂⟩, hyNotK⟩ :=
    (dense_compl_seqSet hCH).inter_open_nonempty (S ∩ (O₁ ∩ O₂)) (hSo.inter (hO₁.inter hO₂))
      ⟨x, hxS, hxO₁, hxO₂⟩
  have hyU₁ : (⟨y⟩ : Space hCH) ∈ U₁ := by
    change y ∈ Space.mk ⁻¹' U₁
    rw [he₁]
    exact hyO₁.elim Or.inl fun hw ↦ Or.inr ⟨hw, hyNotK⟩
  have hyU₂ : (⟨y⟩ : Space hCH) ∈ U₂ := by
    change y ∈ Space.mk ⁻¹' U₂
    rw [he₂]
    exact hyO₂.elim Or.inl fun hw ↦ Or.inr ⟨hw, hyNotK⟩
  exact ⟨⟨y⟩, hyS, hyU₁, hyU₂⟩

/-- `KModifiedMiller.Space hCH` is preconnected. -/
theorem preconnectedSpace (hCH : continuum.{0} = aleph 1) : PreconnectedSpace (Space hCH) := by
  let _ : ConnectedSpace MillerBiconnectedSet := MillerBiconnectedSet.connectedSpace hCH
  refine ⟨?_⟩
  have h := isPreconnected_preimage_of_isOpen (hCH := hCH) isOpen_univ isPreconnected_univ
  simpa using h

/-- `KModifiedMiller.Space hCH` is biconnected. -/
theorem biconnectedSpace (hCH : continuum.{0} = aleph 1) : BiconnectedSpace (Space hCH) := by
  let _ : PreconnectedSpace (Space hCH) := preconnectedSpace hCH
  exact (finer_miller_properties hCH (continuous_toMiller hCH)
    (toMiller_injective hCH) (toMiller_surjective hCH)).1

/-- `KModifiedMiller.Space hCH` is functionally Hausdorff. -/
theorem functionallyHausdorffSpace (hCH : continuum.{0} = aleph 1) :
    FunctionallyHausdorffSpace (Space hCH) := by
  let _ : PreconnectedSpace (Space hCH) := preconnectedSpace hCH
  exact (finer_miller_properties hCH (continuous_toMiller hCH)
    (toMiller_injective hCH) (toMiller_surjective hCH)).2.1

/-- `KModifiedMiller.Space hCH` is totally path disconnected. -/
theorem totallyPathDisconnectedSpace (hCH : continuum.{0} = aleph 1) :
    TotallyPathDisconnectedSpace (Space hCH) := by
  let _ : PreconnectedSpace (Space hCH) := preconnectedSpace hCH
  exact (finer_miller_properties hCH (continuous_toMiller hCH)
    (toMiller_injective hCH) (toMiller_surjective hCH)).2.2.1

/-- `KModifiedMiller.Space hCH` is not strongly connected. -/
theorem not_stronglyConnectedSpace (hCH : continuum.{0} = aleph 1) :
    ¬StronglyConnectedSpace (Space hCH) := by
  let _ : PreconnectedSpace (Space hCH) := preconnectedSpace hCH
  exact (finer_miller_properties hCH (continuous_toMiller hCH)
    (toMiller_injective hCH) (toMiller_surjective hCH)).2.2.2

/-- `KModifiedMiller.Space hCH` has no dispersion point. -/
theorem not_hasDispersionPoint (hCH : continuum.{0} = aleph 1) :
    ¬HasDispersionPoint (Space hCH) := by
  intro hd
  obtain ⟨p, hp⟩ := hd.exists_point
  let _ : BiconnectedSpace MillerBiconnectedSet := MillerBiconnectedSet.biconnectedSpace hCH
  let _ : Nontrivial MillerBiconnectedSet := MillerBiconnectedSet.nontrivial hCH
  have hcomp_conn : IsPreconnected ({p.toMiller}ᶜ : Set MillerBiconnectedSet) :=
    isPreconnected_compl_singleton_of_biconnected_not_dispersion
      (MillerBiconnectedSet.not_hasDispersionPoint hCH) p.toMiller
  have hpre : IsPreconnected ({p}ᶜ : Set (Space hCH)) := by
    have heq : Space.toMiller (hCH := hCH) ⁻¹' ({p.toMiller}ᶜ : Set MillerBiconnectedSet) =
        {p}ᶜ := by
      ext ⟨x⟩
      simp [Space.ext_iff]
    rw [← heq]
    exact isPreconnected_preimage_of_isOpen isOpen_compl_singleton hcomp_conn
  have hinf : Infinite MillerBiconnectedSet := by
    let _ : PreconnectedSpace MillerBiconnectedSet :=
      (MillerBiconnectedSet.connectedSpace hCH).toPreconnectedSpace
    exact infinite_of_t1_nontrivial_preconnected
  have hnt : ({p}ᶜ : Set (Space hCH)).Nontrivial := by
    have hinf' : Infinite (Space hCH) :=
      Infinite.of_surjective (Space.toMiller (hCH := hCH)) (toMiller_surjective hCH)
    exact (Set.finite_singleton p).infinite_compl.nontrivial
  obtain ⟨x, hx, y, hy, hxy⟩ := hnt
  exact hxy (hp ({p}ᶜ) subset_rfl hpre hx hy)

/-- `KModifiedMiller.Space hCH` is not regular: `Space.mk '' seqSet hCH` is closed and excludes
`⟨millerOffSeedPoint hCH⟩`, yet every pair of open neighbourhoods of the two meet. -/
theorem not_regularSpace (hCH : continuum.{0} = aleph 1) : ¬RegularSpace (Space hCH) := by
  intro hreg
  let p₀ : Space hCH := ⟨millerOffSeedPoint hCH⟩
  let K : Set (Space hCH) := Space.mk '' seqSet hCH
  have hK_cl : IsClosed K := by
    rw [← isOpen_compl_iff]
    refine ⟨∅, univ, isOpen_empty, isOpen_univ, ?_⟩
    ext x
    simp [K]
  have hp₀_notK : p₀ ∉ K := by
    rintro ⟨y, ⟨n, rfl⟩, heq⟩
    exact (annuli hCH).center_ne_base n
      (by simpa [annuli_base, p₀] using congrArg Space.toMiller heq)
  obtain ⟨C, hCnhds, hCcl, hCK⟩ :=
    exists_mem_nhds_isClosed_subset (hK_cl.isOpen_compl.mem_nhds hp₀_notK)
  obtain ⟨U, hUC, hUo, hp₀U⟩ := mem_nhds_iff.mp hCnhds
  obtain ⟨V₁, V₂, hV₁, hV₂, hUeq⟩ := isOpen_iff.mp hUo
  obtain ⟨W₁, W₂, hW₁, hW₂, hVeq⟩ := isOpen_iff.mp hCcl.isOpen_compl
  have hp₀V : millerOffSeedPoint hCH ∈ V₁ ∪ V₂ := by
    have hmem : millerOffSeedPoint hCH ∈ V₁ ∪ (V₂ \ seqSet hCH) := hUeq ▸ hp₀U
    exact hmem.elim Or.inl fun h ↦ Or.inr h.1
  have hKW₁ : seqSet hCH ⊆ W₁ := by
    intro y hy
    have hyC : (⟨y⟩ : Space hCH) ∈ Cᶜ := fun h ↦ hCK h ⟨y, hy, rfl⟩
    have hmem : y ∈ W₁ ∪ (W₂ \ seqSet hCH) := hVeq ▸ hyC
    exact hmem.elim id fun h ↦ (h.2 hy).elim
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((annuli hCH).tendsto_center.eventually ((hV₁.union hV₂).mem_nhds
      (by simpa [annuli_base] using hp₀V)))
  have hN_V : (annuli hCH).center N ∈ V₁ ∪ V₂ := hN N le_rfl
  have hN_W₁ : (annuli hCH).center N ∈ W₁ := hKW₁ ⟨N, rfl⟩
  obtain ⟨y, ⟨hyV, hyW₁⟩, hyNotK⟩ :=
    (dense_compl_seqSet hCH).inter_open_nonempty ((V₁ ∪ V₂) ∩ W₁) ((hV₁.union hV₂).inter hW₁)
      ⟨(annuli hCH).center N, hN_V, hN_W₁⟩
  have hyU : (⟨y⟩ : Space hCH) ∈ U := by
    change y ∈ Space.mk ⁻¹' U
    rw [hUeq]
    exact hyV.elim Or.inl fun h ↦ Or.inr ⟨h, hyNotK⟩
  have hyVc : (⟨y⟩ : Space hCH) ∈ Cᶜ := by
    change y ∈ Space.mk ⁻¹' Cᶜ
    rw [hVeq]
    exact Or.inl hyW₁
  exact hyVc (hUC hyU)

/-- Off `⟨millerOffSeedPoint hCH⟩`, `KModifiedMiller.Space hCH` is homeomorphic to the open
metrizable subspace `{y : MillerBiconnectedSet // y ≠ millerOffSeedPoint hCH}`. -/
def complBaseHomeomorph (hCH : continuum.{0} = aleph 1) :
    {x : Space hCH // x ≠ ⟨millerOffSeedPoint hCH⟩} ≃ₜ
      {y : MillerBiconnectedSet // y ≠ millerOffSeedPoint hCH} where
  toFun x := ⟨x.val.toMiller, fun h ↦ x.property (Space.ext h)⟩
  invFun y := ⟨⟨y.val⟩, fun h ↦ y.property (congrArg Space.toMiller h)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := ((continuous_toMiller hCH).comp continuous_subtype_val).subtype_mk _
  continuous_invFun := by
    refine continuous_induced_rng.mpr (continuous_def.mpr fun U hU ↦ ?_)
    obtain ⟨V, W, hV, hW, hUeq⟩ := isOpen_iff.mp hU
    have hKcl : IsClosed (insert (millerOffSeedPoint hCH) (seqSet hCH)) := by
      simpa [annuli_base, seqSet] using
        ((annuli hCH).tendsto_center.isCompact_insert_range).isClosed
    have hsub : (fun y : {y : MillerBiconnectedSet // y ≠ millerOffSeedPoint hCH} ↦
        (⟨y.val⟩ : Space hCH)) ⁻¹' U =
        Subtype.val ⁻¹' (V ∪ (W \ insert (millerOffSeedPoint hCH) (seqSet hCH))) := by
      ext ⟨y, hy⟩
      change y ∈ Space.mk ⁻¹' U ↔ y ∈ V ∪ (W \ insert (millerOffSeedPoint hCH) (seqSet hCH))
      rw [hUeq]
      simp [mem_insert_iff, hy]
    change IsOpen ((fun y : {y : MillerBiconnectedSet // y ≠ millerOffSeedPoint hCH} ↦
      (⟨y.val⟩ : Space hCH)) ⁻¹' U)
    rw [hsub]
    exact (hV.union (hW.sdiff hKcl)).preimage continuous_subtype_val

/-- `KModifiedMiller.Space hCH` is countably metacompact: removing the single point
`⟨millerOffSeedPoint hCH⟩` leaves an open metrizable subspace. -/
theorem countablyMetacompactSpace (hCH : continuum.{0} = aleph 1) :
    CountablyMetacompactSpace (Space hCH) := by
  let _ : FunctionallyHausdorffSpace (Space hCH) := functionallyHausdorffSpace hCH
  let p₀ : Space hCH := ⟨millerOffSeedPoint hCH⟩
  let O : Set (Space hCH) := {p₀}ᶜ
  have hO : IsOpen O := isOpen_compl_singleton
  have hcmO : CountablyMetacompactSpace O := by
    let e : O ≃ₜ {y : MillerBiconnectedSet // y ≠ millerOffSeedPoint hCH} :=
      complBaseHomeomorph hCH
    exact (Homeomorph.countablyMetacompactSpace_iff e).mpr inferInstance
  have hK : IsCountablyCompact Oᶜ := by
    have heq : Oᶜ = {p₀} := compl_compl {p₀}
    rw [heq]
    exact isCompact_singleton.isCountablyCompact
  exact countablyMetacompactSpace_of_open_of_countablyCompact_compl hO hK

end KModifiedMiller

end TopologyByExample.S2MillerRefinements
