/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.NoThreeGeodesics
import LeanPool.LPPCommonDirection.LPP_Foundations.Model.LastPassage.Outgoing
import LeanPool.LPPCommonDirection.LPP_Foundations.Model.LastPassage.Axes
import LeanPool.LPPCommonDirection.LPP_Foundations.Model.LastPassage.OptimalSplit
import LeanPool.LPPCommonDirection.LPP_Foundations.Model.Paths.HorizontalFirst
import LeanPool.LPPCommonDirection.LPP_Foundations.Model.Paths.WeightConcat
import LeanPool.LPPCommonDirection.GeodesicGeometry.Geometry.SignedCocyclePaths
import LeanPool.LPPCommonDirection.LPP_Foundations.Model.Paths.UpRightRay
import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.PassageCrossing
public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.PathTransport
import Mathlib.Tactic
public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.SignedPathSteps
import LeanPool.LPPCommonDirection.LPP_Foundations.Model.LastPassage.Swap

/-!
# Passage comparisons for finite competition cuts

Passage differences order the colors along each antidiagonal and locate the finite competition
cut. Finite-path uniqueness makes the comparisons strict for maximizing paths with a prescribed
first step. This supports Remark 4.4(1) of *Geodesics with a common direction in the planar
corner growth model*.
-/

@[expose] public section

open Filter LPPDifferentiability LPP.Busemann
open scoped NNReal Topology LPP.NoThreeGeodesics

namespace LPP.NoThreeGeodesics

/-- Supporting Remark 4.4(1): the first-coordinate displacement of an up-right ray stays between
zero and its elapsed number of steps. -/
theorem ray_horizontal_displacement_bound
    (u : Lattice) (π : ℕ → Lattice) (hStart : π 0 = u)
    (hRay : IsUpRightRay π) (n : ℕ) :
    0 ≤ (π (n + 1)).1 - u.1 ∧
      (π (n + 1)).1 - u.1 ≤ ((n + 1 : ℕ) : ℤ) := by
  have hMono := hRay.monotone (Nat.zero_le (n + 1))
  rw [hStart] at hMono
  have hLevel := hRay.level (n + 1)
  rw [hStart] at hLevel
  have hMono₁ : u.1 ≤ (π (n + 1)).1 := hMono.1
  have hMono₂ : u.2 ≤ (π (n + 1)).2 := hMono.2
  constructor <;> omega

/-- Supporting Remark 4.4(1): neighboring dense-direction rays squeeze the first normalized
coordinate of the finite interface cut; the half-step and root-level errors vanish after
normalization. -/
theorem normalized_interface_first_tendsto_of_cut_squeeze
    (ω : WeightEnvironment) (u : Lattice) (c : ℝ)
    (hLower : ∀ a < c, ∃ r : ℕ → ℕ,
      (∀ᶠ n : ℕ in atTop, r n ≤ competitionCutIndex ω u n) ∧
        ∀ᶠ n : ℕ in atTop, a < (r n : ℝ) / ((n + 1 : ℕ) : ℝ))
    (hUpper : ∀ (b : ℝ), c < b → ∃ s : ℕ → ℕ,
      (∀ n, s n ≤ n + 1) ∧
        (∀ᶠ n : ℕ in atTop, competitionCutIndex ω u n < s n) ∧
        ∀ᶠ n : ℕ in atTop, (s n : ℝ) / ((n + 1 : ℕ) : ℝ) < b) :
    Tendsto (fun n => (normalizedCompetitionInterface ω u n).1)
      atTop (𝓝 c) := by
  apply tendsto_order.2
  constructor
  · intro a hac
    let a' := (a + c) / 2
    let δ := a' - a
    have ha' : a < a' := by dsimp [a']; linarith
    have ha'c : a' < c := by dsimp [a']; linarith
    obtain ⟨r, hCutLo, hRatio⟩ := hLower a' ha'c
    have hSmall : ∀ᶠ n : ℕ in atTop,
        -δ / 2 < ((u.1 : ℝ) + 1 / 2) / (n : ℝ) := by
      have hδ : 0 < δ := by dsimp [δ]; linarith
      have hlim := tendsto_const_div_atTop_nhds_zero_nat
        ((u.1 : ℝ) + 1 / 2)
      exact hlim.eventually (Ioi_mem_nhds (by linarith : -δ / 2 < 0))
    filter_upwards [hRatio, hCutLo, hSmall, eventually_gt_atTop (0 : ℕ)]
      with n hR hCut hErr hn
    have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hProxy : ((u.1 : ℝ) + (r n : ℝ) + 1 / 2) / (n : ℝ) ≤
        (normalizedCompetitionInterface ω u n).1 := by
      simp only [normalizedCompetitionInterface, competitionInterface]
      apply (div_le_div_iff_of_pos_right hnR).2
      have hCutReal : (r n : ℝ) ≤ (competitionCutIndex ω u n : ℝ) := by
        exact_mod_cast hCut
      linarith
    have hFormula : ((u.1 : ℝ) + (r n : ℝ) + 1 / 2) / (n : ℝ) =
        (r n : ℝ) / ((n + 1 : ℕ) : ℝ) +
          (r n : ℝ) / ((n : ℝ) * ((n + 1 : ℕ) : ℝ)) +
          ((u.1 : ℝ) + 1 / 2) / (n : ℝ) := by
      have hn0 : (n : ℝ) ≠ 0 := hnR.ne'
      have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      push_cast
      field_simp [hn0, hn1]
      ring_nf
    have hNonneg : 0 ≤ (r n : ℝ) / ((n : ℝ) * ((n + 1 : ℕ) : ℝ)) := by
      positivity
    rw [hFormula] at hProxy
    linarith
  · intro b hcb
    let b' := (c + b) / 2
    let δ := b - b'
    have hcb' : c < b' := by dsimp [b']; linarith
    have hb'b : b' < b := by dsimp [b']; linarith
    obtain ⟨s, hsBound, hCutHi, hRatio⟩ := hUpper b' hcb'
    have hSmall : ∀ᶠ n : ℕ in atTop,
        (1 + |(u.1 : ℝ) - 1 / 2|) / (n : ℝ) < δ / 2 := by
      have hδ : 0 < δ := by dsimp [δ]; linarith
      have hlim := tendsto_const_div_atTop_nhds_zero_nat
        (1 + |(u.1 : ℝ) - 1 / 2|)
      exact hlim.eventually (Iio_mem_nhds (by linarith : 0 < δ / 2))
    filter_upwards [hRatio, hCutHi, hSmall, eventually_gt_atTop (0 : ℕ)]
      with n hR hCut hErr hn
    have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hn1R : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have hsCast : (s n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast hsBound n
    have hExtra : (s n : ℝ) / ((n : ℝ) * ((n + 1 : ℕ) : ℝ)) ≤
        1 / (n : ℝ) := by
      rw [div_le_iff₀ (mul_pos hnR hn1R)]
      have hCancel : (1 / (n : ℝ)) *
          ((n : ℝ) * ((n + 1 : ℕ) : ℝ)) = ((n + 1 : ℕ) : ℝ) := by
        field_simp [hnR.ne']
      rw [hCancel]
      exact hsCast
    have hProxy : (normalizedCompetitionInterface ω u n).1 ≤
        ((u.1 : ℝ) + (s n : ℝ) - 1 / 2) / (n : ℝ) := by
      simp only [normalizedCompetitionInterface, competitionInterface]
      apply (div_le_div_iff_of_pos_right hnR).2
      have hCutOne : competitionCutIndex ω u n + 1 ≤ s n := Nat.succ_le_of_lt hCut
      have hCutReal : (competitionCutIndex ω u n : ℝ) + 1 ≤ (s n : ℝ) := by
        exact_mod_cast hCutOne
      linarith
    have hFormula : ((u.1 : ℝ) + (s n : ℝ) - 1 / 2) / (n : ℝ) =
        (s n : ℝ) / ((n + 1 : ℕ) : ℝ) +
          (s n : ℝ) / ((n : ℝ) * ((n + 1 : ℕ) : ℝ)) +
          ((u.1 : ℝ) - 1 / 2) / (n : ℝ) := by
      have hn0 : (n : ℝ) ≠ 0 := hnR.ne'
      have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      push_cast
      field_simp [hn0, hn1]
      ring_nf
    have hConst : ((u.1 : ℝ) - 1 / 2) ≤ |(u.1 : ℝ) - 1 / 2| := le_abs_self _
    rw [hFormula] at hProxy
    have hErr' : (s n : ℝ) / ((n : ℝ) * ((n + 1 : ℕ) : ℝ)) +
        ((u.1 : ℝ) - 1 / 2) / (n : ℝ) ≤
          (1 + |(u.1 : ℝ) - 1 / 2|) / (n : ℝ) := by
      have hConstDiv := (div_le_div_iff_of_pos_right hnR).2 hConst
      calc
        _ ≤ 1 / (n : ℝ) + |(u.1 : ℝ) - 1 / 2| / (n : ℝ) :=
          add_le_add hExtra hConstDiv
        _ = (1 + |(u.1 : ℝ) - 1 / 2|) / (n : ℝ) := by ring
    linarith

/-- Supporting Remark 4.4(1): a one-step horizontal prefix collects only its starting weight. -/
theorem horizontalFirst_one_weight (ω : WeightEnvironment) (u : Lattice) :
    pathWeight ω (horizontalFirst u (1, 0)) = ω u := by
  rw [pathWeight_horizontal]
  simp

/-- Supporting Remark 4.4(1): transporting a path across equal displacements preserves its
vertices. -/
theorem transportedPath_vertex
    {u : Lattice} {d e : ℕ × ℕ} (h : d = e)
    (p : LPPDifferentiability.Path u d)
    (i : Fin (e.1 + e.2 + 1)) :
    (h ▸ p).vertex i = p.vertex
      (Fin.cast (congrArg Nat.succ
        (congrArg (fun z : ℕ × ℕ => z.1 + z.2) h).symm) i) := by
  rw [pathCast_vertex h p i]
  congr 1
  apply Fin.ext
  cases h
  rfl

/-- Supporting Remark 4.4(1): displacement casts preserve the first non-root path vertex. -/
theorem transportedPath_firstVertex
    {u : Lattice} {d e : ℕ × ℕ} (h : d = e)
    (hd : 0 < d.1 + d.2) (p : LPPDifferentiability.Path u d) :
    (h ▸ p).vertex
        (Fin.cast (congrArg Nat.succ
          (congrArg (fun z : ℕ × ℕ => z.1 + z.2) h))
          (⟨1, by omega⟩ : Fin (d.1 + d.2 + 1))) =
      p.vertex ⟨1, by omega⟩ := by
  rw [transportedPath_vertex h p]
  congr 1

/-- Supporting Remark 4.4(1): the east-child passage at an interior interface target is reachable.
-/
theorem passageTo_competitionTarget_east
    (ω : WeightEnvironment) (u : Lattice) (N j : ℕ)
    (hj : 0 < j) :
    passageTo ω (u + e₁) (competitionTarget u N j) =
      lastPassage ω (u + e₁) (j - 1, N - j) := by
  have hreach : u + e₁ ≤ competitionTarget u N j := by
    constructor <;> simp [competitionTarget, latticeEast]; omega
  have hdisp : natDisplacement (u + e₁) (competitionTarget u N j) =
      (j - 1, N - j) := by
    symm
    apply natDisplacement_unique
      (u + e₁) (competitionTarget u N j) (j - 1, N - j) ?_ hreach
    apply Prod.ext <;> simp [competitionTarget, latticeEast]; omega
  simp [passageTo, hreach, hdisp]

/-- Supporting Remark 4.4(1): the north-child passage at an interior interface target is
reachable. -/
theorem passageTo_competitionTarget_north
    (ω : WeightEnvironment) (u : Lattice) (N j : ℕ)
    (hjN : j < N) :
    passageTo ω (u + e₂) (competitionTarget u N j) =
      lastPassage ω (u + e₂) (j, N - j - 1) := by
  have hreach : u + e₂ ≤ competitionTarget u N j := by
    constructor <;> simp [competitionTarget, latticeNorth]; omega
  have hdisp : natDisplacement (u + e₂) (competitionTarget u N j) =
      (j, N - j - 1) := by
    symm
    apply natDisplacement_unique
      (u + e₂) (competitionTarget u N j) (j, N - j - 1) ?_ hreach
    apply Prod.ext <;> simp [competitionTarget, latticeNorth]; omega
  simp [passageTo, hreach, hdisp]

/-- Supporting Remark 4.4(1): crossing increments are differences of the total child passages. -/
theorem reachablePassageDifference_eq_passageTo_sub
    (ω : WeightEnvironment) (x y v : Lattice)
    (hx : x ≤ v) (hy : y ≤ v) :
    reachablePassageDifference ω x y v = passageTo ω x v - passageTo ω y v := by
  simp [reachablePassageDifference, passageTo, hx, hy, orderedPassage,
    natDisplacement]

/-- Supporting Remark 4.4(1): the color difference is the north crossing increment minus east
increment. -/
theorem competitionTarget_delta_eq_crossing_delta
    (ω : WeightEnvironment) (u : Lattice) (N j : ℕ)
    (hj : 0 < j) (hjN : j < N) :
    passageTo ω (u + e₁) (competitionTarget u N j) -
        passageTo ω (u + e₂) (competitionTarget u N j) =
      reachablePassageDifference ω u (u + e₂) (competitionTarget u N j) -
        reachablePassageDifference ω u (u + e₁) (competitionTarget u N j) := by
  have hroot : u ≤ competitionTarget u N j := by
    constructor <;> simp [competitionTarget]
  have heast : u + e₁ ≤ competitionTarget u N j := by
    constructor <;> simp [competitionTarget, latticeEast]; omega
  have hnorth : u + e₂ ≤ competitionTarget u N j := by
    constructor <;> simp [competitionTarget, latticeNorth]; omega
  have hrootEq : reachablePassageDifference ω u (u + e₁)
      (competitionTarget u N j) =
      passageTo ω u (competitionTarget u N j) -
        passageTo ω (u + e₁) (competitionTarget u N j) :=
    reachablePassageDifference_eq_passageTo_sub ω u (u + e₁)
      (competitionTarget u N j) hroot heast
  have hnorthEq : reachablePassageDifference ω u (u + e₂)
      (competitionTarget u N j) =
      passageTo ω u (competitionTarget u N j) -
        passageTo ω (u + e₂) (competitionTarget u N j) :=
    reachablePassageDifference_eq_passageTo_sub ω u (u + e₂)
      (competitionTarget u N j) hroot hnorth
  rw [hrootEq, hnorthEq]
  ring

/-- Supporting Remark 4.4(1): crossing makes the color difference nondecreasing along an
antidiagonal. -/
theorem competitionTarget_delta_mono
    (ω : WeightEnvironment) (u : Lattice) (N k j : ℕ)
    (hk : 0 < k) (hkN : k < N) (hj : 0 < j) (hjN : j < N)
    (hkj : k ≤ j) :
    passageTo ω (u + e₁) (competitionTarget u N k) -
        passageTo ω (u + e₂) (competitionTarget u N k) ≤
      passageTo ω (u + e₁) (competitionTarget u N j) -
        passageTo ω (u + e₂) (competitionTarget u N j) := by
  have hvk : u + e₁ ≤ competitionTarget u N k := by
    constructor <;> simp [competitionTarget, latticeEast]; omega
  have hvj : u + e₁ ≤ competitionTarget u N j := by
    constructor <;> simp [competitionTarget, latticeEast]; omega
  have hnk : u + e₂ ≤ competitionTarget u N k := by
    constructor <;> simp [competitionTarget, latticeNorth]; omega
  have hnj : u + e₂ ≤ competitionTarget u N j := by
    constructor <;> simp [competitionTarget, latticeNorth]; omega
  have horder :
      (competitionTarget u N k).1 ≤ (competitionTarget u N j).1 ∧
        (competitionTarget u N j).2 ≤ (competitionTarget u N k).2 := by
    constructor <;> simp [competitionTarget] <;> omega
  have hEast := Proof.lastPassage_crossing_east ω u (competitionTarget u N k)
    (competitionTarget u N j) horder hvk hvj
  have hNorth := Proof.lastPassage_crossing_north ω u (competitionTarget u N k)
    (competitionTarget u N j) horder hnk hnj
  rw [competitionTarget_delta_eq_crossing_delta ω u N k hk hkN,
    competitionTarget_delta_eq_crossing_delta ω u N j hj hjN]
  linarith

/-- Supporting Remark 4.4(1): a north-colored target lies at or left of the finite cut. -/
theorem competitionCutIndex_ge_of_north_comparison
    (ω : WeightEnvironment) (u : Lattice) (n k : ℕ)
    (hk : k < n + 1)
    (hcolor : passageTo ω (u + e₁) (competitionTarget u (n + 1) k) ≤
      passageTo ω (u + e₂) (competitionTarget u (n + 1) k)) :
    k ≤ competitionCutIndex ω u n := by
  unfold competitionCutIndex
  simpa only [id_eq] using
    (Finset.le_sup (f := id) (b := k)
      (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk, Or.inr hcolor⟩))

/-- Supporting Remark 4.4(1): an east-colored target lies strictly right of the finite cut. -/
theorem competitionCutIndex_lt_of_east_comparison
    (ω : WeightEnvironment) (u : Lattice) (N k : ℕ)
    (hk : 0 < k) (hkN : k < N)
    (hcolor : passageTo ω (u + e₂) (competitionTarget u N k) <
      passageTo ω (u + e₁) (competitionTarget u N k)) :
    competitionCutIndex ω u (N - 1) < k := by
  have hsup :
      ((Finset.range N).filter (fun j => j = 0 ∨
        passageTo ω (u + e₁) (competitionTarget u N j) ≤
          passageTo ω (u + e₂) (competitionTarget u N j))).sup id ≤ k - 1 := by
    apply Finset.sup_le
    intro j hj
    change j ≤ k - 1
    rcases Finset.mem_filter.mp hj with ⟨hjrange, hjcolor⟩
    have hjN : j < N := Finset.mem_range.mp hjrange
    rcases hjcolor with hzero | hcolorJ
    · omega
    · by_cases hz : j = 0
      · omega
      · have hjpos : 0 < j := Nat.pos_of_ne_zero hz
        by_contra hnot
        have hkj : k ≤ j := by omega
        have hmono := competitionTarget_delta_mono ω u N k j
          hk hkN hjpos hjN hkj
        have hkDelta : 0 <
            passageTo ω (u + e₁) (competitionTarget u N k) -
              passageTo ω (u + e₂) (competitionTarget u N k) := by linarith
        have hjDelta :
            passageTo ω (u + e₁) (competitionTarget u N j) -
              passageTo ω (u + e₂) (competitionTarget u N j) ≤ 0 := by linarith
        have : False := by linarith [hmono, hkDelta, hjDelta]
        exact this.elim
  rw [competitionCutIndex]
  change ((Finset.range ((N - 1) + 1)).filter (fun j => j = 0 ∨
      passageTo ω (u + e₁) (competitionTarget u ((N - 1) + 1) j) ≤
        passageTo ω (u + e₂) (competitionTarget u ((N - 1) + 1) j))).sup id < k
  have hN : (N - 1) + 1 = N := by omega
  rw [hN]
  omega

/-- Supporting Remark 4.4(1): finite uniqueness makes a north-starting maximizer strictly
north-colored. -/
theorem north_first_forces_strict_child_passage
    (ω : WeightEnvironment) (u : Lattice) (k l : ℕ)
    (p : LPPDifferentiability.Path u (1 + k, 1 + l))
    (hp : pathWeight ω p = lastPassage ω u (1 + k, 1 + l))
    (hinj : Function.Injective
      (fun q : LPPDifferentiability.Path u (1 + k, 1 + l) => pathWeight ω q))
    (hfirst : p.vertex ⟨1, by omega⟩ = u + e₂) :
    lastPassage ω (u + e₁) (k, 1 + l) <
      lastPassage ω (u + e₂) (1 + k, l) := by
  let i : Fin ((1 + k) + (1 + l) + 1) := ⟨1, by omega⟩
  have hfirst' : p.vertex i = u + e₂ := hfirst
  have hfirstX : (p.vertex i).1 = u.1 := by
    have h := congrArg Prod.fst hfirst'
    simpa [latticeNorth] using h
  have hfirstY : (p.vertex i).2 = u.2 + 1 := by
    have h := congrArg Prod.snd hfirst'
    simpa [latticeNorth] using h
  have hsplit : p.splitDisplacement i = (0, 1) := by
    apply Prod.ext
    · have h := p.splitDisplacement_fst_cast i
      rw [hfirstX] at h
      omega
    · have h := p.splitDisplacement_snd_cast i
      rw [hfirstY] at h
      omega
  have hsplitRoot := p.lastPassage_eq_split_of_maximizing ω hp i
  rw [hsplit] at hsplitRoot
  have hroot : lastPassage ω u (1 + k, 1 + l) =
      ω u + lastPassage ω (u + e₂) (1 + k, l) := by
    rw [lastPassage_vertical_one] at hsplitRoot
    simpa [hfirst', latticeNorth, Nat.add_comm] using hsplitRoot
  have hrec : lastPassage ω u (1 + k, 1 + l) =
      ω u + max (lastPassage ω (u + e₁) (k, 1 + l))
        (lastPassage ω (u + e₂) (1 + k, l)) := by
    simpa [Nat.add_comm] using lastPassage_outgoing_succ_succ ω u k l
  have hELe : lastPassage ω (u + e₁) (k, 1 + l) ≤
      lastPassage ω (u + e₂) (1 + k, l) := by
    have hmax : max (lastPassage ω (u + e₁) (k, 1 + l))
        (lastPassage ω (u + e₂) (1 + k, l)) =
          lastPassage ω (u + e₂) (1 + k, l) := by
      linarith [hroot, hrec]
    exact (max_eq_right_iff).mp hmax
  by_contra hnot
  have hback : lastPassage ω (u + e₂) (1 + k, l) ≤
      lastPassage ω (u + e₁) (k, 1 + l) := le_of_not_gt hnot
  have htie : lastPassage ω (u + e₁) (k, 1 + l) =
      lastPassage ω (u + e₂) (1 + k, l) := le_antisymm hELe hback
  obtain ⟨q, hq⟩ := exists_pathWeight_eq_lastPassage ω (u + e₁) (k, 1 + l)
  have hdisp : (1, 0) + (k, 1 + l) = (1 + k, 1 + l) := by
    ext <;> simp [Nat.add_comm]
  let qEast : LPPDifferentiability.Path u (1 + k, 1 + l) :=
    hdisp ▸ (horizontalFirst u (1, 0)).concat q
  have hqEastWeight : pathWeight ω qEast = lastPassage ω u (1 + k, 1 + l) := by
    calc
      pathWeight ω qEast = pathWeight ω (horizontalFirst u (1, 0)) +
          pathWeight ω q := by
        calc
          pathWeight ω qEast = pathWeight ω
              ((horizontalFirst u (1, 0)).concat q) :=
            pathCast_weight ω hdisp _
          _ = pathWeight ω (horizontalFirst u (1, 0)) + pathWeight ω q :=
            pathWeight_concat ω _ _
      _ = ω u + lastPassage ω (u + e₁) (k, 1 + l) := by
        rw [horizontalFirst_one_weight, hq]
      _ = ω u + lastPassage ω (u + e₂) (1 + k, l) := by rw [htie]
      _ = lastPassage ω u (1 + k, 1 + l) := hroot.symm
  have hpEq : pathWeight ω p = pathWeight ω qEast := hp.trans hqEastWeight.symm
  have hpPathEq : p = qEast := hinj hpEq
  have hqFirst : qEast.vertex i = u + e₁ := by
    change (hdisp ▸ (horizontalFirst u (1, 0)).concat q).vertex i = _
    rw [transportedPath_vertex hdisp ((horizontalFirst u (1, 0)).concat q) i]
    have hi : Fin.cast (congrArg Nat.succ
          (congrArg (fun z : ℕ × ℕ => z.1 + z.2) hdisp).symm) i =
            (⟨1, by
              simp only [Prod.fst_add, Prod.snd_add, Nat.zero_add]
              omega⟩ : Fin (((1, 0) + (k, 1 + l)).1 +
              ((1, 0) + (k, 1 + l)).2 + 1)) := by
      apply Fin.ext
      simp only [Fin.val_cast, i]
    rw [hi]
    change Path.concatVertex (horizontalFirst u (1, 0)) q
      (⟨1, by
        simp only [Prod.fst_add, Prod.snd_add, Nat.zero_add]
        omega⟩ : Fin (((1, 0) + (k, 1 + l)).1 +
        ((1, 0) + (k, 1 + l)).2 + 1)) = u + e₁
    have h := Path.concatVertex_left (horizontalFirst u (1, 0)) q
      (⟨1, by norm_num⟩ : Fin (1 + 0 + 1))
    calc
      _ = (u.1 + 1, u.2) := by simpa [horizontalFirst] using h
      _ = u + e₁ := by
        apply Prod.ext
        · simp [latticeEast]
        · simp [latticeEast]
  have hstepEq := congrArg
    (fun r : LPPDifferentiability.Path u (1 + k, 1 + l) => r.vertex i) hpPathEq
  rw [hfirst', hqFirst] at hstepEq
  have hcoord := congrArg Prod.snd hstepEq
  simp [latticeEast, latticeNorth] at hcoord

/-- Supporting Remark 4.4(1): finite uniqueness makes an east-starting maximizer strictly
east-colored. -/
theorem east_first_forces_strict_child_passage
    (ω : WeightEnvironment) (u : Lattice) (k l : ℕ)
    (p : LPPDifferentiability.Path u (1 + k, 1 + l))
    (hp : pathWeight ω p = lastPassage ω u (1 + k, 1 + l))
    (hinj : Function.Injective
      (fun q : LPPDifferentiability.Path u (1 + k, 1 + l) => pathWeight ω q))
    (hfirst : p.vertex ⟨1, by omega⟩ = u + e₁) :
    lastPassage ω (u + e₂) (1 + k, l) <
      lastPassage ω (u + e₁) (k, 1 + l) := by
  -- Reflect the same endpoint path type, keeping its finite-index casts.
  let ωSwap : WeightEnvironment := fun z => ω z.swap
  have hWeight (q : LPPDifferentiability.Path u (1 + k, 1 + l)) :
      pathWeight ωSwap q.swap = pathWeight ω q := by
    simpa only [ωSwap, Prod.swap_swap] using pathWeight_swap ωSwap q
  have hPassage : lastPassage ωSwap u.swap (1 + l, 1 + k) =
      lastPassage ω u (1 + k, 1 + l) := by
    simpa [ωSwap, Prod.swap] using
      lastPassage_swap ωSwap u (1 + k, 1 + l)
  have hMax : pathWeight ωSwap p.swap =
      lastPassage ωSwap u.swap (1 + l, 1 + k) := by
    rw [hWeight, hPassage]
    exact hp
  have hInjective : Function.Injective
      (fun q : LPPDifferentiability.Path u.swap (1 + l, 1 + k) => pathWeight ωSwap q) := by
    intro q r hWeights
    have hReflected : pathWeight ω q.swap = pathWeight ω r.swap := by
      simpa only [pathWeight_swap, ωSwap] using hWeights
    have hSame := congrArg (fun q : LPPDifferentiability.Path u (1 + k, 1 + l) => q.swap)
      (hinj hReflected)
    simpa only [Path.swap_swap] using hSame
  have hFirst : p.swap.vertex ⟨1, by change 1 < (1 + l) + (1 + k) + 1; omega⟩ = u.swap + e₂ := by
    rw [Path.swap_vertex]
    have hIndex : Fin.cast (congrArg Nat.succ
        (Nat.add_comm (1 + l) (1 + k)))
        (⟨1, by omega⟩ : Fin ((1 + l) + (1 + k) + 1)) =
        (⟨1, by omega⟩ : Fin ((1 + k) + (1 + l) + 1)) := by
      apply Fin.ext
      rfl
    rw [hIndex, hfirst]
    rfl
  have hNorth := north_first_forces_strict_child_passage
    ωSwap u.swap l k p.swap hMax hInjective hFirst
  -- Reflection exchanges the two child passages.
  have hEast : lastPassage ωSwap (u.swap + e₁) (l, 1 + k) =
      lastPassage ω (u + e₂) (1 + k, l) := by
    simpa [ωSwap, Prod.swap, latticeEast, latticeNorth]
      using lastPassage_swap ωSwap (u + e₂) (1 + k, l)
  have hNorthPassage : lastPassage ωSwap (u.swap + e₂) (1 + l, k) =
      lastPassage ω (u + e₁) (k, 1 + l) := by
    simpa [ωSwap, Prod.swap, latticeEast, latticeNorth]
      using lastPassage_swap ωSwap (u + e₁) (k, 1 + l)
  rw [hEast, hNorthPassage] at hNorth
  exact hNorth

end LPP.NoThreeGeodesics
