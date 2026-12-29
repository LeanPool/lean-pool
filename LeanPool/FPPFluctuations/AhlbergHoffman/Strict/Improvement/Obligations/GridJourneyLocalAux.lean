/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Access
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CrossingTripLocalAux
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.GridJourneyLocalAuxBasic

/-!
# Helpers for `gridJourney_local`: the grid journey is a function of four window records

Source: Part V, Section 7.1. The grid journey excess (`gridJourneyExcess`, Core/Access) is read off
the walks of the four grid
roads `A_j`, `B_i`, `B_{i'}`, `A_{j'}` (labels `(false, j)`, `(true, i)`, `(true, i')`, `(false,
j')`): the three canonical
crossings `(A_j, B_i)`, `(A_j, B_{i'})`, `(A_{j'}, B_{i'})` and the two forward excesses along `A_j`
and `B_{i'}`.

* `crossingVertex_eq_of_agree`: if the walks of the two copies in a second world reindex those of
the first on windows
  containing the levels within one unit of the crossing parameters, the canonical crossing vertex is
  carried by the
  reindexings (`crossingIdx_shift`).
* `forward_reindex`: the forward excess between two occurrences with levels in a window is carried
by the reindexing.
* `gridJourneyExcess_eq_of_agree`: with four such agreements, the journey excess is the same in both
worlds.
* `gridJourneyExcess_mergeWorld_eq`: if the radius-`11` tubes of the four grid roads over arbitrary
windows miss `I`, the
  journey excess of `mergeWorld I x y` is that of `y`, for a world `y` in which the four walks track
  their lines.
-/

@[expose] public section

open MeasureTheory Set
open AhlbergHoffman.Strict.R415.P1
open AhlbergHoffman.Strict.Improvement.CopyWindowLocal
open AhlbergHoffman.Strict.Improvement.CrossingTripLocal
open AhlbergHoffman.Strict.Improvement.CommonPointExistsAux

namespace AhlbergHoffman.Strict.Improvement.GridJourneyLocalAux

variable {P : Measure Config} [IsProbabilityMeasure P] {μ : PlaneNorm} {f : FlatFace μ}
  {g : RoadGeometry f} {n : ℕ+} {Λ : Type}

/-- `12 r < 1` for the tracking radius `r = s / 1000`. -/
theorem twelve_mul_lt_one (g : RoadGeometry f) : 12 * ((g.s : ℝ) / 1000) < 1 := by
  have := s_lt' g
  linarith

/-- The canonical crossing vertex of two copies is carried by reindexings of their walks that agree
on windows of levels
containing the levels within one unit of the crossing parameters. -/
theorem crossingVertex_eq_of_agree (π : RoadPair P g n) (cA cB : RoadCopy Λ) (o : Plane)
    {x x' : World π.U Λ} {AA BA AB BB : ℝ} {κA κB : ℤ}
    (hκA : WindowAgree (copyWalk π cA x) (copyWalk π cA x') x.1 x'.1 AA BA κA)
    (hκB : WindowAgree (copyWalk π cB x) (copyWalk π cB x') x.1 x'.1 AB BB κB)
    (hA1 : AA ≤ copyParameterAt g n cA o - 1) (hA2 : copyParameterAt g n cA o + 1 < BA)
    (hB1 : AB ≤ copyParameterAt g n cB o - 1) (hB2 : copyParameterAt g n cB o + 1 < BB) :
    crossingVertex π cA cB o x' =
      (crossingVertex π cA cB o x).map (fun k => (k.1 + κA, k.2 + κB)) := by
  have h6 := six_mul_le_one g
  refine crossingIdx_shift (r := (g.s : ℝ) / 1000) ?_ ?_
  · intro k hk
    refine agree_index_eq hκA ?_
    rcases hk with hk | hk
    · left
      have := abs_le.mp hk
      constructor <;> linarith
    · right
      have := abs_le.mp hk
      constructor <;> linarith
  · intro k hk
    refine agree_index_eq hκB ?_
    rcases hk with hk | hk
    · left
      have := abs_le.mp hk
      constructor <;> linarith
    · right
      have := abs_le.mp hk
      constructor <;> linarith

/-- The forward excess between two occurrences with levels in a window is carried by the reindexing.
-/
theorem forward_reindex {p q : ParametrizedWalk} {ω ω' : Config} {A B : ℝ} {κ : ℤ}
    (h : WindowAgree p q ω ω' A B κ) (hh : Plane →L[ℝ] ℝ) (n : ℕ+) {a b : ℤ}
    (ha : A ≤ p.val.2 a) (hab : a ≤ b) (hb : p.val.2 b < B) :
    forwardExcess hh n ω' q ((a + κ : ℤ) : ℝ) ((b + κ : ℤ) : ℝ) = forwardExcess hh n ω p a b := by
  have h1 : cutParameter p A ≤ (a : ℝ) := (cutParameter_le_iff p A a).mpr ha
  have h2 : (a : ℝ) ≤ b := by exact_mod_cast hab
  have h3 := lt_lastParameter_of_clock_lt p hb
  have := h.forwardExcess_eq hh n h1 h2 h3
  push_cast
  exact this

/-- The nominal parameter on the `A`-road `j` of its crossing with the `B`-road `i`. -/
noncomputable def tA (g : RoadGeometry f) (n : ℕ+) (j i : ℤ) : ℝ :=
  copyParameterAt g n (gridRoad g n 0 (false, j)) ((i : ℝ) • directionA g + (j : ℝ) • directionB g)

/-- The nominal parameter on the `B`-road `i` of its crossing with the `A`-road `j`. -/
noncomputable def tB (g : RoadGeometry f) (n : ℕ+) (i j : ℤ) : ℝ :=
  copyParameterAt g n (gridRoad g n 0 (true, i)) ((i : ℝ) • directionA g + (j : ℝ) • directionB g)

theorem tA_add (g : RoadGeometry f) (n : ℕ+) (j i i' : ℤ) :
    tA g n j i' = tA g n j i + ((i' : ℝ) - i) := by
  unfold tA
  rw [← copyParameterAt_add_A (gridRoad g n 0 (false, j)) (by simp [gridRoad])]
  congr 1
  module

theorem tB_add (g : RoadGeometry f) (n : ℕ+) (i j j' : ℤ) :
    tB g n i j' = tB g n i j + ((j' : ℝ) - j) := by
  unfold tB
  rw [← copyParameterAt_add_B (gridRoad g n 0 (true, i)) (by simp [gridRoad])]
  congr 1
  module

/-- Occurrences with clocks separated by more than the two `6r` windows are ordered like their
clocks.
-/
theorem le_of_clock_sep {p : ParametrizedWalk} {a b : ℤ} {ta tb r : ℝ} (hr : 12 * r < 1)
    (ha : |p.val.2 a - ta| ≤ 6 * r) (hb : |p.val.2 b - tb| ≤ 6 * r) (hsep : ta + 1 ≤ tb) : a ≤
        b := by
  by_contra hcon
  have h1 : p.val.2 ((b : ℤ) : ℝ) ≤ p.val.2 ((a : ℤ) : ℝ) := by
    apply clock_monotone p
    exact_mod_cast (not_le.mp hcon).le
  have := abs_le.mp ha
  have := abs_le.mp hb
  linarith

/-- If the walks of the four grid roads in a second world reindex those in the first world on
windows containing the
levels within one unit of the crossing parameters, the grid journey excess is the same in both
  worlds. -/
theorem gridJourneyExcess_eq_of_agree (π : RoadPair P g n) (i j i' j' : ℤ) (hii : i ≤ i') (hjj : j ≤
j')
    {y w : World π.U (Bool × ℤ)} {κ₁ κ₂ κ₃ κ₄ : ℤ} {A₁ B₁ A₂ B₂ A₃ B₃ A₄ B₄ : ℝ}
    (hκ₁ : WindowAgree (copyWalk π (gridRoad g n 0 (false, j)) y)
      (copyWalk π (gridRoad g n 0 (false, j)) w) y.1 w.1 A₁ B₁ κ₁)
    (hκ₂ : WindowAgree (copyWalk π (gridRoad g n 0 (true, i)) y)
      (copyWalk π (gridRoad g n 0 (true, i)) w) y.1 w.1 A₂ B₂ κ₂)
    (hκ₃ : WindowAgree (copyWalk π (gridRoad g n 0 (true, i')) y)
      (copyWalk π (gridRoad g n 0 (true, i')) w) y.1 w.1 A₃ B₃ κ₃)
    (hκ₄ : WindowAgree (copyWalk π (gridRoad g n 0 (false, j')) y)
      (copyWalk π (gridRoad g n 0 (false, j')) w) y.1 w.1 A₄ B₄ κ₄)
    (h₁a : A₁ ≤ tA g n j i - 1) (h₁b : tA g n j i + 1 < B₁)
    (h₁c : A₁ ≤ tA g n j i' - 1) (h₁d : tA g n j i' + 1 < B₁)
    (h₂a : A₂ ≤ tB g n i j - 1) (h₂b : tB g n i j + 1 < B₂)
    (h₃a : A₃ ≤ tB g n i' j - 1) (h₃b : tB g n i' j + 1 < B₃)
    (h₃c : A₃ ≤ tB g n i' j' - 1) (h₃d : tB g n i' j' + 1 < B₃)
    (h₄a : A₄ ≤ tA g n j' i' - 1) (h₄b : tA g n j' i' + 1 < B₄) :
    gridJourneyExcess π i j i' j' w = gridJourneyExcess π i j i' j' y := by
  have h12 := twelve_mul_lt_one g
  unfold gridJourneyExcess
  rw [crossingVertex_eq_of_agree π _ _ _ hκ₁ hκ₂ h₁a h₁b h₂a h₂b,
    crossingVertex_eq_of_agree π _ _ _ hκ₁ hκ₃ h₁c h₁d h₃a h₃b,
    crossingVertex_eq_of_agree π _ _ _ hκ₄ hκ₃ h₄a h₄b h₃c h₃d]
  rcases hc1 : crossingVertex π (gridRoad g n 0 (false, j)) (gridRoad g n 0 (true, i))
      ((i : ℝ) • directionA g + (j : ℝ) • directionB g) y with _ | ⟨a₁, b₁⟩
  · simp
  rcases hc2 : crossingVertex π (gridRoad g n 0 (false, j)) (gridRoad g n 0 (true, i'))
      ((i' : ℝ) • directionA g + (j : ℝ) • directionB g) y with _ | ⟨a₂, b₂⟩
  · simp
  rcases hc3 : crossingVertex π (gridRoad g n 0 (false, j')) (gridRoad g n 0 (true, i'))
      ((i' : ℝ) • directionA g + (j' : ℝ) • directionB g) y with _ | ⟨a₃, b₃⟩
  · simp
  simp only [Option.map_some]
  have hs1a : |(copyWalk π (gridRoad g n 0 (false, j)) y).val.2 a₁ - tA g n j i| ≤ 6 * ((g.s : ℝ) /
  1000) :=
    (crossingIdx_spec (r := (g.s : ℝ) / 1000) hc1).1
  have hs2a : |(copyWalk π (gridRoad g n 0 (false, j)) y).val.2 a₂ - tA g n j i'| ≤ 6 * ((g.s : ℝ) /
  1000) :=
    (crossingIdx_spec (r := (g.s : ℝ) / 1000) hc2).1
  have hs2b : |(copyWalk π (gridRoad g n 0 (true, i')) y).val.2 b₂ - tB g n i' j| ≤ 6 * ((g.s : ℝ) /
  1000) :=
    (crossingIdx_spec (r := (g.s : ℝ) / 1000) hc2).2
  have hs3b : |(copyWalk π (gridRoad g n 0 (true, i')) y).val.2 b₃ - tB g n i' j'| ≤ 6 *
      ((g.s : ℝ) /
  1000) :=
    (crossingIdx_spec (r := (g.s : ℝ) / 1000) hc3).2
  have h6 := six_mul_le_one g
  -- the two forward legs are ordered
  have hord1 : a₁ ≤ a₂ := by
    rcases hii.eq_or_lt with h | h
    · subst h
      rw [hc1] at hc2
      exact ((Prod.mk.inj (Option.some.inj hc2)).1).le
    · refine le_of_clock_sep h12 hs1a hs2a ?_
      have : tA g n j i' = tA g n j i + ((i' : ℝ) - i) := tA_add g n j i i'
      have h' : (1 : ℝ) ≤ (i' : ℝ) - i := by
        have : i + 1 ≤ i' := h
        have h2 : ((i + 1 : ℤ) : ℝ) ≤ (i' : ℝ) := by exact_mod_cast this
        push_cast at h2
        linarith
      change tA g n j i + 1 ≤ tA g n j i'
      linarith
  have hord2 : b₂ ≤ b₃ := by
    rcases hjj.eq_or_lt with h | h
    · subst h
      rw [hc2] at hc3
      exact ((Prod.mk.inj (Option.some.inj hc3)).2).le
    · refine le_of_clock_sep h12 hs2b hs3b ?_
      have : tB g n i' j' = tB g n i' j + ((j' : ℝ) - j) := tB_add g n i' j j'
      have h' : (1 : ℝ) ≤ (j' : ℝ) - j := by
        have : j + 1 ≤ j' := h
        have h2 : ((j + 1 : ℤ) : ℝ) ≤ (j' : ℝ) := by exact_mod_cast this
        push_cast at h2
        linarith
      change tB g n i' j + 1 ≤ tB g n i' j'
      linarith
  obtain ⟨l1a, l1b⟩ := abs_le.mp hs1a
  obtain ⟨l2a, l2b⟩ := abs_le.mp hs2a
  obtain ⟨l3a, l3b⟩ := abs_le.mp hs2b
  obtain ⟨l4a, l4b⟩ := abs_le.mp hs3b
  have e1 := forward_reindex hκ₁ f.h n (a := a₁) (b := a₂) (by linarith) hord1 (by linarith)
  have e2 := forward_reindex hκ₃ f.h n (a := b₂) (b := b₃) (by linarith) hord2 (by linarith)
  rw [e1, e2]

/-- Tracking of the walk of a copy in a world, at every occurrence coordinate. -/
def Tracks (g : RoadGeometry f) (n : ℕ+) (π : RoadPair P g n) (c : RoadCopy Λ) (y : World π.U Λ) :
Prop :=
  ∀ u : ℝ, ‖g.frame ((1 / (n : ℝ)) • walkPoint (copyWalk π c y) u -
    (1 / (n : ℝ)) • toPlane c.shift - (copyWalk π c y).val.2 u • copyDirection g c)‖ ≤ (g.s : ℝ) /
    1000

/-- If the radius-`11` tubes of the four grid roads miss `I`, the grid journey excess of `mergeWorld
I x y` is that of
`y`, for a world `y` in which the four walks track their nominal lines (Part V, Section 7.1). -/
theorem gridJourneyExcess_mergeWorld_eq (hn : latticeConstant g ≤ n) (π : RoadPair P g n)
    (i j i' j' : ℤ) (hii : i ≤ i') (hjj : j ≤ j') (I : Set Plane)
    (hT₁ : ∀ A B : ℝ, copyTube g n (gridRoad g n 0 (false, j)) A B ⊆ Iᶜ)
    (hT₂ : ∀ A B : ℝ, copyTube g n (gridRoad g n 0 (true, i)) A B ⊆ Iᶜ)
    (hT₃ : ∀ A B : ℝ, copyTube g n (gridRoad g n 0 (true, i')) A B ⊆ Iᶜ)
    (hT₄ : ∀ A B : ℝ, copyTube g n (gridRoad g n 0 (false, j')) A B ⊆ Iᶜ)
    (x y : World π.U (Bool × ℤ))
    (hy₁ : Tracks g n π (gridRoad g n 0 (false, j)) y) (hy₂ : Tracks g n π (gridRoad g n 0 (true,
    i)) y)
    (hy₃ : Tracks g n π (gridRoad g n 0 (true, i')) y) (hy₄ : Tracks g n π (gridRoad g n 0 (false,
    j')) y) :
    gridJourneyExcess π i j i' j' (mergeWorld I x y) = gridJourneyExcess π i j i' j' y := by
  have hAA : ∀ a b : ℝ, a ≤ b → a - 1 < b + 2 := fun a b h => by linarith
  have hAA' : ∀ a : ℝ, a - 1 < a + 2 := fun a => by linarith
  have hA : tA g n j i ≤ tA g n j i' := by
    rw [tA_add g n j i i']
    have : (i : ℝ) ≤ i' := by exact_mod_cast hii
    linarith
  have hB : tB g n i' j ≤ tB g n i' j' := by
    rw [tB_add g n i' j j']
    have : (j : ℝ) ≤ j' := by exact_mod_cast hjj
    linarith
  rw [mergeWorld_compl]
  obtain ⟨κ₁, hκ₁⟩ := copyWalk_windowAgree_of_subset hn π (gridRoad g n 0 (false, j))
    (A := tA g n j i - 1) (B := tA g n j i' + 2) (by linarith) Iᶜ (hT₁ _ _) y x hy₁
  obtain ⟨κ₂, hκ₂⟩ := copyWalk_windowAgree_of_subset hn π (gridRoad g n 0 (true, i))
    (A := tB g n i j - 1) (B := tB g n i j + 2) (hAA' _) Iᶜ (hT₂ _ _) y x hy₂
  obtain ⟨κ₃, hκ₃⟩ := copyWalk_windowAgree_of_subset hn π (gridRoad g n 0 (true, i'))
    (A := tB g n i' j - 1) (B := tB g n i' j' + 2) (by linarith) Iᶜ (hT₃ _ _) y x hy₃
  obtain ⟨κ₄, hκ₄⟩ := copyWalk_windowAgree_of_subset hn π (gridRoad g n 0 (false, j'))
    (A := tA g n j' i' - 1) (B := tA g n j' i' + 2) (hAA' _) Iᶜ (hT₄ _ _) y x hy₄
  exact gridJourneyExcess_eq_of_agree π i j i' j' hii hjj hκ₁ hκ₂ hκ₃ hκ₄
    le_rfl (by linarith) (by linarith) (by linarith)
    le_rfl (by linarith)
    (by linarith) (by linarith) (by linarith) (by linarith)
    le_rfl (by linarith)

end AhlbergHoffman.Strict.Improvement.GridJourneyLocalAux
