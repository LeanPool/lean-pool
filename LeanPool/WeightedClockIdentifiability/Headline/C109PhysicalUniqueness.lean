/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/
module

public import LeanPool.WeightedClockIdentifiability.Headline.C109PhysicalReadout

/-! Physical uniqueness from the guarded reference chart. Competitors can
have unrelated finite exteriors and carry no genericity hypothesis. -/

@[expose] public section

open Matrix C109CycleReduction C109IsolatedIncidence C109MatchedForests
open CXS61.SharedRankOneCycles
open CXS6106n.MatrixObservations CXS6106n.SparseDeterminants CXS6106n.ObservationSeparation
open C109PhysicalReadout C109GuardedReadout

namespace C109PhysicalUniqueness

variable {n N N' : ℕ} {E E' : Type*} [Fintype E] [Fintype E']

/-- Exact observations for the baseline and the prescribed one- and two-edge
changes. The two orders of a pair use the same intervention. -/
def Agreement (x : Model n N E) (y : Model n N' E') : Prop :=
  observe x 0 = observe y 0 ∧
  (∀ i d, d = 1 ∨ d = 2 → observe x (singletonIncrement i d) = observe y (singletonIncrement i d)) ∧
  ∀ i k, i ≠ k → ∀ d, d = 1 ∨ d = 2 →
    observe x (pairIncrement i k d) = observe y (pairIncrement i k d)

/-- The observed ratios are identical given equality of the raw table. -/
theorem common_table (x : Model n N E) (y : Model n N' E') (hobs : Agreement x y) :
    table (A x) (B x) = table (A y) (B y) := by
  have hex (d : Control n → ℝ) (hp : ∀ i, 0 < 1 + d i) (he : observe x d = observe y d) :
      response (A x) (B x) d = response (A y) (B y) d := by
    rw [← observe_response x d hp, ← observe_response y d hp, he, hobs.1]
  have hsingle (i : Control n) (d : ℝ) (hd : d = 1 ∨ d = 2) :
      response (A x) (B x) (singletonIncrement i d) =
        response (A y) (B y) (singletonIncrement i d) := by
    apply hex _ _ (hobs.2.1 i d hd)
    intro e
    rcases hd with rfl | rfl <;> simp [singletonIncrement] <;> split_ifs <;> norm_num
  have hpair (i k : Control n) (d : ℝ) (hd : d = 1 ∨ d = 2) :
      response (A x) (B x) (pairIncrement i k d) =
        response (A y) (B y) (pairIncrement i k d) := by
    by_cases he : i = k
    · subst k
      have hi : pairIncrement i i d = singletonIncrement i d := by
        funext e
        change (if e = i ∨ e = i then d else 0) = (if e = i then d else 0)
        simp only [or_self]
      rw [hi]
      exact hsingle i d hd
    apply hex _ _ (hobs.2.2 i k he d hd)
    intro e
    rcases hd with rfl | rfl <;> simp [pairIncrement] <;> split_ifs <;> norm_num
  unfold table
  congr 1
  · exact funext fun i ↦ hsingle i 1 (Or.inl rfl)
  · exact funext fun i ↦ hsingle i 2 (Or.inr rfl)
  · exact funext fun i ↦ funext fun k ↦ hpair i k 1 (Or.inl rfl)
  · exact funext fun i ↦ funext fun k ↦ hpair i k 2 (Or.inr rfl)

private theorem forest_minor_equal (x : Model n N E) (y : Model n N' E')
    (hx : ∀ e, signal (j x) (h x) e ≠ 0) (hy : ∀ e, signal (j y) (h y) e ≠ 0)
    (hB : canonicalB (B x) (j x) (h x) = canonicalB (B y) (j y) (h y))
    {I : Type*} [Fintype I] [DecidableEq I] (f : I → Control n) :
    ((B x).submatrix f f).det = ((B y).submatrix f f).det := by
  have h₁ := (canonical_similarity (A x) (B x) (j x) (h x) (physical_pair x) hx).1
  have h₂ := (canonical_similarity (A y) (B y) (j y) (h y) (physical_pair y) hy).1
  conv_lhs => rw [h₁]
  conv_rhs => rw [h₂]
  rw [conjugate_principal_minor f _ _ (signal_factors_nonzero _ _ hx).2,
    conjugate_principal_minor f _ _ (signal_factors_nonzero _ _ hy).2, hB]

/-- The full positive response and the original oriented affinity are
identified on the simultaneous nonflat and orientation guard chart. -/
theorem guarded_identification (x : Model n N E) (y : Model n N' E')
    (hobs : Agreement x y) (hn : NonflatTable (· ≠ ·) (table (A x) (B x)))
    (hguard : Guarded (Z x)) :
    (∀ d, (∀ i, 0 < 1 + d i) → observe x d = observe y d) ∧
      Real.log (affinityRatio x) = Real.log (affinityRatio y) := by
  classical
  have ht := common_table x y hobs
  have hv := determinant_table_valid (· ≠ ·) (fun _ _ hne ↦ hne) (A x) (B x) (denominators x)
  have hv' := determinant_table_valid (· ≠ ·) (fun _ _ hne ↦ hne) (A y) (B y) (denominators y)
  rw [← ht] at hv'
  have hx := signal_ne_of_nonflat _ _ _ _ _ (physical_pair x) hv hn
  have hy := signal_ne_of_nonflat _ _ _ _ _ (physical_pair y) hv' hn
  obtain ⟨hB, hA⟩ := canonical_pencils_equal _ _ _ _ _ _ _ _ _
    (physical_pair x) (physical_pair y) hv hv' hn hguard (physical_cycle y hy)
  constructor
  · intro d hd
    have hrx := observe_response x d hd
    have hry := observe_response y d hd
    unfold response at hrx hry
    rw [canonical_response _ _ _ _ _ (physical_pair x) hx, hB, hA] at hrx
    rw [canonical_response _ _ _ _ _ (physical_pair y) hy, ← hrx, hobs.1] at hry
    have hbase : observe y 0 ≠ 0 := by
      unfold observe
      have hz : lift y.layout.edge (0 : Control n → ℝ) = 0 := by
        funext e
        by_cases he : e ∈ Set.range y.layout.edge
        · obtain ⟨i,rfl⟩ := he
          exact lift_apply y.layout.edge 0 i
        · exact lift_off y.layout.edge 0 he
      rw [hz, CXS6106n.ConnectedEdgeResponse.baseline_reading]
      exact ne_of_gt (mul_pos y.hg
        (CXS6106n.ConnectedEdgeResponse.physical_prerequisites _ _ _ _ y.hf y.hr y.connected).2.2.2)
    exact (div_left_inj₀ hbase).mp hry.symm
  · have ex := affinity_from_numerator x
    have ey := affinity_from_numerator y
    dsimp only at ex ey
    congr 1
    rw [← ex, ← ey, forest_minor_equal x y hx hy hB ![b,c],
      forest_minor_equal x y hx hy hB (forestA n), forest_minor_equal x y hx hy hB ![a,c],
      forest_minor_equal x y hx hy hB (forestB n)]

end C109PhysicalUniqueness

end
