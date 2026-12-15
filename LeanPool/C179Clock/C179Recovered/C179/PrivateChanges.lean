/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C179Clock.C179Recovered.C179.IntegerMinor
public import LeanPool.C179Clock.C179Recovered.C179.ClockSieve

/-! # Private Changes

Support for the physical clock synchronization theorem. -/

@[expose] public section
namespace C179
variable {K : Type*} [Field K]
/-- The fourth sample minus the first on the designated row. -/
def outer {T : Type*} [Sub T] (f : Cell → T) (r : Rows) := f (atRow r 3) - f (atRow r 0)
/-- The third sample minus the second on the designated row. -/
def middle {T : Type*} [Sub T] (f : Cell → T) (r : Rows) := f (atRow r 2) - f (atRow r 1)
/-- A field automorphism fixing the base and every sample except the designated one. -/
structure MoveAt (S : Subfield K) (J : Cell → K) (p : Cell) : Prop where
  exists_map : ∃ σ : K ≃+* K, (∀ x : S, σ x=x) ∧ σ (J p) ≠ J p ∧
    ∀ k, k ≠ p → σ (J k)=J k
theorem diff_changes (σ : K ≃+* K) (J : Cell → K) (p a b : Cell)
    (delta : σ (J p) ≠ J p) (fix : ∀ k, k ≠ p → σ (J k) = J k)
    (ne : a ≠ b) (hit : p = a ∨ p = b) : σ (J a-J b) ≠ J a-J b := by
  rcases hit with rfl|rfl
  · rw [map_sub,fix b ne.symm];simpa using delta
  · rw [map_sub,fix a ne];simpa using delta
theorem private_changes (S : Subfield K) (J : Cell → K)
    (O : ∀ r, MoveAt S J (outerPiv r)) (M : ∀ r, MoveAt S J (middlePiv r)) :
    Changes S (outer J) (middle J) := by
  constructor
  · intro r
    obtain ⟨σ,hbase,delta,fix⟩ := (O r).exists_map
    refine ⟨σ,hbase,diff_changes σ J _ _ _ delta fix
      ((show ∀ i, atRow i 3 ≠ atRow i 0 by decide) r)
      ((show ∀ i, outerPiv i=atRow i 3 ∨ outerPiv i=atRow i 0 by decide) r),?_,?_⟩
    · intro j hj
      obtain ⟨a,b⟩ := (show ∀ i j, j ≠ i → atRow j 3 ≠ outerPiv i ∧ atRow j 0 ≠ outerPiv i by
        decide) r j hj
      simp [outer,fix _ a,fix _ b]
    · intro j
      obtain ⟨a,b⟩ := (show ∀ i j, atRow j 2 ≠ outerPiv i ∧ atRow j 1 ≠ outerPiv i by decide) r j
      simp [middle,fix _ a,fix _ b]
  · intro r
    obtain ⟨σ,hbase,delta,fix⟩ := (M r).exists_map
    refine ⟨σ,hbase,diff_changes σ J _ _ _ delta fix
      ((show ∀ i, atRow i 2 ≠ atRow i 1 by decide) r)
      ((show ∀ i, middlePiv i=atRow i 2 ∨ middlePiv i=atRow i 1 by decide) r),?_,?_⟩
    · intro j hj
      obtain ⟨a,b⟩ := (show ∀ i j, j ≠ i → atRow j 2 ≠ middlePiv i ∧ atRow j 1 ≠ middlePiv i by
        decide) r j hj
      simp [middle,fix _ a,fix _ b]
    · intro j
      obtain ⟨a,b⟩ := (show ∀ i j, atRow j 3 ≠ middlePiv i ∧ atRow j 0 ≠ middlePiv i by decide) r j
      simp [outer,fix _ a,fix _ b]
end C179
