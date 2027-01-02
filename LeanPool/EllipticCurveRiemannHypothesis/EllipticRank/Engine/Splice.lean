/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.NSA.RSumMore

/-! # Finite set splicing -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Engine
open OAI.NumberTheory.RankCircuits NSA Growth

variable {I J : NSA.Obj} {G : Scale}

open scoped Classical in
/-- The join-semilattice structure on hyperfinite subsets of `I`, ordered by inclusion with union as
supremum. -/
scoped instance : SemilatticeSup (HFinset I) where
  le := (· ⊆ ·)
  le_refl := fun _ _ => id
  le_trans := fun _ _ _ h k _ m => k (h m)
  le_antisymm := fun _ _ h k => HFinset.ext fun _ => ⟨fun m => h m,fun m => k m⟩
  sup := (· ∪ ·)
  le_sup_left := fun _ _ _ h => HFinset.mem_union.mpr (.inl h)
  le_sup_right := fun _ _ _ h => HFinset.mem_union.mpr (.inr h)
  sup_le := fun _ _ _ h k _ m => (HFinset.mem_union.mp m).elim (fun n => h n) (fun n => k n)

open scoped Classical in
/-- The empty set as the bottom element of the hyperfinite subsets of `I`. -/
scoped instance : OrderBot (HFinset I) where
  bot := ∅
  bot_le := by standardize; intro; exact Finset.empty_subset _

open scoped Classical in
@[simp] theorem mem_sup {i : I} {A B : HFinset I} :
    i ∈ A ⊔ B ↔ i ∈ A ∨ i ∈ B := HFinset.mem_union

open scoped Classical in
@[simp] theorem notMem_bot {i : I} : i ∉ (⊥ : HFinset I) := by standardize; simp

open scoped Classical in
theorem only_iff {i : I} {A : HFinset I} : {i} ≤ A ↔ i ∈ A := by
  standardize; exact Finset.singleton_subset_iff

open scoped Classical in
/-- Take union over given index set. -/
@[internal] def splice (s : HFinset I) (f : I ⟶ᵢ HFinset J) : HFinset J := ★(s.biUnion f)

open scoped Classical in
@[simp] theorem mem_splice {s : HFinset I} {f : I ⟶ᵢ HFinset J} {j} :
    j ∈ splice s f ↔ ∃ i ∈ s, j ∈ f i := by standardize; simp

open scoped Classical in
/-- Transport a size bound via cardinal comparison. -/
theorem light_of_card {A : HFinset I} {B : HFinset J}
    (hb : G.Light B) (h : HFinset.card A ≤ HFinset.card B) : G.Light A := by
  have : (HFinset.card A : ℝˢ) ≤ HFinset.card B := by standardize with h; exact_mod_cast h
  exact ⟨by trop [hb.bound]⟩

open scoped Classical in
theorem light_mono {A B : HFinset I}
    (hb : G.Light B) (h : A ≤ B) : G.Light A := Scale.light_of_subset h

open scoped Classical in
theorem light_sup {A B : HFinset I}
    (ha : G.Light A) (hb : G.Light B) : G.Light (A ⊔ B) :=
  inferInstanceAs (G.Light (A ∪ B))

open scoped Classical in
theorem light_bot : G.Light (⊥ : HFinset I) := inferInstanceAs (G.Light (∅ : HFinset I))

open scoped Classical in
theorem light_splice {s : HFinset I} {f : I ⟶ᵢ HFinset J}
    (h : G.Light s) (k : ∀ i ∈ s, G.Light (f i)) : G.Light (splice s f) := by
  let b (i) := (HFinset.card (f i) : ℝˢ)
  have : G.Mod (hsumOn s b) :=
    heval_mod _ (by legal) (by rw [HMeasure.supp_count]; exact fun i m => (k i m).bound)
  have : (HFinset.card (splice s f) : ℝˢ) ≤ hsumOn s b := by
    unfold b
    standardize
    rw [FMeasure.eval_count]
    exact_mod_cast Finset.card_biUnion_le
  exact ⟨by trop⟩

open scoped Classical in
/-- Take union (for hyperfinite index). -/
@[internal] def gather (f : I ⟶ᵢ HFinset J) : HFinset J :=
  splice (★(if _ : Finite I then letI := Fintype.ofFinite I; (Finset.univ : Finset I) else ∅)) f

open scoped Classical in
theorem gather_splice [h : HFinite I] (f : I ⟶ᵢ HFinset J) :
    gather f = splice (HFinset.univ I) f := by standardize with h; simp [h]

open scoped Classical in
theorem mem_gather (h : HFinite I) {f : I ⟶ᵢ HFinset J} {j} :
    j ∈ gather f ↔ ∃ i, j ∈ f i := by rw [gather_splice]; simp

open scoped Classical in
theorem light_gather [G.Small I] {f : I ⟶ᵢ HFinset J} (h : ∀ i, G.Light (f i)) :
    G.Light (gather f) := by
  have := G.small_hFinite I
  rw [gather_splice]
  exact light_splice inferInstance (fun i _ => h i)

end OAI.NumberTheory.EllipticRank.Engine
