/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.Polygon

/-!
# Gluing paths parametrized by a second interval

A position whose suffix has length n contributes the strip [n,n+1].
Extend each strip by constant endpoint values to the real line. Then
the prescribed endpoint agreement suffices for continuous gluing at
each cut, even if a position appears repeatedly in the list.
-/
@[expose] public section

open Set Topology
open scoped unitInterval
noncomputable section
namespace WhiteheadDirect
variable {α X : Type*} [TopologicalSpace X]

private def strip (n : ℕ) (f : C(I × I, X)) : C(I × ℝ, X) :=
  f.comp ⟨fun z => (z.1, projIcc 0 1 zero_le_one (z.2 - n)),
    continuous_fst.prodMk (continuous_projIcc.comp (continuous_snd.sub continuous_const))⟩

private theorem strip_apply (n : ℕ) (f : C(I × I, X)) (t r : I) :
    strip n f (t, (n : ℝ) + (r : ℝ)) = f (t, r) := by
  change f (t, projIcc 0 1 zero_le_one ((n : ℝ) + (r : ℝ) - n)) = _
  rw [add_sub_cancel_left, projIcc_of_mem _ r.property]

private theorem glueStrips (l : List α) (ne : l ≠ []) (f : α → C(I × I, X))
    (join : ∀ (u : List α) (p q : α) (v : List α), l = u ++ q :: p :: v →
      ∀ t : I, f p (t, 1) = f q (t, 0)) :
    ∃ h : C(I × ℝ, X), ∀ (u : List α) (p : α) (v : List α), l = u ++ p :: v →
      ∀ t r : I, h (t, (v.length : ℝ) + (r : ℝ)) = f p (t, r) := by
  induction l with
  | nil => exact (ne rfl).elim
  | cons a l ih =>
    cases l with
    | nil =>
      refine ⟨strip 0 (f a), ?_⟩
      intro u p v word t r
      cases u with
      | nil =>
        obtain ⟨rfl, rfl⟩ := List.cons.inj word
        exact strip_apply _ _ _ _
      | cons x u => simp at word
    | cons b l =>
      obtain ⟨h, hh⟩ := ih (by simp) (fun u p q v word =>
        join (a :: u) p q v (congrArg (List.cons a) word))
      let n := (b :: l).length
      let g := strip n (f a)
      have seam (z : I × ℝ) (hz : z.2 = n) : h z = g z := by
        rcases z with ⟨t, s⟩
        change s = n at hz
        subst s
        have left : h (t, (n : ℝ)) = f b (t, 1) := by
          simpa only [n, List.length_cons, Nat.cast_succ, Set.Icc.coe_one] using
            hh [] b l rfl t 1
        have right : g (t, (n : ℝ)) = f a (t, 0) := by
          simpa only [Set.Icc.coe_zero, add_zero] using strip_apply n (f a) t 0
        exact left.trans ((join [] b a l rfl t).trans right.symm)
      let k : C(I × ℝ, X) := ⟨fun z => if z.2 ≤ (n : ℝ) then h z else g z,
        h.continuous.if_le g.continuous continuous_snd continuous_const seam⟩
      refine ⟨k, ?_⟩
      intro u p v word t r
      cases u with
      | nil =>
        obtain ⟨rfl, rfl⟩ := List.cons.inj word
        let z := (t, (n : ℝ) + (r : ℝ))
        have bound : (n : ℝ) ≤ z.2 := le_add_of_nonneg_right r.property.1
        change (if z.2 ≤ (n : ℝ) then h z else g z) = _
        rw [← strip_apply n (f a) t r]
        split
        · rename_i hle
          exact seam z (le_antisymm hle bound)
        · rfl
      | cons x u =>
        have tail : b :: l = u ++ p :: v := (List.cons.inj word).2
        have hn : v.length + 1 ≤ n := by
          change v.length + 1 ≤ (b :: l).length
          rw [tail, List.length_append, List.length_cons]
          omega
        have bound : (v.length : ℝ) + (r : ℝ) ≤ n :=
          (add_le_add_right r.property.2 _).trans (by exact_mod_cast hn)
        change (if (v.length : ℝ) + (r : ℝ) ≤ n then h _ else g _) = _
        rw [ite_eq_left bound]
        exact hh u p v tail t r

/-- Concatenate a nonempty family of parameterized segments in reverse
list order, keeping the first coordinate as an arbitrary homotopy time. -/
theorem glueIntervals (l : List α) (ne : l ≠ []) (f : α → C(I × I, X))
    (join : ∀ (u : List α) (p q : α) (v : List α), l = u ++ q :: p :: v →
      ∀ t : I, f p (t, 1) = f q (t, 0)) :
    ∃ h : C(I × I, X), ∀ (u : List α) (p : α) (v : List α), l = u ++ p :: v →
      ∀ t s r : I, (s : ℝ) * (l.length : ℝ) = (v.length : ℝ) + (r : ℝ) →
        h (t, s) = f p (t, r) := by
  obtain ⟨h, hh⟩ := glueStrips l ne f join
  refine ⟨h.comp ⟨fun z => (z.1, (z.2 : ℝ) * (l.length : ℝ)),
    continuous_fst.prodMk ((continuous_subtype_val.comp continuous_snd).mul continuous_const)⟩, ?_⟩
  intro u p v word t s r time
  change h (t, (s : ℝ) * (l.length : ℝ)) = _
  rw [time]
  exact hh u p v word t r

end WhiteheadDirect
