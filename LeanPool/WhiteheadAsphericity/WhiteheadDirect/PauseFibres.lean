/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.Polygon

/-!
# Descending over the pauses of a shortened boundary walk

Read a word from its last position to its first. On a retained interval
the shortening parameter distinguishes points. On an erased interval
the given function is constant. A fibre between two parameters is
covered by finitely many closed pieces of these two kinds. Connectedness
then propagates equality across their common endpoints. The codomain of
the function need not carry a topology.
-/

@[expose] public section

open Set Topology
open scoped unitInterval
namespace WhiteheadDirect

private theorem constant_on_closed_cover {X Y ι : Type*} [TopologicalSpace X] [Finite ι]
    (A : Set X) (connected : IsPreconnected A) (B : ι → Set X)
    (closed : ∀ i, IsClosed (B i)) (covers : ∀ x ∈ A, ∃ i, x ∈ B i)
    (f : X → Y) (piece : ∀ i, ∀ x ∈ A, x ∈ B i → ∀ y ∈ A, y ∈ B i → f x = f y)
    (s : X) (hs : s ∈ A) (t : X) (ht : t ∈ A) : f s = f t := by
  classical
  let region (P : Y → Prop) := ⋃ i, ⋃ (_ : ∃ x ∈ A, x ∈ B i ∧ P (f x)), B i
  have hc (P : Y → Prop) : IsClosed (region P) :=
    isClosed_iUnion_of_finite fun i => isClosed_iUnion_of_finite fun _ => closed i
  have hm (P : Y → Prop) (x : X) (hx : x ∈ A) : x ∈ region P ↔ P (f x) := by
    simp only [region, mem_iUnion]
    constructor
    · rintro ⟨i, ⟨y, hy, hyi, hp⟩, hxi⟩
      exact piece i y hy hyi x hx hxi ▸ hp
    · intro hp
      obtain ⟨i, hi⟩ := covers x hx
      exact ⟨i, ⟨x, hx, hi, hp⟩, hi⟩
  by_contra ne
  let P := fun y => f s = y
  let Q := fun y => f s ≠ y
  have hu : A ⊆ region P ∪ region Q := by
    intro x hx
    exact (em (f s = f x)).imp (hm P x hx).mpr (hm Q x hx).mpr
  obtain ⟨z, hz, hp, hq⟩ := isPreconnected_closed_iff.mp connected _ _ (hc P) (hc Q) hu
    ⟨s, hs, (hm P s hs).mpr rfl⟩ ⟨t, ht, (hm Q t ht).mpr ne⟩
  exact (hm Q z hz).mp hq ((hm P z hz).mp hp)

private theorem unit_cover (n : ℕ) (hn : 0 < n) (x : ℝ) (hx : 0 ≤ x) (hu : x ≤ n) :
    ∃ d : Fin n, x ∈ Icc (d.val : ℝ) (d.val + 1 : ℝ) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases le_total (n : ℝ) x with h|h
    · exact ⟨⟨n, Nat.lt_succ_self n⟩, h, by simpa only [Nat.cast_succ] using hu⟩
    by_cases h0 : n = 0
    · subst n
      exact ⟨⟨0, by decide⟩, by simpa using hx, by simpa using hu⟩
    obtain ⟨d, hd⟩ := ih (Nat.pos_of_ne_zero h0) h
    exact ⟨d.castSucc, hd⟩

private theorem word_interval {α : Type*} (l : List α) (d : Fin l.length) :
    ∃ (p : α) (u v : List α), l = u ++ p :: v ∧ v.length = d.val := by
  let j := l.length - (d.val + 1)
  have hj : j < l.length := by dsimp [j]; omega
  refine ⟨l[j], l.take j, l.drop (j+1), ?_, ?_⟩
  · rw [← List.drop_eq_getElem_cons hj, List.take_append_drop]
  · rw [List.length_drop]
    dsimp [j]
    omega

theorem pause_fibres {α Y : Type*} (l : List α) (hl : l ≠ []) (keep : α → Bool)
    (g : C(I, I)) (mono : Monotone g)
    (formula : ∀ (p : α) (u v : List α), l = u ++ p :: v → ∀ t s : I,
      (s : ℝ) * (l.length : ℝ) = (v.length : ℝ) + (t : ℝ) →
      (g s : ℝ) * ((l.filter keep).length : ℝ) =
        ((v.filter keep).length : ℝ) + (if keep p then (t : ℝ) else 0))
    (f : I → Y)
    (erased : ∀ (p : α) (u v : List α), l = u ++ p :: v → keep p = false → ∀ s t : I,
      (v.length : ℝ) ≤ (s : ℝ) * l.length → (s : ℝ) * l.length ≤ (v.length : ℝ) + 1 →
      (v.length : ℝ) ≤ (t : ℝ) * l.length → (t : ℝ) * l.length ≤ (v.length : ℝ) + 1 →
      f s = f t)
    (s t : I) (same : g s = g t) : f s = f t := by
  have hn := List.length_pos_iff.mpr hl
  have hp : (0 : ℝ) < l.length := Nat.cast_pos.mpr hn
  let scaled := fun x : I => (x : ℝ) * l.length
  let B := fun d : Fin l.length => scaled ⁻¹' Icc (d.val : ℝ) (d.val + 1 : ℝ)
  have closed (d : Fin l.length) : IsClosed (B d) :=
    isClosed_Icc.preimage (continuous_subtype_val.mul continuous_const)
  have covers (x : I) (_ : x ∈ uIcc s t) : ∃ d, x ∈ B d :=
    unit_cover _ hn (scaled x) (mul_nonneg x.property.1 hp.le)
      (mul_le_of_le_one_left hp.le x.property.2)
  have plateau (x : I) (hx : x ∈ uIcc s t) : g x = g s := by
    rcases mem_uIcc.mp hx with ⟨a, b⟩|⟨a, b⟩
    · exact le_antisymm ((mono b).trans_eq same.symm) (mono a)
    · exact le_antisymm (mono b) (same.le.trans (mono a))
  refine constant_on_closed_cover _ isPreconnected_uIcc B closed covers f ?_
    s left_mem_uIcc t right_mem_uIcc
  intro d x hx hxd y hy hyd
  obtain ⟨p, u, v, e, hv⟩ := word_interval l d
  change scaled x ∈ Icc (d.val : ℝ) (d.val + 1 : ℝ) at hxd
  change scaled y ∈ Icc (d.val : ℝ) (d.val + 1 : ℝ) at hyd
  rw [← hv] at hxd hyd
  cases hk : keep p with
  | false => exact erased p u v e hk x y hxd.1 hxd.2 hyd.1 hyd.2
  | true =>
    have read (z : I) (hz : z ∈ uIcc s t)
        (hb : scaled z ∈ Icc (v.length : ℝ) (v.length + 1 : ℝ)) :
        (g s : ℝ) * ((l.filter keep).length : ℝ) =
          ((v.filter keep).length : ℝ) + (scaled z - v.length) := by
      let r : I := ⟨scaled z - v.length, sub_nonneg.mpr hb.1, sub_le_iff_le_add'.mpr hb.2⟩
      have hh := formula p u v e r z (add_sub_cancel _ _).symm
      rw [plateau z hz, ite_eq_left hk] at hh
      exact hh
    have hh := add_left_cancel ((read x hx hxd).symm.trans (read y hy hyd))
    have he : scaled x = scaled y := sub_left_inj.mp hh
    exact congrArg f (Subtype.ext (mul_right_cancel₀ hp.ne' he))

end WhiteheadDirect
