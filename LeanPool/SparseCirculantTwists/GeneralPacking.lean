/-
Copyright (c) 2026 Ting-Chun Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ting-Chun Huang
-/
module

public import LeanPool.SparseCirculantTwists.Stability
public import Mathlib.Combinatorics.Pigeonhole
public import Mathlib.Algebra.Order.Floor.Div
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Finset.Max

/-! A quarter-box fiber has an extreme point. Subtract it in both
directions to obtain two disjoint sets of nonzero differences. -/

@[expose] public section

namespace Twist

variable {A B ι : Type*} [AddCommGroup A] [Fintype A] [Fintype B]
variable {m : ℕ} [NeZero m]

private theorem midpoint_lift {x y z : ZMod m}
    (hx : 4 * x.val / m = 4 * z.val / m) (hy : 4 * y.val / m = 4 * z.val / m)
    (he : x + y = z + z) : x.val + y.val = z.val + z.val := by
  have h₁ := quarter_bound hx
  have h₂ := quarter_bound hx.symm
  have h₃ := quarter_bound hy
  have h₄ := quarter_bound hy.symm
  rcases lt_or_ge (x.val + y.val) m with h | h
  · have ha := ZMod.val_add_of_lt h
    rw [he] at ha
    rcases lt_or_ge (z.val + z.val) m with g | g
    · exact ha.symm.trans (ZMod.val_add_of_lt g)
    · have := ZMod.val_add_val_of_le g
      omega
  · have ha := ZMod.val_add_val_of_le h
    rw [he] at ha
    rcases lt_or_ge (z.val + z.val) m with g | g
    · have := ZMod.val_add_of_lt g
      omega
    · exact ha.trans (ZMod.val_add_val_of_le g).symm

omit [Fintype A] in
private theorem extreme_point (L : ι → A →+ ZMod m) (s : Finset ι)
    (F : Finset A) (hne : F.Nonempty)
    (hbox : ∀ i ∈ s, ∀ j ∈ F, ∀ k ∈ F, 4 * (L i j).val / m = 4 * (L i k).val / m) :
    ∃ k ∈ F, ∀ j ∈ F, ∀ l ∈ F, j + l = k + k → ∀ i ∈ s, L i j = L i k := by
  classical
  induction s using Finset.induction_on generalizing F with
  | empty =>
    obtain ⟨k, hk⟩ := hne
    exact ⟨k, hk, by simp⟩
  | @insert i s _ ih =>
    obtain ⟨p, hp, hm⟩ := Finset.exists_max_image F (fun j => (L i j).val) hne
    let E := F.filter (fun j => (L i j).val = (L i p).val)
    have sub : E ⊆ F := Finset.filter_subset _ _
    obtain ⟨k, hk, hext⟩ := ih E ⟨p, Finset.mem_filter.mpr ⟨hp, rfl⟩⟩
      (fun a ha j hj l hl => hbox a (Finset.mem_insert_of_mem ha) j (sub hj) l (sub hl))
    refine ⟨k, sub hk, ?_⟩
    intro j hj l hl he a ha
    have hbi := hbox i (Finset.mem_insert_self ..)
    have he' := congrArg (L i) he
    rw [map_add, map_add] at he'
    have hmid := midpoint_lift (hbi j hj k (sub hk)) (hbi l hl k (sub hk)) he'
    have hk' : (L i k).val = (L i p).val := (Finset.mem_filter.mp hk).2
    have hj' := hm j hj
    have hl' := hm l hl
    have hjp : (L i j).val = (L i p).val := by omega
    have hlp : (L i l).val = (L i p).val := by omega
    rcases Finset.mem_insert.mp ha with rfl | ha
    · exact ZMod.val_injective m (hjp.trans hk'.symm)
    · exact hext j (Finset.mem_filter.mpr ⟨hj, hjp⟩) l (Finset.mem_filter.mpr ⟨hl, hlp⟩) he a ha

/-- A doubling lemma for a finite group partitioned into boxes. In each
box the chosen separating coordinates fit inside individual quarter bins.
Every nonzero difference in a common box belongs to P. -/
theorem count_antipodal (code : A → B) (hB : 0 < Fintype.card B) (P : Set A)
    (L : ι → A →+ ZMod m) (s : Finset ι)
    (sep : ∀ j k, (∀ i ∈ s, L i j = L i k) → j = k)
    (hbox : ∀ i ∈ s, ∀ j k, code j = code k →
      4 * (L i j).val / m = 4 * (L i k).val / m)
    (accept : ∀ j k, code j = code k → j ≠ k → j - k ∈ P) :
    2 * ((Fintype.card A ⌈/⌉ Fintype.card B) - 1) ≤ P.ncard := by
  classical
  let r := Fintype.card A ⌈/⌉ Fintype.card B
  have hb : Fintype.card B * (r - 1) < Fintype.card A := by
    by_contra! h
    have hr : r ≤ r - 1 := (ceilDiv_le_iff_le_mul hB).mpr h
    have hz : r = 0 := by omega
    rw [hz] at h
    simp at h
  obtain ⟨b, h⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card code hb
  let F := Finset.univ.filter (fun j => code j = b)
  change r - 1 < F.card at h
  have same (j) (hj : j ∈ F) (k) (hk : k ∈ F) : code j = code k :=
    (Finset.mem_filter.mp hj).2.trans (Finset.mem_filter.mp hk).2.symm
  obtain ⟨k, hk, hext⟩ := extreme_point L s F (Finset.card_pos.mp (by omega))
    (fun i hi j hj l hl => hbox i hi j l (same j hj l hl))
  let D := (Finset.univ : Finset Bool) ×ˢ F.erase k
  let out (x : Bool × A) := if x.1 then x.2 - k else k - x.2
  have hD : 2 * (r - 1) ≤ (D : Set (Bool × A)).ncard := by
    rw [Set.ncard_coe_finset, Finset.card_product, Finset.card_univ, Fintype.card_bool,
      Finset.card_erase_of_mem hk]
    omega
  have dis (j) (hj : j ∈ F.erase k) (l) (hl : l ∈ F.erase k) : j - k ≠ k - l := by
    intro he
    have e : j + l = k + k := by
      calc
        _ = (j - k) + (l + k) := by abel
        _ = _ := by rw [he]; abel
    exact (Finset.mem_erase.mp hj).1
      (sep j k (hext j (Finset.mem_erase.mp hj).2 l (Finset.mem_erase.mp hl).2 e))
  refine hD.trans (Set.ncard_le_ncard_of_injOn out ?_ ?_)
  · rintro ⟨a, j⟩ hj
    obtain ⟨hn, hj'⟩ := Finset.mem_erase.mp (Finset.mem_product.mp hj).2
    cases a
    · exact accept k j (same k hk j hj') hn.symm
    · exact accept j k (same j hj' k hk) hn
  · rintro ⟨a, j⟩ hj ⟨b', l⟩ hl he
    have hj' := (Finset.mem_product.mp hj).2
    have hl' := (Finset.mem_product.mp hl).2
    cases a <;> cases b' <;> simp only [out, Bool.false_eq_true, ite_false, ite_true] at he
    · exact Prod.ext rfl (sub_right_inj.mp he)
    · exact False.elim (dis l hl' j hj' he.symm)
    · exact False.elim (dis j hj' l hl' he)
    · exact Prod.ext rfl (sub_left_inj.mp he)

end Twist
