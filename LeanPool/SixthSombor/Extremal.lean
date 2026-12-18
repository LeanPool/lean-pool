/-
Copyright (c) 2026 Vova Osmuk. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vova Osmuk
-/
module

public import LeanPool.SixthSombor.Envelope
public import LeanPool.SixthSombor.Optimizer
public import LeanPool.SixthSombor.Models
public import LeanPool.SixthSombor.Flow

/-!
Sharp upper bound and equality classification for the normalized index.
No connectivity assumption enters the upper bound.
-/

@[expose] public section

noncomputable section
namespace SixthSombor
open Finset SimpleGraph

theorem unique_best {n : ℕ} (hn : 3 ≤ n) : ∃! b, Best n b := by
  obtain ⟨b, hb⟩ := exists_best hn
  exact ⟨b, hb, fun _ hj => best_unique hn hj hb⟩

variable {V : Type} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

omit [DecidableEq V] in
/-- Every graph obeys the bound, and hitting it forces the split structure. -/
theorem sharp_bound {b : ℕ} (hn : 3 ≤ Fintype.card V) (hb : Best (Fintype.card V) b) :
    score G ≤ candidate (Fintype.card V) b ∧
    (score G = candidate (Fintype.card V) b ↔
      ∃ H : Finset V, H.card = b ∧ IsSplit G H) := by
  classical
  let D := (Fintype.card V : ℝ) - 1
  have hd : ∀ v, (G.degree v : ℝ) ≤ D := by
    intro v
    have hu : (G.degree v : ℝ) + 1 ≤ Fintype.card V := by
      exact_mod_cast G.degree_lt_card_verts v
    exact le_sub_iff_add_le.mpr hu
  have hsize : (pos G).card + (pos G)ᶜ.card = Fintype.card V := by
    rw [card_compl, Nat.add_sub_of_le (card_le_univ _)]
  have hs := flow_bound G hd
  obtain ⟨hu, he⟩ := envelope (pos G) (fun v => (bal G v).toNat) hn hb hsize
    (fun v _ => (bal_le G v).trans_lt (G.degree_lt_card_verts v)) (cut_le G)
  refine ⟨hs.trans hu, ?_, ?_⟩
  · intro hm
    have hh := he (hu.antisymm (hm.symm.trans_le hs))
    have hj := best_unique hn hh.1 hb
    have hhalf := best_half hn hh.1
    have hh' : (pos G)ᶜ.card ≤ (pos G).card := by omega
    obtain ⟨hi, ho⟩ := flow_eq G hd (hs.antisymm (hu.trans_eq hm.symm))
    refine ⟨(pos G)ᶜ, hj, cut_split G hh.2 hh' hi ?_⟩
    intro v hv
    have hv' : (G.degree v : ℝ) = ↑(Fintype.card V - 1) := by
      rw [Nat.cast_sub (by omega : 1 ≤ Fintype.card V), Nat.cast_one]
      exact ho v hv
    exact_mod_cast hv'
  · rintro ⟨H, hcard, hsplit⟩
    rw [split_score G hsplit, hcard]

/-- The maximum is realized on every vertex type of the given size. -/
theorem sharp_attainment (V : Type) [Fintype V] [DecidableEq V] {b : ℕ}
    (hb : Best (Fintype.card V) b) :
    ∃ H : Finset V, H.card = b ∧ (splitGraph H).Connected ∧
      score (splitGraph H) = candidate (Fintype.card V) b :=
  split_exists V b hb.1 hb.2.1.le

end SixthSombor
