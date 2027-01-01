/-
Copyright (c) 2026 Nicholas Amirsoleimani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicholas Amirsoleimani
-/
module

public import LeanPool.VertexGuards.Corners.Core.CapAlone

/-! # One triangle in place of `X`

Section 10. `X` is the smallest fragment that is not trivial. It is an M_j or an inner A
(`κ.jins = 0`). The darts `x : p → x'` and `y : y' → p` are its sides at the two links to the rest
`R` of `S`.
The result is `MinSide.cap_false`: if `X` is rigid, `S` has a good set of `k` vertices, a
contradiction.
Together with Proposition 9.2 this proves Proposition 6.2.

**The proof.** We replace `X` by a single triangle `E` with the loaded wall `x'y'`. The new
complex has a good
set `G₀` by induction. The set `G₁` is a solution for `X` alone that has the right vertices in
common with
`G₀`. The union of `G₀` and `G₁` is a good set of `S` with at most `k` vertices.

The parts, all in the namespace `VertexGuards.Reg`:

| file | content |
|---|---|
| `CapDefs` | the new complex `capReg`, the hypotheses `CapOf`, and the angles of `E`
(`MinSide.cap_angles`) |
| `CapRest` | the angles of the rest at `x'` and `y'` (`Side.rest_lt`) |
| `CapReg` | links and walls of the new complex, its weight (`CapOf.val6`) and its size
(`CapOf.card`) |
| `CapOk` | the new complex is a complex (`CapOf.ok`) |
| `CapLift` | flips of the new complex are flips of `S` in the rest (`CapOf.lift`) |
| `CapSolve`, `CapAlone` | solutions for `X` (`Side.with_two`, `Side.no_p`, `Side.with_x`,
`Side.with_y`) |
| `CapBack`, `CapLean` | Lemma 10.3 (`CapOf.gate_mark`, `CapOf.lean_x`, `CapOf.lean_y`) |
| `CapGlue` | the union is a good set (`CapOf.glue`, `CapOf.glue_two`) | -/

@[expose] public section

noncomputable section

namespace VertexGuards
namespace Reg

variable {D V : Type} [DecidableEq D] {r : Rule V} {S : Reg D V} {d x y : D} {k : ℕ}
  {X : Finset D} {κ : Gate D} {c₁ c₂ : V}

/-- **The result of Section 10**: a smallest nontrivial fragment that is an M_j or an inner A
is not rigid -/
theorem MinSide.cap_false (h : MinSide r S d X x y κ) (M : Min r S d k) (hj : κ.jins = 0)
    (hi : S.Inn X (S.org x)) (hr : S.Rigid X (S.org x) c₁ c₂) : False := by
  classical
  have H := h.side
  obtain ⟨o, oX, ox, oy⟩ := H.third M
  obtain ⟨α, β, γ, hA⟩ := h.cap_angles M hj hi hr
  have Q : CapOf r S d k X x y κ c₁ c₂ o α β γ := ⟨M, H, hj, hi, h.big, hr, oX, ox, oy, hA⟩
  have hval := Q.val6
  have hS := M.val
  have hv := H.vi hi
  rw [hj] at hv
  obtain ⟨j, hj1, hj2⟩ : ∃ j, (S.capReg X x o y α β γ).val6 = 18 * j + 6 ∧
      18 * j + (S.res X).val6 = 18 * k + 18 :=
    ⟨(S.capReg X x o y α β γ).val6 / 18, by omega, by omega⟩
  have hd : d ∈ (S.capReg X x o y α β γ).A :=
    Finset.mem_union_left _ (Finset.mem_sdiff.2 ⟨M.hd, H.nd⟩)
  obtain ⟨T₀, hT₀, G₀, hG₀, hgood⟩ := M.ih r _ Q.ok Q.card d hd j (le_of_eq hj1)
  -- the demand on the wall `o` of `E`
  have hoA : o ∈ T₀.A := by
    rw [hT₀.A]
    exact Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  obtain ⟨T, hT, hTs, hTX, rfl⟩ := Q.lift hT₀
  have hw : (S.capReg X x o y α β γ).Wall o := by
    refine ⟨Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)), ?_⟩
    refine Q.ok.glued.dmW o ?_ ?_
    · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    · change 0 < (if o = o then 1 else if o = x ∨ o = y then 0 else S.dm o)
      rw [ite_eq_left rfl]
      exact Nat.one_pos
  have ho : S.dst x ∈ G₀ ∨ S.org y ∈ G₀ := by
    have h1 := (hgood.2 o hoA).2.2.1 (by
      change 0 < (if o = o then 1 else if o = x ∨ o = y then 0 else T.dm o)
      rw [ite_eq_left rfl]
      exact Nat.one_pos)
    obtain ⟨w1, w2⟩ := hT₀.walls Q.ok hw
    obtain ⟨w3, w4⟩ := Q.corners
    rw [w1, w2, w3, w4] at h1
    exact h1
  obtain ⟨n1, n2, n3⟩ := H.three_names M
  -- two of the vertices `p`, `x'`, `y'` lie in `G₀`
  have two : ∀ a b, (a = S.org x ∨ a = S.dst x ∨ a = S.org y) →
      (b = S.org x ∨ b = S.dst x ∨ b = S.org y) → a ≠ b → a ∈ G₀ → b ∈ G₀ → False := by
    intro a b ha hb hab h1 h2
    obtain ⟨U, G₁, hU, hc, hf, k1, k2⟩ := H.with_two M hj hi ha hb
    have h3 : (G₀ ∪ G₁).card + 2 ≤ G₀.card + G₁.card := by
      have h4 := Finset.card_union_add_card_inter G₀ G₁
      have h5 : 2 ≤ (G₀ ∩ G₁).card := by
        have h6 : ({a, b} : Finset V) ⊆ G₀ ∩ G₁ := by
          intro v hv
          rcases Finset.mem_insert.1 hv with rfl | hv
          · exact Finset.mem_inter.2 ⟨h1, k1⟩
          · rw [Finset.mem_singleton.1 hv]
            exact Finset.mem_inter.2 ⟨h2, k2⟩
        have h7 := Finset.card_le_card h6
        rwa [Finset.card_pair hab] at h7
      omega
    have ha' : a ∈ G₀ ∪ G₁ := Finset.mem_union_left _ h1
    have hb' : b ∈ G₀ ∪ G₁ := Finset.mem_union_left _ h2
    refine Q.glue_two hT hTs hTX hgood hU hf Finset.subset_union_left Finset.subset_union_right
      (by omega) ?_ ?_
    · rcases ha with rfl | rfl | rfl
      · exact Or.inl ha'
      · exact Or.inr ha'
      · rcases hb with rfl | rfl | rfl
        · exact Or.inl hb'
        · exact Or.inr hb'
        · exact absurd rfl hab
    · rcases ha with rfl | rfl | rfl
      · exact Or.inl ha'
      · rcases hb with rfl | rfl | rfl
        · exact Or.inl hb'
        · exact absurd rfl hab
        · exact Or.inr hb'
      · exact Or.inr ha'
  -- `G₀` and `G₁` have one vertex in common
  have one : ∀ (a : V) (G₁ : Finset V), a ∈ G₀ → a ∈ G₁ → 18 * G₁.card ≤ (S.res X).val6 →
      (G₀ ∪ G₁).card ≤ k := by
    intro a G₁ h1 h2 h3
    have h4 := Finset.card_union_add_card_inter G₀ G₁
    have h5 : 0 < (G₀ ∩ G₁).card := Finset.card_pos.2 ⟨a, Finset.mem_inter.2 ⟨h1, h2⟩⟩
    omega
  rcases ho with ho | ho
  · by_cases hp : S.org x ∈ G₀
    · exact two _ _ (Or.inl rfl) (Or.inr (Or.inl rfl)) n1 hp ho
    by_cases hy : S.org y ∈ G₀
    · exact two _ _ (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) n3 ho hy
    obtain ⟨U, G₁, hU, hUt, hc, hf, k1, k2⟩ := H.with_x M hj hi
    exact Q.glue hT hTs hTX hgood hU hUt hf Finset.subset_union_left Finset.subset_union_right
      (one _ _ ho k1 hc) (Or.inr (Or.inl (Finset.mem_union_left _ ho))) (Or.inr (Or.inr k2))
  · by_cases hp : S.org x ∈ G₀
    · exact two _ _ (Or.inl rfl) (Or.inr (Or.inr rfl)) n2 hp ho
    by_cases hx : S.dst x ∈ G₀
    · exact two _ _ (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) n3 hx ho
    obtain ⟨U, G₁, hU, hUt, hc, hf, k1, k2⟩ := H.with_y M hj hi
    exact Q.glue hT hTs hTX hgood hU hUt hf Finset.subset_union_left Finset.subset_union_right
      (one _ _ ho k1 hc) (Or.inr (Or.inr k2)) (Or.inr (Or.inl (Finset.mem_union_left _ ho)))

end Reg
end VertexGuards
