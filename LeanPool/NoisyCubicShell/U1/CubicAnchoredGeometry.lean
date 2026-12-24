/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.NoisyCubicShell.U1.CubicWeightedMixed
public import LeanPool.NoisyCubicShell.U1.CubicTripleCore

/-! # Cubic Anchored Geometry -/

@[expose] public section
namespace U1.Chi.Descent
open Finset
noncomputable section

/-- A dyadic box in the signed original cubic coordinates, not a cube-shell approximation. -/
def inBox (n : ℕ) (x : Site) : Prop :=
  let R : ℤ := 2 ^ n
  (-R ≤ x.1 ∧ x.1 ≤ R) ∧ (-R ≤ x.2.1 ∧ x.2.1 ≤ R) ∧ (-R ≤ x.2.2 ∧ x.2.2 ≤ R)

theorem halve_box {n : ℕ} {x : Site} (hx : inBox (n + 1) x) : inBox n (siteQuotient 1 x) :=
  by
  simp only [inBox, pow_succ] at hx
  simp only [inBox, siteQuotient, resolution, pow_one, Nat.cast_ofNat]
  omega

theorem sub_box {n : ℕ} {x y : Site} (hx : inBox n x) (hy : inBox n y) :
    inBox (n + 1) (x - y) :=
  by
  simp only [inBox, pow_succ, Prod.fst_sub, Prod.snd_sub] at *
  omega

/-- Recover the exact signed site from one parity vector and its high coordinates. -/
theorem site_halve_reconstruct (x : Site) :
    x = (2 : ℕ) • siteQuotient 1 x + siteResidue 1 x :=
  by
  rcases x with ⟨a, b, c⟩
  apply Prod.ext <;> dsimp [siteResidue, siteQuotient, resolution]
  · omega
  · apply Prod.ext <;> dsimp <;> omega

/-- A proper subset of a minimal vanishing family cannot contain a zero singleton. -/
theorem minimal_nonzero_of_two {I : Type*} {f : I → RF} {u : Finset I} (hm : MinimalBlock f u)
    (htwo : 2 ≤ u.card) {i : I} (hi : i ∈ u) : f i ≠ 0 := by
  classical
  have hs : ({ i } : Finset I) ⊂ u :=
    Finset.ssubset_iff_subset_ne.mpr
      ⟨singleton_subset_iff.mpr hi, fun e => by simp [← e] at htwo⟩
  simpa using hm.2.2 _ hs (singleton_nonempty i)

/-- Restrict a minimal relation to its actual support as the index type. No new
terms are introduced by completing the support to its finite universe. -/
theorem minimal_restrict {I : Type*} {u : Finset I} {f : I → RF} (h : MinimalBlock f u) :
    MinimalBlock (fun i : ↥u => f i.val) univ := by
  classical
  let emb : ↥u ↪ I := ⟨Subtype.val, Subtype.val_injective⟩
  have eq : univ.map emb = u := by ext i; simp [emb]
  have NonemptyI : Nonempty ↥u := by
    obtain ⟨i, hi⟩ := h.1
    exact ⟨⟨i, hi⟩⟩
  refine ⟨univ_nonempty, ?_, ?_⟩
  · have S := (congrArg (fun X : Finset I => ∑ i ∈ X, f i) eq).trans h.2.1
    simpa only [sum_map, emb, Function.Embedding.coeFn_mk] using S
  · intro t ht htn
    have hs : t.map emb ⊂ u := by exact (Finset.map_ssubset_map.mpr ht).trans_le eq.le
    simpa only [sum_map, emb, Function.Embedding.coeFn_mk] using h.2.2 _ hs htn.map

/-- Translate sites and normalize the chosen anchor's coefficient. The original
weighted sum equals a fixed nonzero multiple of the recentered, reweighted sum,
on every subset and without assuming distinct sites. -/
theorem minimal_translate_anchor {I : Type*} (c : I → RF) (p : I → Site) (a : I)
    (hc : c a ≠ 0) (u : Finset I) :
    MinimalBlock (fun i => c i * siteM (p i)) u ↔
      MinimalBlock (fun i => (c i / c a) * siteM (p i - p a)) u :=
  by
  have e (i : I) :
    c i * siteM (p i) = (c a * siteM (p a)) * ((c i / c a) * siteM (p i - p a)) :=
    by
    have factor : siteM (p i - p a) * siteM (p a) = siteM (p i) := by
      rw [← siteM_add_cubic, sub_add_cancel]
    field_simp [hc]
    linear_combination (c i) * factor.symm
  have tr (t : Finset I) :
    (∑ i ∈ t, c i * siteM (p i)) = 0 ↔ (∑ i ∈ t, (c i / c a) * siteM (p i - p a)) = 0 :=
    by
    rw [Finset.sum_congr rfl (fun i (_ : i ∈ t) => e i)]
    rw [← mul_sum, mul_eq_zero]
    simp [hc, siteM_nonzero]
  unfold MinimalBlock
  rw [tr]
  exact
    and_congr_right
      (fun _ =>
        and_congr_right
          (fun _ =>
            ⟨fun h t ht hn hz => h t ht hn ((tr t).mpr hz), fun h t ht hn hz =>
              h t ht hn ((tr t).mp hz)⟩))

end
end U1.Chi.Descent
