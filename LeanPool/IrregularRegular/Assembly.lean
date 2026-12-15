/-
Copyright (c) 2026 Quanyu Tang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quanyu Tang
-/

/- Modified by Lean Pool for integration and the pinned toolchain. -/

module

public import LeanPool.IrregularRegular.Correction
public import LeanPool.IrregularRegular.UnionBound
import Mathlib.Tactic

/-! Quantitative combination of the per-type lower tail and the discrepancy upper tail. -/

@[expose] public section

open Finset MeasureTheory
open scoped ENNReal BigOperators Sym2

namespace IrregularRegular

/-- All ordered signed requests on the two anti-diagonals; the list may keep
both orders because the candidate event is symmetric in the requested degrees. -/
def requestTypes (d : ℕ) : Finset Request :=
  ((range d).product ({false, true} : Finset Bool)).image
      (fun t => ⟨t.1, d - 1 - t.1, t.2⟩) ∪
    ((range (d - 1)).product ({false, true} : Finset Bool)).image
      (fun t => ⟨t.1, d - 2 - t.1, t.2⟩)

/-- There are at most `4d` signed requests on the two diagonals. -/
theorem card_requestTypes_le (d : ℕ) : (requestTypes d).card ≤ 4 * d := by
  unfold requestTypes
  refine (card_union_le _ _).trans ((add_le_add card_image_le card_image_le).trans ?_)
  have h₁ : ((range d).product ({false, true} : Finset Bool)).card = d * 2 := by
    rw [Finset.product_eq_sprod, card_product, card_range, show ({false, true} : Finset Bool).card =
      2 by decide]
  have h₂ : ((range (d - 1)).product ({false, true} : Finset Bool)).card = (d - 1) * 2 := by
    rw [Finset.product_eq_sprod, card_product, card_range, show ({false, true} : Finset Bool).card =
      2 by decide]
  rw [h₁, h₂]
  omega

/-- Each request permitted by the integer lattice occurs in the finite list. -/
theorem mem_requestTypes {d : ℕ} (r : Request) (h : AllowedType d r.a r.b) (hd : 2 ≤ d) :
    r ∈ requestTypes d := by
  rcases h with ⟨ha, hb, hsum | hsum⟩
  · apply mem_union_right
    refine mem_image.mpr ⟨(r.a, r.delete), mem_product.mpr ⟨mem_range.mpr (by omega), ?_⟩, ?_⟩
    · cases r.delete <;> simp
    · cases r with | mk a b p => simp_all; omega
  · apply mem_union_left
    refine mem_image.mpr ⟨(r.a, r.delete), mem_product.mpr ⟨mem_range.mpr ha, ?_⟩, ?_⟩
    · cases r.delete <;> simp
    · cases r with | mk a b p => simp_all; omega

/-- Every indexed request is permitted, including both orientations. -/
theorem allowed_of_mem_requestTypes {d : ℕ} (r : Request) (hr : r ∈ requestTypes d) (hd : 2 ≤ d) :
    AllowedType d r.a r.b := by
  rw [requestTypes, mem_union] at hr
  rcases hr with h | h
  · obtain ⟨⟨a, p⟩, ha, rfl⟩ := mem_image.mp h
    have hlt : a < d := mem_range.mp (mem_product.mp ha).1
    unfold AllowedType
    dsimp
    omega
  · obtain ⟨⟨a, p⟩, ha, rfl⟩ := mem_image.mp h
    have hlt : a < d - 1 := mem_range.mp (mem_product.mp ha).1
    unfold AllowedType
    dsimp
    omega

/-- Mean pool size for one signed request. -/
noncomputable def supplyMean {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (r : Request) : ℝ :=
  ∑ e ∈ G.edgeFinset, (labelMeasure V).real (edgeCandidateEvent G r.a r.b r.delete e)

/-- If the mean of each supply pool is at least `m`, the explicit probability
budget and numerical separation yield the desired spanning graph. `Reduction.lean`
obtains the mean lower bound by summing the single-edge bounds. -/
theorem exact_from_supplyMean {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ} (hd : 2 ≤ d) (hG : G.IsRegularOfDegree d)
    (q : Fin (d + 1) → ℕ) (hq : Admissible d (Fintype.card V) q)
    (m B : ℝ) (hm : 0 < m) (hB : 0 < B)
    (hlower : ∀ r ∈ requestTypes d, m ≤ supplyMean G r)
    (hgap : 6 * (d : ℝ) * B < m / 2)
    (hbudget : (2 * (d : ℝ) * ((d : ℝ) * Real.sqrt (Fintype.card V : ℝ) +
          (d : ℝ) * ((d : ℝ) + 1))) / B +
        (4 * (d : ℝ)) * (4 * ((2 * d * (d + 1) ^ 2 : ℕ) : ℝ) / m) < 1) :
    ∃ (H : SimpleGraph V) (_ : DecidableRel H.Adj), H ≤ G ∧
      ∀ i : Fin (d + 1), degreeCount H i.val = q i := by
  classical
  let μ := labelMeasure V
  let T := requestTypes d
  let D : Set (V → ℝ) := {x | B < refinedNorm G d q x}
  let F (r : Request) : Set (V → ℝ) := {x | ((candidatePool G x r).card : ℝ) < m / 2}
  let p := (2 * (d : ℝ) * ((d : ℝ) * Real.sqrt (Fintype.card V : ℝ) + (d : ℝ) * ((d : ℝ) + 1))) / B
  let u := 4 * ((2 * d * (d + 1) ^ 2 : ℕ) : ℝ) / m
  have hu0 : 0 ≤ u := by dsimp [u]; positivity
  have hp0 : 0 ≤ p := by dsimp [p]; positivity
  have hD : μ D ≤ ENNReal.ofReal p := refinedNorm_upper_tail G hG q hq B hB
  have hF (r : Request) (hr : r ∈ T) : μ (F r) ≤ ENNReal.ofReal u := by
    have hrm := hlower r hr
    have hpM : 0 < supplyMean G r := hm.trans_le hrm
    have ht := candidate_lower_tail G d hG r.a r.b r.delete (supplyMean G r) rfl hpM
    have hsub : F r ⊆ {x | (∑ e ∈ G.edgeFinset,
        (edgeCandidateEvent G r.a r.b r.delete e).indicator (1 : (V → ℝ) → ℝ) x) < supplyMean G r /
          2} := by
      intro x hx
      change ((candidatePool G x r).card : ℝ) < m / 2 at hx
      change (∑ e ∈ G.edgeFinset, _) < _
      rw [← card_candidatePool_eq_sum]
      linarith only [hrm, hx]
    exact (measure_mono hsub).trans (ht.trans (ENNReal.ofReal_le_ofReal
      (div_le_div_of_nonneg_left (by positivity) hm hrm)))
  have hP : ENNReal.ofReal p + ∑ _r ∈ T, ENNReal.ofReal u < 1 := by
    rw [sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast T.card,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg T.card), ← ENNReal.ofReal_add hp0 (by positivity),
      ← ENNReal.ofReal_one]
    apply ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0 : ℝ) < 1) |>.2
    have hc : (T.card : ℝ) ≤ 4 * (d : ℝ) := by exact_mod_cast card_requestTypes_le d
    exact (add_le_add le_rfl (mul_le_mul_of_nonneg_right hc hu0)).trans_lt hbudget
  obtain ⟨x, hxD, hxF⟩ := exists_avoiding_bad_events μ T D F (ENNReal.ofReal p)
    (fun _ => ENNReal.ofReal u) hD hF hP
  apply exact_from_pool_sizes G hd hG q hq x
  intro r hr
  have hx := hxF r (mem_requestTypes r hr hd)
  have hX : refinedNorm G d q x ≤ B := le_of_not_gt hxD
  have hR : m / 2 ≤ ((candidatePool G x r).card : ℝ) := le_of_not_gt hx
  exact ((mul_le_mul_of_nonneg_left hX (by positivity)).trans_lt hgap).trans_le hR

end IrregularRegular
