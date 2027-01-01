/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Paper.Pure.Separation.Neighborhoods.Spec
public import Mathlib.Topology.EMetricSpace.Diam

/-! # Cover: Patch Type -/

public section

open Set

namespace PLaplace.Paper

private theorem len_sub_lt_of_ediam_lt {n : ℕ} {O : Set (Fin n → ℝ)} {s : ℝ} (hs : 0 < s)
    (hdiam : Metric.ediam ((WithLp.toLp 2 : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)) '' O) <
      ENNReal.ofReal s) {x y : Fin n → ℝ} (hx : x ∈ O) (hy : y ∈ O) :
    len (x - y) < s := by
  apply (ENNReal.ofReal_lt_ofReal_iff hs).1
  rw [← norm_toLp_eq_len, WithLp.toLp_sub, ← dist_eq_norm, ← edist_dist]
  exact (Metric.edist_le_ediam_of_mem (mem_image_of_mem _ hx) (mem_image_of_mem _ hy)).trans_lt
    hdiam

/-- `lem:cover#patch-type`: if a patch of diameter below `δ₁ / 6`
meets the closed `δ₁ / 6`-neighborhood of a piece, the entire patch lies in the open
`δ₁ / 3`-neighborhood of that piece and hence in its unique separating neighborhood.
If no piece has such a contact, the patch is source-free. -/
theorem lem_cover.patch_type {n : ℕ} (P : Problem)
    (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (K : Fin 4 → Set ↥(P.carrier Ω)) (hK : ∀ i, IsCompact (K i))
    (hdisj : Pairwise (Function.onFun Disjoint K))
    (δ₁ : ℝ) (hδ₁ : 0 < δ₁) (hδgap : ENNReal.ofReal δ₁ ≤ separationGap P Ω K hK hdisj)
    (O : Set (Fin n → ℝ)) (hO : O ⊆ P.carrier Ω)
    (hdiam : Metric.ediam ((WithLp.toLp 2 : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)) '' O) <
      ENNReal.ofReal (δ₁ / 6)) :
    let distPiece (i : Fin 4) (x : Fin n → ℝ) : ENNReal :=
      ⨅ y ∈ K i, ENNReal.ofReal (len (x - (y : Fin n → ℝ)))
    let near (i : Fin 4) := {x | distPiece i x ≤ ENNReal.ofReal (δ₁ / 6)}
    (∀ i, (O ∩ near i).Nonempty →
      O ⊆ {x | distPiece i x < ENNReal.ofReal (δ₁ / 3)} ∧
        O ⊆ Subtype.val '' separationNbhd P Ω K hK hdisj i ∧
        ∀ j, O ⊆ Subtype.val '' separationNbhd P Ω K hK hdisj j → j = i) ∧
    ((¬ ∃ i, (O ∩ near i).Nonempty) →
      Disjoint O {x | (⨅ i, distPiece i x) ≤ ENNReal.ofReal (δ₁ / 6)}) := by
  intro distPiece near
  have hscale : ENNReal.ofReal (δ₁ / 3) ≤ separationGap P Ω K hK hdisj / 3 := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 3)]
    norm_num
    gcongr
  refine ⟨?_, ?_⟩
  · intro i hi
    obtain ⟨x, hx, hxnear⟩ := hi
    have hstrict : O ⊆ {y | distPiece i y < ENNReal.ofReal (δ₁ / 3)} := by
      intro y hy
      have hyx := len_sub_lt_of_ediam_lt (by positivity) hdiam hy hx
      have hbudget : δ₁ / 6 < δ₁ / 3 - len (y - x) := by linarith
      have hxlt : distPiece i x < ENNReal.ofReal (δ₁ / 3 - len (y - x)) :=
        (show distPiece i x ≤ ENNReal.ofReal (δ₁ / 6) from hxnear).trans_lt
          ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 hbudget)
      simp only [distPiece, iInf_lt_iff] at hxlt
      obtain ⟨z, hz, hxz⟩ := hxlt
      have hxz' := (ENNReal.ofReal_lt_ofReal_iff (by linarith)).1 hxz
      change distPiece i y < ENNReal.ofReal (δ₁ / 3)
      calc
        distPiece i y ≤ ENNReal.ofReal (len (y - (z : Fin n → ℝ))) := iInf₂_le z hz
        _ < ENNReal.ofReal (δ₁ / 3) := by
          apply (ENNReal.ofReal_lt_ofReal_iff (show 0 < δ₁ / 3 by positivity)).2
          linarith [len_sub_le y x (z : Fin n → ℝ)]
    have hiN : O ⊆ Subtype.val '' separationNbhd P Ω K hK hdisj i := by
      intro y hy
      exact ⟨⟨y, hO hy⟩, (hstrict hy).trans_le hscale, rfl⟩
    refine ⟨hstrict, hiN, fun j hj => ?_⟩
    by_contra hji
    have hNj := (separationNbhd_spec P Ω K hK hdisj).2.2 hji
    obtain ⟨zj, hzj, heqj⟩ := hj hx
    obtain ⟨zi, hzi, heqi⟩ := hiN hx
    have heq : zj = zi := Subtype.ext (heqj.trans heqi.symm)
    exact (Set.disjoint_left.mp hNj) hzj (heq ▸ hzi)
  · intro hnone
    refine Set.disjoint_left.2 fun x hx hdist => ?_
    obtain ⟨i, hi⟩ := exists_eq_ciInf_of_finite (f := fun i => distPiece i x)
    exact hnone ⟨i, x, hx, hi.trans_le hdist⟩

end PLaplace.Paper

end
