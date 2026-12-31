/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Geometry.HostSourceFamily
public import LeanPool.Hilbert16.Algebra.MvPolynomial.LagrangeDegreeBounds
public import Mathlib.Algebra.MvPolynomial.CommRing

/-! Bounds for the actual source grids and interpolants (§§2.1–2.3, lines 170–227).
Only the bottom root count uses the supplied geometry; all other bounds are algebraic. -/

@[expose] public section

noncomputable section
namespace Hilbert16.HostSourceFamily
open SamplingData

/-- The source factors have degrees at most `2s`, `2s`, and one.
Source: §2.1, lines 170–179. The Chebyshev degree is `s`; the height product has
`2s` linear factors. Apply the sum, product and power degree bounds to the formulas. -/
theorem sourceFactor_degrees {s : ℕ} (hs : 2 ≤ s) :
    (APolynomial s).totalDegree ≤ 2 * s ∧
    (BPolynomial s).totalDegree ≤ 2 * s ∧ CPolynomial.totalDegree ≤ 1 := by
  have hq : (qPolynomial s).totalDegree ≤ 2 * s := by
    have ht := MvPolynomial.totalDegree_univariateLift_le (ChebyshevData.T s) (0 : Fin 2)
    have hT : (ChebyshevData.T s).natDegree = s := by
      simp [ChebyshevData.T, Polynomial.Chebyshev.natDegree_T]
    rw [hT] at ht
    have hm := MvPolynomial.totalDegree_mul (MvPolynomial.C (1 / 2 : ℝ))
      ((ChebyshevData.T s).eval₂ MvPolynomial.C (MvPolynomial.X (0 : Fin 2)))
    have hp := MvPolynomial.totalDegree_pow
      (MvPolynomial.C (1 / 2 : ℝ) *
        (ChebyshevData.T s).eval₂ MvPolynomial.C (MvPolynomial.X (0 : Fin 2))) 2
    simp only [MvPolynomial.totalDegree_C] at hm
    unfold qPolynomial
    omega
  have hr : ((ChebyshevData.R s).eval₂ MvPolynomial.C
      (MvPolynomial.X (1 : Fin 2))).totalDegree ≤ 2 * s := by
    unfold ChebyshevData.R
    rw [Polynomial.eval₂_finsetProd]
    apply (MvPolynomial.totalDegree_finsetProd _ _).trans
    calc
      _ ≤ ∑ _i : Fin (2 * s), 1 := by
        apply Finset.sum_le_sum
        intro i hi
        simpa using MvPolynomial.totalDegree_sub
          (MvPolynomial.X (1 : Fin 2)) (MvPolynomial.C (ChebyshevData.level s i))
      _ = 2 * s := by simp
  have hy : ((MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) ℝ) ^ 2).totalDegree ≤
      2 * s := by simp; omega
  have hε : (MvPolynomial.C (ChebyshevData.epsilon s) *
      (ChebyshevData.R s).eval₂ MvPolynomial.C
        (MvPolynomial.X (1 : Fin 2))).totalDegree ≤ 2 * s := by
    exact (MvPolynomial.totalDegree_mul _ _).trans (by simpa using hr)
  refine ⟨?_, ?_, ?_⟩
  · exact (MvPolynomial.totalDegree_sub _ _).trans (max_le
      ((MvPolynomial.totalDegree_add _ _).trans (max_le hq hy)) (by simp))
  · exact (MvPolynomial.totalDegree_sub _ _).trans (max_le
      ((MvPolynomial.totalDegree_add _ _).trans (max_le hq
        ((MvPolynomial.totalDegree_add _ _).trans (max_le hy hε)))) (by simp))
  · exact (MvPolynomial.totalDegree_sub _ _).trans (by simp)

/-- Evaluation of the source A/B slices agrees with the scalar source functions.
Source: §2.1, line 179. Evaluation commutes with both coordinate lifts. -/
theorem sourceSlice_eval (s : ℕ) (x y : ℝ) :
    (atHeight (APolynomial s) y).eval x = ChebyshevData.A s (x, y) ∧
    (atHeight (BPolynomial s) y).eval x = ChebyshevData.B s (x, y) := by
  have hl (P : Polynomial ℝ) (i : Fin 2) :
      atHeight (P.eval₂ MvPolynomial.C (MvPolynomial.X i)) y =
        P.eval₂ Polynomial.C (if i = 0 then Polynomial.X else Polynomial.C y) := by
    unfold atHeight
    rw [Polynomial.hom_eval₂]
    congr 1
    · ext r
      simp
    · simp
  have hx (P : Polynomial ℝ) : atHeight
      (P.eval₂ MvPolynomial.C (MvPolynomial.X 0)) y = P := by
    simpa using hl P 0
  have hy (P : Polynomial ℝ) : atHeight
      (P.eval₂ MvPolynomial.C (MvPolynomial.X 1)) y = Polynomial.C (P.eval y) := by
    simpa [Polynomial.eval₂_at_apply] using hl P 1
  have ha : atHeight (APolynomial s) y =
      (Polynomial.C (1 / 2 : ℝ) * ChebyshevData.T s) ^ 2 + Polynomial.C y ^ 2 - 1 := by
    simp only [APolynomial, qPolynomial, atHeight, map_sub, map_add, map_pow, map_mul,
      MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X',
      ite_eq_right (by decide : (1 : Fin 2) ≠ 0), map_one]
    rw [← atHeight, hx]
  have hb : atHeight (BPolynomial s) y =
      (Polynomial.C (1 / 2 : ℝ) * ChebyshevData.T s) ^ 2 +
        (Polynomial.C y ^ 2 + Polynomial.C (ChebyshevData.epsilon s) *
          Polynomial.C ((ChebyshevData.R s).eval y)) - 1 := by
    simp only [BPolynomial, qPolynomial, atHeight, map_sub, map_add, map_pow, map_mul,
      MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X',
      ite_eq_right (by decide : (1 : Fin 2) ≠ 0), map_one]
    rw [← atHeight, hx, ← atHeight, hy]
  rw [ha, hb]
  simp only [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_pow,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_one,
    ChebyshevData.A, ChebyshevData.B, ChebyshevData.q, ChebyshevData.f, ChebyshevData.H]
  constructor <;> ring

/-- Every horizontal A/B slice has at most `2s` distinct real roots.
Source: the source equations §2.1, lines 178–179. The variable part has degree `2s`;
the height contributes only a constant. The zero polynomial also satisfies the root bound. -/
theorem sourceRows_card (s : ℕ) (y : ℝ) :
    (rowRoots (APolynomial s) y).card ≤ 2 * s ∧
    (rowRoots (BPolynomial s) y).card ≤ 2 * s := by
  have hp (c : ℝ) :
      ((Polynomial.C (1 / 2 : ℝ) * ChebyshevData.T s) ^ 2 + Polynomial.C c).natDegree ≤
        2 * s := by
    have ht : (ChebyshevData.T s).natDegree = s := by
      simp [ChebyshevData.T, Polynomial.Chebyshev.natDegree_T]
    apply (Polynomial.natDegree_add_le _ _).trans
    apply max_le _ (by simp)
    apply (Polynomial.natDegree_pow_le).trans
    have hm := Polynomial.natDegree_mul_le
      (p := Polynomial.C (1 / 2 : ℝ)) (q := ChebyshevData.T s)
    simp only [Polynomial.natDegree_C, zero_add, ht] at hm
    omega
  have ha : atHeight (APolynomial s) y =
      (Polynomial.C (1 / 2 : ℝ) * ChebyshevData.T s) ^ 2 + Polynomial.C (y ^ 2 - 1) := by
    apply Polynomial.funext
    intro x
    rw [(sourceSlice_eval s x y).1]
    simp [ChebyshevData.A, ChebyshevData.q, ChebyshevData.f]
    ring
  have hb : atHeight (BPolynomial s) y =
      (Polynomial.C (1 / 2 : ℝ) * ChebyshevData.T s) ^ 2 +
        Polynomial.C (ChebyshevData.H s y - 1) := by
    apply Polynomial.funext
    intro x
    rw [(sourceSlice_eval s x y).2]
    simp [ChebyshevData.B, ChebyshevData.q, ChebyshevData.f]
    ring
  constructor
  · exact (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans
      (ha ▸ hp (y ^ 2 - 1)))
  · exact (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans
      (hb ▸ hp (ChebyshevData.H s y - 1)))

/-- The complete corner interpolation rows have at most `2s` points.
Source: §2.2, line 199. Upper rows satisfy the slice root bound. At the bottom,
the supplied geometry puts the A roots in a pair and the B roots in a pair;
the union therefore has at most four elements, which is at most `2s`. -/
theorem interpolationRows_card {s : ℕ} (d : Data s) (j : Fin (2 * s + 1)) :
    (interpolationRows s j).card ≤ 2 * s := by
  classical
  unfold interpolationRows
  split_ifs with hj
  · obtain ⟨a, ha, hpair⟩ := d.labeling.geometry.unused_bottom_pair
    have hA : rowRoots (APolynomial s) ChebyshevData.bottomLevel ⊆ {-a, a} := by
      intro x hx
      have he := Polynomial.isRoot_of_mem_roots (Multiset.mem_toFinset.mp hx)
      change (atHeight (APolynomial s) ChebyshevData.bottomLevel).eval x = 0 at he
      rw [(sourceSlice_eval _ _ _).1] at he
      have h := (hpair (x, ChebyshevData.bottomLevel)).mp
        ⟨he, by simp [ChebyshevData.C]⟩
      rcases h with h | h <;> simp_all only [Prod.mk.injEq, and_true,
        Finset.mem_insert, Finset.mem_singleton, or_true, true_or]
    have hB : rowRoots (BPolynomial s) ChebyshevData.bottomLevel ⊆
        {-d.labeling.geometry.halfWidth, d.labeling.geometry.halfWidth} := by
      intro x hx
      have he := Polynomial.isRoot_of_mem_roots (Multiset.mem_toFinset.mp hx)
      change (atHeight (BPolynomial s) ChebyshevData.bottomLevel).eval x = 0 at he
      rw [(sourceSlice_eval _ _ _).2] at he
      have h := (d.labeling.geometry.bottom_iff (x, ChebyshevData.bottomLevel)).mp
        ⟨he, by simp [ChebyshevData.C]⟩
      rcases h with h | h <;> simp_all only [Prod.mk.injEq, and_true,
        Finset.mem_insert, Finset.mem_singleton, or_true, true_or]
    have hAc : (rowRoots (APolynomial s) ChebyshevData.bottomLevel).card ≤ 2 :=
      (Finset.card_le_card hA).trans (by simpa using Finset.card_insert_le _ {_})
    have hBc : (rowRoots (BPolynomial s) ChebyshevData.bottomLevel).card ≤ 2 :=
      (Finset.card_le_card hB).trans (by simpa using Finset.card_insert_le _ {_})
    have hu := Finset.card_union_le
      (rowRoots (APolynomial s) ChebyshevData.bottomLevel)
      (rowRoots (BPolynomial s) ChebyshevData.bottomLevel)
    have hs := d.two_le
    omega
  · exact (sourceRows_card s (rowHeight s j)).1

/-- Degree of the ordinary tensor sampler, with arbitrary indicator values and heights.
Source: §2.3, line 227. Each summand is an outer basis of degree `n-1` times
an interpolant of degree at most `r-1`; finite sums preserve the bound. -/
theorem samplerOnRows_degree_le {n : ℕ} (s r : ℕ) (heights : Fin n → ℝ)
    (rows : Fin n → Finset ℝ) (hrows : ∀ j, (rows j).card ≤ r) (E : Set (ℝ × ℝ)) :
    (samplerOnRows s heights rows E).totalDegree ≤ (n - 1) + (r - 1) := by
  classical
  unfold samplerOnRows
  apply MvPolynomial.totalDegree_finsetSum_le
  intro j hj
  have hb := (MvPolynomial.totalDegree_univariateLift_le
    (Lagrange.basis Finset.univ heights j) (1 : Fin 2)).trans
    (lagrangeBasis_degree_le Finset.univ heights j (Finset.mem_univ j))
  simp only [Finset.card_univ, Fintype.card_fin] at hb
  have hr : ((Lagrange.interpolate (rows j) id
      (fun x ↦ if (x, heights j) ∈ edgeSamples s E then (1 : ℝ) else 0)).eval₂
        MvPolynomial.C (MvPolynomial.X (0 : Fin 2))).totalDegree ≤ r - 1 := by
    simp only [Lagrange.interpolate_apply, Polynomial.eval₂_finsetSum,
      Polynomial.eval₂_mul, Polynomial.eval₂_C]
    apply MvPolynomial.totalDegree_finsetSum_le
    intro x hx
    apply (MvPolynomial.totalDegree_mul _ _).trans
    simp only [MvPolynomial.totalDegree_C, zero_add]
    exact ((MvPolynomial.totalDegree_univariateLift_le _ _).trans
      (lagrangeBasis_degree_le (rows j) id x hx)).trans (Nat.sub_le_sub_right (hrows j) 1)
  exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add hb hr)

/-- The source weights and samplers have the stated budgets for all real parameters.
Source: §§2.2–2.3, lines 199–227. Apply the two tensor degree estimates to the
actual root finsets; no positivity of the nodal values is required. -/
theorem sourceInterpolation_degrees {s : ℕ} (d : Data s) :
    (∀ F τ, (weight d F τ).totalDegree ≤ 8 * s - 2) ∧
    (∀ e, (sampler d e).totalDegree ≤
      match component d.labeling.geometry e with
      | .A => 3 * s - 2
      | .B => 3 * s - 1
      | .C => 0) := by
  classical
  refine ⟨fun F τ ↦ positiveInterpolant_degree_le d.two_le _ _ (interpolationRows_card d) _, ?_⟩
  intro e
  unfold sampler
  cases component d.labeling.geometry e with
  | A =>
    have h := samplerOnRows_degree_le s (2 * s) (SamplingData.d s)
      (fun j ↦ rowRoots (APolynomial s) (SamplingData.d s j))
      (fun j ↦ (sourceRows_card s _).1) (edgeSet d.labeling.geometry e)
    have hs := d.two_le
    exact h.trans (show (s - 1) + (2 * s - 1) ≤ 3 * s - 2 by omega)
  | B =>
    have h := samplerOnRows_degree_le s (2 * s) (SamplingData.e s)
      (fun j ↦ rowRoots (BPolynomial s) (SamplingData.e s j))
      (fun j ↦ (sourceRows_card s _).2) (edgeSet d.labeling.geometry e)
    have hs := d.two_le
    exact h.trans (show (s + 1 - 1) + (2 * s - 1) ≤ 3 * s - 1 by omega)
  | C => simp

end Hilbert16.HostSourceFamily
