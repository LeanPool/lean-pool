/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module

public import LeanPool.Gichev.Extension.ConeBounds

/-!
# Plane avoidance for a diagonal quadratic cone on the sphere
-/

@[expose] public section

open MvPolynomial
noncomputable section
namespace Conic
/-- The three coordinates have sum of squares equal to one. -/
def unit (z : Fin 3 → ℝ) := z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 = 1

/-- Lemma on noncoverage in principal axes, with two positive eigenvalues normalized
    so the smaller one is 1. The proof uses a rational parametrization. -/
theorem avoid_planes {α β : ℝ} (hα : 1 < α) (hβ : β < 0)
    (P : Finset ((Fin 3 → ℝ) × ℝ)) (hP : ∀ p ∈ P, p.1 ≠ 0) :
    ∃ z, unit z ∧ cone α β z = 0 ∧
        ∀ p ∈ P, p.1 0 * z 0 + p.1 1 * z 1 + p.1 2 * z 2 ≠ p.2 := by
  have hA0 : 0 ≤ -β / (α - β) := div_nonneg (by linarith) (by linarith)
  have hB0 : 0 ≤ -β / (1 - β) := div_nonneg (by linarith) (by linarith)
  have hA : (α - β) * (√(-β / (α - β))) ^ 2 = -β := by
    rw [Real.sq_sqrt hA0]
    field_simp [show α - β ≠ 0 by linarith]
  have hB : (1 - β) * (√(-β / (1 - β))) ^ 2 = -β := by
    rw [Real.sq_sqrt hB0]
    field_simp [show 1 - β ≠ 0 by linarith]
  generalize √(-β / (α - β)) = A at hA
  generalize √(-β / (1 - β)) = B at hB
  have hfin := P.finite_toSet.biUnion (fun p hp => finite_params hα hβ hA hB p.1 p.2 (hP p hp))
  obtain ⟨u, hu⟩ := hfin.infinite_compl.nonempty
  obtain ⟨y, hy1, hy2⟩ := conic_point hα hβ hA hB u
  refine ⟨![A * (1 - u ^ 2) / (1 + u ^ 2), y, 2 * B * u / (1 + u ^ 2)],
    by simpa [unit] using hy1, by simpa [cone] using hy2, ?_⟩
  intro p hp he
  apply hu
  simp only [Set.mem_iUnion]
  exact ⟨p, hp, y, hy1, by simpa using he⟩

theorem move_square {a b : ℝ} (ha : 1 < a) (hb : b < 0) (x : ℝ) :
    ∃ z, unit z ∧ cone a b z = 0 ∧ z 0 ^ 2 ≠ x ^ 2 := by
  classical
  let e : Fin 3 → ℝ := ![1, 0, 0]
  have en : e ≠ 0 := by intro h; have := congrFun h 0; simp [e] at this
  obtain ⟨z, h, h', hp⟩ := avoid_planes ha hb {(e, x), (e, -x)}
    (by
      intro p h
      simp only [Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with rfl|rfl <;> exact en)
  refine ⟨z, h, h', ?_⟩
  intro hq
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hq with he|he
  · apply hp (e, x) (by simp)
    simpa [e] using he
  · apply hp (e, -x) (by simp)
    simpa [e] using he

theorem Plus.pair {α β : ℝ} (p : Plus α β) : (U α β).IsHomogeneous 5 ∧
    (V α β).IsHomogeneous 5 ∧ lap (U α β) = 0 ∧ lap (V α β) = 0 ∧
      LinearIndependent ℝ ![U α β, V α β] := by
  have hα := p.ha
  have hβ := p.hb
  have h3 := p.pos
  have h4 : 2 * β + (α + β) + 5 ≠ 0 := by obtain ⟨_, u, _, v⟩ := p.bounds; linarith
  obtain ⟨hU, hV⟩ := harmonic_pair p.rel p.prod
  unfold U V A B Cc
  simp only [A]
  refine ⟨F_homogeneous _ _ _ _ _ _, F_homogeneous _ _ _ _ _ _, hU, hV, ?_⟩
  · rw [LinearIndependent.pair_iff]
    intro s t hst
    have ev (z : Fin 3 → ℝ) := congrArg (eval z) hst
    simp only [map_add, smul_eval, F_eval, map_zero] at ev
    have x1 : s * (α * (α * (3 * α + β + 5))) = 0 := by
      have h := ev ![1, 0, 0]
      rw [show (![1, 0, 0] : Fin 3 → ℝ) 0 = 1 from rfl,
        show (![1, 0, 0] : Fin 3 → ℝ) 1 = 0 from rfl,
        show (![1, 0, 0] : Fin 3 → ℝ) 2 = 0 from rfl] at h
      linear_combination h
    have y1 : t * (β * (β * (3 * β + α + 5))) = 0 := by
      have h := ev ![0, 1, 0]
      rw [show (![0, 1, 0] : Fin 3 → ℝ) 0 = 0 from rfl,
        show (![0, 1, 0] : Fin 3 → ℝ) 1 = 1 from rfl,
        show (![0, 1, 0] : Fin 3 → ℝ) 2 = 0 from rfl] at h
      linear_combination h
    have n1 : 3 * α + β + 5 ≠ 0 := by intro h; linarith
    have n2 : 3 * β + α + 5 ≠ 0 := by intro h; apply h4; linarith
    have hα0 : α ≠ 0 := by linarith
    have hβ0 : β ≠ 0 := hβ.ne
    exact ⟨(mul_eq_zero.mp x1).resolve_right (mul_ne_zero hα0 (mul_ne_zero hα0 n1)),
      (mul_eq_zero.mp y1).resolve_right (mul_ne_zero hβ0 (mul_ne_zero hβ0 n2))⟩
end Conic
end
