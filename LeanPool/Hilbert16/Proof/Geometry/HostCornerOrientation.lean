/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import LeanPool.Hilbert16.Proof.Geometry.HostSourceFamily
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.Deriv.Slope

/-! # The sign of the incoming-to-outgoing corner determinant

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §§2.1–2.2, lines 185–213.
DAG node: `G05_HostCornerOrientation`.
-/

@[expose] public section

noncomputable section
namespace Hilbert16.HostSourceFamily
open ChebyshevGeometry
open scoped Topology

/-- The incoming edge ends at the given corner, including corner zero.
Source: the cyclic enumeration of §2.1, lines 185–193. -/
theorem next_previous {s : ℕ} (k : Edge s) : next (previous k) = k := by
  apply Fin.ext
  simp only [next, previous]
  have hk := k.isLt
  have hn : 0 < size s := by unfold size; omega
  rw [Nat.mod_add_mod]
  have he : k.val + size s - 1 + 1 = k.val + size s := by omega
  rw [he, Nat.add_mod_right, Nat.mod_eq_of_lt hk]

/-- The scalar source factors are differentiable everywhere.
Source: §2.1, line 179; each is a polynomial in the two coordinates. -/
theorem sourceFactor_differentiable (s : ℕ) (i : Fin 3) :
    Differentiable ℝ (factor s i) := by
  fin_cases i
  · change Differentiable ℝ (ChebyshevData.A s)
    unfold ChebyshevData.A ChebyshevData.q ChebyshevData.f
    fun_prop
  · change Differentiable ℝ (ChebyshevData.B s)
    unfold ChebyshevData.B ChebyshevData.q ChebyshevData.f ChebyshevData.H
    fun_prop
  · change Differentiable ℝ ChebyshevData.C
    unfold ChebyshevData.C
    fun_prop

/-- In the order (outgoing factor, incoming factor), the determinant is negative.
The two incident factors vanish and every other factor is negative at the corner.

Source: §§2.1–2.2, lines 185–213. Both incident factors vanish at their closed-edge
endpoints. They are distinct and hence are precisely the two factors of the transverse
corner chart. On the incoming open edge the outgoing factor is negative, and is zero
at its endpoint. Its left difference quotients are nonnegative, so its derivative at
the endpoint is nonnegative. The oriented edge tangent expresses this derivative as
minus a positive speed times the determinant. Transversality excludes determinant zero.
-/
theorem hostCornerOrientation {s : ℕ} (d : Data s) (k : Edge s) :
    let g := d.labeling.geometry
    let p := g.vertex k
    let i := g.active k
    let j := g.active (previous k)
    factor s i p = 0 ∧ factor s j p = 0 ∧ i ≠ j ∧
      (gradient s i p).1 * (gradient s j p).2 -
        (gradient s i p).2 * (gradient s j p).1 < 0 ∧
      ∀ l, l ≠ i → l ≠ j → factor s l p < 0 := by
  let g := d.labeling.geometry
  let p := g.vertex k
  let i := g.active k
  let j := g.active (previous k)
  have hi : factor s i p = 0 := by
    simpa only [g.edge_start] using g.edge_factor_zero k 0 (by constructor <;> norm_num)
  have hj : factor s j p = 0 := by
    simpa only [g.edge_finish, next_previous] using
      g.edge_factor_zero (previous k) 1 (by constructor <;> norm_num)
  have hij : i ≠ j := by
    intro h
    apply d.labeling.incident_distinct k
    change component g (previous k) = component g k
    unfold component
    change g.active k = g.active (previous k) at h
    rw [h]
  obtain ⟨c⟩ := g.corner_chart k
  have hlabels (l : Fin 3) (hl : factor s l p = 0) : l = c.first ∨ l = c.second := by
    by_contra! h
    exact (ne_of_lt (c.other_negative l h.1 h.2)) hl
  have hi' := hlabels i hi
  have hj' := hlabels j hj
  have htrans : (gradient s i p).1 * (gradient s j p).2 -
      (gradient s i p).2 * (gradient s j p).1 ≠ 0 := by
    rcases hi' with h | h <;> rcases hj' with h' | h'
    · exact False.elim (hij (h.trans h'.symm))
    · simpa only [h, h'] using c.transverse
    · intro he
      apply c.transverse
      rw [h, h'] at he
      nlinarith
    · exact False.elim (hij (h.trans h'.symm))
  refine ⟨hi, hj, hij, ?_, ?_⟩
  · let f : ℝ → ℝ := fun t ↦ factor s i (g.edge (previous k) t)
    have he : g.edge (previous k) 1 = p := by rw [g.edge_finish, next_previous]
    obtain ⟨a, ha, ht⟩ := g.edge_oriented (previous k) 1 (by constructor <;> norm_num)
    have hd := ((sourceFactor_differentiable s i).differentiableAt.hasFDerivAt).comp_hasDerivAt
      1 ((g.edge_smooth (previous k) 1 (by constructor <;> norm_num)).differentiableAt
        (by simp)).hasDerivAt
    have hnonneg : 0 ≤ fderiv ℝ (factor s i) p (deriv (g.edge (previous k)) 1) := by
      have hlim := (hasDerivAt_iff_tendsto_slope_left_right.mp hd).1
      rw [he] at hlim
      apply ge_of_tendsto hlim
      filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1)] with t ht'
      change 0 ≤ slope f 1 t
      rw [slope_def_field]
      apply div_nonneg_of_nonpos
      · have hf : f t < 0 := g.edge_other_negative (previous k) t ht' i hij
        have hf1 : f 1 = 0 := by dsimp [f]; rw [he]; exact hi
        rw [hf1]
        linarith
      · linarith [ht'.2]
    have hcoord (L : (ℝ × ℝ) →L[ℝ] ℝ) (x y : ℝ) :
        L (x, y) = x * L (1, 0) + y * L (0, 1) := by
      have hxy : (x, y) = x • (1, 0) + y • (0, 1) := by ext <;> simp
      rw [hxy, map_add, map_smul, map_smul]
      rfl
    rw [ht, he, map_smul] at hnonneg
    rw [ChebyshevData.J, hcoord] at hnonneg
    change 0 ≤ a * (-(gradient s j p).2 * (gradient s i p).1 +
      (gradient s j p).1 * (gradient s i p).2) at hnonneg
    have hle : (gradient s i p).1 * (gradient s j p).2 -
        (gradient s i p).2 * (gradient s j p).1 ≤ 0 := by nlinarith
    exact lt_of_le_of_ne hle htrans
  · intro l hli hlj
    rcases hi' with h | h <;> rcases hj' with h' | h'
    · exact False.elim (hij (h.trans h'.symm))
    · exact c.other_negative l (h ▸ hli) (h' ▸ hlj)
    · exact c.other_negative l (h' ▸ hlj) (h ▸ hli)
    · exact False.elim (hij (h.trans h'.symm))

end Hilbert16.HostSourceFamily
