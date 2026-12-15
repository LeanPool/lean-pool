/-
Copyright (c) 2026 Rares Buhai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rares Buhai
-/

/-
Adapted for Lean Pool from raresbuhai/sos-lean at 13b34721bc0969efa46f814a7f72c2f7605da988.
Changes include module paths, imports, and proof or lint repairs where needed.
-/

module

public import LeanPool.SumOfSquares.Toolkit.Hypercube.MajorityIsStablest.Assembly
public import LeanPool.SumOfSquares.Toolkit.Hypercube.MajorityIsStablest.OddPart
public import LeanPool.SumOfSquares.Toolkit.Gaussian.Quadrant

/-!
# Majority is Stablest

For `ρ`-correlated points `x, y` of the cube `ι → Bool` (`SoS.Cube.corrWeight`) and `n = |ι|`:

* **Majority is Stablest** (`SoS.Derives.majority_is_stablest`): for the truth tables
  `f(x) = X (inl x)`, `g(y) = X (inr y)` of two functions with values in `[0, 1]` and means
  `E f = μ`, `E g = ν` (`SoS.MIS.system`), `0 < ρ < 1`, `0 < κ ≤ 1`, and `0 ≤ μ, ν ≤ 1`,
  `E[f(x) g(y)] ≤ J_ρ(μ, ν) + κ + (c/2) ∑ᵢ (Inf_i^{≤d₁}[f]² + Inf_i^{≤d₁}[g]²)`,
  with the Gaussian quadrant probability `J_ρ(μ, ν) = P[Φ(G₁) ≤ μ, Φ(G₂) ≤ ν]` for standard
  Gaussians `G₁, G₂` with correlation `ρ` (`SoS.Gaussian.quadrant`), in degree
  `d₀ = ⌈64/(κ² (1 - ρ)^{3/2})⌉` (`SoS.MIS.degree`), with at most eight hypotheses in each
  term of the proof, and size `2¹² (n + 1) 16ⁿ 64^{d₀} ((1 + c)/ρ)²` (`SoS.MIS.size`), where
  `d₁ = ⌈(2/(κ s₀)) log(64/(κ⁴ s₀³))⌉ + 1`, `c = 256 · 9^{d₁}/(κ s₀)³`, and `s₀ = √(1 - ρ²)`
  (`SoS.MIS.lowDegree`, `SoS.MIS.influenceCoeff`). Substituting `g = f` gives the one-function form.
  For `0 < μ, ν < 1`, `J_ρ(μ, ν)` is Borell's function `μ ν + ∫₀^ρ φ_r(Φ⁻¹(μ), Φ⁻¹(ν)) dr`
  (`SoS.Gaussian.Borell.kernel`), by Plackett's identity
  (`SoS.Gaussian.quadrant_eq_kernel`, `Toolkit/Gaussian/Quadrant.lean`), and
  `J_ρ(1/2, 1/2) = 1/4 + arcsin ρ/(2π)` (`SoS.Gaussian.quadrant_half`).
* **Majority is Stablest for negative correlations** (`SoS.Derives.majority_is_stablest_neg`): for
  the truth table `f(x) = X x` of one function with values in `[0, 1]` (`SoS.boxSystem`), of any
  mean, `-1 < ρ < 0`, and `0 < κ ≤ 1`,
  `E[f(x) f(y) + (1 - f(x)) (1 - f(y))] ≥ 1 - arccos ρ/π - 2κ - 2c ∑ᵢ Inf_i^{≤d₁}[f]²`, with `d₀`,
  `d₁`, and `c` at correlation `|ρ|`, in degree `d₀`, with at most eight hypotheses in each
  term of the proof, and size `2^{d₀}` times the size above at `|ρ|`.

**Proof.** If a mean is `0` or `1`, then `min(μ, ν) = μ ν ≤ J_ρ(μ, ν)`
(`SoS.Gaussian.mul_le_quadrant`). Otherwise `J_ρ(μ, ν)` is Borell's function, with
`μ ν ≤ J_ρ(μ, ν)` and `min(μ, ν) - J_ρ(μ, ν) ≤ arccos ρ/(2π)` (`SoS.MIS.min_sub_kernel_le`).
Each regime is proved from any system containing the box and the mean equalities.
The elementary regimes (`SoS.MIS.derives_regime_min`, `SoS.MIS.derives_regime_rho`), in degree
`2` before the influence term:

* `κ ≥ min(μ, ν) - J_ρ(μ, ν)`, as for a mean `0` or `1` and for `κ ≥ arccos ρ/(2π)`:
  `min(μ, ν) - E[f(x) g(y)]` is `E[f(x) (1 - g(y))]` or `E[(1 - f(x)) g(y)]` modulo the means.
* `κ ≥ ρ/4`: `E[f(x) g(y)] = ∑_S ρ^{|S|} f̂(S) ĝ(S) ≤ μ ν + (ρ/2) (Var f + Var g)`, and
  `1/4 - Var f = (f̂(∅) - 1/2)² + E[f (1 - f)]` (`SoS.MIS.derives_quarter_sub_var`); then
  `μ ν ≤ J_ρ(μ, ν)`.

In the main regime (`SoS.MIS.derives_regime_main`, with the parameters of `SoS.MIS.params`), with
the box `[a, 1 - a]`, `L = 1 - 2a`, `a (1 - a) = κ/2`,
the correlations `ρ < q < R`, `r = √(ρ/q)`, the smoothed truth tables `F = T_r (a + L f)` and
`G = T_r (a + L g)` (`SoS.MIS.smoothCoeff`), and the tensor Bernstein polynomial `P` of degree `N`
of the grid values of `J_R` (`SoS.MIS.kernelGrid`):

1. the one-bit inequality, tensorized (`SoS.Derives.one_bit`, `SoS.Derives.tensorize`):
   `E_q P(F(x), G(y)) ≤ P(F̂(∅), G_hat(∅)) + C ∑ᵢ E[δᵢ(F)⁴ + δᵢ(G)⁴]`;
2. `P ≥ x y` on the box, by products of box constraints, so `E_q P(F(x), G(y)) ≥ E_q[F(x) G(y)]
   = a² + a L (f̂(∅) + ĝ(∅)) + L² E[f(x) g(y)]`, as `q r² = ρ`;
3. the fourth moments (`SoS.Derives.sum_martDiff_pow_four_le`), with a tail at most `κ/4`;
4. `(1 - L²) E[f(x) g(y)] ≤ (1 - L²) min(μ, ν)`;
5. the means: `P(F̂(∅), G_hat(∅)) = P(a + L μ, a + L ν)`, by substituting into the equalities
   `X i = p i` (`SoS.DerivesEq.sub_C_eval`), and `P(a + L μ, a + L ν) ≤ J_R(a + L μ, a + L ν) ≤
   J_ρ(μ, ν) + κ/4 + a (1 - 2 min(μ, ν))` (`SoS.MIS.tensor_le_kernel`,
   `SoS.MIS.kernel_sub_kernel_le`, `SoS.MIS.kernel_mean_shift`).

The constants add up to `J_ρ(μ, ν) + κ`, in degree `2N + 2 ≤ d₀`. Finally the cutoff and the
coefficient of the influence term are raised to `d₁` and `c`, as `(Inf^{≤d₁})² - (Inf^{≤d})²` is a
sum of squares (`SoS.MIS.derives_lowInf_sq_mono`).

**Proof for negative correlations.** The odd part `g(x) = (1 + f(x) - f(-x))/2` of `f`
(`SoS.Cube.oddPart`) has values in `[0, 1]` on the box and mean `1/2` identically. Majority is
Stablest at correlation `|ρ|` for `g` in both functions, `μ = ν = 1/2` (`SoS.Derives.apply`,
`SoS.MIS.derives_aeval_oddPart`), gives
`E_{|ρ|}[g(x) g(y)] ≤ J_{|ρ|}(1/2, 1/2) + κ + c ∑ᵢ Inf_i^{≤d₁}[g]²`. Then
`E_ρ[f(x) f(y) + (1 - f(x)) (1 - f(y))] + 2 E_{|ρ|}[g(x) g(y)] - 1` and
`Inf_i^{≤d₁}[f]² - Inf_i^{≤d₁}[g]²` are sums of squares
(`SoS.MIS.derives_sum_corrWeight_add_oddPart`, `SoS.MIS.derives_sum_lowInf_sq_sub`), and
`1 - 2 J_{|ρ|}(1/2, 1/2) = 1/2 - arcsin |ρ|/π = 1 - arccos ρ/π`
(`SoS.Gaussian.quadrant_half`).

## References

* [A. De, E. Mossel, and J. Neeman, *Majority is Stablest: discrete and SoS*][DMN13]
* [E. Mossel, R. O'Donnell, and K. Oleszkiewicz, *Noise stability of functions with low influences:
  invariance and optimality*][MOO10]
-/

@[expose] public section

namespace SoS

open MvPolynomial Finset

namespace MIS

/-- The truth tables `f(x) = X (inl x)` and `g(y) = X (inr y)` of two functions on the cube with
values in `[0, 1]` and means `E f = μ`, `E g = ν`. -/
noncomputable def system (ι : Type*) [Fintype ι] [DecidableEq ι] (μ ν : ℝ) :
    System ((ι → Bool) ⊕ (ι → Bool)) :=
  boxSystem _ ∪ System.eqs {rename Sum.inl (Cube.coeff (∅ : Finset ι)) - C μ,
    rename Sum.inr (Cube.coeff (∅ : Finset ι)) - C ν}

/-- The size of the proof for negative correlations: `2^{d₀}` times the size of the headline. -/
private theorem size_neg_le {n : ℕ} {r κ : ℝ} (hr : r ∈ Set.Ioo 0 1) (hκ : κ ∈ Set.Ioc 0 1) :
    2 * ((3 / 2) ^ degree r κ * size n r κ) + (2 * 2 ^ n + 9 / 2) +
        2 * influenceCoeff r κ * (2 * n * 4 ^ n) ≤
      2 ^ degree r κ * size n r κ := by
  have hd := four_le_degree hr hκ
  have hc := influenceCoeff_nonneg hr hκ.1
  set c := influenceCoeff r κ
  set d := degree r κ
  have h3 : 3 * (3 / 2 : ℝ) ^ d ≤ 2 ^ d := by
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hd
    rw [hm, pow_add, pow_add]
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3 / 2) (by norm_num : (3 / 2 : ℝ) ≤ 2) m
    nlinarith [pow_pos (by norm_num : (0 : ℝ) < 3 / 2) m]
  have hX : 1 + c ≤ ((1 + c) / r) ^ 2 := by
    have h1 : 1 + c ≤ (1 + c) / r := le_div_self (by linarith) hr.1 hr.2.le
    nlinarith
  have hn : (2 : ℝ) ^ n ≤ (n + 1) * 16 ^ n := by
    nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) (by norm_num : (2 : ℝ) ≤ 16) n,
      pow_pos (by norm_num : (0 : ℝ) < 16) n, (n.cast_nonneg : (0 : ℝ) ≤ n)]
  have hn4 : (n : ℝ) * 4 ^ n ≤ (n + 1) * 16 ^ n := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 4) (by norm_num : (4 : ℝ) ≤ 16) n
    nlinarith [pow_pos (by norm_num : (0 : ℝ) < 4) n, (n.cast_nonneg : (0 : ℝ) ≤ n)]
  have h16 : (1 : ℝ) ≤ (n + 1) * 16 ^ n :=
    one_le_mul_of_one_le_of_one_le (by linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)])
      (one_le_pow₀ (by norm_num))
  have hZ : 2 * 2 ^ n + 9 / 2 + 2 * c * (2 * n * 4 ^ n) ≤ size n r κ := by
    have h64 : (1 : ℝ) ≤ 64 ^ d := one_le_pow₀ (by norm_num)
    have hP : 0 ≤ (n + 1) * (16 : ℝ) ^ n := by positivity
    calc 2 * 2 ^ n + 9 / 2 + 2 * c * (2 * n * 4 ^ n)
        ≤ 2 ^ 12 * ((n + 1) * 16 ^ n) * (1 + c) := by nlinarith
      _ ≤ 2 ^ 12 * ((n + 1) * 16 ^ n) * (64 ^ d * ((1 + c) / r) ^ 2) := by
          gcongr
          nlinarith
      _ = size n r κ := by rw [size]; ring
  have hZ0 : 0 ≤ size n r κ := by unfold size; positivity
  nlinarith [mul_le_mul_of_nonneg_right h3 hZ0,
    mul_le_mul_of_nonneg_right (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 3 / 2) (n := d)) hZ0]

/-- For means in `[0, 1]`, one of them `0` or `1`, `min(μ, ν) ≤ μ ν`. -/
private theorem min_le_mul_of_notMem_Ioo {μ ν : ℝ} (hμ : μ ∈ Set.Icc 0 1)
    (hν : ν ∈ Set.Icc 0 1) (h : μ ∉ Set.Ioo 0 1 ∨ ν ∉ Set.Ioo 0 1) : min μ ν ≤ μ * ν := by
  simp only [Set.mem_Ioo, not_and_or, not_lt] at h
  rcases h with (h | h) | (h | h)
  · nlinarith [min_le_left μ ν, mul_nonneg hμ.1 hν.1]
  · nlinarith [min_le_right μ ν, mul_nonneg hν.1 (sub_nonneg.2 h)]
  · nlinarith [min_le_right μ ν, mul_nonneg hμ.1 hν.1]
  · nlinarith [min_le_left μ ν, mul_nonneg hμ.1 (sub_nonneg.2 h)]

end MIS

/-- **Majority is Stablest**, two-function form: for `ρ`-correlated `x, y`, `0 < ρ < 1`,
`0 < κ ≤ 1`, and functions `f, g` on the cube with values in `[0, 1]` and means `μ, ν ∈ [0, 1]`,
`E[f(x) g(y)] ≤ J_ρ(μ, ν) + κ + (c/2) ∑ᵢ (Inf_i^{≤d₁}[f]² + Inf_i^{≤d₁}[g]²)`, with the Gaussian
quadrant probability `J_ρ` (`SoS.Gaussian.quadrant`), in degree `d₀`, with at most eight
hypotheses in each term of the proof, and size `2¹² (n + 1) 16ⁿ 64^{d₀} ((1 + c)/ρ)²`
(`SoS.MIS.size`),
`n = |ι|`, where `d₀ = ⌈64/(κ² (1 - ρ)^{3/2})⌉` (`SoS.MIS.degree`),
`d₁ = ⌈(2/(κ s₀)) log(64/(κ⁴ s₀³))⌉ + 1` (`SoS.MIS.lowDegree`), `c = 256 · 9^{d₁}/(κ s₀)³`
(`SoS.MIS.influenceCoeff`), and `s₀ = √(1 - ρ²)`.

Extends [DMN13, §1.2] (`ρ > 0`, one function of mean `1/2`, unspecified degree, stated without proof
as a modification of [DMN13, Theorem 6.1] for `ρ < 0`): two functions of any means, explicit degree
and constants. The classical statement, for one function, is [MOO10, Theorem 4.4]. -/
theorem Derives.majority_is_stablest {ι : Type*} [Fintype ι] [DecidableEq ι] {ρ κ μ ν : ℝ}
    (hρ : ρ ∈ Set.Ioo 0 1) (hκ : κ ∈ Set.Ioc 0 1) (hμ : μ ∈ Set.Icc 0 1) (hν : ν ∈ Set.Icc 0 1) :
    Derives (MIS.system ι μ ν) (MIS.degree ρ κ) 8 (MIS.size (Fintype.card ι) ρ κ)
      (C (Gaussian.quadrant ρ μ ν + κ) + C (MIS.influenceCoeff ρ κ / 2) *
          (∑ i, rename Sum.inl (Cube.lowInf (MIS.lowDegree ρ κ) i) ^ 2 +
            ∑ i, rename Sum.inr (Cube.lowInf (MIS.lowDegree ρ κ) i) ^ 2) -
        ∑ x, ∑ y, C (Cube.corrWeight ρ x y) * (X (Sum.inl x) * X (Sum.inr y))) := by
  have hA : boxSystem _ ⊆ MIS.system ι μ ν := System.subset_union_left
  have hμA : rename Sum.inl (Cube.coeff (∅ : Finset ι)) - C μ ∈ (MIS.system ι μ ν).eq :=
    Or.inr (Set.mem_insert _ _)
  have hνA : rename Sum.inr (Cube.coeff (∅ : Finset ι)) - C ν ∈ (MIS.system ι μ ν).eq :=
    Or.inr (Set.mem_insert_of_mem _ rfl)
  by_cases hmin : min μ ν - Gaussian.quadrant ρ μ ν ≤ κ
  · exact MIS.derives_regime_min hA hμA hνA hρ hκ hμ hν MeasureTheory.measureReal_le_one hmin
  -- Otherwise the means are in `(0, 1)`, where `J_ρ` is Borell's function.
  obtain ⟨hμ', hν'⟩ : μ ∈ Set.Ioo 0 1 ∧ ν ∈ Set.Ioo 0 1 := by
    by_contra h
    exact hmin (by linarith [MIS.min_le_mul_of_notMem_Ioo hμ hν (not_and_or.1 h), hκ.1,
      Gaussian.mul_le_quadrant ⟨hρ.1.le, hρ.2⟩ hμ hν])
  rw [Gaussian.quadrant_eq_kernel ⟨by linarith [hρ.1], hρ.2⟩ hμ' hν'] at hmin ⊢
  by_cases h1 : ρ / 4 ≤ κ
  · exact MIS.derives_regime_rho hA hμA hνA hρ hκ h1 hμ' hν'
  refine MIS.derives_regime_main hA hμA hνA hρ hκ (not_le.1 h1) ?_ hμ' hν'
  linarith [not_le.1 hmin, MIS.min_sub_kernel_le ⟨hρ.1.le, hρ.2⟩ hμ' hν']

/-- **Majority is Stablest for negative correlations**: for `ρ`-correlated `x, y`, `-1 < ρ < 0`,
`0 < κ ≤ 1`, and a function `f` on the cube with values in `[0, 1]` and any mean,
`E[f(x) f(y) + (1 - f(x)) (1 - f(y))] ≥ 1 - arccos ρ/π - 2κ - 2c ∑ᵢ Inf_i^{≤d₁}[f]²`, in degree
`d₀`, with at most eight hypotheses in each term of the proof, and size `2^{d₀}` times
`SoS.MIS.size n |ρ| κ`, `n = |ι|`, where `d₀`, `d₁`, and `c` are `SoS.MIS.degree`,
`SoS.MIS.lowDegree`, and `SoS.MIS.influenceCoeff` at correlation `|ρ|`, as in
`SoS.Derives.majority_is_stablest`.

Known; SoS proof in [DMN13, Theorem 6.1], with unspecified `d₀`, `d₁`, `c`; here explicit, with at
most `8` hypotheses in each term of the proof. -/
theorem Derives.majority_is_stablest_neg {ι : Type*} [Fintype ι] [DecidableEq ι] {ρ κ : ℝ}
    (hρ : ρ ∈ Set.Ioo (-1) 0) (hκ : κ ∈ Set.Ioc 0 1) :
    Derives (boxSystem (ι → Bool)) (MIS.degree (-ρ) κ) 8
      (2 ^ MIS.degree (-ρ) κ * MIS.size (Fintype.card ι) (-ρ) κ)
      (∑ x, ∑ y, C (Cube.corrWeight ρ x y) * (X x * X y + (1 - X x) * (1 - X y)) -
          C (1 - Real.arccos ρ / Real.pi - 2 * κ) +
        C (2 * MIS.influenceCoeff (-ρ) κ) * ∑ i, Cube.lowInf (MIS.lowDegree (-ρ) κ) i ^ 2) := by
  have hr : -ρ ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hρ.2], by linarith [hρ.1]⟩
  have hhalf : (1 / 2 : ℝ) ∈ Set.Icc 0 1 := ⟨by norm_num, by norm_num⟩
  have hd := MIS.four_le_degree hr hκ
  have hc := MIS.influenceCoeff_nonneg hr hκ.1
  set φ : (ι → Bool) ⊕ (ι → Bool) → MvPolynomial (ι → Bool) ℝ :=
    Sum.elim Cube.oddPart Cube.oddPart with hφ
  -- The mean equalities become `0 = 0` for the odd part.
  have hEq : ∀ b ∈ (MIS.system ι (1 / 2) (1 / 2)).eq, DerivesEq (boxSystem (ι → Bool))
      ((aeval φ b).totalDegree + 0) (1 * coeffNorm1 (aeval φ b)) (aeval φ b) := by
    rintro b (hb | hb)
    · exact absurd hb (Set.notMem_empty b)
    · have h0 : aeval φ b = 0 := by
        rcases hb with rfl | rfl <;> simp only [hφ, map_sub, aeval_rename, Sum.elim_comp_inl,
          Sum.elim_comp_inr, Cube.aeval_oddPart_coeff, ↓reduceIte, aeval_C, algebraMap_eq,
          sub_self]
      rw [h0, totalDegree_zero, coeffNorm1_zero, mul_zero]
      exact DerivesEq.zero _ _ le_rfl
  -- Majority is Stablest at correlation `-ρ` for the odd part, in both functions.
  have hM := (Derives.majority_is_stablest (ι := ι) hr hκ hhalf hhalf).apply φ (e := 1)
    (L := 3 / 2) (c := 1) (d := 0) (q' := 1)
    (by rintro (x | x) <;> exact Cube.totalDegree_oddPart_le x) (by norm_num)
    (by rintro (x | x) <;> exact Cube.coeffNorm1_oddPart_le x) le_rfl
    (fun b hb ↦ by
      rw [add_zero, one_mul]
      exact MIS.derives_aeval_oddPart (hb.resolve_right (Set.notMem_empty b))) hEq
  simp only [hφ, map_add, map_sub, map_mul, map_sum, map_pow, aeval_C, algebraMap_eq, aeval_X,
    Sum.elim_inl, Sum.elim_inr, aeval_rename, Sum.elim_comp_inl, Sum.elim_comp_inr] at hM
  have hM' := ((hM.mono (k' := MIS.degree (-ρ) κ)
    (Z' := (3 / 2) ^ MIS.degree (-ρ) κ * MIS.size (Fintype.card ι) (-ρ) κ) (by simp)
    (by simp)).mono_width (le_of_eq (by norm_num) : 8 * 1 ≤ 8)).C_mul zero_le_two
  have hA : ∅ ⊆ boxSystem (ι → Bool) := System.empty_subset
  have h3 := (((MIS.derives_sum_corrWeight_add_oddPart (ι := ι) (ρ := ρ)
    (abs_le.2 ⟨by linarith [hρ.1], by linarith [hρ.2]⟩)).of_subset hA).mono_degree
      (by omega : 2 ≤ MIS.degree (-ρ) κ)).mono_width (Nat.zero_le 8)
  have h4 := ((((MIS.derives_sum_lowInf_sq_sub (ι := ι) (MIS.lowDegree (-ρ) κ)).of_subset
    hA).mono_degree hd).mono_width (Nat.zero_le 8)).C_mul
      (by positivity : 0 ≤ 2 * MIS.influenceCoeff (-ρ) κ)
  refine (((hM'.add h3).add h4).mono_size (MIS.size_neg_le hr hκ)).congr ?_
  have hconst : 1 - Real.arccos ρ / Real.pi - 2 * κ =
      1 - 2 * (Gaussian.quadrant (-ρ) (1 / 2) (1 / 2) + κ) := by
    rw [Gaussian.quadrant_half ⟨by linarith [hr.1], hr.2⟩, Real.arcsin_neg,
      Real.arccos_eq_pi_div_two_sub_arcsin]
    field_simp
    ring
  have e1 : (C (MIS.influenceCoeff (-ρ) κ / 2) : MvPolynomial (ι → Bool) ℝ) * 2 =
      C (MIS.influenceCoeff (-ρ) κ) := by
    rw [← map_ofNat C 2, ← C_mul, div_mul_cancel₀ _ two_ne_zero]
  rw [hconst]
  simp only [map_add, map_sub, map_mul, map_one, map_ofNat]
  linear_combination (2 * ∑ i, aeval Cube.oddPart (Cube.lowInf (MIS.lowDegree (-ρ) κ) i) ^ 2) * e1

end SoS
