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

public import LeanPool.SumOfSquares.Toolkit.Hypercube.Boolean
public import LeanPool.SumOfSquares.Toolkit.Nonnegativity.Quadratic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix

/-!
# The Lovász theta bound

For a finite graph `G` on `V`, the **independent-set system** `{wᵢ² = wᵢ}ᵢ ∪ {wᵢ wⱼ = 0}_{ij ∈ E}`
(`SoS.indepSetSystem`) has the indicator vectors of the independent sets of `G` as its real
solutions.

* **The weighted Lovász theta bound** (`SoS.Derives.lovasz_theta_weighted`): for weights
  `cᵢ ≥ 0`, a symmetric matrix `B` with `Bᵢⱼ = √(cᵢ cⱼ)` whenever `i = j` or `ij ∉ E`, and
  `θ ≥ 0` with `θ I - B` positive semidefinite, `∑ᵢ cᵢ wᵢ ≤ θ`, in degree `2` and size
  `θ + 5 W + 2 (W² + M) / θ`, with `W = ∑ᵢ cᵢ` and `M = ∑ᵢ ∑ⱼ |Bᵢⱼ| √(cᵢ cⱼ)`. The least such `θ`
  is the weighted theta number `ϑ(G, c)`.
* **The Lovász theta bound** (`SoS.Derives.lovasz_theta`), the case `cᵢ = 1`: for `B` with
  `Bᵢⱼ = 1` whenever `i = j` or `ij ∉ E` and `θ I - B` positive semidefinite, `∑ᵢ wᵢ ≤ θ`, in
  degree `2` and size `θ + 5 n + 2 (n² + ∑ᵢ ∑ⱼ |Bᵢⱼ|) / θ`, `n = |V|`. The least such `θ` is
  `ϑ(G)`, so the independence number is at most `ϑ(G)`.
* **Hoffman's ratio bound** (`SoS.Derives.hoffman`): for a `d`-regular `G` whose adjacency
  matrix `A` has `A - λ I` positive semidefinite, `λ < 0` (such as the least eigenvalue of `A`),
  `∑ᵢ wᵢ ≤ n (-λ) / (d - λ)`, in degree `2` and size
  `n (-λ) / (d - λ) + 5 n + 2 n (3 d - 2 λ) / (-λ)`. It is the theta bound with
  `B = J - n A / (d - λ)`: `θ I - B = n (A - λ I) / (d - λ) - J` is positive semidefinite since
  `(A - λ I) 𝟙 = (d - λ) 𝟙`.

With `k` colors, the **coloring system**
`{x_{ic}² = x_{ic}}_{i,c} ∪ {∑_c x_{ic} = 1}ᵢ ∪ {∑_c x_{ic} x_{jc} = 0}_{ij ∈ E}`
(`SoS.coloringSystem`) has the indicator vectors of the proper `k`-colorings of `G` as its real
solutions.

* **The Lovász theta bound for colorings** (`SoS.Derives.lovasz_theta_coloring`): for a positive
  semidefinite `D` with `∑ᵢ Dᵢᵢ = 1` and `Dᵢⱼ = 0` whenever `i ≠ j` and `ij ∉ E`,
  `⟨J, D⟩ = ∑ᵢ ∑ⱼ Dᵢⱼ ≤ k`, in degree `2` and size `3 (k + 1)² (N + 1)`, `N = ∑ᵢ ∑ⱼ |Dᵢⱼ|`. The
  bound is a constant, so for `⟨J, D⟩ > k` it refutes the system. The largest such `⟨J, D⟩` is
  `ϑ(G_bar)`, so `ϑ(G_bar)` is at most the chromatic number of `G`.

**Proof.** With `s = ∑ᵢ cᵢ wᵢ` and `vᵢ = √cᵢ wᵢ`,

  `θ (θ - s) = (θ - s)² + vᵀ (θ I - B) v - θ ∑ᵢ cᵢ (wᵢ² - wᵢ)
    + ∑_{ij ∈ E} (Bᵢⱼ √(cᵢ cⱼ) - cᵢ cⱼ) wᵢ wⱼ`,

since `vᵀ B v - s² = ∑ᵢⱼ (Bᵢⱼ √(cᵢ cⱼ) - cᵢ cⱼ) wᵢ wⱼ` vanishes off the edges. The quadratic form
is a sum of squares (`SoS.isSumSq_quad_form`); divide by `θ` (for `θ = 0` all `cᵢ = 0`).

For colorings, with `X_c = (x_{ic})ᵢ` and `s = ∑_c X_c`, the sum of squares
`½ ∑_{c,c'} (X_c - X_{c'})ᵀ D (X_c - X_{c'}) + (s - 𝟙)ᵀ D (s - 𝟙)`, which is
`k ∑_c X_cᵀ D X_c - 𝟙ᵀ D s - sᵀ D 𝟙 + ⟨J, D⟩`, is `k - ⟨J, D⟩` modulo the system: `s ≡ 𝟙`, and
`∑_c X_cᵀ D X_c ≡ ∑ᵢ Dᵢᵢ = 1` since its off-diagonal terms `Dᵢⱼ ∑_c x_{ic} x_{jc}` vanish on
edges and non-edges alike.

## References

* [L. Lovász, *Stable sets and polynomials*][Lov94]
* [J. Gouveia, P. A. Parrilo, and R. R. Thomas, *Theta bodies for polynomial ideals*][GPT10]
* [J. Banks, R. Kleinberg, and C. Moore, *The Lovász theta function for random regular graphs and
  community detection in the hard regime*][BKM19]
* [W. H. Haemers, *Hoffman's ratio bound*][Hae21]
-/

@[expose] public section

namespace SoS

open MvPolynomial Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The **independent-set system** `{wᵢ² = wᵢ}ᵢ ∪ {wᵢ wⱼ = 0}_{ij ∈ E}` of a graph `G` on `V`,
with indeterminates `wᵢ = X i`. -/
noncomputable def indepSetSystem (G : SimpleGraph V) : System V :=
  booleanSystem univ id ∪ System.eqs {p | ∃ i j, G.Adj i j ∧ X i * X j = p}

omit [DecidableEq V] in
theorem X_sq_sub_X_mem_indepSetSystem (G : SimpleGraph V) (i : V) :
    (X i ^ 2 - X i : MvPolynomial V ℝ) ∈ (indepSetSystem G).eq :=
  Or.inl (X_sq_sub_X_mem_booleanSystem (v := id) (mem_univ i))

omit [DecidableEq V] in
theorem X_mul_X_mem_indepSetSystem {G : SimpleGraph V} {i j : V} (h : G.Adj i j) :
    (X i * X j : MvPolynomial V ℝ) ∈ (indepSetSystem G).eq :=
  Or.inr ⟨i, j, h, rfl⟩

/-- The **coloring system** `{x_{ic}² = x_{ic}}_{i,c} ∪ {∑_c x_{ic} = 1}ᵢ ∪
{∑_c x_{ic} x_{jc} = 0}_{ij ∈ E}` of a graph `G` on `V` with `k` colors `c ∈ Fin k`, with
indeterminates `x_{ic} = X (i, c)`. -/
noncomputable def coloringSystem (G : SimpleGraph V) (k : ℕ) : System (V × Fin k) :=
  booleanSystem univ id ∪ System.eqs {p | ∃ i, ∑ c, X (i, c) - 1 = p} ∪
    System.eqs {p | ∃ i j, G.Adj i j ∧ ∑ c, X (i, c) * X (j, c) = p}

omit [DecidableEq V] in
theorem X_sq_sub_X_mem_coloringSystem (G : SimpleGraph V) {k : ℕ} (i : V) (c : Fin k) :
    (X (i, c) ^ 2 - X (i, c) : MvPolynomial (V × Fin k) ℝ) ∈ (coloringSystem G k).eq :=
  Or.inl (Or.inl (X_sq_sub_X_mem_booleanSystem (v := id) (mem_univ (i, c))))

omit [DecidableEq V] in
theorem sum_X_sub_one_mem_coloringSystem (G : SimpleGraph V) {k : ℕ} (i : V) :
    (∑ c, X (i, c) - 1 : MvPolynomial (V × Fin k) ℝ) ∈ (coloringSystem G k).eq :=
  Or.inl (Or.inr ⟨i, rfl⟩)

omit [DecidableEq V] in
theorem sum_X_mul_X_mem_coloringSystem {G : SimpleGraph V} {k : ℕ} {i j : V} (h : G.Adj i j) :
    (∑ c, X (i, c) * X (j, c) : MvPolynomial (V × Fin k) ℝ) ∈ (coloringSystem G k).eq :=
  Or.inr ⟨i, j, h, rfl⟩

namespace Theta

/-- `vᵀ (θ I - B) v = θ ∑ᵢ cᵢ wᵢ² - ∑ᵢⱼ Bᵢⱼ √cᵢ √cⱼ wᵢ wⱼ` for `vᵢ = √cᵢ wᵢ`. -/
private theorem aeval_quad_form {c : V → ℝ} (hc : ∀ i, 0 ≤ c i) (B : Matrix V V ℝ) (θ : ℝ) :
    aeval (fun i ↦ C (√(c i)) * X i : V → MvPolynomial V ℝ)
        (∑ i, ∑ j, C ((θ • 1 - B : Matrix V V ℝ) i j) * X i * X j) =
      C θ * ∑ i, C (c i) * X i ^ 2 -
        ∑ i, ∑ j, C (B i j * (√(c i) * √(c j))) * (X i * X j) := by
  have hd : ∀ i, ∑ j, (C (if i = j then θ else 0) * (C (√(c i)) * X i) *
      (C (√(c j)) * X j) : MvPolynomial V ℝ) = C θ * (C (c i) * X i ^ 2) := fun i ↦ by
    rw [sum_eq_single i (fun j _ hj ↦ by simp [Ne.symm hj]) (fun h ↦ absurd (mem_univ i) h)]
    have hci : (C (c i) : MvPolynomial V ℝ) = C (√(c i)) ^ 2 := by
      rw [← map_pow, Real.sq_sqrt (hc i)]
    simp only [↓reduceIte, hci]
    ring
  simp only [map_sum, map_mul, aeval_C, aeval_X, algebraMap_eq, Matrix.sub_apply,
    Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, map_sub,
    sub_mul, sum_sub_distrib, hd, ← mul_sum]
  congr 1
  exact sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ by ring

omit [DecidableEq V] in
/-- The off-edge terms of `vᵀ B v` are those of `s²`: with `eᵢⱼ = Bᵢⱼ √(cᵢ cⱼ) - cᵢ cⱼ` on the
edges and `0` elsewhere, `∑ᵢⱼ Bᵢⱼ √cᵢ √cⱼ wᵢ wⱼ = s² + ∑ᵢⱼ eᵢⱼ wᵢ wⱼ`. -/
private theorem sum_B_eq (G : SimpleGraph V) [DecidableRel G.Adj] {c : V → ℝ}
    (hc : ∀ i, 0 ≤ c i) {B : Matrix V V ℝ} (hB : ∀ i j, ¬G.Adj i j → B i j = √(c i * c j)) :
    ∑ i, ∑ j, (C (B i j * (√(c i) * √(c j))) * (X i * X j) : MvPolynomial V ℝ) =
      (∑ i, C (c i) * X i) ^ 2 + ∑ i, ∑ j, C (if G.Adj i j then
        B i j * √(c i * c j) - c i * c j else 0) * (X i * X j) := by
  rw [sq, sum_mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [← Real.sqrt_mul (hc i)]
  by_cases hij : G.Adj i j
  · simp only [hij, ↓reduceIte, map_sub, map_mul]
    ring
  · simp only [hij, ↓reduceIte, map_zero, zero_mul, add_zero, hB i j hij,
      Real.mul_self_sqrt (mul_nonneg (hc i) (hc j)), map_mul]
    ring

/-- `∑_{c,c'} (a_c - a_{c'}) (b_c - b_{c'}) = 2 (k ∑_c a_c b_c - (∑_c a_c) (∑_c b_c))`. -/
private theorem sum_sum_sub_mul_sub {R : Type*} [CommRing R] {k : ℕ} (a b : Fin k → R) :
    ∑ c, ∑ c', (a c - a c') * (b c - b c') =
      2 * (k * ∑ c, a c * b c - (∑ c, a c) * ∑ c, b c) := by
  have e : ∀ c c', (a c - a c') * (b c - b c') =
      a c * b c + a c' * b c' - a c * b c' - b c * a c' := fun _ _ ↦ by ring
  simp only [e, sum_add_distrib, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← mul_sum, ← sum_mul]
  ring

omit [DecidableEq V] in
/-- Moving two sums inside two others. -/
private theorem sum_comm₄ {M : Type*} [AddCommMonoid M] {κ : Type*} [Fintype κ]
    (F : κ → κ → V → V → M) :
    ∑ c, ∑ c', ∑ i, ∑ j, F c c' i j = ∑ i, ∑ j, ∑ c, ∑ c', F c c' i j :=
  (sum_congr rfl fun _ _ ↦ sum_comm.trans (sum_congr rfl fun _ _ ↦ sum_comm)).trans
    (sum_comm.trans (sum_congr rfl fun _ _ ↦ sum_comm))

omit [DecidableEq V] in
/-- With `sᵢ = ∑_c x_{ic}` and `qᵢⱼ = ∑_c x_{ic} x_{jc}`,
`∑_{c,c'} (x_c - x_{c'})ᵀ d (x_c - x_{c'}) + 2 (s - 𝟙)ᵀ d (s - 𝟙)` is
`2 (k ∑ᵢⱼ dᵢⱼ qᵢⱼ - ∑ᵢⱼ dᵢⱼ (sᵢ + sⱼ) + ∑ᵢⱼ dᵢⱼ)`. -/
private theorem coloring_identity {R : Type*} [CommRing R] {k : ℕ} (d : V → V → R)
    (x : V → Fin k → R) (s : V → R) (hs : ∀ i, ∑ c, x i c = s i) (q : V → V → R)
    (hq : ∀ i j, ∑ c, x i c * x j c = q i j) :
    ∑ c, ∑ c', ∑ i, ∑ j, d i j * (x i c - x i c') * (x j c - x j c') +
        2 * ∑ i, ∑ j, d i j * (s i - 1) * (s j - 1) =
      2 * (k * ∑ i, ∑ j, d i j * q i j - ∑ i, ∑ j, d i j * (s i + s j) + ∑ i, ∑ j, d i j) := by
  have hij : ∀ i j, ∑ c, ∑ c', d i j * (x i c - x i c') * (x j c - x j c') =
      2 * (k * (d i j * q i j) - d i j * (s i * s j)) := fun i j ↦ by
    simp only [mul_assoc, ← mul_sum, sum_sum_sub_mul_sub, hs, hq]
    ring
  rw [sum_comm₄]
  simp only [hij]
  simp only [mul_add, mul_sub, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  exact sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ by ring

omit [DecidableEq V] in
/-- For `D ≥ 0`, with `X_c = (x_{ic})ᵢ` and `s = ∑_c X_c`,
`k ∑_c X_cᵀ D X_c - ∑ᵢⱼ Dᵢⱼ (sᵢ + sⱼ) + ∑ᵢⱼ Dᵢⱼ` is a sum of squares: it is
`½ ∑_{c,c'} (X_c - X_{c'})ᵀ D (X_c - X_{c'}) + (s - 𝟙)ᵀ D (s - 𝟙)`. -/
private theorem isSumSq_coloring {k : ℕ} {D : Matrix V V ℝ} (hD : D.PosSemidef) :
    IsSumSq (C (k : ℝ) * ∑ i, ∑ j, C (D i j) * ∑ c, X (i, c) * X (j, c) -
      ∑ i, ∑ j, C (D i j) * (∑ c, X (i, c) + ∑ c, X (j, c)) + C (∑ i, ∑ j, D i j) :
        MvPolynomial (V × Fin k) ℝ) := by
  have hP : IsSumSq (∑ c, ∑ c', ∑ i, ∑ j, C (D i j) * (X (i, c) - X (i, c')) *
      (X (j, c) - X (j, c')) : MvPolynomial (V × Fin k) ℝ) :=
    IsSumSq.sum fun c _ ↦ IsSumSq.sum fun c' _ ↦ by
      simpa only [map_sum, map_mul, aeval_C, aeval_X, algebraMap_eq] using
        (isSumSq_quad_form hD).map
          (aeval fun i ↦ (X (i, c) - X (i, c') : MvPolynomial (V × Fin k) ℝ))
  have hR : IsSumSq (∑ i, ∑ j, C (D i j) * (∑ c, X (i, c) - 1) * (∑ c, X (j, c) - 1) :
      MvPolynomial (V × Fin k) ℝ) := by
    simpa only [map_sum, map_mul, aeval_C, aeval_X, algebraMap_eq] using
      (isSumSq_quad_form hD).map (aeval fun i ↦ (∑ c, X (i, c) - 1 : MvPolynomial (V × Fin k) ℝ))
  have e := coloring_identity (fun i j ↦ (C (D i j) : MvPolynomial (V × Fin k) ℝ))
    (fun i c ↦ X (i, c)) (fun i ↦ ∑ c, X (i, c)) (fun _ ↦ rfl)
    (fun i j ↦ ∑ c, X (i, c) * X (j, c)) (fun _ _ ↦ rfl)
  have h2 : (C 2⁻¹ : MvPolynomial (V × Fin k) ℝ) * 2 = 1 := by
    rw [← map_ofNat C 2, ← C_mul, inv_mul_cancel₀ two_ne_zero, C_1]
  beta_reduce at e
  convert (isSumSq_C_mul (by norm_num : (0 : ℝ) ≤ 2⁻¹) hP).add hR using 1
  rw [eq_sub_of_add_eq e, mul_sub, ← mul_assoc, ← mul_assoc, h2, one_mul, one_mul,
    sub_add_cancel, map_natCast]
  simp only [map_sum]

omit [DecidableEq V] in
/-- Modulo the coloring system, `k ∑_c X_cᵀ D X_c - ∑ᵢⱼ Dᵢⱼ (sᵢ + sⱼ) + ∑ᵢⱼ Dᵢⱼ` is
`k - ∑ᵢⱼ Dᵢⱼ`: adding four sums of constraint multiples gives `k - ∑ᵢⱼ Dᵢⱼ`. -/
private theorem coloring_eq (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} {D : Matrix V V ℝ}
    (htr : ∑ i, D i i = 1) (hG : ∀ i j, i ≠ j → ¬G.Adj i j → D i j = 0) :
    (C (k : ℝ) * ∑ i, ∑ j, C (D i j) * ∑ c, X (i, c) * X (j, c) -
          ∑ i, ∑ j, C (D i j) * (∑ c, X (i, c) + ∑ c, X (j, c)) + C (∑ i, ∑ j, D i j) +
        ∑ i, ∑ c, C (-(k * D i i)) * (X (i, c) ^ 2 - X (i, c)) +
        ∑ i, C (-(k * D i i)) * (∑ c, X (i, c) - 1) +
        ∑ i, ∑ j, C (-(k * if G.Adj i j then D i j else 0)) * ∑ c, X (i, c) * X (j, c) +
        ∑ i, ∑ j, (C (D i j) * (∑ c, X (i, c) - 1) + C (D i j) * (∑ c, X (j, c) - 1)) :
          MvPolynomial (V × Fin k) ℝ) = C ((k : ℝ) - ∑ i, ∑ j, D i j) := by
  classical
  -- `∑_c X_cᵀ D X_c` is its diagonal part plus its edge part.
  have hQ : (∑ i, ∑ j, C (D i j) * ∑ c, X (i, c) * X (j, c) : MvPolynomial (V × Fin k) ℝ) =
      ∑ i, C (D i i) * ∑ c, X (i, c) * X (i, c) +
        ∑ i, ∑ j, C (if G.Adj i j then D i j else 0) * ∑ c, X (i, c) * X (j, c) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [Fintype.sum_eq_add_sum_compl i, Fintype.sum_eq_add_sum_compl i]
    simp only [G.irrefl, ite_false, map_zero, zero_mul, zero_add]
    refine congrArg _ (sum_congr rfl fun j hj ↦ ?_)
    have hij : i ≠ j := fun h ↦ by simp [h] at hj
    by_cases hadj : G.Adj i j
    · simp [hadj]
    · simp [hadj, hG i j hij hadj]
  have ha : (∑ i, ∑ c, C (-(k * D i i)) * (X (i, c) ^ 2 - X (i, c)) :
      MvPolynomial (V × Fin k) ℝ) = C (k : ℝ) * ∑ i, C (D i i) * ∑ c, X (i, c) -
        C (k : ℝ) * ∑ i, C (D i i) * ∑ c, X (i, c) * X (i, c) := by
    rw [mul_sum, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ ↦ ?_
    simp only [mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun c _ ↦ ?_
    rw [map_neg, map_mul]
    ring
  have hb : (∑ i, C (-(k * D i i)) * (∑ c, X (i, c) - 1) : MvPolynomial (V × Fin k) ℝ) =
      C (k : ℝ) * ∑ i, C (D i i) - C (k : ℝ) * ∑ i, C (D i i) * ∑ c, X (i, c) := by
    rw [mul_sum, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [map_neg, map_mul]
    ring
  have hc : (∑ i, ∑ j, C (-(k * if G.Adj i j then D i j else 0)) * ∑ c, X (i, c) * X (j, c) :
      MvPolynomial (V × Fin k) ℝ) = -(C (k : ℝ) *
        ∑ i, ∑ j, C (if G.Adj i j then D i j else 0) * ∑ c, X (i, c) * X (j, c)) := by
    rw [mul_sum, ← sum_neg_distrib]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [mul_sum, ← sum_neg_distrib]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [map_neg, map_mul]
    ring
  have hd : (∑ i, ∑ j, (C (D i j) * (∑ c, X (i, c) - 1) + C (D i j) * (∑ c, X (j, c) - 1)) :
      MvPolynomial (V × Fin k) ℝ) = ∑ i, ∑ j, C (D i j) * (∑ c, X (i, c) + ∑ c, X (j, c)) -
        2 * ∑ i, ∑ j, C (D i j) := by
    rw [mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun j _ ↦ ?_
    ring
  have htrC : ∑ i, (C (D i i) : MvPolynomial (V × Fin k) ℝ) = 1 := by
    rw [← map_sum, htr, map_one]
  have hJ : (C (∑ i, ∑ j, D i j) : MvPolynomial (V × Fin k) ℝ) = ∑ i, ∑ j, C (D i j) := by
    simp only [map_sum]
  rw [map_sub, ha, hb, hc, hd, htrC, hJ, hQ]
  ring

omit [Fintype V] [DecidableEq V] in
private theorem coeffNorm1_sum_X_le {k : ℕ} (i : V) :
    coeffNorm1 (∑ c, X (i, c) : MvPolynomial (V × Fin k) ℝ) ≤ k :=
  (coeffNorm1_sum_le_card_mul univ _ fun c _ ↦ (coeffNorm1_X (i, c)).le).trans_eq (by simp)

omit [Fintype V] [DecidableEq V] in
private theorem coeffNorm1_sum_X_mul_X_le {k : ℕ} (i j : V) :
    coeffNorm1 (∑ c, X (i, c) * X (j, c) : MvPolynomial (V × Fin k) ℝ) ≤ k :=
  (coeffNorm1_sum_le_card_mul univ _ fun c _ ↦
    (coeffNorm1_X_mul (i, c) (X (j, c))).trans_le (coeffNorm1_X (j, c)).le).trans_eq (by simp)

omit [Fintype V] [DecidableEq V] in
private theorem totalDegree_sum_X_le {k : ℕ} (i : V) :
    (∑ c, X (i, c) : MvPolynomial (V × Fin k) ℝ).totalDegree ≤ 1 :=
  totalDegree_finsetSum_le fun c _ ↦ (totalDegree_X (i, c)).le

omit [Fintype V] [DecidableEq V] in
private theorem totalDegree_sum_X_mul_X_le {k : ℕ} (i j : V) :
    (∑ c, X (i, c) * X (j, c) : MvPolynomial (V × Fin k) ℝ).totalDegree ≤ 2 :=
  totalDegree_finsetSum_le fun c _ ↦
    totalDegree_mul_le_of_le (totalDegree_X (i, c)).le (totalDegree_X (j, c)).le

omit [DecidableEq V] in
/-- `‖∑ᵢⱼ Dᵢⱼ pᵢⱼ‖₁ ≤ (∑ᵢⱼ |Dᵢⱼ|) b` for polynomials with `‖pᵢⱼ‖₁ ≤ b`. -/
private theorem coeffNorm1_sum_sum_C_mul_le {σ : Type*} (D : V → V → ℝ)
    {p : V → V → MvPolynomial σ ℝ} {b : ℝ} (hp : ∀ i j, coeffNorm1 (p i j) ≤ b) :
    coeffNorm1 (∑ i, ∑ j, C (D i j) * p i j) ≤ (∑ i, ∑ j, |D i j|) * b := by
  calc coeffNorm1 (∑ i, ∑ j, C (D i j) * p i j)
      ≤ ∑ i, ∑ j, |D i j| * b := (coeffNorm1_sum_le _ _).trans (sum_le_sum fun i _ ↦
        (coeffNorm1_sum_le _ _).trans (sum_le_sum fun j _ ↦ by
          rw [coeffNorm1_C_mul]
          exact mul_le_mul_of_nonneg_left (hp i j) (abs_nonneg _)))
    _ = (∑ i, ∑ j, |D i j|) * b := by simp only [sum_mul]

omit [DecidableEq V] in
private theorem totalDegree_sum_sum_C_mul_le {σ : Type*} (D : V → V → ℝ)
    {p : V → V → MvPolynomial σ ℝ} {n : ℕ} (hp : ∀ i j, (p i j).totalDegree ≤ n) :
    (∑ i, ∑ j, C (D i j) * p i j).totalDegree ≤ n :=
  totalDegree_finsetSum_le fun i _ ↦ totalDegree_finsetSum_le fun j _ ↦
    (totalDegree_C_mul_le _ _).trans (hp i j)

omit [DecidableEq V] in
open Matrix in
/-- For a positive semidefinite `M` with constant row sums `μ > 0`, `(n / μ) M - J` is positive
semidefinite, `n = |V|`: with `s = ∑ᵢ xᵢ`, `(x - (s / n) 𝟙)ᵀ M (x - (s / n) 𝟙) ≥ 0` gives
`xᵀ M x ≥ μ s² / n`. -/
private theorem posSemidef_smul_sub_ones {M : Matrix V V ℝ} (hM : M.PosSemidef) {μ : ℝ}
    (hμ : 0 < μ) (hrow : M *ᵥ (fun _ ↦ 1) = fun _ ↦ μ) :
    ((Fintype.card V / μ) • M - Matrix.of fun _ _ ↦ (1 : ℝ)).PosSemidef := by
  set n : ℝ := (Fintype.card V : ℝ) with hn
  have hJ : (Matrix.of fun _ _ ↦ (1 : ℝ) : Matrix V V ℝ).IsHermitian :=
    IsHermitian.ext fun _ _ ↦ by simp
  refine PosSemidef.of_dotProduct_mulVec_nonneg ((hM.1.smul (IsSelfAdjoint.all _)).sub hJ)
    fun x ↦ ?_
  set s := ∑ i, x i with hs
  have hJx : (Matrix.of fun _ _ ↦ (1 : ℝ) : Matrix V V ℝ) *ᵥ x = fun _ ↦ s := by
    ext i
    simp [mulVec, dotProduct, hs]
  have hxc : ∀ c : ℝ, x ⬝ᵥ (fun _ ↦ c) = c * s := fun c ↦ by
    simp [dotProduct, hs, mul_sum, mul_comm]
  have hcx : ∀ c : ℝ, (fun _ ↦ c) ⬝ᵥ x = c * s := fun c ↦ by
    simp [dotProduct, hs, mul_sum]
  have h11 : (fun _ ↦ (1 : ℝ)) ⬝ᵥ (fun _ ↦ μ : V → ℝ) = μ * n := by
    simp [dotProduct, hn, mul_comm]
  -- `𝟙ᵀ M x = (M 𝟙)ᵀ x = μ s`, as `M` is symmetric.
  have h1x : (fun _ ↦ (1 : ℝ)) ⬝ᵥ (M *ᵥ x) = μ * s := by
    rw [dotProduct_mulVec, ← mulVec_transpose,
      (conjTranspose_eq_transpose_of_trivial M).symm.trans hM.1, hrow, hcx]
  have h1 := hM.dotProduct_mulVec_nonneg (x - (s / n) • fun _ ↦ 1)
  simp only [star_trivial, mulVec_sub, mulVec_smul, hrow, sub_dotProduct, dotProduct_sub,
    smul_dotProduct, dotProduct_smul, h1x, hxc, h11, smul_eq_mul] at h1
  simp only [star_trivial, sub_mulVec, smul_mulVec, hJx, dotProduct_sub, dotProduct_smul, hxc,
    smul_eq_mul]
  rcases (Nat.cast_nonneg (Fintype.card V) : (0 : ℝ) ≤ n).eq_or_lt with h0 | h0
  · have : IsEmpty V := Fintype.card_eq_zero_iff.1 (by exact_mod_cast h0.symm)
    simp [hs]
  · have hn0 : n ≠ 0 := h0.ne'
    have e : n / μ * x ⬝ᵥ M *ᵥ x - s * s = n / μ * (x ⬝ᵥ M *ᵥ x - s / n * (μ * s) -
        s / n * (μ * s - s / n * (μ * n))) := by
      field_simp
      ring
    rw [e]
    exact mul_nonneg (div_nonneg h0.le hμ.le) h1

omit [DecidableEq V] in
/-- For a `d`-regular `G` and `t ≥ 0`, `∑ᵢ ∑ⱼ |(J - t A)ᵢⱼ| ≤ n² + t n d`, `n = |V|`: each entry
is at most `1 + t Aᵢⱼ` in absolute value, and the entries of `A` sum to `n d`. -/
private theorem sum_abs_ones_sub_smul_adjMatrix_le (G : SimpleGraph V) [DecidableRel G.Adj]
    {d : ℕ} (hG : G.IsRegularOfDegree d) {t : ℝ} (ht : 0 ≤ t) :
    ∑ i, ∑ j, |(Matrix.of (fun _ _ ↦ (1 : ℝ)) - t • G.adjMatrix ℝ : Matrix V V ℝ) i j| ≤
      (Fintype.card V : ℝ) ^ 2 + t * (Fintype.card V * d) := by
  have hA : ∀ i j, 0 ≤ G.adjMatrix ℝ i j := fun i j ↦ by
    rw [SimpleGraph.adjMatrix_apply]
    split_ifs <;> norm_num
  have hrow : ∀ i, ∑ j, G.adjMatrix ℝ i j = d := fun i ↦ by
    simpa [Matrix.mulVec, dotProduct] using
      SimpleGraph.adjMatrix_mulVec_const_apply_of_regular (α := ℝ) (a := 1) hG (v := i)
  calc ∑ i, ∑ j, |(Matrix.of (fun _ _ ↦ (1 : ℝ)) - t • G.adjMatrix ℝ : Matrix V V ℝ) i j|
      ≤ ∑ i, ∑ j, (1 + t * G.adjMatrix ℝ i j) := sum_le_sum fun i _ ↦ sum_le_sum fun j _ ↦ by
        rw [Matrix.sub_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
        refine (abs_sub _ _).trans_eq ?_
        rw [abs_one, abs_of_nonneg (mul_nonneg ht (hA i j))]
    _ = (Fintype.card V : ℝ) ^ 2 + t * (Fintype.card V * d) := by
        simp only [sum_add_distrib, ← mul_sum, hrow, sum_const, card_univ, nsmul_eq_mul]
        ring

end Theta

namespace Derives

open Theta in
/-- The weighted theta bound for `θ > 0`. -/
private theorem lovasz_theta_pos (G : SimpleGraph V) {c : V → ℝ}
    (hc : ∀ i, 0 ≤ c i) {B : Matrix V V ℝ} (hB : ∀ i j, ¬G.Adj i j → B i j = √(c i * c j))
    {θ : ℝ} (hθ0 : 0 < θ) (h : (θ • 1 - B).PosSemidef) :
    Derives (indepSetSystem G) 2 0
      (θ + 5 * ∑ i, c i + 2 * ((∑ i, c i) ^ 2 + ∑ i, ∑ j, |B i j| * √(c i * c j)) / θ)
      (C θ - ∑ i, C (c i) * X i) := by
  classical
  set W := ∑ i, c i with hWdef
  set M := ∑ i, ∑ j, |B i j| * √(c i * c j) with hMdef
  set s : MvPolynomial V ℝ := ∑ i, C (c i) * X i with hs
  set A : MvPolynomial V ℝ := ∑ i, C (c i) * X i ^ 2 with hA
  set P : MvPolynomial V ℝ := ∑ i, ∑ j, C (B i j * (√(c i) * √(c j))) * (X i * X j) with hP
  set e : V → V → ℝ := fun i j ↦ if G.Adj i j then B i j * √(c i * c j) - c i * c j else 0
    with he
  set E : MvPolynomial V ℝ := ∑ i, ∑ j, C (e i j) * (X i * X j) with hE
  set D : MvPolynomial V ℝ := ∑ i, C (c i) * (X i ^ 2 - X i) with hD
  have hθi : (C θ⁻¹ : MvPolynomial V ℝ) * C θ = 1 := by
    rw [← C_mul, inv_mul_cancel₀ hθ0.ne', C_1]
  have hPE : P = s ^ 2 + E := sum_B_eq G hc hB
  have hAD : A = s + D := by simp only [hA, hs, hD, mul_sub, sum_sub_distrib]; ring
  -- `vᵀ (θ I - B) v = θ A - P` is a sum of squares.
  have hQ : IsSumSq (C θ * A - P) := by
    rw [hA, hP, ← aeval_quad_form hc B θ]
    exact (isSumSq_quad_form h).map _
  have hsn : coeffNorm1 s ≤ W := (coeffNorm1_sum_le _ _).trans (sum_le_sum fun i _ ↦ by
    rw [coeffNorm1_C_mul, coeffNorm1_X, mul_one, abs_of_nonneg (hc i)])
  have hAn : coeffNorm1 A ≤ W := (coeffNorm1_sum_le _ _).trans (sum_le_sum fun i _ ↦ by
    rw [coeffNorm1_C_mul, coeffNorm1_X_pow, mul_one, abs_of_nonneg (hc i)])
  have hPn : coeffNorm1 P ≤ M := (coeffNorm1_sum_le _ _).trans (sum_le_sum fun i _ ↦
    (coeffNorm1_sum_le _ _).trans (sum_le_sum fun j _ ↦ by
      rw [coeffNorm1_C_mul, coeffNorm1_X_mul, coeffNorm1_X, mul_one, ← Real.sqrt_mul (hc i),
        abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]))
  have hd1 : (C θ - s).totalDegree ≤ 1 := totalDegree_sub_le_of_le (totalDegree_C θ).le
    (totalDegree_finsetSum_le fun i _ ↦ (totalDegree_C_mul_le _ _).trans (totalDegree_X i).le)
    |>.trans (by simp)
  have hAd : A.totalDegree ≤ 2 := totalDegree_finsetSum_le fun i _ ↦
    (totalDegree_C_mul_le _ _).trans (totalDegree_X_pow i 2).le
  have hXX : ∀ i j : V, (X i * X j : MvPolynomial V ℝ).totalDegree ≤ 2 := fun i j ↦
    totalDegree_mul_le_of_le (totalDegree_X i).le (totalDegree_X j).le
  have hPd : P.totalDegree ≤ 2 := totalDegree_finsetSum_le fun i _ ↦
    totalDegree_finsetSum_le fun j _ ↦ (totalDegree_C_mul_le _ _).trans (hXX i j)
  -- The sum of squares `((θ - s)² + vᵀ (θ I - B) v) / θ`.
  have hS : Derives (indepSetSystem G) 2 0 (((θ + W) ^ 2 + (θ * W + M)) / θ)
      (C θ⁻¹ * ((C θ - s) ^ 2 + (C θ * A - P))) := by
    refine of_isSumSq _ (isSumSq_C_mul (inv_nonneg.2 hθ0.le) ((IsSumSq.sq _).add hQ))
      ((totalDegree_C_mul_le _ _).trans ((totalDegree_add _ _).trans (max_le
        ((totalDegree_pow_le_of_le 2 hd1).trans (by omega))
        (totalDegree_sub_le_of_le ((totalDegree_C_mul_le _ _).trans hAd) hPd |>.trans
          (by omega))))) ?_
    rw [coeffNorm1_C_mul, abs_of_pos (inv_pos.2 hθ0), div_eq_inv_mul]
    refine mul_le_mul_of_nonneg_left (coeffNorm1_add_le_of_le (coeffNorm1_pow_le_of_le
      (coeffNorm1_sub_le_of_le (by simp [abs_of_pos hθ0]) hsn) 2)
      (coeffNorm1_sub_le_of_le ?_ hPn)) (inv_nonneg.2 hθ0.le)
    rw [coeffNorm1_C_mul, abs_of_pos hθ0]
    exact mul_le_mul_of_nonneg_left hAn hθ0.le
  -- The Boolean equalities, `-∑ᵢ cᵢ (wᵢ² - wᵢ)`.
  have hDd : Derives (indepSetSystem G) 2 0 (2 * W) (∑ i, C (-c i) * (X i ^ 2 - X i)) := by
    refine (sum univ fun i _ ↦ ideal (q := 0) (X_sq_sub_X_mem_indepSetSystem G i) (C (-c i))
      ?_).mono_size ?_
    · rw [totalDegree_C, zero_add]
      exact totalDegree_sub_le_of_le (totalDegree_X_pow i 2).le (totalDegree_X i).le |>.trans
        (by omega)
    · rw [mul_sum]
      refine sum_le_sum fun i _ ↦ ?_
      rw [coeffNorm1_C, abs_neg, abs_of_nonneg (hc i), mul_comm]
      exact mul_le_mul_of_nonneg_right (coeffNorm1_sub_le_of_le (coeffNorm1_X_pow i 2).le
        (coeffNorm1_X i).le |>.trans_eq (by norm_num)) (hc i)
  -- The edge equalities, `∑ᵢⱼ eᵢⱼ wᵢ wⱼ / θ`.
  have he_le : ∀ i j, |e i j| ≤ |B i j| * √(c i * c j) + c i * c j := fun i j ↦ by
    simp only [he]
    split_ifs
    · refine (abs_sub _ _).trans (le_of_eq ?_)
      rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (mul_nonneg (hc i) (hc j))]
    · rw [abs_zero]
      exact add_nonneg (mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _))
        (mul_nonneg (hc i) (hc j))
  have hEd : Derives (indepSetSystem G) 2 0 ((M + W ^ 2) / θ)
      (∑ i, ∑ j, C (e i j / θ) * (X i * X j)) := by
    have hterm : ∀ i j, Derives (indepSetSystem G) 2 0 (|e i j| / θ)
        (C (e i j / θ) * (X i * X j)) := fun i j ↦ by
      by_cases hij : G.Adj i j
      · refine (ideal (X_mul_X_mem_indepSetSystem hij) (C (e i j / θ))
          (by rw [totalDegree_C, zero_add]; exact hXX i j)).mono_size (le_of_eq ?_)
        rw [coeffNorm1_C, coeffNorm1_X_mul, coeffNorm1_X, mul_one, abs_div, abs_of_pos hθ0]
      · refine (zero _ _ _ (by positivity)).congr ?_
        simp [he, hij]
    refine (sum univ fun i _ ↦ sum univ fun j _ ↦ hterm i j).mono_size ?_
    simp only [← sum_div]
    refine div_le_div_of_nonneg_right ?_ hθ0.le
    calc ∑ i, ∑ j, |e i j| ≤ ∑ i, ∑ j, (|B i j| * √(c i * c j) + c i * c j) :=
          sum_le_sum fun i _ ↦ sum_le_sum fun j _ ↦ he_le i j
      _ = M + W ^ 2 := by
          rw [hMdef, hWdef, sq, sum_mul_sum, ← sum_add_distrib]
          simp only [sum_add_distrib]
  refine (((hS.add hDd).add hEd).mono_size (le_of_eq ?_)).congr ?_
  · field_simp
    ring
  · have hEθ : ∑ i, ∑ j, C (e i j / θ) * (X i * X j) = C θ⁻¹ * E := by
      simp only [hE, mul_sum, div_eq_mul_inv, map_mul]
      exact sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ by ring
    have hDθ : ∑ i, C (-c i) * (X i ^ 2 - X i) = -D := by
      simp only [hD, map_neg, neg_mul, sum_neg_distrib]
    rw [hEθ, hDθ, hPE, hAD]
    linear_combination (C θ - s + D) * hθi

open Theta in
/-- **The weighted Lovász theta bound** `∑ᵢ cᵢ wᵢ ≤ θ` on the independent-set system of a graph
`G`, for weights `cᵢ ≥ 0`, a matrix `B` with `Bᵢⱼ = √(cᵢ cⱼ)` whenever `ij ∉ E` (in particular
for `i = j`), and `θ ≥ 0` with `θ I - B` positive semidefinite: in degree `2` and size
`θ + 5 W + 2 (W² + M) / θ`, with `W = ∑ᵢ cᵢ` and `M = ∑ᵢ ∑ⱼ |Bᵢⱼ| √(cᵢ cⱼ)`.

Known; SoS form observed by Lovász [Lov94], see [GPT10, §3.1]; here with the explicit certificate of
the dual matrix. -/
theorem lovasz_theta_weighted (G : SimpleGraph V) {c : V → ℝ} (hc : ∀ i, 0 ≤ c i)
    {B : Matrix V V ℝ} (hB : ∀ i j, ¬G.Adj i j → B i j = √(c i * c j)) {θ : ℝ} (hθ : 0 ≤ θ)
    (h : (θ • 1 - B).PosSemidef) :
    Derives (indepSetSystem G) 2 0
      (θ + 5 * ∑ i, c i + 2 * ((∑ i, c i) ^ 2 + ∑ i, ∑ j, |B i j| * √(c i * c j)) / θ)
      (C θ - ∑ i, C (c i) * X i) := by
  classical
  have hW0 : 0 ≤ ∑ i, c i := sum_nonneg fun i _ ↦ hc i
  rcases hθ.eq_or_lt with rfl | hθ0
  · -- `θ = 0`: the diagonal of `-B` is `-cᵢ ≥ 0`, so every weight vanishes.
    have hc0 : ∀ i, c i = 0 := fun i ↦ by
      have h1 := h.diag_nonneg (i := i)
      rw [Matrix.sub_apply, hB i i G.irrefl, Real.sqrt_mul_self (hc i)] at h1
      simp only [zero_smul, Matrix.zero_apply, zero_sub, Left.nonneg_neg_iff] at h1
      exact le_antisymm h1 (hc i)
    refine (zero _ _ _ (by
      simp only [div_zero, add_zero, zero_add]
      exact mul_nonneg (by norm_num) hW0)).congr ?_
    simp [hc0]
  exact lovasz_theta_pos G hc hB hθ0 h

/-- **The Lovász theta bound** `∑ᵢ wᵢ ≤ θ` on the independent-set system of a graph `G`, for a
matrix `B` with `Bᵢⱼ = 1` whenever `ij ∉ E` (in particular for `i = j`) and `θ ≥ 0` with
`θ I - B` positive semidefinite: in degree `2` and size `θ + 5 n + 2 (n² + ∑ᵢ ∑ⱼ |Bᵢⱼ|) / θ`,
`n = |V|`.

Known; SoS form observed by Lovász [Lov94], see [GPT10, §3.1]; here with the explicit certificate of
the dual matrix. -/
theorem lovasz_theta (G : SimpleGraph V) {B : Matrix V V ℝ} (hB : ∀ i j, ¬G.Adj i j → B i j = 1)
    {θ : ℝ} (hθ : 0 ≤ θ) (h : (θ • 1 - B).PosSemidef) :
    Derives (indepSetSystem G) 2 0
      (θ + 5 * Fintype.card V + 2 * ((Fintype.card V : ℝ) ^ 2 + ∑ i, ∑ j, |B i j|) / θ)
      (C θ - ∑ i, X i) := by
  have h' := lovasz_theta_weighted G (c := fun _ ↦ 1) (fun _ ↦ zero_le_one)
    (fun i j hij ↦ by rw [hB i j hij, mul_one, Real.sqrt_one]) hθ h
  simpa using h'

open Theta Matrix in
/-- **Hoffman's ratio bound** `∑ᵢ wᵢ ≤ n (-λ)/(d - λ)` on the independent-set system of a
`d`-regular graph `G` whose adjacency matrix `A` has `A - λ I` positive semidefinite, `λ < 0`
(such as the least eigenvalue of `A`), `n = |V|`: in degree `2` and size
`n (-λ)/(d - λ) + 5 n + 2 n (3d - 2λ)/(-λ)`.

Known; for Hoffman's ratio bound, which is at least `ϑ(G)` [Hae21, Theorem 1 and §3], the theta
bound gives a degree-`2` proof; here an explicit one. -/
theorem hoffman (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ} (hG : G.IsRegularOfDegree d)
    {lam : ℝ} (hlam : lam < 0) (hA : (G.adjMatrix ℝ - lam • 1).PosSemidef) :
    Derives (indepSetSystem G) 2 0
      (Fintype.card V * -lam / (d - lam) + 5 * Fintype.card V +
        2 * Fintype.card V * (3 * d - 2 * lam) / -lam)
      (C (Fintype.card V * -lam / (d - lam)) - ∑ i, X i) := by
  set n : ℝ := (Fintype.card V : ℝ)
  set J : Matrix V V ℝ := Matrix.of fun _ _ ↦ 1 with hJ
  have hn0 : 0 ≤ n := Nat.cast_nonneg _
  have hμ : 0 < (d : ℝ) - lam := by linarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
  set t := n / (d - lam) with ht
  have ht0 : 0 ≤ t := div_nonneg hn0 hμ.le
  have hθ : 0 ≤ n * -lam / (d - lam) :=
    div_nonneg (mul_nonneg hn0 (neg_nonneg.2 hlam.le)) hμ.le
  -- `θ I - (J - t A) = t (A - λ I) - J`, positive semidefinite as `(A - λ I) 𝟙 = (d - λ) 𝟙`.
  have hrow : (G.adjMatrix ℝ - lam • 1) *ᵥ (fun _ ↦ 1) = fun _ ↦ (d - lam) := by
    ext i
    simp [Matrix.sub_mulVec, Matrix.smul_mulVec, hG i]
  have hB : (n * -lam / (d - lam)) • 1 - (J - t • G.adjMatrix ℝ) =
      t • (G.adjMatrix ℝ - lam • 1) - J := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, ht]
    ring
  have h := lovasz_theta G (B := J - t • G.adjMatrix ℝ) (fun i j hij ↦ by simp [hJ, hij]) hθ
    (by rw [hB]; exact posSemidef_smul_sub_ones hA hμ hrow)
  refine h.mono_size (add_le_add le_rfl ?_)
  rcases hn0.eq_or_lt with h0 | h0
  · rw [← h0]
    simp
  have hθ0 : 0 < n * -lam / (d - lam) := div_pos (mul_pos h0 (neg_pos.2 hlam)) hμ
  calc 2 * (n ^ 2 + ∑ i, ∑ j, |(J - t • G.adjMatrix ℝ) i j|) / (n * -lam / (d - lam))
      ≤ 2 * (n ^ 2 + (n ^ 2 + t * (n * d))) / (n * -lam / (d - lam)) :=
        div_le_div_of_nonneg_right (by linarith [sum_abs_ones_sub_smul_adjMatrix_le G hG ht0])
          hθ0.le
    _ = 2 * n * (3 * d - 2 * lam) / -lam := by
        rw [ht]
        field_simp
        ring

omit [DecidableEq V] in
open Theta in
/-- The sum of squares `k ∑_c X_cᵀ D X_c - ∑ᵢⱼ Dᵢⱼ (sᵢ + sⱼ) + ∑ᵢⱼ Dᵢⱼ`, with
`X_c = (x_{ic})ᵢ` and `sᵢ = ∑_c x_{ic}`, in degree `2` and size `(k + 1)² N`,
`N = ∑ᵢ ∑ⱼ |Dᵢⱼ|`. -/
private theorem coloring_sos (G : SimpleGraph V) (k : ℕ) {D : Matrix V V ℝ}
    (hD : D.PosSemidef) :
    Derives (coloringSystem G k) 2 0 ((k + 1) ^ 2 * ∑ i, ∑ j, |D i j|)
      (C (k : ℝ) * ∑ i, ∑ j, C (D i j) * ∑ c, X (i, c) * X (j, c) -
        ∑ i, ∑ j, C (D i j) * (∑ c, X (i, c) + ∑ c, X (j, c)) + C (∑ i, ∑ j, D i j)) := by
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  refine of_isSumSq _ (isSumSq_coloring hD) ?_ ?_
  · refine (totalDegree_add_le_of_le (totalDegree_sub_le_of_le ((totalDegree_C_mul_le _ _).trans
      (totalDegree_sum_sum_C_mul_le D fun i j ↦ totalDegree_sum_X_mul_X_le i j))
      (totalDegree_sum_sum_C_mul_le (n := 1) D fun i j ↦ (totalDegree_add_le_of_le
        (totalDegree_sum_X_le i) (totalDegree_sum_X_le j)).trans (by norm_num)))
      (totalDegree_C _).le).trans (by norm_num)
  · have hJ : coeffNorm1 (C (∑ i, ∑ j, D i j) : MvPolynomial (V × Fin k) ℝ) ≤
        ∑ i, ∑ j, |D i j| := by
      rw [coeffNorm1_C]
      exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ ↦ abs_sum_le_sum_abs _ _)
    refine (coeffNorm1_add_le_of_le (coeffNorm1_sub_le_of_le
      (a := k * ((∑ i, ∑ j, |D i j|) * k)) ?_ (coeffNorm1_sum_sum_C_mul_le D fun i j ↦
        coeffNorm1_add_le_of_le (coeffNorm1_sum_X_le i) (coeffNorm1_sum_X_le j))) hJ).trans_eq
      (by ring)
    rw [coeffNorm1_C_mul, abs_of_nonneg hk]
    exact mul_le_mul_of_nonneg_left
      (coeffNorm1_sum_sum_C_mul_le D fun i j ↦ coeffNorm1_sum_X_mul_X_le i j) hk

omit [DecidableEq V] in
open Theta in
/-- **The Lovász theta bound for colorings** `⟨J, D⟩ ≤ k` on the coloring system of a graph `G`
with `k` colors, for a positive semidefinite matrix `D` with `∑ᵢ Dᵢᵢ = 1` and `Dᵢⱼ = 0` whenever
`i ≠ j` and `ij ∉ E`, where `⟨J, D⟩ = ∑ᵢ ∑ⱼ Dᵢⱼ`: in degree `2` and size `3 (k + 1)² (N + 1)`,
`N = ∑ᵢ ∑ⱼ |Dᵢⱼ|`.

Known; SoS form in [BKM19, Theorem 3] (a degree-`2` refutation of `k`-colorability exists if and
only if the largest `∑_{i,j} D_{ij}` exceeds `k`); here with the explicit certificate. -/
theorem lovasz_theta_coloring (G : SimpleGraph V) (k : ℕ) {D : Matrix V V ℝ}
    (hD : D.PosSemidef) (htr : ∑ i, D i i = 1) (hG : ∀ i j, i ≠ j → ¬G.Adj i j → D i j = 0) :
    Derives (coloringSystem G k) 2 0 (3 * (k + 1) ^ 2 * (∑ i, ∑ j, |D i j| + 1))
      (C ((k : ℝ) - ∑ i, ∑ j, D i j)) := by
  classical
  set N := ∑ i, ∑ j, |D i j| with hN
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hN0 : 0 ≤ N := sum_nonneg fun i _ ↦ sum_nonneg fun j _ ↦ abs_nonneg _
  have hKD : ∀ i, (0 : ℝ) ≤ k * D i i := fun i ↦ mul_nonneg hk hD.diag_nonneg
  -- `∑_c x_{ic} - 1` has degree `1` and `‖·‖₁ ≤ k + 1`.
  have hsd : ∀ (a : ℝ) i, (C a : MvPolynomial (V × Fin k) ℝ).totalDegree +
      (∑ c, X (i, c) - 1 : MvPolynomial (V × Fin k) ℝ).totalDegree ≤ 2 := fun a i ↦ by
    rw [totalDegree_C, zero_add]
    exact (totalDegree_sub_le_of_le (totalDegree_sum_X_le i)
      (totalDegree_one.trans_le zero_le_one)).trans (by norm_num)
  have hsn : ∀ i, coeffNorm1 (∑ c, X (i, c) - 1 : MvPolynomial (V × Fin k) ℝ) ≤ k + 1 :=
    fun i ↦ coeffNorm1_sub_le_of_le (coeffNorm1_sum_X_le i) coeffNorm1_one.le
  -- The Boolean equalities, `-k ∑ᵢ Dᵢᵢ ∑_c (x_{ic}² - x_{ic})`.
  have Ha : Derives (coloringSystem G k) 2 0 (2 * k ^ 2)
      (∑ i, ∑ c, C (-(k * D i i)) * (X (i, c) ^ 2 - X (i, c))) := by
    have h1 : ∀ i c, Derives (coloringSystem G k) 2 0 (k * D i i * 2)
        (C (-(k * D i i)) * (X (i, c) ^ 2 - X (i, c))) := fun i c ↦ by
      refine (ideal (X_sq_sub_X_mem_coloringSystem G i c) _
        (by rw [totalDegree_C, zero_add]; exact totalDegree_X_sq_sub_X_le _)).mono_size ?_
      rw [coeffNorm1_C, abs_neg, abs_of_nonneg (hKD i)]
      exact mul_le_mul_of_nonneg_left ((coeffNorm1_sub_le_of_le (coeffNorm1_X_pow _ 2).le
        (coeffNorm1_X _).le).trans_eq one_add_one_eq_two) (hKD i)
    refine (sum univ fun i _ ↦ sum univ fun c _ ↦ h1 i c).mono_size (le_of_eq ?_)
    calc ∑ i, ∑ _c : Fin k, (k : ℝ) * D i i * 2 = ∑ i, 2 * (k : ℝ) ^ 2 * D i i :=
          sum_congr rfl fun i _ ↦ by
            rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
            ring
      _ = 2 * k ^ 2 := by rw [← mul_sum, htr, mul_one]
  -- The color sums, `-k ∑ᵢ Dᵢᵢ (∑_c x_{ic} - 1)`.
  have Hb : Derives (coloringSystem G k) 2 0 (k * (k + 1))
      (∑ i, C (-(k * D i i)) * (∑ c, X (i, c) - 1)) := by
    have h1 : ∀ i, Derives (coloringSystem G k) 2 0 (k * (k + 1) * D i i)
        (C (-(k * D i i)) * (∑ c, X (i, c) - 1)) := fun i ↦ by
      refine (ideal (sum_X_sub_one_mem_coloringSystem G i) _ (hsd _ i)).mono_size ?_
      rw [coeffNorm1_C, abs_neg, abs_of_nonneg (hKD i)]
      exact (mul_le_mul_of_nonneg_left (hsn i) (hKD i)).trans_eq (by ring)
    refine (sum univ fun i _ ↦ h1 i).mono_size (le_of_eq ?_)
    rw [← mul_sum, htr, mul_one]
  -- The edge equalities, `-k ∑_{ij ∈ E} Dᵢⱼ ∑_c x_{ic} x_{jc}`.
  have Hc : Derives (coloringSystem G k) 2 0 (k ^ 2 * N)
      (∑ i, ∑ j, C (-(k * if G.Adj i j then D i j else 0)) * ∑ c, X (i, c) * X (j, c)) := by
    have h1 : ∀ i j, Derives (coloringSystem G k) 2 0 (k ^ 2 * |D i j|)
        (C (-(k * if G.Adj i j then D i j else 0)) * ∑ c, X (i, c) * X (j, c)) := fun i j ↦ by
      by_cases hij : G.Adj i j
      · refine (ideal (sum_X_mul_X_mem_coloringSystem hij) _ (by
          rw [totalDegree_C, zero_add]; exact totalDegree_sum_X_mul_X_le i j)).mono_size ?_
        simp only [coeffNorm1_C, hij, ↓reduceIte, abs_neg, abs_mul, abs_of_nonneg hk]
        exact (mul_le_mul_of_nonneg_left (coeffNorm1_sum_X_mul_X_le i j)
          (by positivity)).trans_eq (by ring)
      · refine (zero _ _ _ (by positivity)).congr ?_
        simp [hij]
    refine (sum univ fun i _ ↦ sum univ fun j _ ↦ h1 i j).mono_size (le_of_eq ?_)
    simp only [hN, mul_sum]
  -- The color sums again, `∑ᵢⱼ Dᵢⱼ ((sᵢ - 1) + (sⱼ - 1))` with `sᵢ = ∑_c x_{ic}`.
  have Hd : Derives (coloringSystem G k) 2 0 (2 * (k + 1) * N)
      (∑ i, ∑ j, (C (D i j) * (∑ c, X (i, c) - 1) + C (D i j) * (∑ c, X (j, c) - 1))) := by
    have h1 : ∀ i j l, Derives (coloringSystem G k) 2 0 ((k + 1) * |D i j|)
        (C (D i j) * (∑ c, X (l, c) - 1)) := fun i j l ↦ by
      refine (ideal (sum_X_sub_one_mem_coloringSystem G l) _ (hsd _ l)).mono_size ?_
      rw [coeffNorm1_C, mul_comm]
      exact mul_le_mul_of_nonneg_right (hsn l) (abs_nonneg _)
    refine (sum univ fun i _ ↦ sum univ fun j _ ↦ (h1 i j i).add (h1 i j j)).mono_size
      (le_of_eq ?_)
    simp only [hN, mul_sum]
    exact sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ by ring
  refine ((((((coloring_sos G k hD).add Ha).add Hb).add Hc).add Hd).mono_size ?_).congr
    (coloring_eq G htr hG)
  nlinarith [mul_nonneg hk hN0, mul_nonneg (mul_nonneg hk hk) hN0]

end Derives

end SoS
