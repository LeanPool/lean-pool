/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module  -- Adapted for Lean Pool from upstream.

public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Tactic.Lemma
public import Mathlib.Tactic.TypeStar

/-!
# The detectability lemma and its converse

Let `h_0, …, h_{m-1}` be orthogonal projections on an inner product space, and write
`Q_j = 1 - h_j`. For a vector `ψ`, put `ψ_k = Q_{k-1} ⋯ Q_0 ψ` and `φ = ψ_m`.

The detectability lemma (Arad, Landau, Vazirani and Vidick, arXiv:1602.08828v2,
`local_alg_arxiv_v2.tex`, Lemma `lem:dl`, lines 1508–1519; proved in Anshu, Arad and Vidick,
*Simple proof of the detectability lemma and spectral gap amplification*, Phys. Rev. B 93,
205142 (2016)) says: if each `h_i` fails to commute with at most `g` of the others, then
`⟨φ|H|φ⟩ ≤ g² (‖ψ‖² - ‖φ‖²)` for `H = ∑ h_i`. Equivalently, `‖φ‖² ≤ 1 / (ε_φ / g² + 1)` for a
unit vector `ψ`, where `ε_φ = ⟨φ|H|φ⟩ / ‖φ‖²`.

The proof bounds `‖h_i ψ_n‖` for `n > i` by induction on `n`. The step through a factor `Q_n`
that commutes with `h_i` does not increase it, and the step through a factor that does not
commute with `h_i` increases it by at most `‖h_n ψ_n‖`. Since
`‖h_n ψ_n‖² = ‖ψ_n‖² - ‖ψ_{n+1}‖²`, the Cauchy–Schwarz inequality and a double count of the
non-commuting pairs give the bound.

The converse (Lemma `lem:dl-converse`, lines 1528–1537) is stated in the source for an
eigenvector `ψ` of a nearest-neighbour Hamiltonian on a chain and for the product
`DL(H) = P P'` of the even and the odd factors, with the bound `1 - 4 ⟨ψ|H|ψ⟩`. Here it is
proved for every vector, with the constant `3`: if `P` and `P'` are products of two families of
commuting projections whose terms sum to `H`, then `‖P P' ψ‖² ≥ 1 - 3 ⟨ψ|H|ψ⟩` for every unit
vector `ψ`. The proof of Theorem `thm:FF-tH` (line 1565) applies the converse to a vector that
need not be an eigenvector, which this form covers.

## Main statements

* `ContinuousLinearMap.complementProd`: the product `Q_{k-1} ⋯ Q_0`.
* `ContinuousLinearMap.re_inner_sum_complementProd_le`: the detectability lemma,
  `⟨φ|H|φ⟩ ≤ g² (‖ψ‖² - ‖φ‖²)`.
* `ContinuousLinearMap.norm_sq_complementProd_le`: the form of the source.
* `ContinuousLinearMap.norm_sq_sub_norm_sq_complementProd_le`: the union bound
  `‖ψ‖² - ‖φ‖² ≤ ⟨ψ|H|ψ⟩` for commuting projections.
* `ContinuousLinearMap.one_sub_three_mul_le_norm_sq_complementProd_comp`: the converse.
* `ContinuousLinearMap.IsStarProjection.norm_sub_apply_sq_le`: a squared residual bound for an
  orthogonal projection.
-/

@[expose] public section

open scoped InnerProductSpace

section DetectabilityLemma

namespace ContinuousLinearMap

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- The product `(1 - h_{k-1}) ⋯ (1 - h_0)`, in which `1 - h_0` acts first. -/
noncomputable def complementProd (h : ℕ → E →L[𝕜] E) : ℕ → E →L[𝕜] E
  | 0 => 1
  | k + 1 => (1 - h k) * complementProd h k

@[simp]
theorem complementProd_zero (h : ℕ → E →L[𝕜] E) : complementProd h 0 = 1 := rfl

theorem complementProd_succ (h : ℕ → E →L[𝕜] E) (k : ℕ) :
    complementProd h (k + 1) = (1 - h k) * complementProd h k := rfl

theorem complementProd_succ_apply (h : ℕ → E →L[𝕜] E) (k : ℕ) (x : E) :
    complementProd h (k + 1) x = complementProd h k x - h k (complementProd h k x) := rfl

variable [CompleteSpace E]

section StarProjection

variable {p : E →L[𝕜] E}

theorem IsStarProjection.apply_apply_self (hp : IsStarProjection p) (x : E) :
    p (p x) = p x :=
  congr($(hp.isIdempotentElem.eq) x)

theorem IsStarProjection.inner_apply_left (hp : IsStarProjection p) (x y : E) :
    ⟪p x, y⟫_𝕜 = ⟪x, p y⟫_𝕜 := by
  rw [← adjoint_inner_right, ← star_eq_adjoint, hp.isSelfAdjoint.star_eq]

theorem IsStarProjection.inner_apply_self (hp : IsStarProjection p) (x : E) :
    ⟪x, p x⟫_𝕜 = ((‖p x‖ ^ 2 : ℝ) : 𝕜) := by
  rw [← IsStarProjection.apply_apply_self hp x, ← IsStarProjection.inner_apply_left hp,
    IsStarProjection.apply_apply_self hp, inner_self_eq_norm_sq_to_K, RCLike.ofReal_pow]

theorem IsStarProjection.re_inner_apply_self (hp : IsStarProjection p) (x : E) :
    RCLike.re ⟪x, p x⟫_𝕜 = ‖p x‖ ^ 2 := by
  rw [(IsStarProjection.inner_apply_self hp), RCLike.ofReal_re]

/-- Pythagoras for a projection: `‖x‖² = ‖p x‖² + ‖x - p x‖²`. -/
theorem IsStarProjection.norm_sq_eq (hp : IsStarProjection p) (x : E) :
    ‖x‖ ^ 2 = ‖p x‖ ^ 2 + ‖x - p x‖ ^ 2 := by
  have h0 : ⟪p x, x - p x⟫_𝕜 = 0 := by
    rw [IsStarProjection.inner_apply_left hp, map_sub, IsStarProjection.apply_apply_self hp,
      sub_self, inner_zero_right]
  have := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (p x) (x - p x) h0
  simpa only [add_sub_cancel, sq] using this

theorem IsStarProjection.norm_apply_le (hp : IsStarProjection p) (x : E) :
    ‖p x‖ ≤ ‖x‖ := by
  have h := IsStarProjection.norm_sq_eq hp x
  exact le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg x) (by nlinarith [sq_nonneg ‖x - p x‖])

end StarProjection

variable {h : ℕ → E →L[𝕜] E}

/-- One factor removes the mass `‖h_k ψ_k‖²`. -/
theorem norm_sq_complementProd_succ (hh : ∀ k, IsStarProjection (h k)) (x : E) (k : ℕ) :
    ‖complementProd h (k + 1) x‖ ^ 2 =
      ‖complementProd h k x‖ ^ 2 - ‖h k (complementProd h k x)‖ ^ 2 := by
  rw [complementProd_succ_apply, IsStarProjection.norm_sq_eq (hh k) (complementProd h k x)]
  ring

/-- For projections, `⟨y|∑ h_i|y⟩ = ∑ ‖h_i y‖²`. -/
theorem re_inner_sum_apply_eq (hh : ∀ k, IsStarProjection (h k)) (s : Finset ℕ) (y : E) :
    RCLike.re ⟪y, (∑ i ∈ s, h i) y⟫_𝕜 = ∑ i ∈ s, ‖h i y‖ ^ 2 := by
  rw [sum_apply, inner_sum, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ IsStarProjection.re_inner_apply_self (hh i) y

/-- The masses removed by the factors add up to `‖ψ‖² - ‖ψ_n‖²`. -/
theorem sum_norm_sq_apply_complementProd (hh : ∀ k, IsStarProjection (h k)) (x : E) (n : ℕ) :
    ∑ k ∈ Finset.range n, ‖h k (complementProd h k x)‖ ^ 2 =
      ‖x‖ ^ 2 - ‖complementProd h n x‖ ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, norm_sq_complementProd_succ hh]
    ring

open scoped Classical in
/-- The key step of the detectability lemma: `‖h_i ψ_n‖` is at most the sum of `‖h_k ψ_k‖` over
the factors `i < k < n` that do not commute with `h_i`. -/
theorem norm_apply_complementProd_le (hh : ∀ k, IsStarProjection (h k)) (x : E) {i n : ℕ}
    (hin : i < n) :
    ‖h i (complementProd h n x)‖ ≤
      ∑ k ∈ (Finset.range n).filter (fun k ↦ i < k ∧ ¬Commute (h i) (h k)),
        ‖h k (complementProd h k x)‖ := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp hin with hin | rfl
    · rw [Finset.range_add_one, Finset.filter_insert]
      by_cases hc : Commute (h i) (h n)
      · simp only [hc, not_true_eq_false, and_false, ↓reduceIte]
        have hQ : h i (complementProd h (n + 1) x) =
            (1 - h n) (h i (complementProd h n x)) := by
          rw [complementProd_succ]
          exact congr($(((Commute.one_right _).sub_right hc).eq) (complementProd h n x))
        rw [hQ]
        exact ((IsStarProjection.norm_apply_le (hh n).one_sub) _).trans (ih hin)
      · simp only [hin, hc, not_false_eq_true, and_self, ↓reduceIte]
        rw [Finset.sum_insert (by simp), complementProd_succ_apply, map_sub, add_comm]
        exact (norm_sub_le _ _).trans
          (add_le_add (ih hin) (IsStarProjection.norm_apply_le (hh i) _))
    · have h0 : h i (complementProd h (i + 1) x) = 0 := by
        rw [complementProd_succ_apply, map_sub, IsStarProjection.apply_apply_self (hh i),
          sub_self]
      rw [h0, norm_zero]
      exact Finset.sum_nonneg fun _ _ ↦ norm_nonneg _

open scoped Classical in
/-- Abstract double-counting and Cauchy–Schwarz core of the detectability lemma: if each
`0 ≤ v i ≤ ∑ k ∈ S i, u k` for subsets `S i ⊆ Finset.range m` whose row and column degrees are at
most `d`, then `∑_{i < m} v_i² ≤ d² ∑_{k < m} u_k²`. -/
lemma sum_sq_le_sq_mul_sum_sq_of_bound {m d : ℕ} {u v : ℕ → ℝ} {S : ℕ → Finset ℕ}
    (hv0 : ∀ i < m, 0 ≤ v i) (hv : ∀ i < m, v i ≤ ∑ k ∈ S i, u k)
    (hS_sub : ∀ i < m, S i ⊆ Finset.range m) (hS_card : ∀ i < m, (S i).card ≤ d)
    (hS_card' : ∀ k < m, ((Finset.range m).filter (fun i ↦ k ∈ S i)).card ≤ d) :
    ∑ i ∈ Finset.range m, v i ^ 2 ≤ (d : ℝ) ^ 2 * ∑ k ∈ Finset.range m, u k ^ 2 := by
  have hi : ∀ i ∈ Finset.range m, v i ^ 2 ≤ (d : ℝ) * ∑ k ∈ S i, u k ^ 2 := by
    intro i him
    have hi' := Finset.mem_range.mp him
    calc v i ^ 2 ≤ (∑ k ∈ S i, u k) ^ 2 := pow_le_pow_left₀ (hv0 i hi') (hv i hi') 2
      _ ≤ (S i).card * ∑ k ∈ S i, u k ^ 2 := sq_sum_le_card_mul_sum_sq
      _ ≤ (d : ℝ) * ∑ k ∈ S i, u k ^ 2 :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hS_card i hi')
            (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hswap : ∑ i ∈ Finset.range m, ∑ k ∈ S i, u k ^ 2 =
      ∑ k ∈ Finset.range m, ((Finset.range m).filter (fun i ↦ k ∈ S i)).card * u k ^ 2 := by
    have hSi : ∀ i ∈ Finset.range m, ∑ k ∈ S i, u k ^ 2 =
        ∑ k ∈ Finset.range m, if k ∈ S i then u k ^ 2 else 0 := fun i hi' ↦ by
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
        Finset.inter_eq_right.mpr (hS_sub i (Finset.mem_range.mp hi'))]
    rw [Finset.sum_congr rfl hSi, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  calc ∑ i ∈ Finset.range m, v i ^ 2
      ≤ ∑ i ∈ Finset.range m, (d : ℝ) * ∑ k ∈ S i, u k ^ 2 := Finset.sum_le_sum hi
    _ = (d : ℝ) * ∑ k ∈ Finset.range m,
          ((Finset.range m).filter (fun i ↦ k ∈ S i)).card * u k ^ 2 := by
        rw [← Finset.mul_sum, hswap]
    _ ≤ (d : ℝ) * ∑ k ∈ Finset.range m, (d : ℝ) * u k ^ 2 := by
        gcongr with k hk
        exact_mod_cast hS_card' k (Finset.mem_range.mp hk)
    _ = (d : ℝ) ^ 2 * ∑ k ∈ Finset.range m, u k ^ 2 := by
        rw [← Finset.mul_sum, ← mul_assoc, ← sq]

omit [CompleteSpace E] in
/-- Abstract one-step-to-`t`-step geometric contraction: if `D` preserves a predicate `Q` and
satisfies `((d + 1)² + γ) ‖D w‖² ≤ (d + 1)² ‖w‖²` on `Q` with `0 ≤ γ`, then
`‖(D ^ t) v‖ ≤ (√(1 + γ / (d + 1)²))⁻¹ ^ t * ‖v‖` for every `v` satisfying `Q`. -/
lemma norm_pow_le_of_one_step_gap {D : E →L[𝕜] E} {Q : E → Prop} {d : ℕ} {γ : ℝ}
    (hγ : 0 ≤ γ) (hQ : ∀ w, Q w → Q (D w))
    (hone_sq : ∀ w, Q w →
      (((d : ℝ) + 1) ^ 2 + γ) * ‖D w‖ ^ 2 ≤ ((d : ℝ) + 1) ^ 2 * ‖w‖ ^ 2)
    (t : ℕ) {v : E} (hv : Q v) :
    ‖(D ^ t) v‖ ≤ (√(1 + γ / ((d : ℝ) + 1) ^ 2))⁻¹ ^ t * ‖v‖ := by
  set θ := (√(1 + γ / ((d : ℝ) + 1) ^ 2))⁻¹ with hθ
  have hd1 : (0 : ℝ) < ((d : ℝ) + 1) ^ 2 := by positivity
  have hs : (0 : ℝ) < √(1 + γ / ((d : ℝ) + 1) ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hone : ∀ w : E, Q w → ‖D w‖ ≤ θ * ‖w‖ := fun w hw ↦ by
    have h2 : (√(1 + γ / ((d : ℝ) + 1) ^ 2) * ‖D w‖) ^ 2 ≤ ‖w‖ ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity),
        show (1 + γ / ((d : ℝ) + 1) ^ 2) * ‖D w‖ ^ 2 =
          ((((d : ℝ) + 1) ^ 2 + γ) * ‖D w‖ ^ 2) / ((d : ℝ) + 1) ^ 2 by field_simp,
        div_le_iff₀ hd1]
      linarith [hone_sq w hw]
    rw [hθ, inv_mul_eq_div, le_div_iff₀ hs, mul_comm]
    exact (pow_le_pow_iff_left₀ (by positivity) (norm_nonneg w) two_ne_zero).mp h2
  have hQt : ∀ n : ℕ, Q ((D ^ n) v) := fun n ↦ by
    induction n with
    | zero => simpa using hv
    | succ n ih => rw [pow_succ', mul_apply_eq_comp]; exact hQ _ ih
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ', mul_apply_eq_comp, pow_succ', mul_assoc]
    exact (hone _ (hQt t)).trans (mul_le_mul_of_nonneg_left ih (inv_nonneg.mpr hs.le))

open scoped Classical in
/-- **Detectability lemma** (arXiv:1602.08828v2, Lemma `lem:dl`). If each of the projections
`h_0, …, h_{m-1}` fails to commute with at most `g` of the others, and `φ = Q_{m-1} ⋯ Q_0 ψ`
with `Q_j = 1 - h_j`, then `⟨φ|H|φ⟩ ≤ g² (‖ψ‖² - ‖φ‖²)` for `H = ∑ h_j`. -/
theorem re_inner_sum_complementProd_le (hh : ∀ k, IsStarProjection (h k)) {m g : ℕ}
    (hg : ∀ i < m,
      ((Finset.range m).filter (fun j ↦ j ≠ i ∧ ¬Commute (h i) (h j))).card ≤ g)
    (x : E) :
    RCLike.re ⟪complementProd h m x, (∑ i ∈ Finset.range m, h i) (complementProd h m x)⟫_𝕜 ≤
      (g : ℝ) ^ 2 * (‖x‖ ^ 2 - ‖complementProd h m x‖ ^ 2) := by
  set φ := complementProd h m x
  set a : ℕ → ℝ := fun k ↦ ‖h k (complementProd h k x)‖
  set A : ℕ → Finset ℕ := fun i ↦
    (Finset.range m).filter (fun k ↦ i < k ∧ ¬Commute (h i) (h k))
  have hA : ∀ i < m, (A i).card ≤ g := fun i hi ↦
    (Finset.card_le_card fun k hk ↦ by
      obtain ⟨hk, hik, hc⟩ := Finset.mem_filter.mp hk
      exact Finset.mem_filter.mpr ⟨hk, hik.ne', hc⟩).trans (hg i hi)
  have hA' : ∀ k < m, ((Finset.range m).filter (fun i ↦ k ∈ A i)).card ≤ g := fun k hk ↦
    (Finset.card_le_card fun i hi ↦ by
      obtain ⟨hi, hki⟩ := Finset.mem_filter.mp hi
      obtain ⟨-, hik, hc⟩ := Finset.mem_filter.mp hki
      exact Finset.mem_filter.mpr ⟨hi, hik.ne, fun hc' ↦ hc hc'.symm⟩).trans (hg k hk)
  rw [re_inner_sum_apply_eq hh (Finset.range m) φ, ← sum_norm_sq_apply_complementProd hh x m]
  exact sum_sq_le_sq_mul_sum_sq_of_bound (fun _ _ ↦ norm_nonneg _)
    (fun i hi ↦ norm_apply_complementProd_le hh x hi)
    (fun _ _ ↦ Finset.filter_subset _ _) hA hA'

open scoped Classical in
/-- **Detectability lemma** in the form of arXiv:1602.08828v2, Lemma `lem:dl`: for a unit
vector `ψ`, `‖φ‖² ≤ 1 / (ε_φ / g² + 1)` with `ε_φ = ⟨φ|H|φ⟩ / ‖φ‖²`. -/
theorem norm_sq_complementProd_le (hh : ∀ k, IsStarProjection (h k)) {m g : ℕ}
    (hg : ∀ i < m,
      ((Finset.range m).filter (fun j ↦ j ≠ i ∧ ¬Commute (h i) (h j))).card ≤ g)
    {x : E} (hx : ‖x‖ = 1) :
    ‖complementProd h m x‖ ^ 2 ≤
      1 / (RCLike.re ⟪complementProd h m x,
          (∑ i ∈ Finset.range m, h i) (complementProd h m x)⟫_𝕜 /
            ‖complementProd h m x‖ ^ 2 / (g : ℝ) ^ 2 + 1) := by
  set φ := complementProd h m x
  set e := RCLike.re ⟪φ, (∑ i ∈ Finset.range m, h i) φ⟫_𝕜
  have hDL := re_inner_sum_complementProd_le hh hg x
  rw [hx, one_pow] at hDL
  have he : 0 ≤ e := by
    rw [show e = ∑ i ∈ Finset.range m, ‖h i φ‖ ^ 2 from re_inner_sum_apply_eq hh _ φ]
    exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hφ1 : ‖φ‖ ^ 2 ≤ 1 := by
    have := sum_norm_sq_apply_complementProd hh x m
    rw [hx, one_pow] at this
    have : 0 ≤ ∑ k ∈ Finset.range m, ‖h k (complementProd h k x)‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    linarith
  have hpos : 0 < e / ‖φ‖ ^ 2 / (g : ℝ) ^ 2 + 1 := by positivity
  rw [le_div_iff₀ hpos]
  rcases eq_or_lt_of_le (sq_nonneg ‖φ‖) with h0 | h0
  · rw [← h0, zero_mul]; exact zero_le_one
  rcases Nat.eq_zero_or_pos g with rfl | hg0
  · simpa using hφ1
  have hg2 : (0 : ℝ) < (g : ℝ) ^ 2 := by positivity
  calc ‖φ‖ ^ 2 * (e / ‖φ‖ ^ 2 / (g : ℝ) ^ 2 + 1) = e / (g : ℝ) ^ 2 + ‖φ‖ ^ 2 := by
        have hφ0 : ‖φ‖ ≠ 0 := fun h' ↦ by simp [h'] at h0
        field_simp
    _ ≤ (‖x‖ ^ 2 - ‖φ‖ ^ 2) + ‖φ‖ ^ 2 := by
        rw [hx, one_pow]
        gcongr
        rw [div_le_iff₀ hg2]
        linarith
    _ = 1 := by rw [hx, one_pow]; ring

omit [CompleteSpace E] in
/-- An operator commuting with `h_0, …, h_{k-1}` commutes with `Q_{k-1} ⋯ Q_0`. -/
theorem commute_complementProd {A : E →L[𝕜] E} {k : ℕ} (hA : ∀ j < k, Commute A (h j)) :
    Commute A (complementProd h k) := by
  induction k with
  | zero => exact Commute.one_right A
  | succ k ih =>
    exact ((Commute.one_right _).sub_right (hA k k.lt_succ_self)).mul_right
      (ih fun j hj ↦ hA j (hj.trans k.lt_succ_self))

/-- For pairwise commuting projections, the product `Q_{n-1} ⋯ Q_0` is a projection. -/
theorem isStarProjection_complementProd (hh : ∀ k, IsStarProjection (h k))
    (hc : ∀ i j, Commute (h i) (h j)) (n : ℕ) : IsStarProjection (complementProd h n) := by
  induction n with
  | zero => exact IsStarProjection.one _
  | succ n ih =>
    exact (hh n).one_sub.mul ih
      (commute_complementProd fun j _ ↦ (Commute.one_left _).sub_left (hc n j))

/-- **Union bound** for commuting projections: `‖ψ‖² - ‖Q_{n-1} ⋯ Q_0 ψ‖² ≤ ⟨ψ|H|ψ⟩` with
`H = ∑ h_k`. -/
theorem norm_sq_sub_norm_sq_complementProd_le (hh : ∀ k, IsStarProjection (h k))
    (hc : ∀ i j, Commute (h i) (h j)) (x : E) (n : ℕ) :
    ‖x‖ ^ 2 - ‖complementProd h n x‖ ^ 2 ≤
      RCLike.re ⟪x, (∑ k ∈ Finset.range n, h k) x⟫_𝕜 := by
  rw [← sum_norm_sq_apply_complementProd hh, re_inner_sum_apply_eq hh]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have hcomm : h k (complementProd h k x) = complementProd h k (h k x) := by
    exact congr($((commute_complementProd fun j _ ↦ hc k j).eq) x)
  rw [hcomm]
  exact pow_le_pow_left₀ (norm_nonneg _)
    ((IsStarProjection.norm_apply_le (isStarProjection_complementProd hh hc k)) _) 2

/-- Two projections with small complementary masses at a unit vector `x`: their product keeps
`‖P P' x‖² ≥ 1 - 3 (‖x - P x‖² + ‖x - P' x‖²)`. -/
theorem IsStarProjection.one_sub_three_mul_le_norm_sq_apply_apply {P P' : E →L[𝕜] E}
    (hP : IsStarProjection P) (hP' : IsStarProjection P') {x : E} (hx : ‖x‖ = 1) :
    1 - 3 * (‖x - P x‖ ^ 2 + ‖x - P' x‖ ^ 2) ≤ ‖P (P' x)‖ ^ 2 := by
  have hinner : ⟪x, P (P' x)⟫_𝕜 = ⟪x - (x - P x), x - (x - P' x)⟫_𝕜 := by
    rw [sub_sub_cancel, sub_sub_cancel, (IsStarProjection.inner_apply_left hP)]
  have hw : RCLike.re ⟪x, x - P' x⟫_𝕜 = ‖x - P' x‖ ^ 2 :=
    IsStarProjection.re_inner_apply_self hP'.one_sub x
  have hu : RCLike.re ⟪x - P x, x⟫_𝕜 = ‖x - P x‖ ^ 2 := by
    rw [← inner_conj_symm, RCLike.conj_re]
    exact (IsStarProjection.re_inner_apply_self hP.one_sub) x
  set u := x - P x
  set w := x - P' x
  clear_value u w
  have hx2 : RCLike.re ⟪x, x⟫_𝕜 = 1 := by
    rw [inner_self_eq_norm_sq, hx, one_pow]
  have huw : -(‖u‖ * ‖w‖) ≤ RCLike.re ⟪u, w⟫_𝕜 :=
    neg_le_of_abs_le ((RCLike.abs_re_le_norm _).trans (norm_inner_le_norm u w))
  have hre : 1 - ‖u‖ ^ 2 - ‖w‖ ^ 2 - ‖u‖ * ‖w‖ ≤ RCLike.re ⟪x, P (P' x)⟫_𝕜 := by
    rw [hinner, inner_sub_left, inner_sub_right, inner_sub_right, map_sub, map_sub, map_sub,
      hx2, hw, hu]
    linarith
  have hle : RCLike.re ⟪x, P (P' x)⟫_𝕜 ≤ ‖P (P' x)‖ := by
    refine (RCLike.re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
    rw [hx, one_mul]
  have hsq : ‖u‖ * ‖w‖ ≤ (‖u‖ ^ 2 + ‖w‖ ^ 2) / 2 := by
    nlinarith [sq_nonneg (‖u‖ - ‖w‖)]
  have h1 : 1 - 3 / 2 * (‖u‖ ^ 2 + ‖w‖ ^ 2) ≤ ‖P (P' x)‖ := by linarith
  nlinarith [norm_nonneg (P (P' x)), sq_nonneg (‖u‖ ^ 2 + ‖w‖ ^ 2), sq_nonneg ‖u‖,
    sq_nonneg ‖w‖]

/-- **Converse of the detectability lemma** (arXiv:1602.08828v2, Lemma `lem:dl-converse`, for
every unit vector and with the constant `3`). Let `h` and `h'` be two families of pairwise
commuting projections, such as the even and the odd terms of a nearest-neighbour chain, and let
`P` and `P'` be the products of the complements of their first `n` and `n'` terms. Then
`‖P P' ψ‖² ≥ 1 - 3 ⟨ψ|H|ψ⟩` with `H` the sum of these terms. -/
theorem one_sub_three_mul_le_norm_sq_complementProd_comp {h' : ℕ → E →L[𝕜] E}
    (hh : ∀ k, IsStarProjection (h k)) (hc : ∀ i j, Commute (h i) (h j))
    (hh' : ∀ k, IsStarProjection (h' k)) (hc' : ∀ i j, Commute (h' i) (h' j)) (n n' : ℕ)
    {x : E} (hx : ‖x‖ = 1) :
    1 - 3 * RCLike.re ⟪x, (∑ k ∈ Finset.range n, h k + ∑ k ∈ Finset.range n', h' k) x⟫_𝕜 ≤
      ‖complementProd h n (complementProd h' n' x)‖ ^ 2 := by
  have hP := isStarProjection_complementProd hh hc n
  have hP' := isStarProjection_complementProd hh' hc' n'
  have ha : ‖x - complementProd h n x‖ ^ 2 ≤ RCLike.re ⟪x, (∑ k ∈ Finset.range n, h k) x⟫_𝕜 := by
    have := IsStarProjection.norm_sq_eq hP x
    linarith [norm_sq_sub_norm_sq_complementProd_le hh hc x n]
  have hb : ‖x - complementProd h' n' x‖ ^ 2 ≤
      RCLike.re ⟪x, (∑ k ∈ Finset.range n', h' k) x⟫_𝕜 := by
    have := IsStarProjection.norm_sq_eq hP' x
    linarith [norm_sq_sub_norm_sq_complementProd_le hh' hc' x n']
  rw [add_apply, inner_add_right, map_add]
  linarith [IsStarProjection.one_sub_three_mul_le_norm_sq_apply_apply hP hP' hx]

end ContinuousLinearMap

section ComplementProdKernel

/-!
# Fixed vectors of a product of complementary projections

The fixed space of a finite product of orthogonal projections is the
intersection of their fixed spaces, even when they do not commute.
For the complementary product this is the common kernel of the original
projections. This is the kernel identity used in the frustration-free
truncation of ALVV, arXiv:1602.08828v2, `def:FF-tH` and `thm:FF-tH`,
lines 1467–1487 and 1543–1550.
-/

open scoped InnerProductSpace

namespace ContinuousLinearMap

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
  [InnerProductSpace 𝕜 E] [CompleteSpace E]

/-- A vector is fixed by the actual product of complementary projections
exactly when every original factor annihilates it. Commutativity is not
required. This is the common-kernel step for ALVV, arXiv:1602.08828v2,
`def:FF-tH` and `thm:FF-tH`, lines 1467–1487 and 1543–1550. -/
theorem complementProd_apply_eq_self_iff
    {h : ℕ → E →L[𝕜] E} (hh : ∀ k, IsStarProjection (h k)) (n : ℕ) (x : E) :
    complementProd h n x = x ↔ ∀ k < n, h k x = 0 := by
  constructor
  · intro hfix
    have hsum : ∑ k ∈ Finset.range n, ‖h k (complementProd h k x)‖ ^ 2 = 0 := by
      rw [sum_norm_sq_apply_complementProd hh, hfix, sub_self]
    have hzero (k : ℕ) (hk : k < n) : h k (complementProd h k x) = 0 := by
      have hz := (Finset.sum_eq_zero_iff_of_nonneg
        (fun j (_hj : j ∈ Finset.range n) ↦ sq_nonneg ‖h j (complementProd h j x)‖)).mp
          hsum k (Finset.mem_range.mpr hk)
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hz)
    have hprefix : ∀ k ≤ n, complementProd h k x = x := by
      intro k
      induction k with
      | zero => intro _; rfl
      | succ k ih =>
        intro hkn
        rw [complementProd_succ_apply, hzero k (Nat.lt_of_succ_le hkn), sub_zero,
          ih ((Nat.le_succ k).trans hkn)]
    intro k hk
    exact (congrArg (h k) (hprefix k hk.le)).symm.trans (hzero k hk)
  · intro hx
    have hprefix : ∀ k ≤ n, complementProd h k x = x := by
      intro k
      induction k with
      | zero => intro _; rfl
      | succ k ih =>
        intro hkn
        rw [complementProd_succ_apply, ih ((Nat.le_succ k).trans hkn),
          hx k (Nat.lt_of_succ_le hkn), sub_zero]
    exact hprefix n le_rfl

end ContinuousLinearMap

end ComplementProdKernel

section ComplementProdPartition

/-!
# Partitioning a commuting complementary product

A product of commuting complementary factors splits into the products
selected by a predicate and its complement. No projection hypothesis is
needed. This is the parity regrouping used in ALVV, arXiv:1602.08828v2,
`def:FF-tH` and `thm:FF-tH`, lines 1467–1487 and 1543–1550.
-/

namespace ContinuousLinearMap

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
  [InnerProductSpace 𝕜 E]

/-- A pairwise-commuting complementary product splits over a predicate
and its complement. The factors need not be projections. This is the
regrouping in ALVV, arXiv:1602.08828v2, `def:FF-tH` and `thm:FF-tH`,
lines 1467–1487 and 1543–1550. -/
theorem complementProd_partition
    {h : ℕ → E →L[𝕜] E} (hc : ∀ i j, Commute (h i) (h j))
    (s : ℕ → Prop) [DecidablePred s] (n : ℕ) :
    complementProd h n =
      complementProd (fun k ↦ if s k then h k else 0) n *
        complementProd (fun k ↦ if s k then 0 else h k) n := by
  induction n with
  | zero => simp only [complementProd_zero, one_mul]
  | succ n ih =>
    simp only [complementProd_succ, ih]
    by_cases hs : s n
    · simp only [ite_eq_left hs, sub_zero, one_mul, mul_assoc]
    · have hcP : Commute (h n)
          (complementProd (fun k ↦ if s k then h k else 0) n) :=
        commute_complementProd (fun j _ ↦ by
          split_ifs <;> first | exact hc n j | exact Commute.zero_right _)
      simpa only [ite_eq_right hs, sub_zero, one_mul, ← mul_assoc] using
        congrArg (fun A ↦ A * complementProd (fun k ↦ if s k then 0 else h k) n)
          ((Commute.one_left _).sub_left hcP).eq

end ContinuousLinearMap

end ComplementProdPartition

end DetectabilityLemma

section Residual

/-!
## A squared residual bound for an orthogonal projection

Pythagoras separates the component outside the projection range from the
projected input error. This estimate supports the regional frustration-free
truncation argument of ALVV, arXiv:1602.08828v2, `thm:FF-tH`, lines 1543–1550.
-/

namespace ContinuousLinearMap

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
  [InnerProductSpace 𝕜 E] [CompleteSpace E]

/-- An orthogonal projection separates its discarded component from a projected
input error. No condition on the second vector is required. This is used in
ALVV's regional converse estimate, arXiv:1602.08828v2, `thm:FF-tH`, lines 1543–1550. -/
theorem IsStarProjection.norm_sub_apply_sq_le {P : E →L[𝕜] E}
    (hP : IsStarProjection P) (x y : E) :
    ‖x - P y‖ ^ 2 ≤ ‖x - P x‖ ^ 2 + ‖x - y‖ ^ 2 := by
  have horth : ⟪x - P x, P (x - y)⟫_𝕜 = 0 := by
    rw [inner_sub_left, IsStarProjection.inner_apply_left hP,
      IsStarProjection.apply_apply_self hP, sub_self]
  have hv : x - P y = (x - P x) + P (x - y) := by
    simpa only [map_sub] using (sub_add_sub_cancel x (P x) (P y)).symm
  have hsplit : ‖x - P y‖ ^ 2 = ‖x - P x‖ ^ 2 + ‖P (x - y)‖ ^ 2 := by
    simpa only [hv, sq] using
      norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth
  exact hsplit.le.trans (add_le_add le_rfl
    (pow_le_pow_left₀ (norm_nonneg _) (IsStarProjection.norm_apply_le hP (x - y)) 2))

end ContinuousLinearMap

end Residual
