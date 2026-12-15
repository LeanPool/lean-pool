/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Simple interior fibers of the first-kind Chebyshev polynomial

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.1,
normalization at line 170 and `lem:geom` (3), line 188.
DAG node: `G01L_InteriorSimpleFibers`.

The source uses the two levels `a = ±2 * sqrt (1 - c_j^2)`, each strictly
between -1 and 1. The theorem below enumerates the full real fiber at any such
level, including zero. Each local function is given by an explicit formula;
the only postponed proof is the named theorem. Its natural-language proof
follows the source cosine argument, with the degree bound excluding extra roots.
-/

@[expose] public section

namespace Hilbert16

/-- Every level strictly between -1 and 1 has exactly `s` simple real preimages
under the first-kind Chebyshev polynomial of positive degree `s`, given by the
displayed inverse-cosine enumeration.

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.1,
normalization line 170 and `lem:geom` (3), line 188; `coord/PROOF_ROUTE.md`,
Section 2, item 1. DAG node: `G01L_InteriorSimpleFibers`.

Proof, expanding the source cosine argument:

1. For `k : Fin s`, put `epsilon_k = (-1)^k`. This is either 1 or -1, so
   `-1 < epsilon_k*a < 1` and `epsilon_k^2 = 1`. The Mathlib identities
   `Real.arccos_pos`, `Real.arccos_lt_pi`, and `Real.cos_arccos` give
   `0 < alpha_k < pi` and `cos alpha_k = epsilon_k*a`. Since `s >= 1`, division
   by the positive real number `s` gives
   `k*pi/s < theta_k < (k+1)*pi/s`. Using `0 <= k` and `k+1 <= s`, this implies
   `0 < theta_k < pi`.

2. The identity `Polynomial.Chebyshev.T_real_cos` gives
   `P.eval (root k) = cos (s*theta_k)`. Canceling the nonzero denominator `s`
   gives `s*theta_k = k*pi + alpha_k`. By `Real.cos_add_nat_mul_pi`, this has
   cosine `epsilon_k * cos alpha_k = epsilon_k^2*a = a`. Thus every enumerated
   point belongs to the fiber.

3. The strict decrease `Real.strictAntiOn_cos` on `[0,pi]`, together with
   `cos 0 = 1` and `cos pi = -1`, puts every `root k` in `(-1,1)`. If `k < l`,
   then `k+1 <= l`, and the bounds from step 1 give
   `theta_k < (k+1)*pi/s <= l*pi/s < theta_l`. Hence `root l < root k`.
   Trichotomy now gives injectivity of `root`. Its finset image `E` therefore
   has cardinality `s`, by `Finset.card_image` and the cardinality of `Fin s`.

4. By `Polynomial.Chebyshev.degree_T`, `P.degree = s > 0`. Set `R = P - C a`.
   This polynomial is nonzero: otherwise `P = C a` would have degree at most
   zero. Evaluation of `R` vanishes exactly when `P.eval x = a`, and
   `Polynomial.mem_roots` identifies these zeros with membership in `R.roots`.
   The theorem `Polynomial.card_roots_sub_C` bounds that multiset's cardinality
   by `s`. If a fiber point `y` were outside `E`, the finset `insert y E` would
   have `s+1` elements, each a root of `R`. Its nodup underlying multiset is a
   submultiset of `R.roots`, by `Finset.val_le_iff_val_subset`. Comparing
   cardinalities would give `s+1 <= s`, a contradiction. The full real fiber
   is therefore exactly `Set.range root`, with no roots outside the interval.

5. Evaluate `Polynomial.Chebyshev.T_derivative_eq_U` at `cos t` to obtain
   `P.derivative.eval (cos t) = s * (U (s-1)).eval (cos t)`. Multiply by `sin t`
   and apply `Polynomial.Chebyshev.U_real_cos` at integer index `(s : Int)-1`.
   After cast normalization this yields
   `P.derivative.eval (cos t) * sin t = s * sin (s*t)` for every real `t`.
   No division by `sin t` is needed, and `s=1` uses `U_0`.

6. At `t = theta_k`, step 2 gives `cos (s*t) = a`. The identity
   `Real.sin_sq_add_cos_sq` gives
   `sin (s*t)^2 = 1-a^2 = (1-a)*(1+a) > 0`. Thus `sin (s*t)` is nonzero.
   Since `s` is also nonzero, the right side of the identity in step 5 is
   nonzero. Its left side cannot then have a zero derivative factor. Thus
   `P.derivative.eval (root k)` is nonzero for every `k`.

7. Step 4 and `Set.finite_range` prove finiteness of the entire fiber.
   Its natural cardinality is `s`, by step 3 and
   `Set.ncard_range_of_injective`. The same range equality transfers the
   interval and derivative conclusions to every fiber member. Finally
   `Polynomial.deriv` identifies `deriv (fun z => P.eval z) y` with
   `P.derivative.eval y`, giving the ordinary-derivative formulation too.

Edge cases: `s=1` gives `P=X` and the single root `a`; `a=0` is allowed and
gives the simple zeros of `T_s`. The assertion requires `s>=1` because `T_0`
is constant. The levels `a=1` and `a=-1` are excluded because interior extrema
can then have zero derivative. Finiteness is asserted separately from `ncard`.
-/
theorem chebyshev_interior_simple_fibers (s : ℕ) (hs : 1 ≤ s)
    (a : ℝ) (ha_lower : -1 < a) (ha_upper : a < 1) :
    let P : Polynomial ℝ := Polynomial.Chebyshev.T ℝ (s : ℤ)
    let α : Fin s → ℝ := fun k ↦ Real.arccos ((-1 : ℝ) ^ k.val * a)
    let θ : Fin s → ℝ := fun k ↦ ((k.val : ℝ) * Real.pi + α k) / (s : ℝ)
    let root : Fin s → ℝ := fun k ↦ Real.cos (θ k)
    {y : ℝ | P.eval y = a}.Finite ∧
      {y : ℝ | P.eval y = a}.ncard = s ∧
      (∀ y : ℝ, P.eval y = a →
        y ∈ Set.Ioo (-1 : ℝ) 1 ∧
          P.derivative.eval y ≠ 0 ∧ deriv (fun z : ℝ ↦ P.eval z) y ≠ 0) ∧
      Function.Injective root ∧
      Set.range root = {y : ℝ | P.eval y = a} := by
  classical
  dsimp only
  let P : Polynomial ℝ := Polynomial.Chebyshev.T ℝ (s : ℤ)
  let α : Fin s → ℝ := fun k ↦ Real.arccos ((-1 : ℝ) ^ k.val * a)
  let θ : Fin s → ℝ := fun k ↦ ((k.val : ℝ) * Real.pi + α k) / (s : ℝ)
  let root : Fin s → ℝ := fun k ↦ Real.cos (θ k)
  change {y : ℝ | P.eval y = a}.Finite ∧ _
  have hs0 : 0 < s := by omega
  have hsR : 0 < (s : ℝ) := by exact_mod_cast hs0
  have hsign (k : Fin s) : (-1 : ℝ) ^ k.val = 1 ∨ (-1 : ℝ) ^ k.val = -1 :=
    neg_one_pow_eq_or ℝ k.val
  have hlevel (k : Fin s) : -1 < (-1 : ℝ) ^ k.val * a ∧
      (-1 : ℝ) ^ k.val * a < 1 := by
    rcases hsign k with h | h <;> rw [h] <;> constructor <;> nlinarith
  have halpha (k : Fin s) : 0 < α k ∧ α k < Real.pi := by
    exact ⟨Real.arccos_pos.mpr (hlevel k).2, Real.arccos_lt_pi.mpr (hlevel k).1⟩
  have hcosalpha (k : Fin s) : Real.cos (α k) = (-1 : ℝ) ^ k.val * a :=
    Real.cos_arccos (hlevel k).1.le (hlevel k).2.le
  have hscale (k : Fin s) : (s : ℝ) * θ k = (k.val : ℝ) * Real.pi + α k := by
    dsimp [θ]
    field_simp
  have hangle (k : Fin s) : θ k ∈ Set.Ioo (0 : ℝ) Real.pi := by
    have hk : (k.val : ℝ) + 1 ≤ (s : ℝ) := by
      exact_mod_cast (Nat.succ_le_iff.mpr k.isLt)
    have hk0 : 0 ≤ (k.val : ℝ) := by positivity
    have hα := halpha k
    constructor
    · dsimp [θ]
      apply div_pos _ hsR
      nlinarith [Real.pi_pos]
    · apply (div_lt_iff₀ hsR).mpr
      nlinarith [Real.pi_pos]
  have hθmono : StrictMono θ := by
    intro k l hkl
    have hklR : (k.val : ℝ) + 1 ≤ (l.val : ℝ) := by
      exact_mod_cast (show k.val + 1 ≤ l.val from hkl)
    have hk := halpha k
    have hl := halpha l
    have hmul : (k.val : ℝ) * Real.pi + Real.pi ≤ (l.val : ℝ) * Real.pi := by
      nlinarith [Real.pi_pos]
    nlinarith [hscale k, hscale l]
  have hrootanti : StrictAnti root := by
    intro k l hkl
    exact Real.strictAntiOn_cos ⟨(hangle k).1.le, (hangle k).2.le⟩
      ⟨(hangle l).1.le, (hangle l).2.le⟩ (hθmono hkl)
  have hinj : Function.Injective root := hrootanti.injective
  have hinside (k : Fin s) : root k ∈ Set.Ioo (-1 : ℝ) 1 := by
    constructor
    · have h := Real.strictAntiOn_cos
        ⟨(hangle k).1.le, (hangle k).2.le⟩
        ⟨Real.pi_pos.le, le_rfl⟩ (hangle k).2
      simpa [root] using h
    · have h := Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
        ⟨(hangle k).1.le, (hangle k).2.le⟩ (hangle k).1
      simpa [root] using h
  have hcos (k : Fin s) : Real.cos ((s : ℝ) * θ k) = a := by
    rw [hscale k, add_comm, Real.cos_add_nat_mul_pi, hcosalpha k]
    rcases hsign k with h | h <;> simp [h]
  have hval (k : Fin s) : P.eval (root k) = a := by
    simpa only [P, root, Polynomial.Chebyshev.T_real_cos, Int.cast_natCast]
      using hcos k
  have hdeg : P.degree = (s : WithBot ℕ) := by
    simp [P, Polynomial.Chebyshev.degree_T]
  have hdegpos : 0 < P.degree := by
    rw [hdeg]
    exact_mod_cast hs0
  let R : Polynomial ℝ := P - Polynomial.C a
  have hR : R ≠ 0 := by
    intro h
    have heq : P = Polynomial.C a := sub_eq_zero.mp h
    have hle : P.degree ≤ 0 := heq ▸ Polynomial.degree_C_le
    exact (not_le_of_gt hdegpos) hle
  have hmem (x : ℝ) : x ∈ R.roots.toFinset ↔ P.eval x = a := by
    simp [Multiset.mem_toFinset, Polynomial.mem_roots hR, Polynomial.IsRoot,
      R, Polynomial.eval_sub, Polynomial.eval_C, sub_eq_zero]
  let E : Finset ℝ := Finset.univ.image root
  have hEcard : E.card = s := by
    simp [E, Finset.card_image_of_injective _ hinj]
  have hsubset : E ⊆ R.roots.toFinset := by
    intro x hx
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hx
    exact (hmem _).mpr (hval k)
  have hcardroots : R.roots.card ≤ s := by
    have h := Polynomial.card_roots_sub_C (a := a) hdegpos
    rw [hdeg] at h
    exact_mod_cast h
  have hEeq : E = R.roots.toFinset :=
    Finset.eq_of_subset_of_card_le hsubset
      (by rw [hEcard]; exact (Multiset.toFinset_card_le _).trans hcardroots)
  have hrange : Set.range root = {y : ℝ | P.eval y = a} := by
    ext y
    have hE : y ∈ E ↔ y ∈ Set.range root := by simp [E]
    rw [← hE, hEeq, hmem]
    rfl
  have hderid (t : ℝ) : P.derivative.eval (Real.cos t) * Real.sin t =
      (s : ℝ) * Real.sin ((s : ℝ) * t) := by
    simp only [P, Polynomial.Chebyshev.T_derivative_eq_U, Polynomial.eval_mul,
      Int.cast_natCast]
    rw [mul_assoc, Polynomial.Chebyshev.U_real_cos]
    norm_num
  have hderroot (k : Fin s) : P.derivative.eval (root k) ≠ 0 := by
    have htrig := Real.sin_sq_add_cos_sq ((s : ℝ) * θ k)
    rw [hcos k] at htrig
    have hasq : a ^ 2 < 1 := by nlinarith
    have hsin : Real.sin ((s : ℝ) * θ k) ≠ 0 := by
      intro hzero
      rw [hzero] at htrig
      nlinarith
    have hprod : (s : ℝ) * Real.sin ((s : ℝ) * θ k) ≠ 0 :=
      mul_ne_zero (ne_of_gt hsR) hsin
    intro hzero
    apply hprod
    rw [← hderid]
    change P.derivative.eval (root k) * Real.sin (θ k) = 0
    rw [hzero, zero_mul]
  refine ⟨?_, ?_, ?_, hinj, hrange⟩
  · rw [← hrange]
    exact Set.finite_range root
  · rw [← hrange, Set.ncard_range_of_injective hinj]
    simp
  · intro y hy
    obtain ⟨k, rfl⟩ : y ∈ Set.range root := by rw [hrange]; exact hy
    refine ⟨hinside k, hderroot k, ?_⟩
    simpa only [Polynomial.deriv] using hderroot k

end Hilbert16
