/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Order.Monotone.Union
public import LeanPool.Hilbert16.Proof.Geometry.ChebyshevBranchCore
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
public import LeanPool.Hilbert16.Proof.Geometry.ChebyshevData
public import LeanPool.Hilbert16.Paper.ChebyshevLevels
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Order.LocalExtr

/-!
# Monotone branches of the source Chebyshev square

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.1, line 170,
and §2.3, lines 219–220. DAG node: `G04B_ChebyshevBranches`.

The theorem uses the existing `ChebyshevData.q` without changing its normalization.
Its local names `t` and `r` are explicit partition points, with indices in `0, …, 2*s`;
branches have indices in `0, …, 2*s-1`. Increasing the index moves left in the real line.
The extended partition is needed to count the two outer roof pieces as single branches.
All conclusions are unconditional apart from the source hypothesis `2 ≤ s`.
-/

@[expose] public section

namespace Hilbert16

private theorem turning_points_of_branches (s : ℕ) (t : ℕ → ℝ) (q : ℝ → ℝ)
    (htstep : ∀ i < 2 * s, t (i + 1) < t i)
    (hbranch : ∀ k < 2 * s,
      (Even k → StrictMonoOn q (Set.Icc (t (k + 1)) (t k))) ∧
      (Odd k → StrictAntiOn q (Set.Icc (t (k + 1)) (t k)))) :
    ∀ i : ℕ, 0 < i → i < 2 * s →
      (Odd i → ∀ x ∈ Set.Ioo (t (i + 1)) (t (i - 1)), x ≠ t i → q (t i) < q x) ∧
      (Even i → ∀ x ∈ Set.Ioo (t (i + 1)) (t (i - 1)), x ≠ t i → q x < q (t i)) := by
  intro i hi hip
  have hpred : i - 1 + 1 = i := by omega
  have hprev := hbranch (i-1) (by omega)
  simp only [hpred] at hprev
  have hl := htstep i hip
  have hr : t i < t (i-1) := by simpa only [hpred] using htstep (i-1) (by omega)
  constructor
  · intro ho x hx hne
    have he : Even (i-1) := by obtain ⟨j, hj⟩ := ho; exact ⟨j, by omega⟩
    rcases lt_or_gt_of_ne hne with hxi | hix
    · exact (hbranch i hip).2 ho ⟨hx.1.le, hxi.le⟩ ⟨hl.le, le_rfl⟩ hxi
    · exact hprev.1 he ⟨le_rfl, hr.le⟩ ⟨hix.le, hx.2.le⟩ hix
  · intro he x hx hne
    have ho : Odd (i-1) := by obtain ⟨j, hj⟩ := he; exact ⟨j-1, by omega⟩
    rcases lt_or_gt_of_ne hne with hxi | hix
    · exact (hbranch i hip).1 he ⟨hx.1.le, hxi.le⟩ ⟨hl.le, le_rfl⟩ hxi
    · exact hprev.2 ho ⟨le_rfl, hr.le⟩ ⟨hix.le, hx.2.le⟩ hix

private theorem extrema_and_cardinalities (s : ℕ) (b : ℝ) (t : ℕ → ℝ) (q : ℝ → ℝ)
    (hb : 1 < b) (horder' : StrictAntiOn t (Set.Icc 0 (2 * s)))
    (htstep : ∀ i < 2 * s, t (i + 1) < t i)
    (hinside : ∀ i, 0 < i → i < 2 * s → t i ∈ Set.Ioo (-1) 1)
    (hglobal : ∀ x, IsLocalExtr q x → ∃ i : ℕ, 0 < i ∧ i < 2 * s ∧ x = t i)
    (hturn : ∀ i : ℕ, 0 < i → i < 2 * s →
      (Odd i → ∀ x ∈ Set.Ioo (t (i + 1)) (t (i - 1)), x ≠ t i → q (t i) < q x) ∧
      (Even i → ∀ x ∈ Set.Ioo (t (i + 1)) (t (i - 1)), x ≠ t i → q x < q (t i))) :
    (∀ x ∈ Set.Ioo (-b) b,
      (IsLocalMin q x ↔ ∃ i : ℕ, 0 < i ∧ i < 2 * s ∧ Odd i ∧ x = t i) ∧
      (IsLocalMax q x ↔ ∃ i : ℕ, 0 < i ∧ i < 2 * s ∧ Even i ∧ x = t i)) ∧
    {x : ℝ | x ∈ Set.Ioo (-b) b ∧ IsLocalMin q x}.Finite ∧
    {x : ℝ | x ∈ Set.Ioo (-b) b ∧ IsLocalMin q x}.ncard = s ∧
    {x : ℝ | x ∈ Set.Ioo (-b) b ∧ IsLocalMax q x}.Finite ∧
    {x : ℝ | x ∈ Set.Ioo (-b) b ∧ IsLocalMax q x}.ncard = s - 1 := by
  have hlocal (i : ℕ) (hi : 0 < i) (hn : i < 2*s) :
      (Odd i → IsLocalMin q (t i)) ∧ (Even i → IsLocalMax q (t i)) := by
    have hr : t i < t (i-1) := by
      simpa only [show i-1+1=i by omega] using htstep (i-1) (by omega)
    constructor
    · intro ho
      change ∀ᶠ x in nhds (t i), q (t i) ≤ q x
      filter_upwards [Ioo_mem_nhds (htstep i hn) hr] with x hx
      by_cases heq : x=t i
      · rw [heq]
      · exact ((hturn i hi hn).1 ho x hx heq).le
    · intro he
      change ∀ᶠ x in nhds (t i), q x ≤ q (t i)
      filter_upwards [Ioo_mem_nhds (htstep i hn) hr] with x hx
      by_cases heq : x=t i
      · rw [heq]
      · exact ((hturn i hi hn).2 he x hx heq).le
  have hnear (i : ℕ) (hi : 0 < i) (hn : i < 2*s) (P : ℝ → Prop)
      (hP : ∀ᶠ x in nhds (t i), P x) : ∃ x ∈ Set.Ioo (t i) (t (i-1)), P x := by
    have hr : t i < t (i-1) := by
      simpa only [show i-1+1=i by omega] using htstep (i-1) (by omega)
    obtain ⟨ε, hε, hP'⟩ := Metric.eventually_nhds_iff.mp hP
    let d := min ε (t (i-1) - t i) / 2
    have hd : 0 < d := by dsimp [d]; positivity
    have hdε : d < ε := by dsimp [d]; linarith [min_le_left ε (t (i-1)-t i)]
    have hdgap : d < t (i-1)-t i := by
      dsimp [d]; linarith [min_le_right ε (t (i-1)-t i)]
    refine ⟨t i + d, ⟨by linarith, by linarith⟩, hP' ?_⟩
    rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hd]
    exact hdε
  have hclass (x : ℝ) :
      (IsLocalMin q x ↔ ∃ i : ℕ, 0 < i ∧ i < 2*s ∧ Odd i ∧ x=t i) ∧
      (IsLocalMax q x ↔ ∃ i : ℕ, 0 < i ∧ i < 2*s ∧ Even i ∧ x=t i) := by
    constructor
    · constructor
      · intro hx
        obtain ⟨i, hi, hn, rfl⟩ := hglobal x hx.isExtrFilter
        refine ⟨i, hi, hn, ?_, rfl⟩
        rcases Nat.even_or_odd i with he | ho
        · obtain ⟨y, hy, hle⟩ := hnear i hi hn (fun y ↦ q (t i) ≤ q y) hx
          have hlt := (hturn i hi hn).2 he y
            ⟨(htstep i hn).trans hy.1, hy.2⟩ (ne_of_gt hy.1)
          exact False.elim (not_lt_of_ge hle hlt)
        · exact ho
      · rintro ⟨i, hi, hn, ho, rfl⟩
        exact (hlocal i hi hn).1 ho
    · constructor
      · intro hx
        obtain ⟨i, hi, hn, rfl⟩ := hglobal x hx.isExtrFilter
        refine ⟨i, hi, hn, ?_, rfl⟩
        rcases Nat.even_or_odd i with he | ho
        · exact he
        · obtain ⟨y, hy, hle⟩ := hnear i hi hn (fun y ↦ q y ≤ q (t i)) hx
          have hlt := (hturn i hi hn).1 ho y
            ⟨(htstep i hn).trans hy.1, hy.2⟩ (ne_of_gt hy.1)
          exact False.elim (not_lt_of_ge hle hlt)
      · rintro ⟨i, hi, hn, he, rfl⟩
        exact (hlocal i hi hn).2 he
  refine ⟨fun x _ ↦ hclass x, ?_⟩
  let fmin : Fin s → ℝ := fun j ↦ t (2 * j.val + 1)
  let fmax : Fin (s-1) → ℝ := fun j ↦ t (2 * (j.val + 1))
  have hfmin : Function.Injective fmin := by
    intro i j hij
    have hi := i.isLt
    have hj := j.isLt
    have h := horder'.injOn (x₁ := 2*i.val+1) (x₂ := 2*j.val+1)
      ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ hij
    exact Fin.ext (by omega)
  have hfmax : Function.Injective fmax := by
    intro i j hij
    have hi := i.isLt
    have hj := j.isLt
    have h := horder'.injOn (x₁ := 2*(i.val+1)) (x₂ := 2*(j.val+1))
      ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ hij
    exact Fin.ext (by omega)
  have hminset : {x : ℝ | x ∈ Set.Ioo (-b) b ∧ IsLocalMin q x} = Set.range fmin := by
    ext x
    constructor
    · intro hx
      obtain ⟨i, hi, hn, ⟨j, hj⟩, hxi⟩ := (hclass x).1.mp hx.2
      refine ⟨⟨j, by omega⟩, ?_⟩
      dsimp [fmin]
      rw [show 2*j+1=i by omega]
      exact hxi.symm
    · rintro ⟨j, rfl⟩
      have hj := j.isLt
      have hxin := hinside (2*j.val+1) (by omega) (by omega)
      refine ⟨⟨by dsimp [fmin]; linarith [hxin.1], by dsimp [fmin]; linarith [hxin.2]⟩, ?_⟩
      apply (hclass _).1.mpr
      exact ⟨2*j.val+1, by omega, by omega, ⟨j.val, by omega⟩, rfl⟩
  have hmaxset : {x : ℝ | x ∈ Set.Ioo (-b) b ∧ IsLocalMax q x} = Set.range fmax := by
    ext x
    constructor
    · intro hx
      obtain ⟨i, hi, hn, ⟨j, hj⟩, hxi⟩ := (hclass x).2.mp hx.2
      refine ⟨⟨j-1, by omega⟩, ?_⟩
      dsimp [fmax]
      rw [show 2*(j-1+1)=i by omega]
      exact hxi.symm
    · rintro ⟨j, rfl⟩
      have hj := j.isLt
      have hxin := hinside (2*(j.val+1)) (by omega) (by omega)
      refine ⟨⟨by dsimp [fmax]; linarith [hxin.1], by dsimp [fmax]; linarith [hxin.2]⟩, ?_⟩
      apply (hclass _).2.mpr
      exact ⟨2*(j.val+1), by omega, by omega, ⟨j.val+1, by omega⟩, rfl⟩
  rw [hminset, hmaxset]
  exact ⟨Set.finite_range fmin, by simpa using Set.ncard_range_of_injective hfmin,
    Set.finite_range fmax, by simpa using Set.ncard_range_of_injective hfmax⟩

private theorem extended_branch_monotonicity
    (s : ℕ) (hs : 2 ≤ s) (b : ℝ) (t r : ℕ → ℝ) (q : ℝ → ℝ)
    (ht0 : t 0 = 1) (htend : t (2 * s) = -1)
    (hr0 : r 0 = b) (hrend : r (2 * s) = -b)
    (hri : ∀ i, 0 < i → i < 2 * s → r i = t i)
    (htbound : ∀ i, -1 ≤ t i ∧ t i ≤ 1)
    (heven : Function.Even q) (hext : StrictMonoOn q (Set.Ici 1))
    (hbranch : ∀ k < 2 * s,
      (Even k → StrictMonoOn q (Set.Icc (t (k + 1)) (t k))) ∧
      (Odd k → StrictAntiOn q (Set.Icc (t (k + 1)) (t k))))
    (k : ℕ) (hk : k < 2 * s) :
    (Even k → StrictMonoOn q (Set.Icc (r (k + 1)) (r k))) ∧
    (Odd k → StrictAntiOn q (Set.Icc (r (k + 1)) (r k))) := by
  have hleft : StrictAntiOn q (Set.Iic (-1)) := by
    intro x hx y hy hxy
    change x ≤ -1 at hx
    change y ≤ -1 at hy
    rw [← heven x, ← heven y]
    exact hext (by change 1 ≤ -y; linarith) (by change 1 ≤ -x; linarith)
      (neg_lt_neg hxy)
  by_cases hk0 : k = 0
  · subst k
    have hc : StrictMonoOn q (Set.Icc (t 1) 1) := by
      have h := (hbranch 0 (by omega)).1 (by exact ⟨0, rfl⟩)
      change StrictMonoOn q (Set.Icc (t 1) (t 0)) at h
      rwa [ht0] at h
    have ht1 : t 1 ≤ 1 := (htbound 1).2
    have hu := hc.union hext (show IsGreatest (Set.Icc (t 1) 1) 1 from
      ⟨⟨ht1, le_rfl⟩, fun _ hx ↦ hx.2⟩) isLeast_Ici
    rw [show r (0+1) = t 1 by exact hri 1 (by omega) (by omega), hr0]
    constructor
    · intro _; apply hu.mono
      intro x hx
      rcases le_total x 1 with hx1 | h1x
      · exact Or.inl ⟨hx.1, hx1⟩
      · exact Or.inr h1x
    · intro ho; obtain ⟨j,hj⟩ := ho; omega
  · by_cases hkn : k+1 = 2*s
    · have ho : Odd k := ⟨s-1, by omega⟩
      have hc := (hbranch k hk).2 ho
      change StrictAntiOn q (Set.Icc (t (k+1)) (t k)) at hc
      rw [hkn, htend] at hc
      have hu := hleft.union hc isGreatest_Iic
        (show IsLeast (Set.Icc (-1) (t k)) (-1) from
          ⟨⟨le_rfl, (htbound k).1⟩, fun _ hx ↦ hx.1⟩)
      rw [hkn, hrend, hri k (by omega) hk]
      constructor
      · intro he; exact False.elim (Nat.not_even_iff_odd.mpr ho he)
      · intro _; apply hu.mono
        intro x hx
        rcases le_total x (-1) with hx1 | h1x
        · exact Or.inl hx1
        · exact Or.inr ⟨h1x, hx.2⟩
    · rw [hri k (by omega) hk, hri (k+1) (by omega) (by omega)]
      exact ⟨(hbranch k hk).1, (hbranch k hk).2⟩

/-- The complete branch decomposition of the source square `q = (T_s/2)^2`.

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.1, line 170,
and the branch/sample classification in §2.3, lines 219–220.
DAG node: `G04B_ChebyshevBranches`.

Proof (expansion of the source oscillation argument):

1. Put `θ_i = i*pi/(2*s)`. Since `s ≥ 2`, these angles strictly increase from
   zero to pi. `Real.strictAntiOn_cos` gives `t_0 = 1`, `t_(2s) = -1` and
   strict decrease of `t` on the index interval. In particular the interior
   partition points are distinct and belong to `(-1,1)`.

2. `Polynomial.Chebyshev.T_real_cos` and the double-angle identity give
   `q(cos θ) = cos(s*θ)^2/4 = (1 + cos(2*s*θ))/8`. At `θ_i` this is
   `(1 + (-1)^i)/8`, which is `1/4` for even indices and zero for odd indices.
   The existing definitions make `q` a polynomial function, hence continuous.

3. On `θ ∈ [θ_k,θ_(k+1)]`, write `φ = 2*s*θ-k*pi ∈ [0,pi]`. The shift
   identity gives `q(cos θ) = (1 + (-1)^k*cos φ)/8`. Thus this expression
   strictly decreases with θ for even k and strictly increases for odd k.
   Cosine is strictly decreasing on the angle interval. Its continuity and
   the intermediate value theorem (applied to minus cosine if necessary)
   make its image exactly `[t_(k+1),t_k]`. Reversing the parameter order
   gives strict increase of q in x for even k and strict decrease for odd k.

4. The two endpoint values are zero and `1/4`. Continuity and the intermediate
   value theorem applied to q or minus q give the closed image `[0,1/4]`.
   Strict monotonicity gives uniqueness and excludes endpoint values at every
   interior point. Conversely a value strictly between the endpoint values
   has an interior preimage, giving the open image and its unique fibers.
   `chebyshev_levels` gives nonvanishing of the ordinary derivative at all
   these points. Its local square is definitionally `ChebyshevData.q s`.

5. Fix `b > 1`. The same level theorem gives evenness, `q(1) = 1/4` and strict
   increase on `[1,infinity)`, hence `q(-b) = q(b) > 1/4`. Glue this increase
   on `[1,b]` to the increase on `[t_1,1]`: for points on opposite sides of 1,
   compare both values with `q(1)`, with at least one strict inequality.
   Evenness and `t_(2s-1) = -t_1` give strict decrease on `[-b,t_(2s-1)]`.
   The other branches are unchanged. The new partition r still decreases
   strictly, its two outer branch images are `[0,q(b)]`, and all other images
   remain `[0,1/4]`. Every original branch is contained in the corresponding
   extended branch. Its unique preimage of a value in `(0,1/4)` is therefore
   the unique extended-branch preimage too, and retains its nonzero derivative.

6. At an odd interior index i, strict monotonicity on the adjacent branches
   makes `q(t_i)` strictly smaller than every other value between `t_(i+1)`
   and `t_(i-1)`. At an even interior index it is strictly larger. These open
   intervals are neighborhoods of `t_i`, proving strict local extrema with
   the asserted values. Every other point of `(-b,b)` lies in an open extended
   branch, where strict monotonicity and points arbitrarily close on both
   sides exclude any local minimum or maximum. This applies to ±1 as well.
   Thus the displayed local-minimum and local-maximum equivalences are exact.
   The odd indices are `2*j+1` for `0 ≤ j < s`; the even interior indices are
   `2*(j+1)` for `0 ≤ j < s-1`. Injectivity of t gives finite sets of extrema
   with cardinalities s and s-1, respectively.

Edge cases: for `s = 2`, `q(x) = (x^2-1/2)^2` has two strict minima and one
internal strict maximum. The outer branches include ±1 without turning there.
Derivative nonvanishing is asserted only for `0 < u < 1/4`; the zero and
quarter levels contain critical points and are deliberately excluded. The
extended endpoint hypothesis is strict (`1 < b`), so ±1 are interior points.
Natural subtraction in `i-1` is used only under `0 < i`.
-/
theorem chebyshev_branches (s : ℕ) (hs : 2 ≤ s) :
    let q : ℝ → ℝ := ChebyshevData.q s
    let t : ℕ → ℝ := fun i ↦ Real.cos ((i : ℝ) * Real.pi / (2 * (s : ℝ)))
    t 0 = 1 ∧ t (2 * s) = -1 ∧
      StrictAntiOn t (Set.Icc 0 (2 * s)) ∧
      (∀ i : ℕ, i ≤ 2 * s →
        (Even i → q (t i) = 1 / 4) ∧ (Odd i → q (t i) = 0)) ∧
      (∀ k : ℕ, k < 2 * s →
        (Even k → StrictMonoOn q (Set.Icc (t (k + 1)) (t k))) ∧
        (Odd k → StrictAntiOn q (Set.Icc (t (k + 1)) (t k))) ∧
        q '' Set.Icc (t (k + 1)) (t k) = Set.Icc 0 (1 / 4) ∧
        q '' Set.Ioo (t (k + 1)) (t k) = Set.Ioo 0 (1 / 4) ∧
        ∀ u ∈ Set.Ioo (0 : ℝ) (1 / 4),
          (∃! x : ℝ, x ∈ Set.Ioo (t (k + 1)) (t k) ∧ q x = u) ∧
          ∀ x ∈ Set.Ioo (t (k + 1)) (t k), q x = u → deriv q x ≠ 0) ∧
      (∀ i : ℕ, 0 < i → i < 2 * s →
        (Odd i → ∀ x ∈ Set.Ioo (t (i + 1)) (t (i - 1)),
          x ≠ t i → q (t i) < q x) ∧
        (Even i → ∀ x ∈ Set.Ioo (t (i + 1)) (t (i - 1)),
          x ≠ t i → q x < q (t i))) ∧
      ¬ IsLocalExtr q 1 ∧ ¬ IsLocalExtr q (-1) ∧
      ∀ b : ℝ, 1 < b →
        let r : ℕ → ℝ := fun i ↦ if i = 0 then b else if i = 2 * s then -b else t i
        q (-b) = q b ∧ 1 / 4 < q b ∧
          StrictAntiOn r (Set.Icc 0 (2 * s)) ∧
          (∀ k : ℕ, k < 2 * s →
            (Even k → StrictMonoOn q (Set.Icc (r (k + 1)) (r k))) ∧
            (Odd k → StrictAntiOn q (Set.Icc (r (k + 1)) (r k))) ∧
            q '' Set.Icc (r (k + 1)) (r k) =
              Set.Icc 0 (if k = 0 ∨ k + 1 = 2 * s then q b else 1 / 4) ∧
            ∀ u ∈ Set.Ioo (0 : ℝ) (1 / 4),
              (∃! x : ℝ, x ∈ Set.Icc (r (k + 1)) (r k) ∧ q x = u) ∧
              ∀ x ∈ Set.Icc (r (k + 1)) (r k), q x = u →
                x ∈ Set.Ioo (t (k + 1)) (t k) ∧ deriv q x ≠ 0) ∧
          (∀ x ∈ Set.Ioo (-b) b,
            (IsLocalMin q x ↔ ∃ i : ℕ, 0 < i ∧ i < 2 * s ∧ Odd i ∧ x = t i) ∧
            (IsLocalMax q x ↔ ∃ i : ℕ, 0 < i ∧ i < 2 * s ∧ Even i ∧ x = t i)) ∧
          {x : ℝ | x ∈ Set.Ioo (-b) b ∧ IsLocalMin q x}.Finite ∧
          {x : ℝ | x ∈ Set.Ioo (-b) b ∧ IsLocalMin q x}.ncard = s ∧
          {x : ℝ | x ∈ Set.Ioo (-b) b ∧ IsLocalMax q x}.Finite ∧
          {x : ℝ | x ∈ Set.Ioo (-b) b ∧ IsLocalMax q x}.ncard = s - 1 := by
  let q : ℝ → ℝ := ChebyshevData.q s
  let t : ℕ → ℝ := fun i ↦ Real.cos ((i : ℝ) * Real.pi / (2 * (s : ℝ)))
  change t 0 = 1 ∧ _
  obtain ⟨ht0, htend, horder, hval, hbranch⟩ := chebyshev_branch_core s hs
  change t 0 = 1 at ht0
  change t (2*s) = -1 at htend
  have horder' : StrictAntiOn t (Set.Icc 0 (2*s)) := horder
  have htstep (i : ℕ) (hi : i < 2*s) : t (i+1) < t i :=
    horder' ⟨Nat.zero_le _, by omega⟩ ⟨Nat.zero_le _, by omega⟩ (by omega)
  have hturn := turning_points_of_branches s t q htstep
    (fun k hk ↦ ⟨(hbranch k hk).1, (hbranch k hk).2.1⟩)
  have hT : (Polynomial.Chebyshev.T ℝ ((2*s : ℕ) : ℤ)).eval =
      fun x ↦ 8 * q x - 1 := by
    funext x
    have h := congrArg (fun P : Polynomial ℝ ↦ P.eval x)
      (Polynomial.Chebyshev.T_mul_T ℝ (s : ℤ) (s : ℤ))
    simp only [Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_add,
      sub_self, Polynomial.Chebyshev.T_zero, Polynomial.eval_one] at h
    have hi : ((2*s : ℕ) : ℤ) = (s : ℤ) + s := by omega
    rw [hi]
    dsimp [q, ChebyshevData.q, ChebyshevData.f, ChebyshevData.T]
    nlinarith [h]
  have hglobal (x : ℝ) (hx : IsLocalExtr q x) :
      ∃ i : ℕ, 0 < i ∧ i < 2*s ∧ x = t i := by
    have hm : Monotone (fun z : ℝ ↦ 8*z-1) := by intro a b hab; linarith
    have hx' := hx.comp_mono hm
    change IsLocalExtr (fun z ↦ 8*q z-1) x at hx'
    rw [← hT] at hx'
    obtain ⟨i, hi, heq⟩ := (Polynomial.Chebyshev.isLocalExtr_T_real_iff
      (show 2 ≤ 2*s by omega) x).mp hx'
    refine ⟨i, (Finset.mem_Ioo.mp hi).1, (Finset.mem_Ioo.mp hi).2, ?_⟩
    simpa only [t, Nat.cast_mul, Nat.cast_ofNat] using heq
  have hinside (i : ℕ) (hi : 0 < i) (hin : i < 2*s) : t i ∈ Set.Ioo (-1) 1 := by
    constructor
    · have h := horder' ⟨by omega, hin.le⟩ ⟨by omega, le_rfl⟩ hin
      simpa only [htend] using h
    · have h := horder' ⟨le_rfl, by omega⟩ ⟨by omega, hin.le⟩ hi
      simpa only [ht0] using h
  have hnotpos : ¬ IsLocalExtr q 1 := by
    intro h
    obtain ⟨i, hi, hin, hx⟩ := hglobal 1 h
    have := (hinside i hi hin).2
    linarith
  have hnotneg : ¬ IsLocalExtr q (-1) := by
    intro h
    obtain ⟨i, hi, hin, hx⟩ := hglobal (-1) h
    have := (hinside i hi hin).1
    linarith
  refine ⟨ht0, htend, horder, hval, hbranch, hturn, hnotpos, hnotneg, ?_⟩
  intro b hb
  let r : ℕ → ℝ := fun i ↦ if i = 0 then b else if i = 2*s then -b else t i
  change q (-b) = q b ∧ _
  have hlev := chebyshev_levels s (by omega)
  have heven : Function.Even q := hlev.1
  have hext : StrictMonoOn q (Set.Ici 1) := hlev.2.2.2.1
  have hqb : 1/4 < q b := by
    have h := hext (show 1 ∈ Set.Ici (1:ℝ) from Set.self_mem_Ici) hb.le hb
    have hq1 : q 1 = 1/4 := hlev.2.2.2.2.1
    linarith
  have hr0 : r 0 = b := by simp [r]
  have hrend : r (2*s) = -b := by simp [r, show 2*s ≠ 0 by omega]
  have hri (i : ℕ) (hi : 0 < i) (hin : i < 2*s) : r i = t i := by
    simp [r, show i ≠ 0 by omega, show i ≠ 2*s by omega]
  have htbound (i : ℕ) : -1 ≤ t i ∧ t i ≤ 1 :=
    ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩
  have hrorder : StrictAntiOn r (Set.Icc 0 (2*s)) := by
    intro i hi j hj hij
    have hin := hi.2
    have hjn := hj.2
    by_cases hi0 : i = 0
    · subst i
      rw [hr0]
      by_cases hjn : j = 2*s
      · subst j; rw [hrend]; linarith
      · rw [hri j (by omega) (by omega)]
        exact (htbound j).2.trans_lt hb
    · by_cases hjn : j = 2*s
      · subst j
        rw [hrend, hri i (by omega) hij]
        linarith [(htbound i).1]
      · rw [hri i (by omega) (by omega), hri j (by omega) (by omega)]
        exact horder' hi hj hij
  have hrbranch := extended_branch_monotonicity s hs b t r q ht0 htend hr0 hrend hri
    htbound heven hext (fun k hk ↦ ⟨(hbranch k hk).1, (hbranch k hk).2.1⟩)
  refine ⟨heven b, hqb, hrorder, ?_, ?_⟩
  · intro k hk
    have hrlo : r (k+1) ≤ t (k+1) := by
      by_cases hn : k+1=2*s
      · rw [hn, hrend, htend]; linarith
      · rw [hri (k+1) (by omega) (by omega)]
    have hrhi : t k ≤ r k := by
      by_cases hz : k=0
      · subst k; rw [hr0, ht0]; exact hb.le
      · rw [hri k (by omega) hk]
    have hsub : Set.Icc (t (k+1)) (t k) ⊆ Set.Icc (r (k+1)) (r k) :=
      Set.Icc_subset_Icc hrlo hrhi
    have hqend (i : ℕ) (hi : i ≤ 2*s) :
        (Odd i → q (r i) = 0) ∧
        (Even i → q (r i) = if i=0 ∨ i=2*s then q b else 1/4) := by
      constructor
      · intro ho
        have hn : i < 2*s := by
          have hnot : Odd (2*s) → False := fun h ↦ Nat.not_even_iff_odd.mpr h ⟨s, by omega⟩
          by_contra! hi'; have : i=2*s := by omega
          subst i; exact False.elim (hnot ho)
        have hz : 0 < i := by obtain ⟨j,hj⟩ := ho; omega
        rw [hri i hz hn]; exact (hval i hi).2 ho
      · intro he
        by_cases hz : i=0
        · subst i; simp [hr0]
        · by_cases hn : i=2*s
          · subst i; simp only [hrend, heven b, or_true, ite_true]
          · rw [hri i (by omega) (by omega), ite_eq_right (by simp [hz,hn])]
            exact (hval i hi).1 he
    have hc : Continuous q := ((ChebyshevData.T s).continuous.div_const 2).pow 2
    have hle : r (k+1) ≤ r k :=
      (hrorder ⟨by omega, hk.le⟩ ⟨by omega, by omega⟩ (by omega)).le
    have him : q '' Set.Icc (r (k+1)) (r k) =
        Set.Icc 0 (if k=0 ∨ k+1=2*s then q b else 1/4) := by
      rcases Nat.even_or_odd k with he | ho
      · have ho1 : Odd (k+1) := by obtain ⟨j,hj⟩ := he; exact ⟨j, by omega⟩
        have hn : k+1 ≠ 2*s := by
          intro h; have ho2 : Odd (2*s) := h ▸ ho1
          exact Nat.not_even_iff_odd.mpr ho2 ⟨s, by omega⟩
        rw [hc.continuousOn.image_Icc_of_monotoneOn hle ((hrbranch k hk).1 he).monotoneOn]
        rw [(hqend (k+1) (by omega)).1 ho1, (hqend k hk.le).2 he]
        simp [show k ≠ 2*s by omega, hn]
      · have he1 : Even (k+1) := by obtain ⟨j,hj⟩ := ho; exact ⟨j+1, by omega⟩
        have hz : k ≠ 0 := by obtain ⟨j,hj⟩ := ho; omega
        rw [hc.continuousOn.image_Icc_of_antitoneOn hle ((hrbranch k hk).2 ho).antitoneOn]
        rw [(hqend k hk.le).1 ho, (hqend (k+1) (by omega)).2 he1]
        simp [hz]
    refine ⟨(hrbranch k hk).1, (hrbranch k hk).2, him, ?_⟩
    intro u hu
    obtain ⟨hex, hder⟩ := (hbranch k hk).2.2.2.2 u hu
    obtain ⟨x, hx, _⟩ := hex
    have hx' : x ∈ Set.Icc (r (k+1)) (r k) := hsub (Set.Ioo_subset_Icc_self hx.1)
    have hinj : Set.InjOn q (Set.Icc (r (k+1)) (r k)) := by
      rcases Nat.even_or_odd k with he | ho
      · exact ((hrbranch k hk).1 he).injOn
      · exact ((hrbranch k hk).2 ho).injOn
    constructor
    · exact ⟨x, ⟨hx', hx.2⟩, fun y hy ↦ hinj hy.1 hx' (hy.2.trans hx.2.symm)⟩
    · intro y hy hyu
      have heq : y=x := hinj hy hx' (hyu.trans hx.2.symm)
      subst y
      exact ⟨hx.1, hder x hx.1 hx.2⟩
  · exact extrema_and_cardinalities s b t q hb horder' htstep hinside hglobal hturn

end Hilbert16
