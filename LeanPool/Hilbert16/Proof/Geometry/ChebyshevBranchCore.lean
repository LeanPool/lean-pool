/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Geometry.ChebyshevData
public import LeanPool.Hilbert16.Paper.ChebyshevLevels
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Algebra.Polynomial
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Original monotone branches of the Chebyshev host

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.1 line 170 and
§2.3 lines 219–220. DAG node `G04B_ChebyshevBranchCore`.
-/

@[expose] public section

namespace Hilbert16

/-- The cosine partition, alternating endpoint values, monotonicity, images and regular
fibers on the original branches. Source: §2.1 line 170 and §2.3 lines 219–220.

Proof: The angles increase from zero to pi, so cosine orders the partition. The identity
`q(cos θ)=(1+cos(2sθ))/8` gives alternating endpoint values. On the kth angle interval,
shift by k*pi to obtain `(1+(-1)^k*cos φ)/8` with φ in [0,pi]. Strict decrease of cosine,
and reversal of order when passing from angle to abscissa, give the asserted monotonicity.
Continuity then gives both exact images; strict monotonicity gives unique preimages.
The existing regular-level theorem supplies derivative nonvanishing.
-/
theorem chebyshev_branch_core (s : ℕ) (hs : 2 ≤ s) :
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
          ∀ x ∈ Set.Ioo (t (k + 1)) (t k), q x = u → deriv q x ≠ 0) := by
  let q : ℝ → ℝ := ChebyshevData.q s
  let t : ℕ → ℝ := fun i ↦ Real.cos ((i : ℝ) * Real.pi / (2 * (s : ℝ)))
  change t 0 = 1 ∧ _
  have hspos : (0 : ℝ) < s := by exact_mod_cast (show 0 < s by omega)
  have hden : (0 : ℝ) < 2 * s := by positivity
  have hne : (2 * (s : ℝ)) ≠ 0 := ne_of_gt hden
  let θ : ℕ → ℝ := fun i ↦ (i : ℝ) * Real.pi / (2 * (s : ℝ))
  have hang (i : ℕ) (hi : i ≤ 2 * s) : θ i ∈ Set.Icc 0 Real.pi := by
    constructor
    · dsimp [θ]; positivity
    · dsimp [θ]
      apply (div_le_iff₀ hden).2
      have hi' : (i : ℝ) ≤ 2 * s := by exact_mod_cast hi
      nlinarith [Real.pi_pos]
  have ht0 : t 0 = 1 := by simp [t]
  have htend : t (2 * s) = -1 := by
    dsimp [t]
    have h : ((2 * s : ℕ) : ℝ) * Real.pi / (2 * (s : ℝ)) = Real.pi := by
      push_cast
      field_simp
    rw [h, Real.cos_pi]
  have hanti : StrictAntiOn t (Set.Icc 0 (2 * s)) := by
    intro i hi j hj hij
    apply Real.strictAntiOn_cos (hang i hi.2) (hang j hj.2)
    dsimp [θ]
    exact div_lt_div_of_pos_right
      (mul_lt_mul_of_pos_right (by exact_mod_cast hij) Real.pi_pos) hden
  have hqcos (a : ℝ) : q (Real.cos a) = (1 + Real.cos ((2 * (s : ℝ)) * a)) / 8 := by
    dsimp [q, ChebyshevData.q, ChebyshevData.f, ChebyshevData.T]
    rw [Polynomial.Chebyshev.T_real_cos]
    push_cast
    rw [show (2 * (s : ℝ)) * a = 2 * ((s : ℝ) * a) by ring, Real.cos_two_mul]
    ring
  have hval (i : ℕ) : q (t i) = (1 + (-1 : ℝ) ^ i) / 8 := by
    rw [show t i = Real.cos (θ i) from rfl, hqcos]
    have h : (2 * (s : ℝ)) * θ i = (i : ℝ) * Real.pi := by
      dsimp [θ]
      field_simp
    rw [h, Real.cos_nat_mul_pi]
  have hvals (i : ℕ) : (Even i → q (t i) = 1 / 4) ∧ (Odd i → q (t i) = 0) := by
    constructor
    · intro hi; rw [hval, hi.neg_one_pow]; norm_num
    · intro hi; rw [hval, hi.neg_one_pow]; norm_num
  refine ⟨ht0, htend, hanti, fun i _ ↦ hvals i, ?_⟩
  intro k hk
  have hk' : k ≤ 2 * s := by omega
  have hk1 : k + 1 ≤ 2 * s := by omega
  have hθ : θ k ≤ θ (k + 1) := by
    dsimp [θ]
    apply div_le_div_of_nonneg_right _ hden.le
    apply mul_le_mul_of_nonneg_right _ Real.pi_pos.le
    exact_mod_cast (show k ≤ k + 1 by omega)
  have hcosim : Real.cos '' Set.Icc (θ k) (θ (k + 1)) =
      Set.Icc (t (k + 1)) (t k) :=
    Real.continuous_cos.continuousOn.image_Icc_of_antitoneOn hθ
      (Real.antitoneOn_cos.mono (Set.Icc_subset_Icc (hang k hk').1 (hang (k+1) hk1).2))
  have hphase (a : ℝ) :
      q (Real.cos a) = (1 + (-1 : ℝ)^k * Real.cos (2*s*a - k*Real.pi)) / 8 := by
    rw [hqcos]
    have h := Real.cos_add_nat_mul_pi (2 * (s : ℝ) * a - k * Real.pi) k
    rw [sub_add_cancel] at h
    rw [h]
  have hphmem (a : ℝ) (ha : a ∈ Set.Icc (θ k) (θ (k + 1))) :
      2 * (s : ℝ) * a - k * Real.pi ∈ Set.Icc 0 Real.pi := by
    have hl := (div_le_iff₀ hden).mp ha.1
    have hu := (le_div_iff₀ hden).mp ha.2
    push_cast at hu
    constructor <;> nlinarith
  have hcompare (x : ℝ) (hx : x ∈ Set.Icc (t (k+1)) (t k))
      (y : ℝ) (hy : y ∈ Set.Icc (t (k+1)) (t k)) (hxy : x < y) :
      (Even k → q x < q y) ∧ (Odd k → q y < q x) := by
    rw [← hcosim] at hx hy
    obtain ⟨a, ha, rfl⟩ := hx
    obtain ⟨b, hb, rfl⟩ := hy
    have ha' : a ∈ Set.Icc 0 Real.pi :=
      ⟨(hang k hk').1.trans ha.1, ha.2.trans (hang (k+1) hk1).2⟩
    have hb' : b ∈ Set.Icc 0 Real.pi :=
      ⟨(hang k hk').1.trans hb.1, hb.2.trans (hang (k+1) hk1).2⟩
    have hba : b < a := by
      by_contra! hab
      exact (not_le_of_gt hxy) (Real.antitoneOn_cos ha' hb' hab)
    have hc := Real.strictAntiOn_cos (hphmem b hb) (hphmem a ha)
      (show 2*(s:ℝ)*b - k*Real.pi < 2*s*a - k*Real.pi by nlinarith)
    rw [hphase, hphase]
    constructor
    · intro he; rw [he.neg_one_pow]; linarith
    · intro ho; rw [ho.neg_one_pow]; linarith
  have hmono : Even k → StrictMonoOn q (Set.Icc (t (k+1)) (t k)) :=
    fun he x hx y hy hxy ↦ (hcompare x hx y hy hxy).1 he
  have hantiq : Odd k → StrictAntiOn q (Set.Icc (t (k+1)) (t k)) :=
    fun ho x hx y hy hxy ↦ (hcompare x hx y hy hxy).2 ho
  have hc : Continuous q := by
    exact ((ChebyshevData.T s).continuous.div_const 2).pow 2
  have htk : t (k+1) ≤ t k :=
    (hanti ⟨Nat.zero_le _, hk'⟩ ⟨Nat.zero_le _, hk1⟩ (by omega)).le
  have himages : q '' Set.Icc (t (k+1)) (t k) = Set.Icc 0 (1/4) ∧
      q '' Set.Ioo (t (k+1)) (t k) = Set.Ioo 0 (1/4) := by
    rcases Nat.even_or_odd k with he | ho
    · have hv0 := (hvals (k+1)).2 (by obtain ⟨j, hj⟩ := he; exact ⟨j, by omega⟩)
      have hv1 := (hvals k).1 he
      constructor
      · simpa only [hv0, hv1] using
          hc.continuousOn.image_Icc_of_monotoneOn htk (hmono he).monotoneOn
      · simpa only [hv0, hv1] using
          hc.continuousOn.image_Ioo_of_strictMonoOn htk (hmono he)
    · have hv0 := (hvals k).2 ho
      have hv1 := (hvals (k+1)).1 (by obtain ⟨j, hj⟩ := ho; exact ⟨j + 1, by omega⟩)
      constructor
      · simpa only [hv0, hv1] using
          hc.continuousOn.image_Icc_of_antitoneOn htk (hantiq ho).antitoneOn
      · simpa only [hv0, hv1] using
          hc.continuousOn.image_Ioo_of_strictAntiOn htk (hantiq ho)
  refine ⟨hmono, hantiq, himages.1, himages.2, ?_⟩
  intro u hu
  have hinj : Set.InjOn q (Set.Ioo (t (k+1)) (t k)) := by
    rcases Nat.even_or_odd k with he | ho
    · exact (hmono he).injOn.mono Set.Ioo_subset_Icc_self
    · exact (hantiq ho).injOn.mono Set.Ioo_subset_Icc_self
  constructor
  · obtain ⟨x, hx, hxu⟩ := himages.2 ▸ hu
    exact ⟨x, ⟨hx, hxu⟩, fun y hy ↦ hinj hy.1 hx (hy.2.trans hxu.symm)⟩
  · intro x _ hxu
    exact ((chebyshev_levels s (by omega)).2.2.1 u hu.1 hu.2).2.2 x hxu |>.2.1

end Hilbert16
