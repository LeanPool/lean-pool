/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.KrasikovHermiteMaximumLocation
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.HermiteWeightedMaximizer
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.FosterKrasikovQuadraticForm
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.KrasikovCriticalCubic
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.KrasikovOscillatoryUpperEstimate

/-! # Hermite actual maximum location -/

@[expose] public section

open Polynomial
namespace PathLaws

/-- At a positive-height critical point, Krasikov's equation (4) is strictly
positive for every real parameter. This uses `physicists_hermite_polynomial_roots`
and `krasikov_critical_laguerre_identity`. -/
theorem physicistsHermite_critical_cubic_pos (k : ℕ) (hk : 6 ≤ k) (ω : ℝ)
    (hpos : 0 < physicistsHermite k ω ^ 2 * Real.exp (-ω ^ 2))
    (hcrit : deriv (physicistsHermite k) ω = ω * physicistsHermite k ω) :
    ∀ q : ℝ, 0 < 2 * q * ω ^ 3 - (2 * k + 2 + q ^ 2) * ω ^ 2 -
      2 * q * (2 * k - 1) * ω + 2 * k * (2 * k + q ^ 2) := by
  classical
  let p : ℝ[X] := C ((Real.sqrt 2) ^ k) *
    (((hermite k).map (algebraMap ℤ ℝ)).comp (C (Real.sqrt 2) * X))
  have hs : Real.sqrt 2 ≠ 0 := by positivity
  obtain ⟨heval, hroots⟩ := physicists_hermite_polynomial_roots k
  change (∀ t : ℝ, p.eval t = physicistsHermite k t) at heval
  change p.roots = _ at hroots
  -- The normalized polynomial has all k simple real roots.
  have hdegree : p.natDegree = k := by
    dsimp [p]
    rw [natDegree_C_mul (pow_ne_zero _ hs), natDegree_comp, natDegree_C_mul_X _ hs,
      (hermite_monic k).natDegree_map, natDegree_hermite, mul_one]
  have hsplit : p.Splits := by
    rw [splits_iff_card_roots, hroots, hdegree]
    exact (physicists_hermite_real_roots_simple k).2.1
  have hnodup : p.roots.Nodup := hroots ▸ (physicists_hermite_real_roots_simple k).1
  have hp0 : p ≠ 0 := by
    intro h
    rw [h, natDegree_zero] at hdegree
    omega
  have hfun : physicistsHermite k = p.eval := (funext heval).symm
  have hderiv (r : ℝ[X]) : deriv r.eval = r.derivative.eval :=
    funext fun t => (r.hasDerivAt t).deriv
  have hpω : p.eval ω ≠ 0 := by
    rw [heval]
    intro h
    simp [h] at hpos
  intro q
  -- For nonzero q, this is q times Krasikov’s transform. At zero it is the negated derivative.
  let g := C q * p - p.derivative
  have hgsp : g.Splits := krasikov_interlacing_splits p hsplit hnodup q
  have hgdeg : 0 < g.natDegree := by
    by_cases hq : q = 0
    · simp only [g, hq, C_0, zero_mul, zero_sub, natDegree_neg, natDegree_derivative,
        hdegree]
      omega
    · have hmul : (C q * p).natDegree = p.natDegree := natDegree_C_mul hq
      have hlt : p.derivative.natDegree < (C q * p).natDegree := by
        rw [hmul]
        apply natDegree_derivative_lt
        rw [hdegree]
        omega
      rw [show g = C q * p - p.derivative from rfl,
        natDegree_sub_eq_left_of_natDegree_lt hlt, hmul, hdegree]
      omega
  have hg0 : g ≠ 0 := by
    intro h
    rw [h, natDegree_zero] at hgdeg
    omega
  have hgroot : ∃ a, g.IsRoot a := by
    have hc := hgsp.natDegree_eq_card_roots
    have : 0 < g.roots.card := by omega
    obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero (Multiset.card_pos.mp this)
    exact ⟨a, (mem_roots hg0).mp ha⟩
  obtain ⟨a, ha⟩ := hgroot
  have hproot : ∃ b, p.IsRoot b := by
    have hc := hsplit.natDegree_eq_card_roots
    have hcard : 0 < p.roots.card := by omega
    obtain ⟨b, hb⟩ := Multiset.exists_mem_of_ne_zero (Multiset.card_pos.mp hcard)
    exact ⟨b, (mem_roots hp0).mp hb⟩
  obtain ⟨b, hb⟩ := hproot
  have hnonzero : g.eval ω ≠ 0 ∨ g.derivative.eval ω ≠ 0 := by
    by_cases h : g.eval ω = 0
    · right
      exact krasikov_interlacing_root_derivative_ne_zero p hsplit hp0 b hb hnodup q ω h
    · exact Or.inl h
  -- The strict Laguerre inequality for g becomes the cubic times p(ω)².
  have hlag := laguerre_inequality_strict_of_simple_at g hgsp hg0 a ω ha hnonzero
  have hc : p.derivative.eval ω = ω * p.eval ω := by
    simpa only [hfun, hderiv] using hcrit
  have ho : p.derivative.derivative.eval ω =
      2 * ω * p.derivative.eval ω - 2 * k * p.eval ω := by
    simpa only [hfun, hderiv] using (physicistsHermite_ode k ω).deriv
  have ht : p.derivative.derivative.derivative.eval ω =
      2 * p.derivative.eval ω + 2 * ω * p.derivative.derivative.eval ω -
        2 * k * p.derivative.eval ω := by
    -- Specialize the third-derivative identity and rewrite with the ODE to obtain the
    -- differentiated form.
    have h := (physicistsHermite_third k ω).deriv
    simp only [hfun, hderiv] at h
    rw [h, ho]
    ring
  have hid := krasikov_critical_laguerre_identity k ω q (p.eval ω)
    (p.derivative.eval ω) (p.derivative.derivative.eval ω)
    (p.derivative.derivative.derivative.eval ω) hc ho ht
  simp only [g, derivative_sub, derivative_mul, derivative_C, zero_mul, zero_add,
    eval_sub, eval_mul, eval_C] at hlag
  rw [hid] at hlag
  exact (mul_pos_iff_of_pos_right (sq_pos_of_ne_zero hpω)).mp hlag

/-- Krasikov, Lemmas 4–5: an actual nonnegative maximizing point has
`2k - ω²` strictly above the lower endpoint, itself greater than two.
Uses `physicistsHermite_weighted_exists_maximizer` and `krasikov_critical_lt_rpow`. -/
theorem physicistsHermite_maximum_location (k : ℕ) (hk : 6 ≤ k) :
    let m := ((k : ℝ) + Real.sqrt ((k : ℝ) ^ 2 + 1 / 27)) ^ (1 / 6 : ℝ)
    ∃ ω : ℝ, 0 ≤ ω ∧
      0 < physicistsHermite k ω ^ 2 * Real.exp (-ω ^ 2) ∧
      (∀ x : ℝ, physicistsHermite k x ^ 2 * Real.exp (-x ^ 2) ≤
        physicistsHermite k ω ^ 2 * Real.exp (-ω ^ 2)) ∧
      deriv (physicistsHermite k) ω = ω * physicistsHermite k ω ∧
      ω < (m ^ 4 - 1 / 3) ^ (3 / 2 : ℝ) * m ^ (-3 : ℝ) ∧
      m ^ 2 - 1 / (3 * m ^ 2) < 2 * k - ω ^ 2 ∧
      2 < m ^ 2 - 1 / (3 * m ^ 2) ∧ 2 * k - ω ^ 2 ≤ 2 * k := by
  dsimp only
  let m := ((k : ℝ) + Real.sqrt ((k : ℝ) ^ 2 + 1 / 27)) ^ (1 / 6 : ℝ)
  have hkR : (6 : ℝ) ≤ k := by exact_mod_cast hk
  have hmpos : 0 < m := by
    dsimp [m]
    apply Real.rpow_pos_of_pos
    positivity
  -- The sixth-root parameter exceeds three halves when k ≥ 6.
  let c := (2 * (k : ℝ)) ^ (1 / 3 : ℝ)
  have hc0 : 0 ≤ c := Real.rpow_nonneg (by positivity) _
  have hc3 : c ^ 3 = 2 * k := by
    dsimp [c]
    convert Real.rpow_inv_natCast_pow (show 0 ≤ 2 * (k : ℝ) by positivity)
      (show (3 : ℕ) ≠ 0 by norm_num) using 1; norm_num
  have hcgt : (9 : ℝ) / 4 < c := by
    by_contra! h
    have hpow : c ^ 3 ≤ ((9 : ℝ) / 4) ^ 3 :=
      pow_le_pow_left₀ hc0 h 3
    nlinarith
  have hcm : c < m ^ 2 := krasikov_cube_root_lt_parameter_sq (by positivity)
  have hm : (3 : ℝ) / 2 < m := by nlinarith
  have hkm : (k : ℝ) = (27 * m ^ 12 - 1) / (54 * m ^ 6) :=
    krasikov_sixth_power_relation (by positivity)
  -- Apply the cubic criterion at the actual global maximum.
  obtain ⟨ω, hω, hpos, hmax, hcrit⟩ := physicistsHermite_weighted_exists_maximizer k
  have hU := physicistsHermite_critical_cubic_pos k hk ω hpos hcrit
  have hloc := krasikov_critical_lt_rpow k m ω hkR hm hkm hω hU
  -- Convert the radical location bound to the complementary-square endpoint.
  let s := Real.sqrt (9 * m ^ 4 - 3)
  let r := (3 * m ^ 4 - 1) * s / (9 * m ^ 3)
  have hm4 : 0 < m ^ 4 - 1 / 3 := by nlinarith [sq_nonneg (m ^ 2 - 2)]
  have hs : s ^ 2 = 9 * m ^ 4 - 3 := Real.sq_sqrt (by linarith)
  have hrad : s = 3 * Real.sqrt (m ^ 4 - 1 / 3) := by
    dsimp [s]
    have h9 : Real.sqrt (9 : ℝ) = 3 := by
      rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [show 9 * m ^ 4 - 3 = 9 * (m ^ 4 - 1 / 3) by ring, Real.sqrt_mul (by norm_num), h9]
  have hpower : (m ^ 4 - 1 / 3) ^ (3 / 2 : ℝ) =
      (m ^ 4 - 1 / 3) * Real.sqrt (m ^ 4 - 1 / 3) := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hm4,
      Real.rpow_one, Real.sqrt_eq_rpow]
  have hr : r = (m ^ 4 - 1 / 3) ^ (3 / 2 : ℝ) * m ^ (-3 : ℝ) := by
    dsimp [r]
    rw [hrad, hpower, Real.rpow_neg hmpos.le, Real.rpow_ofNat]
    ring
  have hrpos : 0 ≤ r := by rw [hr]; positivity
  have hsq : ω ^ 2 < r ^ 2 := by
    apply (sq_lt_sq₀ hω hrpos).2
    rwa [hr]
  have hidentity := krasikov_critical_root_square m k s hm hkm hs
  change 2 * (k : ℝ) - r ^ 2 = _ at hidentity
  refine ⟨ω, hω, hpos, hmax, hcrit, hloc, ?_, krasikov_lower_endpoint_gt_two hm, ?_⟩
  · linarith
  · nlinarith [sq_nonneg ω]

end PathLaws
