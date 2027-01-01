/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Weak.Comparison

/-!
# Gaussian growth of positive solutions on interior time intervals

Travel a distance of order n in n² Harnack steps of radius ρ/n.
The total time advance is fixed, independent of n.
-/

@[expose] public section

open MeasureTheory Set Metric Filter Topology

namespace LiYau.LinkKernel

open SolClass.WeakSolData

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [ProperSpace X] [SecondCountableTopology X] [GeodesicSpace X] (G : LinkKernel X)
  {W : SolClass.WeakSolData G.S} {u : ℝ → X → ℝ} {T r0 C : ℝ}


omit [BorelSpace X] [SecondCountableTopology X] in
lemma harnack_steps_of_approx (hu : SolClass.WeakSolData.Approx G.S T u)
  (hp : ∀ t ∈ Ioo 0 T, ∀ z, 0 < u t z)
    (hphi : G.S.PHI r0 C) (hC : 1 ≤ C) (o : X) {r : ℝ} (hr : 0 < r) (hr0 : r ≤ r0)
    (k : ℕ) {s : ℝ} (hs : 9 * r ^ 2 < s) (hT : s + k * (2 * r ^ 2) < T)
    (z : X) (hz : dist z o ≤ k * (r / 2)) :
    u s z ≤ C^k * u (s+k * (2*r ^ 2)) o := by
  induction k generalizing s z with
  | zero =>
    simp at hz
    subst z
    simp
  | succ k ih =>
    push_cast at hz hT ⊢
    obtain ⟨y,hy,hy'⟩ := geo_step z o (r/2) (by positivity)
    have hyo : dist y o ≤ k * (r/2) :=
      hy'.trans (max_le (by linarith) (by positivity))
    have ht : s+2*r ^ 2 < T := by nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (sq_nonneg r)]
    let K := cyl (s+2*r ^ 2) y (2*r)
    have hv := G.kernel_sol y K (by
      rintro q ⟨⟨h,_⟩,_⟩
      nlinarith)
    have hn : ∀ q ∈ K, 0 ≤ 1*u q.1 q.2 + 0 + (0*G.p q.1 y q.2 + 0) := by
      rintro q ⟨⟨h,h'⟩,_⟩
      simpa using (hp q.1 ⟨by nlinarith,h'.trans_lt ht⟩ q.2).le
    have hh := compare_of_approx hu hphi y hr hr0 (by nlinarith : 9*r ^ 2 < s+2*r ^ 2)
      ht (G.S.sol_affine hv 0 0) 1 0 hn (x := z) (by linarith)
    simp only [add_sub_cancel_right, one_mul, zero_mul, add_zero] at hh
    have he : s+2*r ^ 2 + k * (2*r ^ 2) = s + (k+1:ℝ)*(2*r ^ 2) := by ring
    have hnext := ih (s := s+2*r ^ 2) (by nlinarith) (he.trans_lt hT) y hyo
    rw [he] at hnext
    rw [pow_succ', mul_assoc]
    exact hh.trans (mul_le_mul_of_nonneg_left hnext (by linarith))

omit [BorelSpace X] [SecondCountableTopology X] in
/-- Uniform growth bound on a closed interior time interval, at any fixed center. -/
lemma strip_growth_of_approx (hu : SolClass.WeakSolData.Approx G.S T u)
  (hp : ∀ t ∈ Ioo 0 T, ∀ z, 0 < u t z)
    (hphi : G.S.PHI r0 C) (hC : 1 ≤ C) {a b ρ : ℝ}
    (hρ : 0 < ρ) (hr0 : ρ ≤ r0) (ha : 9 * ρ ^ 2 < a) (hb : b + 2 * ρ ^ 2 < T) (o : X) :
    ∃ B > 0, ∀ n : ℕ, 0 < n → ∀ s ∈ Icc a b, ∀ z ∈ closedBall o (n*ρ/2),
      u s z ≤ C^(n^2) * B := by
  have hc : ContinuousOn (fun s => u s o) (Icc a (b+2*ρ ^ 2)) :=
    hu.1.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun s hs => ⟨⟨by dsimp; nlinarith [hs.1],hs.2.trans_lt hb⟩,mem_univ _⟩)
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  refine ⟨|M|+1,by positivity,?_⟩
  intro n hn s hs z hz
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by positivity
  have hr : ρ/n ≤ ρ := div_le_self hρ.le hn1
  have he : ((n^2 : ℕ) : ℝ)*(2*(ρ/n)^2) = 2*ρ ^ 2 := by push_cast; field_simp
  have hd : ((n^2 : ℕ) : ℝ)*(ρ/n/2) = n*ρ/2 := by push_cast; field_simp
  have hh := G.harnack_steps_of_approx hu hp hphi hC o (by positivity : 0 < ρ/n) (hr.trans hr0)
    (n^2) (s := s) (by nlinarith [hs.1,show 0 < ρ/n by positivity])
    (by rw [he]; linarith [hs.2]) z (by rw [hd]; exact hz)
  rw [he] at hh
  have hh' := hM (s+2*ρ ^ 2) ⟨by nlinarith [hs.1],by linarith [hs.2]⟩
  rw [Real.norm_eq_abs] at hh'
  refine hh.trans (mul_le_mul_of_nonneg_left ?_ (pow_nonneg (by linarith) _))
  linarith [le_abs_self M, le_abs_self (u (s+2*ρ ^ 2) o)]


omit [BorelSpace X] [SecondCountableTopology X] in
lemma harnack_steps (hu : W.LocalVersion T u) (hp : ∀ t ∈ Ioo 0 T, ∀ z, 0 < u t z)
    (hphi : G.S.PHI r0 C) (hC : 1 ≤ C) (o : X) {r : ℝ} (hr : 0 < r) (hr0 : r ≤ r0)
    (k : ℕ) {s : ℝ} (hs : 9 * r ^ 2 < s) (hT : s + k * (2 * r ^ 2) < T)
    (z : X) (hz : dist z o ≤ k * (r / 2)) :
    u s z ≤ C^k * u (s+k * (2*r ^ 2)) o := by
  exact G.harnack_steps_of_approx hu.approx hp hphi hC o hr hr0 k hs hT z hz

omit [BorelSpace X] [SecondCountableTopology X] in
lemma strip_growth (hu : W.LocalVersion T u) (hp : ∀ t ∈ Ioo 0 T, ∀ z, 0 < u t z)
    (hphi : G.S.PHI r0 C) (hC : 1 ≤ C) {a b ρ : ℝ}
    (hρ : 0 < ρ) (hr0 : ρ ≤ r0) (ha : 9 * ρ ^ 2 < a) (hb : b + 2 * ρ ^ 2 < T) (o : X) :
    ∃ B > 0, ∀ n : ℕ, 0 < n → ∀ s ∈ Icc a b, ∀ z ∈ closedBall o (n*ρ/2),
      u s z ≤ C^(n^2) * B := by
  exact G.strip_growth_of_approx hu.approx hp hphi hC hρ hr0 ha hb o

end LiYau.LinkKernel
