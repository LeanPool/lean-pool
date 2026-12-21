/-
Copyright (c) 2026 Greg Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Greg Partin
-/

module

public import LeanPool.C19LightDeflection.FixedTime

/-! # C19 light deflection · Persistence -/

@[expose] public section

/-! ## Optimize -/

noncomputable section
namespace LightDeflection.Dynamic
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology

/-- Optimize the free scale, including zero reference power. -/
theorem optimizeScale {P E R : ℝ} (r : 0 ≤ R)
    (h : ∀ t : ℝ, 0 ≤ t → t * |P| ≤ E + t^2 * R) :
    |P| ≤ 2 * Real.sqrt (E*R) := by
  have e : 0 ≤ E := by simpa using h 0 le_rfl
  have p := abs_nonneg P
  rcases r.eq_or_lt with z | pos
  · subst R
    by_contra! u
    rw [mul_zero,Real.sqrt_zero,mul_zero] at u
    have v := h ((E+1)/|P|) (by positivity)
    rw [div_mul_cancel₀ _ u.ne',mul_zero,add_zero] at v
    linarith
  have v := h (|P|/(2*R)) (by positivity)
  field_simp at v
  have sq : |P|^2 ≤ 4 * (E*R) := by nlinarith only [v]
  nlinarith only [sq,Real.sq_sqrt (mul_nonneg e pos.le),Real.sqrt_nonneg (E*R),p]

/-- Total drift allowance from the squared response E and reference budget R. -/
def loss (E R : ℝ) := E + 2*Real.sqrt (E*R)

theorem combineCosts {T A P E R : ℝ} (h : |T - (A + P)| ≤ E)
    (p : |P| ≤ 2 * Real.sqrt (E * R)) : |T-A| ≤ loss E R := by
  rw [show T-A = T-(A+P)+P by ring]
  exact (abs_add_le _ _).trans (add_le_add h p)

end LightDeflection.Dynamic

end

/-! ## Limit Bound -/

noncomputable section
namespace LightDeflection.Dynamic
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology

variable {q r : History} {j : CubicSite} {s : ℝ} {u : ℂ}

/-- Combining the changing-field and boundary terms permits a signed
chronological response. Only its quadratic error needs an absolute budget. -/
def errors (q r : History) (j : CubicSite) (n : ℕ) :=
  errorAt q r (screen j) sideways (n+2)

/-- Difference in late transverse readings after subtracting the one-factor response. -/
def discrepancy (q r : History) (j : CubicSite) (n : ℕ) :=
  (∑ i ∈ screen j, reading q (n+2) 0 i sideways) -
  (∑ i ∈ screen j, reading r (n+2) 0 i sideways) -
  responseAt q r (screen j) sideways (n+2)

theorem discrepancyBound (q r : History) (j : CubicSite) (n : ℕ) :
    ‖discrepancy q r j n‖ ≤ errors q r j n :=
  stepError q r (screen j) sideways (n+2)

theorem totalDecomposition (q : History) (hr : balanced r j) (N : ℕ) :
    window q (screen j) (N+2) 0 sideways = earlyTurn q j + responseTotal q r j N +
      ∑ n ∈ Finset.range N, discrepancy q r j n := by
  have z := windowLate r j N
  rw [hr,earlyTurn,hr,zero_add] at z
  rw [windowLate]
  unfold discrepancy responseTotal lateSum
  simp only [Finset.sum_sub_distrib]
  unfold lateSum at z
  rw [← z]
  ring

/-- Candidate limiting reading combining the early signal, response and residual series. -/
def finalSide (q r : History) (j : CubicSite) (P : ℝ) :=
  earlyTurn q j + P + ∑' n, discrepancy q r j n

theorem finalInterval (hr : balanced r j) {P : ℝ}
    (h : Tendsto (responseTotal q r j) atTop (𝓝 P)) (k : Summable (errors q r j)) :
    passed q (screen j) sideways (finalSide q r j P) ∧
    |finalSide q r j P - (earlyTurn q j + P)| ≤ ∑' n, errors q r j n := by
  have t := k.of_norm_bounded (discrepancyBound q r j)
  constructor
  · rw [passed,← tendsto_add_atTop_iff_nat 2]
    exact ((h.const_add (earlyTurn q j)).add t.hasSum.tendsto_sum_nat).congr
      fun n => (totalDecomposition q hr n).symm
  · rw [finalSide,add_sub_cancel_left,← Real.norm_eq_abs]
    exact (norm_tsum_le_tsum_norm t.norm).trans
      (t.norm.tsum_le_tsum (discrepancyBound _ _ _) k)

theorem reducedInterval (t : Starting q j s u) (hb : Bath (Stage2.history s))
    (gone : Clears q (screen j)) (hr : balanced r j) {P : ℝ}
    (h : Tendsto (responseTotal q r j) atTop (𝓝 P)) (k : Summable (errors q r j)) :
    ∃ L, Tendsto (reduced q j) atTop (𝓝 L) ∧
      |L - (threshold q j - earlyTurn q j - P)| ≤ ∑' n, errors q r j n := by
  obtain ⟨p,b⟩ := finalInterval hr h k
  refine ⟨_,(reducedPassage t hb gone _).mp p,?_⟩
  rw [← abs_neg]
  convert b using 2
  ring

end LightDeflection.Dynamic

end

/-! ## Cross Cost -/

noncomputable section
namespace LightDeflection.Dynamic
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology

/-- Effective force and centered motion of the reference field. -/
def baseCost (a b : ℂ) := pairCost a b
/-- Reference cost for the two fields on a directed link. -/
def referenceFeed (r : History) (n : ℕ) (i j : CubicSite) :=
  baseCost (pullC (r (n+1)) i j 0) (dc r n i 0) +
    baseCost (pullP (r (n+1)) i j 0) (dp r n i 0)

theorem scaledDot (x y : ℂ) (t : ℝ) (ht : 0 ≤ t) :
    2*t*|dotR x y| ≤ Complex.normSq x + t^2*Complex.normSq y := by
  have p := pairCostBound x ((t:ℂ)*y)
  have d : dotR x ((t:ℂ)*y) = t*dotR x y := by
    simp [dotR,Complex.mul_re,Complex.mul_im]; ring
  rw [d,abs_mul,abs_of_nonneg ht,pairCost,map_mul,Complex.normSq_ofReal] at p
  linarith only [p]

theorem scaledWork (a b c d : ℂ) (t : ℝ) (ht : 0 ≤ t) :
    t * |oneChange a b c d| ≤ bothCost a b c d + t^2 * baseCost c d := by
  have p := scaledDot (a-c) d t ht
  have k := scaledDot (b-d) c t ht
  rw [oneChange,show dotR c (b-d) = dotR (b-d) c by simp [dotR,Complex.mul_re]; ring]
  refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) ht).trans ?_
  unfold bothCost baseCost pairCost
  linarith only [p,k]

theorem scaledFeed (q r : History) (n : ℕ) (i j : CubicSite) (t : ℝ) (ht : 0 ≤ t) :
    t * |feedPair oneChange q r n i j| ≤
    feedPair bothCost q r n i j + t^2 * referenceFeed r n i j := by
  rw [feedPair,feedPair,referenceFeed,mul_add (t^2),add_add_add_comm]
  refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) ht).trans ?_
  rw [mul_add]
  exact add_le_add (scaledWork _ _ _ _ t ht) (scaledWork _ _ _ _ t ht)

theorem scaledLink (q r : History) (n : ℕ) (i : CubicSite) (d : C19Neighbor)
    (t : ℝ) (ht : 0 ≤ t) :
    t * |responseLink q r n i d| ≤ bondCost (feedPair bothCost q r n) i d +
      t^2 * bondCost (referenceFeed r n) i d := by
  have w : 0 ≤ c19Weight d := by unfold c19Weight LeanDirac.c19Weight; split <;> norm_num
  have p := add_le_add (scaledFeed q r n i (nb i d) t ht) (scaledFeed q r n (nb i d) i t ht)
  rw [← mul_add] at p
  have k := mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_left (abs_sub _ _) ht).trans p) w
  rw [responseLink,abs_div,abs_mul,abs_of_nonneg w,abs_of_pos (by norm_num : (0:ℝ)<2)]
  unfold bondCost
  linarith only [k]

end LightDeflection.Dynamic

end

/-! ## Cross Sum -/

noncomputable section
namespace LightDeflection.Dynamic
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology

/-- Reference cost projected using the absolute detector weights. -/
def baseAt (r : History) (D : Patch) (v : C19Neighbor → ℝ) (n : ℕ) :=
  project (bondCost (referenceFeed r n)) D (fun d => |v d|)

theorem scaledResponse (q r : History) (D : Patch) (v : C19Neighbor → ℝ) (n : ℕ)
    (t : ℝ) (ht : 0 ≤ t) :
    t * |responseAt q r D v n| ≤ errorAt q r D v n + t^2 * baseAt r D v n := by
  have k := projectionBound D v (J:=fun i d => t * responseLink q r n i d)
    (K:=fun i d => bondCost (feedPair bothCost q r n) i d +
      t^2 * bondCost (referenceFeed r n) i d)
    (fun i d => by rw [abs_mul,abs_of_nonneg ht]; exact scaledLink q r n i d t ht)
  have mul (v t x : ℝ) : v * (t * x) = t * (v * x) := mul_left_comm _ _ _
  unfold project at k
  simp only [mul_add,mul (t:=t),mul (t:=t^2),Finset.sum_add_distrib,
      ← Finset.mul_sum,abs_mul,abs_of_nonneg ht] at k
  exact k

/-- Sequence of late reference costs for the transverse screen. -/
def referenceSeries (r : History) (j : CubicSite) (n : ℕ) :=
  baseAt r (screen j) sideways (n+2)
/-- Sequence of late one-factor responses for the transverse screen. -/
def responseSeries (q r : History) (j : CubicSite) (n : ℕ) :=
  responseAt q r (screen j) sideways (n+2)

theorem referenceNonneg (r : History) (j : CubicSite) (n : ℕ) :
    0 ≤ referenceSeries r j n := by
  have h := scaledResponse r r (screen j) sideways (n+2) 1 zero_le_one
  have z : errorAt r r (screen j) sideways (n+2) = 0 := by
    simp [errorAt,project,bondCost,feedPair,bothCost,pairCost]
  rw [z,zero_add,one_pow,one_mul,one_mul] at h
  exact (abs_nonneg _).trans h

theorem responseSummable {q r : History} {j : CubicSite}
    (k : Summable (errors q r j)) (b : Summable (referenceSeries r j)) :
    Summable (responseSeries q r j) := by
  apply (k.add b).of_norm_bounded
  intro n
  have h := scaledResponse q r (screen j) sideways (n+2) 1 zero_le_one
  rw [one_pow,one_mul,one_mul] at h
  exact h

theorem sumScaled {q r : History} {j : CubicSite}
    (k : Summable (errors q r j)) (b : Summable (referenceSeries r j))
    (t : ℝ) (ht : 0 ≤ t) :
    t * |∑' n, responseSeries q r j n| ≤
      (∑' n, errors q r j n) + t^2 * ∑' n, referenceSeries r j n := by
  have u := (responseSummable k b).norm
  rw [← Real.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm u) ht).trans ?_
  rw [← tsum_mul_left,← tsum_mul_left,← Summable.tsum_add k (b.mul_left _)]
  exact (u.mul_left t).tsum_le_tsum (fun n =>
    scaledResponse q r (screen j) sideways (n+2) t ht) (k.add (b.mul_left _))

end LightDeflection.Dynamic

end

/-! ## All Times -/

noncomputable section
namespace LightDeflection.Dynamic
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology

variable {q r : History} {j : CubicSite} {E R : ℝ}

/-- Reference cost accumulated over the first N late updates. -/
def referenceTotal (r : History) (j : CubicSite) (N : ℕ) :=
  ∑ n ∈ Finset.range N, referenceSeries r j n

theorem penaltyNonneg (q r : History) (j : CubicSite) (n : ℕ) :
    0 ≤ errors q r j n := (norm_nonneg _).trans (discrepancyBound _ _ _ _)

theorem finiteCross (q r : History) (j : CubicSite) (N : ℕ) :
    |responseTotal q r j N| ≤ 2 * Real.sqrt (errorTotal q r j N * referenceTotal r j N) := by
  apply optimizeScale (Finset.sum_nonneg fun n _ => referenceNonneg r j n)
  intro t ht
  change t * |∑ n ∈ Finset.range N, responseSeries q r j n| ≤
    (∑ n ∈ Finset.range N, errors q r j n) + t^2 * ∑ n ∈ Finset.range N, referenceSeries r j n
  refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) ht).trans ?_
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun n _ => scaledResponse q r (screen j) sideways (n+2) t ht

theorem finiteDrift (q : History) (hr : balanced r j) (N : ℕ) :
    |window q (screen j) (N+2) 0 sideways - earlyTurn q j| ≤
      loss (errorTotal q r j N) (referenceTotal r j N) := by
  exact combineCosts (by rw [← sub_sub]; exact totalError q hr N) (finiteCross q r j N)

theorem lossMono {e b : ℝ} (a : 0 ≤ e) (p : 0 ≤ b) (h : e ≤ E) (k : b ≤ R) :
    loss e b ≤ loss E R :=
  add_le_add h (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
    (mul_le_mul h k p (a.trans h))) (by norm_num))

/-- Uniform bounds on finite sums yield an actual limit and an interval at
every cutoff. No local clearance or sign assumption is used. -/
theorem everyCutoff (hr : balanced r j)
    (he : ∀ N, errorTotal q r j N ≤ E) (hb : ∀ N, referenceTotal r j N ≤ R) :
    (∃ T, passed q (screen j) sideways T ∧ |T - earlyTurn q j| ≤ loss E R) ∧
    ∀ N, |window q (screen j) (N+2) 0 sideways - earlyTurn q j| ≤ loss E R := by
  have bound (N : ℕ) := (finiteDrift q hr N).trans
    (lossMono (show 0 ≤ errorTotal q r j N from
      Finset.sum_nonneg (s:=Finset.range N) fun n _ => penaltyNonneg q r j n)
      (show 0 ≤ referenceTotal r j N from Finset.sum_nonneg fun n _ => referenceNonneg r j n)
      (he N) (hb N))
  have k := summable_of_sum_range_le (penaltyNonneg q r j) he
  have b := summable_of_sum_range_le (referenceNonneg r j) hb
  have p := (finalInterval hr (q:=q) (responseSummable k b).hasSum.tendsto_sum_nat k).1
  have t := (tendsto_add_atTop_iff_nat 2).mpr p
  exact ⟨⟨_,p,le_of_tendsto ((t.sub_const (earlyTurn q j)).abs)
    (Eventually.of_forall bound)⟩,bound⟩

end LightDeflection.Dynamic

end

/-! ## Reversal Floor -/

noncomputable section
namespace LightDeflection.Dynamic
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology

/-- Minimal squared change allowed by the norm bound for erasing a
positive margin m. This is necessary, not sufficient, for reversal. -/
def floorCost (m R : ℝ) := (Real.sqrt (R+m) - Real.sqrt R)^2

theorem lossFloor {E R m : ℝ} (e : 0 ≤ E) (r : 0 ≤ R) (p : 0 < m) :
    loss E R < m ↔ E < floorCost m R := by
  have h : loss E R + R = (Real.sqrt E + Real.sqrt R)^2 := by
    rw [loss,Real.sqrt_mul e]
    nlinarith only [Real.sq_sqrt e,Real.sq_sqrt r]
  have k : 0 < Real.sqrt (R+m) - Real.sqrt R :=
    sub_pos.mpr (Real.sqrt_lt_sqrt r (by linarith))
  have a : loss E R < m ↔ Real.sqrt E + Real.sqrt R < Real.sqrt (R+m) := by
    rw [Real.lt_sqrt (by positivity),← h]
    exact ⟨fun x => by linarith,fun x => by linarith⟩
  rw [a,← lt_sub_iff_add_lt,floorCost,Real.sqrt_lt e k.le]

theorem weakLoss {C R : ℝ} :
    Tendsto (fun s : ℝ => loss (C*s^2) R / s) (𝓝[>] 0)
      (𝓝 (2 * Real.sqrt (C*R))) := by
  have h : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have t := (h.const_mul C).add_const (2 * Real.sqrt (C*R))
  rw [mul_zero,zero_add] at t
  apply t.congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  have p : 0 < s := hs
  rw [loss,show C*s^2*R = s^2*(C*R) by ring,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq p.le]
  field_simp

end LightDeflection.Dynamic

end

/-! ## Sustained -/

noncomputable section
namespace LightDeflection.Dynamic
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology

variable {q r : History} {j : CubicSite} {E R : ℝ}

theorem strictInward {x y z : ℝ} (a : |x - y| ≤ z) (b : z < -y) : x < 0 :=
  by linarith only [(abs_le.mp a).2,b]

private theorem strictForward {x y z : ℝ} (a : |x - y| ≤ z) (b : z < y) : 0 < x :=
  by linarith only [(abs_le.mp a).1,b]

private theorem thresholdScalar {x y e b : ℝ} (a : 0 ≤ e) (c : 0 ≤ b)
    (k : |x - y| ≤ loss e b) (n : y < 0) (h : 0 ≤ x) : floorCost (-y) b ≤ e := by
  exact le_of_not_gt (fun p => (not_lt_of_ge h)
    (strictInward k ((lossFloor a c (neg_pos.mpr n)).mpr p)))

theorem errorPositive (q r : History) (j : CubicSite) (N : ℕ) :
    0 ≤ errorTotal q r j N := by
  change 0 ≤ ∑ n ∈ Finset.range N, errors q r j n
  exact Finset.sum_nonneg fun n _ => penaltyNonneg q r j n

theorem basePositive (r : History) (j : CubicSite) (N : ℕ) :
    0 ≤ referenceTotal r j N := Finset.sum_nonneg fun n _ => referenceNonneg r j n

/-- Every nonnegative reading on the inward side of the sign test
requires this much accumulated change, for every finite horizon. -/
theorem reversalRequires (hr : balanced r j) (N : ℕ) :
    earlyTurn q j < 0 → 0 ≤ window q (screen j) (N+2) 0 sideways →
      floorCost (-earlyTurn q j) (referenceTotal r j N) ≤ errorTotal q r j N :=
  thresholdScalar (x:=window q (screen j) (N+2) 0 sideways) (y:=earlyTurn q j)
    (e:=errorTotal q r j N) (b:=referenceTotal r j N)
    (errorPositive q r j N) (basePositive r j N) (finiteDrift q hr N)

/-- Negative cumulative readings from the second update with a strictly negative limit. -/
def persistentSide (q : History) (j : CubicSite) : Prop :=
  (∃ T, passed q (screen j) sideways T ∧ T < 0) ∧
  ∀ N, window q (screen j) (N+2) 0 sideways < 0

theorem uniformTurn (hr : balanced r j)
    (he : ∀ N, errorTotal q r j N ≤ E) (hb : ∀ N, referenceTotal r j N ≤ R)
    (small : loss E R < -earlyTurn q j) : persistentSide q j := by
  obtain ⟨⟨T,t,k⟩,h⟩ := everyCutoff hr he hb
  have n (x : ℝ) (a : |x - earlyTurn q j| ≤ loss E R) : x < 0 := by
    linarith only [(abs_le.mp a).2,small]
  exact ⟨⟨T,t,n _ k⟩,fun m => n _ (h m)⟩

theorem forwardBudget {D : Patch} (N : ℕ) (f : Summable (squareCost q D forward))
    (lit : (∑' n, squareCost q D forward (n + N)) < partialRecord q D forward N) :
    ∃ S, passed q D forward S ∧ 0 < S :=
  ⟨integrated q D forward,(energyEstimate f N).1,strictForward (energyEstimate f N).2 lit⟩

theorem sustainedRatio (p : persistentSide q j)
    (f : ∃ S, passed q (screen j) forward S ∧ 0 < S) :
    ∃ T S : ℝ, T / S < 0 ∧ 0 < S ∧
      Tendsto (fun m => window q (screen j) m 0 sideways / window q (screen j) m 0 forward)
        atTop (𝓝 (T/S)) := by
  obtain ⟨T,t,neg⟩ := p.1
  obtain ⟨S,s,pos⟩ := f
  have h := cleared q (screen j) T S t s pos neg
  exact ⟨T,S,h.2.1,pos,h.1⟩

end LightDeflection.Dynamic

end

/-! ## Weak Passage -/

noncomputable section
namespace LightDeflection.Dynamic
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology

private theorem compareRates {m C R : ℝ} {f : ℝ → ℝ}
    (rate : Tendsto (fun s => -f s / s) (𝓝[>] 0) (𝓝 m))
    (small : 2 * Real.sqrt (C * R) < m) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, loss (C*s^2) R < -f s := by
  filter_upwards [weakLoss.eventually_lt rate small,self_mem_nhdsWithin] with s h hs
  exact (div_lt_div_iff_of_pos_right (show 0 < s from hs)).mp h

private theorem scaleGap {a : Launch} {e : ℝ} {j : CubicSite} {C R : ℝ}
    (hj : 2 ≤ lateral j) (small : 2 * Real.sqrt (C * R) < margin a j) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, loss (C*s^2) R < -earlyTurn (along a e j s) j :=
  compareRates (f:=fun s => earlyTurn (along a e j s) j) (firstRate a e hj) small

/-- Uniform in the observation horizon. At any reversal either the reference
budget has been exceeded or the squared response exceeds the given scale. -/
theorem reversalAlternative (a : Launch) (e : ℝ) {j : CubicSite} {C R : ℝ}
    (hj : 2 ≤ lateral j) (small : 2 * Real.sqrt (C * R) < margin a j) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ N, 0 ≤ window (along a e j s) (screen j) (N+2) 0 sideways →
      R < referenceTotal (along a e j 0) j N ∨ C*s^2 < penalty a e j s N := by
  filter_upwards [scaleGap (e:=e) hj small] with s hs
  intro N turn
  by_contra! h
  let q := along a e j s
  let r := along a e j 0
  have u := errorPositive q r j N
  have v := basePositive r j N
  have k := (finiteDrift q (referenceBalanced a e j) N).trans (lossMono u v h.2 h.1)
  exact (not_lt_of_ge turn) (strictInward k hs)

/-- Sufficient tail estimates on the actual two-plane experiment. The
finite quadratic estimate alone does not provide these uniform constants. -/
theorem weakPassage (a : Launch) (e : ℝ) {j : CubicSite} {C R : ℝ}
    (hj : 2 ≤ lateral j)
    (base : ∀ N, referenceTotal (along a e j 0) j N ≤ R)
    (cost : ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ N, penalty a e j s N ≤ C * s ^ 2)
    (small : 2 * Real.sqrt (C * R) < margin a j) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, persistentSide (along a e j s) j := by
  filter_upwards [cost,scaleGap (e:=e) hj small] with s hs gap
  exact uniformTurn (q:=along a e j s) (referenceBalanced a e j) hs base gap

end LightDeflection.Dynamic

end
