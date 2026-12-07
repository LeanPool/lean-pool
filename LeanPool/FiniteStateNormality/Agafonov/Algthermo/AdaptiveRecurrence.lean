/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Order.Interval.Finset.Nat
public import LeanPool.FiniteStateNormality.Agafonov.Algthermo.AffineNormality

/-!
# Adaptive recurrence and the three-head separation

The zero-trailer, one-head adaptive model agrees with the autonomous model:
its betting state is the complete running state, and its autonomous clock
can be a singleton. The remaining statements describe recurrence and
dimension phenomena for adaptive machines with more heads.
-/

@[expose] public section



namespace Agafonov.Algthermo

open Filter Topology Multihead

/-- Positive lower asymptotic density, expressed without a choice of subsequence. -/
def PositiveDensity (P : ℕ → Prop) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop, δ ≤ frequency P n

/-- The one-head adaptive and autonomous machines have the same dimensions. -/
def OneHeadDimensionStatement : Prop :=
  ∀ {b}, 2 ≤ b → ∀ X : Set (ℕ → Fin b), adim 1 X = dimH 1 X ∧ Adim 1 X = DimH 1 X

/-- Full two-head dimension excludes even subexponential success. -/
def AdaptiveGamblingStatement : Prop :=
  ∀ {b}, 2 ≤ b → ∀ x : ℕ → Fin b,
    (DimensionNormal 2 x ↔ AdaptiveRandom 2 x) ∧
    (¬ DimensionNormal 2 x → ∃ q, ∃ G : AdaptiveMultiheadGambler (Fin b) (Fin q) 1,
      ExponentialGain (fun n => G.finiteNormalizedCapital (prefixList x n)))

/-- On a normal tape an unbounded trailer advances with positive lower speed. -/
def TrailerSpeedStatement : Prop :=
  ∀ {b}, 2 ≤ b → ∀ x : ℕ → Fin b, IsNormal x →
    ∀ q (G : AdaptiveMultiheadGambler (Fin b) (Fin q) 1),
      (∀ K, ∃ n, K ≤ G.position x n 0) →
      ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop, δ * n ≤ G.position x n 0

/-- Every recurrent state of a two-head controller has positive lower visit density. -/
def StateRecurrenceStatement : Prop :=
  ∀ {b}, 2 ≤ b → ∀ x : ℕ → Fin b, DimensionNormal 2 x →
    ∀ q (G : AdaptiveMultiheadGambler (Fin b) (Fin q) 1) s,
      (∀ N, ∃ n ≥ N, G.betState x n = s) → PositiveDensity (fun n => G.betState x n = s)

/-- State-wise binary balance characterizes full adaptive dimension, for any head count. -/
def StateBalanceStatement : Prop :=
  ∀ h, 0 < h → ∀ x : ℕ → Fin 2, DimensionNormal h x ↔
    ∀ q (G : AdaptiveMultiheadGambler (Fin 2) (Fin q) (h - 1)) s,
      Tendsto (fun n => frequency (fun t => G.betState x t = s ∧ x t = 0) n -
        frequency (fun t => G.betState x t = s ∧ x t = 1) n) atTop (𝓝 0)

/-- Given simultaneous local strip and global range bounds, a monotone
tracker can depend on the entire sample. -/
def MonotoneTrackingStatement : Prop :=
  ∀ (τ lag : ℕ → ℕ), StrictMono τ →
    (∃ K : ℝ, 0 < K ∧ ∀ᶠ N : ℕ in atTop,
      (∀ r, τ r < N → (lag r : ℝ) ≤ K * Real.sqrt N * Real.log N) ∧
      ∀ a L w z : ℕ, a + L ≤ N → 0 < w →
        ((Finset.range N).filter (fun r => a ≤ τ r ∧ τ r < a+L ∧
          z ≤ lag r ∧ lag r < z + 4*w)).card ≤ K * w * Real.sqrt L * Real.log N) →
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, ∀ w : ℕ, 0 < w →
      ∀ g : ℕ → ℕ, Monotone g →
        ((Finset.range N).filter (fun r => τ r < N ∧ lag r ≤ g (τ r) + w ∧ g (τ r) ≤ lag r +
          w)).card ≤
          C * Real.sqrt w * (N : ℝ) ^ (3/4 : ℝ) * (Real.log N) ^ (3/2 : ℝ)

/-- A single three-head machine wins monotonically at polynomial exponent one half. -/
def ThreeHeadSeparationStatement : Prop :=
  ∃ x : ℕ → Fin 2, (∀ h, 0 < h → DimensionNormal h x) ∧
    ∃ q, ∃ G : AdaptiveMultiheadGambler (Fin 2) (Fin q) 2,
      let d := fun n => G.finiteNormalizedCapital (prefixList x n)
      Monotone d ∧ Tendsto (fun n => Real.log (d n) / Real.log n) atTop (𝓝 (1 / 2 : ℝ)) ∧
        StrongSuccess G.finiteNormalizedCapital x


open scoped BigOperators

private theorem trackingBucket_bounds (x y w : ℕ) (hw : 0 < w)
    (low : x ≤ y + w) (high : y ≤ x + w) :
    (2*w)*((x-w)/(2*w)) ≤ y ∧ y < (2*w)*((x-w)/(2*w))+4*w := by
  have rem := Nat.div_add_mod (x-w) (2*w)
  have remLt := Nat.mod_lt (x-w) (show 0<2*w by omega)
  omega

/-- A fiber of a nondecreasing integer-valued map, restricted to an
initial interval of natural numbers, is empty or an interval. -/
private theorem trackingFiber_interval (bucket : ℕ → ℕ) (mono : Monotone bucket)
    (N b : ℕ) (nonempty : ((Finset.range N).filter (fun t => bucket t = b)).Nonempty) :
    ∃ a L : ℕ, a+L≤N ∧
      (Finset.range N).filter (fun t => bucket t=b)=Finset.Ico a (a+L) := by
  let s := (Finset.range N).filter (fun t => bucket t=b)
  let a := s.min' nonempty
  let u := s.max' nonempty
  have ha := Finset.mem_filter.mp (s.min'_mem nonempty)
  have hu := Finset.mem_filter.mp (s.max'_mem nonempty)
  have le : a≤u := s.min'_le _ (s.max'_mem nonempty)
  have lt : u<N := Finset.mem_range.mp hu.1
  refine ⟨a,u+1-a,by omega,?_⟩
  have endEq : a+(u+1-a)=u+1 := by omega
  rw [endEq]
  ext t
  constructor
  · intro ht
    have lb : a≤t := s.min'_le _ ht
    have ub : t≤u := s.le_max' _ ht
    exact Finset.mem_Ico.mpr ⟨lb,by omega⟩
  · intro ht
    have ⟨lb,ub⟩ := Finset.mem_Ico.mp ht
    have hb₁ : b ≤ bucket t := ha.2 ▸ mono lb
    have hb₂ : bucket t ≤ b := hu.2 ▸ mono (show t≤u by omega)
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),le_antisymm hb₂ hb₁⟩

/-- The monotone hit set is a finite union of strip-hit fibers.
Each fiber sits in a tape interval and a lag strip of width four times
the tolerance. The intervals use no more than the tape horizon in total,
and every occurring bucket satisfies the stated lag-range certificate. -/
private theorem trackingPartition (τ lag g : ℕ → ℕ) (gmono : Monotone g)
    (N w : ℕ) (hw : 0 < w) :
    let H := (Finset.range N).filter (fun r => τ r<N ∧
      lag r≤g (τ r)+w ∧ g (τ r)≤lag r+w)
    ∃ B : Finset ℕ, ∃ a L hits : ℕ → ℕ,
      H.card = ∑ b ∈ B, hits b ∧
      (∑ b ∈ B, L b)≤N ∧
      (∀ b∈B, ∃ r∈H, (2*w)*b≤lag r) ∧
      ∀ b∈B, a b+L b≤N ∧
        hits b ≤ ((Finset.range N).filter (fun r =>
          a b≤τ r ∧ τ r<a b+L b ∧ (2*w)*b≤lag r ∧ lag r<(2*w)*b+4*w)).card := by
  classical
  let H := (Finset.range N).filter (fun r => τ r<N ∧
    lag r≤g (τ r)+w ∧ g (τ r)≤lag r+w)
  let bucket := fun t => (g t-w)/(2*w)
  have mono : Monotone bucket := by
    intro a b hab
    exact Nat.div_le_div_right (Nat.sub_le_sub_right (gmono hab) w)
  let f := fun r => bucket (τ r)
  let B := H.image f
  let s := fun b => (Finset.range N).filter (fun t => bucket t=b)
  have intervals (b : ℕ) : ∃ a L : ℕ, a+L≤N ∧ s b=Finset.Ico a (a+L) := by
    by_cases h : (s b).Nonempty
    · exact trackingFiber_interval bucket mono N b h
    · exact ⟨0,0,by simp,by simp [Finset.not_nonempty_iff_eq_empty.mp h]⟩
  let a : ℕ→ℕ := fun b => Classical.choose (intervals b)
  let L : ℕ→ℕ := fun b => Classical.choose (Classical.choose_spec (intervals b))
  have hL (b : ℕ) : a b+L b≤N :=
    (Classical.choose_spec (Classical.choose_spec (intervals b))).1
  have hI (b : ℕ) : s b=Finset.Ico (a b) (a b+L b) :=
    (Classical.choose_spec (Classical.choose_spec (intervals b))).2
  refine ⟨B,a,L,(fun b => (H.filter (fun r => f r=b)).card),?_,?_,?_,?_⟩
  · exact Finset.card_eq_sum_card_image f H
  · let U := (Finset.range N).filter (fun t => bucket t ∈ B)
    have maps : (U : Set ℕ).MapsTo bucket B := by
      intro t ht
      exact (Finset.mem_filter.mp (Finset.mem_coe.mp ht)).2
    have eq := Finset.card_eq_sum_card_fiberwise maps
    have S : ∀ b∈B, (U.filter (fun t => bucket t=b)).card=L b := by
      intro b hb
      have eqFiber : U.filter (fun t => bucket t=b)=s b := by
        ext t
        simp only [U,s,Finset.mem_filter]
        constructor
        · exact fun h => ⟨h.1.1,h.2⟩
        · exact fun h => ⟨⟨h.1,h.2.symm ▸ hb⟩,h.2⟩
      rw [eqFiber,hI b]
      simp
    have sumEq : (∑ b∈B, (U.filter (fun t => bucket t=b)).card) = ∑ b∈B, L b :=
      Finset.sum_congr rfl S
    rw [sumEq] at eq
    rw [← eq,← Finset.card_range N]
    exact Finset.card_le_card (Finset.filter_subset _ _)
  · intro b hb
    obtain ⟨r,hr,er⟩ := Finset.mem_image.mp hb
    have H₀ := (Finset.mem_filter.mp hr).2
    have bounds := (trackingBucket_bounds (g (τ r)) (lag r) w hw H₀.2.2 H₀.2.1).1
    refine ⟨r,hr,?_⟩
    change (2*w)*f r≤lag r at bounds
    rwa [er] at bounds
  · intro b hb
    refine ⟨hL b,Finset.card_le_card ?_⟩
    intro r hr
    have ⟨inH,er⟩ := Finset.mem_filter.mp hr
    have ⟨inRange,H₀⟩ := Finset.mem_filter.mp inH
    have ht : τ r∈s b := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr H₀.1,er⟩
    rw [hI b] at ht
    have tape := Finset.mem_Ico.mp ht
    have bounds := trackingBucket_bounds (g (τ r)) (lag r) w hw H₀.2.2 H₀.2.1
    change (2*w)*f r≤lag r ∧ lag r<(2*w)*f r+4*w at bounds
    rw [er] at bounds
    exact Finset.mem_filter.mpr ⟨inRange,tape.1,tape.2,bounds.1,bounds.2⟩


private theorem sqrt_sqrt_mul (x : ℝ) (hx : 0 < x) :
    Real.sqrt x * Real.sqrt (Real.sqrt x) = x ^ (3/4 : ℝ) := by
  rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hx.le, ← Real.rpow_add hx]
  norm_num

private theorem sqrt_sqrt_mul_three_quarters (x : ℝ) (hx : 0 < x) :
    Real.sqrt (Real.sqrt x) * x ^ (3/4 : ℝ) = x := by
  rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hx.le, ← Real.rpow_add hx]
  norm_num

private theorem mul_sqrt_three_halves (x : ℝ) (hx : 0 < x) :
    x * Real.sqrt x=x ^ (3/2 : ℝ) := by
  calc
    x * Real.sqrt x = x ^ (1 : ℝ) * x ^ (1/2 : ℝ) := by
      rw [Real.rpow_one, Real.sqrt_eq_rpow]
    _ = x ^ (3/2 : ℝ) := by rw [←Real.rpow_add hx]; norm_num

/-- Cauchy–Schwarz for the disjoint time windows. -/
private theorem tracking_sqrt_sum (B : Finset ℕ) (L : ℕ → ℕ) (N : ℕ)
    (hL : (∑ b ∈ B, L b) ≤ N) :
    (∑ b ∈ B, Real.sqrt (L b)) ≤ Real.sqrt B.card * Real.sqrt N := by
  have cs := Real.sum_mul_le_sqrt_mul_sqrt B (fun _ => (1:ℝ)) (fun b => Real.sqrt (L b))
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one,
    Real.sq_sqrt (Nat.cast_nonneg _)] at cs
  refine cs.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _))
  exact_mod_cast hL

private theorem tracking_maximum_bound (B : Finset ℕ) (w : ℕ) (hw : 0 < w) (E : ℝ) (hE : 0 ≤ E)
    (bound : ∀ b ∈ B, ((2 * w * b : ℕ) : ℝ) ≤ E) :
    (B.card:ℝ)≤1+E/(2*(w:ℝ)) := by
  have d : 0<2*(w:ℝ) := by positivity
  by_cases h : B.Nonempty
  · let m := B.max' h
    have mem : m∈B := B.max'_mem h
    have card : B.card ≤ m+1 := by
      have sub : B ⊆ Finset.range (m+1) := by
        intro b hb
        have bm : b≤m := B.le_max' b hb
        exact Finset.mem_range.mpr (by omega)
      simpa only [Finset.card_range] using Finset.card_le_card sub
    have meas : (m:ℝ)≤E/(2*(w:ℝ)) := by
      apply (le_div_iff₀ d).mpr
      have H := bound m mem
      push_cast at H
      rw [mul_comm]
      exact H
    have cast : (B.card:ℝ)≤(m:ℝ)+1 := by exact_mod_cast card
    exact cast.trans (by simpa only [add_comm] using add_le_add_right meas 1)
  · rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.card_empty, Nat.cast_zero]
    positivity

private theorem tracking_small_scale (K w N H B : ℝ)
    (hK : 0 < K) (hw : 0 < w) (hN : 0 < N) (hH : 1 ≤ H) (small : w ≤ Real.sqrt N)
    (bcount : B ≤ 1 + K * Real.sqrt N * H / (2 * w)) :
    (K*w*H)*(Real.sqrt B*Real.sqrt N) ≤
       (K*Real.sqrt (1+K))*Real.sqrt w*N^(3/4:ℝ)*H^(3/2:ℝ) := by
  have hHpos : 0<H := lt_of_lt_of_le zero_lt_one hH
  have sr : 0<Real.sqrt N := Real.sqrt_pos.2 hN
  let U := Real.sqrt N*H/w
  have hU : 1≤U := by
    apply (le_div_iff₀ hw).mpr
    rw [one_mul]
    exact small.trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hH sr.le)
  have bbig : B≤(1+K)*U := by
    apply bcount.trans
    have a : K*Real.sqrt N*H/(2*w) ≤ K*U := by
      have L : K*Real.sqrt N*H/(2*w) = K*U/2 := by dsimp [U]; ring
      rw [L]
      exact div_le_self (mul_nonneg hK.le (zero_le_one.trans hU)) (by norm_num)
    have b := add_le_add hU a
    rw [add_mul,one_mul]
    exact b
  have root := Real.sqrt_le_sqrt bbig
  have rootU :
      Real.sqrt ((1+K)*U) =
        Real.sqrt (1+K)*(Real.sqrt (Real.sqrt N)*Real.sqrt H/Real.sqrt w) := by
    rw [Real.sqrt_mul (by positivity : 0≤1+K)]
    dsimp [U]
    rw [Real.sqrt_div (by positivity),Real.sqrt_mul sr.le]
  rw [rootU] at root
  have hw' := Real.sqrt_pos.2 hw
  have wDiv : w/Real.sqrt w=Real.sqrt w := by
    apply (div_eq_iff (ne_of_gt hw')).2
    exact (Real.mul_self_sqrt hw.le).symm
  calc
    _ ≤ (K*w*H) *
        ((Real.sqrt (1+K)*(Real.sqrt (Real.sqrt N)*Real.sqrt H/Real.sqrt w))*Real.sqrt N) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right root sr.le) (by positivity)
    _ = (K*Real.sqrt (1+K))*(w/Real.sqrt w)*
          (Real.sqrt N*Real.sqrt (Real.sqrt N))*(H*Real.sqrt H) := by ring
    _ = _ := by rw [wDiv,sqrt_sqrt_mul N hN,mul_sqrt_three_halves H hHpos]

private theorem tracking_large_scale (w N H : ℝ) (hN : 0 < N) (hH : 1 ≤ H)
    (large : Real.sqrt N ≤ w) :
    N≤Real.sqrt w*N^(3/4:ℝ)*H^(3/2:ℝ) := by
  have a := mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt large)
    (Real.rpow_nonneg hN.le (3/4:ℝ))
  rw [sqrt_sqrt_mul_three_quarters N hN] at a
  exact a.trans (by
    have b : 1≤H^(3/2 : ℝ) := Real.one_le_rpow hH (by norm_num)
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left b (mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg hN.le _)))

/-- Uniform lag bounds control hits of every monotone tracker. -/
theorem monotoneTracking : MonotoneTrackingStatement := by
  intro τ lag _ h
  obtain ⟨K,hK,good⟩ := h
  let C := 1+K*Real.sqrt (1+K)
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  let A : ℕ := ⌈Real.exp 1⌉₊ + 1
  filter_upwards [good, Filter.eventually_ge_atTop A] with N hN hA
  intro w hw g gmono
  let H := (Finset.range N).filter (fun r => τ r<N ∧
    lag r≤g (τ r)+w ∧ g (τ r)≤lag r+w)
  have natPos : 0<N := by dsimp [A] at hA; omega
  have realPos : 0<(N:ℝ) := Nat.cast_pos.mpr natPos
  have logOne : 1≤Real.log N := by
    rw [←Real.log_exp 1]
    apply Real.log_le_log (Real.exp_pos _)
    have base : ⌈Real.exp 1⌉₊≤N := by dsimp [A] at hA; omega
    exact (Nat.le_ceil _).trans (by exact_mod_cast base)
  have logPos : 0<Real.log N := lt_of_lt_of_le zero_lt_one logOne
  have widthPos : 0<(w:ℝ) := Nat.cast_pos.mpr hw
  change (H.card:ℝ)≤C*Real.sqrt w*(N:ℝ)^(3/4:ℝ)*(Real.log N)^(3/2:ℝ)
  by_cases small : (w:ℝ)≤Real.sqrt N
  · obtain ⟨B,a,L,hits,partition,total,occupied,localBound⟩ :=
      trackingPartition τ lag g gmono N w hw
    have bcount := tracking_maximum_bound B w hw (K*Real.sqrt N*Real.log N)
      (by positivity) (by
        intro b hb
        obtain ⟨j,jh,jb⟩ := occupied b hb
        have jt := (Finset.mem_filter.mp jh).2.1
        exact (by exact_mod_cast jb : (((2*w*b : ℕ):ℝ))≤lag j).trans (hN.1 j jt))
    have localReal (b : ℕ) (hb : b∈B) :
        (hits b:ℝ) ≤ (K*w*Real.log N)*Real.sqrt (L b) := by
      have H := localBound b hb
      calc
        _ ≤ (((Finset.range N).filter (fun r => a b≤τ r ∧ τ r<a b+L b ∧
          (2*w)*b≤lag r ∧ lag r<(2*w)*b+4*w)).card:ℝ) := by exact_mod_cast H.2
        _ ≤ K*w*Real.sqrt (L b)*Real.log N := hN.2 _ _ _ _ H.1 hw
        _ = _ := by ring
    have weight : 0≤K*(w:ℝ)*Real.log N := by positivity
    have scale : 0≤Real.sqrt w*(N:ℝ)^(3/4:ℝ)*(Real.log N)^(3/2:ℝ) := by positivity
    calc
      (H.card:ℝ) = ∑ b ∈ B, (hits b:ℝ) := by exact_mod_cast partition
      _ ≤ ∑ b ∈ B, (K*w*Real.log N)*Real.sqrt (L b) := Finset.sum_le_sum localReal
      _ = (K*w*Real.log N)*(∑ b ∈ B, Real.sqrt (L b)) := by rw [Finset.mul_sum]
      _ ≤ (K*w*Real.log N)*(Real.sqrt B.card*Real.sqrt N) :=
        mul_le_mul_of_nonneg_left (tracking_sqrt_sum B L N total) weight
      _ ≤ (K*Real.sqrt (1+K))*Real.sqrt w*(N:ℝ)^(3/4:ℝ)*(Real.log N)^(3/2:ℝ) :=
        tracking_small_scale K w N (Real.log N) B.card hK widthPos realPos logOne small bcount
      _ ≤ _ := by
        have L : K*Real.sqrt (1+K)≤C := by
          dsimp [C]
          exact le_add_of_nonneg_left zero_le_one
        have := mul_le_mul_of_nonneg_right L scale
        simpa only [mul_assoc] using this
  · have card : H.card≤N := by
      simpa only [Finset.card_range] using Finset.card_filter_le (s:=Finset.range N)
        (p:=fun r => τ r<N ∧ lag r≤g (τ r)+w ∧ g (τ r)≤lag r+w)
    calc
      (H.card:ℝ)≤(N:ℝ) := by exact_mod_cast card
      _ ≤ Real.sqrt w*(N:ℝ)^(3/4:ℝ)*(Real.log N)^(3/2:ℝ) :=
        tracking_large_scale w N (Real.log N) realPos logOne (le_of_lt (lt_of_not_ge small))
      _ ≤ _ := by
        have c : 1≤C := by dsimp [C]; exact le_add_of_nonneg_right (by positivity)
        have Hpos : 0≤Real.sqrt w*(N:ℝ)^(3/4:ℝ)*(Real.log N)^(3/2:ℝ) := by positivity
        simpa only [mul_assoc,one_mul] using mul_le_mul_of_nonneg_right c Hpos


/-- Realize a one-head adaptive gambler autonomously. The singleton positional
state is a clock that never changes; the adaptive running state is retained
as the autonomous betting state. This is the zero-trailer specialization of
Definition 1.1, §1.1. -/
def oneHeadAutonomous {b q : ℕ}
    (G : AdaptiveMultiheadGambler (Fin b) (Fin q) 0) :
    MultiheadGambler (Fin b) (Fin 1) (Fin q) 0 where
  alphabet_card := G.alphabet_card
  nextPosition := id
  nextBet q _ a := (G.step q Fin.elim0 a).1
  move _ i := Fin.elim0 i
  bet := G.bet
  bet_nonneg := G.bet_nonneg
  bet_sum := G.bet_sum
  startPosition := 0
  startBet := G.start
  initialCapital := 1
  initialCapital_nonneg := zero_le_one

/-- Every observation function on the empty set of trailing-head indices
is the unique empty function. -/
private theorem emptyHeadObservation {α : Type*} (f : Fin 0 → α) :
    f = Fin.elim0 := by
  funext i
  exact Fin.elim0 i

/-- The autonomous finite-word trace is the adaptive trace with its empty
position coordinate omitted. This is the finite-word comparison in
Item 4, §C.5. -/
private theorem oneHeadAutonomous_wordTrace {b q : ℕ}
    (G : AdaptiveMultiheadGambler (Fin b) (Fin q) 0)
    (w : List (Fin b)) :
    (oneHeadAutonomous G).wordTrace w =
      ((G.wordTrace w).consumed,
        ((G.wordTrace w).state, (G.wordTrace w).factors)) := by
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton w a ih =>
      rw [MultiheadGambler.wordTrace_snoc,
        AdaptiveMultiheadGambler.wordTrace_snoc, ih]
      simp only [MultiheadGambler.wordStep,
        AdaptiveMultiheadGambler.traceStep]
      have hobsM :
          (oneHeadAutonomous G).wordObservation
            (G.wordTrace w).consumed a = Fin.elim0 :=
        emptyHeadObservation _
      have hobsA :
          (fun i : Fin 0 =>
            AdaptiveMultiheadGambler.observe (G.wordTrace w).consumed a
              ((G.wordTrace w).pos i)) = Fin.elim0 :=
        emptyHeadObservation _
      rw [hobsM, hobsA]
      simp only [oneHeadAutonomous, MultiheadGambler.factor,
        AdaptiveMultiheadGambler.factor]

/-- The two finite-word executions have exactly the same normalized capital. -/
private theorem oneHeadAutonomous_finiteNormalizedCapital {b q : ℕ}
    (G : AdaptiveMultiheadGambler (Fin b) (Fin q) 0)
    (w : List (Fin b)) :
    (oneHeadAutonomous G).finiteNormalizedCapital w =
      G.finiteNormalizedCapital w := by
  change ((oneHeadAutonomous G).wordTrace w).2.2.prod =
    (G.wordTrace w).factors.prod
  simp only [oneHeadAutonomous_wordTrace]

/-- The finite-word equality also preserves every real gale parameter and
every supplied initial capital, as in the rescaling of Item 4, §A.0. -/
private theorem oneHeadAutonomous_gale {b q : ℕ}
    (G : AdaptiveMultiheadGambler (Fin b) (Fin q) 0)
    (c₀ s : ℝ) (w : List (Fin b)) :
    (oneHeadAutonomous G).gale c₀ s w = G.gale c₀ s w := by
  change
    (Fintype.card (Fin b) : ℝ) ^ ((s - 1) * (w.length : ℝ)) *
      (c₀ * (oneHeadAutonomous G).finiteNormalizedCapital w) =
    (Fintype.card (Fin b) : ℝ) ^ ((s - 1) * (w.length : ℝ)) *
      (c₀ * G.finiteNormalizedCapital w)
  simp only [oneHeadAutonomous_finiteNormalizedCapital]

/-- The ordinary success-parameter sets coincide for every set of tapes.
The forward inclusion is the oblivious-to-adaptive embedding; the reverse
inclusion is the singleton-clock simulation. See Item 4, §A.0–A.1. -/
private theorem oneHead_successParameters_eq {b : ℕ}
    (X : Set (ℕ → Fin b)) :
    successParameters 1 X = adaptiveSuccessParameters 1 X := by
  ext s
  constructor
  · intro hs
    exact successParameters_subset_adaptive X hs
  · intro hs
    rcases hs with ⟨_hh, hs, q, hq, G, c₀, hc₀, hS⟩
    refine ⟨by decide, hs, 1, q, by decide, hq,
      oneHeadAutonomous G, c₀, hc₀, ?_⟩
    intro x hx
    have heq : (oneHeadAutonomous G).gale c₀ s = G.gale c₀ s := by
      funext w
      exact oneHeadAutonomous_gale G c₀ s w
    rw [heq]
    exact hS x hx

/-- The strong-success parameter sets coincide for every set of tapes.
The same trace identity preserves the full sequence of finite-word values.
See Item 4, §A.0–A.1. -/
private theorem oneHead_strongSuccessParameters_eq {b : ℕ}
    (X : Set (ℕ → Fin b)) :
    strongSuccessParameters 1 X = adaptiveStrongSuccessParameters 1 X := by
  ext s
  constructor
  · intro hs
    exact strongSuccessParameters_subset_adaptive X hs
  · intro hs
    rcases hs with ⟨_hh, hs, q, hq, G, c₀, hc₀, hS⟩
    refine ⟨by decide, hs, 1, q, by decide, hq,
      oneHeadAutonomous G, c₀, hc₀, ?_⟩
    intro x hx
    have heq : (oneHeadAutonomous G).gale c₀ s = G.gale c₀ s := by
      funext w
      exact oneHeadAutonomous_gale G c₀ s w
    rw [heq]
    exact hS x hx

/-- For one head, adaptive and autonomous ordinary and strong dimensions
agree on every set of tapes. This is the one-head specialization of
Definition 1.1, §1.1, with the parameter-set definitions of Item 4,
§A.0–A.1. -/
theorem oneHeadDimension : OneHeadDimensionStatement := by
  intro b _hb X
  change
    sInf (adaptiveSuccessParameters 1 X) =
      sInf (successParameters 1 X) ∧
    sInf (adaptiveStrongSuccessParameters 1 X) =
      sInf (strongSuccessParameters 1 X)
  constructor
  · rw [oneHead_successParameters_eq]
  · rw [oneHead_strongSuccessParameters_eq]

end Agafonov.Algthermo


/-!
## Finite binary state frequencies and pre-read capital

Adaptive state and physical head positions depend on the transition
function, not the rational betting table. Full-support capital can
therefore be grouped by empirical state-letter occurrences.
-/

namespace Agafonov.Algthermo

open Filter Topology Multihead
open scoped BigOperators

/-- Number of occurrences of a state-letter pair before physical time N. -/
noncomputable def adaptiveStateLetterCount {q k : ℕ}
    (G : AdaptiveMultiheadGambler (Fin 2) (Fin q) k)
    (x : ℕ → Fin 2) (s : Fin q) (a : Fin 2) (N : ℕ) : ℕ := by
  classical
  exact ((Finset.range N).filter
    (fun t => G.betState x t = s ∧ x t = a)).card

/-- State balance uses absolute physical time, not the number of visits. -/
theorem adaptiveState_frequency_eq {q k : ℕ}
    (G : AdaptiveMultiheadGambler (Fin 2) (Fin q) k)
    (x : ℕ → Fin 2) (s : Fin q) (N : ℕ) :
    frequency (fun t => G.betState x t = s ∧ x t = 0) N -
      frequency (fun t => G.betState x t = s ∧ x t = 1) N =
    ((adaptiveStateLetterCount G x s 0 N : ℝ) -
      (adaptiveStateLetterCount G x s 1 N : ℝ)) / (N : ℝ) := by
  classical
  have hfreq (a : Fin 2) : frequency (fun t => G.betState x t = s ∧ x t = a) N =
      (adaptiveStateLetterCount G x s a N : ℝ) / (N : ℝ) := by
    unfold frequency adaptiveStateLetterCount
    apply congrArg (fun S : Finset ℕ => (S.card : ℝ) / (N : ℝ))
    ext t
    simp only [Finset.mem_filter]
  rw [hfreq 0, hfreq 1, sub_div]

/-- Replace only the rational betting table. -/
def adaptiveReweight {q k : ℕ}
    (G : AdaptiveMultiheadGambler (Fin 2) (Fin q) k)
    (weights : Fin q → Fin 2 → ℚ)
    (hnonneg : ∀ s a, 0 ≤ weights s a)
    (hfair : ∀ s, (∑ a : Fin 2, weights s a) = 1) :
    AdaptiveMultiheadGambler (Fin 2) (Fin q) k where
  alphabet_card := G.alphabet_card
  start := G.start
  step := G.step
  bet := weights
  bet_nonneg := hnonneg
  bet_sum := hfair

/-- Reweighting changes neither pre-read states nor physical head motion. -/
theorem adaptiveReweight_run {q k : ℕ}
    (G : AdaptiveMultiheadGambler (Fin 2) (Fin q) k)
    (weights : Fin q → Fin 2 → ℚ)
    (hnonneg : ∀ s a, 0 ≤ weights s a)
    (hfair : ∀ s, (∑ a : Fin 2, weights s a) = 1)
    (x : ℕ → Fin 2) (N : ℕ) :
    (adaptiveReweight G weights hnonneg hfair).run x N = G.run x N := by
  induction N with
  | zero => rfl
  | succ N ih =>
      exact congrArg (fun st : Fin q × (Fin k → ℕ) =>
        let r := G.step st.1 (fun i => x (st.2 i)) (x N)
        (r.1, fun i => st.2 i + (r.2 i).toNat)) ih

/-- In particular the pre-read betting state is unchanged. -/
theorem adaptiveReweight_betState {q k : ℕ}
    (G : AdaptiveMultiheadGambler (Fin 2) (Fin q) k)
    (weights : Fin q → Fin 2 → ℚ)
    (hnonneg : ∀ s a, 0 ≤ weights s a)
    (hfair : ∀ s, (∑ a : Fin 2, weights s a) = 1)
    (x : ℕ → Fin 2) (N : ℕ) :
    (adaptiveReweight G weights hnonneg hfair).betState x N =
      G.betState x N :=
  congrArg Prod.fst (adaptiveReweight_run G weights hnonneg hfair x N)

/-- Rational smoothing with a uniform law. -/
def adaptiveSmoothBet {q k : ℕ}
    (G : AdaptiveMultiheadGambler (Fin 2) (Fin q) k)
    (η : ℚ) (s : Fin q) (a : Fin 2) : ℚ :=
  (1 - η) * G.bet s a + η / 2

/-- Smoothing preserves rational fairness. -/
theorem adaptiveSmoothBet_fair {q k : ℕ}
    (G : AdaptiveMultiheadGambler (Fin 2) (Fin q) k)
    (η : ℚ) (s : Fin q) :
    (∑ a : Fin 2, adaptiveSmoothBet G η s a) = 1 := by
  have hf : G.bet s 0 + G.bet s 1 = (1 : ℚ) := by
    simpa only [Fin.sum_univ_two] using G.bet_sum s
  simp only [adaptiveSmoothBet, Fin.sum_univ_two]
  calc
    _ = (1 - η) * (G.bet s 0 + G.bet s 1) + η := by ring
    _ = (1 - η) * 1 + η := by rw [hf]
    _ = 1 := by ring

/-- Positive smoothing gives full-support bets. -/
theorem adaptiveSmoothBet_pos {q k : ℕ}
    (G : AdaptiveMultiheadGambler (Fin 2) (Fin q) k)
    (η : ℚ) (hη : 0 < η) (hηle : η ≤ 1)
    (s : Fin q) (a : Fin 2) :
    0 < adaptiveSmoothBet G η s a := by
  unfold adaptiveSmoothBet
  exact add_pos_of_nonneg_of_pos
    (mul_nonneg (sub_nonneg.mpr hηle) (G.bet_nonneg s a))
    (div_pos hη (by norm_num))

/-- Smoothing retains a fraction of every original wager. -/
theorem adaptiveSmoothBet_lower {q k : ℕ}
    (G : AdaptiveMultiheadGambler (Fin 2) (Fin q) k)
    (η : ℚ) (hη : 0 ≤ η) (s : Fin q) (a : Fin 2) :
    (1 - η) * G.bet s a ≤ adaptiveSmoothBet G η s a := by
  unfold adaptiveSmoothBet
  exact le_add_of_nonneg_right (div_nonneg hη (by norm_num))

/-- Smoothed gambler with the original head count and motion. -/
def adaptiveSmoothGambler {q k : ℕ}
    (G : AdaptiveMultiheadGambler (Fin 2) (Fin q) k)
    (η : ℚ) (hη : 0 < η) (hηle : η ≤ 1) :
    AdaptiveMultiheadGambler (Fin 2) (Fin q) k :=
  adaptiveReweight G (adaptiveSmoothBet G η)
    (fun s a => (adaptiveSmoothBet_pos G η hη hηle s a).le)
    (adaptiveSmoothBet_fair G η)

/-- State-specific rational betting against an absolute-time bias. -/
def adaptiveTiltBet {q : ℕ}
    (focus : Fin q) (p : ℚ) (s : Fin q) (a : Fin 2) : ℚ :=
  if s = focus then (if a = 0 then p else 1 - p) else 1 / 2

/-- Each state-specific tilt is fair. -/
theorem adaptiveTiltBet_fair {q : ℕ}
    (focus : Fin q) (p : ℚ) (s : Fin q) :
    (∑ a : Fin 2, adaptiveTiltBet focus p s a) = 1 := by
  by_cases hs : s = focus
  · simp [adaptiveTiltBet, hs, Fin.sum_univ_two]
  · simp [adaptiveTiltBet, hs]

/-- A strictly interior tilt has full support. -/
theorem adaptiveTiltBet_pos {q : ℕ}
    (focus : Fin q) (p : ℚ) (hp : 0 < p) (hp1 : p < 1)
    (s : Fin q) (a : Fin 2) :
    0 < adaptiveTiltBet focus p s a := by
  by_cases hs : s = focus
  · by_cases ha : a = 0
    · simpa [adaptiveTiltBet, hs, ha] using hp
    · have htail : 0 < 1 - p := sub_pos.mpr hp1
      simpa [adaptiveTiltBet, hs, ha] using htail
  · norm_num [adaptiveTiltBet, hs]

/-- Legal adaptive state-specific gambler, preserving the transition. -/
def adaptiveTiltGambler {q k : ℕ}
    (G : AdaptiveMultiheadGambler (Fin 2) (Fin q) k)
    (focus : Fin q) (p : ℚ) (hp : 0 < p) (hp1 : p < 1) :
    AdaptiveMultiheadGambler (Fin 2) (Fin q) k :=
  adaptiveReweight G (adaptiveTiltBet focus p)
    (fun s a => (adaptiveTiltBet_pos focus p hp hp1 s a).le)
    (adaptiveTiltBet_fair focus p)

/-- Full-support capital is positive, including at the empty word. -/
private theorem positiveAdaptiveCapital {q k : ℕ}
    (G : AdaptiveMultiheadGambler (Fin 2) (Fin q) k)
    (hpositive : ∀ s a, 0 < G.factor s a) :
    ∀ w : List (Fin 2), 0 < G.finiteNormalizedCapital w := by
  intro w
  induction w using List.reverseRecOn with
  | nil =>
      simpa only [G.finiteNormalizedCapital_nil] using (zero_lt_one : (0 : ℝ) < 1)
  | append_singleton w a ih =>
      rw [G.finiteNormalizedCapital_snoc]
      exact mul_pos ih (hpositive _ _)

/-- Full-support log capital is the sum of pre-read log returns. -/
theorem adaptiveLogCapital {q k : ℕ}
    (G : AdaptiveMultiheadGambler (Fin 2) (Fin q) k)
    (x : ℕ → Fin 2) (hpositive : ∀ s a, 0 < G.factor s a)
    (N : ℕ) :
    Real.log (G.finiteNormalizedCapital (prefixList x N)) =
      ∑ t ∈ Finset.range N, Real.log (G.factor (G.betState x t) (x t)) := by
  induction N with
  | zero =>
      simp [G.finiteNormalizedCapital_nil]
  | succ N ih =>
      calc
        _ = Real.log (G.finiteNormalizedCapital (prefixList x N)) +
            Real.log (G.factor (G.betState x N) (x N)) := by
              rw [AdaptiveMultiheadGambler.prefixList_snoc',
                G.finiteNormalizedCapital_snoc, G.finiteBetState_prefix]
              exact Real.log_mul
                (ne_of_gt (positiveAdaptiveCapital G hpositive (prefixList x N)))
                (ne_of_gt (hpositive _ _))
        _ = (∑ t ∈ Finset.range N,
            Real.log (G.factor (G.betState x t) (x t))) +
            Real.log (G.factor (G.betState x N) (x N)) := by rw [ih]
        _ = _ := (Finset.sum_range_succ _ _).symm

/-- Group finite reward along empirical state-letter fibers. -/
theorem adaptiveStateReward_counts {q k : ℕ}
    (G : AdaptiveMultiheadGambler (Fin 2) (Fin q) k)
    (x : ℕ → Fin 2) (N : ℕ) (reward : Fin q → Fin 2 → ℝ) :
    (∑ t ∈ Finset.range N, reward (G.betState x t) (x t)) =
      ∑ s : Fin q, ∑ a : Fin 2,
        (adaptiveStateLetterCount G x s a N : ℝ) * reward s a := by
  classical
  let obs : ℕ → Fin q × Fin 2 := fun t => (G.betState x t, x t)
  let score : Fin q × Fin 2 → ℝ := fun z => reward z.1 z.2
  calc
    _ = ∑ t ∈ Finset.range N, score (obs t) := rfl
    _ = ∑ z : Fin q × Fin 2,
          ∑ t ∈ (Finset.range N).filter (fun t => obs t = z), score z := by
            rw [Finset.sum_fiberwise' (Finset.range N) obs]
    _ = ∑ z : Fin q × Fin 2,
          (((Finset.range N).filter (fun t => obs t = z)).card : ℝ) *
            score z := by
          apply Finset.sum_congr rfl
          intro z _
          rw [Finset.sum_const, nsmul_eq_mul]
    _ = ∑ s : Fin q, ∑ a : Fin 2,
          (adaptiveStateLetterCount G x s a N : ℝ) * reward s a := by
          rw [Fintype.sum_prod_type]
          apply Finset.sum_congr rfl
          intro s _
          apply Finset.sum_congr rfl
          intro a _
          simp only [score, obs, adaptiveStateLetterCount, Prod.mk.injEq]

/-- Binary fair positive factors have nonpositive mean log return. -/
theorem adaptiveBinaryLogMean_nonpos {q k : ℕ}
    (G : AdaptiveMultiheadGambler (Fin 2) (Fin q) k)
    (hpositive : ∀ s a, 0 < G.factor s a) (s : Fin q) :
    Real.log (G.factor s 0) + Real.log (G.factor s 1) ≤ 0 := by
  have hsum : G.factor s 0 + G.factor s 1 = (2 : ℝ) := by
    simpa only [Fin.sum_univ_two, Fintype.card_fin, Nat.cast_ofNat] using
      G.sum_factor s
  calc
    _ ≤ (G.factor s 0 - 1) + (G.factor s 1 - 1) :=
      add_le_add (Real.log_le_sub_one_of_pos (hpositive s 0))
        (Real.log_le_sub_one_of_pos (hpositive s 1))
    _ = (G.factor s 0 + G.factor s 1) - 2 := by ring
    _ = 0 := by rw [hsum]; ring

/-- Binary log score is bounded by state-letter imbalance. -/
theorem binaryReward_le_imbalance (u v a b : ℝ)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hab : a + b ≤ 0) :
    u * a + v * b ≤ |u - v| / 2 * |a - b| := by
  have hnonpos : (u + v) / 2 * (a + b) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos
      (div_nonneg (add_nonneg hu hv) (by norm_num)) hab
  calc
    _ = (u + v) / 2 * (a + b) + (u - v) / 2 * (a - b) := by ring
    _ ≤ 0 + |((u - v) / 2) * (a - b)| :=
      add_le_add hnonpos (le_abs_self _)
    _ = |u - v| / 2 * |a - b| := by
      rw [abs_mul, abs_div]
      norm_num

/-- Positive log capital is bounded by absolute-time imbalances. -/
theorem adaptiveLogCapital_le_imbalance {q k : ℕ}
    (G : AdaptiveMultiheadGambler (Fin 2) (Fin q) k)
    (x : ℕ → Fin 2) (hpositive : ∀ s a, 0 < G.factor s a)
    (N : ℕ) :
    Real.log (G.finiteNormalizedCapital (prefixList x N)) ≤
      ∑ s : Fin q,
        |(adaptiveStateLetterCount G x s 0 N : ℝ) -
          (adaptiveStateLetterCount G x s 1 N : ℝ)| / 2 *
            |Real.log (G.factor s 0) - Real.log (G.factor s 1)| := by
  rw [adaptiveLogCapital G x hpositive N,
    adaptiveStateReward_counts G x N (fun s a => Real.log (G.factor s a))]
  apply Finset.sum_le_sum
  intro s _
  rw [Fin.sum_univ_two]
  exact binaryReward_le_imbalance _ _ _ _
    (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (adaptiveBinaryLogMean_nonpos G hpositive s)

end Agafonov.Algthermo
