/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.RandomWalk.Counting
public import LeanPool.KPZDirectedLandscape.RandomWalk.LocalLimit
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.MeasureTheory.Function.Floor

/-! # Parity cells for finite observations of simple walk bridges -/

@[expose] public section

open Filter Set MeasureTheory Finset
open scoped Topology ENNReal

namespace RandomWalk

/-- The left lattice site of the half-open cell containing the observation, on the
parity class of the observation index in Corwin–Hammond §6, Lemmas 2.6–2.7. -/
noncomputable def bridgeCellSite (i : ℕ) (a x : ℝ) : ℤ :=
  (i : ℤ) + 2 * ⌊(x / a - i) / 2⌋

/-- The floor inequalities put the observation in its parity cell
(Corwin–Hammond §6, Lemmas 2.6–2.7). -/
theorem mem_bridgeCellSite (i : ℕ) {a : ℝ} (ha : 0 < a) (x : ℝ) :
    x ∈ Ico ((bridgeCellSite i a x : ℝ) * a)
      ((bridgeCellSite i a x : ℝ) * a + 2 * a) := by
  -- Convert the two integer floor bounds back to spatial units.
  have hlo := Int.floor_le ((x / a - i) / 2)
  have hhi := Int.lt_floor_add_one ((x / a - i) / 2)
  have hx : x / a * a = x := div_mul_cancel₀ x ha.ne'
  have hl := mul_le_mul_of_nonneg_right hlo ha.le
  have hh := mul_lt_mul_of_pos_right hhi ha
  simp only [bridgeCellSite, Int.cast_add, Int.cast_natCast, Int.cast_mul, Int.cast_ofNat,
    Set.mem_Ico]
  constructor <;> nlinarith only [hl, hh, hx]

/-- The observation cell sites converge to the observation under vanishing mesh
(Corwin–Hammond §6, Lemmas 2.6–2.7). -/
theorem tendsto_bridgeCellSite (i : ℕ → ℕ) (ε : ℕ → ℝ) (x : ℝ)
    (hε : ∀ n, 0 < ε n) (hε0 : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun n => (bridgeCellSite (i n) (Real.sqrt (ε n)) x : ℝ) *
      Real.sqrt (ε n)) atTop (𝓝 x) := by
  -- Squeeze between the observation and that observation minus one cell width.
  have hs : Tendsto (fun n => Real.sqrt (ε n)) atTop (𝓝 0) := by
    simpa only [Real.sqrt_zero] using hε0.sqrt
  have hl : Tendsto (fun n => x - 2 * Real.sqrt (ε n)) atTop (𝓝 x) := by
    simpa only [mul_zero, sub_zero] using tendsto_const_nhds.sub (hs.const_mul 2)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le hl tendsto_const_nhds
  · intro n
    have h := (mem_bridgeCellSite (i n) (Real.sqrt_pos.2 (hε n)) x).2
    linarith
  · intro n
    exact (mem_bridgeCellSite (i n) (Real.sqrt_pos.2 (hε n)) x).1

/-- Product parity cell used in this formalization's finite-dimensional input to the
bridge invariance principle invoked in Corwin–Hammond §6. -/
def bridgeVisitCell {k : ℕ} (a : ℝ) (u : Fin k → ℤ) : Set (Fin k → ℝ) :=
  Set.univ.pi fun j => Ico ((u j : ℝ) * a) ((u j : ℝ) * a + 2 * a)

/-- The product visit cell is measurable (Corwin–Hammond §6, Lemmas 2.6–2.7). -/
theorem measurableSet_bridgeVisitCell {k : ℕ} (a : ℝ) (u : Fin k → ℤ) :
    MeasurableSet (bridgeVisitCell a u) := by
  -- Each coordinate interval is Borel.
  exact MeasurableSet.pi countable_univ fun _ _ => measurableSet_Ico

/-- Each visit cell has volume equal to the product of its coordinate widths
(Corwin–Hammond §6, Lemmas 2.6–2.7). -/
theorem volume_bridgeVisitCell {k : ℕ} (a : ℝ) (u : Fin k → ℤ) :
    volume (bridgeVisitCell a u) = ENNReal.ofReal (2 * a) ^ k := by
  -- Multiply the Lebesgue lengths of the half-open intervals.
  rw [bridgeVisitCell, volume_pi_pi]
  simp only [Real.volume_Ico, add_sub_cancel_left, prod_const, card_univ, Fintype.card_fin]

/-- The density obtained by spreading each bridge word's visits uniformly in its product cell
(Corwin–Hammond §6, Lemmas 2.6–2.7). -/
noncomputable def walkBridgeSpreadDensity {m k : ℕ} (a : ℝ) (i : Fin k → ℕ) (z : ℤ)
    (x : Fin k → ℝ) : ℝ≥0∞ :=
  ∑ e ∈ univ.filter (fun e : Fin m → Bool => walkPosition e m = z),
    (bridgeVisitCell a (fun j => walkPosition e (i j))).indicator
      (fun _ => ((↑((univ.filter (fun e : Fin m → Bool => walkPosition e m = z)).card) :
        ℝ≥0∞) * ENNReal.ofReal (2 * a) ^ k)⁻¹) x

/-- The spread density of a feasible bridge has unit mass
(Corwin–Hammond §6, Lemmas 2.6–2.7). -/
theorem lintegral_walkBridgeSpreadDensity {m k : ℕ} {a : ℝ} (ha : 0 < a)
    (i : Fin k → ℕ) (z : ℤ) (hz : |z| ≤ (m : ℤ)) (hp : Even ((m : ℤ) + z)) :
    ∫⁻ x, walkBridgeSpreadDensity (m := m) a i z x = 1 := by
  -- Feasibility gives a positive number of equally weighted bridge words.
  classical
  let B := univ.filter (fun e : Fin m → Bool => walkPosition e m = z)
  have hcard : B.card ≠ 0 := by
    have h := walkProbability_pos hz hp
    change 0 < (B.card : ℝ) / (2 : ℝ) ^ m at h
    intro hc
    rw [hc, Nat.cast_zero, zero_div] at h
    exact (lt_irrefl _ h)
  have hB0 : (B.card : ℝ≥0∞) ≠ 0 := by exact_mod_cast hcard
  have hBtop : (B.card : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  let w := ENNReal.ofReal (2 * a) ^ k
  have hw0 : w ≠ 0 := pow_ne_zero _ (ne_of_gt (ENNReal.ofReal_pos.mpr (by positivity)))
  have hwtop : w ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  -- Integrate each word's cell indicator, then sum its uniform weight.
  unfold walkBridgeSpreadDensity
  rw [lintegral_finsetSum _ (fun e _ => measurable_const.indicator
    (measurableSet_bridgeVisitCell a (fun j => walkPosition e (i j))))]
  trans ∑ _e ∈ B, ((B.card : ℝ≥0∞) * w)⁻¹ * w
  · apply sum_congr rfl
    intro e _
    rw [lintegral_indicator_const (measurableSet_bridgeVisitCell a _), volume_bridgeVisitCell]
  rw [sum_const, nsmul_eq_mul]
  change (B.card : ℝ≥0∞) * (((B.card : ℝ≥0∞) * w)⁻¹ * w) = 1
  rw [← mul_left_comm ((B.card : ℝ≥0∞) * w)⁻¹, mul_comm, ENNReal.mul_inv_cancel
    (mul_ne_zero hB0 hw0) (ENNReal.mul_ne_top hBtop hwtop)]

/-- Pointwise limit of the product of scaled walk transitions divided by the scaled terminal
transition. This derives the finite-dimensional density input for the bridge invariance
principle invoked in Corwin–Hammond §6. -/
theorem tendsto_walkBridgeCellProduct {k : ℕ} (ε : ℕ → ℝ) (m : ℕ → ℕ)
    (z : ℕ → ℤ) (i : ℕ → Fin k → ℕ) (T d : ℝ) (t x : Fin k → ℝ)
    (hε : ∀ n, 0 < ε n) (hε0 : Tendsto ε atTop (𝓝 0))
    (hT : 0 < T) (hm : Tendsto (fun n => (m n : ℝ) * ε n) atTop (𝓝 T))
    (hz : Tendsto (fun n => (z n : ℝ) * Real.sqrt (ε n)) atTop (𝓝 d))
    (hp : ∀ n, Even ((m n : ℤ) + z n))
    (ht : StrictMono t) (ht0 : ∀ j, 0 < t j) (htT : ∀ j, t j < T)
    (hi : ∀ j, Tendsto (fun n => (i n j : ℝ) * ε n) atTop (𝓝 (t j))) :
    let time : ℕ → Fin (k + 2) → ℕ := fun n => Fin.cons 0 (Fin.snoc (i n) (m n))
    let site : ℕ → Fin (k + 2) → ℤ := fun n => Fin.cons 0 (Fin.snoc
      (fun j => bridgeCellSite (i n j) (Real.sqrt (ε n)) (x j)) (z n))
    let τ : Fin (k + 2) → ℝ := Fin.cons 0 (Fin.snoc t T)
    let y : Fin (k + 2) → ℝ := Fin.cons 0 (Fin.snoc x d)
    Tendsto (fun n =>
      (∏ j : Fin (k + 1), walkProbability (time n j.succ - time n j.castSucc)
        (site n j.succ - site n j.castSucc) / (2 * Real.sqrt (ε n))) /
        (walkProbability (m n) (z n) / (2 * Real.sqrt (ε n)))) atTop
      (𝓝 ((∏ j : Fin (k + 1),
        (Real.sqrt (2 * Real.pi * (τ j.succ - τ j.castSucc)))⁻¹ *
          Real.exp (-((y j.succ - y j.castSucc) ^ 2) / (2 * (τ j.succ - τ j.castSucc)))) /
        ((Real.sqrt (2 * Real.pi * T))⁻¹ * Real.exp (-(d ^ 2) / (2 * T))))) := by
  intro time site τ y
  -- Append the initial and terminal coordinates to the converging observation arrays.
  have htime (j) :
      Tendsto (fun n => (time n j : ℝ) * ε n) atTop (𝓝 (τ j)) := by
    refine Fin.cases ?_ (Fin.lastCases ?_ ?_) j
    · simp [time, τ]
    · simpa [time, τ] using hm
    · intro l
      simpa [time, τ] using hi l
  have hsite (j) :
      Tendsto (fun n => (site n j : ℝ) * Real.sqrt (ε n)) atTop (𝓝 (y j)) := by
    refine Fin.cases ?_ (Fin.lastCases ?_ ?_) j
    · simp [site, y]
    · simpa [site, y] using hz
    · intro l
      simpa [site, y] using tendsto_bridgeCellSite (fun n => i n l) ε (x l) hε hε0
  have hpar (n j) : Even ((time n j : ℤ) + site n j) := by
    refine Fin.cases ?_ (Fin.lastCases ?_ ?_) j
    · simp [time, site]
    · simpa [time, site] using hp n
    · intro l
      simp only [time, site, Fin.cons_succ, Fin.snoc_castSucc, bridgeCellSite]
      exact ⟨(i n l : ℤ) + ⌊(x l / Real.sqrt (ε n) - i n l) / 2⌋, by ring⟩
  -- Every successive limiting gap is positive, including the two endpoint gaps.
  have hsnoc : StrictMono (Fin.snoc t T) := by
    intro a b
    refine Fin.lastCases ?_ (fun a' => ?_) a <;>
      refine Fin.lastCases ?_ (fun b' => ?_) b <;> intro hab
    · exact (lt_irrefl _ hab).elim
    · exact (not_lt_of_ge (Fin.le_last _) hab).elim
    · simpa only [Fin.snoc_castSucc, Fin.snoc_last] using htT a'
    · simpa only [Fin.snoc_castSucc] using ht (Fin.castSucc_lt_castSucc_iff.mp hab)
  have hτ : StrictMono τ := by
    change StrictMono (Matrix.vecCons 0 (Fin.snoc t T))
    rw [strictMono_vecCons]
    refine ⟨?_, hsnoc⟩
    have hpos (l : Fin (k + 1)) : (0 : ℝ) < (Fin.snoc t T : Fin (k + 1) → ℝ) l := by
      refine Fin.lastCases ?_ (fun p => ?_) l
      · simpa only [Fin.snoc_last] using hT
      · simpa only [Fin.snoc_castSucc] using ht0 p
    exact hpos 0
  have hg (j : Fin (k + 1)) : 0 < τ j.succ - τ j.castSucc :=
    sub_pos.mpr (hτ (Fin.castSucc_lt_succ (i := j)))
  -- Time subtraction agrees eventually with real subtraction, and the parity differences
  -- put every increment on the period-two support of its transition.
  have hinc (j : Fin (k + 1)) :=
    (htime j.succ).sub (htime j.castSucc)
  have hord (j : Fin (k + 1)) : ∀ᶠ n in atTop, time n j.castSucc ≤ time n j.succ := by
    filter_upwards [(hinc j).eventually_const_lt (hg j)] with n hn
    by_contra! h
    have h' : (time n j.succ : ℝ) ≤ time n j.castSucc := by exact_mod_cast h.le
    linarith only [hn, mul_le_mul_of_nonneg_right h' (hε n).le]
  -- The local limit can be applied to gaps after discarding the finite prefix
  -- where their natural-number subtraction may truncate.
  have hgap (j : Fin (k + 1)) :
      Tendsto (fun n =>
        walkProbability (time n j.succ - time n j.castSucc)
          (site n j.succ - site n j.castSucc) / (2 * Real.sqrt (ε n))) atTop
        (𝓝 ((Real.sqrt (2 * Real.pi * (τ j.succ - τ j.castSucc)))⁻¹ *
          Real.exp (-((y j.succ - y j.castSucc) ^ 2) / (2 * (τ j.succ - τ j.castSucc))))) := by
    let len := fun n => if time n j.castSucc ≤ time n j.succ
      then time n j.succ - time n j.castSucc else 0
    let disp := fun n => if time n j.castSucc ≤ time n j.succ
      then site n j.succ - site n j.castSucc else 0
    have hpar' n : Even ((len n : ℤ) + disp n) := by
      by_cases h : time n j.castSucc ≤ time n j.succ
      · simp only [len, disp, ite_eq_left h, Nat.cast_sub h]
        convert (hpar n j.succ).sub (hpar n j.castSucc) using 1; ring
      · simp [len, disp, h]
    have hlen : Tendsto (fun n => (len n : ℝ) * ε n) atTop
        (𝓝 (τ j.succ - τ j.castSucc)) := by
      apply (hinc j).congr'
      filter_upwards [hord j] with n hn
      dsimp only [len]
      rw [ite_eq_left hn, Nat.cast_sub hn, sub_mul]
    have hdisp : Tendsto (fun n => (disp n : ℝ) * Real.sqrt (ε n)) atTop
        (𝓝 (y j.succ - y j.castSucc)) := by
      apply ((hsite j.succ).sub (hsite j.castSucc)).congr'
      filter_upwards [hord j] with n hn
      dsimp only [disp]
      rw [ite_eq_left hn, Int.cast_sub, sub_mul]
    apply (tendsto_walkProbability_div_two_sqrt ε len disp _ _ hε0 hpar'
      (hg j) hlen hdisp).2.congr'
    filter_upwards [hord j] with n hn
    simp only [len, disp, ite_eq_left hn]
  -- Multiply the gap limits and divide by the positive terminal heat kernel.
  exact (tendsto_finsetProd _ fun j _ => hgap j).div
    (tendsto_walkProbability_div_two_sqrt ε m z T d hε0 hp hT hm hz).2 (by positivity)

private theorem even_walkPosition_add {m i : ℕ} (e : Fin m → Bool) (hi : i ≤ m) :
    Even ((i : ℤ) + walkPosition e i) := by
  -- Count the steps preceding i and pair each step with one unit of time.
  let S := univ.filter (fun j : Fin m => j.val < i)
  have hS : S.card = i := by
    rcases hi.lt_or_eq with h | rfl
    · have he : S = Finset.Iio (⟨i, h⟩ : Fin m) := by
        ext j
        simp [S, Fin.lt_def]
      rw [he, Fin.card_Iio]
    · simp [S, Fin.is_lt]
  change Even ((i : ℤ) + ∑ j ∈ S, (if e j then (1 : ℤ) else -1))
  have hc : (i : ℤ) = ∑ _j ∈ S, (1 : ℤ) := by simp [hS]
  rw [hc, ← sum_add_distrib, even_iff_two_dvd]
  apply Finset.dvd_sum
  intro j _
  cases e j <;> simp

private theorem bridgeCellSite_eq_of_mem (i : ℕ) {a x : ℝ} (ha : 0 < a) {u : ℤ}
    (hp : Even ((i : ℤ) + u)) (hx : x ∈ Set.Ico ((u : ℝ) * a) ((u : ℝ) * a + 2 * a)) :
    bridgeCellSite i a x = u := by
  -- Write the candidate site as i + 2q and use its two cell inequalities to recover q.
  obtain ⟨v, hv⟩ := hp
  let q : ℤ := v - i
  have hu : u = (i : ℤ) + 2 * q := by dsimp [q]; omega
  have huR : (u : ℝ) = (i : ℝ) + 2 * (q : ℝ) := by exact_mod_cast hu
  have hl := (le_div_iff₀ ha).2 hx.1
  have hh : x / a < (u : ℝ) + 2 := (div_lt_iff₀ ha).2 (by linarith only [hx.2])
  have hfloor : ⌊(x / a - i) / 2⌋ = q := by
    apply Int.floor_eq_iff.mpr
    constructor <;> linarith only [huR, hl, hh]
  rw [bridgeCellSite, hfloor, ← hu]

/-- The spread density at an observation is its lattice visit probability divided by
cell volume (Corwin–Hammond §6, Lemmas 2.6–2.7 and
`walkVisitProbability_endpoint_eq_card_div`). -/
theorem walkBridgeSpreadDensity_toReal_eq {m k : ℕ} {a : ℝ} (ha : 0 < a)
    (i : Fin k → ℕ) (z : ℤ) (x : Fin k → ℝ)
    (hi : Monotone i) (him : ∀ j, i j ≤ m) :
    let time : Fin (k + 2) → ℕ := Fin.cons 0 (Fin.snoc i m)
    let site : Fin (k + 2) → ℤ :=
      Fin.cons 0 (Fin.snoc (fun j => bridgeCellSite (i j) a (x j)) z)
    (walkBridgeSpreadDensity (m := m) a i z x).toReal =
      ((∏ j : Fin (k + 1), walkProbability (time j.succ - time j.castSucc)
        (site j.succ - site j.castSucc)) / walkProbability m z) / (2 * a) ^ k := by
  intro time site
  classical
  let B := univ.filter (fun e : Fin m → Bool => walkPosition e m = z)
  let u := fun j => bridgeCellSite (i j) a (x j)
  let c := ((B.card : ℝ≥0∞) * ENNReal.ofReal (2 * a) ^ k)⁻¹
  -- A word contributes exactly when its visits match all the observation cell sites.
  have hmem (e : Fin m → Bool) :
      x ∈ bridgeVisitCell a (fun j => walkPosition e (i j)) ↔
        ∀ j, walkPosition e (i j) = u j := by
    simp only [bridgeVisitCell, Set.mem_pi, Set.mem_univ, true_implies]
    constructor
    · intro h j
      exact (bridgeCellSite_eq_of_mem (i j) ha (even_walkPosition_add e (him j)) (h j)).symm
    · intro h j
      rw [h j]
      exact mem_bridgeCellSite (i j) ha (x j)
  have hsum : walkBridgeSpreadDensity (m := m) a i z x =
      ((B.filter (fun e => ∀ j, walkPosition e (i j) = u j)).card : ℝ≥0∞) * c := by
    unfold walkBridgeSpreadDensity
    simp only [Set.indicator_apply, hmem, ← sum_filter, sum_const, nsmul_eq_mul, B, c]
  -- Count the contributing words using the accepted arbitrary-endpoint visit law.
  have hcount := walkVisitProbability_endpoint_eq_card_div m k i u z hi him
  change (∏ j : Fin (k + 1), walkProbability (time j.succ - time j.castSucc)
      (site j.succ - site j.castSucc)) / walkProbability m z =
      ((B.filter (fun e => ∀ j, walkPosition e (i j) = u j)).card : ℝ) / B.card at hcount
  rw [hsum, hcount]
  simp only [c, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_inv,
    ENNReal.toReal_pow, ENNReal.toReal_ofReal (by positivity : 0 ≤ 2 * a)]
  rw [div_div, div_eq_mul_inv]

/-- The spread density converges at every observation vector to the heat-kernel quotient
for strictly increasing interior times (Corwin–Hammond §6, Lemmas 2.6–2.7). -/
theorem tendsto_walkBridgeSpreadDensity {k : ℕ} (ε : ℕ → ℝ) (m : ℕ → ℕ)
    (z : ℕ → ℤ) (i : ℕ → Fin k → ℕ) (T d : ℝ) (t x : Fin k → ℝ)
    (hε : ∀ n, 0 < ε n) (hε0 : Tendsto ε atTop (𝓝 0))
    (hT : 0 < T) (hm : Tendsto (fun n => (m n : ℝ) * ε n) atTop (𝓝 T))
    (hz : Tendsto (fun n => (z n : ℝ) * Real.sqrt (ε n)) atTop (𝓝 d))
    (hp : ∀ n, Even ((m n : ℤ) + z n))
    (ht : StrictMono t) (ht0 : ∀ j, 0 < t j) (htT : ∀ j, t j < T)
    (hi : ∀ j, Tendsto (fun n => (i n j : ℝ) * ε n) atTop (𝓝 (t j))) :
    let τ : Fin (k + 2) → ℝ := Fin.cons 0 (Fin.snoc t T)
    let y : Fin (k + 2) → ℝ := Fin.cons 0 (Fin.snoc x d)
    Tendsto (fun n => (walkBridgeSpreadDensity (m := m n) (Real.sqrt (ε n))
      (i n) (z n) x).toReal) atTop
      (𝓝 ((∏ j : Fin (k + 1),
        (Real.sqrt (2 * Real.pi * (τ j.succ - τ j.castSucc)))⁻¹ *
          Real.exp (-((y j.succ - y j.castSucc) ^ 2) / (2 * (τ j.succ - τ j.castSucc)))) /
        ((Real.sqrt (2 * Real.pi * T))⁻¹ * Real.exp (-(d ^ 2) / (2 * T))))) := by
  intro τ y
  -- The lattice observation indices eventually respect the strict order of the limit times.
  have hmono : ∀ᶠ n in atTop, Monotone (i n) := by
    have hpairs : ∀ a b : Fin k, ∀ᶠ n in atTop, a ≤ b → i n a ≤ i n b := by
      intro a b
      rcases lt_trichotomy a b with hab | rfl | hba
      · filter_upwards [(hi a).eventually_lt (hi b) (ht hab)] with n hn _
        exact_mod_cast (lt_of_mul_lt_mul_right hn (hε n).le).le
      · exact Eventually.of_forall fun _ _ => le_rfl
      · exact Eventually.of_forall fun _ h => (not_le_of_gt hba h).elim
    exact eventually_all.2 fun a => eventually_all.2 (hpairs a)
  have hend : ∀ᶠ n in atTop, ∀ j, i n j ≤ m n := eventually_all.2 fun j => by
    filter_upwards [(hi j).eventually_lt hm (htT j)] with n hn
    exact_mod_cast (lt_of_mul_lt_mul_right hn (hε n).le).le
  -- Use the exact cell formula, distributing one cell-width factor to each gap and
  -- cancelling the extra factor against the scaled terminal transition.
  apply (tendsto_walkBridgeCellProduct ε m z i T d t x hε hε0 hT hm hz hp ht ht0 htT hi).congr'
  filter_upwards [hmono, hend] with n hmn hen
  rw [walkBridgeSpreadDensity_toReal_eq (Real.sqrt_pos.2 (hε n)) _ _ _ hmn hen]
  rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_succ]
  have hw : 2 * Real.sqrt (ε n) ≠ 0 := mul_ne_zero (by norm_num) (Real.sqrt_pos.2 (hε n)).ne'
  generalize 2 * Real.sqrt (ε n) = w at hw ⊢
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
  have hc (a b : ℝ) : w⁻¹ * a * (w * b) = b * a := by
    calc
      _ = (w * w⁻¹) * (b * a) := by ac_rfl
      _ = _ := by rw [mul_inv_cancel₀ hw, one_mul]
  rw [mul_assoc, hc, mul_assoc]
/-- The spread bridge density is measurable (Corwin–Hammond §6, Lemmas 2.6–2.7). -/
theorem measurable_walkBridgeSpreadDensity {m k : ℕ} (a : ℝ) (i : Fin k → ℕ) (z : ℤ) :
    Measurable (walkBridgeSpreadDensity (m := m) a i z) := by
  -- The density is a finite sum of constant multiples of measurable cell indicators.
  unfold walkBridgeSpreadDensity
  exact Finset.measurable_sum _ fun e _ =>
    measurable_const.indicator (measurableSet_bridgeVisitCell a (fun j => walkPosition e (i j)))

/-- Spreading visits within a product cell moves the observation vector by at most
one cell width in the supremum metric (Corwin–Hammond §6, Lemmas 2.6–2.7). -/
theorem dist_le_of_mem_bridgeVisitCell {k : ℕ} {a : ℝ} (ha : 0 ≤ a)
    {u : Fin k → ℤ} {x : Fin k → ℝ} (hx : x ∈ bridgeVisitCell a u) :
    dist x (fun j => (u j : ℝ) * a) ≤ 2 * a := by
  -- Take the supremum of the coordinate bounds from the two ends of each interval.
  apply (dist_pi_le_iff (by positivity : 0 ≤ 2 * a)).2
  intro j
  have hj := hx j (Set.mem_univ j)
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hj.1)]
  linarith only [hj.2]

/-- The scaled parity-cell site map is measurable
(Corwin–Hammond §6, Lemmas 2.6–2.7). -/
theorem measurable_scaled_bridgeCellSite {k : ℕ} (a : ℝ) (i : Fin k → ℕ) :
    Measurable (fun x : Fin k → ℝ => fun j : Fin k =>
      (bridgeCellSite (i j) a (x j) : ℝ) * a) := by
  -- Take a measurable floor in each coordinate and apply the affine lattice scaling.
  apply Measurable.of_eval
  intro j
  have hj : Measurable (fun x : Fin k → ℝ => x j) := measurable_pi_apply j
  have hf : Measurable (fun x : Fin k → ℝ => ⌊(x j / a - i j) / 2⌋) :=
    Int.measurable_floor.comp (((hj.div_const a).sub_const (i j : ℝ)).div_const 2)
  simp only [bridgeCellSite, Int.cast_add, Int.cast_natCast, Int.cast_mul, Int.cast_ofNat]
  exact (measurable_const.add (((measurable_of_countable (f := fun b : ℤ => (b : ℝ))).comp
    hf).const_mul 2)).mul_const a

/-- Rounding the spread vector back to the corresponding parity sites recovers
the uniform average over actual endpoint-constrained words
(Corwin–Hammond §6, Lemmas 2.6–2.7). -/
theorem lintegral_round_walkBridgeSpreadDensity {m k : ℕ} {a : ℝ} (ha : 0 < a)
    (i : Fin k → ℕ) (z : ℤ) (him : ∀ j, i j ≤ m)
    (φ : (Fin k → ℝ) → ℝ≥0∞) (hφ : Measurable φ) :
    (∫⁻ x, φ (fun j => (bridgeCellSite (i j) a (x j) : ℝ) * a) *
      walkBridgeSpreadDensity (m := m) a i z x) =
      ∑ e ∈ univ.filter (fun e : Fin m → Bool => walkPosition e m = z),
        φ (fun j => (walkPosition e (i j) : ℝ) * a) *
          ((↑((univ.filter (fun e : Fin m → Bool => walkPosition e m = z)).card) : ℝ≥0∞)⁻¹) := by
  classical
  let B := univ.filter (fun e : Fin m → Bool => walkPosition e m = z)
  let w := ENNReal.ofReal (2 * a) ^ k
  let c := ((B.card : ℝ≥0∞) * w)⁻¹
  let u := fun (e : Fin m → Bool) j => walkPosition e (i j)
  let r := fun (x : Fin k → ℝ) j => (bridgeCellSite (i j) a (x j) : ℝ) * a
  -- Distribute the test over the finite mixture of cell indicators.
  change (∫⁻ x, φ (r x) * ∑ e ∈ B, (bridgeVisitCell a (u e)).indicator (fun _ => c) x) = _
  simp_rw [mul_sum]
  have hm : ∀ e ∈ B, Measurable (fun x => φ (r x) *
      (bridgeVisitCell a (u e)).indicator (fun _ => c) x) := fun e _ =>
    (hφ.comp (measurable_scaled_bridgeCellSite a i)).mul
      (measurable_const.indicator (measurableSet_bridgeVisitCell a (u e)))
  rw [lintegral_finsetSum B hm]
  apply sum_congr rfl
  intro e _
  -- Within a word's cell, rounding gives that word's observation vector exactly.
  have heval (x) : φ (r x) * (bridgeVisitCell a (u e)).indicator (fun _ => c) x =
      (bridgeVisitCell a (u e)).indicator
        (fun _ => φ (fun j => (u e j : ℝ) * a) * c) x := by
    by_cases hx : x ∈ bridgeVisitCell a (u e)
    · have hr : r x = fun j => (u e j : ℝ) * a := by
        funext j
        have hsite := bridgeCellSite_eq_of_mem (i j) ha
          (even_walkPosition_add e (him j)) (hx j (Set.mem_univ j))
        simp only [r, u] at *
        rw [hsite]
      rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, hr]
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, mul_zero]
  simp_rw [heval]
  rw [lintegral_indicator_const (measurableSet_bridgeVisitCell a (u e)), volume_bridgeVisitCell]
  change (φ _ * c) * w = φ _ * (B.card : ℝ≥0∞)⁻¹
  -- Cell volume cancels its density normalization.
  have hw0 : w ≠ 0 := pow_ne_zero _ (ne_of_gt (ENNReal.ofReal_pos.mpr (by positivity)))
  have hwtop : w ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  rw [mul_assoc, show c * w = (B.card : ℝ≥0∞)⁻¹ by
    dsimp only [c]
    rw [ENNReal.mul_inv (Or.inr hwtop) (Or.inr hw0), mul_assoc,
      ENNReal.inv_mul_cancel hw0 hwtop, mul_one]]

/-- Rounding a spread observation moves it by at most one parity-cell width
(Corwin–Hammond §6, Lemmas 2.6–2.7). -/
theorem dist_scaled_bridgeCellSite_le {k : ℕ} {a : ℝ} (ha : 0 < a)
    (i : Fin k → ℕ) (x : Fin k → ℝ) :
    dist x (fun j => (bridgeCellSite (i j) a (x j) : ℝ) * a) ≤ 2 * a := by
  -- Each observation belongs to the product cell based at its rounded sites.
  apply dist_le_of_mem_bridgeVisitCell ha.le
  intro j _
  exact mem_bridgeCellSite (i j) ha (x j)

end RandomWalk
