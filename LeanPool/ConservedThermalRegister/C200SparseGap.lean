/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import LeanPool.ConservedThermalRegister.C200SparsePath

/-! # Sparse Gap -/

@[expose] public section

namespace C200.Physical.Patch
open Finset
open scoped ENNReal
noncomputable section

/-- Spatially bounded integer displacements form a finite box of exactly 31^L offsets. -/
def offset {L : ℕ} (b : Fin L → Fin 31) : Fin L → ℤ := fun j => (b j).val - 15

/-- An actual intermediate state no further than 15 from x is one of these translates. -/
theorem in_offset {L : ℕ} (x y : Fin L → ℤ) (h : ∀ j, |(y j : ℝ) - (x j : ℝ)| ≤ 15) :
    ∃ b : Fin L → Fin 31, y = x + offset b :=
  by
  have hz (j : Fin L) : |y j - x j| ≤ (15 : ℤ) := by exact_mod_cast h j
  let b (j : Fin L) : Fin 31 := ⟨(y j - x j + 15).toNat, by have h := abs_le.mp (hz j); omega⟩
  refine ⟨b, ?_⟩; funext j; change y j = x j + ((b j).val - 15 : ℤ)
  dsimp [b]; have h := abs_le.mp (hz j); omega

/-- Countable canonical-path congestion: any start-dependent choice of a
state within 15/site increases a complete nonnegative lattice sum by at
most 31^L. No finite-state truncation, injectivity assumption, or uniform
probability hypothesis is used. -/
theorem local_congestion {L : ℕ} (V : (Fin L → ℤ) → (Fin L → ℤ))
    (h : ∀ x j, |((V x j : ℤ) : ℝ) - (x j : ℝ)| ≤ 15) (F : (Fin L → ℤ) → ℝ≥0∞) :
    (∑' x, F (V x)) ≤ (31 : ℝ≥0∞) ^ L * ∑' y, F y := by
  classical
    calc
    _ ≤ ∑' x, ∑' b : Fin L → Fin 31, F (x + offset b) :=
      by
      apply tsum_le_tsum; intro x; obtain ⟨b, eqv⟩ := in_offset x (V x) (h x)
      change F (V x) ≤ ∑' b : Fin L → Fin 31, F (x + offset b); rw [eqv];
      exact le_tsum (fun b => F (x + offset b)) b
    _ = ∑' b : Fin L → Fin 31, ∑' x, F (x + offset b) := tsum_comm
    _ = ∑' _b : Fin L → Fin 31, ∑' x, F x := by
      apply tsum_congr; intro b
      exact (Equiv.addRight (offset b)).tsum_eq F
    _ = _ := by simp [tsum_fintype, nsmul_eq_mul]

/-- The squared total change of any real test function over a path of K
elementary steps is bounded by K times its sum of squared edge differences. -/
theorem telescoping_sq (K : ℕ) (g : ℕ → ℝ) :
    (g K - g 0) ^ 2 ≤ K * (∑ t ∈ range K, (g (t + 1) - g t) ^ 2) :=
  by
  have h := sum_mul_sq_le_sq_mul_sq (range K) (fun _ => (1 : ℝ)) (fun t => g (t + 1) - g t)
  simpa only [one_mul, one_pow, sum_const, card_range, nsmul_one, sum_range_sub g K] using h
end
end C200.Physical.Patch

namespace C200.Physical.Patch
open Finset
open scoped ENNReal
noncomputable section

/-- Unordered Metropolis endpoint conductance, with no attempt-frequency prefactor. -/
def edgeMass {Ω : Type*} (w : Ω → ℝ≥0∞) (x y : Ω) :=
  min (w x) (w y)

/-- Nonnegative squared difference for a real test function on the integer lattice. -/
def grad {Ω : Type*} (f : Ω → ℝ) (x y : Ω) : ℝ≥0∞ :=
  ENNReal.ofReal ((f y - f x) ^ 2)

/-- Actual one-edge quadratic form density using the lower of its endpoint Gibbs masses. -/
def edge {Ω : Type*} (w : Ω → ℝ≥0∞) (f : Ω → ℝ) (x y : Ω) :=
  edgeMass w x y * grad f x y

/-- Sum over the two true orientations of every sparse generator, at the given starting state.
-/
def sparseDensity (n : ℕ) (w : (Fin (n + 3) → ℤ) → ℝ≥0∞) (f : (Fin (n + 3) → ℤ) → ℝ)
    (x : Fin (n + 3) → ℤ) : ℝ≥0∞ :=
  ∑ i : Column n, (edge w f x (x + matrix n i) + edge w f x (x - matrix n i))

/-- A genuine quadratic energy barrier gives the corresponding mass lower bound
for any intermediate state under the exact full product Gibbs distribution. -/
theorem mass_barrier {L : ℕ} (u : ℝ) {T : ℝ} (hT : 0 < T) (x y v : Fin L → ℤ)
    (hv : latticeEnergy u v ≤ max (latticeEnergy u x) (latticeEnergy u y) + 225 * L) :
    ee (-(225 * L) / (2 * T)) * edgeMass (gibbsProduct u T) x y ≤ gibbsProduct u T v :=
  by
  have go (z : Fin L → ℤ)
    (mz : max (latticeEnergy u x) (latticeEnergy u y) = latticeEnergy u z) :
    ee (-(225 * L) / (2 * T)) * gibbsProduct u T z ≤ gibbsProduct u T v :=
    by
    rw [gaussian_atom u hT z, gaussian_atom u hT v, ← mul_assoc, ← ee_add]
    apply mul_le_mul_left; apply ENNReal.ofReal_le_ofReal; apply Real.exp_le_exp.mpr
    rw [← add_div]; apply div_le_div_of_nonneg_right _ (by
    positivity); rw [mz] at hv
    linarith
  rcases le_total (latticeEnergy u x) (latticeEnergy u y) with h | h
  · exact (mul_le_mul_right (min_le_right _ _) _).trans (go _ (max_eq_right h))
  · exact (mul_le_mul_right (min_le_left _ _) _).trans (go _ (max_eq_left h))

/-- A single lawful signed sparse edge (or no move) is dominated by the physical
sum of both orientations; the case of zero displacement has zero gradient. -/
theorem step_density (n : ℕ) (w : (Fin (n + 3) → ℤ) → ℝ≥0∞) (f : (Fin (n + 3) → ℤ) → ℝ)
    (x y : Fin (n + 3) → ℤ) (i : Column n) (b : ℤ) (hb : b = 0 ∨ b = 1 ∨ b = -1)
    (h : ∀ j, y j - x j = b * matrix n i j) : edge w f x y ≤ sparseDensity n w f x :=
  by
  have bound :=
    Finset.single_le_sum (f := fun j : Column n =>
      edge w f x (x + matrix n j) + edge w f x (x - matrix n j)) (fun _ _ => zero_le)
      (mem_univ i)
  rcases hb with rfl | rfl | rfl
  · have e : y = x := by funext j; have := h j; simp only [zero_mul] at this; omega
    simp [e, edge, grad]
  · have e : y = x + matrix n i := by
      funext j; have := h j; change y j = x j + matrix n i j
      linarith
    rw [e]; exact (le_self_add.trans bound)
  · have e : y = x - matrix n i := by
      funext j; have := h j; change y j = x j - matrix n i j
      linarith
    rw [e]; exact (le_add_self.trans bound)

/-- ENNReal telescoping inequality on arbitrary real test functions, with
a finite categorical timeslot for every elementary sparse transition. -/
theorem grad_tel {Ω : Type*} (K : ℕ) (f : Ω → ℝ) (v : ℕ → Ω) :
    grad f (v 0) (v K) ≤ (K : ℝ≥0∞) * (∑' t : Fin K, grad f (v t.val) (v (t.val + 1))) :=
  by
  have h := ENNReal.ofReal_le_ofReal (telescoping_sq K (fun t => f (v t)))
  rw [ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)] at h
  rw [tsum_fintype, Fin.sum_univ_eq_sum_range (fun t => grad f (v t) (v (t + 1)))];
  simpa [grad] using h

/-- Pointwise Dirichlet comparison along one path. Only its lower endpoint
masses and its unweighted telescoping differences enter. -/
theorem path_form {Ω : Type*} (K : ℕ) (w : Ω → ℝ≥0∞) (f : Ω → ℝ) (v : ℕ → Ω)
    (B : ℝ≥0∞) (F : Ω → ℝ≥0∞)
    (hw : ∀ t : ℕ, t ≤ K → B * edgeMass w (v 0) (v K) ≤ w (v t))
    (hd : ∀ t : Fin K, edge w f (v t.val) (v (t.val + 1)) ≤ F (v t.val)) :
    B * edge w f (v 0) (v K) ≤ (K : ℝ≥0∞) * ∑' t : Fin K, F (v t.val) := by
  let W := B*edgeMass w (v 0) (v K)
  have he (t : Fin K) : W≤edgeMass w (v t.val) (v (t.val+1)) :=
    le_min (hw _ t.isLt.le) (hw _ t.isLt)
  calc
    _ = W*grad f (v 0) (v K) := by simp [W,edge,mul_assoc]
    _ ≤ W*((K:ℝ≥0∞)*∑' t : Fin K,grad f (v t.val) (v (t.val+1))) :=
      mul_le_mul_right (grad_tel K f v) _
    _ = (K : ℝ≥0∞) * ∑' t : Fin K, W * grad f (v t.val) (v (t.val + 1)) := by
      rw [ENNReal.tsum_mul_left]
      ac_rfl
    _ ≤ _ := by
      gcongr with t
      exact (mul_le_mul_left (he t) _).trans (hd t)
end
end C200.Physical.Patch

namespace C200.Physical.Patch
open Finset
open scoped ENNReal
noncomputable section

/-- Every single dry coordinate's complete nearest-neighbour Metropolis form
is bounded by the full native sparse-generator form on the unbounded patch.
Written without division so the comparison remains valid for infinite test forms.
The relaxation exponent here is linear, not quadratic, in the dry spacing. -/
theorem native_patch_dirichlet (n : ℕ) (j0 : Fin (n + 1)) (u : ℝ) {T : ℝ} (hT : 0 < T)
    (f : (Fin (n + 3) → ℤ) → ℝ) :
    let e := fun j : Fin (n + 3) => delta j.val (j0.val + 2)
    let π := gibbsProduct (m := n + 3) u T
    ee (-(225 * (n + 3 : ℕ)) / (2 * T)) * (∑' x, edge π f x (x + e)) ≤
      (ticks n : ℝ≥0∞) ^ 2 * (31 : ℝ≥0∞) ^ (n + 3) * (∑' y, sparseDensity n π f y) := by
  classical
  let K := ticks n
  let e := fun j : Fin (n+3) => delta j.val (j0.val+2)
  let π := gibbsProduct (m:=n+3) u T
  let B := ee (-(225*(n+3:ℕ))/(2*T))
  let F := sparseDensity n π f
  choose v v0 vend step bar using native_patch_path n j0 u
  have bx (t : Fin K) (x : Fin (n+3)→ℤ) (j : Fin (n+3)) :
      |(v x t.val j:ℝ)-(x j:ℝ)|≤15 := (bar x t.val t.isLt.le).1 j
  have point (x : Fin (n+3)→ℤ) : B*edge π f x (x+e)≤(K:ℝ≥0∞)*∑' t:Fin K,F (v x t.val) := by
    have bd (t : ℕ) (ht : t≤K) : B*edgeMass π (v x 0) (v x K)≤π (v x t) := by
      rw [v0 x,vend x];exact mass_barrier u hT x (x+e) (v x t) (bar x t ht).2
    have ed (t : Fin K) : edge π f (v x t.val) (v x (t.val+1))≤F (v x t.val) := by
      obtain ⟨i,b,hb,h⟩ := step x t.val t.isLt
      exact step_density n π f _ _ i b hb h
    have h := path_form K π f (v x) B F bd ed
    rwa [v0 x,vend x] at h
  calc
    _ = ∑' x, B*edge π f x (x+e) := ENNReal.tsum_mul_left.symm
    _ ≤ ∑' x, (K:ℝ≥0∞)* ∑' t : Fin K, F (v x t.val) := tsum_le_tsum point
    _ = (K:ℝ≥0∞)* ∑' t : Fin K,∑' x,F (v x t.val) := by rw [ENNReal.tsum_mul_left,tsum_comm]
    _ ≤ (K:ℝ≥0∞)*∑' _t : Fin K, (31:ℝ≥0∞)^(n+3)*∑' y,F y := by
      gcongr with t;exact local_congestion (fun x => v x t.val) (bx t) F
    _ = _ := by simp [tsum_fintype,nsmul_eq_mul,pow_two,K,F,π];ac_rfl
end
end C200.Physical.Patch

namespace C200.Physical.Patch
open Finset
open scoped ENNReal
noncomputable section

/-- Weighted square splitting without optimization: deposits most of a
difference on the previous value when the outward density ratio is close to 1. -/
theorem young_step (a b : ℝ) {s : ℝ} (hs : 0 < s) :
    (a + b) ^ 2 ≤ (1 + s) * a ^ 2 + (1 + 1 / s) * b ^ 2 :=
  by
  have p : 1 / s * s = 1 := by field_simp
  have h := sq_nonneg (s * a - b)
  have d : 0 ≤ (s * a - b) ^ 2 / s := div_nonneg h hs.le
  field_simp [hs.ne'] at d ⊢
  nlinarith [sq_nonneg (s * a - b)]

/-- Centered cumulative variance on a half-line with a geometrically decreasing
tail. The first edge is deliberately free of any strict ratio requirement. -/
theorem hardy_finite (w g : ℕ → ℝ) (hw : ∀ i, 0 ≤ w i) {r : ℝ} (hr : 0 < r) (hr1 : r < 1)
    (ratio : ∀ i : ℕ, w (i + 2) ≤ r * w (i + 1)) (N : ℕ) :
    let s := (1 - r) / (2 * r)
    (1 - r * (1 + s)) * ∑ i ∈ range N, w (i + 1) * (g (i + 1) - g 0) ^ 2 ≤
      (1 + 1 / s) * ∑ i ∈ range N, w (i + 1) * (g (i + 1) - g i) ^ 2 :=
  by
  let s := (1 - r) / (2 * r)
  have hs : 0 < s := div_pos (by linarith) (by positivity)
  let V (i : ℕ) := w (i + 1) * (g (i + 1) - g 0) ^ 2
  let D (i : ℕ) := w (i + 1) * (g (i + 1) - g i) ^ 2
  let prev (i : ℕ) := if i = 0 then 0 else V (i - 1)
  have st (i : ℕ) : V i ≤ r * (1 + s) * prev i + (1 + 1 / s) * D i := by
    cases i with
    |
      zero =>
      have h :=
        mul_nonneg (le_of_lt (one_div_pos.mpr hs)) (mul_nonneg (hw 1) (sq_nonneg (g 1 - g 0)))
      simp only [prev, ite_true, mul_zero, zero_add, V, D]; linarith
    | succ i =>
      have h := young_step (g (i + 1) - g 0) (g (i + 2) - g (i + 1)) hs
      rw [show g (i + 1) - g 0 + (g (i + 2) - g (i + 1)) = g (i + 2) - g 0 by ring] at h
      have h₁ := mul_le_mul_of_nonneg_left h (hw (i + 2))
      have h₂ :=
        mul_le_mul_of_nonneg_right (ratio i)
          (mul_nonneg (by positivity : 0 ≤ 1 + s) (sq_nonneg (g (i + 1) - g 0)))
      simp only [V, D, prev, Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel] at *
      linarith
  have shift : ∑ i ∈ range N, prev i ≤ ∑ i ∈ range N, V i := by
    cases N with
    | zero => simp
    | succ N =>
      rw [sum_range_succ' prev, sum_range_succ V]
      simpa [prev] using (mul_nonneg (hw (N + 1)) (sq_nonneg (g (N + 1) - g 0)))
  have all := sum_le_sum (s := range N) (fun i _ => st i)
  rw [sum_add_distrib, ← mul_sum, ← mul_sum] at all
  have h := mul_le_mul_of_nonneg_left shift (by positivity : 0 ≤ r * (1 + s))
  change (1 - r * (1 + s)) * ∑ i ∈ range N, V i ≤ (1 + 1 / s) * ∑ i ∈ range N, D i
  linarith

/-- Dimension-one coercivity constants for outward Metropolis edges. -/
def hardyFactor (r : ℝ) :=
  (1 + 1 / ((1 - r) / (2 * r))) / (1 - r * (1 + (1 - r) / (2 * r)))

/-- The coefficient derived from the geometric outward ratio is strictly finite and positive.
-/
theorem hardy_pos {r : ℝ} (h0 : 0 < r) (h1 : r < 1) : 0 < hardyFactor r :=
  by
  have h : r * ((1 - r) / (2 * r)) = (1 - r) / 2 := by field_simp
  unfold hardyFactor; apply div_pos
  · positivity
  · rw [mul_add, mul_one, h]; linarith

/-- Full unbounded one-sided Poincaré bound including test functions that do
not have finite Dirichlet energy, by supremizing finite nonnegative sums. -/
theorem hardy_halfline (w g : ℕ → ℝ) (hw : ∀ i, 0 ≤ w i) {r : ℝ} (hr : 0 < r) (hr1 : r < 1)
    (ratio : ∀ i : ℕ, w (i + 2) ≤ r * w (i + 1)) :
    (∑' i : ℕ, ENNReal.ofReal (w (i + 1) * (g (i + 1) - g 0) ^ 2)) ≤
      ENNReal.ofReal (hardyFactor r) *
        ∑' i : ℕ, ENNReal.ofReal (w (i + 1) * (g (i + 1) - g i) ^ 2) :=
  by
  have h : r * ((1 - r) / (2 * r)) = (1 - r) / 2 := by field_simp
  have den : 0 < 1 - r * (1 + (1 - r) / (2 * r)) := by rw [mul_add, mul_one, h]; linarith
  rw [ENNReal.tsum_eq_iSup_nat]; apply iSup_le; intro N
  let v (i : ℕ) := w (i + 1) * (g (i + 1) - g 0) ^ 2
  let D (i : ℕ) := w (i + 1) * (g (i + 1) - g i) ^ 2
  have hn (i : ℕ) : 0 ≤ v i := mul_nonneg (hw _) (sq_nonneg _)
  have hd (i : ℕ) : 0 ≤ D i := mul_nonneg (hw _) (sq_nonneg _)
  have b := hardy_finite w g hw hr hr1 ratio N
  have c : (∑ i ∈ range N, v i) ≤ hardyFactor r * (∑ i ∈ range N, D i) := by
    unfold hardyFactor; rw [div_mul_eq_mul_div, le_div_iff₀ den];
    simpa [v, D, mul_comm] using b
  have c' := ENNReal.ofReal_le_ofReal c
  rw [ENNReal.ofReal_mul (hardy_pos hr hr1).le,
    ENNReal.ofReal_sum_of_nonneg (fun i _ => hn i),
    ENNReal.ofReal_sum_of_nonneg (fun i _ => hd i)] at c'
  exact
    c'.trans (mul_le_mul_right (sum_le_tsum (f := fun i => ENNReal.ofReal (D i)) (range N)) _)
end
end C200.Physical.Patch

namespace C200.Physical.Patch
open Finset
open scoped ENNReal
noncomputable section

/-- An exact nearest integer to the real center: a tie is rounded upwards. -/
def center (u : ℝ) :=
  ⌊u + 1 / 2⌋
/-- The two orientations of the integer lattice as rays from its true central mode. -/
def ray (k : ℤ) (plus : Bool) (i : ℕ) : ℤ :=
  if plus then k + i else k - i
/-- The centered normalized real site mass, before embedding in ENNReal. -/
def siteWeight (u T : ℝ) (z : ℤ) : ℝ :=
  boltzmann u T z / ∑' y, boltzmann u T y
/-- Beyond the first step, both outward tails lose at least this fixed factor. -/
def tailR (T : ℝ) :=
  Real.exp (-1 / T)

theorem center_error (u : ℝ) : |((center u : ℤ) : ℝ) - u| ≤ 1 / 2 :=
  by
  have h := Int.floor_le (u + 1 / 2); have h' := Int.lt_floor_add_one (u + 1 / 2)
  unfold center; rw [abs_le]; constructor <;> linarith

/-- Gain in the exact quadratic site potential after one outward step; it is
nonnegative at the central edge, at least 2 starting one site out. -/
theorem ray_energy (u : ℝ) (b : Bool) (i : ℕ) :
    2 * (i : ℝ) ≤
      ((ray (center u) b (i + 1) : ℝ) - u) ^ 2 - ((ray (center u) b i : ℝ) - u) ^ 2 :=
  by
  have h := abs_le.mp (center_error u)
  cases b <;> simp [ray] <;> nlinarith

/-- Actual normalized Gibbs site weights along both rays decrease immediately
and decrease by a strict uniform geometric factor after the central edge. -/
theorem site_ratio (u : ℝ) {T : ℝ} (hT : 0 < T) (b : Bool) (i : ℕ) :
    let w := fun j : ℕ => siteWeight u T (ray (center u) b j)
    w (i + 1) ≤ w i ∧ w (i + 2) ≤ tailR T * w (i + 1) :=
  by
  have Z := (partition_pos u hT).le
  constructor
  · apply div_le_div_of_nonneg_right _ Z; apply Real.exp_le_exp.mpr;
    apply div_le_div_of_nonneg_right _ (by positivity)
    have h := ray_energy u b i; linarith [show 0 ≤ (i : ℝ) by positivity]
  · change _ / _ ≤ Real.exp (-1 / T) * (Real.exp _ / _)
    rw [← mul_div_assoc, ← Real.exp_add]; apply div_le_div_of_nonneg_right _ Z
    unfold boltzmann; apply Real.exp_le_exp.mpr
    have hh := ray_energy u b (i + 1); push_cast at hh
    apply (div_le_iff₀ (by positivity : 0 < 2 * T)).mpr
    have h :
      (-1 / T + (-((ray (center u) b (i + 1) : ℝ) - u) ^ 2) / (2 * T)) * (2 * T) =
        -2 - ((ray (center u) b (i + 1) : ℝ) - u) ^ 2 :=
      by field_simp; ring
    rw [h]; linarith [show 0 ≤ (i : ℝ) by positivity]

/-- Change variables on the complete integer lattice and split at the central
site. The positive branch includes the mode, the negative branch does not. -/
theorem split_at (k : ℤ) (F : ℤ → ℝ≥0∞) :
    (∑' z : ℤ, F z) = (∑' i : ℕ, F (k + (i : ℤ))) + ∑' i : ℕ, F (k - (i + 1 : ℕ)) :=
  by
  let S := fun (z : ℤ) => F (z + k)
  have h := tsum_nat_add_neg_add_one (f := S) CompleteLattice.summable
  have all := (Equiv.addRight k).tsum_eq F
  rw [← all]; change (∑' z : ℤ, S z) = _; rw [← h]; rw [tsum_add]; apply congrArg₂ (· + ·)
  · apply tsum_congr; intro i; dsimp [S]; rw [add_comm]
  · apply tsum_congr; intro i; dsimp [S]; congr 1; ring

/-- An integer coordinate's real test function pinned at the central mode has
finite coercive constant against the genuine one-site Metropolis energy,
without a box cutoff or any assumptions on f. -/
theorem gaussian_site_poincare (u : ℝ) {T : ℝ} (hT : 0 < T) (f : ℤ → ℝ) :
    (∑' z : ℤ, thermalSite u T z * grad f (center u) z) ≤
      ENNReal.ofReal (hardyFactor (tailR T)) * ∑' z : ℤ, edge (thermalSite u T) f z (z + 1) :=
  by
  let k := center u
  let w := siteWeight u T
  have hw (z : ℤ) : 0 ≤ w z := div_nonneg (Real.exp_pos _).le (partition_pos u hT).le
  have hr : 0 < tailR T := Real.exp_pos _
  have hr1 : tailR T < 1 := Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by norm_num) hT)
  let W (z : ℤ) := thermalSite u T z * grad f k z
  let edgeAt (z : ℤ) := edge (thermalSite u T) f z (z + 1)
  let C := ENNReal.ofReal (hardyFactor (tailR T))
  have half (b : Bool) :
    (∑' i : ℕ, W (ray k b (i + 1))) ≤
      C * ∑' i : ℕ, edge (thermalSite u T) f (ray k b i) (ray k b (i + 1)) :=
    by
    have hh :=
      hardy_halfline (fun i => w (ray k b i)) (fun i => f (ray k b i)) (fun i => hw _) hr hr1
        (fun i => (site_ratio u hT b i).2)
    have m (i : ℕ) : thermalSite u T (ray k b (i + 1)) ≤ thermalSite u T (ray k b i) :=
      ENNReal.ofReal_le_ofReal (site_ratio u hT b i).1
    have zero : ray k b 0 = k := by cases b <;> simp [ray]
    rw [zero] at hh
    have split (z : ℤ) (a : ℝ) :
      ENNReal.ofReal (w z * a) = thermalSite u T z * ENNReal.ofReal a :=
      ENNReal.ofReal_mul (hw z)
    simp_rw [split] at hh
    simp only [W, edge, edgeMass, grad]; simp_rw [min_eq_right (m _)]; exact hh
  have wk : W k = 0 := by simp [W, grad]
  have right : (∑' i : ℕ, W (k + ((i + 1 : ℕ) : ℤ))) ≤ C * ∑' i : ℕ, edgeAt (k + i) := by
    simpa [ray, edgeAt, add_assoc] using half true
  have left :
    (∑' i : ℕ, W (k - ((i + 1 : ℕ) : ℤ))) ≤ C * ∑' i : ℕ, edgeAt (k - ((i + 1 : ℕ) : ℤ)) :=
    by
    have heq (i : ℕ) :
      edge (thermalSite u T) f (k - (i : ℤ)) (k - ((i + 1 : ℕ) : ℤ)) =
        edgeAt (k - ((i + 1 : ℕ) : ℤ)) :=
      by
      have z : k - ((i + 1 : ℕ) : ℤ) + 1 = k - (i : ℤ) := by omega
      simp only [edgeAt, z, edge, edgeMass, grad]; rw [min_comm]; congr 2; ring
    simpa only [ray, Bool.false_eq_true, ite_false, heq] using half false
  change (∑' z : ℤ, W z) ≤ C * ∑' z : ℤ, edgeAt z
  rw [split_at k W,
    tsum_eq_zero_add' (f := fun n : ℕ => W (k + (n : ℤ))) CompleteLattice.summable,
    split_at k edgeAt, mul_add];
  simp only [Nat.cast_zero, add_zero, wk, zero_add]
  exact add_le_add right left
end
end C200.Physical.Patch

namespace C200.Physical.Patch
open Finset
open scoped ENNReal
noncomputable section

/-- Additivity of a nonnegative expectation, including unbounded test functions. -/
theorem avg_add {A : Type*} (μ f g : A → ℝ≥0∞) :
    eavg μ (fun a => f a + g a) = eavg μ f + eavg μ g := by simp [eavg, mul_add, tsum_add]

/-- Constants factor out of a nonnegative expectation of possibly infinite tests. -/
theorem avg_scale {A : Type*} (μ f : A → ℝ≥0∞) (c : ℝ≥0∞) :
    eavg μ (fun a => c * f a) = c * eavg μ f := by
  simp only [eavg, mul_left_comm, ENNReal.tsum_mul_left]

/-- Equality of pointwise integrands implies equality of nonnegative expectations. -/
theorem avg_cong {A : Type*} (μ : A → ℝ≥0∞) {f g : A → ℝ≥0∞} (h : ∀ a, f a = g a) :
    eavg μ f = eavg μ g :=
  congrArg _ (funext h)

/-- Independent iterated expectations can be exchanged without integrability. -/
theorem avg_swap {A B : Type*} (μ : A → ℝ≥0∞) (ν : B → ℝ≥0∞) (F : A → B → ℝ≥0∞) :
    eavg μ (fun a => eavg ν (F a)) = eavg ν (fun b => eavg μ (fun a => F a b)) :=
  by
  simp only [eavg, ← ENNReal.tsum_mul_left]; rw [tsum_comm]; apply tsum_congr; intro b
  apply tsum_congr; intro a; ac_rfl

/-- A probability law integrates a constant exactly, including infinity. -/
theorem avg_const {A : Type*} (μ : A → ℝ≥0∞) (hμ : ∑' a, μ a = 1) (c : ℝ≥0∞) :
    eavg μ (fun _ => c) = c := by simp [eavg, ENNReal.tsum_mul_right, hμ]

/-- Monotonicity of unbounded, positively weighted expectation. -/
theorem avg_mono {A : Type*} (μ : A → ℝ≥0∞) {f g : A → ℝ≥0∞} (h : ∀ x, f x ≤ g x) :
    eavg μ f ≤ eavg μ g :=
  tsum_le_tsum (fun x => mul_le_mul_right (h x) (μ x))

/-- Squared diagonal differences on a real rectangle are controlled by its four
coordinate edges with coefficient one. Their difference is precisely the
squared mixed difference, which makes product tensorization dimension-free. -/
theorem rect_sq (a b c d : ℝ) :
    ENNReal.ofReal ((a - d) ^ 2) + ENNReal.ofReal ((b - c) ^ 2) ≤
      (ENNReal.ofReal ((a - b) ^ 2) + ENNReal.ofReal ((c - d) ^ 2)) +
        (ENNReal.ofReal ((a - c) ^ 2) + ENNReal.ofReal ((b - d) ^ 2)) :=
  by
  rw [← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _), ←
    ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _), ←
    ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _), ←
    ENNReal.ofReal_add (add_nonneg (sq_nonneg _) (sq_nonneg _))
      (add_nonneg (sq_nonneg _) (sq_nonneg _))]
  exact ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg (a - b - c + d)])

/-- Twice variance, defined with two independent samples. This definition needs
no subtractions of possibly infinite expectations. -/
def spread {A : Type*} (μ : A → ℝ≥0∞) (f : A → ℝ) :=
  eavg μ (fun a => eavg μ (fun b => ENNReal.ofReal ((f a - f b) ^ 2)))

/-- The symmetric squared differences on two independent coordinates tensorize
with coefficient exactly one, not the number of coordinates. -/
theorem two_factor (A B : Type*) (μ : A → ℝ≥0∞) (ν : B → ℝ≥0∞) (hμ : ∑' a, μ a = 1)
    (hν : ∑' b, ν b = 1) (f : A → B → ℝ) :
    eavg μ
        (fun a =>
          eavg μ
            (fun a' =>
              eavg ν (fun b => eavg ν (fun b' => ENNReal.ofReal ((f a b - f a' b') ^ 2))))) ≤
      eavg μ (fun a => spread ν (f a)) + eavg ν (fun b => spread μ (fun a => f a b)) :=
  by
  let g (a a' : A) (b b' : B) := ENNReal.ofReal ((f a b - f a' b') ^ 2)
  let Q (H : A → A → B → B → ℝ≥0∞) :=
    eavg μ (fun a => eavg μ (fun a' => eavg ν (fun b => eavg ν (fun b' => H a a' b b'))))
  have add (h k : A → A → B → B → ℝ≥0∞) :
    Q (fun a a' b b' => h a a' b b' + k a a' b b') = Q h + Q k := by simp only [Q, avg_add]
  have sw : Q (fun a a' b b' => g a a' b' b) = Q g := by
    exact avg_cong μ (fun a => avg_cong μ (fun a' => avg_swap ν ν (fun b b' => g a a' b' b)))
  have ra : Q (fun a _ b b' => g a a b b') = eavg μ (fun a => spread ν (f a)) := by
    simp only [Q, avg_const μ hμ, spread, g]
  have rb : Q (fun _ a' b b' => g a' a' b b') = eavg μ (fun a => spread ν (f a)) := by
    simp only [Q, avg_const μ hμ, spread, g]
  have remap :
    eavg μ (fun a => eavg μ (fun a' => eavg ν (fun b => g a a' b b))) =
      eavg ν (fun b => spread μ (fun a => f a b)) :=
    by
    calc
      _ = eavg μ (fun a => eavg ν (fun b => eavg μ (fun a' => g a a' b b))) :=
        avg_cong μ (fun a => avg_swap μ ν (fun a' b => g a a' b b))
      _ = _ := avg_swap μ ν (fun a b => eavg μ (fun a' => g a a' b b))
  have ca : Q (fun a a' b _ => g a a' b b) = eavg ν (fun b => spread μ (fun a => f a b)) := by
    simpa only [Q, avg_const ν hν] using remap
  have cb : Q (fun a a' _ b' => g a a' b' b') = eavg ν (fun b => spread μ (fun a => f a b)) :=
    by simpa only [Q, avg_const ν hν] using remap
  have main :
    Q (fun a a' b b' => g a a' b b' + g a a' b' b) ≤
      Q (fun a a' b b' => (g a a b b' + g a' a' b b') + (g a a' b b + g a a' b' b')) :=
    by
    apply avg_mono; intro a; apply avg_mono; intro a'; apply avg_mono; intro b;
    apply avg_mono; intro b'
    exact rect_sq (f a b) (f a b') (f a' b) (f a' b')
  rw [add, sw, add, add, add, ra, rb, ca, cb] at main
  change Q g ≤ _
  rw [← two_mul, ← two_mul, ← two_mul, ← mul_add] at main
  have h := mul_le_mul_right main ((2 : ℝ≥0∞)⁻¹)
  simpa only [← mul_assoc,
    ENNReal.inv_mul_cancel (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num), one_mul] using h
end
end C200.Physical.Patch

namespace C200.Physical.Patch
open Finset
open scoped ENNReal
noncomputable section

/-- Independent-sample squared spread is at most four times the expected square
about any fixed central value, valid without integrability restrictions. -/
theorem spread_center {Ω : Type*} (μ : Ω → ℝ≥0∞) (hn : ∑' x, μ x = 1) (f : Ω → ℝ) (z : Ω) :
    spread μ f ≤ 4 * eavg μ (fun x => grad f z x) :=
  by
  let F (x : Ω) := grad f z x
  have pt (x y : Ω) : ENNReal.ofReal ((f x - f y) ^ 2) ≤ 2 * (F x + F y) :=
    by
    have h : (f x - f y) ^ 2 ≤ 2 * ((f x - f z) ^ 2 + (f y - f z) ^ 2) := by
      nlinarith [sq_nonneg (f x + f y - 2 * f z)]
    have b := ENNReal.ofReal_le_ofReal h
    simpa only [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat,
      ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _), F, grad] using b
  calc
    _ ≤ eavg μ (fun x => eavg μ (fun y => 2 * (F x + F y))) :=
      avg_mono μ (fun x => avg_mono μ (pt x))
    _ = _ := by simp only [avg_scale, avg_add, avg_const μ hn, F]; ring

/-- One site satisfies independent-copy Poincaré with a finite constant that
depends only on T and not on the location of the real well center. -/
theorem site_spread_bound (u : ℝ) {T : ℝ} (hT : 0 < T) (f : ℤ → ℝ) :
    spread (thermalSite u T) f ≤
      (4 * ENNReal.ofReal (hardyFactor (tailR T))) *
        ∑' z : ℤ, edge (thermalSite u T) f z (z + 1) :=
  by
  rw [mul_assoc]
  exact
    (spread_center _ (thermalSite_norm u hT) f (center u)).trans
      (mul_le_mul_right (gaussian_site_poincare u hT f) 4)

/-- Product probability expectation splits off the first integer coordinate,
with exactly the same one-site Gibbs mass as the original register. -/
theorem product_first (d : ℕ) (u T : ℝ) (h : (Fin (d + 1) → ℤ) → ℝ≥0∞) :
    eavg (gibbsProduct u T) h =
      eavg (thermalSite u T)
        (fun z => eavg (gibbsProduct u T) (fun x : Fin d → ℤ => h (Fin.cons z x))) :=
  by
  unfold eavg; rw [← (Fin.consEquiv (fun _ : Fin (d + 1) => ℤ)).tsum_eq _, tsum_prod']
  apply tsum_congr; intro z; rw [← ENNReal.tsum_mul_left]; apply tsum_congr; intro x
  simp only [Fin.consEquiv_apply, gibbsProduct, Fin.prod_univ_succ, Fin.cons_zero,
    Fin.cons_succ, mul_assoc]

/-- Sum of the native one-site Metropolis forms for a product register:
recursive disintegration sums exactly one actual neighboring-coordinate form
per spatial site, averaging over all other rotors with their true weights. -/
def siteForms (u T : ℝ) : (d : ℕ) → ((Fin d → ℤ) → ℝ) → ℝ≥0∞
  | 0, _ => 0
  | d + 1, f =>
    eavg (thermalSite u T) (fun z => siteForms u T d (fun x => f (Fin.cons z x))) +
      eavg (gibbsProduct u T)
        (fun x : Fin d → ℤ =>
          ∑' z : ℤ, edge (thermalSite u T) (fun t => f (Fin.cons t x)) z (z + 1))

/-- Independence gives dimension-free full-product coercivity in the sum
of the genuine coordinate Metropolis energies, uniformly in dimension and u. -/
theorem product_spread_bound (d : ℕ) (u : ℝ) {T : ℝ} (hT : 0 < T) (f : (Fin d → ℤ) → ℝ) :
    spread (gibbsProduct u T) f ≤
      (4 * ENNReal.ofReal (hardyFactor (tailR T))) * siteForms u T d f :=
  by
  induction d with
  | zero => simp [spread, eavg, tsum_fintype, siteForms]
  | succ d ih =>
    let P := @gibbsProduct d u T
    let p := thermalSite u T
    let C : ℝ≥0∞ := 4 * ENNReal.ofReal (hardyFactor (tailR T))
    let g (z : ℤ) (x : Fin d → ℤ) := f (Fin.cons z x)
    have norm : ∑' x, P x = 1 := by
      simpa [P, gibbsProduct, thermalSite_norm u hT] using
        product_tsum d (fun _ => thermalSite u T)
    have D :
      spread (gibbsProduct u T) f =
        eavg p
          (fun z =>
            eavg p
              (fun z' =>
                eavg P
                  (fun x => eavg P (fun x' => ENNReal.ofReal ((g z x - g z' x') ^ 2))))) :=
      by
      unfold spread;
      rw [product_first d u T
          (fun a =>
            eavg (@gibbsProduct (d + 1) u T) (fun b => ENNReal.ofReal ((f a - f b) ^ 2)))]
      apply avg_cong p; intro z
      calc
        _ =
            eavg P
              (fun x =>
                eavg p
                  (fun z' => eavg P (fun x' => ENNReal.ofReal ((g z x - g z' x') ^ 2)))) :=
          avg_cong P
            (fun x => product_first d u T (fun y => ENNReal.ofReal ((g z x - f y) ^ 2)))
        _ = _ :=
          avg_swap P p (fun x z' => eavg P (fun x' => ENNReal.ofReal ((g z x - g z' x') ^ 2)))
    rw [D, siteForms, mul_add]
    apply (two_factor ℤ (Fin d → ℤ) p P (thermalSite_norm u hT) norm g).trans
    apply add_le_add
    · rw [← avg_scale]; exact avg_mono p (fun z => ih (g z))
    · rw [← avg_scale]; exact avg_mono P (fun x => site_spread_bound u hT (fun z => g z x))
end
end C200.Physical.Patch

namespace C200.Physical.Patch
open Finset
open scoped ENNReal
noncomputable section

/-- Advance coordinate i by exactly one unit, leaving all other sites untouched. -/
def unitStep {d : ℕ} (i : Fin d) (x : Fin d → ℤ) := fun j => x j + delta j.val i.val

/-- Adding a step at coordinate zero leaves the remaining coordinates unchanged. -/
theorem step_head (d : ℕ) (a : ℤ) (x : Fin d → ℤ) :
    unitStep 0 (Fin.cons a x) = Fin.cons (a + 1) x := by
  funext j
  refine Fin.cases ?_ (fun k => ?_) j <;> simp [unitStep, delta]

/-- The nonzero coordinate steps correspond to the same coordinate step
after the first coordinate is disintegrated from the product law. -/
theorem step_tail (d : ℕ) (i : Fin d) (a : ℤ) (x : Fin d → ℤ) :
    unitStep i.succ (Fin.cons a x) = Fin.cons a (unitStep i x) := by
  funext j
  refine Fin.cases ?_ (fun k => ?_) j <;> simp [unitStep, delta]

/-- The exact full product Gibbs atom factors along its first coordinate. -/
theorem gibbs_cons {d : ℕ} (u T : ℝ) (a : ℤ) (x : Fin d → ℤ) :
    gibbsProduct u T (Fin.cons a x) = thermalSite u T a * gibbsProduct u T x := by
  simp [gibbsProduct, Fin.prod_univ_succ]

/-- Quadratic form summed over the full, untruncated state lattice along a single coordinate.
-/
def axial (u T : ℝ) {d : ℕ} (f : (Fin d → ℤ) → ℝ) (i : Fin d) :=
  ∑' x, edge (gibbsProduct u T) f x (unitStep i x)

/-- The head coordinate energy is its exact one-site form, integrated over all other sites. -/
theorem axial_head {d : ℕ} (u T : ℝ) (f : (Fin (d + 1) → ℤ) → ℝ) :
    axial u T f 0 =
      eavg (gibbsProduct u T)
        (fun x : Fin d → ℤ =>
          ∑' z : ℤ, edge (thermalSite u T) (fun a => f (Fin.cons a x)) z (z + 1)) :=
  by
  unfold axial
  rw [← (Fin.consEquiv (fun _ : Fin (d + 1) => ℤ)).tsum_eq _, tsum_prod', tsum_comm]
  unfold eavg; apply tsum_congr; intro x; rw [← ENNReal.tsum_mul_left]; apply tsum_congr;
  intro z
  simp only [Fin.consEquiv_apply, step_head, edge, edgeMass, gibbs_cons, min_mul_mul_right,
    grad];
  ac_rfl

/-- Every nonhead coordinate energy factors out the head exactly. -/
theorem axial_tail {d : ℕ} (u T : ℝ) (f : (Fin (d + 1) → ℤ) → ℝ) (i : Fin d) :
    axial u T f i.succ =
      eavg (thermalSite u T) (fun a => axial u T (fun x : Fin d → ℤ => f (Fin.cons a x)) i) :=
  by
  unfold axial eavg
  rw [← (Fin.consEquiv (fun _ : Fin (d + 1) => ℤ)).tsum_eq _, tsum_prod']
  apply tsum_congr; intro a; rw [← ENNReal.tsum_mul_left]; apply tsum_congr; intro x
  simp only [Fin.consEquiv_apply, step_tail, edge, edgeMass, gibbs_cons, min_mul_mul_left,
    grad];
  ac_rfl

/-- A finite sum of nonnegative coordinate functions commutes with a countable expectation. -/
theorem avg_finsum {I Ω : Type*} [Fintype I] (μ : Ω → ℝ≥0∞) (h : I → Ω → ℝ≥0∞) :
    eavg μ (fun x => ∑ i, h i x) = ∑ i, eavg μ (h i) := by
  calc
    _ = ∑' x, ∑' i, μ x * h i x := by simp [eavg, tsum_fintype, mul_sum]
    _ = _ := by rw [tsum_comm, tsum_fintype]; rfl

/-- The recursively disintegrated energy really is the sum of coordinate forms,
not a larger product-coupling surrogate. -/
theorem siteForms_eq (d : ℕ) (u T : ℝ) (f : (Fin d → ℤ) → ℝ) :
    siteForms u T d f = ∑ i : Fin d, axial u T f i := by
  induction d with
  | zero => simp [siteForms]
  | succ d ih =>
    rw [siteForms, Fin.sum_univ_succ, axial_head]
    simp_rw [axial_tail, ih]; rw [← avg_finsum]; rw [add_comm]

/-- The exact product Gaussian on the raw integer patch is dimension-free
Poincaré against its own unrestricted unit Metropolis forms. -/
theorem gaussian_product_poincare (d : ℕ) (u : ℝ) {T : ℝ} (hT : 0 < T) (f : (Fin d → ℤ) → ℝ) :
    spread (gibbsProduct u T) f ≤
      (4 * ENNReal.ofReal (hardyFactor (tailR T))) * ∑ i : Fin d, axial u T f i :=
  (siteForms_eq d u T f) ▸ product_spread_bound d u hT f
end
end C200.Physical.Patch

namespace C200.Physical.Patch
open Finset
open scoped ENNReal
noncomputable section

/-- The explicit congestion factor of one patch, including route length and a
count of the possible integer starting offsets per visited intermediate state. -/
def overload (n : ℕ) : ℝ≥0∞ :=
  (ticks n : ℝ≥0∞) ^ 2 * 31 ^ (n + 3)

/-- No coefficient loss is needed for direct anchor moves. -/
theorem anchor_energy (n : ℕ) (u T : ℝ) (f : (Fin (n + 3) → ℤ) → ℝ) (j : Fin (n + 3))
    (k : Fin 3) (hj : contact n k = j.val) :
    axial u T f j ≤ ∑' x, sparseDensity n (gibbsProduct u T) f x :=
  by
  unfold axial; apply tsum_le_tsum; intro x
  apply step_density n _ _ _ _ (Sum.inr k) 1 (Or.inr (Or.inl rfl))
  intro z; change x z + delta z.val j.val - x z = 1 * delta z.val (contact n k); rw [hj]; ring

/-- The true sparse generators control every unrestricted coordinate form,
including the two anchor sites themselves. -/
theorem axial_compare (n : ℕ) (u : ℝ) {T : ℝ} (hT : 0 < T) (f : (Fin (n + 3) → ℤ) → ℝ)
    (j : Fin (n + 3)) :
    ee (-(225 * (n + 3 : ℕ)) / (2 * T)) * axial u T f j ≤
      overload n * ∑' x, sparseDensity n (gibbsProduct u T) f x :=
  by
  let B := ee (-(225 * (n + 3 : ℕ)) / (2 * T))
  let R := overload n
  have hB : B ≤ 1 := by
    unfold B ee; rw [ENNReal.ofReal_le_one, Real.exp_le_one_iff]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (by positivity)
  have kpos : 1 ≤ ticks n := Nat.mul_pos (Nat.zero_lt_succ _) Fintype.card_pos
  have hR : 1 ≤ R :=
    by
    have kk : (1 : ℝ≥0∞) ≤ ticks n := by exact_mod_cast kpos
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ kk) (one_le_pow₀ (by norm_num))
  have a (k : Fin 3) (hj : contact n k = j.val) := anchor_energy n u T f j k hj
  by_cases h : j.val < 2
  · have ax : axial u T f j ≤ ∑' x, sparseDensity n (gibbsProduct u T) f x :=
      by
      rcases show j.val = 0 ∨ j.val = 1 by omega with e | e
      · exact a 0 (by simp [contact, e])
      · exact a 1 (by simp [contact, e])
    change B * _ ≤ R * _
    exact mul_le_mul' (hB.trans hR) ax
  · let j0 : Fin (n + 1) := ⟨j.val - 2, by have := j.isLt; omega⟩
    have hj : j0.val + 2 = j.val := by dsimp [j0]; omega
    unfold axial unitStep overload
    simpa only [hj, Pi.add_def] using native_patch_dirichlet n j0 u hT f

/-- Full spectral-gap variational inequality on the original unbounded
three-contact patch for all real test functions, with an explicit finite
positive Gaussian cost. Uses no abstract sparse-gap hypothesis. The form
counts both orientations of the native rate-free Metropolis conductance. -/
theorem native_sparse_poincare (n : ℕ) (u : ℝ) {T : ℝ} (hT : 0 < T) (f : (Fin (n + 3) → ℤ) → ℝ) :
    ee (-(225*(n+3:ℕ))/(2*T))*spread (gibbsProduct u T) f ≤
      ((4*ENNReal.ofReal (hardyFactor (tailR T)))*(n+3:ℕ)*overload n)*
        (∑' x,sparseDensity n (gibbsProduct u T) f x) := by
  let B := ee (-(225*(n+3:ℕ))/(2*T))
  let C : ℝ≥0∞ := 4*ENNReal.ofReal (hardyFactor (tailR T))
  let Z := ∑' x,sparseDensity n (gibbsProduct u T) f x
  have h := mul_le_mul_right (gaussian_product_poincare (n+3) u hT f) B
  calc
    _ ≤ B*(C*∑ i,axial u T f i) := h
    _ = C*∑ i,B*axial u T f i := by rw [←mul_sum];ac_rfl
    _ ≤ C * ∑ _i : Fin (n + 3), overload n * Z :=
      mul_le_mul_right (sum_le_sum (fun i _ => axial_compare n u hT f i)) _
    _ = _ := by simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Z,C];ac_rfl
end
end C200.Physical.Patch

namespace C200.Physical.Patch
open Finset
open scoped ENNReal
noncomputable section

/-- A single dyadic envelope controls the number of physical generators and
the polynomial factors in the raw canonical-path length. -/
theorem dyadic_envelope (n : ℕ) : n + 5 ≤ 2 ^ (n + 3) := by
  induction n with
  | zero => decide
  | succ n ih => rw [show n + 1 + 3 = n + 3 + 1 by omega, pow_succ]; omega

/-- The actual clocked sparse route takes at most 16^L elementary ticks. -/
theorem ticks_exp (n : ℕ) : ticks n ≤ 16 ^ (n + 3) :=
  by
  let D := 2 ^ (n + 3)
  have dy : n + 5 ≤ D := dyadic_envelope n
  have small : 2 ^ (n + 1) ≤ D := by dsimp [D]; gcongr; omega
  have card : Fintype.card (Column n) = n + 4 := by simp [Column]
  have rb : rounds n ≤ D ^ 3 := by
    calc
      _ ≤ D * (D + D) + D + 1 := by
        unfold rounds
        have hh : 2 ^ (n + 1) + n + 2 ≤ D + D := by omega
        exact Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul dy hh) small) 1
      _ ≤ D ^ 3 := by
        have he : 4 ≤ D := by omega
        nlinarith [Nat.mul_le_mul_right (D ^ 2) he,
          Nat.mul_self_le_mul_self (by omega : 2 ≤ D),
          Nat.mul_le_mul_right D (by omega : 2 ≤ D)]
  calc
    _ ≤ D ^ 3 * D := Nat.mul_le_mul rb (by rw [card]; omega)
    _ = 16 ^ (n + 3) := by dsimp [D]; rw [← pow_succ, ← pow_mul, Nat.mul_comm, pow_mul]; rfl

/-- The complete count of orientations, start offsets, path ticks and spatial
coordinates in the patch comparison costs at most 15872^L. -/
theorem polynomial_absorbed (n : ℕ) : (n + 3 : ℕ) * overload n ≤ (15872 : ℝ≥0∞) ^ (n + 3) :=
  by
  have t : (ticks n : ℝ≥0∞) ≤ (16 : ℝ≥0∞) ^ (n + 3) := by exact_mod_cast ticks_exp n
  have d : ((n + 3 : ℕ) : ℝ≥0∞) ≤ (2 : ℝ≥0∞) ^ (n + 3) := by
    exact_mod_cast (show n + 3 ≤ 2 ^ (n + 3) by have := dyadic_envelope n; omega)
  calc
    _ ≤ (2 : ℝ≥0∞) ^ (n + 3) * (((16 : ℝ≥0∞) ^ (n + 3)) ^ 2 * (31 : ℝ≥0∞) ^ (n + 3)) := by
      unfold overload; gcongr
    _ = _ := by rw [← pow_mul, Nat.mul_comm, pow_mul, ← mul_pow, ← mul_pow]; norm_num

/-- Appendix A's native three-contact patch has a full variational Poincaré
cost exponential only in patch length, uniformly in the real well center.
This is the input needed before tensorizing uniformly spaced physical patches. -/
theorem patch_exponential_gap (n : ℕ) (u : ℝ) {T : ℝ} (hT : 0 < T)
    (f : (Fin (n + 3) → ℤ) → ℝ) :
    ee (-(225 * (n + 3 : ℕ)) / (2 * T)) * spread (gibbsProduct u T) f ≤
      (4 * ENNReal.ofReal (hardyFactor (tailR T))) * (15872 : ℝ≥0∞) ^ (n + 3) *
        ∑' x, sparseDensity n (gibbsProduct u T) f x :=
  by
  apply (native_sparse_poincare n u hT f).trans
  rw [mul_assoc (4 * _ : ℝ≥0∞)]; gcongr; exact polynomial_absorbed n
end
end C200.Physical.Patch

namespace C200.Physical.Patch
open Finset
open scoped ENNReal
noncomputable section

/-- Raw state space of a list of contiguous patches. Because each entry stores its
own unbounded integer coordinates, no boundary coordinate is shared or dropped. -/
def PatchState : List ℕ → Type
  | [] => PUnit
  | n :: ns => (Fin (n + 3) → ℤ) × PatchState ns

/-- The genuine product Gibbs measure in contiguous patch coordinates. -/
def arrayMass (u T : ℝ) : (ns : List ℕ) → PatchState ns → ℝ≥0∞
  | [], _ => 1
  | n :: ns, x => gibbsProduct (m := n + 3) u T x.1 * arrayMass u T ns x.2

/-- The sum of all within-patch native sparse Metropolis forms, each integrated
over the equilibrium state of the other patches. Crossing triples are dropped. -/
def arrayForms (u T : ℝ) : (ns : List ℕ) → (PatchState ns → ℝ) → ℝ≥0∞
  | [], _ => 0
  | n :: ns, f =>
    eavg (gibbsProduct (m := n + 3) u T) (fun x => arrayForms u T ns (fun a => f (x, a))) +
      eavg (arrayMass u T ns)
        (fun a => ∑' x, sparseDensity n (gibbsProduct u T) (fun z => f (z, a)) x)

/-- Fubini at the first patch, for nonnegative tests with countable support. -/
theorem array_first (n : ℕ) (ns : List ℕ) (u T : ℝ) (h : PatchState (n :: ns) → ℝ≥0∞) :
    eavg (arrayMass u T (n :: ns)) h =
      eavg (gibbsProduct u T)
        (fun x : Fin (n + 3) → ℤ => eavg (arrayMass u T ns) (fun a => h (x, a))) :=
  by
  unfold eavg;
  change
    (∑' p : (Fin (n + 3) → ℤ) × PatchState ns,
        (gibbsProduct u T p.1 * arrayMass u T ns p.2) * h p) =
      _
  rw [tsum_prod']; apply tsum_congr; intro x; rw [← ENNReal.tsum_mul_left]
  apply tsum_congr; intro a; rw [mul_assoc]

/-- The complete Gibbs law still has mass one after changing to patch coordinates. -/
theorem array_norm (ns : List ℕ) (u : ℝ) {T : ℝ} (hT : 0 < T) :
    ∑' x, arrayMass u T ns x = 1 := by
  induction ns with
  | nil => change (∑' _ : PUnit, (1 : ℝ≥0∞)) = 1; simp
  | cons n ns
    ih =>
    change
      (∑' p : (Fin (n + 3) → ℤ) × PatchState ns,
          gibbsProduct u T p.1 * arrayMass u T ns p.2) =
        1
    rw [tsum_prod']; simp only [ENNReal.tsum_mul_left, ih, mul_one]
    simpa [gibbsProduct, thermalSite_norm u hT] using
      product_tsum (n + 3) (fun _ => thermalSite u T)

/-- Monotonicity in the largest allowed patch length makes the local Gaussian
barrier and congestion constant simultaneously valid on all shorter patches. -/
theorem uniform_patch (M n : ℕ) (hlen : n + 3 ≤ M) (u : ℝ) {T : ℝ} (hT : 0 < T)
    (f : (Fin (n + 3) → ℤ) → ℝ) :
    ee (-(225 * M) / (2 * T)) * spread (gibbsProduct u T) f ≤
      ((4 * ENNReal.ofReal (hardyFactor (tailR T))) * (15872 : ℝ≥0∞) ^ M) *
        ∑' x, sparseDensity n (gibbsProduct u T) f x :=
  by
  have hb : ee (-(225 * M) / (2 * T)) ≤ ee (-(225 * (n + 3 : ℕ)) / (2 * T)) :=
    by
    apply ENNReal.ofReal_le_ofReal; apply Real.exp_le_exp.mpr
    apply div_le_div_of_nonneg_right _ (by
    positivity)
    have h : ((n + 3 : ℕ) : ℝ) ≤ M := by exact_mod_cast hlen
    linarith
  exact
    (mul_le_mul_left hb _).trans
      ((patch_exponential_gap n u hT f).trans (by gcongr; norm_num))

/-- Spatially disjoint original generator patches tensorize without multiplying
the gap cost by the number of patches. In particular the exponential depends
only on the longest spacing, not on the full number of raw storage sites. -/
theorem disjoint_sparse_array (ns : List ℕ) (M : ℕ) (sized : ∀ n ∈ ns, n + 3 ≤ M) (u : ℝ)
    {T : ℝ} (hT : 0 < T) (f : PatchState ns → ℝ) :
    ee (-(225 * M) / (2 * T)) * spread (arrayMass u T ns) f ≤
      ((4 * ENNReal.ofReal (hardyFactor (tailR T))) * (15872 : ℝ≥0∞) ^ M) *
        arrayForms u T ns f :=
  by
  induction ns with
  |
    nil =>
    change
      _ * eavg (fun _ : PUnit => 1) (fun x => eavg (fun _ : PUnit => 1) (fun y => _)) ≤ _ * 0
    simp [eavg]
  | cons n ns ih =>
    let p := @gibbsProduct (n + 3) u T
    let P := arrayMass u T ns
    let B := ee (-(225 * M) / (2 * T))
    let C := (4 * ENNReal.ofReal (hardyFactor (tailR T))) * (15872 : ℝ≥0∞) ^ M
    let g (x : Fin (n + 3) → ℤ) (a : PatchState ns) := f (x, a)
    have hp : ∑' a, p a = 1 := by
      simpa [p, gibbsProduct, thermalSite_norm u hT] using
        product_tsum (n + 3) (fun _ => thermalSite u T)
    have D :
      spread (arrayMass u T (n :: ns)) f =
        eavg p
          (fun x =>
            eavg p
              (fun x' =>
                eavg P
                  (fun a => eavg P (fun a' => ENNReal.ofReal ((g x a - g x' a') ^ 2))))) :=
      by
      unfold spread;
      rw [array_first n ns u T
          (fun a =>
            eavg (arrayMass u T (n :: ns)) (fun b => ENNReal.ofReal ((f a - f b) ^ 2)))]
      apply avg_cong p; intro x
      calc
        _ =
            eavg P
              (fun a =>
                eavg p
                  (fun x' => eavg P (fun a' => ENNReal.ofReal ((g x a - g x' a') ^ 2)))) :=
          avg_cong P
            (fun a => array_first n ns u T (fun y => ENNReal.ofReal ((g x a - f y) ^ 2)))
        _ = _ :=
          avg_swap P p (fun a x' => eavg P (fun a' => ENNReal.ofReal ((g x a - g x' a') ^ 2)))
    have h := mul_le_mul_right (two_factor _ _ p P hp (array_norm ns u hT) g) B
    rw [D, arrayForms, mul_add]; apply h.trans; rw [mul_add]; apply add_le_add
    · rw [← avg_scale, ← avg_scale];
      exact avg_mono p (fun x => ih (fun n hn => sized n (List.mem_cons_of_mem _ hn)) (g x))
    · rw [← avg_scale, ← avg_scale];
      exact avg_mono P (fun a => uniform_patch M n (sized n (by simp)) u hT (fun x => g x a))
end
end C200.Physical.Patch

namespace C200.Physical.Patch
open Finset
open scoped ENNReal
noncomputable section

/-- Number of contiguous three-contact patches used by the manuscript design. -/
def patchCount (m : ℕ) :=
  (m + 2) / 3

/-- For each patch encode length minus three. The first remainder-many patches
get one additional site, so all lengths differ by at most one. -/
def design (d m : ℕ) :=
  let N := d + 2
  let s := patchCount m
  List.replicate (N % s) (N / s + 1 - 3) ++ List.replicate (s - N % s) (N / s - 3)

/-- The balanced design uses every original coordinate once, at most m dry
contacts after excluding the two anchors, and a longest patch at most
5(1+floor(d/m)). The final tip is the designated last contact of the final patch. -/
theorem design_size {d m : ℕ} (hm : 0 < m) (hd : m ≤ d) :
    (design d m).length = patchCount m ∧
      0 < (design d m).length ∧
        3 * (design d m).length - 2 ≤ m ∧
          ((design d m).map (fun k => k + 3)).sum = d + 2 ∧
            ∀ n ∈ design d m, n + 3 ≤ 5 * (1 + d / m) :=
  by
  let s := patchCount m
  let N := d + 2
  let b := N / s
  let r := N % s
  have hs : 0 < s := by dsimp [s, patchCount]; omega
  have ms : m ≤ 3 * s := by dsimp [s, patchCount]; omega
  have sm : 3 * s ≤ m + 2 := by dsimp [s, patchCount]; omega
  have h3 : 3 ≤ b := (Nat.le_div_iff_mul_le hs).mpr (by dsimp [N]; omega)
  have hr : r < s := Nat.mod_lt _ hs
  have rel : r + s * b = N := Nat.mod_add_div _ _
  have len : (design d m).length = s := by
    simp only [design, List.length_append, List.length_replicate]; change r + (s - r) = s;
    omega
  refine ⟨len, len ▸ hs, ?_, ?_, ?_⟩
  · rw [len]; omega
  · change ((List.replicate r (b + 1 - 3) ++ List.replicate (s - r) (b - 3)).map _).sum = N
    simp only [List.map_append, List.map_replicate, List.sum_append, List.sum_replicate,
      nsmul_eq_mul, show b + 1 - 3 + 3 = b + 1 by omega, show b - 3 + 3 = b by omega]
    have sr : s = r + (s - r) := by omega
    calc
      r * (b + 1) + (s - r) * b = r + s * b := by
        rw [sr] at rel ⊢
        simp only [Nat.add_sub_cancel_left]; ring
      _ = _ := rel
  · have rem := Nat.mod_lt d hm
    have relD := Nat.mod_add_div d m
    have up : d < (1 + d / m) * m := by nlinarith [show m * (d / m) = (d / m) * m by ring]
    have u2 := Nat.mul_le_mul_left (1 + d / m) ms
    have u3 : N ≤ (3 * (1 + d / m) + 1) * s := by dsimp [N]; nlinarith
    have bt : b ≤ 3 * (1 + d / m) + 1 :=
      le_trans (Nat.div_le_div_right u3) (by rw [Nat.mul_div_cancel _ hs])
    intro n hn
    change n ∈ List.replicate r (b + 1 - 3) ++ List.replicate (s - r) (b - 3) at hn
    rcases List.mem_append.mp hn with h | h
    · have h' := (List.mem_replicate.mp h).2; omega
    · have h' := (List.mem_replicate.mp h).2; omega

/-- Design-level variational read-gap lower bound: all d+2 raw sites, at most m
additional contacts, and an exponential depending on 1+d/m alone. Internal
physical Metropolis transitions suffice; no crossing triple is needed. -/
theorem designed_array_gap {d m : ℕ} (hm : 0 < m) (hd : m ≤ d) (u : ℝ) {T : ℝ} (hT : 0 < T)
    (f : PatchState (design d m) → ℝ) :
    let L := 5 * (1 + d / m)
    ee (-(225 * L) / (2 * T)) * spread (arrayMass u T (design d m)) f ≤
      ((4 * ENNReal.ofReal (hardyFactor (tailR T))) * (15872 : ℝ≥0∞) ^ L) *
        arrayForms u T (design d m) f :=
  disjoint_sparse_array _ _ (design_size hm hd).2.2.2.2 u hT f
end
end C200.Physical.Patch

namespace C200.Physical.Patch
open Finset
open scoped ENNReal
noncomputable section

/-- Number of physical rotors in a patch list. -/
def lengthSum (ns : List ℕ) :=
  (ns.map (fun n => n + 3)).sum

/-- Concatenating consecutive tuples is a bijection onto the original raw array,
with inverse the first and second intervals of coordinates, in manuscript order. -/
def appendIso (n m : ℕ) : (Fin n → ℤ) × (Fin m → ℤ) ≃ (Fin (n + m) → ℤ)
    where
  toFun p := Fin.append p.1 p.2
  invFun f := (fun i => f (Fin.castAdd m i), fun i => f (Fin.natAdd n i))
  left_inv := by rintro ⟨x, y⟩; simp
  right_inv := by intro f; exact Fin.append_castAdd_natAdd

/-- Canonical spatial reassembly of nested patch states into their original raw
site order; not an arbitrary equipotence of two countably infinite sets. -/
def flatten : (ns : List ℕ) → PatchState ns ≃ (Fin (lengthSum ns) → ℤ)
  | [] => by change PUnit ≃ (Fin 0 → ℤ); exact Equiv.ofUnique _ _
  | n :: ns =>
    ((Equiv.refl _).prodCongr (flatten ns)).trans (appendIso (n + 3) (lengthSum ns))

/-- The spatial concatenation preserves each genuine equilibrium atom exactly. -/
theorem flatten_mass (ns : List ℕ) (u T : ℝ) (x : PatchState ns) :
    gibbsProduct u T (flatten ns x) = arrayMass u T ns x := by
  induction ns with
  | nil => change (∏ i : Fin 0, _) = 1; simp
  | cons n ns ih =>
    obtain ⟨a, b⟩ := x
    change
      gibbsProduct u T (Fin.append a (flatten ns b)) = gibbsProduct u T a * arrayMass u T ns b
    rw [← ih b]; unfold gibbsProduct; rw [Fin.prod_univ_add (a := n + 3) (b := lengthSum ns)];
    simp only [Fin.append_left, Fin.append_right]

/-- Exact expectation transfer through a countable state relabeling. -/
theorem avg_equiv {X Y : Type*} (E : X ≃ Y) (μ : X → ℝ≥0∞) (ν : Y → ℝ≥0∞)
    (h : ∀ x, ν (E x) = μ x) (f : Y → ℝ≥0∞) : eavg ν f = eavg μ (fun x => f (E x)) := by
  unfold eavg; rw [← E.tsum_eq (fun y => ν y * f y)]; simp only [h]

/-- The independently duplicated equilibrium law is the original physical law
in raw coordinates, not only a product comparison law. -/
theorem flatten_spread (ns : List ℕ) (u T : ℝ) (f : (Fin (lengthSum ns) → ℤ) → ℝ) :
    spread (gibbsProduct u T) f = spread (arrayMass u T ns) (fun x => f (flatten ns x)) :=
  by
  unfold spread; rw [avg_equiv (flatten ns) _ _ (flatten_mass ns u T)]
  exact avg_cong _ (fun x => avg_equiv (flatten ns) _ _ (flatten_mass ns u T) _)

/-- Designed true raw array: at most m dry contacts, two original anchors, all
d+2 raw coordinates, with an explicitly exponential-in-spacing variational
bound using only legal transitions. Physical rates at least η and omitted
crossing triples can only improve the energy; their extra density G is kept
nonnegative. No contraction of a continuous-time kernel is assumed or claimed. -/
theorem raw_designed_gap {d m : ℕ} (hm : 0 < m) (hd : m ≤ d) (u : ℝ) {T : ℝ} (hT : 0 < T)
    (f : (Fin (lengthSum (design d m)) → ℤ) → ℝ) (η G : ℝ≥0∞) :
    let L := 5 * (1 + d / m)
    let ns := design d m
    η * ee (-(225 * L) / (2 * T)) * spread (gibbsProduct u T) f ≤
      ((4 * ENNReal.ofReal (hardyFactor (tailR T))) * (15872 : ℝ≥0∞) ^ L) *
        (η * arrayForms u T ns (fun x => f (flatten ns x)) + G) :=
  by
  have h :=
    mul_le_mul_right (designed_array_gap hm hd u hT (fun x => f (flatten (design d m) x))) η
  rw [← flatten_spread] at h
  calc
    _ = η * (ee _ * spread (gibbsProduct u T) f) := by rw [mul_assoc]
    _ ≤ _ := h
    _ ≤ _ := by rw [mul_left_comm]; gcongr; exact le_self_add
end
end C200.Physical.Patch

namespace C200.Physical.Patch
open Set
noncomputable section

/-- Heat-flow transfer for the positive-time domain only. A differentiable
variance curve with its actual energy dissipation and a variational spectral
gap contracts exponentially; the Markov semigroup dissipation identity itself
is not a hypothesis about TV, decorrelation of reports, or a rowwise oracle. -/
theorem decay_of_dissipation (E D : ℝ → ℝ) (rate : ℝ)
    (der : ∀ t, 0 ≤ t → HasDerivWithinAt E (-D t) (Ici 0) t)
    (gap : ∀ t, 0 ≤ t → rate * E t ≤ D t) (t : ℝ) (ht : 0 ≤ t) :
    E t ≤ Real.exp (-rate * t) * E 0 :=
  by
  let V (s : ℝ) := Real.exp (rate * s) * E s
  let V' (s : ℝ) := Real.exp (rate * s) * rate * E s + Real.exp (rate * s) * (-D s)
  have diff (s : ℝ) (hs : 0 ≤ s) : HasDerivWithinAt V (V' s) (Ici 0) s :=
    by
    have h :=
      (((hasDerivAt_id s).const_mul rate).exp.hasDerivWithinAt (s := Ici 0)).mul (der s hs)
    convert h using 1 <;> simp [V, V', Pi.mul_def, mul_assoc]
  have mono : AntitoneOn V (Ici 0) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
      (fun s hs => (diff s hs).continuousWithinAt)
      (fun s hs => (diff s (interior_subset hs)).mono interior_subset)
      (fun s hs => by
        dsimp [V']; have h := gap s (interior_subset hs)
        nlinarith [mul_nonneg (Real.exp_pos (rate * s)).le (sub_nonneg.mpr h)])
  have v := mono (show (0 : ℝ) ∈ Ici 0 by simp) ht ht
  change Real.exp (rate * t) * E t ≤ Real.exp (rate * 0) * E 0 at v
  simp only [mul_zero, Real.exp_zero, one_mul] at v
  have h := mul_le_mul_of_nonneg_left v (Real.exp_pos (-rate * t)).le
  rwa [← mul_assoc, ← Real.exp_add, show -rate * t + rate * t = 0 by ring, Real.exp_zero,
    one_mul] at h
end
end C200.Physical.Patch
