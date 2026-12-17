/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.EnergyShell
public import LeanPool.ConservedThermalRegister.U3.OptimalInput
public import LeanPool.ConservedThermalRegister.U3.MaximalCode
public import LeanPool.ConservedThermalRegister.U3.Path

/-! # Physical Storage -/

@[expose] public section
namespace C200.Physical
open Finset
open scoped ENNReal
noncomputable section

/-- Joint endpoint score of a single trajectory: P samples the next unrestricted
configuration from its actual predecessor. H can inspect the entire ordered path. -/
def pathTest {X : Type*} (P : X → X → ℝ≥0∞) : (K : ℕ) → X → ((Fin K → X) → ℝ≥0∞) → ℝ≥0∞
  | 0, _, H => H (fun i => Fin.elim0 i)
  | K + 1, x, H => ∑' y, P x y * pathTest P K y (fun ys => H (Fin.cons y ys))

/-- A bounded path decision remains bounded after integrating any suffix of the
same normalized Markov chain; no independence of endpoints is used. -/
theorem pathTest_le_one {X : Type*} (P : X → X → ℝ≥0∞) (pn : ∀ x, ∑' y, P x y = 1) (K : ℕ)
    (x : X) (H : (Fin K → X) → ℝ≥0∞) (hH : ∀ y, H y ≤ 1) : pathTest P K x H ≤ 1 := by
  induction K generalizing x with
  | zero => exact hH _
  | succ K ih =>
    unfold pathTest; rw [← pn x]
    apply tsum_le_tsum; intro y
    calc
      _ ≤ P x y * 1 := mul_le_mul_right (ih y _ (fun _ => hH _)) _
      _ = _ := mul_one _

/-- Upper comparison of entire path laws, not of endpoint marginals. At the
first step the actual starting state costs its local row discrepancy δ(x);
all further discrepancies are averaged against equilibrium, not a worst-case state. -/
theorem pathTest_hybrid {X : Type*} (P : X → X → ℝ≥0∞) (q : X → ℝ≥0∞)
    (pn : ∀ x, ∑' y, P x y = 1) (qn : ∑' y, q y = 1) (δ : X → ℝ≥0∞) (e : ℝ≥0∞)
    (row : ∀ (x : X) (h : X → ℝ≥0∞), (∀ y, h y ≤ 1) →
      (∑' y, P x y * h y) ≤ (∑' y, q y * h y) + δ x)
    (avg : (∑' y, q y * δ y) ≤ e) (K : ℕ) (x : X) (H : (Fin (K + 1) → X) → ℝ≥0∞)
    (hH : ∀ ys, H ys ≤ 1) :
    pathTest P (K + 1) x H ≤ pathTest (fun _ => q) (K + 1) x H + δ x + K * e := by
  induction K generalizing x with
  | zero =>
    simp only [Nat.cast_zero,zero_mul,add_zero,pathTest]
    exact row x _ (fun y => hH _)
  | succ K ih =>
    let f := fun (y : X) (ys : Fin (K+1) → X) => H (Fin.cons y ys)
    let a := fun y => pathTest P (K+1) y (f y)
    let b := fun y => pathTest (fun _ => q) (K+1) y (f y)
    have step (y : X) : a y≤b y+δ y+K*e := ih _ _ (fun ys => hH _)
    have small : (∑' y,q y*a y)≤(∑' y,q y*b y)+e+K*e := by
      calc
        _ ≤ ∑' y,q y*(b y+δ y+K*e) := tsum_le_tsum (fun y => mul_le_mul_right (step y) _)
        _ = (∑' y,q y*b y)+(∑' y,q y*δ y)+K*e := by
          simp only [mul_add,tsum_add,ENNReal.tsum_mul_right,qn,one_mul]
        _ ≤ _ := add_le_add (add_le_add le_rfl avg) le_rfl
    have r := row x a (fun y => pathTest_le_one P pn _ _ _ (fun ys => hH _))
    change (∑' y,P x y*a y)≤(∑' y,q y*b y)+δ x+(K+1:ℕ)*e
    calc
      _ ≤ (∑' y,q y*a y)+δ x := r
      _ ≤ ((∑' y,q y*b y)+e+K*e)+δ x := add_le_add small le_rfl
      _ = _ := by push_cast; rw [add_mul,one_mul]; ac_rfl

end
end C200.Physical

namespace C200.Physical
open Finset U3
open scoped ENNReal
noncomputable section

/-- B is the possibly inhomogeneous first sample kernel, including writing and
holding from the initial draw. P is the physical kernels at subsequent fixed gaps.
The test sees the initial draw and all K≥1 later states together. -/
def holdReadTest {X : Type*} (q : X → ℝ≥0∞) (B P : X → X → ℝ≥0∞) (K : ℕ)
    (H : X → (Fin (K + 1) → X) → ℝ≥0∞) :=
  ∑' x, q x * (∑' y, B x y * pathTest P K y (fun ys => H x (Fin.cons y ys)))

/-- The product-law and genuine trajectory differ on a whole bounded event by no
more than the first averaged row error plus K further averaged row errors. -/
theorem holdRead_hybrid {X : Type*} (q : X → ℝ≥0∞) (B P : X → X → ℝ≥0∞)
    (qn : ∑' y, q y = 1) (pn : ∀ x, ∑' y, P x y = 1) (δ₀ δ : X → ℝ≥0∞) (e₀ e : ℝ≥0∞)
    (first : ∀ (x : X) (h : X → ℝ≥0∞), (∀ y, h y ≤ 1) →
      (∑' y, B x y * h y) ≤ (∑' y, q y * h y) + δ₀ x)
    (row : ∀ (x : X) (h : X → ℝ≥0∞), (∀ y, h y ≤ 1) →
      (∑' y, P x y * h y) ≤ (∑' y, q y * h y) + δ x)
    (avg₀ : (∑' y, q y * δ₀ y) ≤ e₀) (avg : (∑' y, q y * δ y) ≤ e) (K : ℕ)
    (H : X → (Fin (K + 1) → X) → ℝ≥0∞) (hH : ∀ x ys, H x ys ≤ 1) :
    holdReadTest q B P K H ≤ holdReadTest q (fun _ => q) (fun _ => q) K H + e₀ + K * e := by
  let a := fun x y => pathTest P K y (fun ys => H x (Fin.cons y ys))
  let b := fun x y => pathTest (fun _ => q) K y (fun ys => H x (Fin.cons y ys))
  have tail (x : X) : (∑' y,q y*a x y)≤(∑' y,q y*b x y)+K*e := by
    cases K with
    | zero => simp [a,b,pathTest]
    | succ k =>
      have ih (y) := pathTest_hybrid P q pn qn δ e row avg k y
        (fun ys => H x (Fin.cons y ys)) (fun ys => hH x _)
      calc
        _ ≤ ∑' y,q y*(b x y+δ y+k*e) := tsum_le_tsum (fun y => mul_le_mul_right (ih y) _)
        _ = (∑' y, q y * b x y) + (∑' y, q y * δ y) + k * e := by
          simp only [mul_add, tsum_add, ENNReal.tsum_mul_right, qn, one_mul]
        _ ≤ _ := by rw [Nat.cast_succ,add_mul,one_mul]; grw [avg]; apply le_of_eq; ac_rfl
  have point (x : X) : (∑' y,B x y*a x y)≤(∑' y,q y*b x y)+δ₀ x+K*e := by
    calc
      _ ≤ (∑' y, q y * a x y) + δ₀ x :=
        first x _ (fun y => pathTest_le_one P pn K y _ (fun ys => hH _ _))
      _ ≤ ((∑' y,q y*b x y)+K*e)+δ₀ x := add_le_add (tail x) le_rfl
      _ = _ := by ac_rfl
  calc
    _ ≤ ∑' x,q x*((∑' y,q y*b x y)+δ₀ x+K*e) := tsum_le_tsum (fun x => mul_le_mul_right (point x) _)
    _ = holdReadTest q (fun _ => q) (fun _ => q) K H+(∑' x,q x*δ₀ x)+K*e := by
      simp only [holdReadTest,b,mul_add,tsum_add,ENNReal.tsum_mul_right,qn,one_mul]
    _ ≤ _ := add_le_add (add_le_add le_rfl avg₀) le_rfl

/-- Allow unit error on discarded high-energy states and only the supplied mixing
error on the original Gibbs shell. -/
def rowAllowance {m : ℕ} (u A : ℝ) (s : ℝ≥0∞) (x : Fin m → ℤ) : ℝ≥0∞ :=
  if A * m ≤ latticeEnergy u x then 1 else s

/-- The Gibbs-averaged row discrepancy is at most the good-row error plus the
explicit exponentially small full-lattice bad tail, uniformly in the chain. -/
theorem allowance_mean {m : ℕ} (u A : ℝ) {T : ℝ} (hT : 0 < T) (s : ℝ≥0∞) :
    (∑' x : Fin m → ℤ, gibbsProduct u T x * rowAllowance u A s x) ≤
      s + partitionRatio u T ^ m * ee (-(A * m) / (4 * T)) :=
  by
  let q := @gibbsProduct m u T
  have norm : ∑' x, q x = 1 := rawIntegerMass_norm _ (thermalSite_norm u hT) m
  have pt (x : Fin m → ℤ) :
    q x * rowAllowance u A s x ≤ q x * s + (if A * m ≤ latticeEnergy u x then q x else 0) :=
    by
    unfold rowAllowance; by_cases h : A * m ≤ latticeEnergy u x
    · simp [h]
    · simp [h]
  calc
    _ ≤ ∑' x, (q x * s + (if A * m ≤ latticeEnergy u x then q x else 0)) := tsum_le_tsum pt
    _ = s + (∑' x, if A * m ≤ latticeEnergy u x then q x else 0) := by
      rw [tsum_add, ENNReal.tsum_mul_right, norm, one_mul]
    _ ≤ _ := add_le_add le_rfl (shell_bound u hT A)

/-- Given a normalized read kernel, a good-shell one-step estimate extends
to all starting states with no worst-case noise bound. -/
theorem row_restrict_shell {m : ℕ} (u A : ℝ) (q : (Fin m → ℤ) → ℝ≥0∞)
    (P : (Fin m → ℤ) → (Fin m → ℤ) → ℝ≥0∞) (pn : ∀ x, ∑' y, P x y = 1) (s : ℝ≥0∞)
    (good :
      ∀ (x : Fin m → ℤ),
        latticeEnergy u x < A * m →
          ∀ h : (Fin m → ℤ) → ℝ≥0∞,
            (∀ y, h y ≤ 1) → (∑' y, P x y * h y) ≤ (∑' y, q y * h y) + s)
    (x : Fin m → ℤ) (h : (Fin m → ℤ) → ℝ≥0∞) (hb : ∀ y, h y ≤ 1) :
    (∑' y, P x y * h y) ≤ (∑' y, q y * h y) + rowAllowance u A s x :=
  by
  unfold rowAllowance; split
  · calc
      _ ≤ ∑' y, P x y * 1 := tsum_le_tsum (fun y => mul_le_mul_right (hb y) _)
      _ = 1 := by simp [pn]
      _ ≤ _ := le_add_self
  · next hgood => exact good x (lt_of_not_ge hgood) h hb

/-- Joint clean-channel transfer for a full Gaussian specimen (take m=d+2), conditional
only on the good-row relaxation estimates of the first written/held step and the actual
read kernel. No per-step independence or full joint TV bound is a hypothesis. -/
theorem gibbs_joint_transfer {m : ℕ} (u A : ℝ) {T : ℝ} (hT : 0 < T)
    (B P : (Fin m → ℤ) → (Fin m → ℤ) → ℝ≥0∞) (bn : ∀ x, ∑' y, B x y = 1)
    (pn : ∀ x, ∑' y, P x y = 1) (s₀ s : ℝ≥0∞)
    (first :
      ∀ x,
        latticeEnergy u x < A * m →
          ∀ h : (Fin m → ℤ) → ℝ≥0∞,
            (∀ y, h y ≤ 1) → (∑' y, B x y * h y) ≤ (∑' y, gibbsProduct u T y * h y) + s₀)
    (later :
      ∀ x,
        latticeEnergy u x < A * m →
          ∀ h : (Fin m → ℤ) → ℝ≥0∞,
            (∀ y, h y ≤ 1) → (∑' y, P x y * h y) ≤ (∑' y, gibbsProduct u T y * h y) + s)
    (K : ℕ) (H : (Fin m → ℤ) → (Fin (K + 1) → (Fin m → ℤ)) → ℝ≥0∞) (hH : ∀ x ys, H x ys ≤ 1) :
    let q := @gibbsProduct m u T
    let tail := partitionRatio u T ^ m * ee (-(A * m) / (4 * T))
    holdReadTest q B P K H ≤
      holdReadTest q (fun _ => q) (fun _ => q) K H + (s₀ + tail) + K * (s + tail) :=
  by
  apply holdRead_hybrid (δ₀ := rowAllowance u A s₀) (δ := rowAllowance u A s)
  · exact rawIntegerMass_norm _ (thermalSite_norm u hT) m
  · exact pn
  · exact row_restrict_shell u A _ B bn s₀ first
  · exact row_restrict_shell u A _ P pn s later
  · exact allowance_mean u A hT s₀
  · exact allowance_mean u A hT s
  · exact hH

end
end C200.Physical

namespace C200.Physical
open U3 Finset
open scoped ENNReal
noncomputable section

/-- Physical charge ignores exactly the two fixed anchor positions. -/
def specimenCharge {d : ℕ} (x : Fin (d + 2) → ℤ) : G d :=
  Q (fun i => x i.succ.succ)

/-- Integrating one anchor leaves the complete independent equilibrium product on
the remaining sites. No finite truncation or conditional origin is introduced. -/
theorem erase_anchor (w : ℤ → ℝ≥0∞) (wn : ∑' n, w n = 1) {d : ℕ} (H : (Fin d → ℤ) → ℝ≥0∞) :
    (∑' x : Fin (d + 1) → ℤ, rawIntegerMass w x * H (fun i => x i.succ)) =
      ∑' xs : Fin d → ℤ, rawIntegerMass w xs * H xs :=
  by
  rw [← (Fin.consEquiv (fun _ : Fin (d + 1) => ℤ)).tsum_eq _, tsum_prod']
  simp only [Fin.consEquiv_apply, Fin.cons_succ]
  have fac (a : ℤ) (x : Fin d → ℤ) :
    rawIntegerMass w (Fin.cons a x) = w a * rawIntegerMass w x := by
    simp [rawIntegerMass, Fin.prod_univ_succ]
  simp only [fac, mul_assoc, ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, wn, one_mul]

/-- Exact equilibrium pushforward of all d+2 raw sites through the manuscript
charge, with both anchors integrated out and every rotor preimage retained. -/
theorem specimen_eval (w : ℤ → ℝ≥0∞) (wn : ∑' n, w n = 1) {d : ℕ} (H : G d → ℝ≥0∞) :
    (∑' x : Fin (d + 2) → ℤ, rawIntegerMass w x * H (specimenCharge x)) =
      ∑ g, integerCharge w d g * H g :=
  by
  have r := epush_eval (rawIntegerMass w) (Q (d := d)) H
  rw [tsum_fintype] at r; rw [show (∑ g, integerCharge w d g * H g) = _ from r]
  exact
    (erase_anchor w wn (fun b => H (Q (fun i => b i.succ)))).trans
      (erase_anchor w wn (fun a => H (Q a)))

/-- Exact pushforward of an iid trajectory under the same map at each step,
including functionals depending jointly on every endpoint in order. -/
theorem push_iid_path {X : Type*} {G : Type*} [Fintype G] (q : X → ℝ≥0∞) (p : G → ℝ≥0∞)
    (f : X → G) (hf : ∀ h : G → ℝ≥0∞, (∑' x, q x * h (f x)) = ∑ g, p g * h g) (K : ℕ) (x : X)
    (H : (Fin K → G) → ℝ≥0∞) :
    pathTest (fun _ => q) K x (fun xs => H (f ∘ xs)) =
      ∑ z : Fin K → G, (∏ i, p (z i)) * H z :=
  by
  classical
    induction K generalizing x with
  | zero =>
    simp only [pathTest, univ_unique, univ_eq_empty, prod_empty, one_mul, sum_singleton]
    exact congrArg H (Subsingleton.elim _ _)
  | succ K ih =>
    unfold pathTest
    have shift (a : X) (xs : Fin K → X) : f ∘ (Fin.cons a xs) = Fin.cons (f a) (f ∘ xs) := by
      funext i; exact Fin.cases rfl (fun _ => rfl) i
    simp_rw [shift]
    have ph (a : X) := ih a (fun z => H (Fin.cons (f a) z))
    conv_lhs => arg 1; intro a; rw [ph a]
    rw [hf (fun g => ∑ z : Fin K → G, (∏ i, p (z i)) * H (Fin.cons g z))]
    rw [← (Fin.consEquiv (fun _ : Fin (K + 1) => G)).sum_comp _, Fintype.sum_prod_type]
    apply sum_congr rfl; intro a ha
    simp [Fin.prod_univ_succ, mul_sum, mul_assoc]

/-- A complete report is one launch charge, reused by all read endpoints.
Neither endpoint signs nor the single initial sample have been averaged away. -/
def specimenReports {d k : ℕ} (c : G d) (x : Fin (d + 2) → ℤ)
    (ys : Fin k → (Fin (d + 2) → ℤ)) : Fin k → G d := fun i =>
  c + specimenCharge x - specimenCharge (ys i)

/-- Reflect independently sampled endpoint charges about one and the same origin.
The antipodal relabelling is a bijection of the original ordered report space. -/
theorem signed_iid (p : G d → ℝ≥0∞) (θ : G d) (K : ℕ) (H : (Fin K → G d) → ℝ≥0∞) :
    (∑ z : Fin K → G d, (∏ i, p (z i)) * H (fun i => θ - z i)) =
      ∑ y : Fin K → G d, (∏ i, p (θ - y i)) * H y :=
  by
  let e := Equiv.piCongrRight (fun _ : Fin K => antiShift θ)
  change (∑ z, _ * H (e z)) = _
  rw [← e.sum_comp (fun y => (∏ i, p (θ - y i)) * H y)]
  apply sum_congr rfl; intro y _; congr 1; apply prod_congr rfl; intro i _
  change p (y i) = p (θ - (θ - y i)); simp

/-- The independent comparison process on full specimens is exactly the
finite charge channel, tested against any bounded or extended-positive score. -/
theorem native_clean_channel (w : ℤ → ℝ≥0∞) (wn : ∑' n, w n = 1) {d : ℕ} (c : G d) (K : ℕ)
    (H : (Fin (K + 1) → G d) → ℝ≥0∞) :
    let q := @rawIntegerMass w (d + 2)
    let p := integerCharge w d
    holdReadTest q (fun _ => q) (fun _ => q) K (fun x ys => H (specimenReports c x ys)) =
      ∑ y : Fin (K + 1) → G d, (∑ z, p z * (∏ i, p (c + z - y i))) * H y :=
  by
  dsimp only
  let q := @rawIntegerMass w (d + 2)
  let p := integerCharge w d
  have line (x : Fin (d + 2) → ℤ) :
    (∑' y,
        q y * pathTest (fun _ => q) K y (fun ys => H (specimenReports c x (Fin.cons y ys)))) =
      ∑ zs : Fin (K + 1) → G d, (∏ i, p (zs i)) * H (fun i => c + specimenCharge x - zs i) :=
    by
    change pathTest (fun _ => q) (K + 1) x (fun ys => H (specimenReports c x ys)) = _
    exact
      push_iid_path q p specimenCharge (specimen_eval w wn) _ x
        (fun zs => H (fun i => c + specimenCharge x - zs i))
  change
    (∑' x,
        q x *
          (∑' y,
            q y *
              pathTest (fun _ => q) K y
                (fun ys => H (specimenReports c x (Fin.cons y ys))))) =
      _
  simp_rw [line]
  rw [specimen_eval w wn
      (fun g => ∑ zs : Fin (K + 1) → G d, (∏ i, p (zs i)) * H (fun i => c + g - zs i))]
  simp_rw [signed_iid p]
  simp only [mul_sum, sum_mul, mul_assoc]
  rw [sum_comm]

end
end C200.Physical

namespace C200.Physical
open U3 Finset
open scoped ENNReal
noncomputable section

/-- Put the finite maximal-error theorem and full lattice path integration in the
same scalar system without assuming that a non-integrable score has a real mean. -/
theorem native_clean_real (w : ℤ → ℝ≥0∞) (wn : ∑' n, w n = 1) {d : ℕ} (c : G d) (K : ℕ)
    (H : (Fin (K + 1) → G d) → ℝ) (hH : ∀ y, 0 ≤ H y) :
    let q := @rawIntegerMass w (d + 2)
    holdReadTest q (fun _ => q) (fun _ => q) K
        (fun x ys => ENNReal.ofReal (H (specimenReports c x ys))) =
      ENNReal.ofReal (∑ y : Fin (K + 1) → G d, givenWrite (chargeMass w d) c y * H y) :=
  by
  dsimp only
  rw [native_clean_channel w wn c K (fun y => ENNReal.ofReal (H y))]
  let p := integerCharge w d
  have hn := integerCharge_norm w wn d
  have e (z : G d) : ENNReal.ofReal (chargeMass w d z) = p z :=
    ENNReal.ofReal_toReal (finite_atom p hn _)
  have hpos (y : Fin (K + 1) → G d) : 0 ≤ givenWrite (chargeMass w d) c y :=
    sum_nonneg fun _ _ =>
      mul_nonneg ENNReal.toReal_nonneg (prod_nonneg fun _ _ => ENNReal.toReal_nonneg)
  rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => mul_nonneg (hpos i) (hH i))]
  apply sum_congr rfl; intro y _
  rw [ENNReal.ofReal_mul (hpos y)]; congr 1
  unfold givenWrite
  have mass0 (z : G d) : 0 ≤ chargeMass w d z * like (chargeMass w d) (c + z) y :=
    mul_nonneg ENNReal.toReal_nonneg (prod_nonneg fun _ _ => ENNReal.toReal_nonneg)
  rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => mass0 i)]
  apply sum_congr rfl; intro z _
  rw [ENNReal.ofReal_mul (show 0 ≤ chargeMass w d z from ENNReal.toReal_nonneg), e, like,
    ENNReal.ofReal_prod_of_nonneg
      (fun i _ => (show 0 ≤ chargeMass w d (c + z - y i) from ENNReal.toReal_nonneg))]
  congr 1; apply prod_congr rfl; intro j _; exact (e _).symm

/-- The physical failure score reads the signed vector from all endpoints of one
specimen and checks the same decoder at the transmitted message. -/
def specimenFailure {d k : ℕ} {M : Type*} (c : G d) (D : (Fin (k + 1) → G d) → M → ℝ) (m : M)
    (x : Fin (d + 2) → ℤ) (ys : Fin (k + 1) → (Fin (d + 2) → ℤ)) : ℝ≥0∞ :=
  ENNReal.ofReal (1 - D (specimenReports c x ys) m)

/-- Physical maximal-error code on the full d+2-site thermal specimen and its
single shared origin. The code depends only on the ideal noise/packing sets
and works simultaneously for every message; physical errors enter additively
through good-shell relaxation at write/hold and at subsequent reads. -/
theorem physical_maximal_code {M : Type*} [Fintype M] [Nonempty M] {d k : ℕ}
    (u A : ℝ) {T : ℝ} (hT : 0 < T) (S : Side d k → Finset (G d)) (s₀ s : ℝ≥0∞)
    (B : G d → (Fin (d + 2) → ℤ) → (Fin (d + 2) → ℤ) → ℝ≥0∞)
    (P : (Fin (d + 2) → ℤ) → (Fin (d + 2) → ℤ) → ℝ≥0∞) (bn : ∀ c x, ∑' y, B c x y = 1)
    (pn : ∀ x, ∑' y, P x y = 1)
    (first :
      ∀ c x,
        latticeEnergy u x < A * (d + 2 : ℕ) →
          ∀ h : (Fin (d + 2) → ℤ) → ℝ≥0∞,
            (∀ y, h y ≤ 1) → (∑' y, B c x y * h y) ≤ (∑' y, gibbsProduct u T y * h y) + s₀)
    (later :
      ∀ x,
        latticeEnergy u x < A * (d + 2 : ℕ) →
          ∀ h : (Fin (d + 2) → ℤ) → ℝ≥0∞,
            (∀ y, h y ≤ 1) → (∑' y, P x y * h y) ≤ (∑' y, gibbsProduct u T y * h y) + s) :
    let w := thermalSite u T
    let p := chargeMass w d
    let q := @gibbsProduct (d + 2) u T
    let tail := partitionRatio u T ^ (d + 2) * ee (-(A * (d + 2 : ℕ)) / (4 * T))
    ∃ (c : M → G d) (D : (Fin (k + 1) → G d) → M → ℝ),
      (∀ y m, D y m = 0 ∨ D y m = 1) ∧
        (∀ y, ∑ m, D y m ≤ 1) ∧
          ∀ m,
            holdReadTest q (B (c m)) P k (specimenFailure (c m) D m) ≤
              ENNReal.ofReal
                    (2 *
                      (missed p S +
                        (2 * (Fintype.card M : ℝ) - 1) * haarMass d *
                          (∑ t, sideNoise p t * (S t).card))) +
                  (s₀ + tail) +
                k * (s + tail) :=
  by
  classical
  dsimp only
  let w := thermalSite u T
  let p := chargeMass w d
  have wn : ∑' n, w n = 1 := thermalSite_norm u hT
  have pnorm : ∑ i, p i = 1 := toReal_norm _ (integerCharge_norm w wn d)
  obtain ⟨code, D, bin, hs, err⟩ :=
    maximal_report_code (M := M) p (fun _ => ENNReal.toReal_nonneg) pnorm S
  refine ⟨code, D, bin, hs, ?_⟩; intro m
  have hb (y : Fin (k + 1) → G d) : 0 ≤ 1 - D y m ∧ 1 - D y m ≤ 1 := by
    rcases bin y m with h | h <;> rw [h] <;> norm_num
  have eq := native_clean_real w wn (code m) k (fun y => 1 - D y m) (fun y => (hb y).1)
  have tid :
    (∑ y : Fin (k + 1) → G d, givenWrite p (code m) y * (1 - D y m)) =
      1 - (∑ y, givenWrite p (code m) y * D y m) :=
    by simp only [mul_sub, mul_one, sum_sub_distrib, givenWrite_sum p pnorm]
  rw [show (∑ y : Fin (k + 1) → G d, givenWrite (chargeMass w d) (code m) y * (1 - D y m)) = _
      from tid] at eq
  have clean := eq.le.trans (ENNReal.ofReal_le_ofReal (err m))
  have tr :=
    gibbs_joint_transfer u A hT (B (code m)) P (bn _) pn s₀ s (first _) later k
      (specimenFailure (code m) D m)
      (fun x ys => by
        unfold specimenFailure
        exact (ENNReal.ofReal_le_ofReal (hb _).2).trans_eq (by simp))
  exact tr.trans (add_le_add (add_le_add clean le_rfl) le_rfl)
end
end C200.Physical

namespace C200.Physical
open Finset U3
open scoped ENNReal
noncomputable section

/-- Expectation on a discrete, not necessarily finite space. -/
def eavg {X : Type*} (q h : X → ℝ≥0∞) :=
  ∑' x, q x * h x

/-- The average of a subunit test under a probability kernel is a subunit. -/
theorem eavg_le_one {X : Type*} (q h : X → ℝ≥0∞) (qn : ∑' x, q x = 1) (hb : ∀ x, h x ≤ 1) :
    eavg q h ≤ 1 := by
  calc
    _ ≤ ∑' x, q x * 1 := tsum_le_tsum fun x => mul_le_mul_right (hb x) _
    _ = _ := by simpa using qn

/-- Countable Jensen for the square and a bounded nonnegative score; there
is no assumption of finite support for the hold transition. -/
theorem eavg_square {X : Type*} (q h : X → ℝ≥0∞) (qn : ∑' x, q x = 1) (hb : ∀ x, h x ≤ 1) :
    (eavg q h) ^ 2 ≤ eavg q (fun x => h x ^ 2) :=
  by
  have pt (a b : X) : (2 : ℝ≥0∞) * (h a * h b) ≤ h a ^ 2 + h b ^ 2 :=
    by
    have fa := ne_top_of_le_ne_top ENNReal.one_ne_top (hb a)
    have fb := ne_top_of_le_ne_top ENNReal.one_ne_top (hb b)
    apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp
    simp only [ENNReal.toReal_mul, ENNReal.toReal_ofNat,
      ENNReal.toReal_add (ENNReal.pow_ne_top fa) (ENNReal.pow_ne_top fb), ENNReal.toReal_pow]
    nlinarith [sq_nonneg ((h a).toReal - (h b).toReal)]
  have cross : (eavg q h) ^ 2 = ∑' a, ∑' b, q a * (q b * (h a * h b)) :=
    by
    unfold eavg; rw [sq, ← ENNReal.tsum_mul_right]
    apply tsum_congr; intro a
    rw [← ENNReal.tsum_mul_left]; apply tsum_congr; intro b; ring
  have cc : (2 : ℝ≥0∞) * (eavg q h) ^ 2 ≤ 2 * eavg q (fun x => h x ^ 2) :=
    by
    rw [cross, ← ENNReal.tsum_mul_left]; simp_rw [← ENNReal.tsum_mul_left]
    calc
      _ ≤ ∑' a, ∑' b, q a * (q b * (h a ^ 2 + h b ^ 2)) :=
        tsum_le_tsum fun a =>
          tsum_le_tsum fun b => by
            calc
              _ = q a * (q b * (2 * (h a * h b))) := by ring
              _ ≤ _ := mul_le_mul_right (mul_le_mul_right (pt _ _) _) _
      _ = _ :=
        by
        simp only [mul_add, tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, qn,
          one_mul, eavg]
        ring
  have hc := mul_le_mul_right cc ((2 : ℝ≥0∞)⁻¹)
  simpa only [← mul_assoc,
    ENNReal.inv_mul_cancel (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num), one_mul] using hc

/-- Positive part of the discrepancy in a bounded row test. Bounding the
squared expectation of this error suffices; two-sided spectral contraction
is stronger than this hypothesis. -/
def rowDefect {X : Type*} (q : X → ℝ≥0∞) (P : X → X → ℝ≥0∞) (h : X → ℝ≥0∞) (x : X) :=
  eavg (P x) h - eavg q h

/-- Apply the read kernel after a deterministic-length closed-hold transition. -/
def ecompose {X : Type*} (H P : X → X → ℝ≥0∞) (x y : X) :=
  ∑' z, H x z * P z y

/-- Disintegrate the physical sequential hold/read kernel without evaluating any
infinite signed series. -/
theorem ecompose_avg {X : Type*} (H P : X → X → ℝ≥0∞) (h : X → ℝ≥0∞) (x : X) :
    eavg (ecompose H P x) h = eavg (H x) (fun z => eavg (P z) h) :=
  by
  unfold eavg ecompose; simp only [← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left]
  rw [tsum_comm]; apply tsum_congr; intro _; apply tsum_congr; intro _; ring

/-- Every stationary hold, however long and even if it never mixes the stored
charge, contracts the read's equilibrium-averaged squared test discrepancy. -/
theorem stationary_transfer {X : Type*} (q : X → ℝ≥0∞) (H P : X → X → ℝ≥0∞)
    (hn : ∀ x, ∑' z, H x z = 1) (pn : ∀ x, ∑' z, P x z = 1)
    (stationary : ∀ z, (∑' x, q x * H x z) = q z) (r : ℝ≥0∞) (h : X → ℝ≥0∞)
    (hb : ∀ x, h x ≤ 1) (gap : eavg q (fun x => rowDefect q P h x ^ 2) ≤ r) :
    eavg q (fun x => rowDefect q (ecompose H P) h x ^ 2) ≤ r :=
  by
  let a := rowDefect q P h
  have ha (z : X) : a z ≤ 1 := (tsub_le_self).trans (eavg_le_one _ _ (pn z) hb)
  have bound (x : X) : rowDefect q (ecompose H P) h x ≤ eavg (H x) a :=
    by
    apply tsub_le_iff_right.mpr
    rw [ecompose_avg]
    calc
      _ ≤ eavg (H x) (fun z => eavg q h + a z) :=
        tsum_le_tsum fun z =>
          mul_le_mul_right
            (by
              simpa [a, rowDefect, add_comm] using
                (show eavg (P z) h ≤ (eavg (P z) h - eavg q h) + eavg q h from le_tsub_add))
            _
      _ = _ := by simp [eavg, mul_add, tsum_add, ENNReal.tsum_mul_right, hn, add_comm]
  calc
    _ ≤ eavg q (fun x => eavg (H x) (fun z => a z ^ 2)) :=
      tsum_le_tsum fun x =>
        mul_le_mul_right ((pow_le_pow_left' (bound x) 2).trans (eavg_square _ a (hn x) ha)) _
    _ = eavg q (fun z => a z ^ 2) := by
      unfold eavg; simp only [← ENNReal.tsum_mul_left]; rw [tsum_comm]; apply tsum_congr;
      intro z
      simp_rw [← mul_assoc, ENNReal.tsum_mul_right, stationary]
    _ ≤ _ := gap

/-- Exact point mass of the true product Gibbs law, expressed by the actual
partition function and the unshifted full configuration energy. -/
theorem gaussian_atom {m : ℕ} (u : ℝ) {T : ℝ} (_hT : 0 < T) (x : Fin m → ℤ) :
    gibbsProduct u T x =
      ee (-(latticeEnergy u x) / (2 * T)) * ENNReal.ofReal ((∑' n, boltzmann u T n)⁻¹) ^ m :=
  by
  unfold gibbsProduct thermalSite
  have fac (i : Fin m) :
    ENNReal.ofReal (boltzmann u T (x i) / (∑' n, boltzmann u T n)) =
      ee (-((x i : ℝ) - u) ^ 2 / (2 * T)) * ENNReal.ofReal ((∑' n, boltzmann u T n)⁻¹) :=
    by
    rw [div_eq_mul_inv,
      ENNReal.ofReal_mul (show 0 ≤ boltzmann u T (x i) from (Real.exp_pos _).le)];
    rfl
  simp_rw [fac]; rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, ← ee_sum]
  congr 2; unfold latticeEnergy; rw [← sum_div, ← sum_neg_distrib]

/-- A binary write sends the energy E to at most 2E+2m, even for signed
unbounded input coordinates, uniformly over the written message. -/
theorem binary_write_shell {m : ℕ} (u : ℝ) (x : Fin m → ℤ) (b : Fin m → Bool) :
    latticeEnergy u (fun i => x i + bit (b i)) ≤ 2 * latticeEnergy u x + 2 * m :=
  by
  unfold latticeEnergy
  have hi (i : Fin m) : (↑(x i + bit (b i)) - u : ℝ) ^ 2 ≤ 2 * ((x i : ℝ) - u) ^ 2 + 2 := by
    cases hb : b i <;> simp [bit] <;>
      nlinarith [sq_nonneg ((x i : ℝ) - u - 1), sq_nonneg ((x i : ℝ) - u)]
  have hg := sum_le_sum (s := univ) (fun i _ => hi i)
  rw [sum_add_distrib, ← mul_sum] at hg; simpa [mul_comm] using hg

/-- A useful explicit uniform lower bound on the mass of every good-shell
point: exp(-Am/(2T))/Z^m. It remains positive on an unbounded lattice. -/
def shellFloor (u T A : ℝ) (m : ℕ) : ℝ≥0∞ :=
  ee (-(A * m) / (2 * T)) * ENNReal.ofReal ((∑' n, boltzmann u T n)⁻¹) ^ m

/-- All good starting points have the lower mass bound including after a
binary write, once the correspondingly enlarged energy threshold is used. -/
theorem shellFloor_le {m : ℕ} (u : ℝ) {T : ℝ} (hT : 0 < T) (A : ℝ) (x : Fin m → ℤ)
    (hx : latticeEnergy u x ≤ A * m) : shellFloor u T A m ≤ gibbsProduct u T x :=
  by
  rw [gaussian_atom u hT]; unfold shellFloor
  apply mul_le_mul_left; apply ENNReal.ofReal_le_ofReal; apply Real.exp_le_exp.mpr
  exact div_le_div_of_nonneg_right (neg_le_neg hx) (by positivity)

/-- A global squared relaxation bound controls every shell row. The user may set
the target s by comparing its square times the explicit point mass with the
global squared-error bound r; no worst-state mixing is assumed. -/
theorem row_of_square {X : Type*} (q : X → ℝ≥0∞) (P : X → X → ℝ≥0∞)
    (x : X) (f s r : ℝ≥0∞) (fp : f ≠ 0) (fn : f ≠ ∞) (fl : f ≤ q x) (budget : r ≤ f * s ^ 2)
    (h : X → ℝ≥0∞) (gap : eavg q (fun z => rowDefect q P h z ^ 2) ≤ r) :
    eavg (P x) h≤eavg q h+s := by
  have c : f*rowDefect q P h x^2 ≤ f*s^2 := calc
    _ ≤ q x*rowDefect q P h x^2 := mul_le_mul_left fl _
    _ ≤ eavg q (fun z => rowDefect q P h z^2) := le_tsum (fun z => q z*rowDefect q P h z^2) x
    _ ≤ _ := gap.trans budget
  have cc := mul_le_mul_right c f⁻¹
  rw [←mul_assoc,←mul_assoc,ENNReal.inv_mul_cancel fp fn,one_mul,one_mul] at cc
  have hsq : rowDefect q P h x ≤ s :=
    (ENNReal.rpow_le_rpow_iff (by norm_num : (0 : ℝ) < 2)).mp (by simpa using cc)
  simpa [add_comm] using (tsub_le_iff_right.mp hsq)

end
end C200.Physical

namespace C200.Physical
open U3 Finset
open scoped ENNReal
noncomputable section

/-- First two anchor sites never receive an information bit; the remaining
bits are the unique original address of the command. -/
def physicalBits {d : ℕ} (c : G d) : Fin (d + 2) → Bool :=
  Fin.cons false (Fin.cons false ((Equiv.ofBijective addr (addr_bijective d)).symm c))

/-- Apply a genuine coordinatewise binary write. -/
def writePoint {d : ℕ} (c : G d) (x : Fin (d + 2) → ℤ) : Fin (d + 2) → ℤ := fun i =>
  x i + bit (physicalBits c i)

/-- The implemented integer shift stores exactly the original charge plus the
desired codeword. The command does not overwrite the original thermal draw. -/
theorem writePoint_charge {d : ℕ} (c : G d) (x : Fin (d + 2) → ℤ) :
    specimenCharge (writePoint c x) = c + specimenCharge x :=
  by
  change
    Q
        ((fun i : Fin d => x i.succ.succ) +
          (fun i : Fin d => bit (physicalBits c i.succ.succ))) =
      _
  rw [Q_add]
  change _ + addr ((Equiv.ofBijective addr (addr_bijective d)).symm c) = _
  rw [show addr ((Equiv.ofBijective addr (addr_bijective d)).symm c) = c from
      (Equiv.ofBijective addr (addr_bijective d)).apply_symm_apply _];
  ac_rfl

/-- The actual signed current equals the clean report on any admissible path with
zero net hold and missed marks. This uses the donor's elementary move ledger. -/
theorem counted_clean {d : ℕ} (c : G d) (x y : Fin (d + 2) → ℤ) (es : List (Event d))
    (model :
      endpoint (fun i : Fin d => (writePoint c x) i.succ.succ) es = fun i : Fin d =>
        y i.succ.succ)
    (hold : total .hold es = 0) (seen : total .missed es = 0) :
    -total .seen es = c + specimenCharge x - specimenCharge y :=
  by
  rw [omitted_identity (fun i : Fin d => (writePoint c x) i.succ.succ) es, model, hold, seen]
  change specimenCharge (writePoint c x) + 0 - specimenCharge y + 0 = _
  simp [writePoint_charge]

/-- A binary write followed by an arbitrary closed stationary hold, then the
first full read interval. Its row is normalized. -/
def firstRead {d : ℕ} (H P : (Fin (d + 2) → ℤ) → (Fin (d + 2) → ℤ) → ℝ≥0∞) (c : G d)
    (x : Fin (d + 2) → ℤ) :=
  ecompose H P (writePoint c x)

/-- Composing two unrestricted countable stochastic transitions preserves total mass. -/
theorem firstRead_norm {d : ℕ} (H P : (Fin (d + 2) → ℤ) → (Fin (d + 2) → ℤ) → ℝ≥0∞)
    (hn : ∀ x, ∑' z, H x z = 1) (pn : ∀ x, ∑' z, P x z = 1) (c : G d) (x : Fin (d + 2) → ℤ) :
    ∑' y, firstRead H P c x y = 1 := by
  unfold firstRead ecompose; rw [tsum_comm]
  simp only [ENNReal.tsum_mul_left, pn, mul_one, hn]

/-- Useful Gibbs mass thresholds are finite and strictly positive, also when the
mean offset is shifted away from zero. -/
theorem shellFloor_positive (u A : ℝ) {T : ℝ} (hT : 0 < T) (m : ℕ) :
    shellFloor u T A m ≠ 0 ∧ shellFloor u T A m ≠ ∞ :=
  by
  unfold shellFloor ee
  constructor
  · exact
      mul_ne_zero (ne_of_gt (ENNReal.ofReal_pos.mpr (Real.exp_pos _)))
        (pow_ne_zero _ (ne_of_gt (ENNReal.ofReal_pos.mpr (inv_pos.mpr (partition_pos u hT)))))
  · finiteness

/-- All good-shell estimates after a binary write and after any length closed
hold and the later read rows follow from a *single* equilibrium L² contraction
bound of the read interval, not mixing of the hold and not separate row premises. -/
theorem shell_rows_of_gap {d : ℕ} (u A : ℝ) {T : ℝ} (hT : 0 < T)
    (H P : (Fin (d + 2) → ℤ) → (Fin (d + 2) → ℤ) → ℝ≥0∞) (hn : ∀ x, ∑' z, H x z = 1)
    (pn : ∀ x, ∑' z, P x z = 1)
    (stationary : ∀ z, (∑' x, gibbsProduct u T x * H x z) = gibbsProduct u T z)
    (r s₀ s : ℝ≥0∞) (first_budget : r ≤ shellFloor u T (2 * A + 2) (d + 2) * s₀ ^ 2)
    (later_budget : r ≤ shellFloor u T A (d + 2) * s ^ 2)
    (gap :
      ∀ h : (Fin (d + 2) → ℤ) → ℝ≥0∞,
        (∀ x, h x ≤ 1) →
          eavg (gibbsProduct u T) (fun z => rowDefect (gibbsProduct u T) P h z ^ 2) ≤ r)
    (x : Fin (d + 2) → ℤ) (good : latticeEnergy u x < A * (d + 2 : ℕ))
    (h : (Fin (d + 2) → ℤ) → ℝ≥0∞) (hb : ∀ x, h x ≤ 1) :
    (∀ c : G d, eavg (firstRead H P c x) h ≤ eavg (gibbsProduct u T) h + s₀) ∧
      eavg (P x) h ≤ eavg (gibbsProduct u T) h + s :=
  by
  constructor
  · intro c
    apply
      row_of_square _ (ecompose H P) (writePoint c x) _ _ r
        (shellFloor_positive u _ hT (d + 2)).1 (shellFloor_positive u _ hT (d + 2)).2 _
        first_budget
    · exact stationary_transfer _ H P hn pn stationary r h hb (gap h hb)
    · apply shellFloor_le u hT; have hw := binary_write_shell u x (physicalBits c)
      change latticeEnergy u (writePoint c x) ≤ 2 * latticeEnergy u x + 2 * (d + 2 : ℕ) at hw
      linarith
  · exact
      row_of_square _ P x _ _ r (shellFloor_positive u _ hT (d + 2)).1
        (shellFloor_positive u _ hT (d + 2)).2 (shellFloor_le u hT A x good.le) later_budget h
        (gap h hb)

/-- Ideal maximal-error code in the *native* untruncated thermal system, chosen
before any physical hold or its length is specified. -/
theorem native_ideal_code {M : Type*} [Fintype M] [Nonempty M] {d k : ℕ}
    (u : ℝ) {T : ℝ} (ht : 0 < T) (S : Side d k → Finset (G d)) :
    let w := thermalSite u T
    let p := chargeMass w d
    let q := @gibbsProduct (d + 2) u T
    ∃ (c : M → G d) (D : (Fin (k + 1) → G d) → M → ℝ),
      (∀ y m, D y m = 0 ∨ D y m = 1) ∧
        (∀ y, ∑ m, D y m ≤ 1) ∧
          ∀ m,
            holdReadTest q (fun _ => q) (fun _ => q) k (specimenFailure (c m) D m) ≤
              ENNReal.ofReal
                (2 *
                  (missed p S +
                    (2 * (Fintype.card M : ℝ) - 1) * haarMass d *
                      (∑ t, sideNoise p t * (S t).card))) :=
  by
  classical
  dsimp only
  let w := thermalSite u T
  let p := chargeMass w d
  have pn := toReal_norm _ (integerCharge_norm w (thermalSite_norm u ht) d)
  obtain ⟨c, D, bin, h1, err⟩ :=
    maximal_report_code (M := M) p (fun _ => ENNReal.toReal_nonneg) pn S
  refine ⟨c, D, bin, h1, ?_⟩; intro m
  have hb (y : Fin (k + 1) → G d) : 0 ≤ 1 - D y m := by
    rcases bin y m with h | h <;> rw [h] <;> norm_num
  have h := native_clean_real w (thermalSite_norm u ht) (c m) k (fun y => 1 - D y m) hb
  simp only [mul_sub, mul_one, sum_sub_distrib] at h
  rw [show (∑ y : Fin (k + 1) → G d, givenWrite (chargeMass w d) (c m) y) = 1 from
      givenWrite_sum p pn _ _] at h
  exact h.le.trans (ENNReal.ofReal_le_ofReal (err m))

/-- One binary storage code works simultaneously for every stationary closed
hold, regardless of its duration or whether it mixes between charge sectors.
The only dynamical quantitative condition is the read interval's L² relaxation
for equilibrium tests. The reported error is maximal over messages. -/
theorem uniform_physical_code {M : Type*} [Fintype M] [Nonempty M] {d k : ℕ}
    (u A : ℝ) {T : ℝ} (hT : 0 < T) (S : Side d k → Finset (G d))
    (P : (Fin (d + 2) → ℤ) → (Fin (d + 2) → ℤ) → ℝ≥0∞) (pn : ∀ x, ∑' y, P x y = 1)
    (r s₀ s : ℝ≥0∞) (first_budget : r ≤ shellFloor u T (2 * A + 2) (d + 2) * s₀ ^ 2)
    (later_budget : r ≤ shellFloor u T A (d + 2) * s ^ 2)
    (gap :
      ∀ h : (Fin (d + 2) → ℤ) → ℝ≥0∞,
        (∀ y, h y ≤ 1) →
          eavg (gibbsProduct u T) (fun z => rowDefect (gibbsProduct u T) P h z ^ 2) ≤ r) :
    let p := chargeMass (thermalSite u T) d
    let q := @gibbsProduct (d + 2) u T
    let tail := partitionRatio u T ^ (d + 2) * ee (-(A * (d + 2 : ℕ)) / (4 * T))
    ∃ (code : M → G d) (D : (Fin (k + 1) → G d) → M → ℝ),
      (∀ y m, D y m = 0 ∨ D y m = 1) ∧
        (∀ y, ∑ m, D y m ≤ 1) ∧
          ∀ H : (Fin (d + 2) → ℤ) → (Fin (d + 2) → ℤ) → ℝ≥0∞,
            (∀ x, ∑' z, H x z = 1) →
              (∀ z, (∑' x, q x * H x z) = q z) →
                ∀ m,
                  holdReadTest q (firstRead H P (code m)) P k (specimenFailure (code m) D m) ≤
                    ENNReal.ofReal
                          (2 *
                            (missed p S +
                              (2 * (Fintype.card M : ℝ) - 1) * haarMass d *
                                (∑ t, sideNoise p t * (S t).card))) +
                        (s₀ + tail) +
                      k * (s + tail) :=
  by
  classical
  dsimp only
  obtain ⟨code, D, bin, h1, bound⟩ := native_ideal_code (M := M) u hT S
  refine ⟨code, D, bin, h1, ?_⟩; intro H hn stationary m
  have rows :=
    shell_rows_of_gap u A hT H P hn pn stationary r s₀ s first_budget later_budget gap
  have hD (x ys) : specimenFailure (code m) D m x ys ≤ 1 := by
    unfold specimenFailure
    rcases bin (specimenReports (code m) x ys) m with h | h <;> simp [h]
  have tr :=
    gibbs_joint_transfer u A hT (firstRead H P (code m)) P (firstRead_norm H P hn pn _) pn s₀
      s (fun x hx h hb => (rows x hx h hb).1 (code m)) (fun x hx h hb => (rows x hx h hb).2) k
      (specimenFailure (code m) D m) hD
  exact tr.trans (add_le_add (add_le_add (bound m) le_rfl) le_rfl)

end
end C200.Physical

namespace C200.Physical
open U3 Finset
open scoped ENNReal
noncomputable section

/-- Exponential weights multiply over the actual integer number of sites. -/
theorem ee_nat_pow (x : ℝ) (m : ℕ) : ee x ^ m = ee (m * x) := by
  unfold ee
  rw [← ENNReal.ofReal_pow (Real.exp_pos _).le, Real.exp_nat_mul]

/-- Coefficient in the negative log of the least good-shell Gibbs point mass. -/
def atomExponent (u T A : ℝ) :=
  A / (2 * T) + Real.log (∑' n, boltzmann u T n)

/-- The true discrete partition function turns the point lower bound into
an exponential in the number of sites, with no hard coordinate constraint. -/
theorem shellFloor_exp (u A : ℝ) {T : ℝ} (hT : 0 < T) (m : ℕ) :
    shellFloor u T A m = ee (-(atomExponent u T A) * m) :=
  by
  let Z := ∑' n, boltzmann u T n
  have z : 0 < Z := partition_pos u hT
  have idz : ENNReal.ofReal Z⁻¹ = ee (-Real.log Z) := by
    unfold ee
    rw [Real.exp_neg, Real.exp_log z]
  change ee (-(A * m) / (2 * T)) * ENNReal.ofReal Z⁻¹ ^ m = _
  rw [idz, ee_nat_pow, ← ee_add]; congr 1; unfold atomExponent;
  change _ = -(A / (2 * T) + Real.log Z) * m; ring

/-- Choose the original energy truncation to meet a prescribed exponential
accuracy, using the actual ratio of discrete partition functions. -/
def shellCut (u T a : ℝ) :=
  4 * T * (a + Real.log ((∑' n, boltzmann u (2 * T) n) / (∑' n, boltzmann u T n)))

/-- At the chosen shell threshold, the discarded Gibbs mass is no larger
than exp(-am), with a verified simplification of the exact prefactor. -/
theorem chosen_tail (u a : ℝ) {T : ℝ} (hT : 0 < T) (m : ℕ) :
    partitionRatio u T ^ m * ee (-(shellCut u T a * m) / (4 * T)) = ee (-a * m) :=
  by
  let z := (∑' n, boltzmann u (2 * T) n) / (∑' n, boltzmann u T n)
  have zp : 0 < z := div_pos (partition_pos u (mul_pos (by norm_num) hT)) (partition_pos u hT)
  have hz : partitionRatio u T = ee (Real.log z) := by unfold ee; rw [Real.exp_log zp]; rfl
  rw [hz, ee_nat_pow, ← ee_add]; congr 1
  unfold shellCut
  dsimp only [z]; field_simp; ring

/-- Exponential rate required of the squared L² residual of one read. It
covers both the original shell and all binary translates before any closed hold. -/
def readExponent (u T a : ℝ) :=
  2 * a + |atomExponent u T (shellCut u T a)| + |atomExponent u T (2 * shellCut u T a + 2)| +
    1

/-- The actual deterministic interval is (constant)*(d+2)/γ, polynomial
whenever the specified sparse array's reciprocal read gap is polynomial. -/
def readInterval (u T a γ : ℝ) (m : ℕ) :=
  readExponent u T a * m / (2 * γ)

/-- Exactly evaluate the squared L² contraction after the designated interval. -/
theorem read_residual (u T a : ℝ) {γ : ℝ} (hg : 0 < γ) (m : ℕ) :
    ee (-(2 * γ) * readInterval u T a γ m) = ee (-(readExponent u T a) * m) := by
  unfold readInterval; congr 1; field_simp

/-- The two good-shell mass budgets in the uniform-hold coupling follow from a
single explicit read interval, uniformly in the binary message and system size. -/
theorem scheduled_budgets (u a : ℝ) {T : ℝ} (hT : 0 < T) {γ : ℝ} (hg : 0 < γ) (m : ℕ) :
    let A := shellCut u T a
    let s := ee (-a * m)
    let r := ee (-(2 * γ) * readInterval u T a γ m)
    r ≤ shellFloor u T (2 * A + 2) m * s ^ 2 ∧ r ≤ shellFloor u T A m * s ^ 2 :=
  by
  dsimp only
  rw [read_residual u T a hg, shellFloor_exp u _ hT, shellFloor_exp u _ hT, ee_nat_pow, ←
    ee_add, ← ee_add]
  let A := shellCut u T a
  let b := atomExponent u T A
  let c := atomExponent u T (2 * A + 2)
  have hb : b + 2 * a ≤ readExponent u T a := by
    change b + 2 * a ≤ 2 * a + |b| + |c| + 1
    linarith [le_abs_self b, abs_nonneg c]
  have hc : c + 2 * a ≤ readExponent u T a := by
    change c + 2 * a ≤ 2 * a + |b| + |c| + 1
    linarith [le_abs_self c, abs_nonneg b]
  have each (z : ℝ) (hz : z + 2 * a ≤ readExponent u T a) :
    ee (-(readExponent u T a) * m) ≤ ee (-z * m + (2 : ℝ) * (-a * m)) :=
    by
    apply ENNReal.ofReal_le_ofReal; apply Real.exp_le_exp.mpr
    nlinarith [mul_le_mul_of_nonneg_right hz (Nat.cast_nonneg m : 0 ≤ (m : ℝ))]
  exact ⟨each c hc, each b hb⟩

/-- Quantitative physical coding reduction from one true read-gap estimate, at
a chosen exponential tolerance and read time. For fixed k the total non-coding
penalty is at most 2(k+1)exp(-a(d+2)), including all thermal tails. One code
works for every closed hold simultaneously, without assuming rowwise mixing. -/
theorem scheduled_physical_code {M : Type*} [Fintype M] [Nonempty M] {d k : ℕ}
    (u a : ℝ) {T γ : ℝ} (hT : 0 < T) (hg : 0 < γ) (S : Side d k → Finset (G d))
    (P : (Fin (d + 2) → ℤ) → (Fin (d + 2) → ℤ) → ℝ≥0∞) (pn : ∀ x, ∑' y, P x y = 1)
    (gap :
      ∀ h : (Fin (d + 2) → ℤ) → ℝ≥0∞,
        (∀ y, h y ≤ 1) →
          eavg (gibbsProduct u T) (fun z => rowDefect (gibbsProduct u T) P h z ^ 2) ≤
            ee (-(2 * γ) * readInterval u T a γ (d + 2))) :
    let p := chargeMass (thermalSite u T) d
    let q := @gibbsProduct (d + 2) u T
    ∃ (code : M → G d) (D : (Fin (k + 1) → G d) → M → ℝ),
      (∀ y m, D y m = 0 ∨ D y m = 1) ∧
        (∀ y, ∑ m, D y m ≤ 1) ∧
          ∀ H : (Fin (d + 2) → ℤ) → (Fin (d + 2) → ℤ) → ℝ≥0∞,
            (∀ x, ∑' z, H x z = 1) →
              (∀ z, (∑' x, q x * H x z) = q z) →
                ∀ m,
                  holdReadTest q (firstRead H P (code m)) P k (specimenFailure (code m) D m) ≤
                    ENNReal.ofReal
                        (2 *
                          (missed p S +
                            (2 * (Fintype.card M : ℝ) - 1) * haarMass d *
                              (∑ t, sideNoise p t * (S t).card))) +
                      (2 * ((k : ℝ≥0∞) + 1)) * ee (-a * (d + 2 : ℕ)) :=
  by
  classical
  dsimp only
  have budgets := scheduled_budgets u a hT hg (d + 2)
  obtain ⟨code, D, bb, hh, all⟩ :=
    uniform_physical_code (M := M) u (shellCut u T a) hT S P pn _ _ _ budgets.1 budgets.2 gap
  refine ⟨code, D, bb, hh, ?_⟩; intro H hn inv m
  have hb := all H hn inv m
  rw [chosen_tail u a hT] at hb
  convert hb using 1; ring
end
end C200.Physical
