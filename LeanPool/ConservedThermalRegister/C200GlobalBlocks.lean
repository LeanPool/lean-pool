/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.C200OriginalRead

/-! # Exact raw-block law for windows cut out of one entire physical specimen -/

@[expose] public section

namespace C200.Coding
open C200.Entropy.Pulse C200.Physical U3 Finset Real
open scoped ENNReal
noncomputable section

/-- Complete contiguous active blocks, with a possible unused high suffix b. -/
def activeRaw {R : ℕ} (n L b : ℕ) (x : Fin (n * L + b) → Fin R → ℤ) :=
  blockEquiv (Fin R → ℤ) n L (fun j => x (j.castAdd b))

/-- The i-th complete block is seated in this actual charge register. -/
theorem block_fits {n : ℕ} (L b : ℕ) (i : Fin n) : L * i.val + L ≤ n * L + b :=
  by
  have h := Nat.mul_le_mul_left L i.isLt
  rw [Nat.mul_succ, Nat.mul_comm L n] at h
  omega

/-- The raw block pulled back under the product-law reindexing is exactly the
one used in computing the hard decision's raw event. -/
theorem active_at {R n : ℕ} (L b : ℕ) (x : Fin (n * L + b) → Fin R → ℤ) (i : Fin n)
    (j : Fin L) :
    activeRaw n L b x i j = x (segment (n * L + b) (L * i.val) L (block_fits L b i) j) :=
  by
  change x ((finProdFinEquiv (i, j)).castAdd b) = _
  congr 1; apply Fin.ext; simp [finProdFinEquiv, segment, add_comm]

/-- On a prefix of active sites, marginalizing any unused trailing digits
preserves the complete true product law, including unbounded integer rotors. -/
theorem prefix_mass {R : ℕ} (a b : ℕ) (u T : Fin R → ℝ) (hT : ∀ j, 0 < T j)
    (f : (Fin a → Fin R → ℤ) → ℝ≥0∞) :
    (∑' x : Fin (a + b) → Fin R → ℤ,
        thermalGrid R (a + b) u T x * f (fun j => x (j.castAdd b))) =
      ∑' y, thermalGrid R a u T y * f y :=
  by
  rw [← (Fin.appendEquiv (α := Fin R → ℤ) a b).tsum_eq _, tsum_prod']
  have fact (y : Fin a → Fin R → ℤ) (z : Fin b → Fin R → ℤ) :
    thermalGrid R (a + b) u T (Fin.append y z) =
      thermalGrid R a u T y * thermalGrid R b u T z :=
    by unfold thermalGrid; rw [Fin.prod_univ_add]; simp
  apply tsum_congr; intro y
  change
    (∑' z : Fin b → Fin R → ℤ,
        thermalGrid R (a + b) u T (Fin.append y z) *
          f (fun j => Fin.append y z (j.castAdd b))) =
      _
  simp only [fact, Fin.append_left]
  simp_rw [mul_right_comm _ (thermalGrid R b u T _) (f y)]
  rw [ENNReal.tsum_mul_left, (thermal_grid_law R b u T hT).1, mul_one]

/-- All active raw blocks really are independent by an exact reindexing of
the full original specimen and marginalization of its unused sites. -/
theorem actual_blocks_mass {R : ℕ} (n L b : ℕ) (u T : Fin R → ℝ) (hT : ∀ j, 0 < T j)
    (f : (Fin n → Fin L → Fin R → ℤ) → ℝ≥0∞) :
    (∑' x : Fin (n * L + b) → Fin R → ℤ,
        thermalGrid R (n * L + b) u T x * f (activeRaw n L b x)) =
      ∑' y : Fin n → Fin L → Fin R → ℤ, (∏ i, thermalGrid R L u T (y i)) * f y :=
  by
  let e := blockEquiv (Fin R → ℤ) n L
  change (∑' x, thermalGrid R (n * L + b) u T x * (f ∘ e) (fun j => x (j.castAdd b))) = _
  rw [prefix_mass _ _ u T hT]
  rw [←
    e.tsum_eq (fun y : Fin n → Fin L → Fin R → ℤ => (∏ i, thermalGrid R L u T (y i)) * f y)]
  apply tsum_congr; intro x
  dsimp only [Function.comp_apply]
  congr 1
  unfold thermalGrid
  rw [←
    Equiv.prod_comp (finProdFinEquiv (m := n) (n := L))
      (fun i : Fin (n * L) => ∏ j, thermalSite (u j) (T j) (x i j)),
    Fintype.prod_prod_type]
  rfl

/-- A test applied to a native thermal noise bundle measures the same event on
the original raw block as on its complete finite report table. -/
theorem report_event {R k : ℕ} (L : ℕ) (u T : Fin R → ℝ) (blank : Fin R)
    (read : Fin (k + 1) → Fin R) (B : Bundle L k → Bool) :
    (∑' x : Fin L → Fin R → ℤ,
        if B (fun j => Q (shared blank read j ∘ x)) then thermalGrid R L u T x else 0) =
      ∑ y, if B y then directLaw R (k + 1) L u T (shared blank read) y else 0 :=
  by
  let w := thermalGrid R L u T
  let J := fun (x : Fin L → Fin R → ℤ) j => Q (shared blank read j ∘ x)
  have ex := epush_eval w J (fun y => if B y then 1 else 0)
  rw [tsum_fintype] at ex
  simpa only [mul_ite, mul_one, mul_zero, directLaw, w, J] using ex.symm

/-- A threshold on raw failure flags in the actual specimen has mass at most
2^n p^s, even if the observable hard decisions are correlated. -/
theorem native_threshold {R k : ℕ} (n L b : ℕ) (u T : Fin R → ℝ) (hT : ∀ j, 0 < T j)
    (blank : Fin R) (read : Fin (k + 1) → Fin R) (B : Fin n → Bundle L k → Bool) (p : ℝ≥0∞)
    (hp : p ≤ 1)
    (hb :
      ∀ i, (∑ y, if B i y then directLaw R (k + 1) L u T (shared blank read) y else 0) ≤ p)
    (s : ℕ) :
    (∑' x : Fin (n * L + b) → Fin R → ℤ,
        if
            s ≤
              nflags
                (fun i =>
                  B i (windowNoise (L * i.val) L (block_fits L b i) blank read x)) then
          thermalGrid R (n * L + b) u T x
        else 0) ≤
      2 ^ n * p ^ s :=
  by
  let F := fun (i : Fin n) (x : Fin L → Fin R → ℤ) =>
    B i (fun j => Q (shared blank read j ∘ x))
  let f := fun x : Fin n → Fin L → Fin R → ℤ =>
    if s ≤ nflags (flagged F x) then (1 : ℝ≥0∞) else 0
  have law := actual_blocks_mass n L b u T hT f
  have atc (x : Fin (n * L + b) → Fin R → ℤ) :
    flagged F (activeRaw n L b x) = fun i =>
      B i (windowNoise (L * i.val) L (block_fits L b i) blank read x) :=
    by
    funext i; apply congrArg (B i); funext j
    congr 1
    funext z
    change activeRaw n L b x i z blank - activeRaw n L b x i z (read j) = _
    rw [active_at]
  have raw :=
    raw_threshold (fun _ : Fin n => thermalGrid R L u T)
      (fun _ => (thermal_grid_law R L u T hT).1) F p hp
      (fun i => (report_event L u T blank read (B i)).le.trans (hb i)) s
  simpa only [f, mul_ite, mul_one, mul_zero, atc] using
    law.le.trans
      (show _ ≤ 2 ^ n * p ^ s from by simpa only [f, mul_ite, mul_one, mul_zero] using raw)

end
end C200.Coding
