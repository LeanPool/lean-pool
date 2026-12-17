/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.C200NearCapacity

/-! # Exact integer-numerator scalar convolution for the actual coding table -/

@[expose] public section

namespace C200.Coding
open Finset U3
section
variable {G X : Type*} [AddCommGroup G] [Fintype X]

/-- An eager integer row; each output state performs one multiplication and
one accumulation for every scalar digit, with no denominator arithmetic. -/
def numStep (A : Alphabet G) (a : X → ℕ) (s : X → G) (v : Vector ℕ A.size) :
    Vector ℕ A.size :=
  Vector.ofFn (fun i => ∑ x, a x * v[A.index (A.label i - s x)])

/-- Several raw coordinates of one physical site are independent. Their
successive convolution is performed on stored rows, not on raw tuples. -/
def numBatch (A : Alphabet G) :
    (m : ℕ) → (Fin m → X → ℕ) → (Fin m → X → G) → Vector ℕ A.size → Vector ℕ A.size
  | 0, _, _, v => v
  | m + 1, a, s, v =>
    numStep A (a (Fin.last m)) (s (Fin.last m))
      (numBatch A m (a ∘ Fin.castSucc) (s ∘ Fin.castSucc) v)

/-- The eager scalar loop agrees exactly with simultaneous raw-site
convolution, including repeated/shared coordinates in the export map. -/
theorem batch_exact (A : Alphabet G) (m : ℕ) (a : Fin m → X → ℕ) (s : Fin m → X → G)
    (v : Vector ℕ A.size) (g : G) :
    (numBatch A m a s v)[A.index g] =
      ∑ x : Fin m → X, (∏ j, a j (x j)) * v[A.index (g - ∑ j, s j (x j))] :=
  by
  induction m generalizing g with
  | zero => simp [numBatch]
  | succ m ih =>
    rw [← (Fin.snocEquiv (fun _ : Fin (m + 1) => X)).sum_comp]
    simp only [Fintype.sum_prod_type, Fin.snocEquiv_apply, Fin.prod_univ_castSucc,
      Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
    simp only [numBatch, numStep, ih, Function.comp_apply, Fin.getElem_fin, mul_sum,
      Vector.getElem_ofFn, Fin.eta, A.inverse]
    apply sum_congr rfl; intro last _
    apply sum_congr rfl; intro x _
    have e :=
      congrArg (fun g : G => v[A.index g])
        (show
          g - s (Fin.last m) last - ∑ i, s i.castSucc (x i) =
            g - ((∑ i, s i.castSucc (x i)) + s (Fin.last m) last)
          by abel)
    apply Eq.trans (mul_left_comm _ _ _)
    apply Eq.trans (mul_assoc _ _ _).symm
    exact congrArg (fun t => (∏ j, a j.castSucc (x j)) * a (Fin.last m) last * t) e

/-- After one scalar step each entry is at most its new common denominator.
In particular the nonnegative partial row additions are bounded by that same value. -/
theorem step_budget (A : Alphabet G) (a : X → ℕ) (s : X → G) (v : Vector ℕ A.size) {D B : ℕ}
    (norm : ∑ x, a x = D) (bv : ∀ i : Fin A.size, v[i] ≤ B) (i : Fin A.size) :
    (numStep A a s v)[i] ≤ D * B := by
  simp only [numStep, Fin.getElem_fin, Vector.getElem_ofFn, Fin.eta]
  rw [← norm, sum_mul]; apply sum_le_sum; intro x _
  apply Nat.mul_le_mul_left; exact bv _

/-- Full-site intermediates never exceed the product of the actually used
one-site denominators. No denominator multiplication across output states. -/
theorem batch_budget (A : Alphabet G) (m : ℕ) (a : Fin m → X → ℕ) (s : Fin m → X → G)
    (v : Vector ℕ A.size) (D : Fin m → ℕ) {B : ℕ} (norm : ∀ j, ∑ x, a j x = D j)
    (bv : ∀ i : Fin A.size, v[i] ≤ B) (i : Fin A.size) :
    (numBatch A m a s v)[i] ≤ (∏ j, D j) * B := by
  induction m generalizing i with
  | zero => simpa [numBatch] using bv i
  | succ m ih =>
    rw [numBatch, Fin.prod_univ_castSucc]
    have h :=
      step_budget A (a (Fin.last m)) (s (Fin.last m)) _ (norm _)
        (fun j =>
          ih (a ∘ Fin.castSucc) (s ∘ Fin.castSucc) (D ∘ Fin.castSucc) (fun j => norm _) j)
        i
    dsimp only [Function.comp_apply] at h
    simpa only [mul_assoc, mul_left_comm, mul_comm] using h

/-- Iterate full-site scalar convolution in exact integer arithmetic. At step n the
old vector is materialized once; there is no recursive traversal of histories. -/
def numDP [DecidableEq G] (A : Alphabet G) (m : ℕ) (a : Fin m → X → ℕ)
    (s : ℕ → Fin m → X → G) : ℕ → Vector ℕ A.size
  | 0 => Vector.ofFn (fun i => if A.label i = 0 then 1 else 0)
  | n + 1 => numBatch A m a (s n) (numDP A m a s n)

/-- The materialized integer DP implements the exact rational coding recurrence,
with a single known denominator for the entire table. -/
theorem numDP_exact [DecidableEq G] (A : Alphabet G) (m : ℕ) (a : Fin m → X → ℕ) (D : ℕ)
    (dpos : 0 < D) (s : ℕ → Fin m → X → G) (n : ℕ) (g : G) :
    ((numDP A m a s n)[A.index g] : ℚ) =
      (D : ℚ) ^ n *
        tableDP (fun _ (x : Fin m → X) => (∏ j, (a j (x j) : ℚ)) / D)
          (fun i x => ∑ j, s i j (x j)) n g :=
  by
  have dp : (D : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt dpos
  induction n generalizing g with
  | zero => by_cases z : g = 0 <;> simp [numDP, tableDP, A.inverse, z]
  | succ n
    ih =>
    rw [numDP, batch_exact, Nat.cast_sum, tableDP, shiftStep, Finset.mul_sum]
    apply sum_congr rfl; intro x _
    rw [Nat.cast_mul, Nat.cast_prod, ih, pow_succ]
    field_simp

/-- The maximum numerator of *each completed state*, with one common denominator
for all states and all table lookups, including mixed signed output rows. -/
theorem numDP_budget [DecidableEq G] (A : Alphabet G) (m : ℕ) (a : Fin m → X → ℕ)
    (D : Fin m → ℕ) (norm : ∀ j, ∑ x, a j x = D j) (s : ℕ → Fin m → X → G) (n : ℕ)
    (i : Fin A.size) : (numDP A m a s n)[i] ≤ (∏ j, D j) ^ n := by
  induction n generalizing i with
  | zero =>
    simp only [numDP, Fin.getElem_fin, Vector.getElem_ofFn, Fin.eta, pow_zero]
    split <;> decide
  | succ n ih =>
    rw [numDP, pow_succ']
    exact batch_budget A m a (s n) _ D norm ih i

/-- An integer with a common dyadic denominator 2^P needs at most P+1 bits
in its numerator. This bound applies even when an intermediate row has an atom of mass one. -/
theorem numerator_bits [DecidableEq G] (A : Alphabet G) (m : ℕ) (a : Fin m → X → ℕ)
    (power : Fin m → ℕ) (norm : ∀ j, ∑ x, a j x = 2 ^ (power j)) (s : ℕ → Fin m → X → G)
    (n : ℕ) (i : Fin A.size) : (numDP A m a s n)[i] < 2 ^ (n * (∑ j, power j) + 1) :=
  by
  have h := numDP_budget A m a (fun j => 2 ^ (power j)) norm s n i
  rw [prod_pow_eq_pow_sum, ← pow_mul, mul_comm _ n] at h
  apply lt_of_le_of_lt h
  rw [pow_succ]; have hh : 0 < (2 : ℕ) ^ (n * ∑ j, power j) := by positivity
  omega

/-- Executed multiplication visits are paired with the product inside the same
scalar sum, rather than counted from unrelated matrix dimensions. -/
def countedStep (A : Alphabet G) (a : X → ℕ) (s : X → G) (v : Vector ℕ A.size) :
    Vector ℕ A.size × ℕ :=
  let row : Vector (ℕ × ℕ) A.size :=
    Vector.ofFn (fun i => ∑ x, (a x * v[A.index (A.label i - s x)], 1))
  (row.map Prod.fst, ∑ i : Fin A.size, row[i].2)

/-- The actual instrumented update returns both the right numerator row and
its exact operation count, one MAC per raw-digit/state pair. -/
theorem counted_step_eq (A : Alphabet G) (a : X → ℕ) (s : X → G) (v : Vector ℕ A.size) :
    countedStep A a s v = (numStep A a s v, A.size * Fintype.card X) :=
  by
  apply Prod.ext
  · apply Vector.ext; intro i hi
    simp [countedStep, numStep, Prod.fst_sum]
  · simp [countedStep, Prod.snd_sum]

/-- Accumulate the instrumented scalar visit counts while actually advancing
every one of the raw-site steps. -/
def countedBatch (A : Alphabet G) :
    (m : ℕ) →
      (Fin m → X → ℕ) → (Fin m → X → G) → (Vector ℕ A.size × ℕ) → (Vector ℕ A.size × ℕ)
  | 0, _, _, v => v
  | m + 1, a, s, v =>
    let prev := countedBatch A m (a ∘ Fin.castSucc) (s ∘ Fin.castSucc) v
    let step := countedStep A (a (Fin.last m)) (s (Fin.last m)) prev.1
    (step.1, prev.2 + step.2)

/-- The instrumented one-site multi-coordinate routine exactly refines the
working integer table and adds only m times the scalar row cost. -/
theorem counted_batch_eq (A : Alphabet G) (m : ℕ) (a : Fin m → X → ℕ) (s : Fin m → X → G)
    (v : Vector ℕ A.size × ℕ) :
    countedBatch A m a s v = (numBatch A m a s v.1, v.2 + m * (A.size * Fintype.card X)) := by
  induction m with
  | zero => simp [countedBatch, numBatch]
  | succ m ih =>
    simp [countedBatch, numBatch, ih, counted_step_eq, Nat.add_mul, Nat.add_assoc]

/-- Depth-many measured updates, without any recomputation of preceding rows. -/
def countedDP [DecidableEq G] (A : Alphabet G) (m : ℕ) (a : Fin m → X → ℕ)
    (s : ℕ → Fin m → X → G) : ℕ → (Vector ℕ A.size × ℕ)
  | 0 => (numDP A m a s 0, 0)
  | i + 1 => countedBatch A m a (s i) (countedDP A m a s i)

/-- The complete dense loop counts exactly n·m·number-of-states·number-of-symbols
multiplications and accumulations, in the same run that computes the numerator. -/
theorem counted_dp_eq [DecidableEq G] (A : Alphabet G) (m : ℕ) (a : Fin m → X → ℕ)
    (s : ℕ → Fin m → X → G) (n : ℕ) :
    countedDP A m a s n = (numDP A m a s n, n * (m * (A.size * Fintype.card X))) := by
  induction n with
  | zero => simp [countedDP]
  | succ n ih => simp [countedDP, numDP, counted_batch_eq, ih, Nat.add_mul]

end

/-- Contribution of ONE raw scalar coordinate to every read: the blank
contributes simultaneously to all exports, and a coincident read cancels it. -/
def scalarShift {X : Type*} {R k L : ℕ} (blank : Fin R) (read : Fin (k + 1) → Fin R)
    (e : X → ℤ) (i : ℕ) (j : Fin R) (x : X) : Bundle L k := fun r =>
  (if j = blank then (W L i * e x : ℤ) else 0 : ℤ) -
    (if j = read r then W L i * e x else 0 : ℤ)

/-- The per-coordinate displacement vector agrees with the existing native
joint recurrence, for every signed weight, blank, and read tuple. -/
theorem scalar_columns {X : Type*} {R k L : ℕ} (blank : Fin R) (read : Fin (k + 1) → Fin R)
    (e : X → ℤ) (i : ℕ) (x : Fin R → X) :
    (∑ j, scalarShift (L := L) blank read e i j (x j)) =
      column k L (fun j z => e (z blank) - e (z (read j))) i x :=
  by
  funext r
  simp only [Finset.sum_apply, scalarShift, Int.cast_ite, Int.cast_zero,
    Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true, column,
    Int.cast_sub, mul_sub]

/-- Integer scalar-convolution result equals the exact finite rational joint
table used by certified_inner. Thus resource counts for scalar loops apply to
the proved object, not merely to an unrelated table of the same dimension. -/
theorem integer_native_table {X : Type*} [Fintype X] {R k L : ℕ} (A : Alphabet (Bundle L k))
    (a : Fin R → X → ℕ) (D : Fin R → ℕ) (hp : ∀ j, 0 < D j) (e : X → ℤ) (blank : Fin R)
    (read : Fin (k + 1) → Fin R) (g : Bundle L k) :
    ((numDP A R a (scalarShift blank read e) L)[A.index g] : ℚ) =
      ((∏ j, D j : ℕ) : ℚ) ^ L *
        finiteReport R k L (fun j x => (a j x : ℚ) / D j) e blank read g :=
  by
  have h :=
    numDP_exact A R a (∏ j, D j) (Finset.prod_pos (fun j _ => hp j))
      (scalarShift blank read e) L g
  have p :
    (fun (_ : ℕ) (x : Fin R → X) => (∏ j, (a j (x j) : ℚ)) / (∏ j, D j : ℕ)) = fun _ x =>
      ∏ j, ((a j (x j) : ℚ) / D j) :=
    by
    funext n x
    rw [Finset.prod_div_distrib, Nat.cast_prod]
  have s :
    (fun i (x : Fin R → X) => ∑ j, scalarShift (L := L) blank read e i j (x j)) =
      column k L (fun j z => e (z blank) - e (z (read j))) :=
    by funext i x; exact scalar_columns ..
  rw [p, s] at h; exact h

/-- Explicit radix enumeration of the native (Z/2^L)^(k+1) state: encode
by a mixed-digit positional sum and decode it again by division/remainder. -/
def nativeAlphabet (L k : ℕ) : Alphabet (Bundle L k)
    where
  size := (2 ^ L) ^ (k + 1)
  index := fun g => finFunctionFinEquiv (fun j => ⟨(g j).val, (g j).val_lt⟩)
  label := fun x j => ((finFunctionFinEquiv.symm x j : Fin (2 ^ L)) : ℕ)
  inverse := by
    intro g; funext j
    simp

/-- The algorithm on its actual full native state has polynomially many entries
at the proven integer-logarithmic block geometry. -/
theorem full_state_bound (M d k : ℕ) :
    (nativeAlphabet (geom M d) k).size ≤ (2 * (d + 1)) ^ (M * (k + 1)) :=
  by
  change (2 ^ (bitWindow d * M)) ^ (k + 1) ≤ _
  have l : 2 ^ (bitWindow d) ≤ 2 * (d + 1) :=
    by
    unfold bitWindow; rw [Nat.log2_eq_log_two, pow_succ, Nat.mul_comm];
    apply Nat.mul_le_mul_left
    exact Nat.pow_log_le_self 2 (Nat.succ_ne_zero d)
  rw [pow_mul, ← pow_mul]
  exact Nat.pow_le_pow_left l _

/-- With per-site dyadic numerators the integer DP on the *actual* native
alphabet returns, in that same run, the certified table numerator and exact
number of MACs. Its maximum bit width is LΣp+1. -/
theorem native_measured {X : Type*} [Fintype X] {R k L : ℕ} (a : Fin R → X → ℕ)
    (p : Fin R → ℕ) (norm : ∀ j, ∑ x, a j x = 2 ^ (p j)) (e : X → ℤ) (blank : Fin R)
    (read : Fin (k + 1) → Fin R) (g : Bundle L k) :
    let A := nativeAlphabet L k
    let out := countedDP A R a (scalarShift blank read e) L
    (out.1[A.index g] : ℚ) =
        ((2 : ℚ) ^ (L * ∑ j, p j)) *
          finiteReport R k L (fun j x => (a j x : ℚ) / 2 ^ (p j)) e blank read g ∧
      out.1[A.index g] < 2 ^ (L * (∑ j, p j) + 1) ∧
        out.2 = L * (R * (((2 ^ L) ^ (k + 1)) * Fintype.card X)) :=
  by
  intro A out
  dsimp only [out]; rw [counted_dp_eq]
  have h :=
    integer_native_table A a (fun j => 2 ^ (p j)) (fun _ => by positivity) e blank read g
  rw [Finset.prod_pow_eq_pow_sum] at h
  push_cast at h
  rw [← pow_mul, mul_comm _ L] at h
  exact ⟨h, numerator_bits A R a p norm _ L _, rfl⟩

end C200.Coding
