/-
Copyright (c) 2026 Chaos EMB. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chaos EMB
-/
module

public import LeanPool.ComplexityBarriers.Enumeration
public import Mathlib.Basic.Real.Basic
import LeanPool.CircuitComplexity.Internal.NF
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Boolean Circuit Counting, Parity Orthogonality, and DNF Lower Bounds

Adapted from `lean/PvsNPCircuitLowerBounds.lean`.
The upstream MIT notice is in `LeanPool/ComplexityBarriers.lean`.

* `pnp_13a_shannon_counting_lower_bound` uses a Shannon-style counting argument. If the
  explicit upper bound `(s + 1) * (2 + n + s + s * s) ^ s` for the valid gate lists is
  less than `2 ^ (2 ^ n)`, some `n`-input Boolean function escapes all those circuits.
* `pnp_14a_subdegree_boolean_disagreement_half` proves exact agreement and disagreement counts
  with parity for a `±1`-valued sum of real functions. Each summand omits at least one of the
  first `n` coordinates. See Linial–Mansour–Nisan, [§2.1](https://doi.org/10.1145/174130.174138),
  for the Fourier basis on the Boolean cube.
* `pnp_15a_parity_dnf_width_ge_n` bounds the width of a satisfiable term implying parity, and
  `pnp_15b_parity_dnf_size_ge_two_pow` bounds the size of a list DNF computing parity.
  The size proof specializes the terms to `Fin n → Bool` and applies the existing
  `CircuitComplexity.DNF.flip_complexity_lb`.
-/

@[expose] public section

namespace ComplexityBarriers.CircuitLowerBounds

export Enumeration (setBit allListsOfLen allListsOfLen_length mem_allListsOfLen
  allBoolTables allBoolTables_length allBoolTables_nodup mem_allBoolTables_length)

/-- Recursive `n`-bit Parity sign function `χ_n(x) ∈ {+1, -1}` over `ℝ` for arbitrary `n : Nat`. -/
def paritySignRealN : Nat → (Nat → Bool) → ℝ
  | 0,     _ => 1
  | n + 1, x => (if x n then -1 else 1) * paritySignRealN n x

lemma setBit_comm (x : Nat → Bool) {j k : Nat} (hjk : j ≠ k) (b1 b2 : Bool) :
    setBit (setBit x j b1) k b2 = setBit (setBit x k b2) j b1 := by
  funext i
  unfold setBit
  by_cases hik : i = k
  · subst hik
    have hij : i ≠ j := Ne.symm hjk
    simp [hij]
  · simp [hik]

lemma paritySignRealN_setBit_ge (n m : Nat) (hnm : n ≤ m) (x : Nat → Bool) (b : Bool) :
    paritySignRealN n (setBit x m b) = paritySignRealN n x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hlt : n < m := Nat.lt_of_lt_of_le (Nat.lt_succ_self n) hnm
    have hne : n ≠ m := Nat.ne_of_lt hlt
    have hle : n ≤ m := Nat.le_of_lt hlt
    simp only [paritySignRealN, setBit, hne, ite_false, ih hle]

/-- Sum a finite list of real functions `terms : List ((Nat → Bool) → ℝ)` pointwise. -/
def sumRealPolyTerms : List ((Nat → Bool) → ℝ) → (Nat → Bool) → ℝ
  | [],      _ => 0
  | t :: ts, x => t x + sumRealPolyTerms ts x

/- ============================================================================
   SHARED CUBE ENUMERATION (`{0, 1}^n`)
   ============================================================================ -/

/-- Canonical enumeration of all `2^n` Boolean assignments on `{0, ..., n - 1}`. -/
def cubeInputs : Nat → List (Nat → Bool)
  | 0 => [fun _ => false]
  | n + 1 =>
    (cubeInputs n).map (fun x => setBit x n false) ++
    (cubeInputs n).map (fun x => setBit x n true)

lemma cubeInputs_length (n : Nat) : (cubeInputs n).length = 2 ^ n := by
  induction n with
  | zero => simp [cubeInputs]
  | succ n ih =>
    simp only [cubeInputs, List.length_append, List.length_map, ih, pow_succ']
    omega

/-- Two assignments agree on the first `n` coordinates `{0, ..., n - 1}`. -/
def agreeOnPrefix (n : Nat) (x y : Nat → Bool) : Prop :=
  ∀ i < n, x i = y i

lemma cubeInputs_pairwise_distinct (n : Nat) :
    ∀ x ∈ cubeInputs n, ∀ y ∈ cubeInputs n, agreeOnPrefix n x y → x = y := by
  induction n with
  | zero =>
    intro x hx y hy _
    simp only [cubeInputs, List.mem_singleton] at hx hy
    rw [hx, hy]
  | succ n ih =>
    intro x hx y hy hag
    simp only [cubeInputs, List.mem_append, List.mem_map] at hx hy
    have hag_n : x n = y n := hag n (Nat.lt_succ_self n)
    rcases hx with ⟨x0, hx0, rfl⟩ | ⟨x0, hx0, rfl⟩ <;>
    rcases hy with ⟨y0, hy0, rfl⟩ | ⟨y0, hy0, rfl⟩
    · have hxy0 : x0 = y0 := ih x0 hx0 y0 hy0 (fun i hi => by
        have := hag i (Nat.lt_trans hi (Nat.lt_succ_self n))
        simpa [setBit, Nat.ne_of_lt hi] using this)
      subst hxy0; rfl
    · exfalso; simp [setBit] at hag_n
    · exfalso; simp [setBit] at hag_n
    · have hxy0 : x0 = y0 := ih x0 hx0 y0 hy0 (fun i hi => by
        have := hag i (Nat.lt_trans hi (Nat.lt_succ_self n))
        simpa [setBit, Nat.ne_of_lt hi] using this)
      subst hxy0; rfl

lemma cubeInputs_nodup (n : Nat) : (cubeInputs n).Nodup := by
  induction n with
  | zero => simp [cubeInputs]
  | succ n ih =>
    simp only [cubeInputs]
    apply List.Nodup.append
    · apply List.Nodup.map_on _ ih
      intro x hx y hy hxy
      apply cubeInputs_pairwise_distinct n x hx y hy
      intro i hi
      have := congrFun hxy i
      simpa [setBit, Nat.ne_of_lt hi] using this
    · apply List.Nodup.map_on _ ih
      intro x hx y hy hxy
      apply cubeInputs_pairwise_distinct n x hx y hy
      intro i hi
      have := congrFun hxy i
      simpa [setBit, Nat.ne_of_lt hi] using this
    · intro z hz1 hz2
      rw [List.mem_map] at hz1 hz2
      rcases hz1 with ⟨x, _, rfl⟩
      rcases hz2 with ⟨y, _, heq⟩
      have hn := congrFun heq n
      simp [setBit] at hn

/-- Decidable check for agreement on `{0, ..., n - 1}`. -/
def agreeOnPrefixBool (n : Nat) (x y : Nat → Bool) : Bool :=
  (List.range n).all (fun i => x i == y i)

lemma agreeOnPrefixBool_eq_true_iff (n : Nat) (x y : Nat → Bool) :
    agreeOnPrefixBool n x y = true ↔ agreeOnPrefix n x y := by
  simp [agreeOnPrefixBool, agreeOnPrefix, List.all_eq_true]

/-- Reconstruct a Boolean function `(Nat → Bool) → Bool` from a truth-table `bs` paired
    with a list `xs` of assignments. -/
def evalTable (n : Nat) : List (Nat → Bool) → List Bool → (Nat → Bool) → Bool
  | y :: ys, b :: bs, x => if agreeOnPrefixBool n x y then b else evalTable n ys bs x
  | _, _, _ => false

lemma evalTable_eq_map_of_pairwise (n : Nat) (g : (Nat → Bool) → Bool)
    (t : List Bool) (xs : List (Nat → Bool))
    (hnodup : xs.Nodup)
    (hdist : ∀ x ∈ xs, ∀ y ∈ xs, agreeOnPrefix n x y → x = y)
    (hlen : xs.length = t.length)
    (hcomp : ∀ x ∈ xs, g x = evalTable n xs t x) :
    xs.map g = t := by
  induction xs generalizing t with
  | nil =>
    cases t with
    | nil => rfl
    | cons _ _ => simp at hlen
  | cons y ys ih =>
    cases t with
    | nil => simp at hlen
    | cons b bs =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      rw [List.nodup_cons] at hnodup
      have hy_val : g y = b := by
        have := hcomp y (List.mem_cons_self)
        have hself : agreeOnPrefixBool n y y = true :=
          (agreeOnPrefixBool_eq_true_iff n y y).mpr (fun _ _ => rfl)
        simpa [evalTable, hself] using this
      have hys_val : ∀ x ∈ ys, g x = evalTable n ys bs x := by
        intro x hx
        have hne : agreeOnPrefixBool n x y = false := by
          by_contra ht
          have ht' : agreeOnPrefixBool n x y = true := Bool.eq_true_of_not_eq_false ht
          have hag := (agreeOnPrefixBool_eq_true_iff n x y).mp ht'
          have hxy := hdist x (List.mem_cons_of_mem _ hx) y (List.mem_cons_self) hag
          subst hxy
          exact hnodup.1 hx
        have := hcomp x (List.mem_cons_of_mem _ hx)
        simpa [evalTable, hne] using this
      rw [List.map_cons, hy_val,
        ih bs hnodup.2
          (fun x hx y' hy' => hdist x (List.mem_cons_of_mem _ hx) y' (List.mem_cons_of_mem _ hy'))
          hlen hys_val]

/- ============================================================================
   SECTION 1 (`PNP-13`): SHANNON'S COUNTING LOWER BOUND FOR BOOLEAN CIRCUITS
   ============================================================================ -/

/-- Fan-in-2 Boolean circuit gate. -/
inductive CircuitGate where
  | const (b : Bool)
  | inp (i : Nat)
  | notG (g : Nat)
  | andG (g1 g2 : Nat)

/-- Validity of a gate in an `n`-input, size-`s` circuit. -/
def validGate (n s : Nat) : CircuitGate → Prop
  | .const _ => True
  | .inp i => i < n
  | .notG g => g < s
  | .andG g1 g2 => g1 < s ∧ g2 < s

/-- A `ValidCircuit n s c` is a list of `≤ s` valid gates. -/
def ValidCircuit (n s : Nat) (c : List CircuitGate) : Prop :=
  c.length ≤ s ∧ ∀ g ∈ c, validGate n s g

/-- Evaluate a list of gates sequentially, returning the last gate's output
    (`false` on the empty list). -/
def evalGateListAux (x : Nat → Bool) (acc : List Bool) : List CircuitGate → List Bool
  | [] => acc
  | .const b :: gs => evalGateListAux x (acc ++ [b]) gs
  | .inp i :: gs => evalGateListAux x (acc ++ [x i]) gs
  | .notG g :: gs => evalGateListAux x (acc ++ [!(acc.getD g false)]) gs
  | .andG g1 g2 :: gs => evalGateListAux x (acc ++ [acc.getD g1 false && acc.getD g2 false]) gs

/-- Evaluate a fan-in-2 Boolean circuit `c` on input `x` (returning the last gate's output). -/
def evalCircuit (c : List CircuitGate) (x : Nat → Bool) : Bool :=
  (evalGateListAux x [] c).getLastD false

/-- Explicit list of all valid gates for `(n, s)`. -/
def allValidGates (n s : Nat) : List CircuitGate :=
  [CircuitGate.const false, CircuitGate.const true] ++
  (List.range n).map CircuitGate.inp ++
  (List.range s).map CircuitGate.notG ++
  (List.range s).flatMap (fun g1 => (List.range s).map (fun g2 => CircuitGate.andG g1 g2))

lemma allValidGates_length (n s : Nat) :
    (allValidGates n s).length = 2 + n + s + s * s := by
  simp only [allValidGates, List.length_append, List.length_cons, List.length_nil,
    List.length_map, List.length_range, List.length_flatMap, List.map_const',
    List.sum_replicate_nat]

lemma mem_allValidGates {n s : Nat} {g : CircuitGate} (hg : validGate n s g) :
    g ∈ allValidGates n s := by
  cases g with
  | const b =>
    cases b <;> simp [allValidGates]
  | inp i =>
    simp only [validGate] at hg
    simp [allValidGates, hg]
  | notG g =>
    simp only [validGate] at hg
    simp [allValidGates, hg]
  | andG g1 g2 =>
    simp only [validGate] at hg
    simp [allValidGates, hg.1, hg.2]

/-- All valid circuits of size `≤ s` on `n` inputs. -/
def allCircuitsUpTo (n s : Nat) : List (List CircuitGate) :=
  (List.range (s + 1)).flatMap (allListsOfLen (allValidGates n s))

lemma allCircuitsUpTo_length_le (n s : Nat) :
    (allCircuitsUpTo n s).length ≤ (s + 1) * (2 + n + s + s * s) ^ s := by
  unfold allCircuitsUpTo
  rw [List.length_flatMap]
  let B := 2 + n + s + s * s
  have hB_pos : 1 ≤ B := by omega
  have hlen : ∀ k ∈ List.range (s + 1), (allListsOfLen (allValidGates n s) k).length ≤ B ^ s := by
    intro k hk
    rw [List.mem_range] at hk
    rw [allListsOfLen_length, allValidGates_length]
    exact Nat.pow_le_pow_right hB_pos (by omega)
  have hsum_le : ∀ (L : List Nat), (∀ k ∈ L, (allListsOfLen (allValidGates n s) k).length ≤ B ^ s) →
      (L.map (fun k => (allListsOfLen (allValidGates n s) k).length)).sum ≤ L.length * B ^ s := by
    intro L hL
    induction L with
    | nil => simp
    | cons k ks ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
      have hk := hL k (List.mem_cons_self)
      have hks := ih (fun k' hk' => hL k' (List.mem_cons_of_mem _ hk'))
      omega
  have := hsum_le (List.range (s + 1)) hlen
  simpa [List.length_range, B] using this

lemma mem_allCircuitsUpTo {n s : Nat} {c : List CircuitGate} (hc : ValidCircuit n s c) :
    c ∈ allCircuitsUpTo n s := by
  unfold allCircuitsUpTo
  rw [List.mem_flatMap]
  refine ⟨c.length, List.mem_range.mpr (Nat.lt_succ_of_le hc.1), ?_⟩
  exact mem_allListsOfLen rfl (fun g hg => mem_allValidGates (hc.2 g hg))

/-- Theorem PNP-13a (Shannon's Counting Lower Bound for Fan-In-2 Boolean Circuits):
    For any `n, s : Nat`, if `(s + 1) * (2 + n + s + s * s) ^ s < 2 ^ (2 ^ n)`,
    then there exists an `n`-bit Boolean function `f : (Nat → Bool) → Bool` that
    cannot be computed by any `ValidCircuit n s` on `{0, 1}^n`. -/
theorem pnp_13a_shannon_counting_lower_bound (n s : Nat)
    (hcount : (s + 1) * (2 + n + s + s * s) ^ s < 2 ^ (2 ^ n)) :
    ∃ f : (Nat → Bool) → Bool,
      ∀ c : List CircuitGate, ValidCircuit n s c →
        ∃ x ∈ cubeInputs n, evalCircuit c x ≠ f x := by
  let circuitTables : List (List Bool) :=
    (allCircuitsUpTo n s).map (fun c => (cubeInputs n).map (evalCircuit c))
  have hlt : circuitTables.length < (allBoolTables (2 ^ n)).length := by
    rw [allBoolTables_length]
    simp only [circuitTables, List.length_map]
    exact lt_of_le_of_lt (allCircuitsUpTo_length_le n s) hcount
  obtain ⟨t, ht_all, ht_not⟩ :=
    Enumeration.exists_mem_not_mem_of_nodup_lt (allBoolTables_nodup _) hlt
  have ht_len : t.length = 2 ^ n := mem_allBoolTables_length ht_all
  let f : (Nat → Bool) → Bool := evalTable n (cubeInputs n) t
  refine ⟨f, ?_⟩
  intro c hc
  by_contra hcomp
  simp only [not_exists, not_and, ne_eq, not_not] at hcomp
  have heq_table : (cubeInputs n).map (evalCircuit c) = t :=
    evalTable_eq_map_of_pairwise n (evalCircuit c) t (cubeInputs n)
      (cubeInputs_nodup n) (cubeInputs_pairwise_distinct n)
      (by rw [cubeInputs_length, ht_len]) hcomp
  apply ht_not
  exact List.mem_map.mpr ⟨c, mem_allCircuitsUpTo hc, heq_table⟩

/- ============================================================================
   SECTION 2 (`PNP-14`): PARITY ORTHOGONALITY ON THE BOOLEAN CUBE
   ============================================================================ -/

/-- Sum of a real-valued function `f : (Nat → Bool) → ℝ` over `{0, 1}^n`. -/
def sumOverCube : Nat → ((Nat → Bool) → ℝ) → ℝ
  | 0, f => f (fun _ => false)
  | n + 1, f =>
    sumOverCube n (fun x => f (setBit x n false)) +
    sumOverCube n (fun x => f (setBit x n true))

lemma sumOverCube_neg (n : Nat) (f : (Nat → Bool) → ℝ) :
    sumOverCube n (fun x => -f x) = -sumOverCube n f := by
  induction n generalizing f with
  | zero => simp [sumOverCube]
  | succ n ih =>
    simp only [sumOverCube, ih]
    ring

lemma sumOverCube_zero (n : Nat) :
    sumOverCube n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [sumOverCube, ih]

lemma sumOverCube_add (n : Nat) (f g : (Nat → Bool) → ℝ) :
    sumOverCube n (fun x => f x + g x) = sumOverCube n f + sumOverCube n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    simp only [sumOverCube, ih]
    ring

lemma sumOverCube_subdegree_parity_zero (n k : Nat) (hk : k < n)
    (f : (Nat → Bool) → ℝ)
    (h_insens : ∀ x : Nat → Bool, f (setBit x k false) = f (setBit x k true)) :
    sumOverCube n (fun x => f x * paritySignRealN n x) = 0 := by
  induction n generalizing k f with
  | zero => omega
  | succ n ih =>
    simp only [sumOverCube]
    have h0 : (fun x => f (setBit x n false) * paritySignRealN (n + 1) (setBit x n false)) =
        (fun x => f (setBit x n false) * paritySignRealN n x) := by
      funext x
      simp [paritySignRealN, setBit, paritySignRealN_setBit_ge n n (le_refl n)]
    have h1 : (fun x => f (setBit x n true) * paritySignRealN (n + 1) (setBit x n true)) =
        (fun x => -(f (setBit x n true) * paritySignRealN n x)) := by
      funext x
      simp [paritySignRealN, setBit, paritySignRealN_setBit_ge n n (le_refl n)]
    rw [h0, h1, sumOverCube_neg]
    by_cases hkn : k = n
    · subst hkn
      have h_eq : (fun x => f (setBit x k false) * paritySignRealN k x) =
          (fun x => f (setBit x k true) * paritySignRealN k x) := by
        funext x
        rw [h_insens x]
      rw [h_eq]
      ring
    · have hk_lt : k < n := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hk) hkn
      have hz0 := ih k hk_lt (fun x => f (setBit x n false)) (fun x => by
        rw [setBit_comm x hkn false false, setBit_comm x hkn true false]
        exact h_insens (setBit x n false))
      have hz1 := ih k hk_lt (fun x => f (setBit x n true)) (fun x => by
        rw [setBit_comm x hkn false true, setBit_comm x hkn true true]
        exact h_insens (setBit x n true))
      rw [hz0, hz1]
      ring

/-- Number of inputs in `{0, 1}^n` where `g x = paritySignRealN n x`. -/
noncomputable def agreeCount : Nat → ((Nat → Bool) → ℝ) → Nat
  | 0, g => if g (fun _ => false) = paritySignRealN 0 (fun _ => false) then 1 else 0
  | n + 1, g =>
    agreeCount n (fun x => g (setBit x n false)) +
    agreeCount n (fun x => -(g (setBit x n true)))

/-- Number of inputs in `{0, 1}^n` where `g x ≠ paritySignRealN n x`. -/
noncomputable def disagreeCount : Nat → ((Nat → Bool) → ℝ) → Nat
  | 0, g => if g (fun _ => false) = paritySignRealN 0 (fun _ => false) then 0 else 1
  | n + 1, g =>
    disagreeCount n (fun x => g (setBit x n false)) +
    disagreeCount n (fun x => -(g (setBit x n true)))

lemma agree_add_disagree (n : Nat) (g : (Nat → Bool) → ℝ) :
    agreeCount n g + disagreeCount n g = 2 ^ n := by
  induction n generalizing g with
  | zero =>
    simp only [agreeCount, disagreeCount, pow_zero]
    split_ifs <;> omega
  | succ n ih =>
    simp only [agreeCount, disagreeCount, pow_succ']
    have h0 := ih (fun x => g (setBit x n false))
    have h1 := ih (fun x => -(g (setBit x n true)))
    omega

lemma paritySignRealN_pm_one (n : Nat) (x : Nat → Bool) :
    paritySignRealN n x = 1 ∨ paritySignRealN n x = -1 := by
  induction n with
  | zero => left; simp [paritySignRealN]
  | succ n ih =>
    simp only [paritySignRealN]
    rcases ih with h | h <;> cases x n <;> simp [h]

lemma sumOverCube_pm_one_eq_agree_sub_disagree (n : Nat) (g : (Nat → Bool) → ℝ)
    (hpm : ∀ x, g x = 1 ∨ g x = -1) :
    sumOverCube n (fun x => g x * paritySignRealN n x) =
      (agreeCount n g : ℝ) - (disagreeCount n g : ℝ) := by
  induction n generalizing g with
  | zero =>
    simp only [sumOverCube, agreeCount, disagreeCount, paritySignRealN, mul_one]
    rcases hpm (fun _ => false) with h | h
    · simp [h]
    · simp [h]
      norm_num
  | succ n ih =>
    simp only [sumOverCube, agreeCount, disagreeCount]
    have hpm0 : ∀ x, g (setBit x n false) = 1 ∨ g (setBit x n false) = -1 :=
      fun x => hpm (setBit x n false)
    have hpm1 : ∀ x, -(g (setBit x n true)) = 1 ∨ -(g (setBit x n true)) = -1 := by
      intro x
      rcases hpm (setBit x n true) with h | h
      · right; linarith
      · left; linarith
    have ih0 := ih (fun x => g (setBit x n false)) hpm0
    have ih1 := ih (fun x => -(g (setBit x n true))) hpm1
    have h0 : (fun x => g (setBit x n false) * paritySignRealN (n + 1) (setBit x n false)) =
        (fun x => g (setBit x n false) * paritySignRealN n x) := by
      funext x
      simp [paritySignRealN, setBit, paritySignRealN_setBit_ge n n (le_refl n)]
    have h1 : (fun x => g (setBit x n true) * paritySignRealN (n + 1) (setBit x n true)) =
        (fun x => -(g (setBit x n true)) * paritySignRealN n x) := by
      funext x
      simp [paritySignRealN, setBit, paritySignRealN_setBit_ge n n (le_refl n)]
    rw [h0, h1, ih0, ih1]
    push_cast
    ring

/-- For `n ≥ 1`, a `±1`-valued sum of real functions agrees with parity on exactly half of
    the `n`-dimensional Boolean cube, provided each summand is independent of some coordinate
    `k < n`. The proof pairs inputs that differ in that coordinate to show zero correlation. -/
theorem pnp_14a_subdegree_boolean_disagreement_half (n : Nat) (hn : 1 ≤ n)
    (terms : List ((Nat → Bool) → ℝ))
    (h_subdeg : ∀ t ∈ terms, ∃ k, k < n ∧ ∀ x, t (setBit x k false) = t (setBit x k true))
    (hpm : ∀ x, sumRealPolyTerms terms x = 1 ∨ sumRealPolyTerms terms x = -1) :
    agreeCount n (sumRealPolyTerms terms) = 2 ^ (n - 1) ∧
    disagreeCount n (sumRealPolyTerms terms) = 2 ^ (n - 1) := by
  have hsum_zero : sumOverCube n (fun x => sumRealPolyTerms terms x * paritySignRealN n x) = 0 := by
    have haux : ∀ (ts : List ((Nat → Bool) → ℝ)),
        (∀ t ∈ ts, ∃ k, k < n ∧ ∀ x, t (setBit x k false) = t (setBit x k true)) →
        sumOverCube n (fun x => sumRealPolyTerms ts x * paritySignRealN n x) = 0 := by
      intro ts hts
      induction ts with
      | nil =>
        simp only [sumRealPolyTerms, zero_mul]
        exact sumOverCube_zero n
      | cons t ts ih =>
        have hsplit : (fun x => sumRealPolyTerms (t :: ts) x * paritySignRealN n x) =
            (fun x => t x * paritySignRealN n x + sumRealPolyTerms ts x * paritySignRealN n x) := by
          funext x
          simp only [sumRealPolyTerms]
          ring
        rw [hsplit, sumOverCube_add]
        rcases hts t (List.mem_cons_self) with ⟨k, hk, h_ins⟩
        have ht0 := sumOverCube_subdegree_parity_zero n k hk t h_ins
        have hts0 := ih (fun t' ht' => hts t' (List.mem_cons_of_mem _ ht'))
        linarith
    exact haux terms h_subdeg
  rw [sumOverCube_pm_one_eq_agree_sub_disagree n _ hpm] at hsum_zero
  have heq_real : (agreeCount n (sumRealPolyTerms terms) : ℝ) =
      (disagreeCount n (sumRealPolyTerms terms) : ℝ) := by linarith
  have heq_nat :
      agreeCount n (sumRealPolyTerms terms) = disagreeCount n (sumRealPolyTerms terms) := by
    exact_mod_cast heq_real
  have htot := agree_add_disagree n (sumRealPolyTerms terms)
  have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by
    cases n with
    | zero => omega
    | succ m => simp [pow_succ']
  omega

/- ============================================================================
   SECTION 3 (`PNP-15`): EXPONENTIAL `2^(n-1)` DNF LOWER BOUND FOR `PARITY_n`
   ============================================================================ -/

/-- Boolean parity of the first `n` bits. -/
def parityBool : Nat → (Nat → Bool) → Bool
  | 0, _ => false
  | n + 1, x => xor (parityBool n x) (x n)

lemma parityBool_setBit_ge : ∀ (n k : Nat) (_ : n ≤ k) (x : Nat → Bool) (b : Bool),
    parityBool n (setBit x k b) = parityBool n x
  | 0, _, _, _, _ => rfl
  | n + 1, k, hk, x, b => by
    simp only [parityBool]
    have hne : n ≠ k := by omega
    rw [parityBool_setBit_ge n k (by omega) x b]
    simp [setBit, hne]

lemma parityBool_flipBit (n k : Nat) (hk : k < n) (x : Nat → Bool) :
    parityBool n (fun i => if i = k then !(x k) else x i) = !(parityBool n x) := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [parityBool]
    by_cases hkn : k = n
    · subst hkn
      have hsub : parityBool k (fun i => if i = k then !(x k) else x i) = parityBool k x := by
        have h_eq : (fun i => if i = k then !(x k) else x i) = setBit x k (!(x k)) := rfl
        rw [h_eq, parityBool_setBit_ge k k (le_refl k) x (!(x k))]
      rw [hsub]
      simp only [↓reduceIte]
      cases parityBool k x <;> cases x k <;> decide
    · have hk' : k < n := by omega
      rw [ih hk']
      simp only [Ne.symm hkn, ↓reduceIte]
      cases parityBool n x <;> cases x n <;> decide

/-- A conjunctive term is a list of `(var, expectedBool)` pairs. -/
abbrev Term := List (Nat × Bool)

/-- A disjunctive normal form (DNF) formula is a list of conjunctive terms. -/
abbrev DNF := List Term

/-- Evaluate a conjunctive term `T` on input `x`. -/
def evalTerm (x : Nat → Bool) (T : Term) : Bool :=
  T.all (fun p => x p.1 == p.2)

/-- Evaluate a DNF formula `D` on input `x`. -/
def evalDNF (x : Nat → Bool) (D : DNF) : Bool :=
  D.any (evalTerm x)

lemma evalTerm_eq_true_iff (x : Nat → Bool) (T : Term) :
    evalTerm x T = true ↔ ∀ p ∈ T, x p.1 = p.2 := by
  simp [evalTerm, List.all_eq_true]

/-- Theorem PNP-15a (DNF Width Lower Bound for `PARITY_n`):
    Any satisfiable conjunctive term `T` implying `parityBool n`
    (`∀ x, evalTerm x T = true → parityBool n x = true`)
    must constrain every variable `k < n`, and therefore has width `n ≤ T.length`. -/
theorem pnp_15a_parity_dnf_width_ge_n (n : Nat) (T : Term)
    (hsat : ∃ x : Nat → Bool, evalTerm x T = true)
    (himp : ∀ x : Nat → Bool, evalTerm x T = true → parityBool n x = true) :
    (∀ k < n, ∃ b : Bool, (k, b) ∈ T) ∧ n ≤ T.length := by
  have hcov : ∀ k < n, ∃ b : Bool, (k, b) ∈ T := by
    intro k hk
    by_contra hnot
    rcases hsat with ⟨x, hx⟩
    let x' : Nat → Bool := fun i => if i = k then !(x k) else x i
    have hx' : evalTerm x' T = true := by
      rw [evalTerm_eq_true_iff] at hx ⊢
      intro p hp
      have hne : p.1 ≠ k := by
        intro heq
        apply hnot
        refine ⟨p.2, ?_⟩
        cases p with | mk p1 p2 =>
          dsimp at heq
          subst heq
          exact hp
      simpa [x', hne] using hx p hp
    have ht1 := himp x hx
    have ht2 := himp x' hx'
    rw [parityBool_flipBit n k hk x] at ht2
    rw [ht1] at ht2
    cases ht2
  refine ⟨hcov, ?_⟩
  -- Every `k ∈ List.range n` maps injectively into `T.map Prod.fst`.
  have hnodup : (List.range n).Nodup := List.nodup_range
  have hsub : ∀ k ∈ List.range n, k ∈ T.map Prod.fst := by
    intro k hk
    rw [List.mem_range] at hk
    rcases hcov k hk with ⟨b, hb⟩
    exact List.mem_map.mpr ⟨(k, b), hb, rfl⟩
  simpa [List.length_range, List.length_map] using hnodup.length_le_of_subset hsub

lemma trueParityInputs_length (n : Nat) (hn : 1 ≤ n) :
    ((cubeInputs n).filter (fun x => parityBool n x)).length = 2 ^ (n - 1) := by
  have haux : ∀ m : Nat, 1 ≤ m →
      ((cubeInputs m).filter (fun x => parityBool m x)).length = 2 ^ (m - 1) ∧
      ((cubeInputs m).filter (fun x => !(parityBool m x))).length = 2 ^ (m - 1) := by
    intro m hm
    induction m with
    | zero => omega
    | succ m ih =>
      cases m with
      | zero =>
        simp [cubeInputs, parityBool, setBit]
      | succ m =>
        obtain ⟨ih_t, ih_f⟩ := ih (by omega)
        rw [cubeInputs]
        simp only [List.filter_append, List.length_append, List.filter_map]
        have hf0 : (fun x => parityBool (m + 2) (setBit x (m + 1) false)) =
            (fun x => parityBool (m + 1) x) := by
          funext x
          rw [parityBool, parityBool_setBit_ge (m + 1) (m + 1) (le_refl _) x false]
          simp [setBit]
        have hf1 : (fun x => parityBool (m + 2) (setBit x (m + 1) true)) =
            (fun x => !(parityBool (m + 1) x)) := by
          funext x
          rw [parityBool, parityBool_setBit_ge (m + 1) (m + 1) (le_refl _) x true]
          simp [setBit]
        have hn0 : (fun x => !(parityBool (m + 2) (setBit x (m + 1) false))) =
            (fun x => !(parityBool (m + 1) x)) := by
          funext x; rw [congrFun hf0 x]
        have hn1 : (fun x => !(parityBool (m + 2) (setBit x (m + 1) true))) =
            (fun x => parityBool (m + 1) x) := by
          funext x; rw [congrFun hf1 x]; simp
        simp only [Function.comp_def, hf0, hf1, hn0, hn1, List.length_map]
        simp only [Nat.add_sub_cancel] at ih_t ih_f ⊢
        rw [ih_t, ih_f]
        simp [pow_succ']
        omega
  exact (haux n hn).1

/-- Extend a finite Boolean assignment by false outside its domain. -/
private def extendAssignment {n : Nat} (x : Fin n → Bool) (i : Nat) : Bool :=
  if hi : i < n then x ⟨i, hi⟩ else false

/-- Specialize a term under `extendAssignment`. A required true bit past the end
makes the term unsatisfiable. Required false bits past the end are dropped. -/
private def restrictTerm (n : Nat) : Term → Option (List (CircuitComplexity.Literal n))
  | [] => some []
  | (index, positive) :: tail =>
    if bound : index < n then
      (restrictTerm n tail).map (fun literals => ⟨⟨index, bound⟩, positive⟩ :: literals)
    else if positive then none else restrictTerm n tail

private theorem restrictTerm_eval {n : Nat} (x : Fin n → Bool) (term : Term) :
    (match restrictTerm n term with
    | some literals => literals.all (fun literal => literal.eval x)
    | none => false) = evalTerm (extendAssignment x) term := by
  induction term with
  | nil => rfl
  | cons literal tail inductionHypothesis =>
    obtain ⟨index, positive⟩ := literal
    change (match restrictTerm n ((index, positive) :: tail) with
      | some literals => literals.all (fun literal => literal.eval x)
      | none => false) =
        ((extendAssignment x index == positive) && evalTerm (extendAssignment x) tail)
    rw [← inductionHypothesis]
    by_cases bound : index < n
    · cases restricted : restrictTerm n tail <;> cases positive <;>
        simp [restrictTerm, extendAssignment, CircuitComplexity.Literal.eval, bound, restricted]
    · cases positive <;> simp [restrictTerm, extendAssignment, bound]

private theorem extendAssignment_flip {n : Nat} (x : Fin n → Bool)
    (index : Fin n) :
    extendAssignment (Function.update x index (!x index)) =
      fun i => if i = index.val then !(extendAssignment x index.val) else extendAssignment x i := by
  funext i
  by_cases bound : i < n
  · simp only [extendAssignment, bound, ↓reduceDIte, Function.update_apply, Fin.ext_iff,
      index.isLt, Fin.eta]
  · have different : i ≠ index.val := fun equal => bound (equal ▸ index.isLt)
    simp only [extendAssignment, bound, ↓reduceDIte, different, ↓reduceIte]

/-- Theorem PNP-15b (Exponential `2^(n-1)` DNF Size Lower Bound for `PARITY_n`):
    For every `n ≥ 1`, any DNF `D` computing `parityBool n` (`∀ x, evalDNF x D = parityBool n x`)
    must have at least `2 ^ (n - 1)` terms (`2 ^ (n - 1) ≤ D.length`). -/
theorem pnp_15b_parity_dnf_size_ge_two_pow (n : Nat) (hn : 1 ≤ n) (D : DNF)
    (hcomp : ∀ x : Nat → Bool, evalDNF x D = parityBool n x) :
    2 ^ (n - 1) ≤ D.length := by
  let finite : CircuitComplexity.DNF n := ⟨D.filterMap (restrictTerm n)⟩
  have finiteComputes (x : Fin n → Bool) : finite.eval x = parityBool n (extendAssignment x) := by
    rw [← hcomp, CircuitComplexity.DNF.eval, evalDNF]
    change (D.filterMap (restrictTerm n)).any _ = _
    rw [List.any_filterMap]
    apply List.any_congr rfl
    intro term
    cases restricted : restrictTerm n term <;>
      simpa only [restricted] using restrictTerm_eval x term
  have flips (x : Fin n → Bool) (index : Fin n) :
      parityBool n (extendAssignment (Function.update x index (!x index))) =
        !(parityBool n (extendAssignment x)) := by
    rw [extendAssignment_flip]
    exact parityBool_flipBit n index.val index.isLt (extendAssignment x)
  exact (finite.flip_complexity_lb hn _ finiteComputes flips).trans
    (List.length_filterMap_le (restrictTerm n) D)

end ComplexityBarriers.CircuitLowerBounds
