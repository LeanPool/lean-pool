/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.C200TableDP

/-! # Link the stored rational DP directly to the physical integer product law -/

@[expose] public section

namespace C200.Coding
open C200.Physical U3 Finset
open scoped ENNReal
noncomputable section

/-- Exact heterogeneous pushforward of a finite independent product, including
when distinct labels map to the same digit. -/
theorem hetero_image {X Y : Type*} (k : ℕ) (w : Fin k → X → ℝ≥0∞) (f : Fin k → X → Y) :
    epush (fun x : Fin k → X => ∏ i, w i (x i)) (fun x i => f i (x i)) = fun y =>
      ∏ i, epush (w i) (f i) (y i) :=
  by
  classical
  funext y; unfold epush
  rw [← raw_grid_factor k (fun i x => if f i x = y i then w i x else 0)]
  apply tsum_congr; intro x
  by_cases e : (fun i => f i (x i)) = y
  · rw [ite_eq_left e]
    apply prod_congr rfl; intro i _; exact (ite_eq_left (congrFun e i)).symm
  · rw [ite_eq_right e]; symm
    have ne : ∃ i, f i (x i) ≠ y i := by by_contra! h; exact e (funext h)
    obtain ⟨i, diff⟩ := ne
    exact prod_eq_zero (mem_univ i) (ite_eq_right diff)

/-- Independently approximating physical digits and then forming a signed joint
table is the true integer pushforward of those approximations. -/
theorem raw_map {X Y : Type*} (R n : ℕ) (w : Fin R → X → ℝ≥0∞) (e : X → Y) :
    epush (rawProduct R n w) (fun x i j => e (x i j)) =
      rawProduct R n (fun i => epush (w i) e) :=
  by
  change epush (fun x : Fin n → Fin R → X => ∏ i, ∏ j, w j (x i j)) _ = _
  rw [hetero_image (X := Fin R → X) (Y := Fin R → Y) n (fun _ y => ∏ j, w j (y j))
      (fun _ y j => e (y j))]
  simp only [hetero_image R w (fun _ => e)]; rfl

/-- The reference finite DP on all integer labels of one column, using the
original K measurement rows and their common blank. -/
def finiteReport {X : Type*} [Fintype X] (R k L : ℕ) (q : Fin R → X → ℚ) (e : X → ℤ)
    (blank : Fin R) (read : Fin (k + 1) → Fin R) : Bundle L k → ℚ :=
  tableDP (fun _ (x : Fin R → X) => ∏ j, q j (x j))
    (column k L (fun j x => e (x blank) - e (x (read j)))) L

/-- Definition of a rational weight as a nonnegative countable mass. -/
def posRat (q : ℚ) :=
  ENNReal.ofReal (q : ℝ)

/-- Full finite common-blank DP output is *exactly* the countable integer
pushforward in the common-subprobability certificate, not a separately supplied
finite joint-table oracle. -/
theorem finite_report_exact {X : Type*} [Fintype X] (R k L : ℕ) (q : Fin R → X → ℚ)
    (qp : ∀ j a, 0 ≤ q j a) (e : X → ℤ) (blank : Fin R) (read : Fin (k + 1) → Fin R)
    (v : Bundle L k) :
    posRat (finiteReport R k L q e blank read v) =
      epush (rawProduct R L (fun j => epush (fun a => posRat (q j a)) e))
        (fun x j => Q (shared blank read j ∘ x)) v :=
  by
  classical
  let w := fun j a => posRat (q j a)
  let raw := rawProduct R L w
  let lift := fun (x : Fin L → Fin R → X) i j => e (x i j)
  let J := fun (z : Fin L → Fin R → ℤ) j => Q (shared blank read j ∘ z)
  change _ = epush (rawProduct R L (fun j => epush (w j) e)) J v
  rw [← raw_map R L w e, epush_comp]
  change _ = epush raw (J ∘ lift) v
  unfold finiteReport; rw [dp_exact]
  let digit := fun j (x : Fin R → X) => e (x blank) - e (x (read j))
  have nat (x : Fin L → Fin R → X) :
    (∑ i : Fin L, column k L digit i.val (x i)) = (J ∘ lift) x := native_columns k L digit x
  change
    posRat
        (∑ x : Fin L → Fin R → X,
          if (∑ i : Fin L, column k L digit i.val (x i)) = v then ∏ i, ∏ j, q j (x i j)
          else 0) =
      _
  simp_rw [nat]
  have pt (x : Fin L → Fin R → X) :
    ENNReal.ofReal (∏ i : Fin L, ∏ j : Fin R, (q j (x i j) : ℝ)) = raw x :=
    by
    have pp (i : Fin L) (j : Fin R) : (0 : ℝ) ≤ q j (x i j) := by exact_mod_cast qp j (x i j)
    rw [ENNReal.ofReal_prod_of_nonneg (fun i _ => prod_nonneg (fun j _ => pp i j))]
    apply prod_congr rfl; intro i _; exact ENNReal.ofReal_prod_of_nonneg (fun j _ => pp i j)
  unfold posRat epush
  rw [tsum_fintype, Rat.cast_sum, ENNReal.ofReal_sum_of_nonneg]
  · apply sum_congr rfl; intro x _
    split
    · simp only [Rat.cast_prod, pt]
    · simp
  · intro x _; split
    · exact_mod_cast
        (show (0 : ℚ) ≤ ∏ i : Fin L, ∏ j : Fin R, q j (x i j) from
          prod_nonneg (fun i _ => prod_nonneg (fun j _ => qp j (x i j))))
    · simp

/-- The signed joint rational DP has nonnegative entries. -/
theorem finite_report_nonneg {X : Type*} [Fintype X] (R k L : ℕ) (q : Fin R → X → ℚ)
    (qp : ∀ j a, 0 ≤ q j a) (e : X → ℤ) (blank : Fin R) (read : Fin (k + 1) → Fin R)
    (v : Bundle L k) : 0 ≤ finiteReport R k L q e blank read v :=
  by
  unfold finiteReport; rw [dp_exact]
  apply sum_nonneg; intro x _; split
  · exact prod_nonneg (fun i _ => prod_nonneg (fun j _ => qp j (x i j)))
  · rfl

/-- Each *finite rational column* is normalized, so the actual installed table
sums to exactly one, without a final numerical renormalization. -/
theorem finite_report_norm {X : Type*} [Fintype X] (R k L : ℕ) (q : Fin R → X → ℚ)
    (qp : ∀ j a, 0 ≤ q j a) (qn : ∀ j, ∑ a, q j a = 1) (e : X → ℤ) (blank : Fin R)
    (read : Fin (k + 1) → Fin R) : (∑ v, finiteReport R k L q e blank read v) = 1 :=
  by
  let realq (j : Fin R) (a : X) := posRat (q j a)
  have qr (j) : (∑' a, realq j a) = 1 :=
    by
    rw [tsum_fintype]; unfold realq posRat
    rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ => by exact_mod_cast qp j a), ← Rat.cast_sum,
      qn];
    norm_num
  have mass :=
    image_normalized (rawProduct R L (fun j => epush (realq j) e))
      (by rw [rawProduct_mass]; simp [fun j => image_normalized _ (qr j) e])
      (fun x j => Q (shared blank read j ∘ x))
  rw [tsum_fintype] at mass
  dsimp only [realq] at mass
  simp_rw [← finite_report_exact R k L q qp e blank read] at mass
  unfold posRat at mass
  rw [←
    ENNReal.ofReal_sum_of_nonneg
      (fun v _ => by exact_mod_cast finite_report_nonneg R k L q qp e blank read v),
    ← Rat.cast_sum, ← ENNReal.ofReal_one] at mass
  have nn : (0 : ℝ) ≤ (∑ v, finiteReport R k L q e blank read v : ℚ) := by
    exact_mod_cast
      (sum_nonneg (s := univ) (fun v _ => finite_report_nonneg R k L q qp e blank read v))
  have eq := (ENNReal.ofReal_eq_ofReal_iff nn zero_le_one).mp mass
  exact_mod_cast eq

/-- L¹ accuracy certificate for the IMPLEMENTED DP, with the only interface
assumptions being normalized finite per-site rational digit laws and certified lower
atom weights (never an oracle for the unknown joint table). -/
theorem finite_report_accuracy {X : Type*} [Fintype X] (R k L : ℕ) (q : Fin R → X → ℚ)
    (qp : ∀ j a, 0 ≤ q j a) (qn : ∀ j, ∑ a, q j a = 1) (e : X → ℤ) (blank : Fin R)
    (read : Fin (k + 1) → Fin R) (u T : Fin R → ℝ) (hT : ∀ j, 0 < T j) (w : Fin R → ℤ → ℝ≥0∞)
    (wp : ∀ j a, w j a ≤ thermalSite (u j) (T j) a)
    (wq : ∀ j a, w j a ≤ epush (fun z => posRat (q j z)) e a) :
    (∑ v,
        |(finiteReport R k L q e blank read v : ℝ) -
            (directLaw R (k + 1) L u T (shared blank read) v).toReal|) ≤
      2 * (1 - ((∏ j, ∑' a, w j a) ^ L).toReal) :=
  by
  have qr (j) : ∑' a, posRat (q j a) = 1 :=
    by
    rw [tsum_fintype]; unfold posRat
    rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ => by exact_mod_cast qp j a), ← Rat.cast_sum,
      qn];
    norm_num
  have h :=
    native_table_cert R L (fun j => thermalSite (u j) (T j))
      (fun j => epush (fun a => posRat (q j a)) e) w (fun j => thermalSite_norm (u j) (hT j))
      (fun j => image_normalized _ (qr j) e) wp wq (fun x j => Q (shared blank read j ∘ x))
  simp_rw [← finite_report_exact R k L q qp e blank read] at h
  have eq (v) :
    (posRat (finiteReport R k L q e blank read v)).toReal =
      (finiteReport R k L q e blank read v : ℝ) :=
    ENNReal.toReal_ofReal (by exact_mod_cast finite_report_nonneg R k L q qp e blank read v)
  have same : rawProduct R L (fun j => thermalSite (u j) (T j)) = thermalGrid R L u T := by
    funext x; rfl
  rw [same] at h; simp only [eq] at h
  exact h

end
end C200.Coding
