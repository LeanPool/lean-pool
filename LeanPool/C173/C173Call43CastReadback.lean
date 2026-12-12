/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173Call38Projectors

/-! # Cast and evaluation readback of the literal 16-site dark projectors -/

@[expose] public section
namespace C173.Call43

open C173.Call38 Lean.Grind
attribute [local instance] Lean.Grind.Ring.intCast

variable {R : Type} [CommRing R]

/-- Sum over the finite physical site indices in their native order. -/
def finSum {n : Nat} (f : Fin n → R) : R := (List.ofFn f).sum

private theorem finSum_succ {n : Nat} (f : Fin (n+1) → R) :
    finSum f = f 0 + finSum (fun j => f j.succ) := by
  simp only [finSum, List.ofFn_succ, List.sum_cons]

private theorem finSum_congr {n : Nat} {f g : Fin n → R} (h : ∀ i, f i = g i) :
    finSum f = finSum g := congrArg finSum (funext h)

private theorem finSum_add {n : Nat} (f g : Fin n → R) :
    finSum (fun j => f j + g j) = finSum f + finSum g := by
  induction n with
  | zero => simp only [finSum, List.ofFn_zero, List.sum_nil]; grind
  | succ n ih =>
    simp only [finSum_succ, ih]; grind

private theorem finSum_scale {n : Nat} (c : R) (f : Fin n → R) :
    finSum (fun j => c * f j) = c * finSum f := by
  induction n with
  | zero => simp only [finSum, List.ofFn_zero, List.sum_nil]; grind
  | succ n ih =>
    simp only [finSum_succ, ih]; grind

private theorem finSum_zero {n : Nat} : finSum (fun _ : Fin n => (0 : R)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [finSum_succ, ih]; grind

private theorem finSum_delta {n : Nat} (i : Fin n) (f : Fin n → R) :
    finSum (fun j => if i = j then f j else 0) = f i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [finSum_succ]
      have h0 (j : Fin n) : (0 : Fin (n+1)) ≠ j.succ := Ne.symm (Fin.succ_ne_zero j)
      simp only [ite_true, h0, ite_false, finSum_zero]
      grind
    · rw [finSum_succ]
      simp only [Fin.succ_ne_zero, ite_false, Fin.succ_inj]
      rw [ih j (fun q => f q.succ)]
      grind

/-- Integer casts commute with the native finite ordered sum. -/
theorem cast_finSum {n : Nat} (f : Fin n → Int) :
    Int.cast (R := R) (finSum f) = finSum (fun j => (Int.cast (R := R) (f j))) := by
  induction n with
  | zero => simp only [finSum, List.ofFn_zero, List.sum_nil, Ring.intCast_zero]
  | succ n ih => simp only [finSum_succ, Ring.intCast_add, ih]

/-- Matrix table contraction in the finite ordered model. -/
def contract (K : Site → Site → R) (x : Site → R) (i : Site) : R :=
  finSum fun j => K i j * x j

/-- The literal real stiffness expression, here over an arbitrary ring. -/
def stiffness (G : PairGraph) (α κ : R) (i j : Site) : R :=
  (α + 6*κ) * (Int.cast (R := R) (diag i j)) - κ * (Int.cast (R := R) (A G i j))

/-- Signed unscaled projector table chosen by the two physical dark rates. -/
def proj (G : PairGraph) : Bool → Table
  | true => Pplus G
  | false => Pminus G

/-- Column of the signed projector, scaled only once by a sixteenth. -/
def column (s : R) (G : PairGraph) (b : Bool) (i j : Site) : R :=
  s * (Int.cast (R := R) (proj G b j i))

/-- The common physical rates at adjacency eigenvalues +2 and -2. -/
def rate (α κ : R) (b : Bool) : R :=
  if b then α+4*κ else α+8*κ

/-- The literal dark state subtracts the physical spatial average. -/
def dark (s : R) (x : Site → R) (i : Site) : R := x i - s * finSum x

private theorem proj_symm (G : PairGraph) (b : Bool) (i j : Site) :
    proj G b i j = proj G b j i := by
  cases b
  · exact (projector_symm G i j).2
  · exact (projector_symm G i j).1

private theorem cast_table_product (U V : Table) (i j : Site) :
    finSum (fun k => (Int.cast (R := R) (U i k)) * (Int.cast (R := R) (V k j))) = (Int.cast (R := R) (product U V i j)) := by
  rw [show product U V i j = finSum (fun k => U i k * V k j) from rfl, cast_finSum]
  exact finSum_congr (fun k => (Ring.intCast_mul (U i k) (V k j)).symm)

private theorem cast_diag_apply (f : Site → R) (i : Site) :
    finSum (fun j => (Int.cast (R := R) (diag i j)) * f j) = f i := by
  rw [← finSum_delta i f]
  apply finSum_congr
  intro j
  by_cases h : i = j
  · simp only [diag, h, ite_true, Ring.intCast_one]; grind
  · simp only [diag, h, ite_false, Ring.intCast_zero]; grind

private theorem proj_products_all (G : PairGraph) (b c : Bool) (i j : Site) :
    product (proj G b) (proj G c) i j = if b=c then 16*proj G b i j else 0 := by
  have h := projector_products G
  cases b <;> cases c
  · exact h.2.1 i j
  · have ht : product (Pminus G) (Pplus G) i j = product (Pplus G) (Pminus G) j i := by
      apply congrArg List.sum
      apply congrArg List.ofFn
      funext k
      rw [(projector_symm G i k).2, (projector_symm G k j).1]
      grind
    exact ht.trans (h.2.2.1 j i)
  · exact h.2.2.1 i j
  · exact h.1 i j

/-- Exact K-eigen equation on the real-cast two physical projector columns. -/
theorem column_eigen (s : R) (G : PairGraph) (α κ : R) (b : Bool) (j i : Site) :
    contract (stiffness G α κ) (column s G b j) i =
      rate α κ b * column s G b j i := by
  have hprod : finSum (fun k => (Int.cast (R := R) (A G i k)) * (Int.cast (R := R) (proj G b k j))) =
      (if b then 2 else -2) * (Int.cast (R := R) (proj G b i j)) := by
    rw [cast_table_product]
    cases b
    · change (Int.cast (R := R) (product (A G) (Pminus G) i j)) = _
      rw [(projector_eigen G).2, Ring.intCast_mul]
      change (Int.cast (R := R) (-2 : Int)) * _ = (-2 : R) * _
      simp only [proj]; grind
    · change (Int.cast (R := R) (product (A G) (Pplus G) i j)) = (2 : R) * _
      rw [(projector_eigen G).1, Ring.intCast_mul]
      simp only [proj]; grind
  calc
    _ = finSum (fun k => ((α+6*κ)*s) * ((Int.cast (R := R) (diag i k)) * (Int.cast (R := R) (proj G b k j))) +
            (-κ*s) * ((Int.cast (R := R) (A G i k)) * (Int.cast (R := R) (proj G b k j)))) := by
        apply finSum_congr
        intro k
        unfold stiffness column
        grind
    _ = _ := by
      rw [finSum_add, finSum_scale, finSum_scale, cast_diag_apply, hprod]
      cases b <;> simp only [rate, column, Bool.false_eq_true, ite_true, ite_false] <;> grind

/-- Cast and scale the verified Gram table, including its off-diagonal colors. -/
theorem column_gram (s : R) (hs : 16*s = 1) (G : PairGraph) (b c : Bool) (i j : Site) :
    finSum (fun k => column s G b i k * column s G c j k) =
      if b=c then column s G b j i else 0 := by
  calc
    _ = finSum (fun k => (s*s) * ((Int.cast (R := R) (proj G b i k)) * (Int.cast (R := R) (proj G c k j)))) := by
        apply finSum_congr
        intro k
        unfold column
        rw [proj_symm G b k i]
        grind
    _ = _ := by
        rw [finSum_scale, cast_table_product, proj_products_all]
        by_cases h : b=c
        · simp only [h, ite_true, Ring.intCast_mul, column]
          grind
        · simp only [h, ite_false, Ring.intCast_zero]
          grind

/-- Exact row normalization of stiffness, not merely a common spectrum. -/
theorem stiffness_rows (G : PairGraph) (α κ : R) (i : Site) :
    finSum (stiffness G α κ i) = α := by
  have hA : finSum (fun j => (Int.cast (R := R) (A G i j))) = 6 := by
    have h := cast_table_product (R := R) (A G) J i i
    rw [(adjacency_relations G).2.2.1 i i] at h
    have he : finSum (fun j => (Int.cast (R := R) (A G i j))*(Int.cast (R := R) (J j i))) =
        finSum (fun j => (Int.cast (R := R) (A G i j))) := by
      apply finSum_congr
      intro j
      simp only [J, Ring.intCast_one]
      grind
    have hh := he.symm.trans h
    grind
  have hI : finSum (fun j => (Int.cast (R := R) (diag i j))) = 1 := by
    have h := cast_diag_apply (fun _ => (1 : R)) i
    have he : finSum (fun j => (Int.cast (R := R) (diag i j))*1) = finSum (fun j => (Int.cast (R := R) (diag i j))) := by
      apply finSum_congr
      intro j
      grind
    exact he.symm.trans h
  calc
    _ = finSum (fun j => (α+6*κ)*(Int.cast (R := R) (diag i j)) + (-κ)*(Int.cast (R := R) (A G i j))) := by
        apply finSum_congr
        intro j
        unfold stiffness
        grind
    _ = _ := by
      rw [finSum_add, finSum_scale, finSum_scale, hA, hI]
      grind

/-- The two cast dark projectors sum to the literal dark readout row. -/
theorem dark_column_sum (s : R) (hs : 16*s=1) (G : PairGraph) (i j : Site) :
    column s G true i j + column s G false i j = (Int.cast (R := R) (diag i j))-s := by
  have h := congrArg (fun z : Int => (Int.cast (R := R) (z))) (dark_rows G i j)
  simp only [Ring.intCast_add, Ring.intCast_sub, Ring.intCast_mul,
    Ring.intCast_one] at h
  simp only [column, proj]
  rw [(projector_symm G j i).1, (projector_symm G j i).2]
  grind

/-- The weighted column sum is exactly stiffness with its bright row removed. -/
theorem weighted_dark_column_sum (s : R) (hs : 16*s=1) (G : PairGraph)
    (α κ : R) (i j : Site) :
    rate α κ true * column s G true i j + rate α κ false * column s G false i j =
      stiffness G α κ i j - α*s := by
  simp only [rate, column, proj, Bool.false_eq_true, ite_true, ite_false, stiffness]
  rw [(projector_symm G j i).1, (projector_symm G j i).2]
  simp only [Pplus, Pminus, Ring.intCast_add, Ring.intCast_sub, Ring.intCast_mul,
    Ring.intCast_one]
  grind

/-- Literal state evaluation of the two physical readouts, with no abstract
choice of eigenbasis. Flag false is X; flag true is KX. -/
theorem transformed_dark_readback (s : R) (hs : 16*s=1) (G : PairGraph)
    (α κ : R) (a : Bool) (x : Site → R) (i : Site) :
    (if a then contract (stiffness G α κ) (dark s x) i else dark s x i) =
      (if a then rate α κ true else 1) * finSum (fun j => column s G true i j * x j) +
      (if a then rate α κ false else 1) * finSum (fun j => column s G false i j * x j) := by
  cases a
  · change dark s x i = 1 * finSum (fun j => column s G true i j * x j) +
        1 * finSum (fun j => column s G false i j * x j)
    have he : finSum (fun j => column s G true i j*x j) +
        finSum (fun j => column s G false i j*x j) =
        finSum (fun j => (Int.cast (R := R) (diag i j))*x j + (-s)*x j) := by
      rw [← finSum_add]
      apply finSum_congr
      intro j
      have h := dark_column_sum s hs G i j
      grind
    have hh : finSum (fun j => (Int.cast (R := R) (diag i j))*x j + (-s)*x j) = dark s x i := by
      rw [finSum_add, finSum_scale, cast_diag_apply]
      unfold dark
      grind
    grind
  · simp only [ite_true]
    have he : rate α κ true * finSum (fun j => column s G true i j*x j) +
        rate α κ false * finSum (fun j => column s G false i j*x j) =
        finSum (fun j => stiffness G α κ i j*x j + (-(α*s))*x j) := by
      rw [← finSum_scale, ← finSum_scale, ← finSum_add]
      apply finSum_congr
      intro j
      have h := weighted_dark_column_sum s hs G α κ i j
      grind
    have hl : contract (stiffness G α κ) (dark s x) i =
        finSum (fun j => stiffness G α κ i j*x j + (-(s * finSum x))*stiffness G α κ i j) := by
      apply finSum_congr
      intro j
      unfold dark
      grind
    rw [he, hl, finSum_add, finSum_add, finSum_scale, finSum_scale, stiffness_rows]
    grind

/-- Exact I/A/J weights of the two covariance colors, valid also when both
lags are zero and both flags are X. The common sixteenth is explicit. -/
theorem covariance_IAJ (s fPlus fMinus : R) (G : PairGraph) (i j : Site) :
    fPlus * column s G true j i + fMinus * column s G false j i =
      (8*s)*(fPlus+fMinus)*(Int.cast (R := R) (diag i j)) +
      (4*s)*(fPlus-fMinus)*(Int.cast (R := R) (A G i j)) + s*(fMinus-2*fPlus) := by
  simp only [column, proj, Pplus, Pminus, Ring.intCast_add, Ring.intCast_sub,
    Ring.intCast_mul, Ring.intCast_one]
  grind

/-- Static physical I/A/J coefficients over one common denominator.
The two inverse-rate witnesses are actual inverse rates over the reals. -/
theorem static_covariance_IAJ (s T α κ u v : R) (hs : 16*s=1)
    (hu : (α+4*κ)*u=1) (hv : (α+8*κ)*v=1) (G : PairGraph) (i j : Site) :
    (T*u) * column s G true j i + (T*v) * column s G false j i =
      (T*u*v)*((α+6*κ) * (Int.cast (R := R) (diag i j)) +
        κ * (Int.cast (R := R) (A G i j)) - s*(α+12*κ)) := by
  rw [covariance_IAJ]
  have hu' : u = (α+8*κ)*(u*v) := by grind
  have hv' : v = (α+4*κ)*(u*v) := by grind
  have hi : (8*s)*(T*u+T*v) = (T*u*v)*(α+6*κ) := by
    calc
      _ = (8*s)*(T*((α+8*κ)*(u*v))+T*((α+4*κ)*(u*v))) := by
        grind
      _ = _ := by grind
  have ha : (4*s)*(T*u-T*v) = (T*u*v)*κ := by
    calc
      _ = (4*s)*(T*((α+8*κ)*(u*v))-T*((α+4*κ)*(u*v))) := by
        grind
      _ = _ := by grind
  have hj : s*(T*v-2*(T*u)) = -(T*u*v)*s*(α+12*κ) := by
    calc
      _ = s*(T*((α+4*κ)*(u*v))-2*(T*((α+8*κ)*(u*v)))) := by
        grind
      _ = _ := by grind
  rw [hi, ha, hj]
  grind

end C173.Call43
