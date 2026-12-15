/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.Holzer.LogSpaceDefinitions
public import Mathlib.Data.List.OfFn
public import Mathlib.Data.Nat.Find
public import Mathlib.Tactic.Ring

/-!
# Numerical uniformity on unary tuple inputs

Holzer (2002), Lemma 7 and Theorem 8. A numerical function has
a fixed arity, a polynomial bound and a graph language on actual
binary words. The graph condition is not a machine-construction theorem.
-/

@[expose] public section



namespace Agafonov.Holzer

/-- A terminated unary field (Holzer, Lemma 7). -/
def holzerUnaryCode : ℕ → List Bool
  | 0 => [false]
  | a+1 => true :: holzerUnaryCode a

/-- Concatenation of terminated fields, including the empty tuple. -/
def holzerTupleCode : List ℕ → List Bool
  | [] => []
  | a::as => holzerUnaryCode a ++ holzerTupleCode as

/-- A unary field is exactly a run of ones followed by a zero. -/
theorem holzerUnaryCode_eq (a : ℕ) :
    holzerUnaryCode a = List.replicate a true ++ [false] := by
  induction a with
  | zero => rfl
  | succ a ih =>
    rw [holzerUnaryCode, List.replicate_succ, List.cons_append, ih]

/-- Each field has one terminating symbol. -/
theorem holzerUnaryCode_length (a : ℕ) :
    (holzerUnaryCode a).length = a+1 := by
  rw [holzerUnaryCode_eq]
  simp

/-- The field prefix determines both its value and the remaining word. -/
theorem holzerUnaryCode_append_inj (a b : ℕ) (u v : List Bool)
    (h : holzerUnaryCode a ++ u = holzerUnaryCode b ++ v) :
    a=b ∧ u=v := by
  induction a generalizing b with
  | zero =>
    cases b with
    | zero =>
      change false::u = false::v at h
      exact ⟨rfl,(List.cons.inj h).2⟩
    | succ b =>
      change false::u = true::(holzerUnaryCode b ++ v) at h
      cases (List.cons.inj h).1
  | succ a ih =>
    cases b with
    | zero =>
      change true::(holzerUnaryCode a ++ u) = false::v at h
      cases (List.cons.inj h).1
    | succ b =>
      change true::(holzerUnaryCode a ++ u) = true::(holzerUnaryCode b ++ v) at h
      obtain ⟨hab,huv⟩ := ih b (List.cons.inj h).2
      exact ⟨congrArg Nat.succ hab,huv⟩

/-- A single unary field has an injective code. -/
theorem holzerUnaryCode_injective : Function.Injective holzerUnaryCode := by
  intro a b h
  exact (holzerUnaryCode_append_inj a b [] [] (congrArg (fun l => l++[]) h)).1

/-- The tuple length is the sum of the values plus the arity. -/
theorem holzerTupleCode_length (a : List ℕ) :
    (holzerTupleCode a).length = a.sum+a.length := by
  induction a with
  | nil => rfl
  | cons a as ih =>
    simp only [holzerTupleCode,List.length_append,holzerUnaryCode_length,
      ih,List.sum_cons,List.length_cons]
    omega

/-- Tuple concatenation agrees with concatenation of codes. -/
theorem holzerTupleCode_append (a b : List ℕ) :
    holzerTupleCode (a++b) = holzerTupleCode a ++ holzerTupleCode b := by
  induction a with
  | nil => rfl
  | cons a as ih =>
    simp only [List.cons_append,holzerTupleCode,ih,List.append_assoc]

/-- Tuple coding is injective, even across different arities. -/
theorem holzerTupleCode_injective : Function.Injective holzerTupleCode := by
  intro a b h
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => rfl
    | cons b bs =>
      have he := congrArg List.length h
      simp only [holzerTupleCode,List.length_nil,List.length_append,
        holzerUnaryCode_length] at he
      omega
  | cons a as ih =>
    cases b with
    | nil =>
      have he := congrArg List.length h
      simp only [holzerTupleCode,List.length_nil,List.length_append,
        holzerUnaryCode_length] at he
      omega
    | cons b bs =>
      obtain ⟨hab,ht⟩ := holzerUnaryCode_append_inj a b
        (holzerTupleCode as) (holzerTupleCode bs) h
      subst b
      exact congrArg (List.cons a) (ih ht)

/-- Fixed-arity tuple code in increasing coordinate order. -/
def holzerTuple {r : ℕ} (a : Fin r → ℕ) : List Bool :=
  holzerTupleCode (List.ofFn a)

/-- Fixed-arity encoding is injective. -/
theorem holzerTuple_injective {r : ℕ} :
    Function.Injective (@holzerTuple r) := by
  intro a b h
  exact List.ofFn_injective (holzerTupleCode_injective h)

/-- Fixed-arity length formula. -/
theorem holzerTuple_length {r : ℕ} (a : Fin r → ℕ) :
    (holzerTuple a).length = (List.ofFn a).sum+r := by
  rw [holzerTuple,holzerTupleCode_length,List.length_ofFn]

/-- The polynomial size parameter, including zero and empty tuples. -/
def holzerIndexNorm {r : ℕ} (a : Fin r → ℕ) : ℕ :=
  1+(List.ofFn a).sum

/-- The numerical size parameter is never zero. -/
theorem holzerIndexNorm_pos {r : ℕ} (a : Fin r → ℕ) :
    1 ≤ holzerIndexNorm a := by
  unfold holzerIndexNorm
  omega

private theorem index_mem_le_sum (l : List ℕ) (a : ℕ) (ha : a ∈ l) :
    a ≤ l.sum := by
  induction l with
  | nil => cases ha
  | cons b l ih =>
    rcases List.mem_cons.mp ha with h | h
    · subst b
      rw [List.sum_cons]
      omega
    · have ht := ih h
      rw [List.sum_cons]
      omega

/-- Each argument is bounded by the numerical size of the tuple. -/
theorem holzerIndexNorm_coordinate {r : ℕ} (a : Fin r → ℕ) (i : Fin r) :
    a i ≤ holzerIndexNorm a := by
  have h := index_mem_le_sum (List.ofFn a) (a i) (List.mem_ofFn.mpr ⟨i,rfl⟩)
  unfold holzerIndexNorm
  omega

/-- The graph query is the argument tuple followed by the candidate. -/
def holzerIndexQuery {r : ℕ} (a : Fin r → ℕ) (z : ℕ) : List Bool :=
  holzerTuple a ++ holzerUnaryCode z

/-- The candidate is just the last field of the extended tuple. -/
theorem holzerIndexQuery_tuple {r : ℕ} (a : Fin r → ℕ) (z : ℕ) :
    holzerIndexQuery a z = holzerTuple (Fin.snoc (α := fun _ => ℕ) a z) := by
  unfold holzerIndexQuery holzerTuple
  rw [List.ofFn_succ_last]
  have hfun : (fun i : Fin r => (Fin.snoc (α := fun _ => ℕ) a z : Fin (r+1) → ℕ) i.castSucc) =
    a := by
    funext i
    rw [Fin.snoc_castSucc]
  rw [hfun,Fin.snoc_last,holzerTupleCode_append]
  change holzerTupleCode (List.ofFn a) ++ holzerUnaryCode z =
    holzerTupleCode (List.ofFn a) ++ (holzerUnaryCode z ++ [])
  rw [List.append_nil]

/-- The length includes all arguments, the candidate and their terminators. -/
theorem holzerIndexQuery_length {r : ℕ} (a : Fin r → ℕ) (z : ℕ) :
    (holzerIndexQuery a z).length = holzerIndexNorm a+r+z := by
  rw [holzerIndexQuery,List.length_append,holzerTuple_length,
    holzerUnaryCode_length,holzerIndexNorm]
  omega

/-- Fixed-arity queries identify their arguments and candidate uniquely. -/
theorem holzerIndexQuery_inj {r : ℕ} (a b : Fin r → ℕ) (z t : ℕ)
    (h : holzerIndexQuery a z = holzerIndexQuery b t) : a=b ∧ z=t := by
  rw [holzerIndexQuery_tuple,holzerIndexQuery_tuple] at h
  have he := holzerTuple_injective h
  exact Fin.snoc_injective2 he

/-- Polynomial output bound for fixed-arity functions (Holzer, Lemma 7). -/
def HolzerPolyBound (r : ℕ) (g : (Fin r → ℕ) → ℕ) : Prop :=
  ∃ D e : ℕ, 0<D ∧ ∀ a, g a ≤ D*(holzerIndexNorm a)^e

/-- The graph language excludes malformed words, not merely malformed
queries within a promised domain. -/
def HolzerIndexGraph (r : ℕ) (g : (Fin r → ℕ) → ℕ) : Set (List Bool) :=
  {w | ∃ a : Fin r → ℕ, w=holzerIndexQuery a (g a)}

/-- Logspace indexability (Holzer, Lemma 7 and Theorem 8). -/
def LIndexed (r : ℕ) (g : (Fin r → ℕ) → ℕ) : Prop :=
  HolzerPolyBound r g ∧ HolzerIndexGraph r g ∈ Logspace.LogspaceL

/-- Graph membership is exactly equality with the numerical result. -/
theorem holzerIndexGraph_query {r : ℕ} (g : (Fin r → ℕ) → ℕ)
    (a : Fin r → ℕ) (z : ℕ) :
    holzerIndexQuery a z ∈ HolzerIndexGraph r g ↔ z=g a := by
  constructor
  · rintro ⟨b,hb⟩
    obtain ⟨hab,hz⟩ := holzerIndexQuery_inj a b z (g b) hb
    subst b
    exact hz
  · intro hz
    exact ⟨a,congrArg (holzerIndexQuery a) hz⟩

/-- A malformed graph query is not accepted. -/
theorem holzerIndexGraph_malformed {r : ℕ} (g : (Fin r → ℕ) → ℕ)
    (w : List Bool) (h : ¬ ∃ (a : Fin r → ℕ) (z : ℕ), w=holzerIndexQuery a z) :
    w ∉ HolzerIndexGraph r g := by
  rintro ⟨a,ha⟩
  exact h ⟨a,g a,ha⟩

/-- There is a unique correct candidate within a fixed polynomial search
budget. This is the mathematical readout invariant, not a head program. -/
theorem holzerIndexed_bounded_candidate {r : ℕ} {g : (Fin r → ℕ) → ℕ}
    (hg : LIndexed r g) :
    ∃ D e : ℕ, 0<D ∧ ∀ a : Fin r → ℕ,
      ∃! z : ℕ, z ≤ D*(holzerIndexNorm a)^e ∧
        holzerIndexQuery a z ∈ HolzerIndexGraph r g := by
  obtain ⟨D,e,hD,hb⟩ := hg.1
  refine ⟨D,e,hD,fun a => ?_⟩
  exact ⟨g a,⟨hb a,(holzerIndexGraph_query g a _).mpr rfl⟩,
    fun z hz => (holzerIndexGraph_query g a z).mp hz.2⟩

/-- Unary and binary indexing wrappers use the same fixed-arity graph. -/
def HolzerIndexedUnary (g : ℕ → ℕ) : Prop :=
  LIndexed 1 (fun a => g (a 0))

/-- Binary indexing, in argument order. -/
def HolzerIndexedBinary (g : ℕ → ℕ → ℕ) : Prop :=
  LIndexed 2 (fun a => g (a 0) (a 1))

/-- The unary graph bound is a polynomial in n+1. -/
theorem holzerIndexedUnary_polynomial {g : ℕ → ℕ} (hg : HolzerIndexedUnary g) :
    ∃ D e : ℕ, 0<D ∧ ∀ n, g n ≤ D*(n+1)^e := by
  change LIndexed 1 (fun a => g (a 0)) at hg
  obtain ⟨D,e,hD,h⟩ := hg.1
  refine ⟨D,e,hD,?_⟩
  intro n
  have hb := h (fun _ : Fin 1 => n)
  have he : holzerIndexNorm (fun _ : Fin 1 => n) = n+1 := by
    unfold holzerIndexNorm
    rw [List.ofFn_succ,List.ofFn_zero,List.sum_cons,List.sum_nil]
    omega
  rw [he] at hb
  exact hb

/-- Adding one to a polynomial majorant preserves its exponent. -/
theorem holzerPolynomial_succ_bound (x y D e : ℕ) (hx : 1 ≤ x)
    (hy : y ≤ D * x ^ e) : y+1 ≤ (D+1)*x^e := by
  have hp : 1≤x^e := Nat.pow_pos (by omega)
  calc
    y+1 ≤ D*x^e+x^e := Nat.add_le_add hy hp
    _ = _ := by ring

/-- Polynomial composition, including the exponent-zero case. -/
theorem holzerPolynomial_comp_bound (x y z D e K d : ℕ) (hx : 1 ≤ x)
    (hy : y ≤ D * x ^ e) (hz : z ≤ K * (y + 1) ^ d) :
    z ≤ (K*(D+1)^d)*x^(e*d) := by
  calc
    z ≤ K*(y+1)^d := hz
    _ ≤ K*((D+1)*x^e)^d :=
      Nat.mul_le_mul_left K (Nat.pow_le_pow_left
        (holzerPolynomial_succ_bound x y D e hx hy) d)
    _ = _ := by rw [mul_pow,← pow_mul,Nat.mul_assoc]

/-- Pointwise domination preserves polynomial boundedness. -/
theorem holzerPolyBound_mono {r : ℕ} {f g : (Fin r → ℕ) → ℕ}
    (hg : HolzerPolyBound r g) (h : ∀ a, f a ≤ g a) : HolzerPolyBound r f := by
  obtain ⟨D,e,hD,hg⟩ := hg
  exact ⟨D,e,hD,fun a => (h a).trans (hg a)⟩

/-- Constant functions are polynomially bounded. -/
theorem holzerPolyBound_const (r c : ℕ) :
    HolzerPolyBound r (fun _ => c) := by
  refine ⟨c+1,0,by omega,?_⟩
  intro a
  simp only [pow_zero,Nat.mul_one]
  omega

/-- Coordinate projections are polynomially bounded. -/
theorem holzerPolyBound_coordinate {r : ℕ} (i : Fin r) :
    HolzerPolyBound r (fun a => a i) := by
  refine ⟨1,1,by decide,?_⟩
  intro a
  rw [pow_one,Nat.one_mul]
  exact holzerIndexNorm_coordinate a i

/-- Sum of two polynomially bounded outputs. -/
theorem holzerPolyBound_add {r : ℕ} {f g : (Fin r → ℕ) → ℕ}
    (hf : HolzerPolyBound r f) (hg : HolzerPolyBound r g) :
    HolzerPolyBound r (fun a => f a+g a) := by
  obtain ⟨D,e,hD,hf⟩ := hf
  obtain ⟨K,d,hK,hg⟩ := hg
  refine ⟨D+K,e+d,by omega,?_⟩
  intro a
  let x := holzerIndexNorm a
  have hx : 1≤x := holzerIndexNorm_pos a
  have he : x^e ≤ x^(e+d) := Nat.pow_le_pow_right hx (by omega)
  have hd : x^d ≤ x^(e+d) := Nat.pow_le_pow_right hx (by omega)
  calc
    f a+g a ≤ D*x^e+K*x^d := Nat.add_le_add (hf a) (hg a)
    _ ≤ D*x^(e+d)+K*x^(e+d) :=
      Nat.add_le_add (Nat.mul_le_mul_left D he) (Nat.mul_le_mul_left K hd)
    _ = _ := by change _ = (D+K)*x^(e+d); ring

/-- Product of two polynomially bounded outputs. -/
theorem holzerPolyBound_mul {r : ℕ} {f g : (Fin r → ℕ) → ℕ}
    (hf : HolzerPolyBound r f) (hg : HolzerPolyBound r g) :
    HolzerPolyBound r (fun a => f a*g a) := by
  obtain ⟨D,e,hD,hf⟩ := hf
  obtain ⟨K,d,hK,hg⟩ := hg
  refine ⟨D*K,e+d,Nat.mul_pos hD hK,?_⟩
  intro a
  calc
    f a*g a ≤ (D*(holzerIndexNorm a)^e)*(K*(holzerIndexNorm a)^d) :=
      Nat.mul_le_mul (hf a) (hg a)
    _ = _ := by rw [pow_add]; ring

/-- Total natural subtraction is bounded by its first argument. -/
theorem holzerPolyBound_sub {r : ℕ} {f : (Fin r → ℕ) → ℕ}
    (hf : HolzerPolyBound r f) (g : (Fin r → ℕ) → ℕ) :
    HolzerPolyBound r (fun a => f a-g a) :=
  holzerPolyBound_mono hf (fun a => Nat.sub_le (f a) (g a))

/-- Natural division is bounded even with the total zero-divisor convention. -/
theorem holzerPolyBound_div {r : ℕ} {f : (Fin r → ℕ) → ℕ}
    (hf : HolzerPolyBound r f) (g : (Fin r → ℕ) → ℕ) :
    HolzerPolyBound r (fun a => f a/g a) :=
  holzerPolyBound_mono hf (fun a => Nat.div_le_self (f a) (g a))

/-- Natural remainder is bounded also at divisor zero. -/
theorem holzerPolyBound_mod {r : ℕ} {f : (Fin r → ℕ) → ℕ}
    (hf : HolzerPolyBound r f) (g : (Fin r → ℕ) → ℕ) :
    HolzerPolyBound r (fun a => f a%g a) :=
  holzerPolyBound_mono hf (fun a => Nat.mod_le (f a) (g a))

private theorem index_sum_bound (l : List ℕ) (M : ℕ) (h : ∀ x ∈ l, x ≤ M) :
    l.sum ≤ l.length*M := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ha := h a (List.mem_cons_self)
    have hl := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    rw [List.sum_cons,List.length_cons,Nat.succ_mul]
    omega

private theorem index_family_majorant {r s : ℕ}
    (g : Fin s → (Fin r → ℕ) → ℕ) (hg : ∀ i, HolzerPolyBound r (g i)) :
    ∃ D e : ℕ, 0<D ∧ ∀ i a, g i a ≤ D*(holzerIndexNorm a)^e := by
  classical
  let D : Fin s → ℕ := fun i => Classical.choose (hg i)
  let E : Fin s → ℕ := fun i => Classical.choose (Classical.choose_spec (hg i))
  have hb (i : Fin s) (a : Fin r → ℕ) :
      g i a ≤ D i*(holzerIndexNorm a)^(E i) :=
    (Classical.choose_spec (Classical.choose_spec (hg i))).2 a
  refine ⟨holzerIndexNorm D,(List.ofFn E).sum,holzerIndexNorm_pos D,?_⟩
  intro i a
  have hE : E i ≤ (List.ofFn E).sum :=
    index_mem_le_sum (List.ofFn E) (E i) (List.mem_ofFn.mpr ⟨i,rfl⟩)
  exact (hb i a).trans
    (Nat.mul_le_mul (holzerIndexNorm_coordinate D i)
      (Nat.pow_le_pow_right (holzerIndexNorm_pos a) hE))

/-- Substitution of finitely many polynomially bounded numerical
functions into another such function preserves polynomial boundedness. -/
theorem holzerPolyBound_comp {r s : ℕ} {f : (Fin s → ℕ) → ℕ}
    (hf : HolzerPolyBound s f) (g : Fin s → (Fin r → ℕ) → ℕ)
    (hg : ∀ i, HolzerPolyBound r (g i)) :
    HolzerPolyBound r (fun a => f (fun i => g i a)) := by
  obtain ⟨D,e,_hD,hg⟩ := index_family_majorant g hg
  obtain ⟨K,d,hK,hf⟩ := hf
  refine ⟨K*(s*D+1)^d,e*d,Nat.mul_pos hK (Nat.pow_pos (by omega)),?_⟩
  intro a
  let x := holzerIndexNorm a
  have hx : 1≤x := holzerIndexNorm_pos a
  have hsum : (List.ofFn (fun i : Fin s => g i a)).sum ≤ s*(D*x^e) := by
    have h := index_sum_bound (List.ofFn (fun i : Fin s => g i a)) (D*x^e)
      (fun v hv => by
        obtain ⟨i,hi⟩ := List.mem_ofFn.mp hv
        rw [← hi]
        exact hg i a)
    rw [List.length_ofFn] at h
    exact h
  have hnorm : holzerIndexNorm (fun i : Fin s => g i a) ≤ (s*D+1)*x^e := by
    have hp : 1≤x^e := Nat.pow_pos (by omega)
    unfold holzerIndexNorm
    calc
      _ ≤ 1+s*(D*x^e) := Nat.add_le_add le_rfl hsum
      _ ≤ x^e+s*(D*x^e) := Nat.add_le_add hp le_rfl
      _ = _ := by ring
  calc
    f (fun i => g i a) ≤ K*(holzerIndexNorm (fun i : Fin s => g i a))^d := hf _
    _ ≤ K*((s*D+1)*x^e)^d := Nat.mul_le_mul_left K (Nat.pow_le_pow_left hnorm d)
    _ = _ := by change _ = K*(s*D+1)^d*x^(e*d); rw [mul_pow,← pow_mul,Nat.mul_assoc]

/-- A fixed finite dispatch, with an explicit default at invalid tags. -/
def holzerIndexDispatch {r s : ℕ} (tag : (Fin r → ℕ) → ℕ)
    (g : Fin s → (Fin r → ℕ) → ℕ) (fallback : (Fin r → ℕ) → ℕ)
    (a : Fin r → ℕ) : ℕ :=
  if h : tag a<s then g ⟨tag a,h⟩ a else fallback a

/-- Polynomial boundedness of finite case distinction needs no
computability of the tag. -/
theorem holzerPolyBound_dispatch {r s : ℕ} (tag : (Fin r → ℕ) → ℕ)
    (g : Fin s → (Fin r → ℕ) → ℕ) (hg : ∀ i, HolzerPolyBound r (g i))
    (fallback : (Fin r → ℕ) → ℕ) (hf : HolzerPolyBound r fallback) :
    HolzerPolyBound r (holzerIndexDispatch tag g fallback) := by
  obtain ⟨D,e,hD,hg⟩ := index_family_majorant g hg
  have hmajor : HolzerPolyBound r (fun a => D*(holzerIndexNorm a)^e) :=
    ⟨D,e,hD,fun _ => le_rfl⟩
  apply holzerPolyBound_mono (holzerPolyBound_add hmajor hf)
  intro a
  unfold holzerIndexDispatch
  split
  · rename_i h
    have hb := hg ⟨tag a,h⟩ a
    omega
  · omega

/-- Least bounded successful search, with zero returned if no
candidate passes the nonzero numerical test (Holzer, Lemma 7). -/
noncomputable def holzerIndexSearch {r : ℕ}
    (bound : (Fin r → ℕ) → ℕ) (test : (Fin (r + 1) → ℕ) → ℕ)
    (a : Fin r → ℕ) : ℕ := by
  classical
  exact if h : ∃ j, j≤bound a ∧ test (Fin.snoc a j) ≠ 0 then Nat.find h else 0

/-- The mathematical search result never exceeds the search budget. -/
theorem holzerIndexSearch_le {r : ℕ} (bound : (Fin r → ℕ) → ℕ)
    (test : (Fin (r + 1) → ℕ) → ℕ) (a : Fin r → ℕ) :
    holzerIndexSearch bound test a ≤ bound a := by
  classical
  unfold holzerIndexSearch
  split
  · rename_i h
    exact (Nat.find_spec h).1
  · exact Nat.zero_le _

/-- Bounded search preserves polynomial output size, without asserting
that the test can be executed in logarithmic space. -/
theorem holzerPolyBound_search {r : ℕ} {bound : (Fin r → ℕ) → ℕ}
    (hb : HolzerPolyBound r bound) (test : (Fin (r + 1) → ℕ) → ℕ) :
    HolzerPolyBound r (holzerIndexSearch bound test) :=
  holzerPolyBound_mono hb (holzerIndexSearch_le bound test)

/-- Supplier for constant and coordinate graph deciders. -/
def HolzerIndexedBasicStatement : Prop :=
  (∀ r c : ℕ, LIndexed r (fun _ => c)) ∧
    (∀ (r : ℕ) (i : Fin r), LIndexed r (fun a => a i))

/-- Supplier for arithmetic graph deciders. Division and remainder
use the ordinary total Nat conventions at divisor zero. -/
def HolzerIndexedBinaryArithmeticStatement : Prop :=
  ∀ (r : ℕ) (f g : (Fin r → ℕ) → ℕ), LIndexed r f → LIndexed r g →
    LIndexed r (fun a => f a+g a) ∧ LIndexed r (fun a => f a*g a) ∧
    LIndexed r (fun a => f a-g a) ∧ LIndexed r (fun a => f a/g a) ∧
    LIndexed r (fun a => f a%g a) ∧
    LIndexed r (fun a => if f a<g a then 1 else 0) ∧
    LIndexed r (fun a => if f a=g a then 1 else 0)

/-- Supplier for composition via bounded graph queries. -/
def HolzerIndexedCompositionStatement : Prop :=
  ∀ (r s : ℕ) (f : (Fin s → ℕ) → ℕ) (g : Fin s → (Fin r → ℕ) → ℕ),
    LIndexed s f → (∀ i, LIndexed r (g i)) →
    LIndexed r (fun a => f (fun i => g i a))

/-- Supplier for finite dispatch via graph readout. -/
def HolzerIndexedDispatchStatement : Prop :=
  ∀ (r s : ℕ) (tag : (Fin r → ℕ) → ℕ) (g : Fin s → (Fin r → ℕ) → ℕ)
    (fallback : (Fin r → ℕ) → ℕ),
    LIndexed r tag → (∀ i, LIndexed r (g i)) → LIndexed r fallback →
    LIndexed r (holzerIndexDispatch tag g fallback)

/-- Supplier for finite least search with a default result. -/
def HolzerIndexedSearchStatement : Prop :=
  ∀ (r : ℕ) (bound : (Fin r → ℕ) → ℕ) (test : (Fin (r+1) → ℕ) → ℕ),
    LIndexed r bound → LIndexed (r+1) test →
    LIndexed r (holzerIndexSearch bound test)

/-- The numerical closure contracts requiring machine implementation
(Holzer, Lemma 7 and Theorem 8). None is asserted here as a theorem. -/
def HolzerIndexedArithmeticStatement : Prop :=
  HolzerIndexedBasicStatement ∧ HolzerIndexedBinaryArithmeticStatement ∧
    HolzerIndexedCompositionStatement ∧ HolzerIndexedDispatchStatement ∧
    HolzerIndexedSearchStatement


end Agafonov.Holzer
