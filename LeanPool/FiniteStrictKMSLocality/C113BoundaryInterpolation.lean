/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import Mathlib.Algebra.Polynomial.Eval.SMul
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.LocalExtr.Rolle
public import Mathlib.Data.Finset.Sort
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.RingTheory.Polynomial.Basic

/-! Boundary interpolation with nonzero coefficients in every mode. -/

@[expose] public section

namespace C113

noncomputable section

open Polynomial
open scoped Polynomial

private def exponentialPolynomial (f g : ℝ[X]) (x : ℝ) : ℝ :=
  Real.exp x * f.eval x + g.eval x

private def derivativeShift (f : ℝ[X]) : ℝ[X] := f + f.derivative

private theorem hasDerivAt_exponentialPolynomial (f g : ℝ[X]) (x : ℝ) :
    HasDerivAt (exponentialPolynomial f g)
      (exponentialPolynomial (derivativeShift f) g.derivative x) x := by
  have hd : Real.exp x * f.eval x + Real.exp x * f.derivative.eval x + g.derivative.eval x =
      exponentialPolynomial (derivativeShift f) g.derivative x := by
    simp [exponentialPolynomial, derivativeShift, mul_add]
  rw [← hd]
  exact ((Real.hasDerivAt_exp x).mul (f.hasDerivAt x)).add (g.hasDerivAt x)

private theorem derivativeShift_degree {f : ℝ[X]} (hf : f ≠ 0) :
    (derivativeShift f).degree = f.degree :=
  degree_add_eq_left_of_degree_lt (degree_derivative_lt hf)

private theorem iteratedShift_degree {f : ℝ[X]} (hf : f ≠ 0) (m : ℕ) :
    (derivativeShift^[m] f).degree = f.degree := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    have hn : derivativeShift^[m] f ≠ 0 := by
      intro hn
      exact hf (degree_eq_bot.mp (by simpa [hn, degree_zero] using ih.symm))
    exact (derivativeShift_degree hn).trans ih

private theorem rolle_nodes {f f' : ℝ → ℝ} (h : ∀ x, HasDerivAt f (f' x) x) {m : ℕ}
    (x : Fin (m + 1) → ℝ) (hm : StrictMono x) (hz : ∀ i, f (x i) = 0) :
    ∃ y : Fin m → ℝ, StrictMono y ∧ ∀ i, f' (y i) = 0 := by
  have he (i : Fin m) : ∃ y ∈ Set.Ioo (x i.castSucc) (x i.succ), f' y = 0 :=
    exists_hasDerivAt_eq_zero (hm Fin.castSucc_lt_succ)
      (fun a _ => (h a).continuousAt.continuousWithinAt) ((hz _).trans (hz _).symm)
      (fun a _ => h a)
  choose y hy hzero using he
  refine ⟨y, ?_, hzero⟩
  intro i j hij
  have hle : i.succ ≤ j.castSucc := by
    change i.val + 1 ≤ j.val
    exact Nat.succ_le_of_lt hij
  exact (hy i).2.trans_le ((hm.monotone hle).trans (hy j).1.le)

private theorem iterated_rolle_exponentialPolynomial (m : ℕ) :
    ∀ (f g : ℝ[X]) (n : ℕ) (x : Fin (n + m) → ℝ),
      StrictMono x → (∀ i, exponentialPolynomial f g (x i) = 0) →
      ∃ y : Fin n → ℝ, StrictMono y ∧
        ∀ i, exponentialPolynomial (derivativeShift^[m] f) (derivative^[m] g) (y i) = 0 := by
  induction m with
  | zero =>
    intro f g n x hx hz
    exact ⟨x, hx, hz⟩
  | succ m ih =>
    intro f g n x hx hz
    obtain ⟨z, hzm, hzz⟩ :=
      rolle_nodes (hasDerivAt_exponentialPolynomial f g) x hx hz
    simpa only [Function.iterate_succ_apply] using
      ih (derivativeShift f) g.derivative n z hzm hzz

/-- A polynomial times a real exponential plus another polynomial cannot vanish at as
many distinct real nodes as the sum of the two positive degree limits. -/
theorem exponentialPolynomial_unisolvent {p q : ℕ} (_hp : 0 < p) (hq : 0 < q)
    {f g : ℝ[X]} (hf : f ∈ degreeLT ℝ p) (hg : g ∈ degreeLT ℝ q)
    (x : Fin (p + q) → ℝ) (hx : StrictMono x)
    (hzeros : ∀ i, Real.exp (x i) * f.eval (x i) + g.eval (x i) = 0) :
    f = 0 ∧ g = 0 := by
  have hd {a : ℝ[X]} {n : ℕ} (hn : 0 < n) (ha : a ∈ degreeLT ℝ n) :
      a.natDegree < n := by
    by_cases hz : a = 0
    · simpa [hz] using hn
    · exact (natDegree_lt_iff_degree_lt hz).2 (mem_degreeLT.mp ha)
  have hgd := hd hq hg
  have hder : derivative^[q] g = 0 := iterate_derivative_eq_zero hgd
  obtain ⟨y, hym, hyz⟩ :=
    iterated_rolle_exponentialPolynomial q f g p x hx hzeros
  have hf0 : f = 0 := by
    by_contra hn
    have hsame := iteratedShift_degree hn q
    have hnf : derivativeShift^[q] f ≠ 0 := by
      intro hz
      exact hn (degree_eq_bot.mp (by simpa [hz, degree_zero] using hsame.symm))
    refine hnf (eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ hym.injective ?_ ?_)
    · intro i
      have hy : Real.exp (y i) * (derivativeShift^[q] f).eval (y i) = 0 := by
        simpa [exponentialPolynomial, hder] using hyz i
      exact (mul_eq_zero.mp hy).resolve_left (Real.exp_ne_zero _)
    · simp only [Fintype.card_fin]
      exact (natDegree_lt_iff_degree_lt hnf).2 (by simpa only [hsame] using mem_degreeLT.mp hf)
  refine ⟨hf0, eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ hx.injective ?_ ?_⟩
  · simpa [hf0] using hzeros
  · simpa using hgd.trans_le (Nat.le_add_left q p)

/-- The evaluation map for the thermal boundary equation at a finite node set. -/
def boundaryEvaluation (p q : ℕ) (nodes : Finset ℝ) :
    (degreeLT ℝ p × degreeLT ℝ q) →ₗ[ℝ] (nodes → ℝ) where
  toFun fg x := Real.exp (-(x : ℝ)) * fg.1.val.eval (x : ℝ) - fg.2.val.eval (x : ℝ)
  map_add' f g := by
    ext x
    simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add, eval_add, Pi.add_apply]
    ring
  map_smul' t f := by
    ext x
    change Real.exp (-(x : ℝ)) * ((t • f.1 : degreeLT ℝ p) : ℝ[X]).eval (x : ℝ) -
        ((t • f.2 : degreeLT ℝ q) : ℝ[X]).eval (x : ℝ) =
      t * (Real.exp (-(x : ℝ)) * f.1.val.eval (x : ℝ) - f.2.val.eval (x : ℝ))
    simp only [Submodule.coe_smul, eval_smul, smul_eq_mul]
    ring

private theorem boundaryEvaluation_injective {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    {nodes : Finset ℝ} (hn : nodes.card = p + q) :
    Function.Injective (boundaryEvaluation p q nodes) := by
  apply (LinearMap.ker_eq_bot).mp
  apply LinearMap.ker_eq_bot'.2
  intro fg hz
  let x := nodes.orderEmbOfFin hn
  have hz' (i : Fin (p + q)) :
      Real.exp (x i) * (-fg.2.val).eval (x i) + fg.1.val.eval (x i) = 0 := by
    have hi := congr_fun hz ⟨x i, nodes.orderEmbOfFin_mem hn i⟩
    change Real.exp (-(x i)) * fg.1.val.eval (x i) - fg.2.val.eval (x i) = 0 at hi
    have hh := sub_eq_zero.mp hi
    have hexp : Real.exp (x i) * Real.exp (-(x i)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    rw [eval_neg, ← hh, mul_neg, ← mul_assoc, hexp, one_mul, neg_add_cancel]
  have he := exponentialPolynomial_unisolvent hq hp (neg_mem fg.2.property) fg.1.property
    (fun i : Fin (q + p) => x (Fin.cast (Nat.add_comm q p) i))
    (x.strictMono.comp (by
      intro a b hab
      exact hab))
    (fun i => hz' (Fin.cast (Nat.add_comm q p) i))
  exact Prod.ext (Subtype.ext he.2) (Subtype.ext (neg_eq_zero.mp he.1))

private theorem finrank_degreeLT (q : ℕ) : Module.finrank ℝ (degreeLT ℝ q) = q := by
  rw [(degreeLTEquiv ℝ q).finrank_eq]
  simp

/-- The thermal boundary evaluation has full row rank at every node set of the stated size. -/
theorem boundaryEvaluation_surjective {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (nodes : Finset ℝ) (hn : nodes.card ≤ p + q) :
    Function.Surjective (boundaryEvaluation p q nodes) := by
  classical
  let (m : ℕ) : FiniteDimensional ℝ (degreeLT ℝ m) :=
    FiniteDimensional.of_injective (degreeLTEquiv ℝ m).toLinearMap
      (degreeLTEquiv ℝ m).injective
  let s : Set ℝ := nodes
  have hs : s.Finite := nodes.finite_toSet
  obtain ⟨t, ht, hst, hcard⟩ :=
    Set.exists_superset_ncard_eq hs (by simpa [s] using hn)
  let bigger := ht.toFinset
  have hb : bigger.card = p + q := by
    simpa [bigger, Set.ncard_eq_toFinset_card _ ht] using hcard
  have hd : Module.finrank ℝ (degreeLT ℝ p × degreeLT ℝ q) =
      Module.finrank ℝ (bigger → ℝ) := by
    rw [Module.finrank_prod, finrank_degreeLT, finrank_degreeLT]
    simpa using hb.symm
  have hsurj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mp
    (boundaryEvaluation_injective hp hq hb)
  intro b
  let B (x : bigger) := if hx : (x : ℝ) ∈ nodes then b ⟨x, hx⟩ else 0
  obtain ⟨fg, hfg⟩ := hsurj B
  refine ⟨fg, funext fun x => ?_⟩
  have hx : (x : ℝ) ∈ bigger := by
    simpa [bigger] using hst x.property
  simpa [B, x.property, boundaryEvaluation] using congr_fun hfg ⟨x, hx⟩

/-- At every specified mode, the homogeneous thermal interpolation conditions
admit a bounded-degree solution with first polynomial value one at that mode. -/
theorem boundaryInterpolation_noMissing {ι : Type*} [Fintype ι] {q : ℕ}
    (hq : 2 ≤ q) (hcard : Fintype.card ι + 1 ≤ 2 * q)
    (node : ι → ℝ) (hnode : Function.Injective node) (j : ι) :
    ∃ f g : ℝ[X], f ∈ degreeLT ℝ q ∧ g ∈ degreeLT ℝ q ∧
      (∀ i, Real.exp (-(node i)) * f.eval (node i) = g.eval (node i)) ∧ f.eval (node j) = 1 := by
  classical
  let a := node j
  let nodes := Finset.univ.image node
  let other := nodes.erase a
  have ha : a ∈ nodes := Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩
  have hc : nodes.card = Fintype.card ι := by
    rw [Finset.card_image_of_injective _ hnode, Finset.card_univ]
  have hn : other.card ≤ (q - 1) + (q - 1) := by
    have h := Finset.card_erase_of_mem ha
    change other.card = nodes.card - 1 at h
    omega
  have hq' : 0 < q - 1 := by omega
  let b (x : other) := (Real.exp (-a) - Real.exp (-(x : ℝ))) / ((x : ℝ) - a)
  obtain ⟨⟨f₀, g₀⟩, hfg⟩ := boundaryEvaluation_surjective hq' hq' other hn b
  let d : ℝ[X] := X - C a
  let f : ℝ[X] := 1 + d * f₀.val
  let g : ℝ[X] := C (Real.exp (-a)) + d * g₀.val
  have hdeg (c : ℝ) (p : degreeLT ℝ (q - 1)) :
      C c + d * p.val ∈ degreeLT ℝ q := by
    have hp : p.val.natDegree < q - 1 := by
      by_cases hz : p.val = 0
      · simpa [hz] using hq'
      · exact (natDegree_lt_iff_degree_lt hz).mpr (mem_degreeLT.mp p.property)
    have hdp : (d * p.val).natDegree ≤ 1 + p.val.natDegree :=
      natDegree_mul_le_of_le (natDegree_X_sub_C_le _) le_rfl
    have hd' : (C c + d * p.val).natDegree < q := by
      refine (natDegree_add_le _ _).trans_lt (max_lt_iff.mpr ⟨?_, ?_⟩)
      · simpa using hq'.trans_le (Nat.sub_le q 1)
      · omega
    exact mem_degreeLT.mpr
      (degree_le_natDegree.trans_lt (by exact_mod_cast hd'))
  refine ⟨f, g, by simpa [f] using hdeg 1 f₀, hdeg _ g₀, ?_, ?_⟩
  · intro i
    by_cases hij : i = j
    · subst i
      simp [a, f, g, d]
    · have hx : node i ≠ a := fun hi => hij (hnode hi)
      have hxi : node i ∈ other := Finset.mem_erase.mpr
        ⟨hx, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩
      have hi := congr_fun hfg ⟨node i, hxi⟩
      change Real.exp (-(node i)) * f₀.val.eval (node i) - g₀.val.eval (node i) =
        (Real.exp (-a) - Real.exp (-(node i))) / (node i - a) at hi
      have he := (eq_div_iff (sub_ne_zero.mpr hx)).mp hi
      simp only [f, g, d, eval_add, eval_one, eval_mul, eval_sub, eval_X, eval_C]
      linear_combination he
  · simp [a, f, d]

end

end C113
