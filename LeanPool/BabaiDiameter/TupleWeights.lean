/-
Copyright (c) 2026 Matija Bucić. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matija Bucić
-/
module

public import LeanPool.BabaiDiameter.Iteration

/-! # Removing exceptional rows of a tuple operator

An exceptional input or output prefix costs the square root of its
density and one copy of the operator norm at the shorter length.
-/

@[expose] public section

namespace BabaiDiameter

-- PolyTupleWeights.lean
section

-- PolyManyRestore
section


namespace PolyDiam.ManyStep
open Equiv Finset Real LowDegree PrefixMixing Law MatrixTransfer
noncomputable section

variable {V : Type} [Fintype V] {i s : ℕ} {p₀ δ ε : ℝ}

lemma norm1_aux {X : Type} [Fintype X] (x : X → ℝ)
    (h : (∑ a, x a ^ 2) ≤ 1) (a : Finset X) (hz : ∀ u ∉ a, x u = 0) :
    (∑ u, x u) ^ 2 ≤ (a.card : ℝ) := by
  rw [← sum_subset (subset_univ a) (fun u _ hu => hz u hu)]
  have ht := (sum_mul_sq_le_sq_mul_sq a x (fun _ => (1 : ℝ))).trans
    (mul_le_mul_of_nonneg_right (le_trans
      (sum_le_sum_of_subset_of_nonneg (subset_univ a) (fun _ _ _ => sq_nonneg _)) h)
      (sum_nonneg (fun _ _ => sq_nonneg _)))
  simpa using ht

lemma norm1_density {X : Type} [Fintype X] (x : X → ℝ)
    (h : (∑ a, x a ^ 2) ≤ 1) (a : Finset X) (hz : ∀ u ∉ a, x u = 0)
    (he : 0 ≤ ε) (ha : (a.card : ℝ) ≤ ε ^ 2 * Fintype.card X) :
    (∑ u, x u) ≤ ε * √(Fintype.card X : ℝ) := by
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, sq_sqrt (by positivity)]
  exact (norm1_aux x h a hz).trans ha

/-- The lens given by `√(∑ z, v P z ^ 2)`. -/
def lens (v : Tuple V i → (Fin s → V) → ℝ) (P : Tuple V i) : ℝ :=
  √(∑ z, v P z ^ 2)

lemma lens_nonneg (v : Tuple V i → (Fin s → V) → ℝ) (P : Tuple V i) :
    0 ≤ lens v P := sqrt_nonneg _

lemma lens_sq (v : Tuple V i → (Fin s → V) → ℝ) (P : Tuple V i) :
    lens v P ^ 2 = ∑ z, v P z ^ 2 := sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)

lemma lens_shift (v u : Tuple V i → (Fin s → V) → ℝ) (g : Perm V)
    (P Q : Tuple V i) :
    |∑ z, v P z * u Q (postperm (Fin s) g z)| ≤ lens v P * lens u Q := by
  apply le_of_sq_le_sq _ (mul_nonneg (lens_nonneg _ _) (lens_nonneg _ _))
  rw [sq_abs, mul_pow, lens_sq, lens_sq]
  have h := sum_mul_sq_le_sq_mul_sq univ (v P) (fun z => u Q (postperm (Fin s) g z))
  rw [← Equiv.sum_comp (postperm (Fin s) g) (fun z => u Q z ^ 2)]
  exact h

/-- The uniform condition `∀ P ∈ A, ∀ z, v P z = 0`. -/
def vanish (A : Finset (Tuple V i)) (v : Tuple V i → (Fin s → V) → ℝ) : Prop :=
  ∀ P ∈ A, ∀ z, v P z = 0

section
variable [DecidableEq V]

/-- The keep given by `fun P z => if P ∈ A then 0 else v P z`. -/
def keep (A : Finset (Tuple V i)) (v : Tuple V i → (Fin s → V) → ℝ) :=
  fun P z => if P ∈ A then 0 else v P z

lemma keep_sub (A : Finset (Tuple V i)) (v : Tuple V i → (Fin s → V) → ℝ) :
    keep A v + keep (univ \ A) v = v := by
  funext P z
  by_cases h : P ∈ A <;> simp [keep, h]

lemma keep_energy (A : Finset (Tuple V i)) (v : Tuple V i → (Fin s → V) → ℝ)
    (hv : (∑ P, ∑ z, v P z ^ 2) ≤ 1) :
    (∑ P, ∑ z, keep A v P z ^ 2) ≤ 1 := by
  refine le_trans ?_ hv
  refine sum_le_sum fun P _ => sum_le_sum fun z _ => ?_
  unfold keep
  split
  · simpa using sq_nonneg (v P z)
  · exact le_rfl

lemma keep_harmonic (A : Finset (Tuple V i)) (v : Tuple V i → (Fin s → V) → ℝ)
    (hv : ∀ P, harmonic prefixRow P (v P)) (P : Tuple V i) :
    harmonic prefixRow P (keep A v P) := by
  by_cases h : P ∈ A
  · change harmonic prefixRow P (fun z => if P ∈ A then 0 else v P z)
    simp only [ite_eq_left h]
    exact harmonic_zero _ _
  change harmonic prefixRow P (fun z => if P ∈ A then 0 else v P z)
  simpa only [ite_eq_right h] using hv P

lemma keep_l1 (A : Finset (Tuple V i)) (v : Tuple V i → (Fin s → V) → ℝ)
    (hv : (∑ P, ∑ z, v P z ^ 2) ≤ 1) (he : 0 ≤ ε)
    (ha : (A.card : ℝ) ≤ ε ^ 2 * Fintype.card (Tuple V i)) :
    (∑ P, lens (keep (univ \ A) v) P) ≤ ε * √(Fintype.card (Tuple V i) : ℝ) := by
  refine norm1_density _ ?_ A ?_ he ha
  · simp only [lens_sq]
    exact keep_energy _ _ hv
  · intro P hp
    simp [lens, keep, hp]

end

lemma full_l1 (v : Tuple V i → (Fin s → V) → ℝ)
    (hv : (∑ P, ∑ z, v P z ^ 2) ≤ 1) :
    (∑ P, lens v P) ≤ 1 * √(Fintype.card (Tuple V i) : ℝ) :=
  norm1_density _ (by simpa only [lens_sq] using hv) univ (by simp) zero_le_one (by simp)

variable [DecidableEq V] {p : Prob V}

lemma uniform_form (x y : Tuple V i → ℝ) :
    (Prob.unif V).E (fun g => ∑ P, x P * y (onTuple i g P)) =
      (∑ P, x P) * (∑ Q, y Q) / Fintype.card (Tuple V i) := by
  rw [Prob.E]
  conv_lhs => simp only [mul_sum]
  rw [sum_comm]
  have hh (P : Tuple V i) : (Prob.unif V).E (fun g => x P * y (onTuple i g P)) =
      x P * ((Fintype.card (Tuple V i) : ℝ)⁻¹ * ∑ Q, y Q) := by
    rw [Prob.E_mul, Prob.E_unif,← mul_sum]
  change (∑ P, (Prob.unif V).E (fun g => x P * y (onTuple i g P))) = _
  simp_rw [hh]
  rw [← sum_mul, div_eq_mul_inv]
  ring

lemma limited (hp : PrefixBound i p δ) (hi : i ≤ Fintype.card V)
    (v u : Tuple V i → (Fin s → V) → ℝ)
    (hv : (∑ P, ∑ z, v P z ^ 2) ≤ 1) (hu : (∑ P, ∑ z, u P z ^ 2) ≤ 1)
    {a b : ℝ}
    (ha : (∑ P, lens v P) ≤ a * √(Fintype.card (Tuple V i) : ℝ))
    (hb : (∑ P, lens u P) ≤ b * √(Fintype.card (Tuple V i) : ℝ)) :
    |form i s p v u| ≤ δ + a * b := by
  have h := hp (lens v) (lens u) (by simpa only [lens_sq] using hv)
    (by simpa only [lens_sq] using hu)
  rw [uniform_form] at h
  have hn : 0 < (Fintype.card (Tuple V i) : ℝ) := by
    exact Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr
      (Function.Embedding.nonempty_of_card_le (by simpa using hi)))
  have h₁ : 0 ≤ ∑ P, lens v P := sum_nonneg (fun _ _ => lens_nonneg _ _)
  have h₂ : 0 ≤ ∑ P, lens u P := sum_nonneg (fun _ _ => lens_nonneg _ _)
  have hvu : (∑ P, lens v P) * (∑ P, lens u P) / Fintype.card (Tuple V i) ≤ a * b := by
    apply (div_le_iff₀ hn).mpr
    refine (mul_le_mul ha hb h₂ (h₁.trans ha)).trans_eq ?_
    rw [mul_mul_mul_comm,← _root_.sq, sq_sqrt hn.le]
  refine le_trans (b := p.E (fun g => ∑ P, lens v P * lens u (onTuple i g P))) ?_
    (by linarith only [(abs_le.mp h).2, hvu])
  unfold form Prob.E
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun g _ => ?_)
  rw [abs_mul, abs_of_nonneg (p.nonneg _)]
  exact mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans
    (sum_le_sum fun P _ => lens_shift _ _ _ _ _)) (p.nonneg _)

theorem restore (hp : PrefixBound i p δ) (hi : i ≤ Fintype.card V)
    (he : 0 ≤ ε) (A B : Finset (Tuple V i))
    (ha : (A.card : ℝ) ≤ ε ^ 2 * Fintype.card (Tuple V i))
    (hb : (B.card : ℝ) ≤ ε ^ 2 * Fintype.card (Tuple V i))
    (h : ∀ v u : Tuple V i → (Fin s → V) → ℝ,
      (∀ P, harmonic prefixRow P (v P)) →
      (∑ P, ∑ z, v P z ^ 2) ≤ 1 → (∑ P, ∑ z, u P z ^ 2) ≤ 1 →
      vanish A v → vanish B u → |form i s p v u| ≤ p₀) :
    RowBound i s p (2 * δ + 2 * ε + p₀) := by
  intro v u hrow hv hu
  have h₁ := limited hp hi _ u (keep_energy (univ \ A) _ hv) hu
    (keep_l1 A _ hv he ha) (full_l1 _ hu)
  have h₂ := limited hp hi _ _ (keep_energy A _ hv) (keep_energy (univ \ B) _ hu)
    (full_l1 _ (keep_energy A _ hv)) (keep_l1 B _ hu he hb)
  have h₃ := h _ _ (keep_harmonic A _ hrow) (keep_energy A _ hv) (keep_energy B _ hu)
    (by intro P hP z; simp [keep, hP]) (by intro P hP z; simp [keep, hP])
  rw [← keep_sub A v, form_sum,← keep_sub B u, form_sum_right, keep_sub B u]
  exact (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans (by linarith))

end
end PolyDiam.ManyStep

end

-- PolyManyMean
section

/-! # Expectation over the finite records of the experiment -/
namespace PolyDiam.ManyStep
open Equiv Finset Real LowDegree PrefixMixing Law MatrixTransfer
noncomputable section

/-- The mean data used by `ManyStep`, carrying `w`, `nn`, `total`. -/
structure Mean (X : Type) [Fintype X] where
  /-- The `w` component of `Mean`, of type `X → ℝ`. -/
  w : X → ℝ
  nn : ∀ x, 0 ≤ w x
  total : ∑ x, w x = 1

namespace Mean
variable {X Y : Type} [Fintype X] [Fintype Y]
variable (p : Mean X) (q : Mean Y)

/-- The sum over `x` of `p.w x * f x`. -/
def E (f : X → ℝ) : ℝ := ∑ x, p.w x * f x

theorem mono {f g : X → ℝ} (h : ∀ x, f x ≤ g x) : p.E f ≤ p.E g :=
  sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (p.nn x)

theorem mono_on {f g : X → ℝ} (h : ∀ x, p.w x ≠ 0 → f x ≤ g x) : p.E f ≤ p.E g := by
  apply sum_le_sum
  intro x _
  by_cases hh : p.w x = 0
  · simp [hh]
  exact mul_le_mul_of_nonneg_left (h x hh) (p.nn x)

theorem congr {f g : X → ℝ} (h : ∀ x, f x = g x) : p.E f = p.E g :=
  congrArg p.E (funext h)

theorem const (a : ℝ) : p.E (fun _ => a) = a := by
  rw [E,← sum_mul, p.total, one_mul]

theorem left (a : ℝ) (f : X → ℝ) : p.E (fun x => a * f x) = a * p.E f := by
  rw [E, E, mul_sum]
  exact sum_congr rfl fun x _ => mul_left_comm _ _ _

theorem right (a : ℝ) (f : X → ℝ) : p.E (fun x => f x * a) = p.E f * a := by
  simp only [E, sum_mul, mul_assoc]

theorem add (f g : X → ℝ) : p.E (fun x => f x + g x) = p.E f + p.E g := by
  simp only [E, mul_add, sum_add_distrib]

theorem sub (f g : X → ℝ) : p.E (fun x => f x - g x) = p.E f - p.E g := by
  simp only [E, mul_sub, sum_sub_distrib]

theorem swap (f : X → Y → ℝ) :
    p.E (fun x => q.E (fun y => f x y)) = q.E (fun y => p.E (fun x => f x y)) := by
  simp only [E, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => mul_left_comm _ _ _

theorem through (f : X → Y → ℝ) :
    p.E (fun x => ∑ y, f x y) = ∑ y, p.E (fun x => f x y) := by
  simp only [E, mul_sum]
  rw [sum_comm]

theorem abs_le (f : X → ℝ) : |p.E f| ≤ p.E (fun x => |f x|) :=
  (abs_sum_le_sum_abs _ _).trans_eq (sum_congr rfl fun x _ => by
    rw [abs_mul, abs_of_nonneg (p.nn x)])

theorem nonneg {f : X → ℝ} (h : ∀ x, 0 ≤ f x) : 0 ≤ p.E f :=
  (p.const 0).symm.le.trans (p.mono h)

theorem bounded {f : X → ℝ} {a : ℝ} (h : ∀ x, f x ≤ a) : p.E f ≤ a :=
  (p.mono h).trans_eq (p.const a)

theorem squares (f : X → ℝ) : p.E f ^ 2 ≤ p.E (fun x => f x ^ 2) := by
  have h : p.E (fun x => 2 * p.E f * f x - (p.E f) ^ 2) ≤ p.E (fun x => f x ^ 2) :=
    p.mono fun x => by nlinarith only [sq_nonneg (p.E f - f x)]
  rw [sub, left, const] at h
  linarith only [h]

theorem prod (f g : X → ℝ) :
    p.E f * p.E g = p.E (fun x => p.E fun y => f x * g y) := by
  simp only [left, right]

/-- The law given by `⟨σ.w, σ.nonneg, σ.total⟩`. -/
def law {V : Type} [Fintype V] [DecidableEq V] (σ : Prob V) : Mean (Perm V) :=
  ⟨σ.w, σ.nonneg, σ.total⟩

theorem expectation {V : Type} [Fintype V] [DecidableEq V] (σ : Prob V)
    (f : Perm V → ℝ) : (law σ).E f = σ.E f := rfl

/-- The numerical uniform used in the mean estimate. -/
def uniform [Nonempty X] : Mean X where
  w _ := (Fintype.card X : ℝ)⁻¹
  nn _ := by positivity
  total := by
    have hn : 0 < (Fintype.card X : ℝ) := by exact_mod_cast Fintype.card_pos
    rw [sum_const, card_univ, nsmul_eq_mul, mul_inv_cancel₀ hn.ne']

theorem all [Nonempty X] (f : X → ℝ) :
    uniform.E f = (∑ x, f x) / Fintype.card X := by
  rw [E, div_eq_inv_mul, mul_sum]
  rfl

/-- The numerical pair used in the mean estimate. -/
def pair (t : X → Mean Y) : Mean (X × Y) where
  w xy := p.w xy.1 * (t xy.1).w xy.2
  nn xy := mul_nonneg (p.nn _) ((t _).nn _)
  total := by simp only [Fintype.sum_prod_type,← mul_sum, total, mul_one]

theorem pair_E (t : X → Mean Y) (f : X × Y → ℝ) :
    (p.pair t).E f = p.E fun x => (t x).E fun y => f (x, y) := by
  simp only [E, pair, Fintype.sum_prod_type, mul_sum, mul_assoc]

/-- The sum defining the map in the mean calculation. -/
def map (f : X → Y) [DecidableEq Y] : Mean Y where
  w y := ∑ x, if f x = y then p.w x else 0
  nn _ := sum_nonneg fun x _ => by
    split
    · exact p.nn _
    · exact le_rfl
  total := by rw [sum_comm]; simp [p.total]

end Mean

end
end PolyDiam.ManyStep

end

-- PolyManyWeight
section

/-! # The weighted representation and its two quadratic forms

The first record consists of h and z. Each possible second record x
within that fibre gives a word d and a set on which d agrees with
the representative. All expectations below are taken before weighting.
-/
namespace PolyDiam.ManyStep
open Equiv Finset Real LowDegree PrefixMixing Law MatrixTransfer
noncomputable section

variable {V R X : Type} [Fintype V] [Fintype R] [Fintype X] {i s : ℕ}

/-- The record data used by `ManyStep`, carrying `outer`, `inner`, `word`, `rep`, `weight`. -/
structure Record (V R X : Type) [Fintype R] [Fintype X] (i : ℕ) where
  /-- The outer component of `Record`, of type `Mean R`. -/
  outer : Mean R
  /-- The inner component of `Record`, of type `R → Mean X`. -/
  inner : R → Mean X
  /-- The word component of `Record`, of type `R → X → Perm V`. -/
  word : R → X → Perm V
  /-- The representative component of `Record`, of type `R → Perm V`. -/
  rep : R → Perm V
  /-- The weight component of `Record`, of type `R → X → Tuple V i → ℝ`. -/
  weight : R → X → Tuple V i → ℝ
  /-- The pool component of `Record`, of type `R → Tuple V i → Prop`. -/
  pool : R → Tuple V i → Prop
  /-- The scale component of `Record`, of type `R → ℝ`. -/
  scale : R → ℝ
  pos : ∀ r, 0 < scale r
  same : ∀ r x P, weight r x P ≠ 0 → pool r P ∧ onTuple i (word r x) P = onTuple i (rep r) P

/-- The row functions of type `(Fin s → V) → ℝ`. -/
abbrev Row (V : Type) (s : ℕ) := (Fin s → V) → ℝ
/-- The rows functions of type `Tuple V i → Row V s`. -/
abbrev Rows (V : Type) (i s : ℕ) := Tuple V i → Row V s

/-- The sum over `z` of `v z ^ 2`. -/
def energy (v : Row V s) : ℝ := ∑ z, v z ^ 2

/-- The sum over `z` of `v z * u (postperm (Fin s) d z)`. -/
def corr (v u : Row V s) (d : Perm V) : ℝ :=
  ∑ z, v z * u (postperm (Fin s) d z)

lemma corr_shift (v u : Row V s) (γ d : Perm V) :
    corr v u (γ * d) =
      ∑ z, v (postperm (Fin s) d⁻¹ z) * u (postperm (Fin s) γ z) := by
  apply Fintype.sum_equiv (postperm (Fin s) d)
  intro z
  have h : postperm (Fin s) d⁻¹ (postperm (Fin s) d z) = z :=
    (postperm (Fin s) d).symm_apply_apply z
  rw [h]
  rfl

lemma corr_zero (u : Row V s) (d : Perm V) :
    corr (fun _ => 0) u d = 0 := by simp [corr]

omit [Fintype V] in
lemma mov (a b : Perm V) (P : Tuple V i) :
    onTuple i (a * b) P = onTuple i a (onTuple i b P) := rfl

namespace Record
variable (A : Record V R X i)

open scoped Classical in
/-- The bill given by `if A.pool r S then (A.scale r)⁻¹ else 0`. -/
def bill (r : R) (S : Tuple V i) : ℝ :=
  if A.pool r S then (A.scale r)⁻¹ else 0

open scoped Classical in
/-- The numerical row used in the record estimate. -/
def row (r : R) (g : Perm V) (P : Tuple V i) (v : Row V s) : Row V s :=
  fun z => (A.inner r).E fun x => A.weight r x (onTuple i g P) *
    v (postperm (Fin s) (A.word r x * g)⁻¹ z)

open scoped Classical in
/-- The numerical term used in the record estimate. -/
def term (r : R) (g γ : Perm V) (P : Tuple V i) (v : Row V s) (u : Rows V i s) : ℝ :=
  (A.inner r).E fun x => A.weight r x (onTuple i g P) *
    corr v (u (onTuple i (γ * (A.word r x * g)) P)) (γ * (A.word r x * g))

open scoped Classical in
lemma term_eq (r : R) (g γ : Perm V) (P : Tuple V i) (v : Row V s) (u : Rows V i s) :
    A.term r g γ P v u =
      corr (A.row r g P v) (u (onTuple i (γ * A.rep r * g) P)) γ := by
  simp only [term, corr_shift v _ γ, mov]
  simp only [corr, row,← Mean.right,← Mean.through]
  apply Mean.congr
  intro x
  rw [mul_sum]
  apply sum_congr rfl
  intro z _
  by_cases he : A.weight r x (onTuple i g P) = 0
  · simp [he]
  rw [(A.same r x _ he).2, mul_assoc]

open scoped Classical in
lemma term_bound (r : R) (g γ : Perm V) (P : Tuple V i)
    (v : Row V s) (u : Rows V i s) (t : ℝ) (ht : 0 ≤ t) :
    t * |A.term r g γ P v u| ≤
      t ^ 2 * (A.bill r (onTuple i g P) * energy (u (onTuple i (γ * A.rep r * g) P))) +
      A.scale r * energy (A.row r g P v) := by
  rw [term_eq]
  let a := A.row r g P v
  let b := u (onTuple i (γ * A.rep r * g) P)
  have hd := A.pos r
  by_cases h : A.pool r (onTuple i g P)
  · rw [bill, ite_eq_left h]
    have hb : energy b = ∑ z, b (postperm (Fin s) γ z) ^ 2 :=
      (Equiv.sum_comp (postperm (Fin s) γ) (fun z => b z ^ 2)).symm
    change t * |∑ z, a z * b (postperm (Fin s) γ z)| ≤
      t ^ 2 * ((A.scale r)⁻¹ * energy b) + A.scale r * (∑ z, a z ^ 2)
    refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) ht).trans ?_
    rw [hb, mul_sum, mul_sum, mul_sum, mul_sum,← sum_add_distrib]
    refine sum_le_sum fun z _ => ?_
    let c := b (postperm (Fin s) γ z)
    change t * |a z * c| ≤ t ^ 2 * ((A.scale r)⁻¹ * c ^ 2) + A.scale r * a z ^ 2
    apply (mul_le_mul_iff_right₀ hd).mp
    have he := sq_nonneg (A.scale r * |a z| - t*|c|)
    rw [sub_sq, mul_pow, mul_pow, sq_abs, sq_abs] at he
    rw [abs_mul]
    have h₁ : A.scale r * (t ^ 2 * ((A.scale r)⁻¹ * c ^ 2)) = t ^ 2 * c ^ 2 := by
      field_simp
    rw [mul_add, h₁]
    nlinarith only [he, sq_nonneg (t * c), sq_nonneg (A.scale r * a z)]
  · have hv : A.row r g P v = fun _ => 0 := by
      funext z
      have he (x : X) : A.weight r x (onTuple i g P) = 0 :=
        by_contra fun h₀ => h (A.same r x _ h₀).1
      simp only [row, he, zero_mul, Mean.const]
    simp [hv, corr_zero, bill, h, energy]

variable [DecidableEq V]

open scoped Classical in
/-- The weighting exactly multiplies every test of d by l(S). -/
def Represents (d : Prob V) (l : Tuple V i → ℝ) : Prop :=
  ∀ (S : Tuple V i) (f : Perm V → ℝ),
    A.outer.E (fun r => (A.inner r).E fun x => A.weight r x S * f (A.word r x)) =
      l S * (Mean.law d).E f

open scoped Classical in
/--
The right cost given by `(Mean.law σ).E fun g => A.outer.E fun r => A.scale r * energy (A.row
r g P v)`.
-/
def rightCost (P : Tuple V i) (v : Row V s) (σ : Prob V) : ℝ :=
  (Mean.law σ).E fun g => A.outer.E fun r =>
    A.scale r * energy (A.row r g P v)

open scoped Classical in
/-- The numerical left cost used in the record estimate. -/
def leftCost (Q : Tuple V i) (σ : Prob V) : ℝ :=
  (Mean.law σ).E fun γ => A.outer.E fun r =>
    A.bill r (onTuple i (A.rep r)⁻¹ (onTuple i γ⁻¹ Q))

end Record
end
end PolyDiam.ManyStep

end

-- PolyManyInsert
section

/-! # Inserting the mean weight on the input prefix -/
namespace PolyDiam.ManyStep
open Equiv Finset Real LowDegree PrefixMixing Law MatrixTransfer
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {i s : ℕ}

/-- The triple given by `(σ.thenP d).thenP σ`. -/
def triple (σ d : Prob V) := (σ.thenP d).thenP σ

/-- The numerical tilted used in the many step estimate. -/
def tilted (σ d : Prob V) (v u : Rows V i s) (l : Tuple V i → ℝ) : ℝ :=
  (Mean.law σ).E fun g => (Mean.law σ).E fun γ => (Mean.law d).E fun a =>
    ∑ P, l (onTuple i g P) *
      corr (v P) (u (onTuple i (γ * (a * g)) P)) (γ * (a * g))

lemma initial_tilt (σ d : Prob V) (v u : Rows V i s) :
    form i s (triple σ d) v u = tilted σ d v u (fun _ => 1) := by
  rw [form, triple, Prob.E_thenP, Prob.E_thenP]
  unfold tilted
  simp only [one_mul]
  apply congrArg σ.E
  funext g
  exact Mean.swap (Mean.law d) (Mean.law σ) _

/-- The sum over `P` of `(l (onTuple i g P)-1) ^ 2 * energy (v P)`. -/
def residual (l : Tuple V i → ℝ) (v : Rows V i s) (g : Perm V) :=
  ∑ P, (l (onTuple i g P)-1) ^ 2 * energy (v P)

omit [DecidableEq V] in
lemma residual_bound (v u : Rows V i s) (g w : Perm V) (l : Tuple V i → ℝ)
    (t : ℝ) (ht : 0 ≤ t) (hu : (∑ P, ∑ z, u P z ^ 2) ≤ 1) :
    t * |∑ P, (l (onTuple i g P)-1) * corr (v P) (u (onTuple i w P)) w| ≤
      residual l v g + t ^ 2 := by
  have hh := mul_le_mul_of_nonneg_left ((move_squares u w).trans_le hu) (sq_nonneg t)
  rw [mul_one] at hh
  refine le_trans ?_ (add_le_add le_rfl hh)
  unfold residual corr energy
  simp only [mul_sum,← sum_add_distrib]
  refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) ht).trans ?_
  rw [mul_sum]
  apply sum_le_sum
  intro P _
  refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) ht).trans ?_
  rw [mul_sum]
  apply sum_le_sum
  intro z _
  let a := (l (onTuple i g P)-1) * v P z
  let b := u (onTuple i w P) (postperm (Fin s) w z)
  rw [← mul_assoc,← mul_pow,← mul_pow]
  change t * |a * b| ≤ a ^ 2 + (t * b) ^ 2
  rw [abs_mul]
  have h₁ := sq_nonneg (|a|-t*|b|)
  rw [sub_sq, mul_pow, sq_abs, sq_abs] at h₁
  linarith only [h₁,
    mul_nonneg ht (mul_nonneg (abs_nonneg a) (abs_nonneg b))]

lemma tilted_residual (σ d : Prob V) (v u : Rows V i s) (l : Tuple V i → ℝ)
    {t : ℝ} (ht : 0 ≤ t) (hu : (∑ P, ∑ z, u P z ^ 2) ≤ 1) :
    t * |tilted σ d v u l - form i s (triple σ d) v u| ≤
      (Mean.law σ).E (residual l v) + t ^ 2 := by
  rw [initial_tilt]
  simp only [tilted,← Mean.sub,← sum_sub_distrib,← sub_mul]
  refine (mul_le_mul_of_nonneg_left (Mean.abs_le _ _) ht).trans ?_
  rw [← Mean.left,← Mean.const (Mean.law σ) (t ^ 2),← Mean.add]
  refine Mean.mono _ fun g => ?_
  refine (mul_le_mul_of_nonneg_left (Mean.abs_le _ _) ht).trans ?_
  rw [← Mean.left]
  refine Mean.bounded _ fun γ => ?_
  refine (mul_le_mul_of_nonneg_left (Mean.abs_le _ _) ht).trans ?_
  rw [← Mean.left]
  exact Mean.bounded _ fun a => residual_bound _ _ _ _ _ _ ht hu

lemma inserted (σ d : Prob V) (v u : Rows V i s) (l : Tuple V i → ℝ)
    {t : ℝ} (ht : 0 < t) (hu : (∑ P, ∑ z, u P z ^ 2) ≤ 1)
    (he : (Mean.law σ).E (residual l v) ≤ t ^ 2) :
    |form i s (triple σ d) v u| ≤ |tilted σ d v u l| + 2 * t := by
  have h₁ := tilted_residual σ d v u l ht.le hu
  have h₂ : |tilted σ d v u l - form i s (triple σ d) v u| ≤ 2 * t := by
    apply (mul_le_mul_iff_right₀ ht).mp
    linarith only [h₁, he]
  linarith only [h₂, abs_sub_abs_le_abs_sub (form i s (triple σ d) v u) (tilted σ d v u l),
    le_abs_self (|form i s (triple σ d) v u|-|tilted σ d v u l|),
    abs_sub_comm (form i s (triple σ d) v u) (tilted σ d v u l)]

lemma residual_test (σ : Prob V) (v : Rows V i s) (l : Tuple V i → ℝ)
    {t : ℝ} (hv : (∑ P, ∑ z, v P z ^ 2) ≤ 1)
    (h : ∀ P, (∀ z, v P z = 0) ∨
      (Mean.law σ).E (fun g => (l (onTuple i g P) - 1) ^ 2) ≤ t ^ 2) :
    (Mean.law σ).E (residual l v) ≤ t ^ 2 := by
  unfold residual
  rw [Mean.through]
  refine le_trans (b := t ^ 2 * ∑ P, energy (v P)) ?_ ?_
  · rw [mul_sum]
    apply sum_le_sum
    intro P _
    rw [Mean.right]
    rcases h P with hz | hp
    · simp [energy, hz]
    exact mul_le_mul_of_nonneg_right hp (sum_nonneg fun _ _ => sq_nonneg _)
  exact mul_le_of_le_one_right (sq_nonneg _) hv

end
end PolyDiam.ManyStep

end

-- PolyTriple
section

/-! # Prefix bounds after further independent permutations -/
namespace PolyDiam.ManyStep
open Real Finset Equiv LowDegree Law MatrixTransfer PrefixMixing HarmonicFill
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V]
variable {i s j k : ℕ} {p : Prob V} {δ : ℝ}

theorem then_reverse_order (q p : Prob V) (f : Perm V → ℝ) :
    (p.thenP q).E f = q.E fun h => p.E fun g => f (h * g) := by
  rw [Prob.E_thenP]
  simp only [Prob.E, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem PrefixBound.thenP (h : PrefixBound i p δ) (q : Prob V) :
    PrefixBound i (p.thenP q) δ := by
  intro x y hx hy
  rw [← Prob.unif_thenP q, then_reverse_order, then_reverse_order,← Prob.E_sub]
  apply Prob.abs_E_le
  intro a
  simp only [onTuple_mul]
  apply h x (fun z => y (onTuple i a z)) hx
  exact (Equiv.sum_comp (onTuple i a) (fun z => y z ^ 2)).trans_le hy

theorem precise_triple (h : Precise p k) (hi : i ≤ k) (d : Prob V) :
    PrefixBound i (triple p d) ((Fintype.card V : ℝ) ^ (-100 * (k : ℝ))) :=
  ((prefix_of_close (by positivity) (h i hi)).thenP d).thenP p

end
end PolyDiam.ManyStep

end

-- PolyManyFactors
section

/-! # Weighted Cauchy estimate and restoration of the exceptional rows -/
namespace PolyDiam.ManyStep
open Equiv Finset Real LowDegree PrefixMixing Law MatrixTransfer
noncomputable section

namespace Record
variable {V X R : Type} [Fintype V] [Fintype X] [Fintype R] [DecidableEq V] {i s : ℕ}
  {l : Tuple V i → ℝ} {σ d : Prob V} {A : Record V R X i}

/-- The weighted data in the record construction. -/
def weighted (A : Record V R X i) (σ : Prob V) (v u : Rows V i s) :=
  (Mean.law σ).E fun g => (Mean.law σ).E fun γ =>
    A.outer.E fun r => ∑ P, A.term r g γ P (v P) u

lemma weighted_eq (ha : A.Represents d l) (v u : Rows V i s) :
    A.weighted σ v u = tilted σ d v u l := by
  apply Mean.congr
  intro g
  apply Mean.congr
  intro γ
  rw [Mean.through, Mean.through]
  apply sum_congr rfl
  intro P _
  rw [Mean.left]
  exact ha _ (fun a => corr (v P) (u (onTuple i (γ * (a * g)) P)) (γ * (a * g)))

omit [DecidableEq V] in
lemma left_bill (r : R) (g γ : Perm V) (u : Rows V i s) :
    (∑ P, A.bill r (onTuple i g P) * energy (u (onTuple i (γ * A.rep r * g) P))) =
     ∑ Q, A.bill r (onTuple i (A.rep r)⁻¹ (onTuple i γ⁻¹ Q)) * energy (u Q) := by
  refine Fintype.sum_equiv (onTuple i (γ * A.rep r * g)) _ _ fun P => ?_
  rw [← mov,← mov, mul_assoc γ, mul_assoc (A.rep r)⁻¹, inv_mul_cancel_left, inv_mul_cancel_left]

lemma bill_total (u : Rows V i s) (g : Perm V) :
    ((Mean.law σ).E fun γ => A.outer.E fun r => ∑ P,
      A.bill r (onTuple i g P) * energy (u (onTuple i (γ * A.rep r * g) P))) =
      ∑ Q, A.leftCost Q σ * energy (u Q) := by
  simp_rw [left_bill, Mean.through, Mean.right]
  rfl

lemma weighted_bound (A : Record V R X i) (σ : Prob V) (v u : Rows V i s)
    (t : ℝ) (ht : 0 ≤ t) :
    t * |A.weighted σ v u| ≤
      t ^ 2 * (∑ Q, A.leftCost Q σ * energy (u Q)) + ∑ P, A.rightCost P (v P) σ := by
  let f (g : Perm V) (r : R) (P : Tuple V i) := A.scale r * energy (A.row r g P (v P))
  let L (g γ : Perm V) (r : R) (P : Tuple V i) :=
    A.bill r (onTuple i g P) * energy (u (onTuple i (γ * A.rep r * g) P))
  have hu (g γ : Perm V) (r : R) :
      t * |∑ P, A.term r g γ P (v P) u| ≤ t ^ 2 * (∑ P, L g γ r P) + ∑ P, f g r P := by
    refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) ht).trans ?_
    rw [mul_sum, mul_sum,← sum_add_distrib]
    exact sum_le_sum fun P _ => A.term_bound _ _ _ _ _ _ _ ht
  unfold weighted
  refine (mul_le_mul_of_nonneg_left (Mean.abs_le _ _) ht).trans ?_
  rw [← Mean.left]
  have hm : (∑ P, A.rightCost P (v P) σ) =
      (Mean.law σ).E (fun g => A.outer.E (fun r => ∑ P, f g r P)) := by
    simp_rw [Mean.through]
    rfl
  rw [hm,← Mean.const (Mean.law σ) (t ^ 2 * ∑ Q, A.leftCost Q σ * energy (u Q)),← Mean.add]
  apply Mean.mono
  intro g
  refine (mul_le_mul_of_nonneg_left (Mean.abs_le _ _) ht).trans ?_
  rw [← Mean.left,← bill_total u g,← Mean.left,
    ← Mean.const (Mean.law σ) (A.outer.E (fun r => ∑ P, f g r P)),← Mean.add]
  apply Mean.mono
  intro γ
  refine (mul_le_mul_of_nonneg_left (Mean.abs_le _ _) ht).trans ?_
  rw [← Mean.left,← Mean.left,← Mean.add]
  exact Mean.mono _ (hu g γ)

lemma bound_on_good (ha : A.Represents d l) (v u : Rows V i s)
    {t : ℝ} (ht : 0 < t)
    (hv : (∑ P, ∑ z, v P z ^ 2) ≤ 1) (hu : (∑ P, ∑ z, u P z ^ 2) ≤ 1)
    (hi : ∀ P, (∀ z, v P z = 0) ∨ (Mean.law σ).E (fun g => (l (onTuple i g P) - 1) ^ 2) ≤ t ^ 2)
    (hl : ∀ Q, (∀ z, u Q z = 0) ∨ A.leftCost Q σ ≤ 2)
    (hr : ∀ P, A.rightCost P (v P) σ ≤ t ^ 2 * energy (v P)) :
    |form i s (triple σ d) v u| ≤ 5 * t := by
  refine (inserted σ d v u l ht hu (residual_test σ v l hv hi)).trans ?_
  rw [← weighted_eq ha]
  have h₁ : (∑ Q, A.leftCost Q σ * energy (u Q)) ≤ 2 := by
    refine le_trans (b := 2 * ∑ Q, energy (u Q)) ?_ (mul_le_of_le_one_right (by norm_num) hu)
    rw [mul_sum]
    apply sum_le_sum
    intro Q _
    rcases hl Q with h|h
    · simp [energy, h]
    exact mul_le_mul_of_nonneg_right h (sum_nonneg fun _ _ => sq_nonneg _)
  have h₂ : (∑ P, A.rightCost P (v P) σ) ≤ t ^ 2 := by
    refine le_trans (b := t ^ 2 * ∑ P, energy (v P)) ?_ (mul_le_of_le_one_right (sq_nonneg _) hv)
    rw [mul_sum]
    exact sum_le_sum fun P _ => hr P
  apply (mul_le_mul_iff_right₀ ht).mp
  linarith only [A.weighted_bound σ v u t ht.le, h₂, mul_le_mul_of_nonneg_left h₁ (sq_nonneg t)]

lemma right_zero (P : Tuple V i) (v : Row V s) (hv : ∀ z, v z = 0) :
    A.rightCost P v σ = 0 := by
  simp [rightCost, energy, row, hv, Mean.const]

/-- The only input that involves harmonic vectors is the estimate for the second factor. -/
theorem weighted_step (ha : A.Represents d l)
    {t δ : ℝ} (ht : 0 < t) (hi : i ≤ Fintype.card V)
    (hp : PrefixBound i (triple σ d) δ)
    (I O : Finset (Tuple V i))
    (hi' : (I.card : ℝ) ≤ t ^ 2 * Fintype.card (Tuple V i))
    (ho' : (O.card : ℝ) ≤ t ^ 2 * Fintype.card (Tuple V i))
    (he : ∀ P ∉ I, (Mean.law σ).E (fun g => (l (onTuple i g P) - 1) ^ 2) ≤ t ^ 2)
    (hl : ∀ Q ∉ O, A.leftCost Q σ ≤ 2)
    (hr : ∀ P ∉ I, ∀ v : Row V s, harmonic prefixRow P v →
      A.rightCost P v σ ≤ t ^ 2 * energy v) :
    RowBound i s (triple σ d) (2 * δ + 7 * t) := by
  rw [show 2 * δ + 7 * t = 2 * δ + 2 * t + 5 * t by ring]
  refine restore hp hi ht.le I O hi' ho' ?_
  intro v u hh hv hu hvi huo
  apply bound_on_good ha v u ht hv hu
  · exact fun P => (em (P ∈ I)).imp (hvi P) (he P)
  · exact fun Q => (em (Q ∈ O)).imp (huo Q) (hl Q)
  · intro P
    by_cases h : P ∈ I
    · rw [right_zero _ _ (hvi P h)]
      exact mul_nonneg (sq_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _)
    exact hr _ h _ (hh P)

end Record
end
end PolyDiam.ManyStep

end

-- PolyManyPairs
section

/-! # Squaring inside the fibre leaves a fixed-set test on the intersection -/
namespace PolyDiam.ManyStep
open Equiv Finset Real LowDegree PrefixMixing Law MatrixTransfer
noncomputable section

variable {V X R : Type} [Fintype V] [Fintype X] [Fintype R] [DecidableEq V] {i s : ℕ}

/-- The rho given by `(H.card.descFactorial i : ℝ) / (Fintype.card V).descFactorial i`. -/
def rho (i : ℕ) (H : Finset V) : ℝ :=
  (H.card.descFactorial i : ℝ) / (Fintype.card V).descFactorial i

omit [DecidableEq V] in
lemma rho_nn (H : Finset V) : 0 ≤ rho i H := by
  unfold rho
  positivity

omit [DecidableEq V] in
lemma rho_le (H : Finset V) : rho i H ≤ 1 := by
  have he : (H.card.descFactorial i : ℝ) ≤ (Fintype.card V).descFactorial i := by
    norm_cast
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Nat.descFactorial_succ, Nat.descFactorial_succ]
      exact Nat.mul_le_mul (Nat.sub_le_sub_right (card_le_univ H) _) ih
  unfold rho
  exact div_le_one_of_le₀ he (by positivity)

omit [DecidableEq V] in
lemma rho_pos (H : Finset V) (h : i ≤ H.card) : 0 < rho i H :=
  div_pos (Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr h))
    (Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr (h.trans (card_le_univ H))))

/-- The gate given by `if ∀ j, P j ∈ H then 1 else 0`. -/
def gate (H : Finset V) (P : Tuple V i) : ℝ := if ∀ j, P j ∈ H then 1 else 0

omit [Fintype V] in
lemma gate_inter (B C : Finset V) (P : Tuple V i) :
    gate (B ∩ C) P = gate B P * gate C P := by
  simp only [gate, mem_inter, forall_and]
  split_ifs <;> simp_all

/-- The tile given by `gate H P / rho i H`. -/
def tile (H : Finset V) (P : Tuple V i) := gate H P / rho i H

/-- The packet data used by `ManyStep`, carrying `outer`, `inner`, `word`, `rep`, `U`. -/
structure Packet (V R X : Type) [Fintype R] [Fintype X] (i : ℕ) where
  /-- The outer component of `Packet`, of type `Mean R`. -/
  outer : Mean R
  /-- The inner component of `Packet`, of type `R → Mean X`. -/
  inner : R → Mean X
  /-- The word component of `Packet`, of type `R → X → Perm V`. -/
  word : R → X → Perm V
  /-- The representative component of `Packet`, of type `R → Perm V`. -/
  rep : R → Perm V
  /-- The `U` component of `Packet`, of type `R → Finset V`. -/
  U : R → Finset V
  /-- The `F` component of `Packet`, of type `R → X → Finset V`. -/
  F : R → X → Finset V
  rich : ∀ r x, i ≤ (F r x).card
  full : ∀ r, i ≤ (U r).card
  sub : ∀ r x, F r x ⊆ U r
  action : ∀ r x y, y ∈ F r x → word r x y = rep r y

/-- The test given by `(Mean.law σ).E fun g => gate H (onTuple i g P) * corr v v (g⁻¹ * w * g)`. -/
def test (σ : Prob V) (H : Finset V) (w : Perm V) (P : Tuple V i) (v : Row V s) :=
  (Mean.law σ).E fun g => gate H (onTuple i g P) * corr v v (g⁻¹ * w * g)

namespace Packet
variable (A : Packet V R X i)

/-- The data data in the packet construction. -/
def data : Record V R X i where
  outer := A.outer
  inner := A.inner
  word := A.word
  rep := A.rep
  pool r P := ∀ j, P j ∈ A.U r
  weight r x := tile (A.F r x)
  scale r := rho i (A.U r)
  pos r := rho_pos _ (A.full r)
  same r x P hh := by
    have h : ∀ j, P j ∈ A.F r x := by
      by_contra h
      exact hh (by simp [tile, gate, h])
    exact ⟨fun j => A.sub r x (h j), Function.Embedding.ext fun j => A.action r x _ (h j)⟩

/-- The overlap given by `A.F r x ∩ A.F r y`. -/
def overlap (r : R) (x y : X) : Finset V := A.F r x ∩ A.F r y

def quot (r : R) (x y : X) := (A.word r y)⁻¹ * A.word r x

omit [Fintype V] in
lemma fixes (r : R) (x y : X) (z : V) (hz : z ∈ A.overlap r x y) :
    A.quot r x y z = z := by
  obtain ⟨hx, hy⟩ := mem_inter.mp hz
  change (A.word r y).symm (A.word r x z) = z
  rw [A.action _ _ _ hx,← A.action _ _ _ hy, Equiv.symm_apply_apply]

/-- The factor given by `rho i (A.U r) / (rho i (A.F r x) * rho i (A.F r y))`. -/
def factor (r : R) (x y : X) :=
  rho i (A.U r) / (rho i (A.F r x) * rho i (A.F r y))

omit [DecidableEq V] in
lemma factor_nn (r : R) (x y : X) : 0 ≤ A.factor r x y :=
  div_nonneg (rho_nn _) (mul_nonneg (rho_nn _) (rho_nn _))

lemma bill_eq (r : R) (P : Tuple V i) : A.data.bill r P = tile (A.U r) P := by
  by_cases h : ∀ j, P j ∈ A.U r <;> simp [data, Record.bill, tile, gate, h]

/-- The same c,c' are used in both factors of the quadratic form. -/
def both (f : R → X → X → ℝ) :=
  A.outer.E fun r => (A.inner r).E fun x => (A.inner r).E fun y => f r x y

omit [Fintype V] [DecidableEq V] in
lemma both_mono {a b : R → X → X → ℝ} (h : ∀ r x y, a r x y ≤ b r x y) :
    A.both a ≤ A.both b :=
  A.outer.mono fun r => (A.inner r).mono fun x => (A.inner r).mono (h r x)

lemma inside (r : R) (g : Perm V) (P : Tuple V i) (v : Row V s) :
    A.data.scale r * energy (A.data.row r g P v) =
      (A.inner r).E fun x => (A.inner r).E fun y =>
        A.factor r x y * (gate (A.overlap r x y) (onTuple i g P) *
          corr v v (g⁻¹ * A.quot r x y * g)) := by
  change rho i (A.U r) * (∑ z, ((A.inner r).E fun x =>
    tile (A.F r x) (onTuple i g P) *
      v (postperm (Fin s) (A.word r x * g)⁻¹ z)) ^ 2) = _
  simp only [_root_.sq, Mean.prod]
  simp only [← Mean.through,← Mean.left]
  apply Mean.congr
  intro x
  apply Mean.congr
  intro y
  have he : g⁻¹ * A.quot r x y * g = (A.word r y * g)⁻¹ * (A.word r x * g) := by
    rw [quot, mul_inv_rev]
    simp only [mul_assoc]
  rw [he, corr_shift, overlap, gate_inter]
  simp only [mul_sum, factor, tile, div_eq_mul_inv, mul_inv]
  exact sum_congr rfl fun z _ => by ring

theorem right_eq (P : Tuple V i) (v : Row V s) (σ : Prob V) :
    A.data.rightCost P v σ = A.both fun r x y =>
      A.factor r x y * test σ (A.overlap r x y) (A.quot r x y) P v := by
  change (Mean.law σ).E (fun g => A.outer.E (fun r =>
    A.data.scale r * energy (A.data.row r g P v))) = _
  simp_rw [inside]
  rw [Mean.swap]
  apply Mean.congr
  intro r
  rw [Mean.swap]
  apply Mean.congr
  intro x
  rw [Mean.swap]
  simp only [Mean.left, test]

end Packet
end
end PolyDiam.ManyStep

end

-- PolyManyEntries
section

/-! # Replacing the relabelling in the second factor by the uniform law

An entry on two suffix lists tests at most 2s labels in addition to
the prefix membership test. Invalid suffixes are discarded at the start.
-/
namespace PolyDiam.ManyStep
open Equiv Finset Real LowDegree PrefixMixing Law MatrixTransfer
noncomputable section

variable {V X R : Type} [Fintype V] [Fintype X] [Fintype R] [DecidableEq V] {i s : ℕ}

/-- The cell data in the many step construction. -/
def cell (σ : Prob V) (H : Finset V) (w : Perm V) (P : Tuple V i)
    (z u : Fin s → V) : ℝ :=
  (Mean.law σ).E fun g =>
    if postperm (Fin s) w (postperm (Fin s) g z) = postperm (Fin s) g u
      then gate H (onTuple i g P) else 0

open scoped Classical in
/--
The valid cell given by `if valid (prefixRow P) z ∧ valid (prefixRow P) u then cell σ H w P z
u else 0`.
-/
def validCell (σ : Prob V) (H : Finset V) (w : Perm V) (P : Tuple V i)
    (z u : Fin s → V) : ℝ :=
  if valid (prefixRow P) z ∧ valid (prefixRow P) u then cell σ H w P z u else 0

lemma test_by_cells (σ : Prob V) (H : Finset V) (w : Perm V) (P : Tuple V i)
    (v : Row V s) (hv : harmonic prefixRow P v) :
    test σ H w P v = ∑ z, ∑ u, v z * v u * validCell σ H w P z u := by
  have h₁ (z u : Fin s → V) :
      v z * v u * validCell σ H w P z u = v z * v u * cell σ H w P z u := by
    by_cases hz : valid (prefixRow P) z
    · by_cases hu : valid (prefixRow P) u
      · simp [validCell, hz, hu]
      simp [hv.1 _ hu]
    simp [hv.1 _ hz]
  simp only [h₁, cell, test,← Mean.left,← Mean.through]
  apply Mean.congr
  intro g
  rw [corr, mul_sum]
  apply sum_congr rfl
  intro z _
  let f := postperm (Fin s) g
  let y := postperm (Fin s) (g⁻¹ * w * g) z
  have he (u : Fin s → V) :
      postperm (Fin s) w (postperm (Fin s) g z) = postperm (Fin s) g u ↔ y = u :=
    (f.symm_apply_eq).symm
  simp only [he, mul_ite, mul_zero, sum_ite_eq, mem_univ,↓reduceIte]
  exact mul_comm _ _

/-- The cell error given by `validCell σ H w P z u - validCell (Prob.unif V) H w P z u`. -/
def cellError (σ : Prob V) (H : Finset V) (w : Perm V) (P : Tuple V i)
    (z u : Fin s → V) : ℝ :=
  validCell σ H w P z u - validCell (Prob.unif V) H w P z u

/-- The uniform condition on smooth used in the many step argument. -/
def Smooth (σ : Prob V) (i s : ℕ) (ε : ℝ) : Prop :=
  ∀ H : Finset V, ∀ w : Perm V, ∀ z u : Fin s → V,
    (∑ P : Tuple V i, cellError σ H w P z u ^ 2) ≤ Fintype.card (Tuple V i) * ε ^ 2

omit [DecidableEq V] in
lemma entry_square (v : Row V s) (B : (Fin s → V) → (Fin s → V) → ℝ) :
    (∑ z, ∑ u, v z * v u * B z u) ^ 2 ≤
      energy v ^ 2 * ∑ z, ∑ u, B z u ^ 2 := by
  have h := sum_mul_sq_le_sq_mul_sq univ
    (fun p : (Fin s → V) × (Fin s → V) => v p.1 * v p.2)
    (fun p => B p.1 p.2)
  simp only [Fintype.sum_prod_type, mul_pow,← mul_sum,← sum_mul] at h
  rw [_root_.sq (energy v)]
  exact h

namespace Packet
variable (A : Packet V R X i) (σ : Prob V)

/--
The err cell given by `A.both fun r x y => A.factor r x y * cellError σ (A.overlap r x y)
(A.quot r x y) P z u`.
-/
def errCell (P : Tuple V i) (z u : Fin s → V) :=
  A.both fun r x y => A.factor r x y * cellError σ (A.overlap r x y) (A.quot r x y) P z u

/-- The sum over `z : Fin s → V` of `∑ u : Fin s → V, A.errCell σ P z u ^ 2`. -/
def cost (s : ℕ) (P : Tuple V i) :=
  ∑ z : Fin s → V, ∑ u : Fin s → V, A.errCell σ P z u ^ 2

lemma right_diff (P : Tuple V i) (v : Row V s) (hv : harmonic prefixRow P v) :
    A.data.rightCost P v σ - A.data.rightCost P v (Prob.unif V) =
      ∑ z, ∑ u, v z * v u * A.errCell σ P z u := by
  rw [right_eq, right_eq]
  simp only [both,← Mean.sub,← mul_sub, test_by_cells _ _ _ _ _ hv,← sum_sub_distrib]
  simp only [mul_sum, Mean.through]
  apply sum_congr rfl
  intro z _
  apply sum_congr rfl
  intro u _
  simp only [errCell, both,← Mean.left, cellError]
  apply Mean.congr
  intro r
  apply Mean.congr
  intro x
  apply Mean.congr
  intro y
  ring

lemma right_transfer (P : Tuple V i) (v : Row V s) (hv : harmonic prefixRow P v)
    {ε : ℝ} (he : 0 ≤ ε) (hc : A.cost σ s P ≤ ε ^ 2) :
    A.data.rightCost P v σ ≤ A.data.rightCost P v (Prob.unif V) + ε * energy v := by
  rw [add_comm,← sub_le_iff_le_add, right_diff A σ P v hv]
  have hn : 0 ≤ energy v := sum_nonneg fun _ _ => sq_nonneg _
  apply le_of_sq_le_sq _ (mul_nonneg he hn)
  rw [mul_comm, mul_pow]
  exact (entry_square v (A.errCell σ P)).trans (mul_le_mul_of_nonneg_left hc (sq_nonneg _))

omit [Fintype V] [DecidableEq V] in
lemma both_sq (f : R → X → X → ℝ) :
    A.both f ^ 2 ≤ A.both (fun r x y => f r x y ^ 2) :=
  (A.outer.squares _).trans (A.outer.mono fun r =>
    ((A.inner r).squares _).trans ((A.inner r).mono fun _ => (A.inner r).squares _))

lemma entry_total (z u : Fin s → V) {ε M : ℝ} (hs : Smooth σ i s ε)
    (ha : ∀ r x y, A.factor r x y ≤ M) :
    (∑ P, A.errCell σ P z u ^ 2) ≤ M ^ 2 * (Fintype.card (Tuple V i) * ε ^ 2) := by
  refine (sum_le_sum (s := univ) fun P _ => A.both_sq (fun r x y =>
    A.factor r x y * cellError σ (A.overlap r x y) (A.quot r x y) P z u)).trans ?_
  simp only [both,← Mean.through]
  apply Mean.bounded
  intro r
  apply Mean.bounded
  intro x
  apply Mean.bounded
  intro y
  simp only [mul_pow,← mul_sum]
  refine mul_le_mul (pow_le_pow_left₀ (A.factor_nn _ _ _) (ha _ _ _) 2) (hs _ _ z u)
    (sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)

theorem cost_total {ε M : ℝ} (hs : Smooth σ i s ε)
    (ha : ∀ r x y, A.factor r x y ≤ M) :
    (∑ P, A.cost σ s P) ≤
      Fintype.card (Tuple V i) * ((Fintype.card V : ℝ) ^ s * M * ε) ^ 2 := by
  unfold cost
  rw [sum_comm]
  let B := M ^ 2 * (Fintype.card (Tuple V i) * ε ^ 2)
  refine le_trans (b := ∑ _ : Fin s → V, ∑ _ : Fin s → V, B) ?_ ?_
  · refine sum_le_sum fun z _ => ?_
    rw [sum_comm]
    exact sum_le_sum fun u _ => A.entry_total σ z u hs ha
  simp only [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow,
    B]
  exact le_of_eq (by ring)

end Packet
end
end PolyDiam.ManyStep

end

end

-- PolyBlockIteration.lean
section

-- PolyManyTarget
section

/-! # Slow step with many fixed points, pages A3–A10 -/
namespace PolyDiam
open Real Equiv Diameter WordBall Sixteen Hexagon Hexagon.Induct Law LowDegree ManyStep
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {S : Finset (Perm V)}
variable {n R W U k : ℕ} {p : Prob V} {δ : ℝ}

/-- Block recurrence. The fresh suffix length is fixed throughout one step. -/
def BlocksAt (q : Prob V) (k J s : ℕ) (t : ℝ) : Prop :=
  ∀ j, k < j → j ≤ J → ∀ δ : ℝ, 0 ≤ δ →
    PrefixBound (j-s) q δ → RowBound (j-s) s q (2 * δ + 7 * t)

/-- The numerical many gain used in the poly diam estimate. -/
def ManyGain (S : Finset (Perm V)) (W k : ℕ) : Prop :=
  let n := Fintype.card V
  let L := log n
  ∃ r : ℝ, (10 : ℝ) ^ 20 ≤ r ∧ r ≤ 2 * L ^ ((1 : ℝ) / 12) ∧
    ∀ V' : ℕ, W ≤ V' → (V' : ℝ) ≤ r ^ 20 * W →
      ((ball S (V' + 11 * W)).card : ℝ) ≤
        ((ball S V').card : ℝ) * (n : ℝ) ^ (exponent S W / (4 * r ^ 8)) →
      ∃ σ d : Prob V, Precise σ k ∧ σ.Supported S W ∧ d.Supported S V' ∧
        BlocksAt (triple σ d) k ⌊r * k⌋₊ (k / 100)
          ((n : ℝ) ^ (-(1 / 10 ^ 8 : ℝ) * (r ^ 12)⁻¹ * k))

/-- The uniform condition on many slow used in the poly diam argument. -/
def ManySlow (n₀ : ℕ) : Prop :=
  ∀ {X : Type} [Fintype X] [DecidableEq X] (S : Finset (Perm X)) (U W k : ℕ),
    n₀ ≤ Fintype.card X → Start S U → U ≤ W → Many S W →
    mark (Fintype.card X) ≤ k → (k : ℝ) ≤ gate (Fintype.card X) →
    exponent S W ≤ gate (Fintype.card X) → ExactAt S W k →
    ((ball S (30 * W)).card : ℝ) ≤ ((ball S W).card : ℝ) ^ (1 + (1 : ℝ) / 10 ^ 26) →
    ¬Small S (30 * W) → ManyGain S W k

end
end PolyDiam

end

-- PolyBlocks
section

/-! # Iterating the row bound in blocks -/
namespace PolyDiam
open Real Equiv Diameter WordBall Sixteen Hexagon Hexagon.Induct Law LowDegree ManyStep
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {S : Finset (Perm V)}
variable {n R W U k : ℕ} {p : Prob V} {δ : ℝ}

variable {J s : ℕ} {t : ℝ}

theorem block_bound (hb : BlocksAt p k J s t) (ht : 0 ≤ t)
    (h₀ : ∀ i, i ≤ k → PrefixBound i p t) (hs : 1 ≤ s) (hs' : s ≤ k) (m : ℕ) :
    ∀ j, j ≤ J → j ≤ k + m * s → PrefixBound j p (9 ^ m * t) := by
  induction m with
  | zero =>
    intro j _ hj
    simpa only [pow_zero, one_mul] using h₀ j (by simpa using hj)
  | succ m ih =>
    intro j hj hu
    have hl : t ≤ 9 ^ m * t := le_mul_of_one_le_left ht (one_le_pow₀ (by norm_num))
    have hl' : 2 * (9 ^ m * t) + 7 * t ≤ 9 ^ (m + 1) * t := by rw [pow_succ]; linarith only [hl]
    have hm : t ≤ 9 ^ (m + 1) * t := le_mul_of_one_le_left ht (one_le_pow₀ (by norm_num))
    rcases le_or_gt j k with hjk|hjk
    · exact (h₀ _ hjk).weaken hm
    refine extend_general (by positivity) ((h₀ k le_rfl).weaken hm) ?_ hjk.le
    intro l hk hlj
    rw [Nat.succ_mul] at hu
    have hh := hb l hk (hlj.trans hj) _ (by positivity : 0 ≤ 9 ^ m * t)
      (ih (l-s) (by omega) (by omega))
    exact ⟨l-s, s, by omega, hs, fun v u hf hv hu' => (hh v u hf hv hu').trans hl'⟩

theorem block_end {d : Prob V} (h : Precise p k) (hb : BlocksAt (triple p d) k J s t)
    (ht : 0 ≤ t) (h₀ : (Fintype.card V : ℝ) ^ (-100 * (k : ℝ)) ≤ t)
    (hs : 1 ≤ s) (hs' : s ≤ k) {m : ℕ} (hm : J ≤ k + m * s) :
    PrefixBound J (triple p d) (9 ^ m * t) :=
  block_bound hb ht (fun _ hi => (precise_triple h hi d).weaken h₀) hs hs' m J le_rfl hm

end
end PolyDiam

end

-- PolyBlockSize
section

/-! # The error after all blocks -/
namespace PolyDiam
open Real Equiv Diameter WordBall Sixteen Hexagon Hexagon.Induct Law LowDegree ManyStep
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {S : Finset (Perm V)}
variable {n R W U k : ℕ} {p : Prob V} {δ : ℝ}

variable {r : ℝ}

/-- The repeats given by `⌈10 ^ 12 * r ^ 13⌉₊`. -/
def repeats (r : ℝ) := ⌈10 ^ 12 * r ^ 13⌉₊

lemma range_size (hL : 100000000 ≤ log n) (hr : (10 : ℝ) ^ 20 ≤ r)
    (hl : r ≤ 2 * (log n) ^ ((1 : ℝ) / 12)) :
    r ≤ 2 * log n ∧ r ^ 12 ≤ 4096 * log n := by
  have hp : 1 ≤ log n := by linarith only [hL]
  refine ⟨hl.trans (mul_le_mul_of_nonneg_left (rpow_le_self_of_one_le hp (by norm_num))
    (by norm_num)),?_⟩
  have h := pow_le_pow_left₀ (by linarith only [hr] : 0 ≤ r) hl 12
  rw [mul_pow, ← rpow_mul_natCast (zero_le_one.trans hp)] at h
  norm_num at h
  exact h

lemma final_degree (hL : 100000000 ≤ log n) (hn : 1 ≤ n)
    (hr : (10 : ℝ) ^ 20 ≤ r) (hl : r ≤ 2 * log n) (hk : 100000000 ≤ k)
    (hk' : (k : ℝ) ≤ gate n) :
    k ≤ ⌊r * k⌋₊ ∧ ⌊r * k⌋₊ ≤ n ∧ r / 2 * k ≤ (⌊r * k⌋₊:ℝ) ∧ ⌊r * k⌋₊ ≤ k + ⌈200 * r⌉₊ * (k / 100)
      := by
  have hp : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hk₀ : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
  have hr₀ : 1 ≤ r := by linarith only [hr]
  have hhigh : r * k ≤ (n : ℝ) := by
    have hl' : log (2 * log n) ≤ log n / 2 := by
      have he := log_le_sub_one_of_pos (show 0 < log n / 4 by linarith only [hL])
      rw [show 2 * log n = 8 * (log n / 4) by ring, log_mul (by norm_num) (by linarith only [hL])]
      linarith only [he, log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 8), hL]
    refine (mul_le_mul hl hk' (Nat.cast_nonneg _) (by linarith only [hL])).trans ?_
    rw [gate]
    apply (log_le_log_iff (mul_pos (by linarith only [hL]) (rpow_pos_of_pos hp _)) hp).mp
    rw [log_mul (by linarith only [hL]) (by positivity), log_rpow hp]
    linarith only [hl', hL]
  have hu : (⌊r * k⌋₊:ℝ) ≤ r * k := Nat.floor_le (by positivity)
  refine ⟨Nat.le_floor (le_mul_of_one_le_left (Nat.cast_nonneg _) hr₀),
    Nat.cast_le (α:=ℝ) |>.mp (hu.trans hhigh),?_,?_⟩
  · have hh : (2 : ℝ) ≤ r * k := by
      exact le_trans (by linarith only [hr]) (le_mul_of_one_le_right (zero_le_one.trans hr₀) hk₀)
    linarith only [hh, Nat.lt_floor_add_one (r * k)]
  · have hh : (k : ℝ) ≤ 200*↑(k / 100 : ℕ) := by
      exact_mod_cast (show k ≤ 200 * (k / 100) by omega)
    have hg : r * k ≤ ↑⌈200 * r⌉₊*↑(k / 100 : ℕ) := by
      linarith only [mul_le_mul_of_nonneg_left hh (zero_le_one.trans hr₀),
        mul_le_mul_of_nonneg_right (Nat.le_ceil (200 * r)) (Nat.cast_nonneg (α:=ℝ) (k / 100))]
    exact le_trans (Nat.cast_le (α:=ℝ) |>.mp (by push_cast; exact hu.trans hg) :
      ⌊r * k⌋₊ ≤ ⌈200 * r⌉₊ * (k / 100)) (Nat.le_add_left _ _)

lemma block_decay_charge (hL : 100000000 ≤ log n) (hk : log n ^ 4 ≤ k)
    (hr : (10 : ℝ) ^ 20 ≤ r) (hl : r ≤ 2 * log n) (hp : r ^ 12 ≤ 4096 * log n) :
    (⌈200 * r⌉₊:ℝ) * log 9 ≤ log n * ((1 / 10 ^ 9 : ℝ) * (r ^ 12)⁻¹ * k) := by
  have hr₁ : 0 < r := by linarith only [hr]
  have hm : (⌈200 * r⌉₊:ℝ) ≤ 401 * log n :=
    (Nat.ceil_lt_add_one (by positivity : 0 ≤ 200 * r)).le.trans (by linarith only [hl, hL])
  have hl' : 0 < log n := by linarith only [hL]
  have ha : 10 ^ 24 ≤ log n ^ 3 := by
    exact le_trans (by norm_num : (10 : ℝ) ^ 24 ≤ 100000000 ^ 3)
      (pow_le_pow_left₀ (by norm_num) hL 3)
  have hb : 10 ^ 24 * log n ≤ k := (mul_le_mul_of_nonneg_right ha hl'.le).trans
    (by rw [← pow_succ]; exact hk)
  have hc := mul_le_mul hm (log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 9))
    (log_nonneg (by norm_num)) (by positivity)
  have hh : (1 : ℝ) / 4096 ≤ log n * (r ^ 12)⁻¹ := by
    rw [← div_eq_mul_inv, div_le_div_iff₀ (by norm_num) (by positivity)]
    linarith only [hp]
  linarith only [mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg (α:=ℝ) k), hb, hc, hL]

end
end PolyDiam

end

-- PolyBlockPower
section

/-! # Powering the law to precision at the end of a block -/
namespace PolyDiam
open Real Equiv Diameter WordBall Sixteen Hexagon Hexagon.Induct Law LowDegree ManyStep
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {S : Finset (Perm V)}
variable {n R W U k : ℕ} {p : Prob V} {δ : ℝ}

variable {r : ℝ}

/-- The block error given by `(n : ℝ) ^ (-(1 / 10 ^ 9 : ℝ) * (r ^ 12)⁻¹ * k)`. -/
def blockError (n k : ℕ) (r : ℝ) : ℝ :=
  (n : ℝ) ^ (-(1 / 10 ^ 9 : ℝ) * (r ^ 12)⁻¹ * k)

lemma block_decay (hL : 100000000 ≤ log n) (hn : 1 ≤ n) (hk : log n ^ 4 ≤ k)
    (hr : (10 : ℝ) ^ 20 ≤ r) (hl : r ≤ 2 * log n) (hp : r ^ 12 ≤ 4096 * log n) :
    (n : ℝ) ^ (-100 * (k : ℝ)) ≤ (n : ℝ) ^ (-(1 / 10 ^ 8 : ℝ) * (r ^ 12)⁻¹ * k) ∧
    9 ^ ⌈200 * r⌉₊ * (n : ℝ) ^ (-(1 / 10 ^ 8 : ℝ) * (r ^ 12)⁻¹ * k) ≤ blockError n k r := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hnr := zero_lt_one.trans_le hn'
  have hr' : 1 ≤ r := by linarith only [hr]
  constructor
  · apply rpow_le_rpow_of_exponent_le hn'
    apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
    linarith only [inv_le_one_of_one_le₀ (one_le_pow₀ hr' (n:=12))]
  · have hb := block_decay_charge hL hk hr hl hp
    unfold blockError
    apply (log_le_log_iff (by positivity) (by positivity)).mp
    rw [log_mul (by positivity) (by positivity), log_pow, log_rpow hnr, log_rpow hnr]
    have ht : 0 ≤ log n * ((r ^ 12)⁻¹ * k) := by have := log_nonneg hn'; positivity
    linarith only [hb, ht]

lemma power_decay (hn : 1 ≤ n) (hr : (10 : ℝ) ^ 20 ≤ r) (k : ℕ) :
    (blockError n k r) ^ repeats r * (n : ℝ) ^ ⌊r * k⌋₊ ≤ (n : ℝ) ^ (-100 * (⌊r * k⌋₊:ℝ)) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hr' : 0 < r := by linarith only [hr]
  unfold blockError
  rw [← rpow_mul_natCast (zero_le_one.trans hn'),← rpow_natCast (n : ℝ) ⌊r * k⌋₊,←
    rpow_add (zero_lt_one.trans_le hn')]
  apply rpow_le_rpow_of_exponent_le hn'
  have he : 10 ^ 12 * r ^ 13 ≤ (repeats r : ℝ) := Nat.le_ceil _
  have hm := mul_le_mul_of_nonneg_right he (show 0 ≤ (r ^ 12)⁻¹ * k by positivity)
  rw [show 10 ^ 12 * r ^ 13 * ((r ^ 12)⁻¹ * k) = 10 ^ 12 * (r * k) by field_simp] at hm
  linarith only [hm, Nat.floor_le (by positivity : 0 ≤ r * k),
    mul_nonneg hr'.le (Nat.cast_nonneg (α:=ℝ) k)]

lemma block_radius (hr : (10 : ℝ) ^ 20 ≤ r) (hR : (R : ℝ) ≤ r ^ 20 * W) :
    repeats r * (W + R + W) ≤ ⌈r ^ 40⌉₊ * W := by
  have h1 : 1 ≤ r := by linarith only [hr]
  have h3 := one_le_pow₀ h1 (n:=13)
  have h4 : (repeats r : ℝ) ≤ r ^ 14 := calc
    _ ≤ 10 ^ 12 * r ^ 13 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    _ ≤ r ^ 13 * r := by linarith only [h3, mul_le_mul_of_nonneg_right hr (by positivity : 0 ≤
      r ^ 13)]
    _ = _ := (pow_succ r 13).symm
  have h5 : (W : ℝ) + R + W ≤ r ^ 21 * W := by
    have hh : (1 : ℝ) ≤ r ^ 20 := one_le_pow₀ h1
    have hg : r ^ 20 + 2 ≤ r ^ 21 := by
      rw [pow_succ]
      linarith only [hh, mul_le_mul_of_nonneg_right hr (by positivity : 0 ≤ r ^ 20)]
    linarith only [hR, mul_le_mul_of_nonneg_right hg (Nat.cast_nonneg (α:=ℝ) W)]
  have hu := mul_le_mul h4 h5 (by positivity) (by positivity)
  rw [← mul_assoc,← pow_add] at hu
  exact_mod_cast hu.trans (mul_le_mul_of_nonneg_right
    ((pow_le_pow_right₀ h1 (by decide : 14 + 21 ≤ 40)).trans (Nat.le_ceil _)) (Nat.cast_nonneg _))

end
end PolyDiam

end

-- PolyBlockLaw
section

/-! # Recovering precision in the large fixed set case -/
namespace PolyDiam
open Real Equiv Diameter WordBall Sixteen Hexagon Hexagon.Induct Law LowDegree ManyStep
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {S : Finset (Perm V)}
variable {n R W U k : ℕ} {p : Prob V} {δ : ℝ}

variable {r : ℝ} {σ d : Prob V}

theorem block_law (h : Frame S) (hr : (10 : ℝ) ^ 20 ≤ r)
    (hl : r ≤ 2 * (log (Fintype.card V)) ^ ((1 : ℝ) / 12))
    (hk : mark (Fintype.card V) ≤ k) (hk' : (k : ℝ) ≤ gate (Fintype.card V))
    (hR : (R : ℝ) ≤ r ^ 20 * W)
    (hσ : Precise σ k) (hσw : σ.Supported S W) (hd : d.Supported S R)
    (hb : BlocksAt (triple σ d) k ⌊r * k⌋₊ (k / 100)
          ((Fintype.card V : ℝ) ^ (-(1 / 10 ^ 8 : ℝ) * (r ^ 12)⁻¹ * k))) :
    ExactAt S (⌈r ^ 40⌉₊ * W) ⌊r * k⌋₊ := by
  let n := Fintype.card V
  have hL := h.large
  have hn : 1 ≤ n := le_trans (by decide) h.nine_le
  have hN := (mark_large h).trans hk
  have h₀ : log n ^ 4 ≤ k := (Nat.le_ceil _).trans (Nat.cast_le.mpr hk)
  obtain ⟨h₁, h₂⟩ := range_size hL hr hl
  obtain ⟨_, hj, _, hm⟩ := final_degree hL hn hr h₁ hN hk'
  obtain ⟨ht, hb'⟩ := block_decay hL hn h₀ hr h₁ h₂
  have hlaw := (block_end hσ hb (by positivity) ht (by omega) (by omega) hm).weaken hb'
  have htr : (triple σ d).Supported S (W + R + W) := (hσw.thenP hd).thenP hσw
  have hd0 : 0 ≤ blockError n k r := by unfold blockError; positivity
  have hr' : 0 < r := by linarith only [hr]
  have hrp : 1 ≤ repeats r := Nat.ceil_pos.mpr (by positivity)
  exact (hlaw.power hd0 htr hj _ hrp (power_decay hn hr k)).mono (block_radius hr hR)

end
end PolyDiam

end

-- PolyA11
section

/-! # Charging a variable radius in the large fixed set case -/
namespace PolyDiam
open Real Equiv Diameter WordBall Sixteen Hexagon Hexagon.Induct Law LowDegree
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {S : Finset (Perm V)}
variable {n R W U k : ℕ} {p : Prob V} {δ : ℝ}

variable {r ρ : ℝ}

lemma rise_price (hp : 0 < ρ) (hr : (10 : ℝ) ^ 20 ≤ r) :
    1 ≤ ⌈r ^ 40⌉₊ ∧ fee ρ ≤ log (r / 2) ∧ log ⌈r ^ 40⌉₊ ≤ price ρ 1 * log (r / 2) := by
  have h1 : 1 ≤ r := by linarith only [hr]
  have h₂ : fee ρ ≤ log (r / 2) := (min_le_right _ _).trans
    (log_le_log (by norm_num) (by linarith only [hr]))
  have hrp : 0 < r := zero_lt_one.trans_le h1
  have hh := log_le_log (by norm_num : (0 : ℝ) < 4) (by linarith only [hr] : 4 ≤ r)
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow, Nat.cast_ofNat] at hh
  have hm : 1 ≤ ⌈r ^ 40⌉₊ := Nat.ceil_pos.mpr (by positivity)
  have hu : (⌈r ^ 40⌉₊:ℝ) ≤ 2 * r ^ 40 := (Nat.ceil_lt_add_one (by positivity : 0 ≤
    r ^ 40)).le.trans
    (by linarith only [one_le_pow₀ h1 (n:=40)])
  have ha := log_le_log (Nat.cast_pos.mpr hm) hu
  rw [log_mul (by norm_num) (by positivity), log_pow] at ha
  push_cast at ha
  refine ⟨hm, h₂, le_trans ?_ (mul_le_mul_of_nonneg_right (price_bound hp le_rfl).1
    ((fee_pos hp).le.trans h₂))⟩
  rw [log_div hrp.ne' (by norm_num)]
  linarith only [hh, ha, log_nonneg h1]

theorem many_advance (h : Start S U) (hu : U ≤ R) (hw : Phase S R W k)
    (ht : exponent S W < stop (Fintype.card V)) (hp : 0 < ρ) (hg : ManyGain S W k) :
    Advance S R W k (fee ρ) (price ρ 1) := by
  obtain ⟨r, hr, hl, hg⟩ := hg
  obtain ⟨hm, hfee, hcost⟩ := rise_price hp hr
  have hf := h.frame
  have ha := (zero_le_one.trans (h.mass (hu.trans hw.reach)))
  have hr' : 0 < r := by linarith only [hr]
  have hq := price_nn hp (le_rfl : 1 ≤ (1 : ℕ))
  rcases select_radius hf ha hr with hfast|⟨V', hV, hV', he⟩
  · apply advance_mass h hu hw hm hq hcost hfee
    rw [exp_log (by positivity)]
    exact (mul_le_mul_of_nonneg_right (by linarith only [hr] : r / 2 ≤ r) ha).trans hfast
  obtain ⟨σ, d, hσ, hσw, hd, hb⟩ := hg V' hV hV' he
  have hk := (slow_small h hu hw ht).1
  have hx := block_law hf hr hl hw.lower hk hV' hσ hσw hd hb
  have hn := le_trans (by decide : 1 ≤ 9) hf.nine_le
  obtain ⟨hj, hjn, hj', _⟩ := final_degree hf.large hn hr (range_size hf.large hr hl).1
    (hw.k_large hf) hk
  exact advance_law h hu hw hm hq hcost hfee hj hjn hx (by rwa [exp_log (by positivity)])

theorem many_finish {n₀ : ℕ} (hs : ManySlow n₀) :
    ∃ C : ℝ, ManyFinish C n₀ := by
  let ρ := (1 : ℝ) / 10 ^ 26
  have hp : 0 < ρ := by unfold ρ; positivity
  let D := (1 : ℝ) + 400
  refine ⟨((0 : ℕ) : ℝ) + 2 + (2 * price ρ 1 + max D exitCost),?_⟩
  intro X _ _ S U R hn h hur hmany
  obtain ⟨hu, hlog, he⟩ := prepare_phase h hur 0
  have hr := h.pos.trans hur
  apply Covers.mono _ (radius_cost h.frame hr (hr.trans hu) hlog le_rfl)
  apply iteration h (hur.trans hu) he (fee_pos hp) (price_nn hp le_rfl)
  intro W k hw ht
  have hW := hu.trans hw.reach
  have hW' := hr.trans hW
  by_cases hg : ((ball S (30 * W)).card : ℝ) ≤ ((ball S W).card : ℝ) ^ (1 + ρ)
  · by_cases small : Small S (30 * W)
    · exact Or.inl ((rad_small h.frame (by omega) small).mono (factor_thirty h.frame hW'))
    obtain ⟨hk, ht'⟩ := slow_small h (hur.trans hu) hw ht
    obtain ⟨g, hg', he', hf⟩ := hmany
    exact Or.inr (many_advance h (hur.trans hu) hw ht hp (hs S U W k hn h (hur.trans hW)
      ⟨g, ball_mono hW hg', he', hf⟩ hw.lower hk ht' hw.law hg small))
  exact Or.inr (fast h (hur.trans hu) hw hp le_rfl (le_of_not_ge hg))

end
end PolyDiam

end

end

end BabaiDiameter

namespace BabaiDiameter

-- PolyManyExclusions
section

/-! # Charging the exceptional rows to mean-square estimates -/
namespace PolyDiam.ManyStep
open Equiv Finset Real LowDegree PrefixMixing Law MatrixTransfer
noncomputable section

variable {V X R : Type} [Fintype V] [Fintype X] [Fintype R] [DecidableEq V] {i s : ℕ}
  {σ d : Prob V} {t δ ε : ℝ}

/-- The uniform condition on flat used in the many step argument. -/
def Flat (σ : Prob V) (i : ℕ) (ε : ℝ) : Prop :=
  ∀ H : Finset V,
    (∑ P : Tuple V i, ((Mean.law σ).E (fun g => gate H (onTuple i g⁻¹ P)) - rho i H) ^ 2) ≤
      Fintype.card (Tuple V i) * ε ^ 2

/-- The retest given by `(Mean.law σ).E (fun g => tile H (onTuple i g⁻¹ P))`. -/
def retest (σ : Prob V) (H : Finset V) (P : Tuple V i) :=
  (Mean.law σ).E (fun g => tile H (onTuple i g⁻¹ P))

/-- The near given by `(∑ P, (l P-1) ^ 2) ≤ Fintype.card (Tuple V i) * (t ^ 6 / 8)`. -/
def Near (i : ℕ) (l : Tuple V i → ℝ) (t : ℝ) :=
  (∑ P, (l P-1) ^ 2) ≤ Fintype.card (Tuple V i) * (t ^ 6 / 8)

omit [DecidableEq V] in
theorem near_avg (p : Mean X) (f : X → Tuple V i → ℝ)
    (h : ∀ x, Near i (f x) t) : Near i (fun P => p.E (fun x => f x P)) t := by
  unfold Near
  refine le_trans (b := ∑ P, p.E (fun x => (f x P-1) ^ 2)) ?_ ?_
  · refine sum_le_sum fun P _ => ?_
    have hp := p.squares (fun x => f x P-1)
    rw [Mean.sub, Mean.const] at hp
    exact hp
  rw [← Mean.through]
  exact p.bounded h

lemma flat_near (h : Flat σ i ε) (H : Finset V)
    (hp : 0 < rho i H) (he : ε ^ 2 ≤ rho i H ^ 2 * (t ^ 6 / 8)) :
    Near i (retest σ H) t := by
  have h₁ (P : Tuple V i) :
      (retest σ H P - 1) ^ 2 =
      ((Mean.law σ).E (fun g => gate H (onTuple i g⁻¹ P)) - rho i H) ^ 2 / rho i H ^ 2 := by
    simp only [retest, tile, div_eq_mul_inv, Mean.right]
    rw [← inv_pow,← mul_pow, sub_mul, mul_inv_cancel₀ hp.ne']
  unfold Near
  simp_rw [h₁]
  rw [← sum_div]
  apply (div_le_iff₀ (sq_pos_of_pos hp)).mpr
  exact (h H).trans ((mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _)).trans_eq (by ring))

lemma select_small {Y : Type} [Fintype Y] (f : Y → ℝ)
    (hf : ∀ y, 0 ≤ f y) (ht : 0 < t)
    (hh : (∑ y, f y) ≤ Fintype.card Y * (t ^ 6 / 4)) :
    ∃ B : Finset Y, (B.card : ℝ) ≤ t ^ 2 * Fintype.card Y ∧ ∀ y ∉ B, f y ≤ t ^ 4 / 4 := by
  let B := univ.filter (fun y => t ^ 4 / 4 < f y)
  refine ⟨B,?_, fun y hy => le_of_not_gt fun h => hy (mem_filter.mpr ⟨mem_univ _, h⟩)⟩
  apply (mul_le_mul_iff_left₀ (by positivity : 0 < t ^ 4 / 4)).mp
  calc
    _ = ∑ _y ∈ B, t ^ 4 / 4 := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ y ∈ B, f y := sum_le_sum fun y hy => (mem_filter.mp hy).2.le
    _ ≤ ∑ y, f y := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => hf i)
    _ ≤ _ := hh.trans_eq (by ring)

omit [DecidableEq V] in
lemma near_small {l : Tuple V i → ℝ} (h : Near i l t) (ht : 0 < t) (ht' : t ≤ 1) :
    ∃ O : Finset (Tuple V i), (O.card : ℝ) ≤ t ^ 2 * Fintype.card (Tuple V i) ∧
      ∀ Q ∉ O, l Q ≤ 2 := by
  obtain ⟨O, ho, hb⟩ := select_small (fun P => (l P - 1) ^ 2)
    (fun P => sq_nonneg _) ht (h.trans (mul_le_mul_of_nonneg_left
    (by linarith only [show 0 ≤ t ^ 6 by positivity]) (Nat.cast_nonneg _)))
  refine ⟨O, ho, fun Q hQ => ?_⟩
  have hu : t ^ 4 ≤ 1 := pow_le_one₀ ht.le ht'
  have h₁ := le_of_sq_le_sq (show (l Q-1) ^ 2 ≤ (1 : ℝ) ^ 2 by
    linarith only [hb Q hQ, hu]) zero_le_one
  linarith only [h₁]

namespace Packet
variable (A : Packet V R X i)

lemma left_retest (Q : Tuple V i) :
    A.data.leftCost Q σ = A.outer.E fun r => retest σ ((A.U r).image (A.rep r)) Q := by
  change (Mean.law σ).E (fun γ => A.outer.E (fun r =>
    A.data.bill r (onTuple i (A.rep r)⁻¹ (onTuple i γ⁻¹ Q)))) = _
  rw [Mean.swap]
  refine A.outer.congr fun r => (Mean.law σ).congr fun g => ?_
  rw [A.bill_eq]
  have he (B : Tuple V i) :
      gate (A.U r) (onTuple i (A.rep r)⁻¹ B) = gate ((A.U r).image (A.rep r)) B := by
    have hx (j : Fin i) : (onTuple i (A.rep r)⁻¹ B) j ∈ A.U r ↔
        B j ∈ (A.U r).image (A.rep r) := by
      rw [Finset.mem_image]
      exact ⟨fun h => ⟨_, h, (A.rep r).apply_symm_apply (B j)⟩,
        fun ⟨x, h, hx⟩ => by change (A.rep r).symm (B j) ∈ A.U r; rw [← hx,
          Equiv.symm_apply_apply]; exact h⟩
    simp only [gate, hx]
  simp only [tile, rho, he, card_image_of_injective _ (A.rep r).injective]

lemma left_near (h : Flat σ i ε)
    (he : ∀ r, ε ^ 2 ≤ rho i (A.U r) ^ 2 * (t ^ 6 / 8)) :
    Near i (fun Q => A.data.leftCost Q σ) t := by
  simp_rw [left_retest]
  apply near_avg
  intro r
  apply flat_near h
  · apply rho_pos
    rw [card_image_of_injective _ (A.rep r).injective]
    exact A.full r
  · simp only [rho, card_image_of_injective _ (A.rep r).injective]
    exact he r

lemma input_small (σ : Prob V) {l : Tuple V i → ℝ} (h : Near i l t)
    (ht : 0 < t) (ht' : t ≤ 1)
    (hc : (∑ P, A.cost σ s P) ≤ Fintype.card (Tuple V i) * (t ^ 6 / 8)) :
    ∃ I : Finset (Tuple V i), (I.card : ℝ) ≤ t ^ 2 * Fintype.card (Tuple V i) ∧
      ∀ P ∉ I, (Mean.law σ).E (fun g => (l (onTuple i g P)-1) ^ 2) ≤ t ^ 2 ∧
        A.cost σ s P ≤ (t ^ 2 / 2) ^ 2 := by
  let f (P : Tuple V i) := (Mean.law σ).E (fun g => (l (onTuple i g P)-1) ^ 2)
  have h₁ : (∑ P, f P) = ∑ P, (l P-1) ^ 2 := by
    unfold f
    rw [← Mean.through]
    refine Eq.trans ?_ ((Mean.law σ).const _)
    exact Mean.congr _ fun g => Equiv.sum_comp (onTuple i g) (fun P => (l P-1) ^ 2)
  have hf (P) : 0 ≤ f P := Mean.nonneg _ fun g => sq_nonneg _
  have ha (P) : 0 ≤ A.cost σ s P := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  have h₂ : (∑ P, (f P + A.cost σ s P)) ≤ Fintype.card (Tuple V i) * (t ^ 6 / 4) := by
    rw [sum_add_distrib, h₁]
    exact (add_le_add h hc).trans_eq (by ring)
  obtain ⟨I, hi, hb⟩ := select_small _ (fun P => add_nonneg (hf P) (ha P)) ht h₂
  refine ⟨I, hi, fun P hp => ?_⟩
  change f P ≤ _ ∧ _
  have h₃ := hb P hp
  have h₄ : t ^ 4 ≤ t ^ 2 := pow_le_pow_of_le_one ht.le ht' (by decide)
  constructor
  · linarith only [h₃, h₄, ha P, sq_nonneg t]
  · linarith only [h₃, hf P]

theorem weighted (σ : Prob V) {l : Tuple V i → ℝ}
    (hi : i ≤ Fintype.card V) (ht : 0 < t) (ht' : t ≤ 1)
    (hd : A.data.Represents d l) (hp : PrefixBound i (triple σ d) δ)
    (hl : Near i l t) (hu : Near i (fun Q => A.data.leftCost Q σ) t)
    (hc : (∑ P, A.cost σ s P) ≤ Fintype.card (Tuple V i) * (t ^ 6 / 8))
    (hr : ∀ P, ∀ v : Row V s, harmonic prefixRow P v →
      A.data.rightCost P v (Prob.unif V) ≤ t ^ 2 / 2 * energy v) :
    RowBound i s (triple σ d) (2 * δ + 7 * t) := by
  obtain ⟨I, hI, hI'⟩ := A.input_small σ hl ht ht' hc
  obtain ⟨O, hO, hO'⟩ := near_small hu ht ht'
  refine Record.weighted_step hd ht hi hp I O hI hO (fun P hP => (hI' P hP).1) hO' ?_
  intro P hP v hv
  exact (A.right_transfer σ P v hv (by positivity) (hI' P hP).2).trans
    (by linarith only [hr P v hv])

end Packet
end
end PolyDiam.ManyStep

end

-- PolyManyFibre
section

/-! # Disintegrating the word law over a recorded permutation -/
namespace PolyDiam.ManyStep
open Equiv Finset Real LowDegree PrefixMixing Law MatrixTransfer
noncomputable section

/-- The fibre data used by `ManyStep`, carrying `prior`, `words`, `read`. -/
structure Fibre (X Z : Type) [Fintype X] [Fintype Z] where
  /-- The prior component of `Fibre`, of type `Mean X`. -/
  prior : Mean X
  /-- The words component of `Fibre`, of type `Mean Z`. -/
  words : Mean Z
  /-- The read component of `Fibre`, of type `X → Perm Z`. -/
  read : X → Perm Z

namespace Fibre

variable {X Z : Type} [Fintype X] [Fintype Z] (B : Fibre X Z)

/-- The mass given by `B.words.w (B.read x z)`. -/
def mass (z : Z) (x : X) := B.words.w (B.read x z)
/-- The marginal given by `B.prior.E (B.mass z)`. -/
def marginal (z : Z) := B.prior.E (B.mass z)

lemma mass_total (x : X) : ∑ z, B.mass z x = 1 :=
  (Equiv.sum_comp (B.read x) _).trans B.words.total

/-- The record data in the fibre construction. -/
def record : Mean Z where
  w := B.marginal
  nn z := B.prior.nonneg (fun _ => B.words.nn _)
  total := by simp only [marginal,← Mean.through, B.mass_total, Mean.const]

/-- The numerical cond used in the fibre estimate. -/
def cond (z : Z) : Mean X where
  w x := if B.marginal z = 0 then B.prior.w x else B.prior.w x * B.mass z x / B.marginal z
  nn x := by
    split
    · exact B.prior.nn x
    · exact div_nonneg (mul_nonneg (B.prior.nn _) (B.words.nn _)) (B.record.nn _)
  total := by
    by_cases h : B.marginal z = 0
    · simp only [h,↓reduceIte, B.prior.total]
    · simp only [h,↓reduceIte,← sum_div]
      exact div_self h

lemma joint (z : Z) (x : X) :
    B.marginal z * (B.cond z).w x = B.prior.w x * B.mass z x := by
  unfold cond
  dsimp only
  split
  next h =>
    rw [h, zero_mul]
    refine le_antisymm (mul_nonneg (B.prior.nn _) (B.words.nn _)) ?_
    exact (single_le_sum (f := fun x => B.prior.w x * B.mass z x)
      (fun i _ => mul_nonneg (B.prior.nn i) (B.words.nn _)) (mem_univ x)).trans_eq h
  next h => field_simp

lemma restore (f : X → Z → ℝ) :
    B.record.E (fun z => (B.cond z).E (fun x => f x (B.read x z))) =
      B.prior.E fun x => B.words.E (f x) := by
  change (∑ z, B.marginal z * (∑ x, (B.cond z).w x * f x (B.read x z))) = _
  simp only [mul_sum,← mul_assoc, B.joint]
  rw [sum_comm]
  exact sum_congr rfl fun x _ => by
    simp only [mass, mul_assoc,← mul_sum]
    exact congrArg (B.prior.w x * ·) (Equiv.sum_comp (B.read x) (fun z => B.words.w z * f x z))

/-- The chance given by `(B.cond z).E (fun x => (B.cond z).E (fun y => f x y))`. -/
def chance (f : X → X → ℝ) (z : Z) :=
  (B.cond z).E (fun x => (B.cond z).E (fun y => f x y))

lemma crosses (f : X → X → ℝ) (z : Z) :
    B.marginal z ^ 2 * B.chance f z =
      B.prior.E fun x => B.prior.E fun y => B.mass z x * B.mass z y * f x y := by
  simp only [chance, Mean.E, mul_sum]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  calc
    _ = B.marginal z * (B.cond z).w x * (B.marginal z * (B.cond z).w y) * f x y := by ring
    _ = _ := by rw [B.joint, B.joint]; ring

lemma chance_sq (f : X → X → ℝ) (h : ∀ x y, f x y ∈ Set.Icc (0 : ℝ) 1)
    {D : ℝ} (hd : ∀ z, B.words.w z ≤ D) :
    (∑ z, (B.marginal z * B.chance f z) ^ 2) ≤
      D * B.prior.E fun x => B.prior.E (f x) := by
  calc
    _ ≤ ∑ z, B.marginal z ^ 2 * B.chance f z := by
      refine sum_le_sum fun z _ => ?_
      rw [mul_pow]
      have h0 : 0 ≤ B.chance f z := (B.cond z).nonneg
        fun x => (B.cond z).nonneg fun y => (h x y).1
      have h1 : B.chance f z ≤ 1 := (B.cond z).bounded
        fun x => (B.cond z).bounded fun y => (h x y).2
      exact mul_le_mul_of_nonneg_left (by nlinarith only [h0, h1]) (sq_nonneg _)
    _ ≤ ∑ z, B.prior.E fun x => B.prior.E fun y => B.mass z x * (D * f x y) := by
      refine sum_le_sum fun z _ => ?_
      rw [B.crosses]
      refine B.prior.mono fun x => B.prior.mono fun y => ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hd _) (h x y).1)
        (B.words.nn _)
    _ = _ := by simp only [← Mean.through,← sum_mul, B.mass_total, one_mul, Mean.left]

theorem inflation (f : X → X → ℝ) (h : ∀ x y, f x y ∈ Set.Icc (0 : ℝ) 1)
    {D : ℝ} (hd : ∀ z, B.words.w z ≤ D) (S : Finset Z)
    (hs : ∀ z x, B.mass z x ≠ 0 → z ∈ S) :
    B.record.E (B.chance f) ^ 2 ≤
      (S.card : ℝ) * D * B.prior.E (fun x => B.prior.E (f x)) := by
  have hz : B.record.E (B.chance f) = ∑ z ∈ S, B.marginal z * B.chance f z := by
    symm
    refine sum_subset (subset_univ S) (fun z _ hS => ?_)
    have h0 (x : X) : B.mass z x = 0 := by_contra fun h' => hS (hs z x h')
    simp only [marginal, funext h0, Mean.const, zero_mul]
  rw [hz, mul_assoc]
  refine le_trans (sq_sum_le_card_mul_sum_sq (s := S) (f := fun z => B.marginal z * B.chance f z))
    (mul_le_mul_of_nonneg_left (le_trans ?_ (B.chance_sq f h hd)) (Nat.cast_nonneg _))
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _

end Fibre
end
end PolyDiam.ManyStep

end

-- PolyManyFamily
section

/-! # The recorded word z = d h c⁻¹ and two independent draws from its fibre -/
namespace PolyDiam.ManyStep
open Equiv Finset Real LowDegree PrefixMixing Law MatrixTransfer
noncomputable section

/-- The family data used by `ManyStep`, carrying `p`, `c`, `U`, `F`, `sub`. -/
structure Family (V X : Type) [Fintype X] where
  /-- The `p` component of `Family`, of type `Mean X`. -/
  p : Mean X
  /-- The `c` component of `Family`, of type `X → Perm V`. -/
  c : X → Perm V
  /-- The `U` component of `Family`, of type `Finset V`. -/
  U : Finset V
  /-- The `F` component of `Family`, of type `X → Finset V`. -/
  F : X → Finset V
  sub : ∀ x, F x ⊆ U
  fixes : ∀ x z, z ∈ F x → c x z = z

namespace Family
variable {V X : Type} [Fintype V] [Fintype X] [DecidableEq V]
  (A : Family V X) (σ d : Prob V) {i : ℕ}
  (hi : ∀ x, i ≤ (A.F x).card) (hu : i ≤ A.U.card)

/-- The fibre given by `A.p words := Mean.law d read x := Equiv.mulRight (A.c x * h⁻¹)`. -/
def fibre (h : Perm V) : Fibre X (Perm V) where
  prior := A.p
  words := Mean.law d
  read x := Equiv.mulRight (A.c x * h⁻¹)

/-- The numerical packet used in the family estimate. -/
def packet : Packet V (Perm V × Perm V) X i where
  outer := (Mean.law σ).pair fun h => (A.fibre d h).record
  inner r := (A.fibre d r.1).cond r.2
  word r x := r.2 * (A.c x * r.1⁻¹)
  rep r := r.2 * r.1⁻¹
  U r := A.U.image r.1
  F r x := (A.F x).image r.1
  rich r x := by rw [card_image_of_injective _ r.1.injective]; exact hi x
  full r := by rw [card_image_of_injective _ r.1.injective]; exact hu
  sub r x := Finset.image_subset_image (A.sub x)
  action r x y hy := by
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hy
    simp only [Perm.mul_apply, show r.1⁻¹ (r.1 v) = v from r.1.symm_apply_apply v, A.fixes x v hv]

omit [Fintype V] in
lemma gate_image (H : Finset V) (h : Perm V) (P : Tuple V i) :
    gate (H.image h) P = gate H (onTuple i h⁻¹ P) := by
  have he (j : Fin i) : P j ∈ H.image h ↔ (onTuple i h⁻¹ P) j ∈ H := by
    rw [mem_image]
    exact ⟨fun ⟨x, hx, e⟩ => by change h.symm (P j) ∈ H; rw [← e, symm_apply_apply]; exact hx,
      fun hy => ⟨_, hy, h.apply_symm_apply _⟩⟩
  simp only [gate, he]

lemma rho_image (H : Finset V) (h : Perm V) : rho i (H.image h) = rho i H := by
  simp only [rho, card_image_of_injective _ h.injective]

/-- The expectation given by `A.p.E fun x => retest σ (A.F x) S`. -/
def expectation (S : Tuple V i) := A.p.E fun x => retest σ (A.F x) S

theorem represents : (A.packet σ d hi hu).data.Represents d (A.expectation σ) := by
  intro P f
  simp only [Packet.data, packet, Mean.pair_E]
  have h (g : Perm V) :
      (A.fibre d g).record.E (fun z => ((A.fibre d g).cond z).E
        (fun x => tile ((A.F x).image g) P * f (z * (A.c x * g⁻¹)))) =
      A.p.E (fun x => (Mean.law d).E (fun w =>
        tile ((A.F x).image g) P * f w)) :=
    (A.fibre d g).restore (fun x w => tile ((A.F x).image g) P * f w)
  simp_rw [h, Mean.left, Mean.right]
  rw [Mean.swap]
  simp only [expectation, retest, tile, gate_image, rho_image]

theorem lifted (f : X → X → ℝ) (hf : ∀ x y, f x y ∈ Set.Icc (0 : ℝ) 1)
    {D : ℝ} (hd : ∀ z, d.w z ≤ D) (S : Finset (Perm V))
    (hs : ∀ h z x, σ.w h ≠ 0 → d.w (z * (A.c x * h⁻¹)) ≠ 0 → z ∈ S)
    {t : ℝ} (ht : 0 ≤ t)
    (h : (S.card : ℝ) * D * A.p.E (fun x => A.p.E (f x)) ≤ t ^ 2) :
    (A.packet σ d hi hu).both (fun _ => f) ≤ t := by
  simp only [Packet.both, packet, Mean.pair_E]
  rw [← (Mean.law σ).const t]
  refine (Mean.law σ).mono_on fun g hg => le_of_sq_le_sq ?_ ht
  exact ((A.fibre d g).inflation f hf hd S (fun z x => hs g z x hg)).trans h

end Family
end
end PolyDiam.ManyStep

end

-- PolyManyBad
section

/-! # The two exceptional pair events in A9 -/
namespace PolyDiam.ManyStep
open Equiv Finset Real LowDegree PrefixMixing Law MatrixTransfer
noncomputable section

variable {V X : Type} [Fintype V] [Fintype X] [DecidableEq V]
  {i s : ℕ}

/-- The uniform condition on sharp used in the many step argument. -/
def Sharp (V : Type) [Fintype V] [DecidableEq V] (i s : ℕ) (q u : ℝ) :=
  ∀ (H : Finset V) (w : Perm V), (∀ z ∈ H, w z = z) →
    ∀ (P : Tuple V i) (v : Row V s), harmonic prefixRow P v →
      test (Prob.unif V) H w P v ≤ rho i H * (if (fixed w : ℝ) ≤ q then u else 1) * energy v

lemma fixed_conj (g w : Perm V) : fixed (g * w * g⁻¹) = fixed w := by
  let H := univ.filter fun z => w z = z
  have he : univ.filter (fun z => (g * w * g⁻¹) z = z) = H.image g := by
    ext z
    obtain ⟨x, rfl⟩ := g.surjective z
    rw [mem_filter, mem_image]
    simp [H, g.injective.eq_iff]
  rw [fixed, he, card_image_of_injective _ g.injective]
  rfl

namespace Family
variable (A : Family V X) (σ d : Prob V)
  (hi : ∀ x, i ≤ (A.F x).card) (hu : i ≤ A.U.card)
  {u q C G D t m : ℝ}

/-- The coeff given by `rho i A.U / (rho i (A.F x) * rho i (A.F y)) * rho i (A.F x ∩ A.F y)`. -/
def coeff (i : ℕ) (x y : X) :=
  rho i A.U / (rho i (A.F x) * rho i (A.F y)) * rho i (A.F x ∩ A.F y)

/-- The agreement given by `fixed ((A.c y)⁻¹ * A.c x)`. -/
def agreement (x y : X) : ℝ := fixed ((A.c y)⁻¹ * A.c x)

/-- The fail given by `if A.agreement x y ≤ q ∧ A.coeff i x y ≤ G then (0 : ℝ) else 1`. -/
def fail (i : ℕ) (q G : ℝ) (x y : X) :=
  if A.agreement x y ≤ q ∧ A.coeff i x y ≤ G then (0 : ℝ) else 1

lemma fail_range (q G : ℝ) (x y : X) : A.fail i q G x y ∈ Set.Icc (0 : ℝ) 1 := by
  unfold fail
  split <;> simp

lemma factor_image (r : Perm V × Perm V) (x y : X) :
    (A.packet σ d hi hu).factor r x y =
      rho i A.U / (rho i (A.F x) * rho i (A.F y)) := by
  simp only [Packet.factor, packet, rho_image]

lemma coeff_image (r : Perm V × Perm V) (x y : X) :
    (A.packet σ d hi hu).factor r x y *
      rho i ((A.packet σ d hi hu).overlap r x y) = A.coeff i x y := by
  rw [A.factor_image, coeff]
  congr 1
  simp only [Packet.overlap, packet,← Finset.image_inter _ _ r.1.injective, rho_image]

lemma fixed_image (r : Perm V × Perm V) (x y : X) :
    (fixed ((A.packet σ d hi hu).quot r x y) : ℝ) = A.agreement x y := by
  have h : (A.packet σ d hi hu).quot r x y = r.1 * ((A.c y)⁻¹ * A.c x) * r.1⁻¹ := by
    simp only [Packet.quot, packet]
    group
  rw [h, fixed_conj, agreement]

end Family
end
end PolyDiam.ManyStep

end

-- PolyManyJump
section

/-! # A single bilinear estimate at j = i + s (A7–A10) -/
namespace PolyDiam.ManyStep
open Equiv Finset Real LowDegree PrefixMixing Law MatrixTransfer
noncomputable section

namespace Family
variable {V X : Type} [Fintype V] [Fintype X] [DecidableEq V]
  {i s : ℕ} (A : Family V X) (σ d : Prob V)
  (hi : ∀ x, i ≤ (A.F x).card) (hu : i ≤ A.U.card)
  {u q C G D t m ε M δ : ℝ}

theorem piece (hs : Sharp V i s q u) (hG : 0 ≤ G)
    (hU : 0 ≤ u) (hu' : u ≤ 1) (hc : ∀ x y, A.coeff i x y ≤ C)
    (P : Tuple V i) (v : Row V s) (hv : harmonic prefixRow P v)
    (r : Perm V × Perm V) (x y : X) :
    let B := A.packet σ d hi hu
    B.factor r x y * test (Prob.unif V) (B.overlap r x y) (B.quot r x y) P v ≤
      (G * u + C * A.fail i q G x y) * energy v := by
  let B := A.packet σ d hi hu
  refine (mul_le_mul_of_nonneg_left (hs _ _ (B.fixes r x y) P v hv) (B.factor_nn r x y)).trans ?_
  rw [← mul_assoc,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (sum_nonneg fun _ _ => sq_nonneg _)
  unfold B
  rw [A.coeff_image, A.fixed_image, fail]
  by_cases h : A.agreement x y ≤ q ∧ A.coeff i x y ≤ G
  · simp only [h, true_and,↓reduceIte, mul_zero, add_zero]
    exact mul_le_mul_of_nonneg_right h.2 hU
  · simp only [h,↓reduceIte, mul_one]
    refine le_add_of_nonneg_of_le (mul_nonneg hG hU) ?_
    have h₀ : 0 ≤ A.coeff i x y := mul_nonneg
      (div_nonneg (rho_nn _) (mul_nonneg (rho_nn _) (rho_nn _))) (rho_nn _)
    refine le_trans (mul_le_of_le_one_right h₀ ?_) (hc x y)
    split
    · exact hu'
    · exact le_rfl

include hi hu in
theorem jump
    (hs : Sharp V i s q u) (hG : 0 ≤ G) (hC : 0 ≤ C)
    (hU : 0 ≤ u) (hu' : u ≤ 1) (hc : ∀ x y, A.coeff i x y ≤ C)
    (hm : 0 ≤ m) (hd : ∀ z, d.w z ≤ D) (S : Finset (Perm V))
    (hz : ∀ h z x, σ.w h ≠ 0 → d.w (z * (A.c x * h⁻¹)) ≠ 0 → z ∈ S)
    (hf : (S.card : ℝ) * D * A.p.E (fun x => A.p.E (A.fail i q G x)) ≤ m ^ 2)
    (hg : G * u + C * m ≤ t ^ 2 / 2)
    (ht : 0 < t) (ht' : t ≤ 1)
    (hL : Flat σ i ε) (hR : Smooth σ i s ε)
    (hl : ∀ x, ε ^ 2 ≤ rho i (A.F x) ^ 2 * (t ^ 6 / 8))
    (hr : ε ^ 2 ≤ rho i A.U ^ 2 * (t ^ 6 / 8))
    (hM : ∀ x y, rho i A.U / (rho i (A.F x) * rho i (A.F y)) ≤ M)
    (he : ((Fintype.card V : ℝ) ^ s * M * ε) ^ 2 ≤ t ^ 6 / 8)
    (hp : PrefixBound i (triple σ d) δ) :
    RowBound i s (triple σ d) (2 * δ + 7 * t) := by
  let B := A.packet σ d hi hu
  refine B.weighted σ (hu.trans (card_le_univ _)) ht ht' (A.represents σ d hi hu) hp
    ?_ ?_ ?_ ?_
  · exact near_avg A.p (fun x => retest σ (A.F x))
      (fun x => flat_near hL _ (rho_pos _ (hi x)) (hl x))
  · apply B.left_near hL
    intro r
    simp only [B, packet, rho_image]
    exact hr
  · exact (B.cost_total σ hR (fun r x y => (A.factor_image σ d hi hu r x y).le.trans
      (hM x y))).trans (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _))
  intro P v hv
  rw [B.right_eq]
  refine (B.both_mono (A.piece σ d hi hu hs hG hU hu' hc P v hv)).trans ?_
  have hb := A.lifted σ d hi hu _ (A.fail_range q G) hd S hz hm hf
  simp only [Packet.both, Mean.right, Mean.add, Mean.left, Mean.const]
  exact mul_le_mul_of_nonneg_right
    ((add_le_add_right (mul_le_mul_of_nonneg_left hb hC) _).trans hg)
    (sum_nonneg fun _ _ => sq_nonneg _)

end Family
end
end PolyDiam.ManyStep

end

-- PolyManyExchange
section

/-! # Even moments by an exchangeable pair of uniform permutations -/
namespace PolyDiam.ManyStep
open Equiv Finset Real LowDegree PrefixMixing Law MatrixTransfer
noncomputable section

namespace Exchange

lemma sub_power {a b B : ℝ} (ha : |a| ≤ B) (hb : |b| ≤ B) (h : |a - b| ≤ 1)
    (r : ℕ) : |a ^ (r + 1)-b ^ (r + 1)| ≤ ((r : ℝ) + 1) * B ^ r := by
  have hB := (abs_nonneg a).trans ha
  induction r with
  | zero => simpa using h
  | succ r ih =>
    rw [show a ^ (r + 1 + 1)-b ^ (r + 1 + 1) = a * (a ^ (r + 1)-b ^ (r + 1)) + (a-b) * b ^ (r + 1)
      by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_pow]
    refine (add_le_add (mul_le_mul ha ih (abs_nonneg _) hB)
      (mul_le_mul h (pow_le_pow_left₀ (abs_nonneg _) hb _) (by positivity) zero_le_one)).trans ?_
    push_cast
    exact le_of_eq (by ring)

lemma swap_bound {a b : ℝ} (h : |a - b| ≤ 1) (r : ℕ) (he : Even r) :
    (a-b) * (a ^ (r + 1)-b ^ (r + 1)) ≤ ((r : ℝ) + 1) * (a ^ r + b ^ r) := by
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  refine le_trans (mul_le_of_le_one_left (abs_nonneg _) h) ?_
  refine (sub_power (le_max_left _ _) (le_max_right _ _) h r).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [← he.pow_abs a,← he.pow_abs b]
  rcases le_total |a| |b| with hab | hab
  · rw [max_eq_right hab]
    exact le_add_of_nonneg_left (by positivity)
  · rw [max_eq_left hab]
    exact le_add_of_nonneg_right (by positivity)

variable {V : Type} [Fintype V] [DecidableEq V]
  (Z : Perm V → ℝ)

/-- The delta given by `Z g - Z (g * Equiv.swap x y)`. -/
def delta (x y : V) (g : Perm V) := Z g - Z (g * Equiv.swap x y)

local notation "π₀" => Mean.law (Prob.unif V)

lemma shifted (x y : V) (f : Perm V → ℝ) :
    (π₀).E (fun g => f (g * Equiv.swap x y)) = (π₀).E f :=
  Fintype.sum_equiv (Equiv.mulRight (Equiv.swap x y)) _ _ fun _ => rfl

lemma paired (x y : V) (h : ∀ g, |delta Z x y g| ≤ 1) (r : ℕ) (he : Even r) :
    (π₀).E (fun g => delta Z x y g * Z g ^ (r + 1)) ≤
      ((r : ℝ) + 1) * (π₀).E (fun g => Z g ^ r) := by
  have hd (g : Perm V) : delta Z x y (g * Equiv.swap x y) = - delta Z x y g := by
    simp [delta, mul_assoc, Equiv.swap_mul_self]
  have h₁ := shifted x y (fun g => delta Z x y g * Z g ^ (r + 1))
  simp only [hd, neg_mul] at h₁
  have h₂ := (π₀).mono (fun g => swap_bound (h g) r he)
  change (π₀).E (fun g => delta Z x y g * (Z g ^ (r + 1) -
    Z (g * Equiv.swap x y) ^ (r + 1))) ≤ _ at h₂
  have h₃ := shifted x y (fun g => Z g ^ r)
  simp only [mul_add, mul_neg, sub_eq_add_neg, Mean.add, Mean.left, h₁, h₃] at h₂
  linarith only [h₂]

theorem moment (hn : 0 < (Fintype.card V : ℝ))
    (h : ∀ x y g, |delta Z x y g| ≤ 1)
    (hz : ∀ g, (∑ x, ∑ y, delta Z x y g) = 2 * Fintype.card V * Z g) (t : ℕ) :
    (π₀).E (fun g => Z g ^ (2 * t)) ≤ ((t : ℝ) * Fintype.card V) ^ t := by
  induction t with
  | zero => simp only [mul_zero, pow_zero, Mean.const, le_refl]
  | succ t ih =>
    have h₁ := sum_le_sum (s := univ) fun x _ =>
      sum_le_sum (s := univ) fun y _ => paired Z x y (h x y) (2 * t) (even_two_mul _)
    simp only [← Mean.through,← sum_mul, hz, sum_const, card_univ, nsmul_eq_mul] at h₁
    have eq (g : Perm V) : 2 * (Fintype.card V : ℝ) * Z g * Z g ^ (2 * t + 1) =
        2 * Fintype.card V * Z g ^ (2 * (t + 1)) := by ring
    simp only [eq, Mean.left] at h₁
    have h₂ : (π₀).E (fun g => Z g ^ (2 * t)) ≤ (((t + 1 : ℕ) : ℝ) * Fintype.card V) ^ t := by
      refine ih.trans (pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_right ?_ hn.le) _)
      exact_mod_cast Nat.le_succ t
    apply (mul_le_mul_iff_right₀ (show (0 : ℝ) < 2 * Fintype.card V by positivity)).mp
    refine h₁.trans ?_
    have h₃ := mul_le_mul_of_nonneg_left h₂
      (show 0 ≤ (Fintype.card V : ℝ) ^ 2 * ((2 * t : ℕ) + 1 : ℝ) by positivity)
    push_cast at h₃ ⊢
    rw [pow_succ]
    linarith only [h₃, show 0 ≤ (Fintype.card V : ℝ) ^ 2 * (((t : ℝ) + 1) * Fintype.card V) ^ t by
      positivity]

end Exchange
end
end PolyDiam.ManyStep

end

-- PolyManyCollision
section

/-! # Centred intersections and their moments -/
namespace PolyDiam.ManyStep
open Equiv Finset Real LowDegree PrefixMixing Law MatrixTransfer
noncomputable section

namespace Collision
open Exchange
variable {V : Type} [Fintype V] [DecidableEq V] (A H : Finset V)

/-- The hit given by `if x ∈ A then 1 else 0`. -/
def hit (A : Finset V) (x : V) : ℝ := if x ∈ A then 1 else 0
/-- The sector given by `H.image (g⁻¹ : Perm V)`. -/
def sector (g : Perm V) : Finset V := H.image (g⁻¹ : Perm V)
/-- The count given by `(A ∩ sector H g).card`. -/
def count (g : Perm V) : ℝ := (A ∩ sector H g).card
/-- The center given by `((A.card : ℝ) * H.card) / Fintype.card V`. -/
def center := ((A.card : ℝ) * H.card) / Fintype.card V
/-- The z given by `count A H g - center A H`. -/
def Z (g : Perm V) := count A H g - center A H

omit [Fintype V] in
theorem mem_sector (g : Perm V) (x : V) : x ∈ sector H g ↔ g x ∈ H := by
  rw [sector, mem_image]
  exact ⟨fun ⟨z, hz, e⟩ => by rw [← e]; simpa using hz,
    fun hx => ⟨_, hx, g.symm_apply_apply _⟩⟩

lemma sum_hit : (∑ x, hit A x) = A.card := by
  simp [hit]

lemma sum_count (g : Perm V) : (∑ x, hit A x * hit H (g x)) = count A H g := by
  have h : (fun x => hit A x * hit H (g x)) = hit (A ∩ sector H g) := by
    funext x
    simp only [hit, mem_inter, mem_sector]
    split_ifs <;> simp_all
  rw [h, sum_hit, count]

lemma Z_change (x y : V) (g : Perm V) :
    delta (Z A H) x y g = (hit A x-hit A y) * (hit H (g x)-hit H (g y)) := by
  have e (v : V) : hit A v * hit H (g v)-hit A v * hit H ((g * swap x y) v) =
      (if v = x then hit A x * (hit H (g x)-hit H (g y)) else 0) +
      (if v = y then hit A y * (hit H (g y)-hit H (g x)) else 0) := by
    by_cases hx : v = x
    · subst v
      by_cases hy : x = y
      · subst x; simp
      simp [hy, mul_sub]
    by_cases hy : v = y
    · subst v
      simp [hx, mul_sub]
    simp [swap_apply_of_ne_of_ne hx hy, hx, hy]
  simp only [delta, Z, sub_sub_sub_cancel_right,← sum_count,← sum_sub_distrib, e,
    sum_add_distrib, sum_ite_eq', mem_univ,↓reduceIte]
  ring

lemma Z_bound (x y : V) (g : Perm V) : |delta (Z A H) x y g| ≤ 1 := by
  rw [Z_change]
  simp only [hit]
  split_ifs <;> norm_num

lemma Z_drift (hn : 0 < (Fintype.card V : ℝ)) (g : Perm V) :
    (∑ x, ∑ y, delta (Z A H) x y g) = 2 * Fintype.card V * Z A H g := by
  have h (x y : V) : delta (Z A H) x y g =
      hit A x * hit H (g x) + hit A y * hit H (g y) -
      hit A x * hit H (g y) - hit A y * hit H (g x) := by rw [Z_change]; ring
  simp only [h, sum_sub_distrib, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul,
    ← mul_sum,← sum_mul, sum_count, Equiv.sum_comp g (hit H), sum_hit]
  rw [Z, center]
  field_simp
  ring

theorem moment (hn : 0 < (Fintype.card V : ℝ)) (t : ℕ) :
    (Mean.law (Prob.unif V)).E (fun g => Z A H g ^ (2 * t)) ≤ ((t : ℝ) * Fintype.card V) ^ t :=
  Exchange.moment _ hn (Z_bound A H) (Z_drift A H hn) t

end Collision
end
end PolyDiam.ManyStep

end

-- PolyManyCentered
section

/-! # Local tests times powers of a centred intersection -/
namespace PolyDiam.ManyStep
open Equiv Finset Real LowDegree PrefixMixing Law MatrixTransfer
noncomputable section

namespace Collision
open Four.Dist

variable {V : Type} [Fintype V] [DecidableEq V] (A H : Finset V)
  {σ : Prob V} {ε : ℝ} {k : ℕ}

/-- The u given by `center A H / Fintype.card V`. -/
def u := center A H / Fintype.card V
/-- The z given by `Z A H g / Fintype.card V`. -/
def z (g : Perm V) := Z A H g / Fintype.card V

omit [DecidableEq V] in
lemma u_unit (hn : 0 < (Fintype.card V : ℝ)) : u A H ∈ Set.Icc (0 : ℝ) 1 := by
  unfold u center
  constructor
  · positivity
  · apply div_le_one_of_le₀ _ (Nat.cast_nonneg _)
    rw [div_le_iff₀' hn]
    exact mul_le_mul (Nat.cast_le.mpr (card_le_univ A)) (Nat.cast_le.mpr (card_le_univ H))
      (Nat.cast_nonneg _) (Nat.cast_nonneg _)

lemma transfer_z (hp : σ.Err k ε) (hn : k ≤ Fintype.card V) (hn' : 0 < (Fintype.card V : ℝ))
    (r : ℕ) {S : Finset V} (hs : S.card + r ≤ k)
    (F : Perm V → ℝ) (hf : LocalOn S F) (hb : ∀ g, |F g| ≤ 1) :
    |(Mean.law σ).E (fun g => F g * z A H g ^ r) -
      (Mean.law (Prob.unif V)).E (fun g => F g * z A H g ^ r)| ≤ ε := by
  let f (x : V) (g : Perm V) := hit A x * hit H (g x) - u A H
  have h₁ (x : V) (g : Perm V) : |f x g| ≤ 1 := by
    have h₂ : hit A x * hit H (g x) ∈ Set.Icc (0 : ℝ) 1 := by
      unfold hit
      split_ifs <;> norm_num
    unfold f
    exact abs_sub_le_iff.mpr ⟨by linarith [(u_unit A H hn').1, h₂.2],
      by linarith [(u_unit A H hn').2, h₂.1]⟩
  have h₂ (x : V) : LocalOn (insert x S) (f x) := by
    intro g h hh
    unfold f
    rw [hh x (mem_insert_self _ _)]
  have h₃ (g : Perm V) : (∑ x, f x g) = Z A H g := by
    simp only [f, sum_sub_distrib, sum_count, sum_const, card_univ, nsmul_eq_mul, u, Z,
      mul_div_cancel₀ _ hn'.ne']
  have h := transfer hp hn univ f h₁ r hs h₂ F hf hb
  simp only [h₃, card_univ] at h
  simp only [z, div_pow]
  simp only [div_eq_mul_inv,← mul_assoc, Mean.right,← sub_mul, abs_mul, abs_inv,
    abs_of_pos (pow_pos hn' r)]
  exact (mul_le_mul_of_nonneg_right h (by positivity)).trans_eq
    (by field_simp)

lemma moment_z (hn : 0 < (Fintype.card V : ℝ)) (t : ℕ) :
    (Mean.law (Prob.unif V)).E (fun g => z A H g ^ (2 * t)) ≤
      ((t : ℝ) / Fintype.card V) ^ t := by
  simp only [z, div_pow]
  simp only [div_eq_mul_inv, Mean.right]
  refine (mul_le_mul_of_nonneg_right (moment A H hn t) (by positivity)).trans_eq ?_
  rw [pow_mul, pow_right_comm, mul_pow]
  field_simp

lemma total_z (hp : σ.Err k ε) (hn : k ≤ Fintype.card V) (hn' : 0 < (Fintype.card V : ℝ))
    (t : ℕ) (ht : 2 * t ≤ k) :
    (Mean.law σ).E (fun g => z A H g ^ (2 * t)) +
    (Mean.law (Prob.unif V)).E (fun g => z A H g ^ (2 * t)) ≤
      2 * ((t : ℝ) / Fintype.card V) ^ t + ε := by
  have h := transfer_z A H hp hn hn' (2 * t) (S := ∅) (by simpa using ht)
    (fun _ => 1) (fun _ _ _ => rfl) (by simp)
  simp only [one_mul] at h
  linarith only [(abs_le.mp h).1, (abs_le.mp h).2, moment_z A H hn' t]

end Collision
end
end PolyDiam.ManyStep

end

-- PolyManyFalling
section

/-! # Normalized sampling without replacement -/
namespace PolyDiam.ManyStep
open Equiv Finset Real LowDegree PrefixMixing Law MatrixTransfer
noncomputable section

/-- The falling given by `(m.descFactorial i : ℝ) / (n : ℝ) ^ i`. -/
def falling (n m i : ℕ) : ℝ := (m.descFactorial i : ℝ) / (n : ℝ) ^ i

namespace falling
variable {n m i : ℕ}

lemma nn : 0 ≤ falling n m i := by unfold falling; positivity

lemma le (hm : m ≤ n) : falling n m i ≤ 1 := by
  unfold falling
  refine div_le_one_of_le₀ ?_ (by positivity)
  norm_cast
  exact (Nat.descFactorial_le_pow m i).trans (Nat.pow_le_pow_left hm _)

lemma zero (n m : ℕ) : falling n m 0 = 1 := by simp [falling]

lemma succ (n m i : ℕ) :
    falling n m (i + 1) = ((m : ℝ) / n - (i : ℝ) / n) * falling n m i := by
  rcases le_total i m with h | h
  · rw [falling, falling, Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_sub h, pow_succ]
    simp only [div_eq_mul_inv, mul_inv]
    ring
  rcases h.eq_or_lt with h | h
  · subst i
    simp [falling]
  simp [falling, Nat.descFactorial_eq_zero_iff_lt.mpr h]

lemma lower (hn : 0 < (n : ℝ)) (i : ℕ) :
    1 - (i : ℝ) ^ 2 / n ≤ falling n n i := by
  induction i with
  | zero => simp [falling]
  | succ i ih =>
    rw [succ, div_self hn.ne']
    push_cast
    have h₁ := mul_le_mul_of_nonneg_left (le (i := i) (le_refl n))
      (show 0 ≤ (i : ℝ) / n by positivity)
    have h₂ : (i : ℝ) ^ 2 / n + (i : ℝ) / n ≤ ((i : ℝ) + 1) ^ 2 / n := by
      rw [← add_div]
      exact div_le_div_of_nonneg_right (by nlinarith [Nat.cast_nonneg (α := ℝ) i]) hn.le
    linarith only [h₁, h₂, ih]

lemma near (hn : 0 < (n : ℝ)) (hi : 4 * (i : ℝ) ^ 2 ≤ n) :
    3 / 4 ≤ falling n n i := by
  have h : (i : ℝ) ^ 2 / n ≤ 1 / 4 := (div_le_iff₀ hn).mpr (by linarith only [hi])
  linarith only [lower hn i, h]

end falling

variable {V : Type} [Fintype V] {i : ℕ}

lemma rho_falling (H : Finset V) (hn : 0 < (Fintype.card V : ℝ)) :
    rho i H = falling (Fintype.card V) H.card i /
      falling (Fintype.card V) (Fintype.card V) i := by
  rw [rho, falling, falling, div_div_div_cancel_right₀ (by positivity)]

end
end PolyDiam.ManyStep

end

-- PolyManyTaylor
section

/-! # Stopping the expansion after 2t centred factors -/
namespace PolyDiam.ManyStep
open Equiv Finset Real LowDegree PrefixMixing Law MatrixTransfer
noncomputable section

namespace Collision
open Four.Dist

variable {V : Type} [Fintype V] [DecidableEq V] (σ : Prob V)
  (A H : Finset V) (F : Perm V → ℝ) {ε : ℝ} {k t : ℕ}

local notation "n₀" => Fintype.card V
local notation "π₀" => Mean.law (Prob.unif V)

/-- The monomial given by `F g * z A H g ^ r * falling n₀ (A ∩ sector H g).card i`. -/
def monomial (i r : ℕ) (g : Perm V) :=
  F g * z A H g ^ r * falling n₀ (A ∩ sector H g).card i

/-- The loss given by `(Mean.law σ).E (monomial A H F i r) - (π₀).E (monomial A H F i r)`. -/
def loss (i r : ℕ) := (Mean.law σ).E (monomial A H F i r) - (π₀).E (monomial A H F i r)

lemma recurrence (i r : ℕ) :
    loss σ A H F (i + 1) r = (u A H-(i : ℝ) / n₀) * loss σ A H F i r + loss σ A H F i (r + 1) := by
  have he (g : Perm V) : monomial A H F (i + 1) r g =
      (u A H-(i : ℝ) / n₀) * monomial A H F i r g + monomial A H F i (r + 1) g := by
    have h : ((A ∩ sector H g).card : ℝ) / n₀ = u A H + z A H g := by
      rw [u, z, Z, count,← add_div, add_sub_cancel]
    simp only [monomial, falling.succ, h, pow_succ]
    ring
  simp only [loss, funext he, Mean.add, Mean.left]
  ring

lemma terminal (hp : σ.Err k ε) (hn : k ≤ n₀) (hn' : 0 < (n₀ : ℝ))
    (hb : ∀ g, |F g| ≤ 1) (ht : 2 * t ≤ k) (i : ℕ) :
    |loss σ A H F i (2 * t)| ≤ 2 * ((t : ℝ) / n₀) ^ t + ε := by
  have h₁ (g : Perm V) : |monomial A H F i (2 * t) g| ≤ z A H g ^ (2 * t) := by
    rw [monomial, abs_mul, abs_mul, abs_of_nonneg falling.nn]
    refine le_trans (mul_le_of_le_one_right (by positivity)
      (falling.le (card_le_univ _))) ?_
    exact (mul_le_of_le_one_left (abs_nonneg _) (hb g)).trans_eq
      (abs_of_nonneg ((even_two_mul t).pow_nonneg _))
  refine (abs_sub _ _).trans ?_
  exact (add_le_add
    (((Mean.law σ).abs_le _).trans ((Mean.law σ).mono h₁))
    (((π₀).abs_le _).trans ((π₀).mono h₁))).trans (total_z A H hp hn hn' t ht)

lemma taylor (hp : σ.Err k ε) (hn : k ≤ n₀) (hn' : 0 < (n₀ : ℝ))
    {S : Finset V} (hf : LocalOn S F) (hb : ∀ g, |F g| ≤ 1) (ht : S.card + 2 * t ≤ k)
    (i r : ℕ) (hi : i ≤ n₀) (hr : r ≤ 2 * t) :
    |loss σ A H F i r| ≤ ((i : ℝ) + 1) ^ (2 * t-r) * (2 * ((t : ℝ) / n₀) ^ t + ε) := by
  induction i generalizing r with
  | zero =>
    have h := transfer_z A H hp hn hn' r (by omega : S.card + r ≤ k) F hf hb
    unfold loss monomial
    simp only [falling.zero, mul_one, Nat.cast_zero, zero_add, one_pow, one_mul]
    refine h.trans (le_add_of_nonneg_left ?_)
    positivity
  | succ i ih =>
    rcases hr.eq_or_lt with h|h
    · subst r
      rw [Nat.sub_self, pow_zero, one_mul]
      exact terminal σ A H F hp hn hn' hb (by omega) _
    rw [recurrence]
    have h₀ : |u A H - (i : ℝ) / n₀| ≤ 1 := by
      have h₁ : (i : ℝ) / n₀ ≤ 1 := div_le_one_of_le₀
        (Nat.cast_le.mpr (by omega)) hn'.le
      have h₂ : 0 ≤ (i : ℝ) / n₀ := by positivity
      exact abs_sub_le_iff.mpr ⟨by linarith [(u_unit A H hn').2],
        by linarith [(u_unit A H hn').1]⟩
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    refine (add_le_add ((mul_le_of_le_one_left (abs_nonneg _) h₀).trans
      (ih r (by omega) hr)) (ih (r + 1) (by omega) h)).trans ?_
    rw [← add_mul, show 2 * t-r = 2 * t-(r + 1) + 1 by omega, pow_succ, pow_succ, Nat.cast_succ]
    have hB : 0 ≤ 2 * ((t : ℝ) / n₀) ^ t + ε := (abs_nonneg _).trans
      (terminal σ A H F hp hn hn' hb (by omega) i)
    apply mul_le_mul_of_nonneg_right _ hB
    rw [← mul_add_one]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (by linarith) _) (by positivity)

theorem tilted (hp : σ.Err k ε) (hn : k ≤ n₀) (hn' : 0 < (n₀ : ℝ))
    {S : Finset V} (hf : LocalOn S F) (hb : ∀ g, |F g| ≤ 1) (ht : S.card + 2 * t ≤ k)
    (i : ℕ) (hi : i ≤ n₀) (hi' : 4 * (i : ℝ) ^ 2 ≤ n₀) :
    |(Mean.law σ).E (fun g => F g * rho i (A ∩ sector H g)) -
      (π₀).E (fun g => F g * rho i (A ∩ sector H g))| ≤
      2 * (((i : ℝ) + 1) ^ (2 * t) * (2 * ((t : ℝ) / n₀) ^ t + ε)) := by
  have he : (falling n₀ n₀ i)⁻¹ ≤ 2 := by
    have h := falling.near hn' hi'
    rw [inv_le_iff_one_le_mul₀ (by linarith only [h])]
    linarith only [h]
  have h := taylor σ A H F hp hn hn' hf hb ht i 0 hi (by omega)
  unfold loss monomial at h
  simp only [pow_zero, mul_one, Nat.sub_zero] at h
  conv_lhs => simp only [rho_falling _ hn', div_eq_mul_inv,← mul_assoc, Mean.right,← sub_mul,
    abs_mul,
    abs_of_nonneg (inv_nonneg.mpr falling.nn)]
  rw [mul_comm]
  exact mul_le_mul he h (abs_nonneg _) (by norm_num)

end Collision
end
end PolyDiam.ManyStep

end

-- PolyManyGates
section

/-! # Counting prefixes lying inside a set -/
namespace PolyDiam.ManyStep
open Equiv Finset Real LowDegree PrefixMixing Law MatrixTransfer
noncomputable section

open Collision
variable {V : Type} [Fintype V] [DecidableEq V] {i : ℕ}

/-- The filtered set `univ.filter (fun P : Tuple V i => ∀ j, P j ∈ H)` used by `ManyStep`. -/
def inside (H : Finset V) (i : ℕ) := univ.filter (fun P : Tuple V i => ∀ j, P j ∈ H)

theorem card_inside (H : Finset V) (i : ℕ) : (inside H i).card = H.card.descFactorial i := by
  let f (P : Tuple (↥H) i) : Tuple V i := P.trans (Function.Embedding.subtype _)
  have hf : Function.Injective f := by
    intro P Q h
    exact Function.Embedding.ext fun j => Subtype.ext (congrArg (fun R : Tuple V i => R j) h)
  have he : inside H i = univ.image f := by
    ext P
    simp only [inside, mem_filter, mem_image, mem_univ, true_and]
    constructor
    · intro h
      exact ⟨⟨fun j => ⟨P j, h j⟩, fun _ _ hh => P.injective (congrArg Subtype.val hh)⟩, rfl⟩
    rintro ⟨Q, rfl⟩ j
    exact (Q j).property
  rw [he, card_image_of_injective _ hf, card_univ, WordBall.label_card, Fintype.card_coe]

theorem gate_sum (H : Finset V) (hi : i ≤ Fintype.card V) :
    (∑ P : Tuple V i, gate H P) = Fintype.card (Tuple V i) * rho i H := by
  have hp : (0 : ℝ) < (Fintype.card V).descFactorial i :=
    Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr hi)
  simp only [gate,← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  rw [← inside, card_inside, rho, WordBall.label_card, mul_div_cancel₀ _ hp.ne']

theorem unif_gate (H : Finset V) (P : Tuple V i) :
    (Mean.law (Prob.unif V)).E (fun g => gate H (onTuple i g P)) = rho i H := by
  have hi : i ≤ Fintype.card V := by simpa using Fintype.card_le_of_embedding P
  have hp : (0 : ℝ) < Fintype.card (Tuple V i) :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨P⟩)
  rw [Mean.expectation, Prob.E_unif P (gate H),← mul_sum, gate_sum H hi,
    inv_mul_cancel_left₀ hp.ne']

omit [Fintype V] in
theorem gate_sector (H : Finset V) (g : Perm V) (P : Tuple V i) :
    gate H (onTuple i g P) = gate (sector H g) P := by
  simp only [gate, mem_sector]
  rfl

omit [Fintype V] in
theorem gate_range (H : Finset V) (P : Tuple V i) : gate H P ∈ Set.Icc (0 : ℝ) 1 := by
  unfold gate
  split <;> simp

lemma reverse_E (σ : Prob V) (f : Perm V → ℝ) :
    (Mean.law σ.reverse).E f = (Mean.law σ).E (fun g => f g⁻¹) := by
  symm
  exact Fintype.sum_equiv (Equiv.inv _) _ _ fun g => by
    simp only [Mean.law, Prob.reverse, Equiv.inv_apply, inv_inv]

lemma reverse_err {σ : Prob V} {ε : ℝ} (h : Five.Close σ i ε) : σ.reverse.Err i ε := by
  apply Four.Dist.err_of_close
  intro P Q
  have he : σ.reverse.imageMass P Q = σ.imageMass Q P := by
    symm
    refine Fintype.sum_equiv (Equiv.inv _) _ _ fun g => ?_
    have hiff : onTuple i g⁻¹ P = Q ↔ onTuple i g Q = P :=
      ((onTuple i g).symm_apply_eq).trans eq_comm
    simp only [Equiv.inv_apply, Prob.reverse, inv_inv, hiff]
  rw [he]
  exact h Q P

end
end PolyDiam.ManyStep

end

-- PolyManyRms
section

/-! # Mean square over prefixes for a local test times a membership event

Pair the signed discrepancy with itself. With one permutation held
fixed the other is tested against a falling factorial of an intersection.
This avoids any conditioning and works for overlapping input labels.
-/
namespace PolyDiam.ManyStep
open Equiv Finset Real LowDegree PrefixMixing Law MatrixTransfer
noncomputable section

namespace Collision
open Four.Dist

variable {V : Type} [Fintype V] [DecidableEq V] (σ : Prob V)
  (H : Finset V) (F : Perm V → ℝ) {ε δ : ℝ} {i k t : ℕ}

/-- The column given by `(Mean.law σ).E (fun g => F g * gate H (onTuple i g P))`. -/
def column (P : Tuple V i) :=
  (Mean.law σ).E (fun g => F g * gate H (onTuple i g P))

/-- The difference given by `column σ H F P - column (Prob.unif V) H F P`. -/
def difference (P : Tuple V i) := column σ H F P - column (Prob.unif V) H F P

lemma column_sum (Y : Tuple V i → ℝ) :
    (∑ P, Y P * column σ H F P) = (Mean.law σ).E (fun g =>
      F g * ∑ P, Y P * gate H (onTuple i g P)) := by
  simp only [column,← Mean.left,← Mean.through, mul_sum]
  exact Mean.congr _ fun g => sum_congr rfl fun P _ => mul_left_comm _ _ _

lemma pair_sum (g : Perm V) (hi : i ≤ Fintype.card V) :
    (∑ P, gate H (onTuple i g P) * column σ H F P) =
      Fintype.card (Tuple V i) *
      (Mean.law σ).E (fun h => F h * rho i (sector H g ∩ sector H h)) := by
  rw [column_sum]
  simp only [gate_sector,← gate_inter, gate_sum _ hi,← Mean.left]
  exact Mean.congr _ fun h => mul_left_comm _ _ _

lemma square (hi : i ≤ Fintype.card V) (hb : ∀ g, |F g| ≤ 1)
    (hc : ∀ A, |(Mean.law σ).E (fun g => F g * rho i (A ∩ sector H g)) -
      (Mean.law (Prob.unif V)).E (fun g => F g * rho i (A ∩ sector H g))| ≤ δ) :
    (∑ P : Tuple V i, difference σ H F P ^ 2) ≤ Fintype.card (Tuple V i) * (2 * δ) := by
  let n := (Fintype.card (Tuple V i) : ℝ)
  let Y : Tuple V i → ℝ := difference σ H F
  let J (g : Perm V) := F g * ∑ P, Y P * gate H (onTuple i g P)
  have hJ (g : Perm V) : |J g| ≤ n * δ := by
    rw [show J g = F g * ∑ P, gate H (onTuple i g P) * Y P from by
      simp only [J]; congr 1; exact sum_congr rfl fun _ _ => mul_comm _ _, abs_mul]
    refine (mul_le_of_le_one_left (abs_nonneg _) (hb g)).trans ?_
    simp only [Y, difference, mul_sub, sum_sub_distrib]
    simp only [pair_sum _ H F g hi,← mul_sub, abs_mul,
      Nat.abs_cast]
    exact mul_le_mul_of_nonneg_left (hc _) (Nat.cast_nonneg _)
  have he : (∑ P, Y P ^ 2) = (Mean.law σ).E J - (Mean.law (Prob.unif V)).E J := by
    unfold J
    rw [← column_sum,← column_sum,← sum_sub_distrib]
    exact sum_congr rfl fun P _ => by rw [← mul_sub, _root_.sq]; rfl
  rw [he]
  have hl (p : Mean (Perm V)) : |p.E J| ≤ n * δ := (p.abs_le _).trans (p.bounded hJ)
  exact (le_abs_self _).trans ((abs_sub _ _).trans
    ((add_le_add (hl _) (hl _)).trans_eq (by unfold n; ring)))

theorem rms (hp : σ.Err k ε) (hn : k ≤ Fintype.card V) (hn' : 0 < (Fintype.card V : ℝ))
    {S : Finset V} (hf : LocalOn S F) (hb : ∀ g, |F g| ≤ 1) (ht : S.card + 2 * t ≤ k)
    (hi : i ≤ Fintype.card V) (hi' : 4 * (i : ℝ) ^ 2 ≤ Fintype.card V)
    (hδ : 4 * (((i : ℝ) + 1) ^ (2 * t) * (2 * ((t : ℝ) / Fintype.card V) ^ t + ε)) ≤ δ ^ 2) :
    (∑ P : Tuple V i, difference σ H F P ^ 2) ≤ Fintype.card (Tuple V i) * δ ^ 2 := by
  refine (square σ H F hi hb (fun A => tilted σ A H F hp hn hn' hf hb ht i hi hi')).trans ?_
  exact mul_le_mul_of_nonneg_left (by linarith only [hδ]) (Nat.cast_nonneg _)

end Collision
end
end PolyDiam.ManyStep

end

-- PolyManySmoothing
section

/-! # The smoothing estimate for forward entries and inverse membership -/
namespace PolyDiam.ManyStep
open Equiv Finset Real LowDegree PrefixMixing Law MatrixTransfer
noncomputable section

open Four.Dist Collision

variable {V : Type} [Fintype V] [DecidableEq V] {σ : Prob V}
  {ε δ : ℝ} {i k s t : ℕ}

theorem flat (hp : Five.Close σ k ε) (hn : k ≤ Fintype.card V)
    (hn' : 0 < (Fintype.card V : ℝ)) (ht : 2 * t ≤ k)
    (hi : i ≤ Fintype.card V) (hi' : 4 * (i : ℝ) ^ 2 ≤ Fintype.card V)
    (hδ : 4 * (((i : ℝ) + 1) ^ (2 * t) * (2 * ((t : ℝ) / Fintype.card V) ^ t + ε)) ≤ δ ^ 2) :
    Flat σ i δ := by
  intro H
  have h := rms σ.reverse H (fun _ => 1) (reverse_err hp) hn hn'
    (S := ∅) (fun _ _ _ => rfl) (by simp) (by simpa using ht) hi hi' hδ
  simpa only [difference, column, one_mul, reverse_E, unif_gate] using h

/--
The match turn given by `if postperm (Fin s) w (postperm (Fin s) g z) = postperm (Fin s) g u
then 1 else 0`.
-/
def matchTurn (w : Perm V) (z u : Fin s → V) (g : Perm V) : ℝ :=
  if postperm (Fin s) w (postperm (Fin s) g z) = postperm (Fin s) g u then 1 else 0

omit [Fintype V] in
lemma match_local (w : Perm V) (z u : Fin s → V) :
    LocalOn (univ.image z ∪ univ.image u) (matchTurn w z u) := by
  intro g h he
  have hz : postperm (Fin s) g z = postperm (Fin s) h z :=
    funext fun j => he _ (mem_union_left _ (mem_image_of_mem _ (mem_univ j)))
  have hu : postperm (Fin s) g u = postperm (Fin s) h u :=
    funext fun j => he _ (mem_union_right _ (mem_image_of_mem _ (mem_univ j)))
  rw [matchTurn, matchTurn, hz, hu]

lemma cell_col (p : Prob V) (H : Finset V) (w : Perm V) (P : Tuple V i)
    (z u : Fin s → V) : cell p H w P z u = column p H (matchTurn w z u) P := by
  simp only [cell, column, matchTurn, ite_mul, one_mul, zero_mul]

theorem smooth (hp : Five.Close σ k ε) (hn : k ≤ Fintype.card V)
    (hn' : 0 < (Fintype.card V : ℝ)) (ht : 2 * s + 2 * t ≤ k)
    (hi : i ≤ Fintype.card V) (hi' : 4 * (i : ℝ) ^ 2 ≤ Fintype.card V)
    (hδ : 4 * (((i : ℝ) + 1) ^ (2 * t) * (2 * ((t : ℝ) / Fintype.card V) ^ t + ε)) ≤ δ ^ 2) :
    Smooth σ i s δ := by
  intro H w z u
  have hs : (univ.image z ∪ univ.image u).card + 2 * t ≤ k := by
    refine le_trans (Nat.add_le_add_right
      ((card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)) _) ?_
    simpa only [card_univ, Fintype.card_fin, two_mul] using ht
  refine le_trans ?_ (rms σ H (matchTurn w z u) (err_of_close hp) hn hn'
    (match_local w z u) (fun _ => by unfold matchTurn; split <;> simp) hs hi hi' hδ)
  refine sum_le_sum fun P _ => ?_
  by_cases hy : valid (prefixRow P) z ∧ valid (prefixRow P) u
  · simp only [cellError, validCell, hy, true_and,↓reduceIte, difference, cell_col, le_refl]
  simp only [cellError, validCell, hy,↓reduceIte, sub_self, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true,
    zero_pow]
  exact sq_nonneg _

end
end PolyDiam.ManyStep

end

-- PolyManyAccuracy
section

/-! # Absolute root mean square error n^(-k/5) -/
namespace PolyDiam.ManyStep
open Equiv Finset Real LowDegree PrefixMixing Law MatrixTransfer
noncomputable section

lemma accuracy {n : ℝ} {i t k : ℕ} (hn : 12 ≤ n)
    (hk : 100 ≤ k) (hi : (i : ℝ) + 1 ≤ n ^ ((1 : ℝ) / 100))
    (ht : (t : ℝ) ≤ n ^ ((1 : ℝ) / 100)) (ht' : t ≤ k) (ht'' : 47 * k ≤ 100 * t) :
    4 * (((i : ℝ) + 1) ^ (2 * t) * (2 * ((t : ℝ) / n) ^ t + n ^ (-100 * (k : ℝ)))) ≤
      (n ^ (-(k : ℝ) / 5)) ^ 2 := by
  have hn' : 1 ≤ n := by linarith only [hn]
  have hn₀ : 0 < n := by linarith only [hn]
  have ht₀ : (t : ℝ) ≤ k := by exact_mod_cast ht'
  have ht₁ : 47 * (k : ℝ) ≤ 100 * t := by exact_mod_cast ht''
  have hk₁ : (100 : ℝ) ≤ k := by exact_mod_cast hk
  have he : n ^ (-100 * (k : ℝ)) ≤ n ^ ((1 / 100-1) * (t : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hn' (by linarith only [ht₀, hk₁])
  have ht₂ : ((t : ℝ) / n) ^ t ≤ n ^ ((1 / 100-1) * (t : ℝ)) := by
    rw [Real.rpow_mul_natCast hn₀.le, Real.rpow_sub hn₀, Real.rpow_one]
    exact pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right ht hn₀.le) _
  have hi₁ : ((i : ℝ) + 1) ^ (2 * t) ≤ n ^ ((1 / 100) * ((2 : ℝ) * t)) := by
    rw [show (2 : ℝ) * t = ((2 * t : ℕ) : ℝ) by push_cast; rfl, Real.rpow_mul_natCast hn₀.le]
    exact pow_le_pow_left₀ (by positivity) hi _
  calc
    _ ≤ 4 * (n ^ ((1 / 100) * ((2 : ℝ) * t)) * (3 * n ^ ((1 / 100-1) * (t : ℝ)))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul hi₁ (by linarith only [ht₂, he])
        (by positivity) (by positivity)) (by norm_num)
    _ = 12 * (n ^ ((1 / 100) * ((2 : ℝ) * t)) * n ^ ((1 / 100-1) * (t : ℝ))) := by ring
    _ ≤ n * (n ^ ((1 / 100) * ((2 : ℝ) * t)) * n ^ ((1 / 100-1) * (t : ℝ))) :=
      mul_le_mul_of_nonneg_right hn (by positivity)
    _ ≤ _ := by
      conv_lhs => lhs; rw [← Real.rpow_one n]
      rw [← Real.rpow_add hn₀,← Real.rpow_add hn₀,
        ← Real.rpow_mul_natCast hn₀.le]
      push_cast
      exact Real.rpow_le_rpow_of_exponent_le hn' (by linarith only [ht₁, hk₁])

variable {V : Type} [Fintype V] [DecidableEq V] {σ : Prob V} {i k : ℕ}

theorem compare (hp : Precise σ k)
    (hn : 12 ≤ (Fintype.card V : ℝ)) (hk : 100 ≤ k) (hk' : k ≤ Fintype.card V)
    (hk'' : (k : ℝ) ≤ (Fintype.card V : ℝ) ^ ((1 : ℝ) / 100))
    (hi : i ≤ Fintype.card V) (hi' : 4 * (i : ℝ) ^ 2 ≤ Fintype.card V)
    (hi'' : (i : ℝ) + 1 ≤ (Fintype.card V : ℝ) ^ ((1 : ℝ) / 100)) :
    Flat σ i ((Fintype.card V : ℝ) ^ (-(k : ℝ) / 5)) ∧
    Smooth σ i (k / 100) ((Fintype.card V : ℝ) ^ (-(k : ℝ) / 5)) := by
  let t := 48 * k / 100
  have ht : t ≤ k := by unfold t; omega
  have h := accuracy (t := t) hn hk hi'' ((Nat.cast_le.mpr ht).trans hk'') ht (by unfold t; omega)
  have hn' : 0 < (Fintype.card V : ℝ) := by linarith only [hn]
  exact ⟨flat (hp k le_rfl) hk' hn' (by unfold t; omega) hi hi' h,
    smooth (hp k le_rfl) hk' hn' (by unfold t; omega) hi hi' h⟩

end
end PolyDiam.ManyStep

end

end BabaiDiameter
