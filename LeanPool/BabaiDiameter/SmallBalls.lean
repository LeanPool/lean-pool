/-
Copyright (c) 2026 Matija Bucić. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matija Bucić
-/
module

public import LeanPool.BabaiDiameter.InitialSteps
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! # Multiplicative walks giving predictable rotations -/

@[expose] public section

namespace BabaiDiameter

-- SmallBallProduct.lean
section

namespace Twenty
open Finset Five Equiv
variable {A G E : Type*} [Monoid G] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Ordered product of the values of the letters, from left to right. -/
def endpoint (f : A → G) : ∀ j : ℕ, (Fin j → A) → G
  | 0, _ => 1
  | j + 1, q => endpoint f j (fun i => q i.castSucc) * f (q (Fin.last j))

end Twenty

end

-- GenerateSmall.lean
section

/-! # Small symmetric generating sets

Visit the generators in any order. Whenever a new generator is outside
the current subgroup, keeping it at least doubles the subgroup size.
-/
namespace Diameter
open Finset
open scoped Pointwise
noncomputable section

variable {G : Type*} [Group G] [DecidableEq G] [Fintype G]

/-- The filtered set `by classical exact univ.filter (· ∈ H)` used by `Diameter`. -/
def members (H : Subgroup G) : Finset G := by
  classical
  exact univ.filter (· ∈ H)

omit [DecidableEq G] in
lemma mem_members {H : Subgroup G} {g : G} : g ∈ members H ↔ g ∈ H := by
  classical
  simp [members]

omit [DecidableEq G] in
lemma doubles {H K : Subgroup G} {g : G} (h : H ≤ K)
    (hin : g ∈ K) (hout : g ∉ H) : 2 * (members H).card ≤ (members K).card := by
  classical
  let P := (members H).image (fun x => g * x)
  have hd : Disjoint (members H) P := by
    refine disjoint_left.mpr fun y hy hp => hout ?_
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hp
    exact (mul_inv_cancel_right g x) ▸ H.mul_mem (mem_members.mp hy)
      (H.inv_mem (mem_members.mp hx))
  have hp : P.card = (members H).card := card_image_of_injective _ (mul_right_injective g)
  rw [two_mul,← show (members H).card + P.card = (members H).card + (members H).card by rw [hp],
    ← card_union_of_disjoint hd]
  apply card_le_card
  intro y hy
  apply mem_members.mpr
  rcases mem_union.mp hy with hy|hy
  · exact h (mem_members.mp hy)
  · obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    exact K.mul_mem hin (h (mem_members.mp hx))

omit [DecidableEq G] in
theorem prune (S : Finset G) :
    ∃ T ⊆ S, Subgroup.closure (T : Set G) = Subgroup.closure (S : Set G) ∧
      2 ^ T.card ≤ (members (Subgroup.closure (S : Set G))).card := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨∅, subset_rfl, rfl,?_⟩
    rw [card_empty, pow_zero]
    exact card_pos.mpr ⟨1, mem_members.mpr (Subgroup.one_mem _)⟩
  | @insert g S hg ih =>
    obtain ⟨T, ht, he, hc⟩ := ih
    have hle : Subgroup.closure (S : Set G) ≤ Subgroup.closure (↑(insert g S) : Set G) :=
      Subgroup.closure_mono (by exact_mod_cast (subset_insert g S))
    have hmem : g ∈ Subgroup.closure (↑(insert g S) : Set G) :=
      Subgroup.subset_closure (mem_insert_self _ _ : g ∈ insert g S)
    by_cases h : g ∈ Subgroup.closure (S : Set G)
    · have heq : Subgroup.closure (↑(insert g S) : Set G) = Subgroup.closure (S : Set G) := by
        refine le_antisymm ((Subgroup.closure_le _).mpr ?_) hle
        intro x hx
        rcases mem_insert.mp hx with rfl|hx
        · exact h
        · exact Subgroup.subset_closure hx
      refine ⟨T, ht.trans (subset_insert _ _), he.trans heq.symm,?_⟩
      rwa [heq]
    · refine ⟨insert g T, insert_subset_insert g ht,?_,?_⟩
      · rw [coe_insert, coe_insert, Set.insert_eq, Set.insert_eq,
          Subgroup.closure_union, Subgroup.closure_union, he]
      · rw [card_insert_of_notMem (fun hgt => hg (ht hgt)), pow_succ']
        exact (Nat.mul_le_mul_left 2 hc).trans (doubles hle hmem h)

omit [DecidableEq G] in
theorem small_generators (S : Finset G) :
    ∃ T ⊆ S, Subgroup.closure (T : Set G) = Subgroup.closure (S : Set G) ∧
      2 ^ T.card ≤ Fintype.card G := by
  classical
  obtain ⟨T, ht, he, hc⟩ := prune S
  exact ⟨T, ht, he, hc.trans (card_le_univ _)⟩

omit [Fintype G] in
theorem symmetric (S : Finset G) : ∀ g ∈ S ∪ S⁻¹, g⁻¹ ∈ S ∪ S⁻¹ := by
  intro g hg
  rcases mem_union.mp hg with hg|hg
  · exact mem_union_right _ (inv_mem_inv hg)
  · exact mem_union_left _ (mem_inv'.mp hg)

omit [Fintype G] in
theorem closure_symmetric (S : Finset G) :
    Subgroup.closure (↑(S ∪ S⁻¹) : Set G) = Subgroup.closure (S : Set G) := by
  refine le_antisymm ((Subgroup.closure_le _).mpr ?_) (Subgroup.closure_mono ?_)
  · intro g hg
    rcases mem_union.mp hg with hg|hg
    · exact Subgroup.subset_closure hg
    · exact (Subgroup.inv_mem_iff _).mp (Subgroup.subset_closure (mem_inv'.mp hg))
  · exact fun _ h => mem_union_left _ h

end
end Diameter

end

-- GenerateFinal.lean
section

/-! # Generation and transitivity in the last section

A full tuple identifies a permutation, giving the factorial bound even
in small degrees. For degree at least eleven two unused points let us
correct the sign of any extension of a bijection between nine-tuples.
-/
namespace Diameter
open Finset Equiv WordBall LowDegree Sixteen
open scoped Pointwise

variable {V : Type*} [Fintype V] [DecidableEq V]
    {S T : Finset (Perm V)} {W : ℕ} {g : Perm V}

theorem ball_subset (h : T ⊆ S) : ball T W ⊆ ball S W := by
  intro a ha
  obtain ⟨l, hl, hk, he⟩ := mem_ball.mp ha
  exact mem_ball.mpr ⟨l, fun x hx => h (hl x hx), hk, he⟩

theorem factorial_bound (hS : Subgroup.closure (S : Set (Perm V)) = alternatingGroup V)
    (hg : g ∈ alternatingGroup V) :
    g ∈ ball (S ∪ S⁻¹) (Fintype.card V).factorial := by
  let e := (Fintype.equivFin V).symm
  have hm : g ∈ Subgroup.closure (↑(S ∪ S⁻¹) : Set (Perm V)) := by
    rwa [closure_symmetric, hS]
  obtain ⟨a, ha, he⟩ := short_path (symmetric S) e.toEmbedding g hm
  have heq : a = g := by
    ext x
    obtain ⟨i, rfl⟩ := e.surjective x
    exact DFunLike.congr_fun he i
  rwa [heq, WordBall.label_card, Nat.descFactorial_self] at ha

theorem nine_of_closure (hn : 11 ≤ Fintype.card V)
    (hS : Subgroup.closure (S : Set (Perm V)) = alternatingGroup V) : Nine S := by
  intro p q
  rw [hS]
  obtain ⟨a, ha⟩ := ExtendTuples.extend p q
  rcases Int.units_eq_one_or (Perm.sign a) with he|he
  · exact ⟨a, Perm.mem_alternatingGroup.mpr he, ha⟩
  let U : Finset V := (univ.image q)ᶜ
  have hcard : 1 < U.card := by
    unfold U
    rw [card_compl, card_image_of_injective _ q.injective,
      card_univ, Fintype.card_fin]
    omega
  obtain ⟨x, hx, y, hy, hne⟩ := Finset.one_lt_card.mp hcard
  have hne' (z : V) (hz : z ∈ U) (i : Fin 9) : q i ≠ z := fun h =>
    (mem_compl.mp hz) (mem_image.mpr ⟨i, mem_univ _, h⟩)
  refine ⟨swap x y * a, Perm.mem_alternatingGroup.mpr ?_, fun i => ?_⟩
  · rw [map_mul, Perm.sign_swap hne, he, neg_mul_neg, one_mul]
  · rw [Perm.mul_apply, ha, swap_apply_of_ne_of_ne (hne' x hx i) (hne' y hy i)]

lemma generator_count (hn : 2 ≤ Fintype.card V)
    (hT : 2 ^ T.card ≤ Fintype.card (Perm V)) :
    (T ∪ T⁻¹).card ≤ (Fintype.card V) ^ 3 := by
  let n := Fintype.card V
  have hb : 2 ^ T.card ≤ 2 ^ (n * n) := by
    rw [Fintype.card_perm] at hT
    exact hT.trans (n.factorial_le_pow.trans
      ((Nat.pow_le_pow_left (Nat.lt_two_pow_self (n:=n)).le n).trans_eq (pow_mul _ _ _).symm))
  have hc : T.card ≤ n * n := by
    by_contra! hf
    exact hb.not_gt (Nat.pow_lt_pow_right (by decide : 1 < 2) hf)
  calc
    _ ≤ T.card + (T⁻¹).card := card_union_le _ _
    _ = 2 * T.card := by rw [card_inv, two_mul]
    _ ≤ n * (n * n) := Nat.mul_le_mul hn hc
    _ = _ := by unfold n; ring

theorem generate (hn : 11 ≤ Fintype.card V)
    (hS : Subgroup.closure (S : Set (Perm V)) = alternatingGroup V) :
    ∃ T ⊆ S ∪ S⁻¹, (∀ a ∈ T, a⁻¹ ∈ T) ∧ T.card ≤ (Fintype.card V) ^ 3 ∧
      Subgroup.closure (T : Set (Perm V)) = alternatingGroup V ∧ Nine T := by
  obtain ⟨U, hu, he, hc⟩ := small_generators S
  have hg := (closure_symmetric U).trans (he.trans hS)
  exact ⟨U ∪ U⁻¹, union_subset_union hu (inv_subset_inv hu), symmetric _,
    generator_count (by omega) hc, hg, nine_of_closure hn hg⟩

end Diameter

end

-- WalkWord.lean
section

/-! # A bound on letters controls any word -/
namespace Walk
open Equiv WordBall Finset
open scoped Pointwise
variable {V : Type*} [Fintype V] [DecidableEq V]
    {S : Finset (Perm V)} {r : ℕ}

theorem word_bound (d : Perm V → ℝ) {B : ℝ} (hB : 0 ≤ B) (h1 : d 1 = 0)
    (hm : ∀ x y, d (x * y) ≤ d x + d y) (hd : ∀ x ∈ S, d x ≤ B)
    {g : Perm V} (hg : g ∈ ball S r) : d g ≤ r * B := by
  obtain ⟨l, hl, hk, rfl⟩ := mem_ball.mp hg
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) hB)
  clear hk hg
  induction l with
  | nil => simp [h1]
  | cons x l ih =>
    have hx := hd x (hl x List.mem_cons_self)
    have hi := ih fun a ha => hl a (List.mem_cons_of_mem x ha)
    rw [List.prod_cons, List.length_cons, Nat.cast_succ]
    exact (hm x l.prod).trans ((add_le_add hx hi).trans_eq (by ring))

theorem in_group (hg : Subgroup.closure (S : Set (Perm V)) = alternatingGroup V)
    {x : Perm V} (hx : x ∈ ball S r) : x ∈ alternatingGroup V := by
  obtain ⟨l, hl, _, rfl⟩ := mem_ball.mp hx
  rw [← hg]
  exact Subgroup.list_prod_mem _ (fun g h => Subgroup.subset_closure (hl g h))

theorem short (hs : ∀ g ∈ S, g⁻¹ ∈ S)
    (hg : Subgroup.closure (S : Set (Perm V)) = alternatingGroup V)
    {x : Perm V} (hx : x ∈ alternatingGroup V) : x ∈ ball S (Fintype.card V).factorial := by
  refine Diameter.ball_subset ?_ (Diameter.factorial_bound hg hx)
  intro a ha
  rcases mem_union.mp ha with h|h
  · exact h
  · obtain ⟨g, hg, rfl⟩ := mem_inv.mp h
    exact hs g hg

end Walk

end

-- WalkModel.lean
section

/-! # The data required of a walk

The step law need not be lazy. In the construction, laziness will be
used only to find a vector with small drift.
-/
namespace Walk
open Finset Equiv WordBall Twenty Five Real
noncomputable section
variable {V E : Type*} [Fintype V] [DecidableEq V] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {S : Finset (Perm V)} {T : ℕ}

/-- The model data used by `Walk`, carrying `w`, `nn`, `total`, `ρ`, `mul`. -/
structure Model (S : Finset (Perm V)) (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (T : ℕ) where
  /-- The `w` component of `Model`, of type `S → ℝ`. -/
  w : S → ℝ
  nn : ∀ a, 0 ≤ w a
  total : ∑ a, w a = 1
  /-- The `ρ` component of `Model`, of type `Perm V → E ≃ₗᵢ[ℝ] E`. -/
  ρ : Perm V → E ≃ₗᵢ[ℝ] E
  mul : ∀ g h v, ρ (g * h) v = ρ g (ρ h v)
  /-- The `b` component of `Model`, of type `Perm V → E`. -/
  b : Perm V → E
  zero : b 1 = 0
  add : ∀ g h, b (g * h) = b g + ρ g (b h)
  bound : ∀ a : S, ‖b a.val‖ ≤ 2 * (Fintype.card V : ℝ) ^ 2
  second : ∑ a : S, w a * ‖b a.val‖^2 = 2
  drift : ‖∑ a : S, w a • b a.val‖^2 * (T : ℝ) ^ 39 ≤ 1

/-- The value given by `endpoint (fun g : S => g.val) j q`. -/
def value (j : ℕ) (q : Fin j → S) := endpoint (fun g : S => g.val) j q

namespace Model
variable (M : Model S E T)

/-- The eps given by `‖∑ a : S, M.w a • M.b a.val‖`. -/
def eps := ‖∑ a : S, M.w a • M.b a.val‖
/-- The block given by `(√(t : ℝ))⁻¹ • M.b (value t q)`. -/
def block (t : ℕ) (q : Fin t → S) := (√(t : ℝ))⁻¹ • M.b (value t q)

end Model
end
end Walk

end

-- WalkWeights.lean
section

/-! # Triangular weights for the two walk lengths -/
namespace Walk
open Finset
noncomputable section

/-- The weight given by `(1 - j / (2 * (t : ℝ))) / (2 * (t : ℝ))`. -/
def weight (t j : ℕ) : ℝ := (1 - j / (2 * (t : ℝ))) / (2 * (t : ℝ))

end
end Walk

end

-- WalkAvg.lean
section

/-! # Averaging scalar functions over independent words -/
namespace Walk.Model
open Finset Five Twenty Real Equiv
open scoped RealInnerProductSpace
noncomputable section
variable {V E : Type*} [Fintype V] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {S : Finset (Perm V)} {T : ℕ} (M : Model S E T)

/-- The sum over `q : Fin j → S` of `trials M.w q * f (value j q)`. -/
def avg (j : ℕ) (f : Perm V → ℝ) := ∑ q : Fin j → S, trials M.w q * f (value j q)

end
end Walk.Model

end

-- WalkMean.lean
section

/-! # The drift of a block of independent steps -/
namespace Walk.Model
open Finset Five Twenty Real Equiv
open scoped RealInnerProductSpace
noncomputable section
variable {V E : Type*} [Fintype V] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {S : Finset (Perm V)} {T : ℕ} (M : Model S E T)

/-- The sum over `q : Fin j → S` of `trials M.w q • M.b (value j q)`. -/
def mean (j : ℕ) : E := ∑ q : Fin j → S, trials M.w q • M.b (value j q)

lemma mean_bound_aux {A : Type*} [Fintype A] (w : A → ℝ) (f : A → E)
    (hw : ∀ a, 0 ≤ w a) {C : ℝ} (ht : ∑ a, w a = 1) (hf : ∀ a, ‖f a‖ ≤ C) :
    ‖∑ a, w a • f a‖ ≤ C := by
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ a, w a * C := by
      refine sum_le_sum fun a _ => ?_
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hw _)]
      exact mul_le_mul_of_nonneg_left (hf a) (hw a)
    _ = C := by rw [← sum_mul, ht, one_mul]

lemma eps_nn : 0 ≤ M.eps := norm_nonneg _

lemma small_eps {t : ℕ} (ht : t ≤ T) (hp : 0 < T) :
    √(t : ℝ) * M.eps ≤ ((T : ℝ) ^ 19)⁻¹ := by
  have hn : (0 : ℝ) < T := by exact_mod_cast hp
  refine (mul_le_mul_of_nonneg_right (sqrt_le_sqrt (Nat.cast_le.mpr ht)) M.eps_nn).trans ?_
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, sq_sqrt hn.le, inv_pow,← one_div, le_div_iff₀ (by positivity)]
  refine le_trans (le_of_eq ?_) M.drift
  unfold eps
  ring

end
end Walk.Model

end

-- WalkCross.lean
section

/-! # The covariance of a projected displacement

Scalar tests avoid choosing coordinates. For φ(x) = ‖Qx‖², K j φ is
the projected second moment of the next rotated step after j letters.
-/
namespace Walk.Model
open Finset Five Twenty Real Equiv
open scoped RealInnerProductSpace
noncomputable section
variable {V E : Type*} [Fintype V] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {S : Finset (Perm V)} {T : ℕ} (M : Model S E T)

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The k given by `M.avg j (fun g => ∑ a : S, M.w a * φ (M.ρ g (M.b a.val)))`. -/
def K (j : ℕ) (φ : E → ℝ) :=
  M.avg j (fun g => ∑ a : S, M.w a * φ (M.ρ g (M.b a.val)))

/-- The variance given by `M.avg j (fun g => φ (M.b g))`. -/
def variance (j : ℕ) (φ : E → ℝ) := M.avg j (fun g => φ (M.b g))

/-- The sq test given by `‖Q x‖^2`. -/
def sqTest (Q : E →ₗ[ℝ] F) (x : E) := ‖Q x‖^2

end
end Walk.Model

end

-- WalkH.lean
section

/-! # Averaged covariance on scalar tests

For the quadratic test x ↦ ‖P x‖² this is tr(P H_t).
-/
namespace Walk.Model
open Finset Five Twenty Real Equiv
open scoped RealInnerProductSpace
noncomputable section
variable {V E : Type*} [Fintype V] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {S : Finset (Perm V)} {T : ℕ} (M : Model S E T)

/-- The sum over `j ∈ range t` of `weight t j * M.K j φ`. -/
def H (t : ℕ) (φ : E → ℝ) := ∑ j ∈ range t, weight t j * M.K j φ

end
end Walk.Model

end

-- WalkFamily.lean
section

/-! # A finite weighted family representing the triangular average -/
namespace Walk.Model
open Finset Five Twenty Real Equiv
open scoped RealInnerProductSpace
noncomputable section
variable {V E : Type*} [Fintype V] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {S : Finset (Perm V)} {T : ℕ} (M : Model S E T)

/-- The index functions of type `Σ i : Fin t, (Fin i.val → S) × ↥S`. -/
abbrev Index (S : Finset (Perm V)) (t : ℕ) :=
  Σ i : Fin t, (Fin i.val → S) × ↥S

/-- The weights given by `weight t u.1.val * trials M.w u.2.1 * M.w u.2.2`. -/
def weights (t : ℕ) (u : Index S t) : ℝ :=
  weight t u.1.val * trials M.w u.2.1 * M.w u.2.2

/-- The sample given by `M.ρ (value u.1.val u.2.1) (M.b u.2.2.val)`. -/
def sample (t : ℕ) (u : Index S t) : E :=
  M.ρ (value u.1.val u.2.1) (M.b u.2.2.val)

end
end Walk.Model

end

-- GapNorm.lean
section

/-! # The operator norm is at most the square root of the sum of squares
of lengths of images of the elements of an orthonormal basis. -/
namespace Gap
open Finset
open scoped RealInnerProductSpace
variable {J E : Type*} [Fintype J] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma op_norm_sq (e : OrthonormalBasis J ℝ E) (B : E →L[ℝ] E) :
    ‖B‖^2 ≤ ∑ j, ‖B (e j)‖^2 := by
  have ht : 0 ≤ ∑ j, ‖B (e j)‖^2 := sum_nonneg fun _ _ => sq_nonneg _
  apply (Real.le_sqrt (norm_nonneg _) ht).mp
  refine B.opNorm_le_bound (by positivity) fun x => ?_
  have h (y : E) : ∑ j, ⟪e j, y⟫ • B (e j) = B y := by
    simpa only [map_sum, map_smul] using congrArg B (e.sum_repr' y)
  have hh := norm_sum_le (univ : Finset J) fun j => ⟪e j, x⟫ • B (e j)
  rw [h] at hh
  simp only [norm_smul, Real.norm_eq_abs] at hh
  refine hh.trans ((sq_le_sq₀ (by positivity) (by positivity)).mp ?_)
  rw [mul_pow, Real.sq_sqrt ht, mul_comm]
  have hc := sum_mul_sq_le_sq_mul_sq univ (fun j => |⟪e j, x⟫|) (fun j => ‖B (e j)‖)
  simpa only [sq_abs, e.sum_sq_inner_right] using hc

end Gap

end

-- GapSlice.lean
section

/-! # Projection onto a subset of an orthonormal basis -/
namespace Gap
open Finset Module Submodule
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section
variable {J E : Type*} [Fintype J] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (e : OrthonormalBasis J ℝ E) (S : Finset J)

/-- The slice given by `span ℝ (Set.range fun j : ↥S => e j.val)`. -/
def slice : Submodule ℝ E := span ℝ (Set.range fun j : ↥S => e j.val)

lemma slice_rank : finrank ℝ (slice e S) = S.card := by
  have h : LinearIndependent ℝ (fun j : ↥S => e j.val) :=
    e.orthonormal.linearIndependent.comp Subtype.val Subtype.val_injective
  rw [slice, finrank_span_eq_card h, Fintype.card_coe]

variable [FiniteDimensional ℝ E]

lemma slice_fixed {j : J} (hj : j ∈ S) : (slice e S).starProjection (e j) = e j := by
  apply starProjection_eq_self_iff.mpr
  exact subset_span ⟨⟨j, hj⟩, rfl⟩

lemma slice_zero {j : J} (hj : j ∉ S) : (slice e S).starProjection (e j) = 0 := by
  have hle : slice e S ≤ (ℝ ∙ e j)ᗮ := by
    apply span_le.mpr
    rintro _ ⟨k, rfl⟩
    exact mem_orthogonal_singleton_iff_inner_right.mpr
      (e.inner_eq_zero (by rintro rfl; exact hj k.property))
  have ho : e j ∈ (slice e S)ᗮ := by
    rw [mem_orthogonal']
    exact fun _ hx => mem_orthogonal_singleton_iff_inner_right.mp (hle hx)
  rw [starProjection_apply, orthogonalProjectionOnto_apply_of_mem_orthogonal ho, Submodule.coe_zero]

lemma slice_norm (x : E) :
    ‖(slice e S).starProjection x‖^2 = ∑ j ∈ S, ⟪e j, x⟫^2 := by
  rw [← e.sum_sq_inner_right]
  simp_rw [← inner_starProjection_left_eq_right]
  have hm (j) (hj : j ∉ S) : ⟪(slice e S).starProjection (e j), x⟫^2 = 0 := by
    rw [slice_zero e S hj, inner_zero_left]; norm_num
  rw [← sum_subset (subset_univ S) (fun j _ hj => hm j hj)]
  exact sum_congr rfl fun j hj => by rw [slice_fixed e S hj]

lemma slice_trace (V : E ≃ₗᵢ[ℝ] E) :
    ∑ j, ‖(slice e S).starProjection (V (e j))‖^2 = (S.card : ℝ) := by
  simp_rw [slice_norm]
  rw [sum_comm]
  have h (k : J) : ∑ j, ⟪e k, V (e j)⟫^2 = 1 := by
    have he (j) : ⟪e k, V (e j)⟫ = ⟪V.symm (e k), e j⟫ := by
      rw [V.symm.inner_map_eq_flip, LinearIsometryEquiv.symm_symm]
    simp_rw [he, e.sum_sq_inner_left, V.symm.norm_map, e.norm_eq_one, one_pow]
  simp_rw [h]
  simp

end
end Gap

end

-- GapBand.lean
section

/-! # An empty interval between eigenvalues

Starting at half the top eigenvalue, lay down one more interval than
there are eigenvalues in the top half. The trace bound ensures that all
the intervals fit. This avoids rounding the upper bound on their count. -/
namespace Gap
open Finset
variable {J : Type*} [Fintype J] {θ : J → ℝ} {h : ℝ}

lemma trace_count (hθ : ∀ j, 0 ≤ θ j) (ht : ∑ j, θ j ≤ 1) (hh : 0 < h)
    (S : Finset J) (hl : ∀ j ∈ S, h / 2 ≤ θ j) :
    (S.card : ℝ) ≤ 2 / h := by
  have hs := sum_le_sum hl
  rw [sum_const, nsmul_eq_mul] at hs
  have hu := sum_le_univ_sum_of_nonneg (s := S) (f := θ) fun j => hθ j
  rw [le_div_iff₀ hh]
  linarith only [hs, hu, ht]

theorem band (hθ : ∀ j, 0 ≤ θ j) (ht : ∑ j, θ j ≤ 1) (hh : 0 < h) (hh' : h ≤ 1)
    (he : ∃ j, θ j = h) :
    ∃ (S : Finset J) (a : ℝ), 1 ≤ S.card ∧ (S.card : ℝ) ≤ 2 / h ∧ h / 2 ≤ a ∧
      (∀ j ∈ S, a + h ^ 2 / 6 ≤ θ j) ∧ (∀ j ∉ S, θ j ≤ a) := by
  classical
  let T := univ.filter (fun j => h / 2 ≤ θ j)
  have ht' : (T.card : ℝ) * h ≤ 2 := (le_div_iff₀ hh).mp
    (trace_count hθ ht hh T fun _ hj => (mem_filter.mp hj).2)
  let a (i : Fin (T.card + 1)) : ℝ := h / 2 + (i.val : ℝ) * (h ^ 2 / 6)
  have hlo (i) : h / 2 ≤ a i := le_add_of_nonneg_right (by positivity)
  have hhi (i : Fin (T.card + 1)) : a i + h ^ 2 / 6 ≤ h := by
    have hi : (i.val : ℝ) ≤ T.card := by exact_mod_cast Nat.le_of_lt_succ i.isLt
    have hp := mul_le_mul_of_nonneg_right hi (sq_nonneg h)
    unfold a
    linarith only [hp, mul_le_mul_of_nonneg_right ht' hh.le, mul_le_mul_of_nonneg_left hh' hh.le]
  have hn : ∃ i, ∀ j, a i < θ j → a i + h ^ 2 / 6 ≤ θ j := by
    by_contra! hf
    choose p hp hq using hf
    have hpT (i) : p i ∈ T := mem_filter.mpr ⟨mem_univ _, (hlo i).trans (hp i).le⟩
    let q (i) : ↥T := ⟨p i, hpT i⟩
    have hstrict : StrictMono (θ ∘ Subtype.val ∘ q) := by
      intro i j hij
      change θ (p i) < θ (p j)
      refine (hq i).trans_le (le_trans ?_ (hp j).le)
      have hij' : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast Nat.succ_le_of_lt hij
      unfold a
      linarith only [mul_le_mul_of_nonneg_right hij' (sq_nonneg h)]
    have hcard := Fintype.card_le_of_injective q
      (fun i j hij => hstrict.injective (congrArg (θ ∘ Subtype.val) hij))
    rw [Fintype.card_fin, Fintype.card_coe] at hcard
    omega
  obtain ⟨i, hi⟩ := hn
  let S := univ.filter (fun j => a i < θ j)
  have hs : S.Nonempty := by
    obtain ⟨j, hj⟩ := he
    exact ⟨j, mem_filter.mpr ⟨mem_univ _, by rw [hj]; linarith only [hhi i, sq_pos_of_pos hh]⟩⟩
  have hm (j) (hj : j ∈ S) : a i < θ j := (mem_filter.mp hj).2
  refine ⟨S, a i, card_pos.mpr hs, trace_count hθ ht hh S (fun j hj =>
    (hlo i).trans (hm j hj).le), hlo i, fun j hj => hi j (hm j hj),?_⟩
  intro j hj
  exact le_of_not_gt fun hgt => hj (mem_filter.mpr ⟨mem_univ _, hgt⟩)

end Gap

end

-- GapComparison.lean
section

/-! # The gain from the spectral gap

Subtract the midpoint of the empty interval from each eigenvalue.
The subtracted terms cancel on summing, and the remaining inequality
holds separately on each basis vector. -/
namespace Gap
open Finset Module
noncomputable section
variable {J E : Type*} [Fintype J] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] (e : OrthonormalBasis J ℝ E) (S : Finset J)
  (V : E ≃ₗᵢ[ℝ] E) {θ : J → ℝ} {a h : ℝ}

/-- The numerical defect used in the gap estimate. -/
def defect (U : Submodule ℝ E) (V : E ≃ₗᵢ[ℝ] E) : E →L[ℝ] E :=
  U.starProjection.comp V.toLinearIsometry.toContinuousLinearMap -
    V.toLinearIsometry.toContinuousLinearMap.comp U.starProjection

lemma defect_apply (U : Submodule ℝ E) (x : E) :
    defect U V x = U.starProjection (V x) - V (U.starProjection x) := rfl

lemma gain (hin : ∀ j ∈ S, a + h ^ 2 / 6 ≤ θ j) (hout : ∀ j ∉ S, θ j ≤ a) (j : J) :
    θ j * ‖(slice e S).starProjection (V (e j))‖^2 +
      h ^ 2 / 12 * ‖defect (slice e S) V (e j)‖^2 ≤
    θ j * ‖(slice e S).starProjection (e j)‖^2 +
      (a + h ^ 2 / 12) * (‖(slice e S).starProjection (V (e j))‖^2 -
        ‖(slice e S).starProjection (e j)‖^2) := by
  rw [defect_apply]
  by_cases hj : j ∈ S
  · rw [slice_fixed e S hj, e.norm_eq_one, norm_sub_rev]
    have he := (slice e S).norm_sq_eq_add_norm_sq_starProjection (V (e j))
    rw [Submodule.starProjection_orthogonal_val, V.norm_map, e.norm_eq_one, one_pow] at he
    have hs := sq_nonneg ‖V (e j) - (slice e S).starProjection (V (e j))‖
    rw [show ‖V (e j) - (slice e S).starProjection (V (e j))‖^2 =
      1 - ‖(slice e S).starProjection (V (e j))‖^2 by linarith only [he]] at hs ⊢
    linarith only [mul_nonneg (sub_nonneg.mpr (hin j hj)) hs]
  · rw [slice_zero e S hj, map_zero, sub_zero, norm_zero]
    linarith only [mul_nonneg (sub_nonneg.mpr (hout j hj))
      (sq_nonneg ‖(slice e S).starProjection (V (e j))‖)]

lemma slice_mass : ∑ j, ‖(slice e S).starProjection (e j)‖^2 = (S.card : ℝ) :=
  slice_trace e S (LinearIsometryEquiv.refl ℝ E)

theorem comparison (hin : ∀ j ∈ S, a + h ^ 2 / 6 ≤ θ j) (hout : ∀ j ∉ S, θ j ≤ a) :
    (∑ j, θ j * ‖(slice e S).starProjection (V (e j))‖^2) +
      h ^ 2 / 12 * ‖defect (slice e S) V‖^2 ≤
    ∑ j, θ j * ‖(slice e S).starProjection (e j)‖^2 := by
  have ht := sum_le_sum (s := univ) fun j _ => gain e S V hin hout j
  rw [sum_add_distrib, sum_add_distrib,← mul_sum,← mul_sum, sum_sub_distrib,
    slice_trace, slice_mass, sub_self, mul_zero, add_zero] at ht
  exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left (op_norm_sq e _) (by positivity))).trans ht

theorem slice_lower (hin : ∀ j ∈ S, a + h ^ 2 / 6 ≤ θ j) (ha : h / 2 ≤ a) :
    (S.card : ℝ) * h / 2 ≤ ∑ j, θ j * ‖(slice e S).starProjection (e j)‖^2 := by
  have hh (j : J) : (h / 2)*‖(slice e S).starProjection (e j)‖^2 ≤
      θ j * ‖(slice e S).starProjection (e j)‖^2 := by
    by_cases hj : j ∈ S
    · exact mul_le_mul_of_nonneg_right (by linarith only [hin j hj, ha, sq_nonneg h]) (sq_nonneg _)
    · simp [slice_zero e S hj]
  have ht := sum_le_sum (s := univ) (fun j _ => hh j)
  rw [← mul_sum, slice_mass] at ht
  linarith only [ht]

end
end Gap

end

-- GapMoments.lean
section

/-! # Diagonalizing a weighted second moment

The weights need not sum to one. A zero-dimensional ambient space is
allowed. In that case the maximum directional variance is taken as zero. -/
namespace Gap
open Finset Module
open scoped RealInnerProductSpace
noncomputable section
variable {I E J : Type*} [Fintype I] [Fintype J] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E]

/-- The sum defining the moment in the gap calculation. -/
def moment (f : I → E) (w : I → ℝ) : E →ₗ[ℝ] E where
  toFun x := ∑ i, (w i * ⟪x, f i⟫) • f i
  map_add' x y := by simp only [inner_add_left, mul_add, add_smul, sum_add_distrib]
  map_smul' c x := by
    simp only [real_inner_smul_left, RingHom.id_apply, smul_sum, smul_smul]
    exact sum_congr rfl fun i _ => by rw [mul_left_comm]

lemma symmetric (f : I → E) (w : I → ℝ) : (moment f w).IsSymmetric := by
  intro x y
  simp only [moment, LinearMap.coe_mk, AddHom.coe_mk, sum_inner, inner_sum,
    real_inner_smul_left, real_inner_smul_right]
  exact sum_congr rfl fun i _ => by rw [real_inner_comm y (f i)]; ring

lemma quadratic (f : I → E) (w : I → ℝ) (x : E) :
    ∑ i, w i * ⟪x, f i⟫^2 = ⟪x, moment f w x⟫ := by
  simp only [moment, LinearMap.coe_mk, AddHom.coe_mk, inner_sum, real_inner_smul_right, sq,
    mul_assoc]

/-- The diagonal data used by `Gap`, carrying `nonneg`, `trace`, `eval`, `coord`. -/
structure Diagonal (f : I → E) (w : I → ℝ) (e : OrthonormalBasis J ℝ E) (θ : J → ℝ) : Prop where
  nonneg : ∀ j, 0 ≤ θ j
  trace : ∑ j, θ j ≤ 1
  eval : ∀ x : E, ∑ i, w i * ⟪x, f i⟫^2 = ∑ j, θ j * ⟪x, e j⟫^2
  coord : ∀ j, ∑ i, w i * ⟪e j, f i⟫^2 = θ j

theorem diagonal [FiniteDimensional ℝ E] (f : I → E) (w : I → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hm : ∑ i, w i * ‖f i‖ ^ 2 ≤ 1) :
    ∃ (e : OrthonormalBasis (Fin (finrank ℝ E)) ℝ E) (θ : Fin (finrank ℝ E) → ℝ),
      Diagonal f w e θ := by
  let s := symmetric f w
  let e := s.eigenvectorBasis rfl
  let θ := s.eigenvalues rfl
  have eig (j) : moment f w (e j) = θ j • e j := by
    simpa only [RCLike.ofReal_real_eq_id, id_eq] using s.apply_eigenvectorBasis rfl j
  have coord (j) : ∑ i, w i * ⟪e j, f i⟫^2 = θ j := by
    rw [quadratic, eig, real_inner_smul_right, real_inner_self_eq_norm_sq, e.norm_eq_one]
    ring
  refine ⟨e, θ,?_,?_,?_, coord⟩
  · intro j
    rw [← coord]
    exact sum_nonneg fun i _ => mul_nonneg (hw i) (sq_nonneg _)
  · simp_rw [← coord]
    rw [sum_comm]
    simp_rw [← mul_sum, e.sum_sq_inner_right]
    exact hm
  · intro x
    rw [quadratic,← e.sum_inner_mul_inner x (moment f w x)]
    refine sum_congr rfl fun j _ => ?_
    rw [← s (e j) x, eig, real_inner_smul_left, real_inner_comm x (e j)]
    ring

theorem Diagonal.top {f : I → E} {w : I → ℝ} {e : OrthonormalBasis J ℝ E} {θ : J → ℝ}
    (H : Diagonal f w e θ) :
    ∃ h : ℝ, 0 ≤ h ∧ h ≤ 1 ∧
      (∀ x : E, ∑ i, w i * ⟪x, f i⟫^2 ≤ h * ‖x‖^2) ∧ (0 < h → ∃ j, θ j = h) := by
  classical
  let S := insert 0 (univ.image θ)
  have hs : (0 : ℝ) ∈ S := mem_insert_self _ _
  let h := S.max' ⟨0, hs⟩
  have hm : h ∈ S := max'_mem S _
  have he (hp : 0 < h) : ∃ j, θ j = h := by
    obtain ⟨j, _, hj⟩ := mem_image.mp ((mem_insert.mp hm).resolve_left hp.ne')
    exact ⟨j, hj⟩
  refine ⟨h, le_max' _ _ hs,?_,?_, he⟩
  · by_cases hp : 0 < h
    · obtain ⟨j, hj⟩ := he hp
      rw [← hj]
      exact (single_le_sum (f := θ) (fun i _ => H.nonneg i) (mem_univ j)).trans H.trace
    · linarith only [hp]
  · intro x
    rw [H.eval,← e.sum_sq_inner_left x, mul_sum]
    refine sum_le_sum fun j _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    exact le_max' S _ (mem_insert_of_mem (mem_image_of_mem _ (mem_univ j)))

end
end Gap

end

-- GapProjection.lean
section

/-! # Projection onto the large eigenvalues of a weighted second moment -/
namespace Gap
open Finset Module
open scoped RealInnerProductSpace
noncomputable section
variable {I E J : Type*} [Fintype I] [Fintype J] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

lemma Diagonal.rotated {f : I → E} {w : I → ℝ} {e : OrthonormalBasis J ℝ E} {θ : J → ℝ}
    (H : Diagonal f w e θ) (S : Finset J) (V : E ≃ₗᵢ[ℝ] E) :
    ∑ i, w i * ‖(slice e S).starProjection (V (f i))‖^2 =
      ∑ j, θ j * ‖(slice e S).starProjection (V (e j))‖^2 := by
  have he (k) (x : E) : ⟪e k, V x⟫ = ⟪V.symm (e k), x⟫ := by
    rw [V.symm.inner_map_eq_flip, LinearIsometryEquiv.symm_symm]
  simp_rw [slice_norm, he, mul_sum]
  conv_lhs => rw [sum_comm]
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun k _ => H.eval _

lemma Diagonal.projected {f : I → E} {w : I → ℝ} {e : OrthonormalBasis J ℝ E} {θ : J → ℝ}
    (H : Diagonal f w e θ) (S : Finset J) :
    ∑ i, w i * ‖(slice e S).starProjection (f i)‖^2 =
      ∑ j, θ j * ‖(slice e S).starProjection (e j)‖^2 :=
  H.rotated S (LinearIsometryEquiv.refl ℝ E)

/-- The numerical good used in the gap estimate. -/
def Good (f : I → E) (w : I → ℝ) (h : ℝ) (U : Submodule ℝ E) : Prop :=
  1 ≤ finrank ℝ U ∧ (finrank ℝ U : ℝ) ≤ 2 / h ∧
  (finrank ℝ U : ℝ) * h / 2 ≤ ∑ i, w i * ‖U.starProjection (f i)‖^2 ∧
  ∀ V : E ≃ₗᵢ[ℝ] E, (∑ i, w i * ‖U.starProjection (V (f i))‖^2) +
    h ^ 2 / 12 * ‖defect U V‖^2 ≤ ∑ i, w i * ‖U.starProjection (f i)‖^2

theorem attained (f : I → E) (w : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hm : ∑ i, w i * ‖f i‖ ^ 2 ≤ 1) :
    ∃ h : ℝ, 0 ≤ h ∧ h ≤ 1 ∧ (∀ x : E, ∑ i, w i * ⟪x, f i⟫^2 ≤ h * ‖x‖^2) ∧
      (0 < h → (∃ x : E, ‖x‖ = 1 ∧ ∑ i, w i * ⟪x, f i⟫^2 = h) ∧
        ∃ U : Submodule ℝ E, Good f w h U) := by
  obtain ⟨e, θ, H⟩ := diagonal f w hw hm
  obtain ⟨h, hl, hu, hx, he⟩ := H.top
  refine ⟨h, hl, hu, hx,?_⟩
  intro hp
  obtain ⟨j, hj⟩ := he hp
  obtain ⟨S, a, hs, ht, ha, hin, hout⟩ := band H.nonneg H.trace hp hu (he hp)
  refine ⟨⟨e j, e.norm_eq_one j, (H.coord j).trans hj⟩, slice e S,?_⟩
  unfold Good
  rw [slice_rank]
  refine ⟨hs, ht,?_,?_⟩
  · rw [H.projected]
    exact slice_lower e S hin ha
  · intro V
    rw [H.rotated, H.projected]
    exact comparison e S V hin hout

end
end Gap

end

-- WalkSpectral.lean
section

/-! # The spectral profile of the triangular averages -/
namespace Walk.Model
open Module
open scoped RealInnerProductSpace
variable {V E : Type*} [Fintype V] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {S : Finset (Equiv.Perm V)} {T : ℕ} (M : Model S E T) [FiniteDimensional ℝ E]

/-- A subspace selected immediately above a gap in the spectrum at time t. -/
structure Peak (t : ℕ) (h : ℝ) (U : Submodule ℝ E) : Prop where
  pos : 1 ≤ finrank ℝ U
  rank : (finrank ℝ U : ℝ) ≤ 2 / h
  mass : (finrank ℝ U : ℝ) * h / 2 ≤ M.H t (fun x => ‖U.starProjection x‖^2)
  gap : ∀ V : E ≃ₗᵢ[ℝ] E,
    M.H t (fun x => ‖U.starProjection (V x)‖^2) + h ^ 2 / 12 * ‖Gap.defect U V‖^2 ≤
      M.H t (fun x => ‖U.starProjection x‖^2)

/-- A single profile works at all positive times, including times of zero variance. -/
structure Profile (a : ℕ → ℝ) : Prop where
  upper : ∀ t, 0 < t → a t ≤ 1
  bound : ∀ t, 0 < t → ∀ x : E, M.H t (fun y => ⟪x, y⟫^2) ≤ a t * ‖x‖^2
  peak : ∀ t, 0 < t → 0 < a t → ∃ U, M.Peak t (a t) U

end Walk.Model

end

-- WalkTimes.lean
section

/-! # Two walk lengths with comparable top variances

Take ceil(6 log L) successive integer divisions. It suffices to keep
the last length above D. All later numerical estimates use this lower
bound and the separation by a factor of at least D^2000.
-/
namespace Walk
open Real
noncomputable section

/-- The rounds given by `⌈6 * log L⌉₊`. -/
def rounds (L : ℝ) := ⌈6 * log L⌉₊

end
end Walk

end

-- WalkSchedule.lean
section

/-! # Numerical margins of the shorter walk -/
namespace Walk
open Real
noncomputable section

/-- The schedule data used by `Walk`, carrying `large`, `size`, `lower`, `spacing`, `upper`. -/
structure Schedule (n D T s t : ℕ) (h : ℝ) : Prop where
  large : 100000000 ≤ log n
  size : D = n ^ 1000000000000
  lower : D ≤ s
  spacing : D ^ 2000 * s ≤ t
  upper : t ≤ T
  top : 1 / log n ≤ h

namespace Schedule

variable {n D T s t : ℕ} {h : ℝ} (B : Schedule n D T s t h)
include B

lemma log_pos : 0 < log n := by linarith only [B.large]

end Schedule
end
end Walk

end

-- WalkDirectional.lean
section

/-! # The two second-moment estimates in (21) -/
namespace Walk.Model
open Finset Five Twenty Real Equiv
open scoped RealInnerProductSpace
noncomputable section
variable {V E : Type*} [Fintype V] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {S : Finset (Perm V)} {T : ℕ} (M : Model S E T)

/--
The direction given by `⟪x, y⟫ map_add' := inner_add_right x map_smul' r y := by simp
[real_inner_smul_right]`.
-/
def direction (x : E) : E →ₗ[ℝ] ℝ where
  toFun y := ⟪x, y⟫
  map_add' := inner_add_right x
  map_smul' r y := by simp [real_inner_smul_right]

end
end Walk.Model

end

-- WalkSize.lean
section

/-! # Numerical cost of the crude factorial bound on the regular walk -/
namespace Walk
open Real
variable {n T r : ℕ}

theorem factorial_budget (hn : 2 ≤ n) (ht : n ^ 10 ≤ T) (hr : r ≤ n ^ 3) :
    (n.factorial : ℝ) ^ 4 * 2 * r * (2 * exp (-(T : ℝ) / 2)) < 1 := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hf : (n.factorial : ℝ) ≤ (n : ℝ) ^ n := by exact_mod_cast n.factorial_le_pow
  have hr' : (r : ℝ) ≤ (n : ℝ) ^ 3 := by exact_mod_cast hr
  have h4 : (4 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
  have hpow : (n.factorial : ℝ) ^ 4 * 2 * r * 2 ≤ (n : ℝ) ^ (n * 4 + 5) := by
    calc
      _ = (n.factorial : ℝ) ^ 4 * r * 4 := by ring
      _ ≤ ((n : ℝ) ^ n) ^ 4 * n ^ 3 * n ^ 2 :=
        mul_le_mul (mul_le_mul (pow_le_pow_left₀ (by positivity) hf 4) hr'
          (by positivity) (by positivity)) h4 (by norm_num) (by positivity)
      _ = _ := by rw [pow_add, pow_mul]; ring
  have htime : (n : ℝ) ^ 2 * 2 ^ 8 ≤ T := by
    calc
      _ ≤ (n : ℝ) ^ 2 * n ^ 8 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hn' 8) (by positivity)
      _ = (n : ℝ) ^ 10 := by ring
      _ ≤ T := by exact_mod_cast ht
  have he : (n : ℝ) ^ (n * 4 + 5) < exp ((T : ℝ) / 2) := by
    rw [← log_lt_iff_lt_exp (by positivity), log_pow, Nat.cast_add, Nat.cast_mul,
      Nat.cast_ofNat, Nat.cast_ofNat]
    have hlog := log_le_sub_one_of_pos hn0
    nlinarith only [htime, hn', mul_le_mul_of_nonneg_left hlog
      (by positivity : 0 ≤ (n : ℝ) * 4 + 5)]
  rw [neg_div, exp_neg,← mul_assoc,← div_eq_mul_inv, div_lt_one (exp_pos _)]
  exact hpow.trans_lt he

end Walk

end

end BabaiDiameter

namespace BabaiDiameter

-- SmallBallScalar.lean
section

/-! # An inverse-power potential for the small-ball estimate

The drift and second-moment bounds on the increment of the energy
suffice. The Taylor estimate uses Bernoulli's inequality and only a
lower bound on that increment.
-/
namespace Twenty
open Finset
variable {p : ℕ} {Z B r δ z : ℝ}

/-- Shift in the inverse-power potential. -/
def offset (B : ℝ) (p : ℕ) : ℝ := (100 * B * p) ^ 4

theorem offset_pos (hB : 1 ≤ B) (hp : 1 ≤ p) : 0 < offset B p := by
  unfold offset
  have : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  positivity

theorem offset_budget (hB : 1 ≤ B) (hp : 1 ≤ p) :
    10 * (p : ℝ) ^ 2 * (B ^ 2 + 1) ^ 2 ≤ offset B p := by
  have hp' : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hh : B ^ 2 + 1 ≤ 2 * B ^ 2 := by linarith only [one_le_pow₀ hB (n := 2)]
  calc
    _ ≤ 10 * (p : ℝ) ^ 4 * (2 * B ^ 2) ^ 2 :=
      mul_le_mul
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hp' (by decide : 2 ≤ 4)) (by norm_num))
        (pow_le_pow_left₀ (by positivity) hh 2) (by positivity) (by positivity)
    _ = 40 * (B ^ 4 * (p : ℝ) ^ 4) := by ring
    _ ≤ 100 ^ 4 * (B ^ 4 * (p : ℝ) ^ 4) := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    _ = _ := by unfold offset; ring

theorem shift_lower (hB : 1 ≤ B) (hp : 1 ≤ p) (hz : r ^ 2 + offset B p ≤ Z)
    (hd : -(2 * r * B + 1 / 2) ≤ δ) : Z / 2 ≤ Z + (p : ℝ) * δ := by
  have hp' : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have h₀ : 4 * (p : ℝ) ^ 2 * B ^ 2 + p ≤ 10 * (p : ℝ) ^ 2 * (B ^ 2 + 1) ^ 2 := by
    have h₁ : (p : ℝ) ≤ (p : ℝ) ^ 2 := by nlinarith only [hp']
    linarith only [h₁, sq_nonneg (p : ℝ),
      mul_nonneg (sq_nonneg (p : ℝ)) (sq_nonneg B),
      mul_nonneg (sq_nonneg (p : ℝ)) (show 0 ≤ B ^ 4 by positivity)]
  linarith only [h₀.trans (offset_budget hB hp), hz, sq_nonneg (r-2 * (p : ℝ) * B),
    mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg p)]

lemma bernoulli {p : ℕ} (hz : 0 < 1 + z)
    (hl : 1 / 2 ≤ 1 + (p : ℝ) * z) :
    ((1 + z) ^ p)⁻¹ ≤ 1-(p : ℝ) * z + 2 * ((p : ℝ) * z) ^ 2 := by
  have ht : 0 < 1 + (p : ℝ) * z := by linarith only [hl]
  calc
    _ ≤ (1 + (p : ℝ) * z)⁻¹ := by
      rw [← one_div,← one_div]
      exact one_div_le_one_div_of_le ht (one_add_mul_le_pow (by linarith only [hz]) p)
    _ = 1-(p : ℝ) * z + ((p : ℝ) * z) ^ 2 / (1 + (p : ℝ) * z) := by
      field_simp
      ring
    _ ≤ _ := by
      apply add_le_add_right
      rw [div_le_iff₀ ht]
      linarith only [mul_le_mul_of_nonneg_left hl (sq_nonneg ((p : ℝ) * z))]

theorem reciprocal_jump (hz : 0 < Z) (hd : 0 < Z + δ)
    (hl : Z / 2 ≤ Z + (p : ℝ) * δ) :
    ((Z + δ) ^ p)⁻¹ ≤ (Z ^ p)⁻¹ *
      (1-((p : ℝ) / Z) * δ + 2 * ((p : ℝ) / Z) ^ 2 * δ ^ 2) := by
  have hx : Z * (1 + δ / Z) = Z + δ := by field_simp
  have hy : Z * (1 + (p : ℝ) * (δ / Z)) = Z + (p : ℝ) * δ := by field_simp
  have ha : 0 < 1 + δ / Z := pos_of_mul_pos_right (hx.symm ▸ hd) hz.le
  have hb : 1 / 2 ≤ 1 + (p : ℝ) * (δ / Z) := by
    apply le_of_mul_le_mul_left _ hz
    linarith only [hy, hl]
  rw [← hx, mul_pow, mul_inv]
  refine mul_le_mul_of_nonneg_left ((bernoulli ha hb).trans_eq ?_) (by positivity)
  ring

end Twenty

end

-- SmallBallMean.lean
section

/-! # One-step decrease of the inverse-power potential -/
namespace Twenty
open Finset
variable {A : Type*} [Fintype A] {p : ℕ} {Z M Q r B : ℝ}

theorem drift_budget (hz : 0 < Z) (hm : 2 / 5 ≤ M) (hq : 5 * (p : ℝ) * Q ≤ Z) :
    1-((p : ℝ) / Z) * M + 2 * ((p : ℝ) / Z) ^ 2 * Q ≤ 1 := by
  have h : (p : ℝ) / Z * (2 * Q) ≤ M := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hz]
    linarith only [hq, hz, mul_le_mul_of_nonneg_right hm hz.le]
  linarith only [mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (p : ℝ) / Z)]

theorem second_budget (hB : 1 ≤ B) (hp : 1 ≤ p) (hz : r ^ 2 + offset B p ≤ Z)
    {D : ℝ} (hd : D ≤ r ^ 2 / (50 * p))
    (hq : Q ≤ 8 * D + 2 * (B ^ 2 + 1) ^ 2) :
    5 * (p : ℝ) * Q ≤ Z := by
  have hp' : (1 : ℝ) ≤ p := by exact_mod_cast hp
  rw [le_div_iff₀ (by positivity)] at hd
  have h : (p : ℝ) ≤ (p : ℝ) ^ 2 := by nlinarith only [hp']
  linarith only [hd, hz, offset_budget hB hp, sq_nonneg r,
    mul_le_mul_of_nonneg_left h (sq_nonneg (B ^ 2 + 1)),
    mul_le_mul_of_nonneg_left hq (Nat.cast_nonneg p)]

theorem mean_jump (w Δ : A → ℝ) (hw : ∀ a, 0 ≤ w a) (ht : ∑ a, w a = 1)
    (hz : 0 < Z)
    (hd : ∀ a, w a ≠ 0 → 0 < Z + Δ a)
    (hl : ∀ a, w a ≠ 0 → Z / 2 ≤ Z + (p : ℝ) * Δ a)
    (hm : 2 / 5 ≤ ∑ a, w a * Δ a) (hq : 5 * (p : ℝ) * (∑ a, w a * (Δ a) ^ 2) ≤ Z) :
    (∑ a, w a * ((Z + Δ a) ^ p)⁻¹) ≤ (Z ^ p)⁻¹ := by
  let t := (p : ℝ) / Z
  have hu (a : A) : w a * ((Z + Δ a) ^ p)⁻¹ ≤ (Z ^ p)⁻¹ *
      (w a - t * (w a * Δ a) + (2 * t ^ 2) * (w a * (Δ a) ^ 2)) := by
    by_cases ha : w a = 0
    · simp [ha]
    refine (mul_le_mul_of_nonneg_left
      (reciprocal_jump hz (hd _ ha) (hl _ ha)) (hw a)).trans_eq ?_
    unfold t
    ring
  apply (sum_le_sum (s := univ) fun a _ => hu a).trans
  rw [← mul_sum, sum_add_distrib, sum_sub_distrib,← mul_sum,← mul_sum, ht]
  exact mul_le_of_le_one_right (by positivity) (drift_budget hz hm hq)

end Twenty

end

-- SmallBallMoments.lean
section

/-! # First and second moments of an energy increment -/
namespace Twenty
open Finset
open scoped RealInnerProductSpace
noncomputable section

variable {A E : Type*} [Fintype A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {p m : ℕ} {B : ℝ}

/-- The jump given by `2*⟪x, y⟫ + ‖y‖^2 - 1 / 2`. -/
def jump (x y : E) : ℝ := 2*⟪x, y⟫ + ‖y‖^2 - 1 / 2

theorem jump_energy (x y : E) (O : E ≃ₗᵢ[ℝ] E) :
    ‖x + O y‖^2 = ‖x‖^2 + jump (O.symm x) y + 1 / 2 := by
  have he : ⟪O.symm x, y⟫ = ⟪x, O y⟫ := by
    rw [← O.inner_map_map, O.apply_symm_apply]
  rw [norm_add_sq_real, O.norm_map, jump, he]
  ring

theorem jump_lower (x y : E) (hy : ‖y‖ ≤ B) :
    -(2*‖x‖*B + 1 / 2) ≤ jump x y := by
  have h := (abs_le.mp (abs_real_inner_le_norm x y)).1
  unfold jump
  linarith only [h, mul_le_mul_of_nonneg_left hy (norm_nonneg x), sq_nonneg ‖y‖]

theorem jump_upper (x y : E) (hy : ‖y‖ ≤ B) :
    jump x y ^ 2 ≤ 8*⟪x, y⟫^2 + 2 * (B ^ 2 + 1) ^ 2 := by
  have h : |‖y‖^2 - 1 / 2| ≤ B ^ 2 + 1 := by
    rw [abs_le]
    constructor
    · linarith only [sq_nonneg B, sq_nonneg ‖y‖]
    · linarith only [pow_le_pow_left₀ (norm_nonneg y) hy 2]
  have hh := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs] at hh
  unfold jump
  linarith only [hh, sq_nonneg (2*⟪x, y⟫ - (‖y‖^2-1 / 2))]

theorem mean_lower (w : A → ℝ) (Y : A → E) (x : E) (ht : ∑ a, w a = 1)
    (hx : ‖x‖ ≤ 2 * (m : ℝ) * B)
    (hm : (m : ℝ) * B * ‖∑ a, w a • Y a‖ ≤ 1 / 10)
    (hv : 3 / 2 ≤ ∑ a, w a * ‖Y a‖ ^ 2) :
    2 / 5 ≤ ∑ a, w a * jump x (Y a) := by
  let M := ∑ a, w a • Y a
  have hi := (abs_le.mp (abs_real_inner_le_norm x M)).1
  have h : -(2 / 10 : ℝ) ≤ ⟪x, M⟫ := by
    have hhm : (m : ℝ) * B*‖M‖ ≤ 1 / 10 := hm
    linarith only [hi, hhm, mul_le_mul_of_nonneg_right hx (norm_nonneg M)]
  have he (a : A) : w a * jump x (Y a) =
      2*⟪x, w a • Y a⟫ + w a * ‖Y a‖^2 - w a * (1 / 2) := by
    rw [jump, real_inner_smul_right]
    ring
  simp only [he, sum_sub_distrib, sum_add_distrib,← mul_sum,← inner_sum,← sum_mul, ht]
  unfold M at h
  linarith only [h, hv]

theorem mean_upper (w : A → ℝ) (Y : A → E) (x : E)
    (hw : ∀ a, 0 ≤ w a) (ht : ∑ a, w a = 1)
    (hb : ∀ a, w a ≠ 0 → ‖Y a‖ ≤ B) :
    (∑ a, w a * (jump x (Y a)) ^ 2) ≤
      8 * (∑ a, w a * ⟪x, Y a⟫^2) + 2 * (B ^ 2 + 1) ^ 2 := by
  have h (a : A) :
      w a * (jump x (Y a)) ^ 2 ≤ 8 * (w a * ⟪x, Y a⟫^2) + w a * (2 * (B ^ 2 + 1) ^ 2) := by
    by_cases ha : w a = 0
    · simp [ha]
    exact (mul_le_mul_of_nonneg_left (jump_upper x (Y a) (hb _ ha)) (hw a)).trans_eq (by ring)
  have hu := sum_le_sum (s := univ) fun a _ => h a
  rw [sum_add_distrib,← mul_sum,← sum_mul, ht, one_mul] at hu
  exact hu

end
end Twenty

end

-- SmallBallStep.lean
section

/-! # Conditional estimate after an arbitrary history

The rotation can depend on the past. It is fixed when taking the
expectation in this lemma.
-/
namespace Twenty
open Finset
open scoped RealInnerProductSpace
noncomputable section

variable {A E : Type*} [Fintype A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {w : A → ℝ} {Y : A → E} {p m : ℕ} {B : ℝ}

/-- The hyp data used by `Twenty`, carrying `nn`, `total`, `p_pos`, `B_pos`, `bounded`. -/
structure Hyp (w : A → ℝ) (Y : A → E) (m p : ℕ) (B : ℝ) : Prop where
  nn : ∀ a, 0 ≤ w a
  total : ∑ a, w a = 1
  p_pos : 1 ≤ p
  B_pos : 1 ≤ B
  bounded : ∀ a, w a ≠ 0 → ‖Y a‖ ≤ B
  drift : (m : ℝ) * B* ‖∑ a, w a • Y a‖ ≤ 1 / 10
  variance : 3 / 2 ≤ ∑ a, w a * ‖Y a‖^2
  direction : ∀ x : E, (∑ a, w a * ⟪x, Y a⟫^2) ≤ ‖x‖^2 / (50 * p)

/-- k is the number of letters yet to be read. -/
def energy (B : ℝ) (p k : ℕ) (x : E) := ‖x‖^2 + offset B p + (k : ℝ) / 2
/-- The potential given by `((energy B p k x) ^ p)⁻¹`. -/
def potential (B : ℝ) (p k : ℕ) (x : E) := ((energy B p k x) ^ p)⁻¹

omit [InnerProductSpace ℝ E] in
theorem energy_pos (hB : 1 ≤ B) (hp : 1 ≤ p) (k : ℕ) (x : E) :
    0 < energy B p k x := by
  have := offset_pos hB hp
  unfold energy
  positivity

theorem energy_step (B : ℝ) (p k : ℕ) (x y : E) (O : E ≃ₗᵢ[ℝ] E) :
    energy B p k (x + O y) = energy B p (k + 1) x + jump (O.symm x) y := by
  unfold energy
  rw [jump_energy, Nat.cast_add, Nat.cast_one]
  ring

theorem step (h : Hyp w Y m p B) (k : ℕ) (x : E) (O : E ≃ₗᵢ[ℝ] E)
    (hx : ‖x‖ ≤ 2 * (m : ℝ) * B) :
    (∑ a, w a * potential B p k (x + O (Y a))) ≤ potential B p (k + 1) x := by
  let Z := energy B p (k + 1) x
  have hpos := energy_pos h.B_pos h.p_pos (k + 1) x
  have hz : ‖O.symm x‖^2 + offset B p ≤ Z := by
    rw [O.symm.norm_map]
    exact le_add_of_nonneg_right (by positivity)
  have hx' : ‖O.symm x‖ ≤ 2 * (m : ℝ) * B := by rwa [O.symm.norm_map]
  unfold potential
  simp_rw [energy_step]
  refine mean_jump w (fun a => jump (O.symm x) (Y a)) h.nn h.total hpos ?_ ?_
    (mean_lower w Y _ h.total hx' h.drift h.variance)
    (second_budget h.B_pos h.p_pos hz (h.direction _) (mean_upper w Y _ h.nn h.total h.bounded))
  · intro a _
    rw [← energy_step]
    exact energy_pos h.B_pos h.p_pos _ _
  · intro a ha
    exact shift_lower h.B_pos h.p_pos hz (jump_lower _ _ (h.bounded a ha))

end
end Twenty

end

-- SmallBallIterate.lean
section

/-! # Iteration on independent letters -/
namespace Twenty
open Finset Five
variable {A E : Type*} [Fintype A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {w : A → ℝ} {Y : A → E} {p m : ℕ} {B : ℝ}
    {X : ∀ j : ℕ, (Fin j → A) → E}

theorem radius (h : Hyp w Y m p B) (h₀ : ∀ q, X 0 q = 0)
    (hX : Predictable Y X m) {j : ℕ} (hj : j ≤ m) (q : Fin j → A)
    (hq : trials w q ≠ 0) : ‖X j q‖ ≤ (j : ℝ) * B := by
  induction j with
  | zero => simp [h₀]
  | succ j ih =>
    obtain ⟨⟨a, q⟩, rfl⟩ := (Fin.snocEquiv (fun _ : Fin (j + 1) => A)).surjective q
    change trials w (extend q a) ≠ 0 at hq
    rw [weight_extend] at hq
    have hq₁ := left_ne_zero_of_mul hq
    have ha := right_ne_zero_of_mul hq
    obtain ⟨O, hO⟩ := hX j hj q
    change ‖X (j + 1) (extend q a)‖ ≤ _
    rw [hO, Nat.cast_succ, add_mul, one_mul]
    apply le_trans (norm_add_le _ _)
    rw [O.norm_map]
    exact add_le_add (ih (by omega) q hq₁) (h.bounded a ha)

/-- Center the event at any point in the reachable ball. This allows a
direct estimate on each fibre of an encoding, with no symmetry assumption. -/
theorem mean_potential (h : Hyp w Y m p B) (h₀ : ∀ q, X 0 q = 0)
    (hX : Predictable Y X m) (c : E) (hc : ‖c‖ ≤ (m : ℝ) * B) (j : ℕ) (hj : j ≤ m) :
    (∑ q, trials w q * potential B p (m-j) (X j q - c)) ≤ potential B p m (0 : E) := by
  induction j with
  | zero =>
    simp_rw [h₀, Nat.sub_zero]
    rw [← sum_mul, trials_total w h.total, one_mul]
    have hle : energy B p m (0 : E) ≤ energy B p m (0-c) := by
      unfold energy
      rw [norm_zero]
      exact add_le_add_left (add_le_add_left (pow_le_pow_left₀ le_rfl (norm_nonneg _) 2) _) _
    unfold potential
    rw [← one_div,← one_div]
    exact one_div_le_one_div_of_le (pow_pos (energy_pos h.B_pos h.p_pos m (0 : E)) p)
      (pow_le_pow_left₀ (energy_pos h.B_pos h.p_pos m (0 : E)).le hle p)
  | succ j ih =>
    rw [condition_last w (fun q => potential B p (m-(j + 1)) (X (j + 1) q - c))]
    refine le_trans ?_ (ih (by omega))
    refine sum_le_sum fun q _ => ?_
    by_cases hq : trials w q = 0
    · simp [hq]
    obtain ⟨O, hO⟩ := hX j hj q
    have hx : ‖X j q‖ ≤ (m : ℝ) * B := (radius h h₀ hX (by omega) q hq).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) (zero_le_one.trans h.B_pos))
    apply mul_le_mul_of_nonneg_left _ (trials_nn w h.nn q)
    have hu : ‖X j q - c‖ ≤ 2 * (m : ℝ) * B := by
      linarith only [norm_sub_le (X j q) c, hx, hc]
    have he (a) : X (j + 1) (extend q a) - c = X j q - c + O (Y a) := by
      rw [hO, add_sub_right_comm]
    simp_rw [he]
    rw [show m-j = m-(j + 1) + 1 by omega]
    exact step h _ _ O hu

end Twenty

end

-- SmallBallConclusion.lean
section

/-! # Lemma 20. Anti-concentration under predictable rotations

There is no dimension restriction. Letter weights can vanish, and the
jump bound only applies to letters of positive probability. The result
also holds for a word of length zero.
-/
namespace Twenty
open Finset Five
open scoped RealInnerProductSpace
variable {A E : Type*} [Fintype A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {w : A → ℝ} {Y : A → E} {p m : ℕ} {B : ℝ}
    {X : ∀ j : ℕ, (Fin j → A) → E}

omit [InnerProductSpace ℝ E] in
lemma terminal (hB : 1 ≤ B) (hp : 1 ≤ p) (x : E) (hx : ‖x‖ ≤ 1) :
    1 ≤ (offset B p + 1) ^ p * potential B p 0 x := by
  have h : energy B p 0 x ≤ offset B p + 1 := by
    unfold energy
    rw [Nat.cast_zero, zero_div, add_zero, add_comm]
    exact add_le_add_right ((pow_le_pow_left₀ (norm_nonneg x) hx 2).trans_eq (one_pow _)) _
  have he := energy_pos hB hp 0 x
  rw [potential,← div_eq_mul_inv, one_le_div (pow_pos he p)]
  exact pow_le_pow_left₀ he.le h p

theorem small_ball_center (h : Hyp w Y m p B) (h₀ : ∀ q, X 0 q = 0)
    (hX : Twenty.Predictable Y X m) (c : E) (hc : ‖c‖ ≤ (m : ℝ) * B) :
    (∑ q, if ‖X m q - c‖ ≤ 1 then trials w q else 0) ≤
      ((offset B p + 1) / (offset B p + (m : ℝ) / 2)) ^ p := by
  let C := (offset B p + 1) ^ p
  have hpos := offset_pos h.B_pos h.p_pos
  have hC : 0 ≤ C := by unfold C; positivity
  have hq (q : Fin m → A) : (if ‖X m q - c‖ ≤ 1 then trials w q else 0) ≤
      C * (trials w q * potential B p 0 (X m q - c)) := by
    have hw := trials_nn w h.nn q
    split
    · rename_i hx
      rw [mul_left_comm]
      exact le_mul_of_one_le_right hw (terminal h.B_pos h.p_pos _ hx)
    · have := energy_pos h.B_pos h.p_pos 0 (X m q - c)
      unfold potential
      positivity
  have hsum := mean_potential h h₀ hX c hc m le_rfl
  rw [Nat.sub_self] at hsum
  refine (sum_le_sum (s := univ) fun q _ => hq q).trans ?_
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left hsum hC).trans_eq ?_
  rw [div_pow, div_eq_mul_inv]
  simp [C, potential, energy]

end Twenty

end

-- SmallBallEncoding.lean
section

/-! # Direct counting by fibres of an endpoint map

An encoding of an independent word must have many possible values
if the endpoint vectors in each fibre lie within distance one of
one another. The letter law need not be symmetric.
-/
namespace Twenty
open Finset Five
variable {A E K : Type*} [Fintype A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [DecidableEq K] {w : A → ℝ} {Y : A → E} {p m : ℕ} {B : ℝ}
    {X : ∀ j : ℕ, (Fin j → A) → E}

theorem fibre_prob (h : Hyp w Y m p B) (h₀ : ∀ q, X 0 q = 0)
    (hX : Twenty.Predictable Y X m)
    (F : (Fin m → A) → K)
    (hd : ∀ q r, trials w q ≠ 0 → trials w r ≠ 0 → F q = F r → ‖X m q - X m r‖ ≤ 1)
    (k : K) :
    (∑ q, if F q = k then trials w q else 0) ≤
      ((offset B p + 1) / (offset B p + (m : ℝ) / 2)) ^ p := by
  by_cases hk : ∃ r, trials w r ≠ 0 ∧ F r = k
  · obtain ⟨r, hr, rfl⟩ := hk
    have hu := small_ball_center h h₀ hX (X m r) (radius h h₀ hX le_rfl r hr)
    refine le_trans (sum_le_sum ?_) hu
    intro q _
    split
    · rename_i hq
      by_cases hw : trials w q = 0
      · simp [hw]
      rw [ite_eq_left (hd q r hw hr hq)]
    · split
      · exact trials_nn _ h.nn _
      · exact le_rfl
  · have hz (q) : (if F q = k then trials w q else 0) = 0 := by
      split
      · rename_i hq
        exact Classical.byContradiction fun he => hk ⟨q, he, hq⟩
      · rfl
    simp_rw [hz, sum_const_zero]
    have := offset_pos h.B_pos h.p_pos
    positivity

omit [DecidableEq K] in
theorem encoding_card (h : Hyp w Y m p B) (h₀ : ∀ q, X 0 q = 0)
    (hX : Twenty.Predictable Y X m)
    (T : Finset K) (F : (Fin m → A) → K)
    (hs : ∀ q, trials w q ≠ 0 → F q ∈ T)
    (hd : ∀ q r, trials w q ≠ 0 → trials w r ≠ 0 → F q = F r → ‖X m q - X m r‖ ≤ 1) :
    ((offset B p + (m : ℝ) / 2) / (offset B p + 1)) ^ p ≤ (T.card : ℝ) := by
  classical
  have hm := sum_le_sum (s := T) fun k _ => fibre_prob h h₀ hX F hd k
  rw [sum_comm, sum_const, nsmul_eq_mul] at hm
  have he (q) : (∑ k ∈ T, if F q = k then trials w q else 0) = trials w q := by
    rw [sum_ite_eq]
    split
    · rfl
    · rename_i hq
      exact (not_ne_iff.mp fun hu => hq (hs _ hu)).symm
  simp_rw [he, trials_total w h.total] at hm
  have hu := offset_pos h.B_pos h.p_pos
  have hx : 0 < ((offset B p + 1) / (offset B p + (m : ℝ) / 2)) ^ p := by positivity
  refine le_of_mul_le_mul_right (le_trans ?_ hm) hx
  have heq : ((offset B p + (m : ℝ) / 2) / (offset B p + 1)) *
      ((offset B p + 1) / (offset B p + (m : ℝ) / 2)) = 1 := by
    field_simp
  rw [← mul_pow, heq, one_pow]

end Twenty

end

-- SmallBallBudget.lean
section

/-! # The parameters in the small-norm branch of Proposition 19 -/
namespace Twenty
open Real
variable {n T p : ℕ} {R B : ℝ}

theorem block_bound (hn : 2 ≤ n) (hT : 10 ≤ (T : ℝ)) (ht : (n : ℝ) ^ 6 ≤ T)
    (hp : 1 ≤ p) (hu : 200 * (p : ℝ) ≤ n)
    (hb : B = 2 * (n : ℝ) ^ 2 * sqrt T) :
    1 ≤ B ∧ B ≤ T ∧ offset B p ≤ (T : ℝ) ^ 4 := by
  have ht' : 0 ≤ (T : ℝ) := Nat.cast_nonneg _
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hp' : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have h₁ : 1 ≤ B := by
    rw [hb]
    refine one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hn')) ?_
    exact (le_sqrt (by norm_num) ht').mpr (by linarith only [hT])
  have h₂ : 100 * B * p ≤ (T : ℝ) := by
    have hc : (n : ℝ) ^ 3 ≤ sqrt T :=
      (le_sqrt (by positivity) ht').mpr (by rw [← pow_mul]; exact ht)
    calc
      _ = (200 * (p : ℝ)) * ((n : ℝ) ^ 2 * sqrt T) := by rw [hb]; ring
      _ ≤ (n : ℝ) * ((n : ℝ) ^ 2 * sqrt T) := mul_le_mul_of_nonneg_right hu (by positivity)
      _ = (n : ℝ) ^ 3 * sqrt T := by ring
      _ ≤ sqrt T * sqrt T := mul_le_mul_of_nonneg_right hc (sqrt_nonneg _)
      _ = _ := mul_self_sqrt ht'
  refine ⟨h₁,?_, pow_le_pow_left₀ (by positivity) h₂ 4⟩
  have h₃ := mul_le_mul_of_nonneg_left hp' (zero_le_one.trans h₁)
  linarith only [h₁, h₂, h₃]

end Twenty

end

-- SmallBallLog.lean
section

/-! # Converting the small-ball ratio to logarithmic growth -/
namespace Twenty
open Real
variable {T p n : ℕ} {u R : ℝ}

theorem ratio_lower (ht : 10 ≤ (T : ℝ)) (hu : u ≤ (T : ℝ) ^ 4) (hp : 0 ≤ u) :
    (T : ℝ) ^ 2 ≤ (u + ((T ^ 10 : ℕ) : ℝ) / 2) / (u + 1) := by
  have h₁ : (1 : ℝ) ≤ T := by linarith only [ht]
  rw [Nat.cast_pow, le_div_iff₀ (by positivity)]
  have h₂ := mul_le_mul_of_nonneg_left hu (sq_nonneg (T : ℝ))
  have h₃ := mul_le_mul_of_nonneg_right ht (pow_nonneg (Nat.cast_nonneg (α:=ℝ) T) 6)
  linarith only [h₂, h₃, hp, pow_le_pow_right₀ h₁ (by decide : 2 ≤ 6),
    pow_le_pow_right₀ h₁ (by decide : 7 ≤ 10), pow_nonneg (Nat.cast_nonneg (α:=ℝ) T) 6]

end Twenty

end

-- WalkEnergy.lean
section

/-! # A short walk supplies an almost harmonic displacement

We iterate lazy averaging. Its Dirichlet energy decreases by at least
half the squared drift. This gives the vector we need without a spectral
decomposition of the regular representation.
-/
namespace Walk
open Finset
open scoped RealInnerProductSpace
noncomputable section

variable {A E : Type*} [Fintype A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The kernel data used by `Walk`, carrying `w`, `nn`, `total`, `rot`, `rev`. -/
structure Kernel (A E : Type*) [Fintype A] [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  /-- The `w` component of `Kernel`, of type `A → ℝ`. -/
  w : A → ℝ
  nn : ∀ a, 0 ≤ w a
  total : ∑ a, w a = 1
  /-- The rot component of `Kernel`, of type `A → E ≃ₗᵢ[ℝ] E`. -/
  rot : A → E ≃ₗᵢ[ℝ] E
  /-- The rev component of `Kernel`, of type `A ≃ A`. -/
  rev : A ≃ A
  back : ∀ a, rot (rev a) = (rot a).symm
  even : ∀ a, w (rev a) = w a

namespace Kernel
variable (K : Kernel A E)

/-- The sum over `a` of `K.w a • (K.rot a x - x)`. -/
def drift (x : E) := ∑ a, K.w a • (K.rot a x - x)
/-- The energy given by `-⟪x, K.drift x⟫`. -/
def energy (x : E) : ℝ := -⟪x, K.drift x⟫
/-- The step given by `x + (1 / 2 : ℝ) • K.drift x`. -/
def step (x : E) := x + (1 / 2 : ℝ) • K.drift x

theorem symmetric (x y : E) : ⟪x, K.drift y⟫ = ⟪y, K.drift x⟫ := by
  unfold drift
  rw [inner_sum, inner_sum,← Equiv.sum_comp K.rev]
  refine sum_congr rfl fun a _ => ?_
  rw [K.back, K.even, real_inner_smul_right, real_inner_smul_right,
    inner_sub_right, inner_sub_right,← (K.rot a).inner_map_map x ((K.rot a).symm y),
    (K.rot a).apply_symm_apply, real_inner_comm y (K.rot a x), real_inner_comm x y]

theorem squared (x : E) :
    (∑ a, K.w a * ‖K.rot a x - x‖^2) = 2 * K.energy x := by
  unfold energy drift
  rw [inner_sum,← sum_neg_distrib, mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [norm_sub_sq_real, (K.rot a).norm_map, real_inner_smul_right, inner_sub_right,
    real_inner_self_eq_norm_sq, real_inner_comm x (K.rot a x)]
  ring

theorem nonneg (x : E) : 0 ≤ K.energy x := by
  have h := sum_nonneg (s := univ) fun a _ =>
    mul_nonneg (K.nn a) (sq_nonneg ‖K.rot a x - x‖)
  rw [K.squared] at h
  linarith only [h]

theorem upper (x : E) : K.energy x ≤ 2*‖x‖^2 := by
  have h (a : A) : ‖K.rot a x - x‖^2 ≤ 4*‖x‖^2 := by
    have h' := norm_sub_le (K.rot a x) x
    rw [(K.rot a).norm_map] at h'
    exact (pow_le_pow_left₀ (norm_nonneg _) h' 2).trans_eq (by ring)
  have hh := sum_le_sum (s := univ) fun a _ => mul_le_mul_of_nonneg_left (h a) (K.nn a)
  rw [K.squared,← sum_mul, K.total, one_mul] at hh
  linarith only [hh]

theorem drift_add (x y : E) : K.drift (x + y) = K.drift x + K.drift y := by
  unfold drift
  rw [← sum_add_distrib]
  refine sum_congr rfl fun a _ => ?_
  rw [map_add,← smul_add, add_sub_add_comm]

theorem drift_smul (c : ℝ) (x : E) : K.drift (c • x) = c • K.drift x := by
  unfold drift
  rw [smul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [map_smul,← smul_sub, smul_comm]

theorem descent (x : E) : K.energy (K.step x) ≤ K.energy x - ‖K.drift x‖^2 / 2 := by
  have h := K.upper (K.drift x)
  unfold energy at *
  unfold step
  rw [K.drift_add, K.drift_smul, inner_add_left, inner_add_right, inner_add_right,
    real_inner_smul_left, real_inner_smul_left, real_inner_smul_right, real_inner_smul_right,
    K.symmetric x (K.drift x), real_inner_self_eq_norm_sq]
  linarith only [h]

end Kernel
end
end Walk

end

-- WalkDecay.lean
section

/-! # Slow decay implies a small normalized drift -/
namespace Walk.Kernel
open Real
variable {A E : Type*} [Fintype A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable (K : Kernel A E)

theorem slow {T : ℕ} (ht : 0 < T) (v : E) (hv : ‖v‖ = 1)
    (hl : 2 * exp (-(T : ℝ) / 2) < K.energy (K.step^[T ^ 40] v)) :
    ∃ x, 0 < K.energy x ∧ ‖K.drift x‖^2 * (T : ℝ) ^ 39 ≤ K.energy x := by
  have ht' : (0 : ℝ) < T := by exact_mod_cast ht
  let c := (2 * (T : ℝ) ^ 39)⁻¹
  by_contra! hf
  have bound (x : E) : K.energy (K.step x) ≤ K.energy x * exp (-c) := by
    have hs : K.energy x ≤ ‖K.drift x‖^2 * (T : ℝ) ^ 39 := by
      rcases (K.nonneg x).eq_or_lt with h|h
      · rw [← h]
        positivity
      · exact (hf x h).le
    have hd : K.energy x * c ≤ ‖K.drift x‖^2 / 2 := by
      unfold c
      rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
      linarith only [hs]
    refine (K.descent x).trans ?_
    linarith only [hd, mul_le_mul_of_nonneg_left (add_one_le_exp (-c)) (K.nonneg x)]
  have total (j : ℕ) : K.energy (K.step^[j] v) ≤ 2 * exp (j * (-c)) := by
    induction j with
    | zero => simpa [hv] using K.upper v
    | succ j ih =>
      rw [Function.iterate_succ_apply', Nat.cast_succ, add_mul, one_mul, exp_add,← mul_assoc]
      exact (bound _).trans (mul_le_mul_of_nonneg_right ih (exp_pos _).le)
  have he : (↑(T ^ 40 : ℕ) : ℝ) * (-c) = -(T : ℝ) / 2 := by
    unfold c
    rw [Nat.cast_pow]
    field_simp
  have hu := total (T ^ 40)
  rw [he] at hu
  exact hl.not_ge hu

end Walk.Kernel

end

-- WalkRegular.lean
section

/-! # The lazy walk in the real regular representation -/
namespace Walk
open Finset Equiv WordBall
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The real Euclidean space indexed by permutations of the vertex type. -/
abbrev Space (V : Type*) := EuclideanSpace ℝ (Perm V)

/-- The regular given by `LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.mulLeft g)`. -/
def regular (g : Perm V) : Space V ≃ₗᵢ[ℝ] Space V :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.mulLeft g)

lemma regular_apply (g : Perm V) (v : Space V) (x : Perm V) :
    regular g v x = v (g⁻¹ * x) := rfl

lemma regular_mul (g h : Perm V) (v : Space V) :
    regular (g * h) v = regular g (regular h v) := by
  ext x
  simp only [regular_apply, mul_inv_rev, mul_assoc]

lemma regular_inv (g : Perm V) : regular g⁻¹ = (regular g).symm := by
  apply LinearIsometryEquiv.ext
  intro v
  apply (regular g).injective
  rw [← regular_mul, mul_inv_cancel, (regular g).apply_symm_apply]
  ext x
  simp [regular_apply]

variable {S : Finset (Perm V)}

/-- The numerical reverse used in the walk estimate. -/
def reverse (hs : ∀ g ∈ S, g⁻¹ ∈ S) : S ≃ S where
  toFun g := ⟨g.val⁻¹, hs g.val g.property⟩
  invFun g := ⟨g.val⁻¹, hs g.val g.property⟩
  left_inv _ := Subtype.ext (inv_inv _)
  right_inv _ := Subtype.ext (inv_inv _)

/-- The numerical simple used in the walk estimate. -/
def simple (hs : ∀ g ∈ S, g⁻¹ ∈ S) (hp : 0 < S.card) :
    Kernel S (Space V) where
  w _ := (S.card : ℝ)⁻¹
  nn _ := by positivity
  total := by simp [Nat.ne_of_gt hp]
  rot a := regular a.val
  rev := reverse hs
  back g := regular_inv g.val
  even _ := rfl

variable (hs : ∀ g ∈ S, g⁻¹ ∈ S) (hp : 0 < S.card)

lemma step_apply (v : Space V) (x : Perm V) :
    (simple hs hp).step v x =
      v x + (1 / 2 : ℝ) * ∑ a : S, (S.card : ℝ)⁻¹ * (v (a.val⁻¹ * x) - v x) := by
  let L : Space V →ₗ[ℝ] ℝ := PiLp.projₗ 2 (fun _ => ℝ) x
  change L ((simple hs hp).step v) = _
  rw [Kernel.step, map_add, map_smul, Kernel.drift, map_sum]
  simp only [map_smul, map_sub]
  rfl

lemma step_mass (v : Space V) :
    ∑ x, (simple hs hp).step v x = ∑ x, v x := by
  simp only [step_apply]
  rw [sum_add_distrib,← mul_sum]
  rw [sum_comm (f := fun x (a : S) => (S.card : ℝ)⁻¹ * (v (a.val⁻¹ * x) - v x))]
  have h (a : S) : ∑ x, (S.card : ℝ)⁻¹ * (v (a.val⁻¹ * x) - v x) = 0 := by
    have he : ∑ x, v (a.val⁻¹ * x) = ∑ x, v x := Equiv.sum_comp (Equiv.mulLeft a.val⁻¹) v
    rw [← mul_sum, sum_sub_distrib, he, sub_self, mul_zero]
  simp [h]

/-- The density given by `((simple hs hp).step) ^[j] (PiLp.single 2 1 1)`. -/
def density (j : ℕ) : Space V :=
  ((simple hs hp).step) ^[j] (PiLp.single 2 1 1)

theorem density_mass (j : ℕ) : ∑ x, density hs hp j x = 1 := by
  induction j with
  | zero => simp [density, PiLp.single_apply]
  | succ j ih =>
    unfold density
    rw [Function.iterate_succ_apply', step_mass]
    exact ih

lemma letter_mem {a : Perm V} (ha : a ∈ S) : a ∈ ball S 1 := by
  exact mem_ball.mpr ⟨[a], by simp [ha]⟩

theorem density_zero (j : ℕ) (x : Perm V) (hx : x ∉ ball S j) :
    density hs hp j x = 0 := by
  induction j generalizing x with
  | zero =>
    have h : x ≠ 1 := fun h => hx (h.symm ▸ one_mem S 0)
    simp [density, h]
  | succ j ih =>
    have hz := ih x fun h => hx (ball_mono (Nat.le_succ _) h)
    have ha (a : S) : density hs hp j (a.val⁻¹ * x) = 0 := by
      apply ih
      intro h
      have hh := WordBall.mul_mem (letter_mem a.property) h
      rw [mul_inv_cancel_left, add_comm] at hh
      exact hx hh
    have he : density hs hp (j + 1) = (simple hs hp).step (density hs hp j) :=
      Function.iterate_succ_apply' _ _ _
    rw [he, step_apply]
    simp [hz, ha]

end
end Walk

end

-- WalkLower.lean
section

/-! # A missed point prevents arbitrarily fast decay

The mass of the lazy walk is one and its support stays in the current
ball. If a point y of the group is missed, the value at any other point
is bounded by comparing it with y along a path of length at most n!.
-/
namespace Walk
open Finset Equiv WordBall Real
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {S : Finset (Perm V)}
    (hs : ∀ g ∈ S, g⁻¹ ∈ S) (hp : 0 < S.card)

theorem letter_square (v : Space V) (a : S) :
    ‖regular a.val v - v‖^2 ≤ 2 * S.card * (simple hs hp).energy v := by
  let K := simple hs hp
  have hh := single_le_sum (f := fun g => K.w g * ‖K.rot g v - v‖^2)
    (fun g _ => mul_nonneg (K.nn g) (sq_nonneg _)) (mem_univ a)
  rw [K.squared] at hh
  have h : (0 : ℝ) < S.card := by exact_mod_cast hp
  change (S.card : ℝ)⁻¹ * ‖regular a.val v - v‖^2 ≤ _ at hh
  rw [inv_mul_le_iff₀ h] at hh
  exact hh.trans_eq (by unfold K; ring)

theorem regular_subadd (v : Space V) (x y : Perm V) :
    ‖regular (x * y) v - v‖ ≤ ‖regular x v - v‖ + ‖regular y v - v‖ := by
  rw [regular_mul, add_comm]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (regular x v) _).trans ?_
  rw [← map_sub, (regular x).norm_map]

theorem mass_lower (v : Space V) (hm : ∑ x, v x = 1)
    (hg : Subgroup.closure (S : Set (Perm V)) = alternatingGroup V)
    (hz : ∀ x, v x ≠ 0 → x ∈ alternatingGroup V)
    (y : Perm V) (hy : y ∈ alternatingGroup V) (h0 : v y = 0) :
    1 ≤ ((Fintype.card V).factorial : ℝ) ^ 4 * 2 * S.card * (simple hs hp).energy v := by
  let B := √(2 * S.card * (simple hs hp).energy v)
  have hB : B ^ 2 = 2 * S.card * (simple hs hp).energy v :=
    sq_sqrt (mul_nonneg (by positivity) ((simple hs hp).nonneg _))
  have hb : 0 ≤ B := sqrt_nonneg _
  have h1 : ‖regular (1 : Perm V) v - v‖ = 0 := by
    have h : regular 1 v = v := by ext; simp [regular_apply]
    rw [h, sub_self, norm_zero]
  have ha (x : Perm V) (hx : x ∈ S) : ‖regular x v - v‖ ≤ B := by
    have h := letter_square hs hp v ⟨x, hx⟩
    exact le_of_sq_le_sq ((show ‖regular x v - v‖^2 ≤ _ from h).trans_eq hB.symm) hb
  have hx (x : Perm V) : v x ≤ (Fintype.card V).factorial * B := by
    by_cases h : v x = 0
    · rw [h]
      positivity
    have hxy : x * y⁻¹ ∈ alternatingGroup V :=
      (alternatingGroup V).mul_mem (hz _ h) ((alternatingGroup V).inv_mem hy)
    have hu := word_bound (fun g => ‖regular g v - v‖) hb h1 (regular_subadd v)
      ha (short hs hg hxy)
    have hh := (PiLp.norm_apply_le (regular (x * y⁻¹) v - v) x).trans hu
    change ‖regular (x * y⁻¹) v x - v x‖ ≤ _ at hh
    rw [regular_apply, mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel, mul_one,
      h0, zero_sub, norm_neg, Real.norm_eq_abs] at hh
    exact (le_abs_self _).trans hh
  have hu := sum_le_sum (s := univ) fun x _ => hx x
  rw [hm, sum_const, card_univ, Fintype.card_perm, nsmul_eq_mul] at hu
  have hh := pow_le_pow_left₀ zero_le_one hu 2
  rw [one_pow, mul_pow, mul_pow, hB] at hh
  exact hh.trans_eq (by ring)

theorem lower {T : ℕ} (hn : 2 ≤ Fintype.card V) (ht : (Fintype.card V) ^ 10 ≤ T)
    (hc : S.card ≤ (Fintype.card V) ^ 3)
    (hg : Subgroup.closure (S : Set (Perm V)) = alternatingGroup V)
    (y : Perm V) (hy : y ∈ alternatingGroup V) (hy' : y ∉ ball S (T ^ 40)) :
    2 * exp (-(T : ℝ) / 2) < (simple hs hp).energy (density hs hp (T ^ 40)) := by
  have hz (x : Perm V) (hx : density hs hp (T ^ 40) x ≠ 0) : x ∈ alternatingGroup V := by
    exact in_group (r := T ^ 40) hg (by by_contra h; exact hx (density_zero hs hp _ x h))
  have h := mass_lower hs hp _ (density_mass hs hp (T ^ 40)) hg hz y hy (density_zero hs hp _ _ hy')
  exact lt_of_mul_lt_mul_left ((factorial_budget hn ht hc).trans_le h) (by positivity)

end
end Walk

end

-- WalkNormalized.lean
section

/-! # Constructing a normalized cocycle directly from a missed point -/
namespace Walk
open Finset Equiv WordBall Real
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {S : Finset (Perm V)}
    {T : ℕ} (hs : ∀ g ∈ S, g⁻¹ ∈ S) (hp : 0 < S.card)
    (v : Space V)

/-- The displacement given by `(√((simple hs hp).energy v))⁻¹ • (regular g v - v)`. -/
def displacement (g : Perm V) : Space V :=
  (√((simple hs hp).energy v))⁻¹ • (regular g v - v)

theorem displacement_add (g h : Perm V) :
    displacement hs hp v (g * h) =
      displacement hs hp v g + regular g (displacement hs hp v h) := by
  unfold displacement
  rw [regular_mul, map_smul, map_sub,← smul_add, add_comm (_ - v), sub_add_sub_cancel]

theorem displacement_sq (g : Perm V) :
    ‖displacement hs hp v g‖^2 =
      ((simple hs hp).energy v)⁻¹ * ‖regular g v - v‖^2 := by
  rw [displacement, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inv_pow,
    sq_sqrt ((simple hs hp).nonneg _)]

variable {v}

/-- The normalized data in the walk construction. -/
def normalized (hc : S.card ≤ (Fintype.card V) ^ 3) (hn : 2 ≤ Fintype.card V)
    (hv : 0 < (simple hs hp).energy v)
    (hd : ‖(simple hs hp).drift v‖ ^ 2 * (T : ℝ) ^ 39 ≤ (simple hs hp).energy v) :
    Model S (Space V) T where
  w := (simple hs hp).w
  nn := (simple hs hp).nn
  total := (simple hs hp).total
  ρ := regular
  mul := regular_mul
  b := displacement hs hp v
  zero := by
    have he : regular 1 v = v := by ext; simp [regular_apply]
    rw [displacement, he, sub_self, smul_zero]
  add := displacement_add hs hp v
  bound a := by
    have hn' : (2 : ℝ) ≤ Fintype.card V := by exact_mod_cast hn
    have hc' : (S.card : ℝ) ≤ (Fintype.card V : ℝ) ^ 3 := by exact_mod_cast hc
    apply le_of_sq_le_sq _ (by positivity)
    rw [displacement_sq, inv_mul_le_iff₀ hv]
    refine (letter_square hs hp v a).trans ?_
    rw [mul_comm _ ((simple hs hp).energy v)]
    apply mul_le_mul_of_nonneg_left _ hv.le
    have hh := mul_le_mul_of_nonneg_left hn' (show 0 ≤ (Fintype.card V : ℝ) ^ 3 by positivity)
    linarith only [hc', hh, show 0 ≤ (Fintype.card V : ℝ) ^ 3 by positivity]
  second := by
    simp_rw [displacement_sq]
    let K := simple hs hp
    calc
      _ = (K.energy v)⁻¹ * ∑ a, K.w a * ‖K.rot a v - v‖^2 := by
        rw [mul_sum]
        refine sum_congr rfl fun a _ => ?_
        exact mul_left_comm _ _ _
      _ = _ := by rw [K.squared]; unfold K; field_simp
  drift := by
    have he : ∑ a : S, (simple hs hp).w a • displacement hs hp v a.val =
        (√((simple hs hp).energy v))⁻¹ • (simple hs hp).drift v := by
      rw [Kernel.drift, smul_sum]
      refine sum_congr rfl fun a _ => ?_
      rw [displacement, smul_comm]
      rfl
    rw [he, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inv_pow,
      sq_sqrt hv.le, mul_assoc, inv_mul_le_iff₀ hv, mul_one]
    exact hd

include hs in
theorem exists_model (hn : 2 ≤ Fintype.card V) (ht : (Fintype.card V) ^ 10 ≤ T)
    (hc : S.card ≤ (Fintype.card V) ^ 3)
    (hg : Subgroup.closure (S : Set (Perm V)) = alternatingGroup V)
    (y : Perm V) (hy : y ∈ alternatingGroup V) (hy' : y ∉ ball S (T ^ 40)) :
    Nonempty (Model S (Space V) T) := by
  have hp : 0 < S.card := by
    obtain ⟨l, hl, _, rfl⟩ := mem_ball.mp (short hs hg hy)
    cases l with
    | nil => exact False.elim (hy' (one_mem _ _))
    | cons a l => exact card_pos.mpr ⟨a, hl _ List.mem_cons_self⟩
  have hl := lower hs hp hn ht hc hg y hy hy'
  have ht' : 0 < T := lt_of_lt_of_le (pow_pos (by omega) _) ht
  have hv : ‖(PiLp.single 2 1 1 : Space V)‖ = 1 := by simp
  obtain ⟨x, hx, hd⟩ := (simple hs hp).slow ht' _ hv hl
  exact ⟨normalized hs hp hc hn hx hd⟩

end
end Walk

end

-- SmallBallTailStep.lean
section

/-! # A high moment of one orthogonally rotated increment -/
namespace Twenty.Tail
open Finset
open scoped RealInnerProductSpace
noncomputable section

variable {A E : Type*} [Fintype A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {w : A → ℝ} {f : A → E} {B s : ℝ} {k : ℕ}

/-- The z given by `‖x‖^2 + s * B ^ 2`. -/
def Z (s B : ℝ) (x : E) := ‖x‖^2 + s * B ^ 2
/-- The δ given by `2*⟪x, y⟫ + ‖y‖^2`. -/
def Δ (x y : E) := 2*⟪x, y⟫ + ‖y‖^2

end
end Twenty.Tail

end

-- SmallBallTailJoint.lean
section

/-! # Joint truncation by the commutator and displacement thresholds

Use the displacement tail at the higher moment order, and the commutator
bound only on the remaining words. No independence of these tests is needed.
-/
namespace Twenty.Tail
open Finset Real
variable {I E : Type*} [Fintype I] [NormedAddCommGroup E]
    {D q c : ℝ}

theorem combine (w C : I → ℝ) (Y : I → E) (hw : ∀ i, 0 ≤ w i) (hc : 0 < c) :
    (∑ i, if C i ≤ c ∧ ‖Y i‖ ≤ q then 0 else w i * (1+‖Y i‖^2)) ≤
      (∑ i, if q < ‖Y i‖ then w i * (1 + ‖Y i‖^2) else 0) +
        (1 + q ^ 2) / c ^ 2 * (∑ i, w i * C i ^ 2) := by
  rw [mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  have hw' := hw i
  have hb : 0 ≤ (1 + q ^ 2) / c ^ 2 * (w i * C i ^ 2) := by positivity
  by_cases hy : q < ‖Y i‖
  · rw [ite_eq_right (fun h => hy.not_ge h.2), ite_eq_left hy]
    exact le_add_of_nonneg_right hb
  rw [ite_eq_right hy, zero_add]
  replace hy := le_of_not_gt hy
  by_cases hi : C i ≤ c
  · rwa [ite_eq_left ⟨hi, hy⟩]
  rw [ite_eq_right (fun h => hi h.1)]
  have hu := pow_le_pow_left₀ hc.le ((lt_of_not_ge hi).le) 2
  calc
    _ ≤ w i * (1 + q ^ 2) := mul_le_mul_of_nonneg_left
      (add_le_add_right (pow_le_pow_left₀ (norm_nonneg _) hy 2) _) hw'
    _ = (1 + q ^ 2) / c ^ 2 * (w i * c ^ 2) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu hw') (by positivity)

theorem cutoff (hd : 2 ≤ D) (hq : 0 ≤ q) (hqd : q ≤ D) :
    D ^ (-10 : ℝ) + (1 + q ^ 2) / (D ^ (-400 : ℝ)) ^ 2 * D ^ (-1999 : ℝ) ≤ D ^ (-9 : ℝ) := by
  have hd' : 1 ≤ D := by linarith only [hd]
  have hd₀ : 0 < D := zero_lt_one.trans_le hd'
  have hu : 1 + q ^ 2 ≤ D ^ (3 : ℝ) := by
    rw [show (3 : ℝ) = ↑(3 : ℕ) by norm_num, rpow_natCast]
    linarith only [pow_le_pow_left₀ hq hqd 2, one_le_pow₀ hd' (n := 2),
      mul_le_mul_of_nonneg_right hd (sq_nonneg D)]
  have h : (1 + q ^ 2) / (D ^ (-400 : ℝ)) ^ 2 * D ^ (-1999 : ℝ) ≤ D ^ (-10 : ℝ) := by
    refine (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right hu (sq_nonneg _)) (by positivity)).trans ?_
    rw [← rpow_mul_natCast hd₀.le,← rpow_sub hd₀,← rpow_add hd₀]
    exact rpow_le_rpow_of_exponent_le hd' (by norm_num)
  have h' : D * D ^ (-10 : ℝ) = D ^ (-9 : ℝ) := by
    rw [show (-9 : ℝ) = 1 + (-10 : ℝ) by norm_num, rpow_add hd₀, rpow_one]
  linarith only [h, h', mul_le_mul_of_nonneg_right hd (show 0 ≤ D ^ (-10 : ℝ) by positivity)]

theorem joint (w C : I → ℝ) (Y : I → E)
    (hd : 2 ≤ D) (hq : 0 ≤ q) (hqd : q ≤ D) (hw : ∀ i, 0 ≤ w i)
    (hc : (∑ i, w i * C i ^ 2) ≤ D ^ (-1999 : ℝ))
    (hy : (∑ i, if q < ‖Y i‖ then w i * (1 + ‖Y i‖ ^ 2) else 0) ≤ D ^ (-10 : ℝ)) :
    (∑ i, if C i ≤ D ^ (-400 : ℝ) ∧ ‖Y i‖ ≤ q then 0 else w i * (1+‖Y i‖^2)) ≤
      D ^ (-9 : ℝ) := by
  refine (combine w C Y hw (by positivity)).trans ?_
  exact (add_le_add hy (mul_le_mul_of_nonneg_left hc (by positivity))).trans (cutoff hd hq hqd)

end Twenty.Tail

end

-- RotationWordMetric.lean
section

/-! # Operator distance between rotations

Work on an arbitrary real normed space. Surjective isometries suffice,
so no compactness or eigenvalue decomposition is needed here.
-/
namespace RotationWord
noncomputable section
/-- The rot given by `E ≃ₗᵢ[ℝ] E`. -/
abbrev Rot (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] := E ≃ₗᵢ[ℝ] E

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The op given by `X.toLinearIsometry.toContinuousLinearMap`. -/
def op (X : Rot E) : E →L[ℝ] E := X.toLinearIsometry.toContinuousLinearMap

/-- The gap given by `‖op X - op Y‖`. -/
def gap (X Y : Rot E) : ℝ := ‖op X - op Y‖

lemma gap_nonneg (X Y : Rot E) : 0 ≤ gap X Y := norm_nonneg _

@[simp] lemma gap_self (X : Rot E) : gap X X = 0 := by simp [gap]

lemma gap_symm (X Y : Rot E) : gap X Y = gap Y X := norm_sub_rev _ _

lemma gap_triangle (X Y Z : Rot E) : gap X Z ≤ gap X Y + gap Y Z :=
  calc
    _ = ‖(op X - op Y) + (op Y - op Z)‖ := by rw [sub_add_sub_cancel]; rfl
    _ ≤ _ := norm_add_le _ _

lemma apply_gap (X Y : Rot E) (x : E) : ‖X x - Y x‖ ≤ gap X Y * ‖x‖ :=
  (op X - op Y).le_opNorm x

lemma gap_le {X Y : Rot E} {r : ℝ} (hr : 0 ≤ r)
    (hn : ∀ x, ‖X x - Y x‖ ≤ r * ‖x‖) : gap X Y ≤ r :=
  (op X - op Y).opNorm_le_bound hr hn

lemma rot_mul (X Y : Rot E) (x : E) : (X * Y) x = X (Y x) := rfl
lemma rot_one (x : E) : (1 : Rot E) x = x := rfl

lemma norm_difference (X : Rot E) (u v : E) : ‖X u - X v‖ = ‖u - v‖ := by
  rw [← map_sub, X.norm_map]

lemma left_le (X Y Z : Rot E) : gap (X * Y) (X * Z) ≤ gap Y Z := by
  refine gap_le (gap_nonneg _ _) fun x => ?_
  rw [rot_mul, rot_mul, norm_difference]
  exact apply_gap _ _ _

lemma right_le (X Y Z : Rot E) : gap (X * Z) (Y * Z) ≤ gap X Y := by
  refine gap_le (gap_nonneg _ _) fun x => ?_
  simpa only [rot_mul, Z.norm_map] using apply_gap X Y (Z x)

lemma gap_left (X Y Z : Rot E) : gap (X * Y) (X * Z) = gap Y Z := by
  refine le_antisymm (left_le _ _ _) ?_
  simpa only [inv_mul_cancel_left] using left_le X⁻¹ (X * Y) (X * Z)

lemma gap_right (X Y Z : Rot E) : gap (X * Z) (Y * Z) = gap X Y := by
  refine le_antisymm (right_le _ _ _) ?_
  simpa only [mul_inv_cancel_right] using right_le (X * Z) (Y * Z) Z⁻¹

lemma power_gap (X : Rot E) (j : ℕ) : gap (X ^ j) 1 ≤ (j : ℝ) * gap X 1 := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h := gap_triangle (X ^ (j + 1)) (X ^ j) 1
    have he : gap (X ^ (j + 1)) (X ^ j) = gap X 1 := by
      simpa only [← pow_succ, mul_one] using gap_left (X ^ j) X 1
    rw [he] at h
    rw [Nat.cast_succ]
    linarith only [h, ih]

/-- The comm given by `X * Y * X⁻¹ * Y⁻¹`. -/
def comm (X Y : Rot E) : Rot E := X * Y * X⁻¹ * Y⁻¹

lemma comm_gap (X Y : Rot E) : gap (comm X Y) 1 = gap (X * Y) (Y * X) := by
  rw [← gap_right (comm X Y) 1 (Y * X), one_mul, comm]
  simp only [mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one]

lemma comm_bound (X Y : Rot E) : gap (comm X Y) 1 ≤ 2 * gap X 1 * gap Y 1 := by
  rw [comm_gap]
  refine gap_le (mul_nonneg (mul_nonneg (by norm_num) (gap_nonneg _ _))
    (gap_nonneg _ _)) fun x => ?_
  have he : (X * Y) x - (Y * X) x =
      (X (Y x-x)-(Y x-x)) - (Y (X x-x)-(X x-x)) := by
    rw [rot_mul, rot_mul, map_sub, map_sub]
    abel
  have h (P Q : Rot E) :
      ‖P (Q x-x)-(Q x-x)‖ ≤ gap P 1 * (gap Q 1 * ‖x‖) :=
    (apply_gap P 1 (Q x-x)).trans
      (mul_le_mul_of_nonneg_left (apply_gap Q 1 x) (gap_nonneg P 1))
  rw [he]
  exact (norm_sub_le _ _).trans ((add_le_add (h X Y) (h Y X)).trans_eq (by ring))

end
end RotationWord

end

end BabaiDiameter

namespace BabaiDiameter

-- RotationWordNumbers.lean
section

/-! # Choosing the commutator depth

We choose the least positive depth with 2^k ≥ n². This avoids
logarithms and gives a word-length bound 12 D³ n².
-/
namespace RotationWord
noncomputable section
variable {n D : ℕ}

lemma depth (hn : 2 ≤ n) (hD : n ≤ D) :
    ∃ j : ℕ, n ^ 2 ≤ 2 ^ (j + 1) ∧ 6 * D ^ 3 * 2 ^ (j + 1) ≤ D ^ 10 := by
  have h : ∃ j : ℕ, n ^ 2 ≤ 2 ^ (j + 1) := by
    refine ⟨n ^ 2,?_⟩
    rw [pow_succ 2 (n ^ 2)]
    have := Nat.lt_two_pow_self (n := n ^ 2)
    omega
  let j := Nat.find h
  refine ⟨j, Nat.find_spec h,?_⟩
  have hu : 2 ^ (j + 1) ≤ 2 * n ^ 2 := by
    cases he : j with
    | zero =>
      have := Nat.pow_le_pow_left hn 2
      norm_num
      omega
    | succ i =>
      have hi : i < Nat.find h := by change i < j; omega
      have := Nat.find_min h hi
      rw [pow_succ _ (i + 1)]
      omega
  have ha : 2 ≤ D := hn.trans hD
  have hb : 12 ≤ D ^ 5 := (by decide : 12 ≤ 2 ^ 5).trans (Nat.pow_le_pow_left ha 5)
  calc
    6 * D ^ 3 * 2 ^ (j + 1) ≤ 6 * D ^ 3 * (2 * D ^ 2) := Nat.mul_le_mul_left _ (hu.trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hD _)))
    _ = 12 * D ^ 5 := by ring
    _ ≤ D ^ 5 * D ^ 5 := Nat.mul_le_mul_right _ hb
    _ = D ^ 10 := by ring

lemma size_bound (hD : 2 ≤ D) : 2 * D ^ 3 ≤ D ^ 10 := by
  have h : 2 ≤ D ^ 7 := (by decide : 2 ≤ 2 ^ 7).trans (Nat.pow_le_pow_left hD 7)
  exact (Nat.mul_le_mul_right (D ^ 3) h).trans_eq (by ring)

/-- The error given by `1 / (D : ℝ) ^ 200`. -/
def error (D : ℕ) : ℝ := 1 / (D : ℝ) ^ 200

lemma error_nonneg (D : ℕ) : 0 ≤ error D := by unfold error; positivity

lemma error_bound (hn : 2 ≤ n) (hD : n ≤ D) : (n : ℝ) ^ 4 * error D ≤ 1 / 4 := by
  have hn' : (2 : ℝ) ≤ D := by exact_mod_cast hn.trans hD
  have hd : (n : ℝ) ≤ D := by exact_mod_cast hD
  have hu : (4 : ℝ) ≤ (D : ℝ) ^ 2 :=
    (by norm_num : (4 : ℝ) ≤ 2 ^ 2).trans (pow_le_pow_left₀ (by norm_num) hn' 2)
  have hp : 0 < (D : ℝ) := by linarith only [hn']
  rw [error,← mul_div_assoc, mul_one, div_le_div_iff₀ (by positivity) (by norm_num), one_mul]
  calc
    _ ≤ (D : ℝ) ^ 4 * D ^ 2 := mul_le_mul (pow_le_pow_left₀ (by positivity) hd 4)
      hu (by norm_num) (by positivity)
    _ = (D : ℝ) ^ 6 := by ring
    _ ≤ (D : ℝ) ^ 200 := pow_le_pow_right₀ (by linarith only [hn']) (by decide)

lemma error_separation (hn : 2 ≤ n) (hD : n ≤ D) : 4 * error D < 1 / (n : ℝ) ^ 2 := by
  have h : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h' : (4 : ℝ) ≤ (n : ℝ) ^ 2 :=
    (by norm_num : (4 : ℝ) ≤ 2 ^ 2).trans (pow_le_pow_left₀ (by norm_num) h 2)
  apply (lt_div_iff₀ (by linarith only [h'] : 0 < (n : ℝ) ^ 2)).mpr
  have ha := mul_le_mul_of_nonneg_right h' (mul_nonneg (error_nonneg D) (sq_nonneg (n : ℝ)))
  linarith only [error_bound hn hD, ha]

end
end RotationWord

end

-- RotationWordBudget.lean
section

/-! # Comparing label counts with both dimension regimes

Write u for a jump bound. In the manuscript u = n^(10^9) and
D = n^(10^12). Keeping u explicit avoids fractional powers.
-/
namespace RotationWord
open Real Twenty
noncomputable section

/-- The budget data used by `RotationWord`, carrying `degree`, `lower`, `time`, `log`. -/
structure Budget (n D : ℕ) (u : ℝ) : Prop where
  degree : 100 ≤ n
  lower : (n : ℝ) ≤ u
  time : u ^ 16 ≤ (D : ℝ)
  log : 1000000000 * Real.log n ≤ Real.log u

namespace Budget
variable {n D d p : ℕ} {u : ℝ}

variable (h : Budget n D u)
include h

lemma large : 100 ≤ u := (show (100 : ℝ) ≤ n by exact_mod_cast h.degree).trans h.lower

lemma one : 1 ≤ u := by linarith only [h.large]

lemma pos : 0 < u := by linarith only [h.large]

lemma to_time : u ≤ (D : ℝ) := (le_self_pow₀ h.one (by decide : 16 ≠ 0)).trans h.time

lemma hD : n ≤ D := by exact_mod_cast h.lower.trans h.to_time

lemma time_large : (100 : ℝ) ≤ D := h.large.trans h.to_time

lemma time_one : (1 : ℝ) ≤ D := h.one.trans h.to_time

lemma time_pos : (0 : ℝ) < D := h.pos.trans_le h.to_time

lemma error_small : u * (4 * error D) ≤ 1 := by
  have hd := h.time_pos
  rw [error,← mul_div_assoc, mul_one,← mul_div_assoc, div_le_iff₀ (by positivity), one_mul]
  calc
    _ ≤ (D : ℝ) * (D : ℝ) := mul_le_mul h.to_time (by linarith only [h.time_large])
      (by norm_num) hd.le
    _ ≤ (D : ℝ) ^ 200 := by rw [← sq]; exact pow_le_pow_right₀ h.time_one (by decide)

lemma label_radius {M : ℕ} (hc : (M : ℝ) ≤ u) : (M : ℝ) * u + 4 * error D ≤ u ^ 3 := by
  have he : 4 * error D ≤ 1 :=
    (le_mul_of_one_le_left (mul_nonneg (by norm_num) (error_nonneg D)) h.one).trans h.error_small
  linarith only [he, mul_le_mul_of_nonneg_right hc h.pos.le, one_le_pow₀ h.one (n := 2),
    mul_le_mul_of_nonneg_right h.large (sq_nonneg u)]

lemma drift : (D : ℝ) * u ^ 2 * (u * (1 / (D : ℝ) ^ 8)) ≤ 1 / 10 := by
  have hd := h.time_pos
  rw [← mul_div_assoc, mul_one,← mul_div_assoc, div_le_div_iff₀ (by positivity) (by norm_num),
    one_mul]
  calc
    _ = u ^ 3 * (D : ℝ) * 10 := by ring
    _ ≤ (D : ℝ) ^ 3 * D * D := mul_le_mul
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h.pos.le h.to_time _) hd.le)
      (by linarith only [h.time_large]) (by norm_num) (by positivity)
    _ = (D : ℝ) ^ 5 := by ring
    _ ≤ (D : ℝ) ^ 8 := pow_le_pow_right₀ h.time_one (by decide)

theorem escape {x : ℝ} (hx : 1 ≤ x * u) :
    (u ^ 3) ^ 2 < (D : ℝ) * (2 / 5 * x - 2 * u ^ 3 * (1 / (D : ℝ) ^ 8)) := by
  have hx' : 0 ≤ x := nonneg_of_mul_nonneg_left (by linarith only [hx] : 0 ≤ x * u) h.pos
  have hu : u ^ 8 ≤ (D : ℝ) := (pow_le_pow_right₀ h.one (by decide : 8 ≤ 16)).trans h.time
  linarith only [mul_le_mul_of_nonneg_right hu hx',
    mul_le_mul_of_nonneg_right hx (pow_nonneg h.pos.le 7),
    mul_le_mul_of_nonneg_right h.large (pow_nonneg h.pos.le 6),
    one_le_pow₀ h.one (n := 6), h.drift]

end Budget
end
end RotationWord

end

-- PolarSingular.lean
section

/-! # Orthonormal coordinates for an almost isometry

Only the injective case of the singular value decomposition is needed.
The lower bound on lengths makes normalization of every column valid. -/
namespace Polar
open Finset Module
open scoped RealInnerProductSpace
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {ε : ℝ}

theorem singular (A : E →ₗ[ℝ] E) (he : ε < 1)
    (hl : ∀ x, (1 - ε) * ‖x‖ ≤ ‖A x‖) (hu : ∀ x, ‖A x‖ ≤ ‖x‖) :
    ∃ (e f : OrthonormalBasis (Fin (finrank ℝ E)) ℝ E) (s : Fin (finrank ℝ E) → ℝ),
      (∀ j, 1-ε ≤ s j ∧ s j ≤ 1) ∧ ∀ j x, ⟪f j, A x⟫ = s j * ⟪e j, x⟫ := by
  let H := A.isSymmetric_adjoint_comp_self
  let e := H.eigenvectorBasis rfl
  let θ := H.eigenvalues rfl
  let s (j) := ‖A (e j)‖
  have bounds (j) : 1-ε ≤ s j ∧ s j ≤ 1 := by
    have ha := hl (e j)
    have hb := hu (e j)
    rw [e.norm_eq_one, mul_one] at ha
    rw [e.norm_eq_one] at hb
    exact ⟨ha, hb⟩
  have pos (j) : 0 < s j := lt_of_lt_of_le (sub_pos.mpr he) (bounds j).1
  have eig (j) : A.adjoint (A (e j)) = θ j • e j := by
    simpa only [LinearMap.comp_apply, RCLike.ofReal_real_eq_id, id_eq] using
      H.apply_eigenvectorBasis rfl j
  have gram (j) (x : E) : ⟪A (e j), A x⟫ = θ j * ⟪e j, x⟫ := by
    rw [← A.adjoint_inner_left, eig, real_inner_smul_left]
  have sqval (j) : θ j = s j ^ 2 := by
    have hh := gram j (e j)
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, e.norm_eq_one, one_pow,
      mul_one] at hh
    exact hh.symm
  let v (j) := (s j)⁻¹ • A (e j)
  have hv : Orthonormal ℝ v := by
    constructor
    · intro j
      rw [show v j = (s j)⁻¹ • A (e j) from rfl, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr (pos j))]
      exact inv_mul_cancel₀ (pos j).ne'
    · intro i j hij
      unfold v
      rw [real_inner_smul_left, real_inner_smul_right, gram, e.inner_eq_zero hij]
      ring
  have span : ⊤ ≤ Submodule.span ℝ (Set.range v) := by
    apply le_of_eq
    symm
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_span_eq_card hv.linearIndependent, Fintype.card_fin]
  let f := OrthonormalBasis.mk hv span
  refine ⟨e, f, s, bounds,?_⟩
  intro j x
  unfold f
  rw [OrthonormalBasis.coe_mk]
  unfold v
  rw [real_inner_smul_left, gram, sqval,← mul_assoc, sq,← mul_assoc,
    inv_mul_cancel₀ (pos j).ne', one_mul]

end
end Polar

end

-- MatrixEnergy.lean
section

/-! # The commutator inequality in Frobenius norm

The entrywise proof in RotationBound gives the estimate for families
indexed by finite ordinals. Here we express it for ordinary matrices
with the Frobenius norm, and prove the projection identities used below.
-/
namespace Rotation
open Finset Matrix
open scoped Matrix.Norms.Frobenius
noncomputable section
variable {d k : ℕ}

/-- The mat given by `Matrix (Fin d) (Fin d) ℝ`. -/
abbrev Mat (d : ℕ) := Matrix (Fin d) (Fin d) ℝ

/-- The sum over `a` of `∑ b, X a b * Y a b`. -/
def frob (X Y : Mat d) : ℝ := ∑ a, ∑ b, X a b * Y a b

/-- The uniform condition `∀ i j, frob (A i) (A j) = if i = j then 1 else 0`. -/
def frame (A : Fin k → Mat d) : Prop :=
  ∀ i j, frob (A i) (A j) = if i = j then 1 else 0

/-- The bracket given by `X * Yᵀ - Yᵀ * X`. -/
def bracket (X Y : Mat d) : Mat d := X * Yᵀ - Yᵀ * X

end
end Rotation

end

-- MatrixEnergyOperator.lean
section

/-! # Comparing Frobenius and Euclidean operator norms

All unmarked norms of matrices are Frobenius norms. We use the operator
norm of the corresponding map on Euclidean space as a separate function.
-/
namespace Rotation
open Finset Matrix
open scoped Matrix.Norms.Frobenius
noncomputable section
variable {d : ℕ}

/-- The op given by `‖Matrix.toEuclideanCLM (𝕜 := ℝ) X‖`. -/
def op (X : Mat d) : ℝ := ‖Matrix.toEuclideanCLM (𝕜 := ℝ) X‖

/-- The orthogonal given by `Xᵀ * X = 1 ∧ X * Xᵀ = 1`. -/
def orthogonal (X : Mat d) : Prop := Xᵀ * X = 1 ∧ X * Xᵀ = 1

end
end Rotation

end

-- MatrixEnergyBasis.lean
section

/-! # Representing a rotation on a real inner product space by a matrix -/
namespace Rotation
open RotationWord Matrix Module
noncomputable section
variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The space given by `EuclideanSpace ℝ (Fin d)`. -/
abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- Conjugate an isometry into the chosen Euclidean coordinates. -/
def inBasis (e : E ≃ₗᵢ[ℝ] Space d) (X : Rot E) : Rot (Space d) :=
  (e.symm.trans X).trans e

/--
The matrix of given by `(Matrix.toEuclideanCLM (𝕜 := ℝ)).symm (RotationWord.op (inBasis e
X))`.
-/
def matrixOf (e : E ≃ₗᵢ[ℝ] Space d) (X : Rot E) : Mat d :=
  (Matrix.toEuclideanCLM (𝕜 := ℝ)).symm (RotationWord.op (inBasis e X))

end
end Rotation

end

-- PolarCompression.lean
section

/-! # Replacing the compression of a rotation by an isometry -/
namespace Polar
open Finset Module
open scoped RealInnerProductSpace
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {ε : ℝ}

/-- Coordinates for the real matrix estimates, including dimension zero. -/
def coordinates (U : Submodule ℝ E) : U ≃ₗᵢ[ℝ] Rotation.Space (finrank ℝ U) :=
  (stdOrthonormalBasis ℝ U).repr

end
end Polar

end

-- RotationWordPower.lean
section

/-! # Recovering a displacement from a nearly trivial power

The sum of the first m powers moves any vector by at most the sum of
the operator gaps from identity times its norm. For an error less than
m/2 the sum is bounded below, which is all the inversion we need.
-/
namespace RotationWord
open Finset
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : Rot E} {m : ℕ} {δ : ℝ}

/-- The sum over `j ∈ range m` of `(X ^ j) v`. -/
def orbitSum (X : Rot E) (m : ℕ) (v : E) : E := ∑ j ∈ range m, (X ^ j) v

theorem telescope (X : Rot E) (m : ℕ) (x : E) :
    orbitSum X m (X x - x) = (X ^ m) x - x := by
  induction m with
  | zero => simp [orbitSum, rot_one]
  | succ m ih =>
    unfold orbitSum at ih ⊢
    rw [sum_range_succ, ih, map_sub, pow_succ, rot_mul]
    abel

theorem orbit_inverse (hm : 1 ≤ m)
    (hs : (∑ j ∈ range m, gap (X ^ j) 1) ≤ (m : ℝ) / 2) (v : E) :
    ‖v‖ ≤ 2 * ‖orbitSum X m v‖ := by
  have he : ‖(∑ _j ∈ range m, v) - orbitSum X m v‖ ≤ (m : ℝ) / 2 * ‖v‖ := by
    unfold orbitSum
    rw [← sum_sub_distrib]
    refine (norm_sum_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right hs (norm_nonneg v)))
    rw [sum_mul]
    refine sum_le_sum fun j _ => ?_
    rw [norm_sub_rev]
    exact apply_gap _ 1 v
  have h₀ : ‖∑ _j ∈ range m, v‖ = (m : ℝ)*‖v‖ := by
    rw [sum_const, card_range,← Nat.cast_smul_eq_nsmul ℝ, norm_smul, Real.norm_natCast]
  have h := norm_add_le ((∑ _j ∈ range m, v) - orbitSum X m v) (orbitSum X m v)
  rw [sub_add_cancel, h₀] at h
  have hu : (1 : ℝ) ≤ m := by exact_mod_cast hm
  linarith only [h, he, mul_le_mul_of_nonneg_right hu (norm_nonneg v)]

theorem orbit_rotation (hm : 1 ≤ m)
    (hs : (∑ j ∈ range m, gap (X ^ j) 1) ≤ (m : ℝ) / 2)
    (hp : gap (X ^ m) 1 ≤ δ) : gap X 1 ≤ 2 * δ := by
  have hδ := (gap_nonneg _ _).trans hp
  refine gap_le (by positivity) fun x => ?_
  have h := orbit_inverse hm hs (X x - x)
  rw [telescope] at h
  rw [rot_one, mul_assoc]
  exact h.trans (mul_le_mul_of_nonneg_left
    ((apply_gap (X ^ m) 1 x).trans (mul_le_mul_of_nonneg_right hp (norm_nonneg x))) (by norm_num))

lemma power_sum_gap (X : Rot E) (m : ℕ) :
    (∑ j ∈ range m, gap (X ^ j) 1) ≤ (m : ℝ) * ((m : ℝ)-1) / 2 * gap X 1 := by
  induction m with
  | zero => simp
  | succ j ih =>
    rw [sum_range_succ, Nat.cast_succ]
    linarith only [ih, power_gap X j]

lemma small_sum_gap (h : (m : ℝ) * gap X 1 ≤ 1) :
    (∑ j ∈ range m, gap (X ^ j) 1) ≤ (m : ℝ) / 2 := by
  refine (power_sum_gap X m).trans ?_
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  linarith only [mul_le_mul_of_nonneg_left h hm, mul_nonneg hm (gap_nonneg X 1)]

end
end RotationWord

end

-- RotationWordModel.lean
section

/-! # Rotations and displacements of words

The inverse-letter rule is imposed only on rotations. Displacements
follow the forward affine composition law.
-/
namespace RotationWord
noncomputable section
variable {J E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The action data used by `RotationWord`, carrying `letter`, `step`, `rev`, `undo`. -/
structure Action (J E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  /-- The letter component of `Action`, of type `J → Rot E`. -/
  letter : J → Rot E
  /-- The step component of `Action`, of type `J → E`. -/
  step : J → E
  /-- The rev component of `Action`, of type `J → J`. -/
  rev : J → J
  undo : ∀ a, letter (rev a) = (letter a)⁻¹

/-- The repeat word data in the rotation word construction. -/
def repeatWord (w : List J) : ℕ → List J
  | 0 => []
  | m + 1 => repeatWord w m ++ w

lemma repeat_length (w : List J) (m : ℕ) :
    (repeatWord w m).length = w.length * m := by
  induction m with
  | zero => simp [repeatWord]
  | succ m ih => rw [repeatWord, List.length_append, ih, Nat.mul_succ]

lemma repeat_eval {G : Type*} [Group G] (p : J → G) (w : List J) (m : ℕ) :
    ((repeatWord w m).map p).prod = (w.map p).prod ^ m := by
  induction m with
  | zero => simp [repeatWord]
  | succ m ih => rw [repeatWord, List.map_append, List.prod_append, ih, pow_succ]

/-- The cutoff given by `1 / (n : ℝ) ^ 2`. -/
def cutoff (n : ℕ) : ℝ := 1 / (n : ℝ) ^ 2

lemma cutoff_pos {n : ℕ} (hn : 0 < n) : 0 < cutoff n := by unfold cutoff; positivity

namespace Action
variable (A : Action J E) {u v w : List J} {m H n : ℕ} {δ : ℝ}

/-- The rot given by `(w.map A.letter).prod`. -/
def rot (w : List J) : Rot E := (w.map A.letter).prod

/-- The shift data in the action construction. -/
def shift : List J → E
  | [] => 0
  | a :: w => A.step a + A.letter a (shift w)

/-- The invert given by `w.reverse.map A.rev`. -/
def invert (w : List J) : List J := w.reverse.map A.rev

lemma rot_append (u v : List J) : A.rot (u ++ v) = A.rot u * A.rot v := by
  simp only [rot, List.map_append, List.prod_append]

lemma shift_append (u v : List J) :
    A.shift (u ++ v) = A.shift u + A.rot u (A.shift v) := by
  induction u with
  | nil => simp [shift, rot, rot_one]
  | cons a u ih =>
    rw [List.cons_append, shift, shift, ih, map_add]
    change A.step a + (_ + _) = _ + A.letter a (A.rot u (A.shift v))
    rw [add_assoc]

@[simp] lemma invert_length (u : List J) : (A.invert u).length = u.length := by
  simp [invert]

lemma rot_invert (u : List J) : A.rot (A.invert u) = (A.rot u)⁻¹ := by
  induction u with
  | nil => simp [rot, invert]
  | cons a u ih =>
    rw [show A.invert (a :: u) = A.invert u ++ [A.rev a] by simp [invert], rot_append, ih]
    simp only [rot, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      mul_inv_rev, A.undo]

theorem shift_repeat (w : List J) (m : ℕ) :
    A.shift (repeatWord w m) = orbitSum (A.rot w) m (A.shift w) := by
  induction m with
  | zero => simp [repeatWord, shift, orbitSum]
  | succ m ih =>
    rw [repeatWord, shift_append, ih, show A.rot (repeatWord w m) = A.rot w ^ m from
      repeat_eval A.letter w m]
    unfold orbitSum
    rw [Finset.sum_range_succ]

/-- The uniform condition on power bound used in the action argument. -/
def PowerBound (H n : ℕ) (δ : ℝ) : Prop :=
  ∀ w : List J, w.length ≤ H → ∃ m : ℕ, 1 ≤ m ∧ m ≤ n ^ 2 ∧
    gap (A.rot w ^ m) 1 ≤ δ ∧ ‖A.shift (repeatWord w m)‖ ≤ δ

/-- Pass from the error for short relations in (27) and the order
bound to the hypothesis on powers used in Lemma 21. -/
theorem powerBound_of_relations {G : Type*} [Group G] [Finite G] (p : J → G)
    (ho : ∀ w : List J, w.length ≤ H → orderOf (w.map p).prod ≤ n ^ 2)
    (he : ∀ w : List J, w.length ≤ H * n ^ 2 → (w.map p).prod = 1 →
      gap (A.rot w) 1 + ‖A.shift w‖ ≤ δ) : A.PowerBound H n δ := by
  intro w hw
  let m := orderOf (w.map p).prod
  have hm : m ≤ n ^ 2 := ho w hw
  have h := he (repeatWord w m) (by rw [repeat_length]; exact Nat.mul_le_mul hw hm)
    (by rw [repeat_eval]; exact pow_orderOf_eq_one _)
  rw [show A.rot (repeatWord w m) = A.rot w ^ m from repeat_eval A.letter w m] at h
  exact ⟨m, orderOf_pos _, hm, (le_add_of_nonneg_right (norm_nonneg _)).trans h,
    (le_add_of_nonneg_left (gap_nonneg _ _)).trans h⟩

/-- The close given by `gap (A.rot u) (A.rot v) < cutoff n`. -/
def close (n : ℕ) (u v : List J) : Prop := gap (A.rot u) (A.rot v) < cutoff n

theorem equation_twenty_eight (h : A.PowerBound H n δ) (hw : w.length ≤ H)
    (hc : gap (A.rot w) 1 < cutoff n) :
    gap (A.rot w) 1 ≤ 2 * δ ∧ ‖A.shift w‖ ≤ 2 * δ := by
  obtain ⟨m, hm, hu, hp, hb⟩ := h w hw
  have hn : 0 < n := Nat.pos_of_ne_zero (by intro he; simp [he] at hu; omega)
  have hcap : (m : ℝ) * gap (A.rot w) 1 ≤ 1 := by
    have hm' : (m : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast hu
    have hh := (lt_div_iff₀ (by positivity : 0 < (n : ℝ) ^ 2)).mp hc
    linarith only [hh, mul_le_mul_of_nonneg_right hm' (gap_nonneg (A.rot w) 1)]
  have hs := small_sum_gap hcap
  rw [shift_repeat] at hb
  exact ⟨orbit_rotation hm hs hp,
    (orbit_inverse hm hs (A.shift w)).trans (mul_le_mul_of_nonneg_left hb (by norm_num))⟩

theorem close_estimates (h : A.PowerBound H n δ)
    (hu : u.length + u.length ≤ H) (hv : u.length + v.length ≤ H)
    (hc : A.close n u v) :
    gap (A.rot u) (A.rot v) ≤ 2 * δ ∧ ‖A.shift u - A.shift v‖ ≤ 4 * δ := by
  have hq (x : List J) :
      gap (A.rot (A.invert u ++ x)) 1 = gap (A.rot u) (A.rot x) := by
    rw [rot_append, rot_invert,← gap_left (A.rot u), mul_inv_cancel_left, mul_one, gap_symm]
  have ha := A.equation_twenty_eight h
    (show (A.invert u ++ v).length ≤ H by simpa using hv) (by rwa [hq])
  rw [hq] at ha
  have hp : 0 < cutoff n := (gap_nonneg _ _).trans_lt hc
  have hb := A.equation_twenty_eight h
    (show (A.invert u ++ u).length ≤ H by simpa using hu) (by rwa [hq, gap_self])
  have hd := norm_sub_le (A.shift (A.invert u ++ u)) (A.shift (A.invert u ++ v))
  have he : A.shift (A.invert u ++ u) - A.shift (A.invert u ++ v) =
      A.rot (A.invert u) (A.shift u) - A.rot (A.invert u) (A.shift v) := by
    rw [shift_append, shift_append, add_sub_add_left_eq_sub]
  rw [he, norm_difference] at hd
  exact ⟨ha.1, by linarith only [ha.2, hb.2, hd]⟩

theorem close_equivalence (h : A.PowerBound H n δ) {r : ℕ} (hr : 2 * r ≤ H)
    (hn : 0 < n) (hδ : 4 * δ < cutoff n) :
    Equivalence (fun u v : {w : List J // w.length ≤ r} => A.close n u v) := by
  constructor
  · intro u
    unfold close
    rw [gap_self]
    exact cutoff_pos hn
  · intro u v hu
    unfold close at *
    rwa [gap_symm]
  · intro u v w huv hvw
    have hi := u.property
    have hj := v.property
    have hk := w.property
    have ha := A.close_estimates h (by omega) (by omega) huv
    have hb := A.close_estimates h (by omega) (by omega) hvw
    unfold close
    exact (gap_triangle _ (A.rot v.val) _).trans_lt (by linarith only [ha.1, hb.1, hδ])

end Action
end
end RotationWord

end

-- RotationWordSigned.lean
section

/-! # Adjoining formal inverse letters

Polar factors may be chosen independently for the original letters.
Give each letter a formal inverse of weight zero, using the inverse
rotation and the projection of the inverse group displacement.
-/
namespace RotationWord
noncomputable section
variable {J E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Group G]
    (p : J → G) (ρ : G →* Rot F) (B : G → F) (P : F →L[ℝ] E) (R : J → Rot E)

/-- The signed given by `Sum.elim p (fun a => (p a)⁻¹)`. -/
def signed (p : J → G) : J ⊕ J → G := Sum.elim p (fun a => (p a)⁻¹)

/-- The paired data in the rotation word construction. -/
def paired : Action (J ⊕ J) E where
  letter := signed R
  step a := P (B (signed p a))
  rev := Sum.swap
  undo a := by cases a <;> simp [signed]

open WordBall
variable {V : Type*} [Fintype V] [DecidableEq V] {S : Finset (Equiv.Perm V)} {s : ℕ}

end
end RotationWord

end

-- RotationWordBackward.lean
section

/-!
# Recovering a commutator from the next commutator

Put C = [X,Y]. If [X,C] is tiny, then X^j Y is close to C^j Y X^j.
Since Y is near the identity, this keeps C^j near the identity for
every j through the order bound. We may therefore apply the same
orbit-sum estimate as in (28), directly to C.
-/
namespace RotationWord
open Finset
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X Y : Rot E} {m : ℕ} {δ : ℝ}

lemma conjugate_bound (X Y : Rot E) : gap (X * Y) (Y * X) ≤ 2 * gap Y 1 := by
  have h₁ : gap (X * Y) X = gap Y 1 := by simpa only [mul_one] using gap_left X Y 1
  have h₂ : gap X (Y * X) = gap Y 1 := by
    rw [gap_symm]
    simpa only [one_mul] using gap_right Y 1 X
  have h := gap_triangle (X * Y) X (Y * X)
  rwa [h₁, h₂,← two_mul] at h

lemma commute_power (X C : Rot E) (j : ℕ) :
    gap (X ^ j * C) (C * X ^ j) ≤ (j : ℝ) * gap (comm X C) 1 := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h := gap_triangle (X ^ (j + 1) * C) (X * (C * X ^ j)) (C * X ^ (j + 1))
    have h₁ : gap (X ^ (j + 1) * C) (X * (C * X ^ j)) = gap (X ^ j * C) (C * X ^ j) := by
      rw [pow_succ', mul_assoc, gap_left]
    have h₂ : gap (X * (C * X ^ j)) (C * X ^ (j + 1)) = gap (comm X C) 1 := by
      rw [pow_succ',← mul_assoc,← mul_assoc C X, gap_right, comm_gap]
    rw [h₁, h₂] at h
    rw [Nat.cast_succ]
    linarith only [h, ih]

theorem conjugate_power (hδ : 0 ≤ δ) (hc : gap (comm X (comm X Y)) 1 ≤ 2 * δ) (j : ℕ) :
    gap (X ^ j * Y) ((comm X Y) ^ j * Y * X ^ j) ≤ (j : ℝ) ^ 2 * δ := by
  let C := comm X Y
  have hxy : X * Y = C * (Y * X) := by
    simp only [C, comm, mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one]
  change gap (X ^ j * Y) (C ^ j * Y * X ^ j) ≤ (j : ℝ) ^ 2 * δ
  induction j with
  | zero => simp
  | succ j ih =>
    have hh := gap_triangle (X ^ (j + 1) * Y) ((C * X ^ j) * (Y * X)) (C ^ (j + 1) * Y * X ^ (j +
      1))
    have h₁ : gap (X ^ (j + 1) * Y) ((C * X ^ j) * (Y * X)) = gap (X ^ j * C) (C * X ^ j) := by
      rw [pow_succ, mul_assoc, hxy,← mul_assoc, gap_right]
    have h₂ : gap ((C * X ^ j) * (Y * X)) (C ^ (j + 1) * Y * X ^ (j + 1)) =
        gap (X ^ j * Y) (C ^ j * Y * X ^ j) := by
      rw [← gap_left C (X ^ j * Y) (C ^ j * Y * X ^ j),← gap_right (C * (X ^ j * Y)) (C * (C ^ j *
        Y * X ^ j)) X]
      simp only [pow_succ' C, pow_succ X, mul_assoc]
    rw [h₁, h₂] at hh
    have hu := (commute_power X C j).trans (mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg _))
    rw [Nat.cast_succ]
    linarith only [hh, hu, ih, hδ]

theorem comm_power_gap (hδ : 0 ≤ δ) (hc : gap (comm X (comm X Y)) 1 ≤ 2 * δ) (j : ℕ) :
    gap ((comm X Y) ^ j) 1 ≤ (j : ℝ) ^ 2 * δ + 2 * gap Y 1 := by
  rw [← gap_right ((comm X Y) ^ j) 1 (Y * X ^ j), one_mul,← mul_assoc]
  refine (gap_triangle _ (X ^ j * Y) _).trans (add_le_add ?_ (conjugate_bound _ _))
  rw [gap_symm]
  exact conjugate_power hδ hc j

theorem recover_comm (hm : 1 ≤ m) (hδ : 0 ≤ δ) (hs : (m : ℝ) ^ 2 * δ ≤ 1 / 4)
    (hy : gap Y 1 ≤ 1 / 10) (hp : gap ((comm X Y) ^ m) 1 ≤ δ)
    (hc : gap (comm X (comm X Y)) 1 ≤ 2 * δ) :
    gap (comm X Y) 1 ≤ 2 * δ := by
  refine orbit_rotation hm ?_ hp
  calc
    _ ≤ ∑ _j ∈ range m, (1 : ℝ) / 2 := by
      refine sum_le_sum fun j hj => ?_
      have hu := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _)
        (Nat.cast_le.mpr (mem_range.mp hj).le : (j : ℝ) ≤ m) 2) hδ
      linarith only [comm_power_gap hδ hc j, hy, hs, hu]
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]; ring

end
end RotationWord

end

-- RotationWordNest.lean
section

/-! # Nested commutators of short rotations

The easy decay estimate is used at the deepest commutator. The
power estimate then propagates a small error back to the first one.
-/
namespace RotationWord.Action
noncomputable section

variable {J E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : Action J E) {u v : List J} {r H n : ℕ} {δ : ℝ}

/-- The bracket given by `u ++ v ++ A.invert u ++ A.invert v`. -/
def bracket (u v : List J) : List J := u ++ v ++ A.invert u ++ A.invert v

/-- The nest data in the action construction. -/
def nest (u v : List J) : ℕ → List J
  | 0 => v
  | j + 1 => A.bracket u (nest u v j)

lemma rot_nest_succ (u v : List J) (j : ℕ) :
    A.rot (A.nest u v (j + 1)) = comm (A.rot u) (A.rot (A.nest u v j)) := by
  simp only [nest, bracket, rot_append, rot_invert, comm]

lemma nest_length (hu : u.length ≤ 2 * r) (hv : v.length ≤ 2 * r) (j : ℕ) :
    (A.nest u v j).length + 4 * r ≤ 6 * r * 2 ^ j := by
  induction j with
  | zero => simp only [nest, pow_zero, mul_one]; omega
  | succ j ih =>
    simp only [nest, bracket, List.length_append, invert_length, pow_succ,← mul_assoc]
    omega

lemma decay (hx : gap (A.rot u) 1 ≤ 1 / 10) (hy : gap (A.rot v) 1 ≤ 1 / 10)
    (j : ℕ) : (2 : ℝ) ^ j * gap (A.rot (A.nest u v j)) 1 ≤ 1 / 10 := by
  induction j with
  | zero => simpa only [nest, pow_zero, one_mul] using hy
  | succ j ih =>
    rw [rot_nest_succ, pow_succ]
    refine le_trans ?_ ih
    let Y := A.rot (A.nest u v j)
    have hc : gap (comm (A.rot u) Y) 1 ≤ 1 / 2 * gap Y 1 :=
      (comm_bound _ _).trans (mul_le_mul_of_nonneg_right (by linarith only [hx]) (gap_nonneg _ _))
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith only [hc]) (by positivity)

lemma nest_gap (hx : gap (A.rot u) 1 ≤ 1 / 10) (hy : gap (A.rot v) 1 ≤ 1 / 10)
    (j : ℕ) : gap (A.rot (A.nest u v j)) 1 ≤ 1 / 10 := by
  refine le_trans ?_ (A.decay hx hy j)
  exact le_mul_of_one_le_left (gap_nonneg _ _) (one_le_pow₀ (by norm_num))

lemma back_one (hP : A.PowerBound H n δ) (hδ : 0 ≤ δ) (hs : (n : ℝ) ^ 4 * δ ≤ 1 / 4)
    (hx : gap (A.rot u) 1 ≤ 1 / 10) (hy : gap (A.rot v) 1 ≤ 1 / 10)
    (j : ℕ) (hlen : (A.nest u v (j + 1)).length ≤ H)
    (hc : gap (A.rot (A.nest u v (j + 2))) 1 ≤ 2 * δ) :
    gap (A.rot (A.nest u v (j + 1))) 1 ≤ 2 * δ := by
  obtain ⟨m, hm, hu, hp, _⟩ := hP _ hlen
  have hcap : (m : ℝ) ^ 2 * δ ≤ 1 / 4 := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ hδ) hs
    have hm' : (m : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast hu
    exact (pow_le_pow_left₀ (Nat.cast_nonneg _) hm' 2).trans_eq (by ring)
  rw [rot_nest_succ] at hp ⊢
  rw [rot_nest_succ, rot_nest_succ] at hc
  exact recover_comm hm hδ hcap (A.nest_gap hx hy j) hp hc

theorem back_to_first (hP : A.PowerBound H n δ) (hδ : 0 ≤ δ)
    (hs : (n : ℝ) ^ 4 * δ ≤ 1 / 4) (hu : u.length ≤ 2 * r) (hv : v.length ≤ 2 * r)
    (hx : gap (A.rot u) 1 ≤ 1 / 10) (hy : gap (A.rot v) 1 ≤ 1 / 10)
    (j : ℕ) (hb : 6 * r * 2 ^ (j + 1) ≤ H)
    (hc : gap (A.rot (A.nest u v (j + 1))) 1 ≤ 2 * δ) :
    gap (A.rot u * A.rot v) (A.rot v * A.rot u) ≤ 2 * δ := by
  induction j with
  | zero =>
    rw [rot_nest_succ, comm_gap] at hc
    exact hc
  | succ j ih =>
    have hb' : 6 * r * 2 ^ (j + 1) ≤ H := by
      rw [pow_succ _ (j + 1),← mul_assoc] at hb
      omega
    have hl := A.nest_length hu hv (j + 1)
    exact ih hb' (A.back_one hP hδ hs hx hy j (by omega) hc)

theorem commute_of_depth (hP : A.PowerBound H n δ) (hδ : 0 ≤ δ)
    (hs : (n : ℝ) ^ 4 * δ ≤ 1 / 4) (hu : u.length ≤ 2 * r) (hv : v.length ≤ 2 * r)
    (hx : gap (A.rot u) 1 ≤ 1 / 10) (hy : gap (A.rot v) 1 ≤ 1 / 10)
    (j : ℕ) (hn : 0 < n) (hd : n ^ 2 ≤ 2 ^ (j + 1)) (hb : 6 * r * 2 ^ (j + 1) ≤ H) :
    gap (A.rot u * A.rot v) (A.rot v * A.rot u) ≤ 2 * δ := by
  have hl := A.nest_length hu hv (j + 1)
  apply A.back_to_first hP hδ hs hu hv hx hy j hb
  apply (A.equation_twenty_eight hP (w := A.nest u v (j + 1)) (by omega) ?_).1
  apply (lt_div_iff₀ (by positivity : 0 < (n : ℝ) ^ 2)).mpr
  rw [mul_comm]
  have ht : (n : ℝ) ^ 2 ≤ 2 ^ (j + 1) := by exact_mod_cast hd
  refine (mul_le_mul_of_nonneg_right ht (gap_nonneg _ _)).trans_lt ?_
  exact (A.decay hx hy (j + 1)).trans_lt (by norm_num)

end
end RotationWord.Action

end

-- RotationWordCore.lean
section

/-! # Lemma 21 up to the count of classes -/
namespace RotationWord.Action
noncomputable section

variable {J E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : Action J E) {n D : ℕ}

theorem approximate_commute (hn : 2 ≤ n) (hD : n ≤ D)
    (hP : A.PowerBound (D ^ 10) n (error D))
    (u v : List J) (hu : u.length ≤ 2 * D ^ 3) (hv : v.length ≤ 2 * D ^ 3)
    (hx : gap (A.rot u) 1 ≤ 1 / 10) (hy : gap (A.rot v) 1 ≤ 1 / 10) :
    gap (comm (A.rot u) (A.rot v)) 1 ≤ 2 / (D : ℝ) ^ 200 := by
  obtain ⟨j, hd, hb⟩ := depth hn hD
  rw [comm_gap]
  refine (A.commute_of_depth hP (error_nonneg D) (error_bound hn hD) hu hv hx hy j
    (by omega) hd hb).trans_eq ?_
  rw [error,← mul_div_assoc, mul_one]

theorem short_equivalence (hn : 2 ≤ n) (hD : n ≤ D)
    (hP : A.PowerBound (D ^ 10) n (error D)) :
    Equivalence (fun u v : {w : List J // w.length ≤ D ^ 3} => A.close n u v) :=
  A.close_equivalence hP (size_bound (hn.trans hD)) (by omega) (error_separation hn hD)

end
end RotationWord.Action

end

-- MatrixEnergyPacking.lean
section

/-! # Bounding the number of separated centers

Open balls of radius 1/40 at the centers are disjoint and lie in a ball
of radius 41/40. Haar measure gives a factor of 41 per real dimension.
-/
namespace Rotation
open Finset MeasureTheory Metric Module
open scoped ENNReal
noncomputable section

variable {I E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem pack_centers (S : Finset I) (f : I → E) (hs : ∀ i ∈ S, ‖f i‖ ≤ 1)
    (h : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → 1 / 20 ≤ ‖f i - f j‖) :
    S.card ≤ 41 ^ finrank ℝ E := by
  borelize E
  let μ : Measure E := Measure.addHaar
  let r : ℝ := 1 / 40
  have hr : 0 < r := by norm_num
  have hd : Set.PairwiseDisjoint (↑S : Set I) (fun i => ball (f i) r) := by
    intro i hi j hj hij
    apply ball_disjoint_ball
    rw [dist_eq_norm, show r + r = 1 / 20 by unfold r; norm_num]
    exact h i hi j hj hij
  have hsub : (⋃ i ∈ S, ball (f i) r) ⊆ ball (0 : E) (41 * r) := by
    refine Set.iUnion₂_subset fun i hi => ball_subset_ball' ?_
    rw [dist_zero_right]
    unfold r
    linarith only [hs i hi]
  have hvol : (S.card : ℝ≥0∞) * μ (ball 0 r) ≤
      ENNReal.ofReal ((41 : ℝ) ^ finrank ℝ E) * μ (ball 0 r) := by
    rw [← μ.addHaar_ball_mul_of_pos (0 : E) (by norm_num : (0 : ℝ) < 41) r]
    refine le_trans ?_ (measure_mono hsub)
    rw [measure_biUnion_finset hd (fun _ _ => measurableSet_ball)]
    have he (i : I) : μ (ball (f i) r) = μ (ball 0 r) := μ.addHaar_ball_center _ _
    simp only [he, sum_const, nsmul_eq_mul, le_refl]
  have hcancel := (ENNReal.mul_le_mul_iff_left
    (measure_ball_pos μ (0 : E) hr).ne' measure_ball_lt_top.ne).mp hvol
  have hn := ENNReal.toReal_le_of_le_ofReal (by positivity) hcancel
  have hreal : (S.card : ℝ) ≤ (41 : ℝ) ^ finrank ℝ E := by simpa using hn
  exact_mod_cast hreal

end
end Rotation

end

-- MatrixEnergyProjection.lean
section

/-! # Greedy orthogonal projection for the Frobenius norm -/
namespace Rotation
open Finset
open scoped Matrix.Norms.Frobenius
noncomputable section
variable {d k : ℕ} {A : Fin k → Mat d} {X : Mat d}

/-- The sum over `i` of `frob X (A i) • A i`. -/
def project (A : Fin k → Mat d) (X : Mat d) := ∑ i, frob X (A i) • A i
/-- The remnant given by `X - project A X`. -/
def remnant (A : Fin k → Mat d) (X : Mat d) := X - project A X
/-- The unit given by `(‖remnant A X‖:ℝ)⁻¹ • remnant A X`. -/
def unit (A : Fin k → Mat d) (X : Mat d) := (‖remnant A X‖:ℝ)⁻¹ • remnant A X

end
end Rotation

end

-- MatrixEnergyGreedy.lean
section

/-! # A uniform bound on all linear images of the greedy frame

Instead of recording the coefficients of a residual in terms of the
original matrices, we bound every linear map on it. The bound doubles
after each choice of a farthest matrix. -/
namespace Rotation
open Finset
open scoped Matrix.Norms.Frobenius
noncomputable section
variable {d k : ℕ} {S : Finset (Mat d)} {A : Fin k → Mat d} {e : ℝ}

/-- The controlled data used by `Rotation`, carrying `ortho`, `rest`, `vectors`. -/
structure Controlled (S : Finset (Mat d)) (e : ℝ) (A : Fin k → Mat d) : Prop where
  ortho : frame A
  rest : ∀ (F : Mat d →ₗ[ℝ] Mat d) (b : ℝ), 0 ≤ b → (∀ X ∈ S, ‖F X‖ ≤ b) →
    ∀ X ∈ S, ‖F (remnant A X)‖ ≤ (2 : ℝ) ^ k * b
  vectors : ∀ (F : Mat d →ₗ[ℝ] Mat d) (b : ℝ), 0 ≤ b → (∀ X ∈ S, ‖F X‖ ≤ b) →
    ∀ i, e*‖F (A i)‖ ≤ (2 : ℝ) ^ k * b

end
end Rotation

end

-- MatrixEnergyDimension.lean
section

/-! # A simultaneous low-dimensional approximation for nearly commuting rotations -/
namespace Rotation
open Finset Matrix
open scoped Matrix.Norms.Frobenius
noncomputable section
variable {d k : ℕ} {S : Finset (Mat d)} {A : Fin k → Mat d} {e b : ℝ}

/-- The first slot data in the rotation construction. -/
def firstSlot (Y : Mat d) : Mat d →ₗ[ℝ] Mat d where
  toFun X := bracket X Y
  map_add' X Z := by simp only [bracket, add_mul, mul_add]; abel
  map_smul' c X := by
    simp only [bracket, Matrix.smul_mul, Matrix.mul_smul, smul_sub, RingHom.id_apply]

/-- The second slot data in the rotation construction. -/
def secondSlot (X : Mat d) : Mat d →ₗ[ℝ] Mat d where
  toFun Y := bracket X Y
  map_add' Y Z := by simp only [bracket, transpose_add, add_mul, mul_add]; abel
  map_smul' c Y := by
    simp only [bracket, transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_sub,
      RingHom.id_apply]

end
end Rotation

end

end BabaiDiameter

namespace BabaiDiameter

-- RotationWordConclusion.lean
section

/-! # Lemma 21. Counting the rotations of short words

The first two results provide labels and bound the number of classes
under a power hypothesis. The last result uses the order hypothesis
and the error bound (27) directly.
-/
namespace RotationWord
noncomputable section

variable {J E : Type*} [Finite J] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (A : Action J E) {n D d : ℕ}

/-- The short given by `{w : List J // w.length ≤ D ^ 3}`. -/
abbrev Short (J : Type*) (D : ℕ) := {w : List J // w.length ≤ D ^ 3}

omit [Finite J] in
/-- The classes given by `fun u v => A.close n u v iseqv := A.short_equivalence hn hD hP`. -/
def classes (hn : 2 ≤ n) (hD : n ≤ D) (hP : A.PowerBound (D ^ 10) n (error D)) :
    Setoid (Short J D) where
  r := fun u v => A.close n u v
  iseqv := A.short_equivalence hn hD hP

end
end RotationWord

end

-- RotationWordMoments.lean
section

/-! # Rescaling the projected increments in (25)

In large dimension use the common factor √(8/(dh)). The estimates
are expressed as quadratic forms, so no choice of basis is involved.
-/
namespace RotationWord
open Finset Real Twenty
open scoped RealInnerProductSpace
noncomputable section

variable {J E : Type*} [Fintype J] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {A : Action J E} {w : J → ℝ} {n D d p : ℕ} {h u : ℝ}

/-- The letter law is restricted to its support. -/
structure Moments (A : Action J E) (w : J → ℝ) (D d : ℕ) (u h : ℝ) : Prop where
  nn : ∀ a, 0 ≤ w a
  total : ∑ a, w a = 1
  jump : ∀ a, ‖A.step a‖ ≤ u
  mean : ‖∑ a, w a • A.step a‖ ≤ 1 / (D : ℝ) ^ 8
  variance : 2 / 5 * ((d : ℝ) * h) ≤ ∑ a, w a * ‖A.step a‖^2
  direction : ∀ x : E, (∑ a, w a * ⟪x, A.step a⟫^2) ≤ 7 * h*‖x‖^2

end
end RotationWord

end

-- RotationWordEscape.lean
section

/-! # Forcing a displacement by choosing letters

For the small-dimensional case it is enough to choose at each step
a letter attaining at least the mean increase in squared norm.
This avoids introducing a measure on all the words.
-/
namespace RotationWord.Action
open Finset
open scoped RealInnerProductSpace
noncomputable section
variable {J E : Type*} [Fintype J] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (A : Action J E) (w : J → ℝ) {K μ σ : ℝ}

omit [Fintype J] in
lemma append_one (u : List J) (a : J) :
    A.shift (u ++ [a]) = A.shift u + A.rot u (A.step a) := by
  rw [shift_append, shift, shift, map_zero, add_zero]

lemma increasing_letter (hw : ∀ a, 0 ≤ w a) (ht : ∑ a, w a = 1)
    (hm : ‖∑ a, w a • A.step a‖ ≤ μ)
    (hv : σ ≤ ∑ a, w a * ‖A.step a‖ ^ 2)
    (u : List J) (hu : ‖A.shift u‖ ≤ K) :
    ∃ a, ‖A.shift u‖^2 + σ - 2 * K * μ ≤ ‖A.shift (u ++ [a])‖^2 := by
  let x := (A.rot u).symm (A.shift u)
  have hx : ‖x‖ ≤ K := by simpa only [x, LinearIsometryEquiv.norm_map] using hu
  have hi : -(K * μ) ≤ ⟪x,∑ a, w a • A.step a⟫ := by
    exact (neg_le_neg (mul_le_mul hx hm (norm_nonneg _) ((norm_nonneg _).trans hx))).trans
      (abs_le.mp (abs_real_inner_le_norm _ _)).1
  have he (a : J) : w a * ‖A.shift (u ++ [a])‖^2 =
      w a * ‖A.shift u‖^2 + 2*⟪x, w a • A.step a⟫ + w a * ‖A.step a‖^2 := by
    have he' : ⟪x, A.step a⟫ = ⟪A.shift u, A.rot u (A.step a)⟫ := by
      rw [← (A.rot u).inner_map_map]
      simp only [x, LinearIsometryEquiv.apply_symm_apply]
    rw [append_one, norm_add_sq_real, LinearIsometryEquiv.norm_map, real_inner_smul_right, he']
    ring
  have ha : ‖A.shift u‖^2 + σ - 2 * K * μ ≤ ∑ a, w a * ‖A.shift (u ++ [a])‖^2 := by
    simp only [he, sum_add_distrib,← sum_mul,← mul_sum,← inner_sum, ht]
    linarith only [hi, hv]
  have hn : (univ : Finset J).Nonempty := by
    by_contra hem
    rw [not_nonempty_iff_eq_empty.mp hem, sum_empty] at ht
    exact zero_ne_one ht
  obtain ⟨a, _, ham⟩ := exists_max_image univ (fun a => ‖A.shift (u ++ [a])‖^2) hn
  refine ⟨a, ha.trans ?_⟩
  have h := sum_le_sum (s := univ) fun b hb =>
    mul_le_mul_of_nonneg_left (ham b hb) (hw b)
  rwa [← sum_mul, ht, one_mul] at h

theorem bounded_moment (hw : ∀ a, 0 ≤ w a) (ht : ∑ a, w a = 1)
    (hm : ‖∑ a, w a • A.step a‖ ≤ μ)
    (hv : σ ≤ ∑ a, w a * ‖A.step a‖ ^ 2)
    (m : ℕ) (hK : ∀ u : List J, u.length ≤ m → ‖A.shift u‖ ≤ K) :
    (m : ℝ) * (σ - 2 * K * μ) ≤ K ^ 2 := by
  have h (j : ℕ) (hj : j ≤ m) :
      ∃ u : List J, u.length = j ∧ (j : ℝ) * (σ - 2 * K * μ) ≤ ‖A.shift u‖^2 := by
    induction j with
    | zero => exact ⟨[], rfl, by simp [shift]⟩
    | succ j ih =>
      obtain ⟨u, hu, hu'⟩ := ih (by omega)
      obtain ⟨a, ha⟩ := A.increasing_letter w hw ht hm hv u (hK u (by omega))
      refine ⟨u ++ [a], by simp [hu],?_⟩
      rw [Nat.cast_succ]
      linarith only [hu', ha]
  obtain ⟨u, hu, he⟩ := h m le_rfl
  exact he.trans (pow_le_pow_left₀ (norm_nonneg _) (hK u hu.le) 2)

end
end RotationWord.Action

end

-- RotationWordShort.lean
section

/-! # Short class representatives in the small-dimensional case

Delete a segment when the two prefixes at its ends have the same
label. Right multiplication by the remaining suffix preserves the
operator distance.
-/
namespace RotationWord.Action
noncomputable section

variable {J E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : Action J E) {w : List J} {r M n H : ℕ} {q δ : ℝ}

theorem shorten_once (c : {w : List J // w.length ≤ r} → Fin M)
    (hc : ∀ u v, c u = c v → A.close n u v)
    (hw : w.length ≤ r) (hl : M ≤ w.length) :
    ∃ v : List J, v.length < w.length ∧ A.close n v w := by
  let pre (i : Fin (w.length + 1)) : {v : List J // v.length ≤ r} :=
    ⟨w.take i.val, by rw [List.length_take]; omega⟩
  obtain ⟨i, j, hij, he⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun i => c (pre i))
    (by rw [Fintype.card_fin, Fintype.card_fin]; omega)
  have ordered : ∃ i j : Fin (w.length + 1), i.val < j.val ∧ c (pre i) = c (pre j) := by
    rcases lt_or_gt_of_ne hij with h|h
    · exact ⟨i, j, h, he⟩
    · exact ⟨j, i, h, he.symm⟩
  obtain ⟨i, j, hij, he⟩ := ordered
  refine ⟨w.take i.val ++ w.drop j.val,?_,?_⟩
  · rw [List.length_append, List.length_take, List.length_drop]
    omega
  · have h := hc _ _ he
    have hx : A.rot w = A.rot (w.take j.val) * A.rot (w.drop j.val) := by
      rw [← rot_append, List.take_append_drop]
    rw [close, rot_append, hx, gap_right]
    exact h

theorem short_representative (c : {w : List J // w.length ≤ r} → Fin M)
    (hc : ∀ u v, c u = c v → A.close n u v)
    (he : Equivalence (fun u v : {w : List J // w.length ≤ r} => A.close n u v))
    (hw : w.length ≤ r) : ∃ v : List J, v.length < M ∧ v.length ≤ r ∧ A.close n v w := by
  let good (i : ℕ) := ∃ u : List J, u.length = i ∧ u.length ≤ r ∧ A.close n u w
  have h : ∃ i, good i := ⟨_, w, rfl, hw, he.refl ⟨w, hw⟩⟩
  classical
  obtain ⟨u, hk, hu, huw⟩ := Nat.find_spec h
  refine ⟨u,?_, hu, huw⟩
  by_contra! hl
  obtain ⟨v, hv, hvu⟩ := A.shorten_once c hc hu hl
  have hvr := hv.le.trans hu
  have hvw : A.close n v w :=
    he.trans (x := ⟨v, hvr⟩) (y := ⟨u, hu⟩) (z := ⟨w, hw⟩) hvu huw
  exact Nat.find_min h (hv.trans_eq hk) ⟨v, rfl, hvr, hvw⟩

theorem shift_bound (hq : ∀ a, ‖A.step a‖ ≤ q) (u : List J) :
    ‖A.shift u‖ ≤ (u.length : ℝ) * q := by
  induction u with
  | nil => simp [shift]
  | cons a u ih =>
    rw [shift, List.length_cons, Nat.cast_succ]
    refine (norm_add_le _ _).trans ?_
    rw [LinearIsometryEquiv.norm_map]
    linarith only [hq a, ih]

end
end RotationWord.Action

end

-- RotationWordEncoding.lean
section

/-! # Applying Lemma 20 to the labels in Lemma 21

A code for the rotations is also a code for the displacements, since
the latter vary by at most 4δ inside each fibre. Allow rescaling by
a real scalar before applying the small-ball estimate.
-/
namespace RotationWord
open Finset Twenty
noncomputable section
variable {J E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The read word data in the rotation word construction. -/
def readWord : ∀ j : ℕ, (Fin j → J) → List J
  | 0, _ => []
  | j + 1, q => readWord j (fun i => q i.castSucc) ++ [q (Fin.last j)]

@[simp] lemma read_length (j : ℕ) (q : Fin j → J) : (readWord j q).length = j := by
  induction j with
  | zero => rfl
  | succ j ih => simp [readWord, ih]

lemma read_extend {j : ℕ} (q : Fin j → J) (a : J) :
    readWord (j + 1) (extend q a) = readWord j q ++ [a] := by
  rw [readWord]
  simp only [extend, Fin.snoc_castSucc, Fin.snoc_last]

namespace Action
variable (A : Action J E)

variable [Fintype J] {t B δ : ℝ} {n m p r M H : ℕ} {w : J → ℝ}

end Action
end
end RotationWord

end

-- RotationWordBranch.lean
section

/-! # Large orders from the projected block estimates

The projection P need only be contractive with a norm-preserving lift.
No symmetry assumption is needed on the projected law. We adjoin
formal inverses at zero probability.
-/
namespace RotationWord
open WordBall Finset
open scoped RealInnerProductSpace
noncomputable section

variable {J E F V : Type*} [Fintype J] [Fintype V] [DecidableEq V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {S : Finset (Equiv.Perm V)} {n D s T d : ℕ} {h u : ℝ}

/-- The signed weight given by `Sum.elim w (fun _ => 0)`. -/
def signedWeight (w : J → ℝ) : J ⊕ J → ℝ := Sum.elim w (fun _ => 0)

end
end RotationWord

end

-- RotationWordWalk.lean
section

/-! # The large-order theorem for the projected walk

An index can label an entire block of steps. The projection and all
moment estimates are expressed in the ambient space.
-/
namespace RotationWord
open WordBall Walk Finset Real Module
open scoped RealInnerProductSpace
noncomputable section

variable {J F V : Type*} [Fintype J] [Fintype V] [DecidableEq V]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {S : Finset (Equiv.Perm V)} {n D s T d : ℕ} {h u : ℝ}

/-- The walk hom given by `MonoidHom.mk' M.ρ (by intro g k ext x exact M.mul g k x)`. -/
def walkHom (M : Walk.Model S F T) : Equiv.Perm V →* Rot F :=
  MonoidHom.mk' M.ρ (by
    intro g k
    ext x
    exact M.mul g k x)

end
end RotationWord

end

-- RotationWordProjected.lean
section

/-! # Applying polar compression to a conditioned block law -/
namespace RotationWord
open Walk WordBall Finset Real Module Five
open scoped RealInnerProductSpace
noncomputable section
variable {F V : Type*} [Fintype V] [DecidableEq V] [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {S : Finset (Equiv.Perm V)} {n D s T : ℕ} {u h : ℝ}

/-- The numerical defect norm used in the rotation word estimate. -/
def defectNorm (U : Submodule ℝ F) (V : Rot F) : ℝ :=
  ‖U.starProjection.comp V.toLinearIsometry.toContinuousLinearMap -
    V.toLinearIsometry.toContinuousLinearMap.comp U.starProjection‖

end
end RotationWord

end

-- SmallBallTailTrim.lean
section

/-! # Losses in the unnormalised moments on discarding a set of letters -/
namespace Twenty.Tail
open Finset
variable {I E : Type*} [Fintype I] [NormedAddCommGroup E]
    {w : I → ℝ} {ε δ : ℝ}

theorem split_sum {F : Type*} [AddCommMonoid F] (g : I → Prop) [DecidablePred g] (f : I → F) :
    (∑ i ∈ univ.filter g, f i) + (∑ i, if g i then 0 else f i) = ∑ i, f i := by
  rw [sum_filter,← sum_add_distrib]
  exact sum_congr rfl fun i _ => by by_cases h : g i <;> simp [h]

theorem retained_mass (g : I → Prop) [DecidablePred g]
    (hw : ∀ i, 0 ≤ w i) (ht : ∑ i, w i = 1)
    (b : I → ℝ) (htail : (∑ i, if g i then 0 else w i * (1 + b i ^ 2)) ≤ δ) :
    1 ≤ (∑ i ∈ univ.filter g, w i) + δ ∧ (∑ i ∈ univ.filter g, w i) ≤ 1 := by
  have he := (split_sum g w).trans ht
  refine ⟨he.symm.trans_le (add_le_add_right (le_trans (sum_le_sum ?_) htail) _),?_⟩
  · intro i _
    split
    · exact le_rfl
    · exact le_mul_of_one_le_right (hw i) (le_add_of_nonneg_right (sq_nonneg _))
  · exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun i _ _ => hw i)).trans_eq ht

theorem retained_mean [NormedSpace ℝ E] (g : I → Prop) [DecidablePred g] (b : I → ℝ) (Y : I → E)
    (hw : ∀ i, 0 ≤ w i) (hp : ∀ i, ‖Y i‖ ≤ b i)
    (htail : (∑ i, if g i then 0 else w i * (1 + b i ^ 2)) ≤ δ)
    (hm : ‖∑ i, w i • Y i‖ ≤ ε) :
    ‖∑ i ∈ univ.filter g, w i • Y i‖ ≤ ε + δ := by
  have he := split_sum g (fun i => w i • Y i)
  have hv : ‖∑ i, if g i then (0 : E) else w i • Y i‖ ≤ δ := by
    refine (norm_sum_le _ _).trans ((sum_le_sum ?_).trans htail)
    intro i _
    split
    · rw [norm_zero]
    · rw [norm_smul, Real.norm_of_nonneg (hw i)]
      exact mul_le_mul_of_nonneg_left (by
        linarith only [hp i, sq_nonneg (b i-1), sq_nonneg (b i)]) (hw i)
  rw [eq_sub_of_add_eq he]
  exact (norm_sub_le _ _).trans (add_le_add hm hv)

theorem retained_second (g : I → Prop) [DecidablePred g] (b : I → ℝ) (Y : I → E)
    (hw : ∀ i, 0 ≤ w i) (hp : ∀ i, ‖Y i‖ ≤ b i)
    (htail : (∑ i, if g i then 0 else w i * (1 + b i ^ 2)) ≤ δ) :
    (∑ i, w i * ‖Y i‖^2) ≤ (∑ i ∈ univ.filter g, w i * ‖Y i‖^2) + δ := by
  refine (split_sum g (fun i => w i * ‖Y i‖^2)).symm.trans_le
    (add_le_add_right (le_trans (sum_le_sum ?_) htail) _)
  intro i _
  split
  · exact le_rfl
  · exact mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (norm_nonneg _) (hp i) 2).trans
      (le_add_of_nonneg_left zero_le_one)) (hw i)

end Twenty.Tail

end

-- SmallBallTailLoss.lean
section

/-! # Numerical effect of conditioning on the moments -/
namespace Twenty.Tail
open Real
variable {D h m : ℝ} {d : ℕ}

theorem loss (hd : 1 ≤ d) (hD : 100 ≤ D) (hh : 1 ≤ h * D)
    (hm : 1 ≤ m + D ^ (-9 : ℝ)) :
    0 < m ∧
    D ^ (-10 : ℝ) + D ^ (-9 : ℝ) ≤ m * D ^ (-8 : ℝ) ∧
    2 / 5 * ((d : ℝ) * h) + D ^ (-9 : ℝ) ≤ (d : ℝ) * h / 2 - 3 * D ^ (-10 : ℝ) ∧
    6 * h + 3 * D ^ (-10 : ℝ) ≤ m * (7 * h) := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hD' : 1 ≤ D := by linarith only [hD]
  have hD₀ : 0 < D := zero_lt_one.trans_le hD'
  have hp : 0 ≤ D ^ (-9 : ℝ) := by positivity
  have he : D ^ (-10 : ℝ) ≤ D ^ (-9 : ℝ) := rpow_le_rpow_of_exponent_le hD' (by norm_num)
  have ha : D * (D ^ (-9 : ℝ)) = D ^ (-8 : ℝ) := by
    rw [show (-8 : ℝ) = 1 + (-9 : ℝ) by norm_num, rpow_add hD₀, rpow_one]
  have hb : D ^ 2 * D ^ (-9 : ℝ) ≤ 1 := by
    rw [← rpow_natCast,← rpow_add hD₀]
    exact rpow_le_one_of_one_le_of_nonpos hD' (by norm_num)
  have hc : 100 * D ^ (-9 : ℝ) ≤ D ^ (-8 : ℝ) :=
    (mul_le_mul_of_nonneg_right hD hp).trans_eq ha
  have he₁ : D ^ (-8 : ℝ) ≤ 1 := rpow_le_one_of_one_le_of_nonpos hD' (by norm_num)
  have he₂ : D ^ (-8 : ℝ) ≤ h := by
    rw [← ha]
    apply le_of_mul_le_mul_right _ hD₀
    linarith only [hb, hh]
  have hm' : 99 / 100 ≤ m := by linarith only [hc, he₁, hm]
  have hh' : 0 ≤ h := (show 0 ≤ D ^ (-8 : ℝ) by positivity).trans he₂
  refine ⟨by linarith only [hm'],?_,?_,?_⟩
  · linarith only [he, hc, hp, mul_le_mul_of_nonneg_right hm'
      (show 0 ≤ D ^ (-8 : ℝ) by positivity)]
  · linarith only [he, hc, hp, he₂, mul_le_mul_of_nonneg_right hd' hh']
  · linarith only [he, hc, hp, he₂, mul_le_mul_of_nonneg_right hm' hh']

end Twenty.Tail

end

-- TestAverage.lean
section

/-! # Mean error for a family of independent tests -/
namespace Four
open Finset Law Five
noncomputable section
variable {J V : Type*} [Fintype J] [Fintype V] [DecidableEq V] {s : ℕ}

theorem trial_marginal (w H : J → ℝ) (ht : ∑ j, w j = 1) (b : Fin s) :
    (∑ a : Fin s → J, trials w a * H (a b)) = ∑ j, w j * H j := by
  let f := fun (i : Fin s) (j : J) => w j * (if i = b then H j else 1)
  have h : (∏ i, ∑ j, f i j) = ∑ j, w j * H j := by
    rw [prod_eq_single b]
    · simp [f]
    · intro i _ hi
      simp [f, hi, ht]
    · simp
  rw [← h, Fintype.prod_sum (κ := fun _ : Fin s => J) f]
  refine sum_congr rfl fun a _ => ?_
  unfold f trials
  rw [prod_mul_distrib]
  simp

theorem trials_cost (w H : J → ℝ) (ht : ∑ j, w j = 1) :
    (∑ a : Fin s → J, trials w a * ∑ i, H (a i)) = (s : ℝ) * ∑ j, w j * H j := by
  simp_rw [mul_sum]
  rw [sum_comm]
  have he := trial_marginal (s := s) w H ht
  simp_rw [he]
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_sum]

/-- The test error given by `ν.E fun g => ∑ x, |(f x : ℝ) - a g (g x)|`. -/
def testError (ν : Prob V) (f : V → ℕ) (a : Equiv.Perm V → V → ℕ) : ℝ :=
  ν.E fun g => ∑ x, |(f x : ℝ) - a g (g x)|

end
end Four

end

-- OneTest.lean
section

/-! # A single test suffices

The starting labels have arbitrary finite index set I. All trials share
them, and trial i uses five more points. The predictor only sees the
images of these points and the point at which it is evaluated.
-/
namespace Four
open Finset Five Law
noncomputable section

variable {I J V : Type*} [Fintype I] [Fintype J] [Fintype V] [DecidableEq V] {s C : ℕ}

/-- The label set given by `I ⊕ (Fin s × Fin 5)`. -/
abbrev LabelSet (I : Type*) (s : ℕ) := I ⊕ (Fin s × Fin 5)

/-- The labels data in the four construction. -/
def labels (P : I → V) (Z : J → Fin 5 → V) (q : Fin s → J) :
    Fin (Fintype.card (LabelSet I s)) → V :=
  (Sum.elim P (fun a : Fin s × Fin 5 => Z (q a.1) a.2)) ∘
    (Fintype.equivFin (LabelSet I s)).symm

/-- The predict data in the four construction. -/
def predict (A : (I → V) → (Fin 5 → V) → V → ℕ)
    (Q : Fin (Fintype.card (LabelSet I s)) → V) (x : V) (i : Fin s) : ℕ :=
  let L := Q ∘ Fintype.equivFin (LabelSet I s)
  A (fun j => L (.inl j)) (fun k => L (.inr (i, k))) x

end
end Four

end

-- CountChange.lean
section

/-! # Perturbing counts of in-neighbors

An error in the starting set costs at most D edges. Graph errors are
counted only on rows that start in U. The estimate is deterministic.
-/
namespace Four
open Finset Five Equiv
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The sum over `z ∈ U` of `if (h z, h x) ∈ A then 1 else 0`. -/
def incoming (A : Finset (V × V)) (U : Finset V) (h : Perm V) (x : V) : ℕ :=
  ∑ z ∈ U, if (h z, h x) ∈ A then 1 else 0

/-- The sum over `x` of `|bit A (z, x) - bit B (h z, h x)|`. -/
def rowChange (A B : Finset (V × V)) (h : Perm V) (z : V) : ℝ :=
  ∑ x, |bit A (z, x) - bit B (h z, h x)|

/-- The sum over `z` of `|bit U z - bit W (g z)|`. -/
def setChange (U W : Finset V) (g : Perm V) : ℝ :=
  ∑ z, |bit U z - bit W (g z)|

/-- The uniform condition `∀ z, ((univ.filter (fun x => (z, x) ∈ A)).card : ℝ) ≤ D`. -/
def rowBound (A : Finset (V × V)) (D : ℝ) : Prop :=
  ∀ z, ((univ.filter (fun x => (z, x) ∈ A)).card : ℝ) ≤ D

theorem incoming_eq (A : Finset (V × V)) (U : Finset V) (h : Perm V) (x : V) :
    (incoming A U h x : ℝ) = ∑ z, bit U z * bit A (h z, h x) := by
  unfold incoming bit
  simp only [Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, ite_mul, one_mul, zero_mul]
  conv_rhs => rw [← sum_filter, filter_mem_eq_inter, univ_inter]

theorem row_total {C : Finset (V × V)} {D : ℝ} (hc : rowBound C D)
    (g : Perm V) (z : V) : ∑ x, bit C (g z, g x) ≤ D := by
  rw [Equiv.sum_comp g (fun y => bit C (g z, y))]
  unfold bit
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  exact hc _

lemma entry_change (a b c u v : ℝ) (hu : 0 ≤ u) (hc : 0 ≤ c) :
    |u * b-v * c| ≤ u * (|a-b|+|a-c|) + |u-v| * c := by
  calc
    _ = |u * (b-c) + (u-v) * c| := by ring_nf
    _ ≤ |u * (b-c)| + |(u-v) * c| := abs_add_le _ _
    _ ≤ _ := by
      rw [abs_mul, abs_mul, abs_of_nonneg hu, abs_of_nonneg hc]
      refine add_le_add (mul_le_mul_of_nonneg_left ?_ hu) le_rfl
      rw [abs_sub_comm a b]
      exact abs_sub_le _ _ _

theorem change_counts (A B C : Finset (V × V)) (U W : Finset V) (h g : Perm V)
    {D : ℝ} (hc : rowBound C D) :
    (∑ x, |(incoming B U h x : ℝ) - incoming C W 1 (g x)|) ≤
      (∑ z ∈ U, rowChange A B h z) + (∑ z ∈ U, rowChange A C g z) + D * setChange U W g := by
  let cost (z x : V) :=
    bit U z * (|bit A (z, x) - bit B (h z, h x)| + |bit A (z, x) - bit C (g z, g x)|) +
      |bit U z - bit W (g z)| * bit C (g z, g x)
  have hx (x : V) : |(incoming B U h x : ℝ) - incoming C W 1 (g x)| ≤ ∑ z, cost z x := by
    rw [incoming_eq, incoming_eq]
    simp only [Perm.one_apply]
    rw [← Equiv.sum_comp g (fun y => bit W y * bit C (y, g x)),← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun z _ => ?_)
    unfold cost
    apply entry_change <;> unfold bit <;> split <;> norm_num
  have hz (z : V) : (∑ x, cost z x) ≤
      (if z ∈ U then rowChange A B h z + rowChange A C g z else 0) +
        D * |bit U z - bit W (g z)| := by
    unfold cost rowChange
    rw [sum_add_distrib,← mul_sum,← mul_sum, sum_add_distrib]
    have ht := mul_le_mul_of_nonneg_left (row_total hc g z) (abs_nonneg (bit U z - bit W (g z)))
    rw [mul_comm _ D] at ht
    refine add_le_add ?_ ht
    by_cases hu : z ∈ U <;> simp [bit, hu]
  refine (sum_le_sum (s := univ) fun x _ => hx x).trans ?_
  rw [sum_comm]
  refine (sum_le_sum (s := univ) fun z _ => hz z).trans_eq ?_
  rw [sum_add_distrib,← sum_filter, filter_mem_eq_inter, univ_inter, sum_add_distrib,← mul_sum]
  rfl

end
end Four

end

-- DrawGraph.lean
section

/-! # Independent graph labels and permutations

The random graph used for testing is indexed by hZ, where Z is a
uniform tuple and h has law σ. Reindexing Z preserves independence.
-/
namespace Four
open Finset Equiv LowDegree Law Five
noncomputable section

/-- The family functions of type `Tuple V 5 → Finset (V × V)`. -/
abbrev Family (V : Type*) := Tuple V 5 → Finset (V × V)
/-- The draw given by `Tuple V 5 × Perm V`. -/
abbrev Draw (V : Type*) := Tuple V 5 × Perm V
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The graph weight given by `(Fintype.card (Tuple V 5) : ℝ)⁻¹ * p.w a.2`. -/
def graphWeight (p : Prob V) (a : Draw V) : ℝ :=
  (Fintype.card (Tuple V 5) : ℝ)⁻¹ * p.w a.2

/-- The edge cost given by `rowChange (A a.1) (A (onTuple 5 a.2 a.1)) a.2 z`. -/
def edgeCost (A : Family V) (a : Draw V) (z : V) : ℝ :=
  rowChange (A a.1) (A (onTuple 5 a.2 a.1)) a.2 z

/-- The sum over `a` of `graphWeight p a * edgeCost A a z`. -/
def rowMean (A : Family V) (p : Prob V) (z : V) : ℝ :=
  ∑ a, graphWeight p a * edgeCost A a z

end
end Four

end

-- TestCost.lean
section

/-! # Mean cost of transporting a test

For a fixed U there are three contributions. Two are sums of row
means over U and the third is the mean transport error of U itself.
-/
namespace Four
open Finset Equiv LowDegree Law Five
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The graph test given by `incoming (A (onTuple 5 a.2 a.1)) U a.2 x`. -/
def graphTest (A : Family V) (U : Finset V) (a : Draw V) (x : V) : ℕ :=
  incoming (A (onTuple 5 a.2 a.1)) U a.2 x

/-- The prediction given by `incoming (A (onTuple 5 g a.1)) (W g) 1 y`. -/
def prediction (A : Family V) (W : Perm V → Finset V) (a : Draw V) (g : Perm V) (y : V) : ℕ :=
  incoming (A (onTuple 5 g a.1)) (W g) 1 y

/-- The sum over `a` of `graphWeight σ a * testError ν (graphTest A U a) (prediction A W a)`. -/
def predictionCost (A : Family V) (σ ν : Prob V) (U : Finset V)
    (W : Perm V → Finset V) : ℝ :=
  ∑ a, graphWeight σ a * testError ν (graphTest A U a) (prediction A W a)

end
end Four

end

-- EncodeGraph.lean
section

/-! # Recovering the test values from the images of labels -/
namespace Four
open Finset Law Equiv Five LowDegree
noncomputable section
variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I] {C s : ℕ}

open scoped Classical in
/-- The test labels given by `a.1`. -/
def testLabels (a : Draw V) : Fin 5 → V := a.1

open scoped Classical in
/-- The lookup graph given by `if h : Function.Injective Z then A ⟨Z, h⟩ else ∅`. -/
def lookupGraph (A : Family V) (Z : Fin 5 → V) : Finset (V × V) :=
  if h : Function.Injective Z then A ⟨Z, h⟩ else ∅

omit [Fintype V] in
open scoped Classical in
lemma lookup_image (A : Family V) (Z : Tuple V 5) (g : Perm V) :
    lookupGraph A (g ∘ Z) = A (onTuple 5 g Z) := by
  unfold lookupGraph
  rw [dite_eq_left (g.injective.comp Z.injective)]
  rfl

open scoped Classical in
/-- The graph decoder given by `incoming (lookupGraph A Z) (R Y) 1`. -/
def graphDecoder (A : Family V) (R : (I → V) → Finset V)
    (Y : I → V) (Z : Fin 5 → V) : V → ℕ :=
  incoming (lookupGraph A Z) (R Y) 1

open scoped Classical in
/-- The numerical pair failure used in the four estimate. -/
def pairFailure (A : Family V) (σ : Prob V) (U : Finset V) (x y : V) : ℝ :=
  (Fintype.card (Tuple V 5) : ℝ)⁻¹ * ∑ Z, σ.E (fun h =>
    if incoming (A Z) U h x = incoming (A Z) U h y then (1 : ℝ) else 0)

end
end Four

end

-- AverageCost.lean
section

/-! # Estimating the prediction error by averaging over the initial labels -/
namespace Four
open Finset LowDegree Law Five Equiv
noncomputable section
variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I]

/-- Choose the starting labels before revealing any of the tests. -/
theorem choose_trial (w c : I → ℝ) (H : Finset I) {b : ℝ} (hb : 0 < b)
    (hw : ∀ i, 0 ≤ w i) (hc : ∀ i, 0 ≤ c i)
    (hh : 1 / 2 ≤ ∑ i ∈ H, w i)
    (he : ∑ i, w i * c i ≤ b / 3) :
    ∃ i ∈ H, c i ≤ b := by
  by_contra! h
  have h' : 1 / 2 * b ≤ ∑ i, w i * c i := by
    refine (mul_le_mul_of_nonneg_right hh hb.le).trans ?_
    rw [sum_mul]
    refine (sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (h i hi).le (hw i)).trans ?_
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => mul_nonneg (hw i) (hc i))
  linarith only [h', hb, he]

end
end Four

end

end BabaiDiameter
