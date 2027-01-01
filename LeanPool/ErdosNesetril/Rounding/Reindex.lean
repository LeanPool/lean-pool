/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Walk.Operations
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import LeanPool.ErdosNesetril.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Probability.Moments.SubGaussian
public import Mathlib.Probability.ProbabilityMassFunction.Integrals
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.Option
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Combinatorics.SimpleGraph.Walk.Maps
public import Mathlib.Combinatorics.SimpleGraph.Walk.Decomp
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Combinatorics.SimpleGraph.Walk.Counting
public import Mathlib.Data.Finset.Max
public import Mathlib.Order.Interval.Finset.Nat

/-! Balls of the conflict graph for dependencies in Section 5. -/

@[expose] public section

/- EN.Rounding.EventBounds -/
section
/- EN.Rounding.Balls -/
section


namespace EN.Rounding
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Finite ball of walks of length at most n in the original graph. -/
def roundBall (x : V) : ℕ → Finset V
  | 0 => {x}
  | n+1 => roundBall x n ∪ (roundBall x n).biUnion (fun y => G.neighborFinset y)

theorem roundBall_mono (x : V) {m n : ℕ} (hm : m ≤ n) : roundBall G x m ⊆ roundBall G x n := by
  induction hm with
  | refl => exact subset_refl _
  | step h ih => exact ih.trans subset_union_left

theorem roundBall_walk (x y : V) (n : ℕ) : y ∈ roundBall G x n ↔ ∃ p : G.Walk x y, p.length ≤ n
  := by
  induction n generalizing y with
  | zero =>
    simp only [roundBall,mem_singleton,Nat.le_zero]
    constructor
    · rintro rfl; exact ⟨.nil,rfl⟩
    · rintro ⟨p,hp⟩; cases p with
      | nil => rfl
      | cons e p => simp at hp
  | succ n ih =>
    constructor
    · intro h
      rcases mem_union.mp h with hy | hy
      · obtain ⟨p,hp⟩ := (ih y).mp hy; exact ⟨p,by omega⟩
      · obtain ⟨u,hu,hy⟩ := mem_biUnion.mp hy
        obtain ⟨p,hp⟩ := (ih u).mp hu
        exact ⟨p.concat ((G.mem_neighborFinset _ _).mp hy),by simp; omega⟩
    · rintro ⟨p,hp⟩
      cases h : p.reverse with
      | nil =>
        have he := SimpleGraph.Walk.reverse_reverse p
        rw [h] at he
        exact mem_union_left _ ((ih _).mpr ⟨.nil,by simp⟩)
      | @cons y u x hy q =>
        have hlen := p.length_reverse
        rw [h] at hlen
        simp only [SimpleGraph.Walk.length_cons] at hlen
        have hq : q.reverse.length ≤ n := by
          rw [q.length_reverse]
          omega
        exact mem_union_right _
          (mem_biUnion.mpr ⟨u, (ih u).mpr ⟨q.reverse, hq⟩, (G.mem_neighborFinset _ _).mpr hy.symm⟩)

theorem roundBall_comp {x y z : V} {m n : ℕ} (hy : y ∈ roundBall G x m)
    (hz : z ∈ roundBall G y n) : z ∈ roundBall G x (m+n) := by
  obtain ⟨p,hp⟩ := (roundBall_walk G _ _ _).mp hy
  obtain ⟨q,hq⟩ := (roundBall_walk G _ _ _).mp hz
  exact (roundBall_walk G _ _ _).mpr ⟨p.append q,by rw [p.length_append]; omega⟩

theorem roundBall_neighbor {x y : V} (ha : G.Adj x y) : y ∈ roundBall G x 1 :=
  (roundBall_walk G x y 1).mpr ⟨.cons ha .nil,le_rfl⟩

theorem roundBall_card (D : ℕ) (hdeg : ∀ x, G.degree x ≤ D) (x : V) (n : ℕ) :
    (roundBall G x n).card ≤ (D+1)^n := by
  induction n with
  | zero => simp [roundBall]
  | succ n ih =>
    apply (card_union_le _ _).trans
    have h : ((roundBall G x n).biUnion (fun y => G.neighborFinset y)).card ≤ (roundBall G x
      n).card*D := by
      apply card_biUnion_le.trans
      simpa using sum_le_sum (s := roundBall G x n) (fun y _ => hdeg y)
    rw [pow_succ,Nat.mul_add,Nat.mul_one]
    exact (Nat.add_le_add ih (h.trans (Nat.mul_le_mul_right D ih))).trans_eq (Nat.add_comm ..)

theorem roundBall_dependency_count (radius D : ℕ) (hdeg : ∀ x, G.degree x ≤ D) (x : V) :
    (by classical exact (univ.filter fun y => ¬Disjoint (roundBall G x radius) (roundBall G y
      radius)).card) ≤ (D+1)^(radius + radius) := by
  classical
  apply (card_le_card (t := roundBall G x (radius + radius)) ?_).trans (roundBall_card G D hdeg x
    (radius + radius))
  intro y hy
  obtain ⟨z,hboth⟩ := not_disjoint_iff_nonempty_inter.mp (mem_filter.mp hy).2
  obtain ⟨hx,hz⟩ := mem_inter.mp hboth
  obtain ⟨p,hp⟩ := (roundBall_walk G y z radius).mp hz
  exact roundBall_comp G hx ((roundBall_walk G z y radius).mpr ⟨p.reverse,by simpa using hp⟩)
end EN.Rounding
end

/- EN.Rounding.LargeParameters -/
section
/- Uniform parameter estimates for the colour-round asymptotics in Section 5. -/

namespace EN.Rounding

open Filter
open scoped Topology

/-- A fixed power of N times exp(A−c N^x) tends to zero when c,x>0. -/
theorem tendsto_pow_mul_exp_sub (q : ℕ) (A c x : ℝ) (hc : 0 < c) (hx : 0 < x) :
    Tendsto (fun N : ℝ => N ^ q * Real.exp (A - c * N ^ x)) atTop (𝓝 0) := by
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((q : ℝ) / x) c hc).comp
    (tendsto_rpow_atTop hx)
  have h' := h.const_mul (Real.exp A)
  simp only [mul_zero] at h'
  refine h'.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with N hN
  simp only [Function.comp_apply]
  rw [← Real.rpow_mul hN, show x * ((q : ℝ) / x) = q from by field_simp,
    Real.rpow_natCast, Real.exp_sub, neg_mul, Real.exp_neg]
  ring

end EN.Rounding
end

/- EN.Rounding.FiniteLaw -/
section
/- Finite expectations for Section 5. Adapted from the finite-law module
in the formalisation of Vu’s list-colouring theorem. -/

namespace EN.Rounding
open Finset

/-- A probability law on a finite outcome space; zero-mass outcomes are allowed. -/
structure FiniteLaw (Ω : Type*) [Fintype Ω] where
  /-- The probability mass assigned to each point of the finite sample space. -/
  mass : Ω → ℝ
  nonneg : ∀ u, 0 ≤ mass u
  total : ∑ u, mass u = 1

namespace FiniteLaw
variable {Ω : Type*} [Fintype Ω] (p : FiniteLaw Ω)

/-- Expectation of a real-valued function under the finite law. -/
noncomputable def mean (f : Ω → ℝ) : ℝ := ∑ u, p.mass u*f u

@[simp] theorem mean_const (c : ℝ) : p.mean (fun _ => c) = c := by simp [mean,←sum_mul,p.total]
theorem mean_add (f g : Ω → ℝ) : p.mean (fun u => f u + g u) = p.mean f+p.mean g := by simp
  [mean,mul_add,sum_add_distrib]
theorem mean_sub (f g : Ω → ℝ) : p.mean (fun u => f u - g u) = p.mean f-p.mean g := by simp
  [mean,mul_sub,sum_sub_distrib]
theorem mean_smul (a : ℝ) (f : Ω → ℝ) : p.mean (fun u => a*f u) = a*p.mean f := by simp
  [mean,mul_left_comm,mul_sum]
theorem mean_mono {f g : Ω → ℝ} (h : ∀ u, f u ≤ g u) : p.mean f ≤ p.mean g :=
  sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (h u) (p.nonneg u)
theorem mean_nonneg (f : Ω → ℝ) (h : ∀ u, 0 ≤ f u) : 0 ≤ p.mean f :=
  sum_nonneg fun u _ => mul_nonneg (p.nonneg u) (h u)

end FiniteLaw
end EN.Rounding
end

/- EN.Rounding.ProductLaw -/
section
/- Product laws and disjoint-coordinate independence for Section 5. -/

namespace EN.Rounding
open Finset
namespace FiniteLaw
variable {I X : Type*} [Fintype I] [DecidableEq I] [Fintype X]

/-- Product law on a finite family of independent coordinates. -/
noncomputable def independent (q : I → FiniteLaw X) : FiniteLaw (I → X) := by
  classical
  exact ⟨fun a => ∏ i, (q i).mass (a i),fun _ => prod_nonneg (fun i _ => (q i).nonneg _),
    by rw [← Fintype.prod_sum]; simp [FiniteLaw.total]⟩

/-- The function is constant on inputs agreeing at every coordinate in the set. -/
def determinedBy {Y : Type*} (S : Finset I) (f : (I → X) → Y) : Prop :=
  ∀ a b, (∀ i ∈ S, a i = b i) → f a = f b

theorem independent_product (q : I → FiniteLaw X) (g : I → X → ℝ) :
    (independent q).mean (fun a => ∏ i, g i (a i)) = ∏ i, (q i).mean (g i) := by
  classical
  simp only [independent,mean,Fintype.prod_sum,prod_mul_distrib]

theorem coordinate_mean (q : I → FiniteLaw X) (i : I) (g : X → ℝ) :
    (independent q).mean (fun a => g (a i)) = (q i).mean g := by
  classical
  let h (j : I) (v : X) := if j=i then g v else 1
  have h1 (a : I → X) : ∏ j, h j (a j) = g (a i) := by simp [h]
  have hh := independent_product q h
  simp_rw [h1] at hh
  rw [hh,prod_eq_single i]
  · simp [h]
  · intro j _ hji; simp [h,hji,mean_const]
  · simp

/-- Functions of disjoint sets of coordinates factor in expectation.
Swapping the T-coordinates of two independent samples preserves their joint
mass and lets the two functions be evaluated on separate samples. -/
theorem independent_disjoint (q : I → FiniteLaw X) (S T : Finset I)
    (f g : (I → X) → ℝ) (hf : determinedBy S f) (hg : determinedBy T g) (hd : Disjoint S T) :
    (independent q).mean (fun a => f a*g a) = (independent q).mean f * (independent q).mean g := by
  classical
  let μ := independent q
  let swap (a b : I → X) (i : I) := if i ∈ T then b i else a i
  let e : ((I → X) × (I → X)) ≃ ((I → X) × (I → X)) := {
    toFun := fun ab => (swap ab.1 ab.2,swap ab.2 ab.1)
    invFun := fun ab => (swap ab.1 ab.2,swap ab.2 ab.1)
    left_inv := by intro ab; ext i <;> by_cases hi : i ∈ T <;> simp [swap,hi]
    right_inv := by intro ab; ext i <;> by_cases hi : i ∈ T <;> simp [swap,hi] }
  have hmass (a b : I → X) : μ.mass (swap a b) * μ.mass (swap b a) = μ.mass a * μ.mass b := by
    simp only [μ,independent,←prod_mul_distrib]
    apply prod_congr rfl
    intro i _
    by_cases h : i ∈ T <;> simp [swap,h,mul_comm]
  have hswap (a b : I → X) : f (swap a b) = f a ∧ g (swap a b) = g b := by
    exact ⟨hf _ _ (fun i hi => ite_eq_right (fun ht => disjoint_left.mp hd hi ht)),hg _ _ (fun i
      hi => ite_eq_left hi)⟩
  let A (ab : (I → X) × (I → X)) := (μ.mass ab.1 * μ.mass ab.2)*(f ab.1*g ab.2)
  let B (ab : (I → X) × (I → X)) := (μ.mass ab.1 * μ.mass ab.2)*(f ab.1*g ab.1)
  have eq : ∑ ab, A ab = ∑ ab, B ab := by
    apply Fintype.sum_equiv e
    intro ab
    change _ = (μ.mass (swap ab.1 ab.2) * μ.mass (swap ab.2 ab.1))*(f (swap ab.1 ab.2)*g (swap
      ab.1 ab.2))
    rw [hmass,(hswap ..).1,(hswap ..).2]
  have ha : ∑ ab, A ab = μ.mean f * μ.mean g := by
    rw [Fintype.sum_prod_type]
    unfold A mean
    rw [sum_mul]
    simp only [mul_sum]
    apply sum_congr rfl; intro a _; apply sum_congr rfl; intro b _; ring
  have hb : ∑ ab, B ab = μ.mean (fun a => f a*g a) := by
    rw [Fintype.sum_prod_type]
    apply sum_congr rfl
    intro a _
    change (∑ b, μ.mass a*μ.mass b*(f a*g a)) = _
    simp_rw [show ∀ b, μ.mass a*μ.mass b*(f a*g a) = (μ.mass a*(f a*g a))*μ.mass b from fun _ =>
      by ring]
    rw [← mul_sum,μ.total,mul_one]
  exact hb.symm.trans (eq.symm.trans ha)
end FiniteLaw
end EN.Rounding
end

/- EN.Rounding.LocalLemma -/
section
/- The finite Lovász local lemma for the colour-round tests in Section 5. -/

namespace EN.Rounding
open Finset

private theorem avoidance_chain {I : Type*} [DecidableEq I] (P : Finset I → ℝ)
    (x : I → ℝ) (hx : ∀ i, x i ≤ 1) (S T : Finset I) (hTS : T ⊆ S)
    (step : ∀ U ⊂ S, ∀ i ∉ U, (1 - x i) * P U ≤ P (insert i U)) :
    P T * ∏ j ∈ S \ T, (1-x j) ≤ P S := by
  have aux (R : Finset I) (hR : R ⊆ S \ T) :
      P T * ∏ j ∈ R, (1-x j) ≤ P (T ∪ R) := by
    induction R using Finset.induction_on with
    | empty => simp
    | @insert j R hj ih =>
      have hjst := mem_sdiff.mp (hR (mem_insert_self _ _))
      have hr : R ⊆ S \ T := fun z hz => hR (mem_insert_of_mem hz)
      have hu : T ∪ R ⊆ S := union_subset hTS (hr.trans sdiff_subset)
      have hjout : j ∉ T ∪ R := by simp [hj, hjst.2]
      have hstrict : T ∪ R ⊂ S := Finset.ssubset_iff_subset_ne.mpr
        ⟨hu, fun heq => hjout (heq ▸ hjst.1)⟩
      have hinsert : T ∪ insert j R = insert j (T ∪ R) := by ext; simp
      rw [prod_insert hj, hinsert, mul_left_comm]
      exact (mul_le_mul_of_nonneg_left (ih hr) (sub_nonneg.mpr (hx j))).trans
        (step _ hstrict j hjout)
  simpa only [union_sdiff_of_subset hTS] using aux (S \ T) (subset_refl _)

/-- Multiplicative induction underlying the finite asymmetric Local Lemma.
`P S` is the probability of avoiding `S`. The recurrence follows by
dropping dependent events from the conditioning set. -/
theorem local_lemma_product {I : Type*} [DecidableEq I] (P : Finset I → ℝ)
    (p x : I → ℝ) (Γ : I → Finset I)
    (hP : ∀ S, 0 ≤ P S) (h₀ : P ∅ = 1) (hx₀ : ∀ i, 0 ≤ x i) (hx : ∀ i, x i ≤ 1)
    (hsmall : ∀ i, p i ≤ x i * ∏ j ∈ Γ i, (1 - x j))
    (hrec : ∀ S, ∀ i ∉ S, P S - P (insert i S) ≤ p i * P (S \ Γ i)) (S : Finset I) :
    ∏ j ∈ S, (1-x j) ≤ P S := by
  have step (T : Finset I) : ∀ i ∉ T, (1-x i) * P T ≤ P (insert i T) := by
    induction T using Finset.strongInductionOn with
    | _ T ih =>
      intro i hi
      let U := T \ Γ i
      have hchain := avoidance_chain P x hx T U sdiff_subset ih
      have hsub : T \ U ⊆ Γ i := by
        dsimp [U]
        rw [sdiff_sdiff_self_left]
        exact inter_subset_right
      have hprod : (∏ j ∈ Γ i, (1-x j)) ≤ ∏ j ∈ T \ U, (1-x j) :=
        prod_le_prod_of_subset_of_le_one₀ hsub (fun j _ => sub_nonneg.mpr (hx j))
          (fun j _ _ => sub_le_self _ (hx₀ j))
      have hbound : p i * P U ≤ x i * P T := by
        calc
          _ ≤ (x i * ∏ j ∈ Γ i, (1-x j)) * P U := mul_le_mul_of_nonneg_right (hsmall i) (hP U)
          _ = x i * (P U * ∏ j ∈ Γ i, (1-x j)) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left
            ((mul_le_mul_of_nonneg_left hprod (hP U)).trans hchain) (hx₀ i)
      have h := (hrec T i hi).trans hbound
      linarith
  have h := avoidance_chain P x hx S ∅ (empty_subset _) (fun T _ => step T)
  simpa [h₀] using h

theorem one_sub_sum_le_prod {I : Type*} (s : Finset I) (w : I → ℝ)
    (h₀ : ∀ i, 0 ≤ w i) (h₁ : ∀ i, w i ≤ 1) :
    1 - ∑ i ∈ s, w i ≤ ∏ i ∈ s, (1-w i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [sum_insert hi, prod_insert hi]
    calc
      _ ≤ (1-w i)*(1-∑ j ∈ s, w j) := by
        nlinarith [mul_nonneg (h₀ i) (sum_nonneg (s := s) (fun j _ => h₀ j))]
      _ ≤ _ := mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr (h₁ i))

end EN.Rounding
end

/- EN.Rounding.CoordinateLLL -/
section
/- Finite-coordinate form of the local lemma used in Section 5. -/

namespace EN.Rounding
open Finset

/-- The indicator of an event, as a real number. -/
noncomputable def eventIndicator (p : Prop) : ℝ := by
  classical
  exact if p then 1 else 0

namespace FiniteLaw
variable {Ω : Type*} [Fintype Ω]

/-- The probability of an event, computed as the expectation of its indicator. -/
noncomputable def chance (p : FiniteLaw Ω) (E : Ω → Prop) : ℝ := by
  classical exact p.mean fun a => if E a then 1 else 0

theorem chance_nonneg (p : FiniteLaw Ω) (E : Ω → Prop) : 0 ≤ p.chance E :=
  p.mean_nonneg _ (fun a => by split <;> norm_num)

theorem exists_of_chance_pos (p : FiniteLaw Ω) (E : Ω → Prop) (h : 0 < p.chance E) :
    ∃ a, 0 < p.mass a ∧ E a := by
  classical
  by_contra! hn
  have hz (a : Ω) : p.mass a*(if E a then (1:ℝ) else 0) = 0 := by
    by_cases he : E a
    · have hm : p.mass a = 0 := (p.nonneg a).antisymm' (le_of_not_gt (fun h => hn a h he))
      simp [hm]
    · simp [he]
  have h0 : p.chance E = 0 := sum_eq_zero (fun a _ => hz a)
  linarith

/-- Finite product-space Local Lemma with the dependency graph constructed
from the coordinates determining each bad event. -/
theorem coordinate_local_lemma {I X J : Type*} [Fintype I] [DecidableEq I] [Fintype X]
    [Fintype J] (q : I → FiniteLaw X) (A : J → (I → X) → Prop)
    (S : J → Finset I) (hdet : ∀ j, determinedBy (S j) (A j)) (t : J → ℝ) (ht : ∀ j, 0 ≤ t j ∧ t j
      < 1)
    (hsmall : ∀ j, (independent q).chance (A j) ≤ t j *
      (by classical exact ∏ k ∈ univ.filter (fun k => ¬Disjoint (S j) (S k)), (1 - t k))) :
    ∃ a : I → X, 0 < (independent q).mass a ∧ ∀ j, ¬A j a := by
  classical
  let μ := independent q
  let Γ j := univ.filter (fun k => ¬Disjoint (S j) (S k))
  let ok (T : Finset J) (a : I → X) := ∀ j ∈ T, ¬A j a
  let P (T : Finset J) := μ.chance (ok T)
  have hstep (T : Finset J) (i : J) (_ : i ∉ T) : P T-P (insert i T) ≤ μ.chance (A i)*P (T \ Γ i)
    := by
    let U := T \ Γ i
    let left (a : I → X) : ℝ := if A i a then 1 else 0
    let right (a : I → X) : ℝ := if ok U a then 1 else 0
    have hleft : determinedBy (S i) left := by
      intro a b h; dsimp [left]; rw [hdet i a b h]
    have hright : determinedBy (U.biUnion S) right := by
      intro a b hab
      have hh : ok U a ↔ ok U b := by
        unfold ok
        apply forall_congr'; intro j
        by_cases hj : j ∈ U
        · rw [hdet j a b (fun x hx => hab x (mem_biUnion.mpr ⟨j,hj,hx⟩))]
        · simp [hj]
      simp only [right,hh]
    have hd : Disjoint (S i) (U.biUnion S) := disjoint_left.mpr (by
      intro v hi hu
      obtain ⟨j,hj,hv⟩ := mem_biUnion.mp hu
      exact (mem_sdiff.mp hj).2 (mem_filter.mpr ⟨mem_univ _,fun h => disjoint_left.mp h hi hv⟩))
    have hind := independent_disjoint q _ _ left right hleft hright hd
    have hind' : μ.mean (fun a => left a*right a) = μ.chance (A i)*P U := by
      apply hind.trans
      congr 2
      funext a
      by_cases h : ok U a <;> simp [right,h]
    rw [← hind']
    change μ.mean _ - μ.mean _ ≤ _
    rw [← mean_sub]
    apply μ.mean_mono
    intro a
    have hi : ok (insert i T) a ↔ ¬A i a ∧ ok T a := by simp [ok]
    by_cases hv : ok T a
    · have hu : ok U a := fun j hj => hv j (mem_sdiff.mp hj).1
      by_cases he : A i a <;> simp [left,right,hi,hv,hu,he]
    · by_cases he : A i a <;> by_cases hu : ok U a <;> simp [left,right,hi,hv,he,hu]
  have hzero : P ∅ = 1 := by simp [P,chance,ok,mean_const]
  have hh := local_lemma_product P (fun i => μ.chance (A i)) t Γ
    (fun T => chance_nonneg μ _) hzero (fun i => (ht i).1) (fun i => (ht i).2.le) hsmall hstep univ
  obtain ⟨a,hm,ha⟩ := exists_of_chance_pos μ (ok univ)
    ((prod_pos (fun j _ => sub_pos.mpr (ht j).2)).trans_le hh)
  exact ⟨a,hm,fun j => ha j (mem_univ _)⟩
theorem coordinate_lll_small_mass {I X J : Type*} [Fintype I] [DecidableEq I] [Fintype X]
    [Fintype J] (q : I → FiniteLaw X) (A : J → (I → X) → Prop)
    (S : J → Finset I) (hdet : ∀ j, determinedBy (S j) (A j))
    (hp : ∀ j, (independent q).chance (A j) < 1 / 2)
    (hdep : ∀ j, (by
      classical
      exact ∑ k ∈ univ.filter (fun k => ¬Disjoint (S j) (S k)),
        (independent q).chance (A k)) ≤ (1 / 4 : ℝ)) :
    ∃ a : I → X, 0 < (independent q).mass a ∧ ∀ j, ¬A j a := by
  classical
  let p j := (independent q).chance (A j)
  let Γ j := univ.filter fun k => ¬Disjoint (S j) (S k)
  have ht i : 0 ≤ 2 * p i ∧ 2 * p i < 1 := by
    refine ⟨mul_nonneg (by norm_num) (chance_nonneg _ _), ?_⟩
    dsimp [p]
    linarith [hp i]
  apply coordinate_local_lemma q A S hdet (fun j => 2*p j) ht
  intro i
  have hh := one_sub_sum_le_prod (Γ i) (fun j => 2*p j) (fun j => (ht j).1) (fun j => (ht j).2.le)
  rw [←mul_sum] at hh
  have hd : ∑ j ∈ Γ i, p j ≤ 1/4 := hdep i
  have hlo : 1/2 ≤ ∏ j ∈ Γ i, (1-2*p j) := by linarith
  exact (by ring : p i = (2*p i)*(1/2)).le.trans (mul_le_mul_of_nonneg_left hlo (ht i).1)
end FiniteLaw
end EN.Rounding
end

/- EN.Rounding.IterationParameters -/
section
/- Choices of the uniform round parameters in Section 5. -/

namespace EN.Rounding

open scoped BigOperators

private theorem exp_neg_le_inv_one_add {x : ℝ} (hx : 0 ≤ x) :
    Real.exp (-x) ≤ (1 + x)⁻¹ := by
  rw [Real.exp_neg]
  exact inv_anti₀ (by positivity) (by linarith [Real.add_one_le_exp x])

/-- Parameters for the fixed geometric schedule in Section 5, chosen before the size bound N₀. -/
theorem choose_iteration_parameters (K ε C₁ : ℝ) (hK : 0 < K) (hε : 0 < ε) (hC₁ : 0 ≤ C₁) :
    ∃ γ : ℝ, ∃ J : ℕ, 0 < γ ∧
      Real.exp (-((J : ℝ) * γ / K)) ≤ ε / (8 * (C₁ + 1)) ∧
      γ / (1 - Real.exp (-(γ / K))) ≤ K + ε / 3 := by
  let γ := ε / 3
  have hγ : 0 < γ := by unfold γ; positivity
  obtain ⟨J, hJ⟩ := exists_nat_gt (8 * (C₁ + 1) * K / (ε * γ))
  refine ⟨γ, J, hγ, ?_, ?_⟩
  · have hMul := (div_lt_iff₀ (mul_pos hε hγ)).mp hJ
    have hPos : 0 ≤ (J : ℝ) * γ / K := by positivity
    refine (exp_neg_le_inv_one_add hPos).trans ?_
    rw [← one_div]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    have h := (le_div_iff₀ hK).mpr
      (show 8 * (C₁ + 1) * K ≤ (J : ℝ) * γ * ε by nlinarith only [hMul])
    have h₁ : 0 ≤ 8 * (C₁ + 1) := by positivity
    have h₂ : ε * (1 + (J : ℝ) * γ / K) = ε + (J : ℝ) * γ * ε / K := by ring
    linarith only [h, hε, h₂]
  · let y := γ / K
    have hy : 0 < y := div_pos hγ hK
    have hExp : Real.exp (-y) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hy)
    change γ / (1 - Real.exp (-y)) ≤ K + ε / 3
    have he : Real.exp (-y) ≤ (1 + y)⁻¹ := exp_neg_le_inv_one_add hy.le
    have hInv : 1 - (1 + y)⁻¹ = y / (1 + y) := by field_simp; ring
    have hLower : y / (1 + y) ≤ 1 - Real.exp (-y) := by linarith only [he, hInv]
    have hProduct := mul_le_mul_of_nonneg_left hLower (by positivity : 0 ≤ K + γ)
    have hEq : (K + γ) * (y / (1 + y)) = γ := by unfold y; field_simp
    rw [hEq] at hProduct
    exact ((div_le_iff₀ (sub_pos.mpr hExp)).mpr hProduct).trans_eq
      (by unfold γ; ring)

end EN.Rounding
end

/- EN.Rounding.Products -/
section
/- Product estimates for comparing the uncovered set with independent
retention in Step 1 of Section 5. -/

namespace EN.Rounding

open Finset
open scoped BigOperators

variable {I : Type*}

/-- The probability that no independent trial succeeds differs from its
linear approximation by at most the square of the sum of the probabilities. -/
theorem product_avoidance_quadratic (s : Finset I) (p : I → ℝ)
    (hp : ∀ i ∈ s, 0 ≤ p i ∧ p i ≤ 1) :
    0 ≤ (∏ i ∈ s, (1 - p i)) - (1 - ∑ i ∈ s, p i) ∧
    (∏ i ∈ s, (1 - p i)) - (1 - ∑ i ∈ s, p i) ≤ (∑ i ∈ s, p i) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hpi := hp i (mem_insert_self i s)
    have hps : ∀ j ∈ s, 0 ≤ p j ∧ p j ≤ 1 := fun j hj => hp j (mem_insert_of_mem hj)
    rw [prod_insert hi, sum_insert hi]
    let q := ∏ j ∈ s, (1 - p j)
    let t := ∑ j ∈ s, p j
    have hPrev : 0 ≤ q - (1 - t) ∧ q - (1 - t) ≤ t ^ 2 := ih hps
    have ht : 0 ≤ t := sum_nonneg fun j hj => (hps j hj).1
    have hfactor : 0 ≤ 1 - p i := sub_nonneg.mpr hpi.2
    calc
      0 ≤ (1 - p i) * q - (1 - (p i + t)) ∧
          (1 - p i) * q - (1 - (p i + t)) ≤ (p i + t) ^ 2 := by
        rw [show (1 - p i) * q - (1 - (p i + t)) =
          (1 - p i) * (q - (1 - t)) + p i * t by ring]
        refine ⟨add_nonneg (mul_nonneg hfactor hPrev.1) (mul_nonneg hpi.1 ht), ?_⟩
        have h := mul_le_mul_of_nonneg_left hPrev.2 hfactor
        have h' := mul_le_mul_of_nonneg_right (show 1 - p i ≤ 1 by linarith only [hpi.1])
          (sq_nonneg t)
        nlinarith only [h.trans h', mul_nonneg hpi.1 ht, sq_nonneg (p i)]

/-- Products of factors in [0,1] are Lipschitz in the sum of absolute
coordinate changes. -/
theorem product_abs_sub_le (s : Finset I) (p q : I → ℝ)
    (hp : ∀ i ∈ s, 0 ≤ p i ∧ p i ≤ 1) (hq : ∀ i ∈ s, 0 ≤ q i ∧ q i ≤ 1) :
    |(∏ i ∈ s, p i) - (∏ i ∈ s, q i)| ≤ ∑ i ∈ s, |p i - q i| := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hpi := hp i (mem_insert_self i s)
    have hqi := hq i (mem_insert_self i s)
    have hps : ∀ j ∈ s, 0 ≤ p j ∧ p j ≤ 1 := fun j hj => hp j (mem_insert_of_mem hj)
    have hqs : ∀ j ∈ s, 0 ≤ q j ∧ q j ≤ 1 := fun j hj => hq j (mem_insert_of_mem hj)
    let P := ∏ j ∈ s, p j
    let Q := ∏ j ∈ s, q j
    have hP₀ : 0 ≤ P := prod_nonneg fun j hj => (hps j hj).1
    have hP₁ : P ≤ 1 := prod_le_one₀ (fun j hj => (hps j hj).1) (fun j hj => (hps j hj).2)
    rw [prod_insert hi, prod_insert hi, sum_insert hi]
    change |p i * P - q i * Q| ≤ _
    rw [show p i * P - q i * Q = (p i - q i) * P + q i * (P - Q) by ring]
    refine (abs_add_le ..).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg hP₀, abs_of_nonneg hqi.1]
    exact add_le_add (by simpa using mul_le_mul_of_nonneg_left hP₁ (abs_nonneg (p i - q i)))
      (by simpa using ((mul_le_mul_of_nonneg_right hqi.2 (abs_nonneg (P - Q))).trans_eq
        (one_mul _)).trans (ih hps hqs))

/-- If two finite families of rare events have the same sum of marginals,
their products of avoidance probabilities differ by at most the square of
that sum. -/
theorem product_avoidance_eq_mean (s t : Finset I) (p q : I → ℝ)
    (hp : ∀ i ∈ s, 0 ≤ p i ∧ p i ≤ 1) (hq : ∀ i ∈ t, 0 ≤ q i ∧ q i ≤ 1)
    (he : ∑ i ∈ s, p i = ∑ i ∈ t, q i) :
    |(∏ i ∈ s, (1 - p i)) - (∏ i ∈ t, (1 - q i))| ≤ (∑ i ∈ s, p i) ^ 2 := by
  have hP := product_avoidance_quadratic s p hp
  have hQ := product_avoidance_quadratic t q hq
  rw [← he] at hQ
  exact abs_le.mpr ⟨by linarith only [hP.1, hQ.2], by linarith only [hP.2, hQ.1]⟩

end EN.Rounding
end

/- EN.Rounding.BoundedDifferences -/
section
/- The bounded differences estimate used in Step 4 of Section 5. -/

namespace EN.Rounding.FiniteLaw

open scoped BigOperators
open MeasureTheory ProbabilityTheory

/-- The probability mass function corresponding to the finite law. -/
noncomputable def toPMF {Ω : Type*} [Fintype Ω] (q : FiniteLaw Ω) : PMF Ω :=
  PMF.ofFintype (fun a => ENNReal.ofReal (q.mass a)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ => q.nonneg a), q.total, ENNReal.ofReal_one])

private theorem mean_eq_integral {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (q : FiniteLaw Ω) (f : Ω → ℝ) :
    ∫ a, f a ∂q.toPMF.toMeasure = q.mean f := by
  rw [PMF.integral_eq_sum, mean]
  simp [toPMF, ENNReal.toReal_ofReal, q.nonneg, smul_eq_mul]

private theorem mean_exp_centered_le {Ω : Type*} [Fintype Ω] (q : FiniteLaw Ω) (f : Ω → ℝ)
    {c : ℝ} (hc : 0 ≤ c) (h : ∀ a b, |f a - f b| ≤ c) (t : ℝ) :
    q.mean (fun a => Real.exp (t * (f a - q.mean f))) ≤ Real.exp (t ^ 2 * c ^ 2 / 2) := by
  classical
  let : MeasurableSpace Ω := ⊤
  let : DiscreteMeasurableSpace Ω := ⟨fun _ => trivial⟩
  let μ := q.toPMF.toMeasure
  have : IsProbabilityMeasure μ := PMF.toMeasure.isProbabilityMeasure _
  let z (a : Ω) := f a - q.mean f
  have hRange (a : Ω) : z a ∈ Set.Icc (-c) c := by
    have hL := q.mean_mono (f := fun _ => -c) (g := fun b => f a - f b)
      (fun b => (abs_le.mp (h a b)).1)
    have hR := q.mean_mono (f := fun b => f a - f b) (g := fun _ => c)
      (fun b => (abs_le.mp (h a b)).2)
    simp only [mean_sub, mean_const] at hL hR
    exact ⟨hL, hR⟩
  have hZero : ∫ a, z a ∂μ = 0 := by
    rw [mean_eq_integral q z]
    simp [z, mean_sub, mean_const]
  have hMGF := (hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero
    (Measurable.of_discrete (f := z)).aemeasurable (Filter.Eventually.of_forall hRange)
      hZero).mgf_le t
  unfold mgf at hMGF
  rw [mean_eq_integral q] at hMGF
  have hNorm : ‖c - -c‖ = 2 * c := by
    rw [Real.norm_eq_abs, abs_of_nonneg] <;> linarith only [hc]
  change q.mean (fun a => Real.exp (t * z a)) ≤ _
  refine hMGF.trans_eq (congrArg Real.exp ?_)
  push_cast
  rw [hNorm]
  ring

/-- Averaging an independent finite product, splitting off its first coordinate. -/
theorem mean_cons {Ω : Type*} [Fintype Ω] {n : ℕ}
    (q : Fin (n + 1) → FiniteLaw Ω) (f : (Fin (n + 1) → Ω) → ℝ) :
    (independent q).mean f =
      (independent (fun i : Fin n => q i.succ)).mean
        (fun b => (q 0).mean (fun a => f (Fin.cons a b))) := by
  classical
  let e := Fin.consEquiv (fun _ : Fin (n + 1) => Ω)
  change (∑ s, (∏ i, (q i).mass (s i)) * f s) =
    ∑ b : Fin n → Ω, (∏ i, (q i.succ).mass (b i)) * ∑ a, (q 0).mass a * f (Fin.cons a b)
  rw [← e.sum_comp, Fintype.sum_prod_type]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro a _
  change (∏ i, (q i).mass (Fin.cons (α := fun _ : Fin (n + 1) => Ω) a b i)) * f (Fin.cons a b) =
    (∏ i, (q i.succ).mass (b i)) * ((q 0).mass a * f (Fin.cons a b))
  rw [Fin.prod_univ_succ, Fin.cons_zero]
  simp only [Fin.cons_succ, mul_left_comm, mul_assoc]

private theorem mean_abs_sub_le {Ω : Type*} [Fintype Ω] (q : FiniteLaw Ω)
    {f g : Ω → ℝ} {c : ℝ} (h : ∀ a, |f a - g a| ≤ c) :
    |q.mean f - q.mean g| ≤ c := by
  rw [← mean_sub]
  have hl := q.mean_mono (f := fun _ => -c) (fun a => (abs_le.mp (h a)).1)
  have hr := q.mean_mono (g := fun _ => c) (fun a => (abs_le.mp (h a)).2)
  rw [mean_const] at hl hr
  exact abs_le.mpr ⟨hl, hr⟩

/-- The centred exponential moment of a function of independent coordinates
is bounded in terms of the sum of its squared coordinate variation bounds. -/
theorem exp_bounded_differences {Ω : Type*} [Fintype Ω] {n : ℕ}
    (q : Fin n → FiniteLaw Ω) (f : (Fin n → Ω) → ℝ) (c : Fin n → ℝ)
    (hc : ∀ i, 0 ≤ c i)
    (h : ∀ i a b, (∀ j, j ≠ i → a j = b j) → |f a - f b| ≤ c i)
    (t : ℝ) :
    (independent q).mean (fun a => Real.exp (t * (f a - (independent q).mean f))) ≤
      Real.exp (t ^ 2 * (∑ i, (c i) ^ 2) / 2) := by
  classical
  induction n with
  | zero =>
    let s : Fin 0 → Ω := Fin.elim0
    have hConst : f = fun _ => f s := funext fun a => congrArg f (Subsingleton.elim a s)
    rw [hConst]
    simp
  | succ n ih =>
    let tail := independent (fun i : Fin n => q i.succ)
    let g (b : Fin n → Ω) := (q 0).mean (fun a => f (Fin.cons a b))
    have hg : ∀ i a b, (∀ j, j ≠ i → a j = b j) → |g a - g b| ≤ c i.succ := by
      intro i a b hab
      apply mean_abs_sub_le
      intro z
      apply h i.succ
      intro j hj
      refine Fin.cases ?_ (fun j' hj' => ?_) j hj
      · simp
      · simpa only [Fin.cons_succ] using hab j' (fun he => hj' (congrArg Fin.succ he))
    have hHead (b : Fin n → Ω) :
        (q 0).mean (fun a => Real.exp (t * (f (Fin.cons a b) - g b))) ≤
          Real.exp (t ^ 2 * (c 0) ^ 2 / 2) := by
      apply mean_exp_centered_le (q 0) (fun a => f (Fin.cons a b)) (hc 0)
      intro a a'
      apply h 0
      intro j hj
      refine Fin.cases (fun hj' => (hj' rfl).elim) (fun _ _ => by simp) j hj
    have hBound := ih (fun i : Fin n => q i.succ) g (fun i => c i.succ) (fun _ => hc _) hg
    rw [mean_cons q f]
    change (independent q).mean (fun a => Real.exp (t * (f a - tail.mean g))) ≤ _
    rw [mean_cons]
    have hSplit (b : Fin n → Ω) :
        (q 0).mean (fun a => Real.exp (t * (f (Fin.cons a b) - tail.mean g))) =
          Real.exp (t * (g b - tail.mean g)) *
            (q 0).mean (fun a => Real.exp (t * (f (Fin.cons a b) - g b))) := by
      rw [← mean_smul]
      congr 1
      funext a
      rw [← Real.exp_add]
      congr 1
      ring
    simp_rw [hSplit]
    calc
      _ ≤ tail.mean (fun b => Real.exp (t ^ 2 * (c 0) ^ 2 / 2) *
          Real.exp (t * (g b - tail.mean g))) :=
        tail.mean_mono fun b => (mul_le_mul_of_nonneg_left (hHead b) (Real.exp_pos _).le).trans_eq
          (mul_comm _ _)
      _ ≤ Real.exp (t ^ 2 * (c 0) ^ 2 / 2) *
          Real.exp (t ^ 2 * (∑ i : Fin n, c i.succ ^ 2) / 2) := by
        rw [mean_smul]
        exact mul_le_mul_of_nonneg_left hBound (Real.exp_pos _).le
      _ = _ := by
        rw [← Real.exp_add, Fin.sum_univ_succ]
        congr 1
        ring

/-- The two-sided tail bound in exponential-moment form. -/
theorem chance_bounded_differences {Ω : Type*} [Fintype Ω] {n : ℕ}
    (q : Fin n → FiniteLaw Ω) (f : (Fin n → Ω) → ℝ) (c : Fin n → ℝ)
    (hc : ∀ i, 0 ≤ c i)
    (h : ∀ i a b, (∀ j, j ≠ i → a j = b j) → |f a - f b| ≤ c i)
    (ε t : ℝ) (ht : 0 ≤ t) :
    (independent q).chance (fun a => ε < |f a - (independent q).mean f|) ≤
      2 * Real.exp (t ^ 2 * (∑ i, (c i) ^ 2) / 2 - t * ε) := by
  classical
  let μ := independent q
  let z (a : Fin n → Ω) := f a - μ.mean f
  let B := Real.exp (t ^ 2 * (∑ i, (c i) ^ 2) / 2)
  have hPlus : μ.mean (fun a => Real.exp (t * z a)) ≤ B :=
    exp_bounded_differences q f c hc h t
  have hMinus : μ.mean (fun a => Real.exp (-t * z a)) ≤ B := by
    simpa only [B, neg_sq] using exp_bounded_differences q f c hc h (-t)
  have hPoint (a : Fin n → Ω) :
      eventIndicator (ε < |z a|) ≤ Real.exp (-t * ε) *
        (Real.exp (t * z a) + Real.exp (-t * z a)) := by
    by_cases ha : ε < |z a|
    · rw [eventIndicator, ite_eq_left ha, mul_add, ← Real.exp_add, ← Real.exp_add]
      rcases lt_abs.mp ha with hf | hf
      · have hh : 1 ≤ Real.exp (-t * ε + t * z a) :=
          Real.one_le_exp (by nlinarith only [mul_le_mul_of_nonneg_left hf.le ht])
        linarith only [hh, Real.exp_pos (-t * ε + -t * z a)]
      · have hh : 1 ≤ Real.exp (-t * ε + -t * z a) :=
          Real.one_le_exp (by nlinarith only [mul_le_mul_of_nonneg_left hf.le ht])
        linarith only [hh, Real.exp_pos (-t * ε + t * z a)]
    · simp only [eventIndicator, ite_eq_right ha]
      positivity
  change μ.mean (fun a => eventIndicator (ε < |z a|)) ≤ _
  refine (μ.mean_mono hPoint).trans ?_
  rw [mean_smul, mean_add]
  refine (mul_le_mul_of_nonneg_left (add_le_add hPlus hMinus) (Real.exp_pos _).le).trans_eq ?_
  dsimp only [B]
  rw [← two_mul, ← mul_left_comm, ← Real.exp_add]
  congr 2
  ring

end EN.Rounding.FiniteLaw
end

/- EN.Rounding.EventBounds -/
section
/- Elementary probability bounds for the truncated outputs in Section 5. -/

namespace EN.Rounding.FiniteLaw

open scoped BigOperators

variable {Ω : Type*} [Fintype Ω]

theorem chance_eq_mean_indicator (p : FiniteLaw Ω) (A : Ω → Prop) :
    p.chance A = p.mean (fun a => eventIndicator (A a)) := rfl

theorem chance_congr (p : FiniteLaw Ω) {A B : Ω → Prop} (h : ∀ a, A a ↔ B a) :
    p.chance A = p.chance B :=
  congrArg p.chance (funext fun a => propext (h a))

theorem chance_mono (p : FiniteLaw Ω) {A B : Ω → Prop} (h : ∀ a, A a → B a) :
    p.chance A ≤ p.chance B := by
  classical
  rw [chance_eq_mean_indicator, chance_eq_mean_indicator]
  apply p.mean_mono
  intro a
  by_cases ha : A a
  · simp [eventIndicator, ha, h a ha]
  · by_cases hb : B a <;> simp [eventIndicator, ha, hb]

theorem chance_or_le (p : FiniteLaw Ω) (A B : Ω → Prop) :
    p.chance (fun a => A a ∨ B a) ≤ p.chance A + p.chance B := by
  classical
  simp only [chance_eq_mean_indicator]
  rw [← mean_add]
  apply p.mean_mono
  intro a
  by_cases ha : A a <;> by_cases hb : B a <;> simp [eventIndicator, ha, hb]

theorem chance_finite_union_le {I : Type*} (p : FiniteLaw Ω) (S : Finset I) (A : I → Ω → Prop) :
    p.chance (fun a => ∃ i ∈ S, A i a) ≤ ∑ i ∈ S, p.chance (A i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [chance, mean]
  | @insert i S hi ih =>
    rw [Finset.sum_insert hi, p.chance_congr (B := fun a => A i a ∨ ∃ j ∈ S, A j a) ?_]
    · exact (p.chance_or_le _ _).trans (add_le_add_right ih _)
    · simp

theorem chance_complement (p : FiniteLaw Ω) (A : Ω → Prop) :
    p.chance (fun a => ¬A a) = 1 - p.chance A := by
  classical
  simp only [chance_eq_mean_indicator]
  calc
    _ = p.mean (fun a => 1 - eventIndicator (A a)) := by
      congr 1
      funext a
      by_cases h : A a <;> simp [eventIndicator, h]
    _ = _ := by rw [mean_sub, mean_const]

/-- Bounded functions agreeing outside an event have nearby expectations. -/
theorem mean_close_of_agrees (p : FiniteLaw Ω) (f g : Ω → ℝ) (A : Ω → Prop) (K : ℝ)
    (_hK : 0 ≤ K) (hf : ∀ a, 0 ≤ f a ∧ f a ≤ K) (hg : ∀ a, 0 ≤ g a ∧ g a ≤ K)
    (h : ∀ a, ¬A a → f a = g a) :
    |p.mean f - p.mean g| ≤ K * p.chance A := by
  classical
  have hBound (a : Ω) : |f a - g a| ≤ K * eventIndicator (A a) := by
    by_cases ha : A a
    · rw [eventIndicator, ite_eq_left ha, mul_one]
      exact abs_le.mpr ⟨by linarith only [(hf a).1, (hg a).2], by linarith only [(hf a).2, (hg
        a).1]⟩
    · simp [eventIndicator, ha, h a ha]
  have hUpper := p.mean_mono (fun a => (abs_le.mp (hBound a)).2)
  have hLower := p.mean_mono (fun a => (abs_le.mp (hBound a)).1)
  have hRep : (fun a => -(K * eventIndicator (A a))) = fun a => (-K) * eventIndicator (A a) := by
    funext a
    exact (neg_mul _ _).symm
  rw [mean_sub, mean_smul, ← chance_eq_mean_indicator] at hUpper
  rw [hRep, mean_smul, ← chance_eq_mean_indicator, mean_sub, neg_mul] at hLower
  exact abs_le.mpr ⟨hLower, hUpper⟩

end EN.Rounding.FiniteLaw
end
end

/- EN.Rounding.ColourRound -/
section
/- EN.Rounding.RestrictionLaw -/
section
/- Comparing laws of restrictions to a bounded active ball by the
small-set survival probabilities, as in Step 2 of Section 5. -/

namespace EN.Rounding

open scoped BigOperators

variable {V Ω Ξ : Type*} [DecidableEq V] [Fintype Ω] [Fintype Ξ]

/-- The indicator of the event that every vertex of the first set survives in the second. -/
noncomputable def subsetIndicator (A U : Finset V) : ℝ :=
  eventIndicator (A ⊆ U)

private theorem subsetIndicator_eq_prod (A U : Finset V) :
    subsetIndicator A U = ∏ v ∈ A, if v ∈ U then (1 : ℝ) else 0 := by
  unfold subsetIndicator eventIndicator
  by_cases h : A ⊆ U
  · simp only [ite_eq_left h]
    exact (Finset.prod_eq_one fun v hv => ite_eq_left (h hv)).symm
  · rw [ite_eq_right h]
    change ¬∀ v, v ∈ A → v ∈ U at h
    push Not at h
    obtain ⟨v, hv, hvU⟩ := h
    exact (Finset.prod_eq_zero hv (ite_eq_right hvU)).symm

/-- The restriction atom specified by A is an alternating sum of
containment events. -/
theorem inter_eq_indicator_expansion (Q A U : Finset V) (hA : A ⊆ Q) :
    eventIndicator (U ∩ Q = A) =
      ∑ T ∈ (Q \ A).powerset, (-1 : ℝ) ^ T.card * subsetIndicator (A ∪ T) U := by
  classical
  let M (v : V) := if v ∈ U then (1 : ℝ) else 0
  have hIdentity : eventIndicator (U ∩ Q = A) =
      subsetIndicator A U * ∏ v ∈ Q \ A, (1 - M v) := by
    by_cases he : U ∩ Q = A
    · have hS : A ⊆ U := he ▸ Finset.inter_subset_left
      have hN {v : V} (hv : v ∈ Q \ A) : v ∉ U := fun hu =>
        (Finset.mem_sdiff.mp hv).2 (he ▸ Finset.mem_inter.mpr ⟨hu, (Finset.mem_sdiff.mp hv).1⟩)
      have hP : (∏ v ∈ Q \ A, (1 - M v)) = 1 := Finset.prod_eq_one fun v hv => by simp [M, hN hv]
      simp [he, subsetIndicator, eventIndicator, hS, hP]
    · by_cases hS : A ⊆ U
      · have hExtra : ∃ v ∈ Q \ A, v ∈ U := by
          have hh : ¬U ∩ Q ⊆ A := fun h => he (Finset.Subset.antisymm h
            (fun v hv => Finset.mem_inter.mpr ⟨hS hv, hA hv⟩))
          change ¬∀ v, v ∈ U ∩ Q → v ∈ A at hh
          push Not at hh
          obtain ⟨v, hv, hn⟩ := hh
          obtain ⟨hu, hq⟩ := Finset.mem_inter.mp hv
          exact ⟨v, Finset.mem_sdiff.mpr ⟨hq, hn⟩, hu⟩
        obtain ⟨v, hv, hvU⟩ := hExtra
        have hz : (∏ v ∈ Q \ A, (1 - M v)) = 0 :=
          Finset.prod_eq_zero hv (by simp [M, hvU])
        simp [eventIndicator, he, hz]
      · simp [he, subsetIndicator, eventIndicator, hS]
  rw [hIdentity, Finset.prod_sub (fun _ => (1 : ℝ)) M, Finset.mul_sum]
  refine Finset.sum_congr rfl fun T hT => ?_
  have hDis : Disjoint A T := (Finset.disjoint_sdiff : Disjoint A (Q \ A)).mono
    Finset.Subset.rfl (Finset.mem_powerset.mp hT)
  rw [subsetIndicator_eq_prod, subsetIndicator_eq_prod, Finset.prod_union hDis]
  simp only [Finset.prod_const_one, mul_one]
  change (∏ v ∈ A, M v) * ((-1 : ℝ) ^ T.card * ∏ v ∈ T, M v) = _
  ring

private theorem chance_inter_eq_expansion {X : Type*} [Fintype X]
    (p : FiniteLaw X) (z : X → Finset V) (Q A : Finset V) (hA : A ⊆ Q) :
    p.chance (fun x => z x ∩ Q = A) =
      ∑ T ∈ (Q \ A).powerset, (-1 : ℝ) ^ T.card * p.chance (fun x => A ∪ T ⊆ z x) := by
  classical
  change (∑ a, p.mass a * eventIndicator (z a ∩ Q = A)) =
    ∑ T ∈ (Q \ A).powerset, (-1 : ℝ) ^ T.card * ∑ a, p.mass a * subsetIndicator (A ∪ T) (z a)
  simp_rw [inter_eq_indicator_expansion Q A _ hA, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro T _
  apply Finset.sum_congr rfl
  intro a _
  ring

/-- An atom of the restriction to Q changes by at most 2^|Q| times the
uniform error in containment probabilities. -/
theorem restriction_atom_abs_sub_le (μ : FiniteLaw Ω) (ν : FiniteLaw Ξ)
    (U : Ω → Finset V) (W : Ξ → Finset V) (A Q : Finset V) (hA : A ⊆ Q)
    (ε : ℝ) (hε : 0 ≤ ε)
    (h : ∀ T ⊆ Q, |μ.chance (fun u => T ⊆ U u) - ν.chance (fun w => T ⊆ W w)| ≤ ε) :
    |μ.chance (fun u => U u ∩ Q = A) - ν.chance (fun w => W w ∩ Q = A)| ≤
      (2 : ℝ) ^ Q.card * ε := by
  classical
  rw [chance_inter_eq_expansion μ U Q A hA, chance_inter_eq_expansion ν W Q A hA, ←
    Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _T ∈ (Q \ A).powerset, ε := by
      apply Finset.sum_le_sum
      intro T hT
      have hSub : A ∪ T ⊆ Q := Finset.union_subset hA
        ((Finset.mem_powerset.mp hT).trans Finset.sdiff_subset)
      rw [← mul_sub, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      exact h _ hSub
    _ = (2 : ℝ) ^ (Q \ A).card * ε := by
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_powerset, Nat.cast_pow, Nat.cast_ofNat]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Finset.card_le_card Finset.sdiff_subset)) hε

private theorem chance_test_eq_sum_atoms {X : Type*} [Fintype X]
    (p : FiniteLaw X) (z : X → Finset V) (Q : Finset V) (test : Finset V → Prop) [DecidablePred
      test] :
    p.chance (fun u => test (z u ∩ Q)) =
      ∑ A ∈ Q.powerset.filter test, p.chance (fun u => z u ∩ Q = A) := by
  classical
  let S := Q.powerset.filter test
  change (∑ u, p.mass u * eventIndicator (test (z u ∩ Q))) =
    ∑ A ∈ S, ∑ u, p.mass u * eventIndicator (z u ∩ Q = A)
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  rw [← Finset.mul_sum]
  congr 1
  have hMem : z u ∩ Q ∈ S ↔ test (z u ∩ Q) := by simp [S]
  by_cases ht : test (z u ∩ Q)
  · rw [eventIndicator, ite_eq_left ht, Finset.sum_eq_single (z u ∩ Q)]
    · simp [eventIndicator]
    · intro A _ hn
      simp [eventIndicator, Ne.symm hn]
    · exact fun h => (h (hMem.mpr ht)).elim
  · rw [eventIndicator, ite_eq_right ht, Finset.sum_eq_zero]
    intro A hA
    simp [eventIndicator, show z u ∩ Q ≠ A from fun he => ht (hMem.mp (he.symm ▸ hA))]

/-- Any Boolean test of the restriction to Q changes in probability by
at most 4^|Q| times the uniform error in containment probabilities. -/
theorem restriction_test_abs_sub_le (μ : FiniteLaw Ω) (ν : FiniteLaw Ξ)
    (U : Ω → Finset V) (W : Ξ → Finset V) (Q : Finset V) (test : Finset V → Prop)
    (ε : ℝ) (hε : 0 ≤ ε)
    (h : ∀ T ⊆ Q, |μ.chance (fun u => T ⊆ U u) - ν.chance (fun w => T ⊆ W w)| ≤ ε) :
    |μ.chance (fun u => test (U u ∩ Q)) - ν.chance (fun w => test (W w ∩ Q))| ≤
      (4 : ℝ) ^ Q.card * ε := by
  classical
  let S := Q.powerset.filter test
  rw [chance_test_eq_sum_atoms μ U Q test, chance_test_eq_sum_atoms ν W Q test, ←
    Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _A ∈ S, (2 : ℝ) ^ Q.card * ε := by
      apply Finset.sum_le_sum
      intro A hA
      exact restriction_atom_abs_sub_le μ ν U W A Q
        (Finset.mem_powerset.mp (Finset.mem_filter.mp hA).1) ε hε h
    _ ≤ (2 : ℝ) ^ Q.card * ((2 : ℝ) ^ Q.card * ε) := by
      have hCount : (S.card : ℝ) ≤ (2 : ℝ) ^ Q.card := by
        exact_mod_cast (Finset.card_filter_le _ _).trans_eq (Finset.card_powerset Q)
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hCount (by positivity)
    _ = _ := by rw [← mul_assoc, ← mul_pow]; norm_num

end EN.Rounding
end

/- EN.Rounding.Rule -/
section
/- Definition 4.1 for finite marks, the form used in the rounding proof. -/

namespace EN.Rounding

open scoped BigOperators

universe u v

variable {V : Type u} [Fintype V] [DecidableEq V] (X : SimpleGraph V) [DecidableRel X.Adj]

/-- Definition 4.1. The active ball is the graph ball in the graph induced
by the active vertices, viewed as a set of vertices of the host. -/
def activeBall (S : Finset V) (v : V) (L : ℕ) : Finset V :=
  if h : v ∈ S then
    (roundBall (X.induce (↑S : Set V)) ⟨v, h⟩ L).map ⟨Subtype.val, Subtype.val_injective⟩
  else ∅

/-- Definition 4.1. Local rules produce independent subsets of the active
set. When a vertex is active, its output depends only on its marked active ball. -/
structure LocalRule (M : Type v) [Fintype M] (L : ℕ) where
  /-- The probability that a vertex draws an active mark. -/
  activation : V → ℝ
  activation_nonneg : ∀ v, 0 ≤ activation v
  activation_le_one : ∀ v, activation v ≤ 1
  /-- The finite law of the mark at each vertex. -/
  marks : V → FiniteLaw M
  /-- The vertices retained by the rule for a set of available vertices and a mark assignment. -/
  out : Finset V → (V → M) → Finset V
  out_subset : ∀ S m, out S m ⊆ S
  independent : ∀ S m v w, v ∈ out S m → w ∈ out S m → ¬X.Adj v w
  local_out : ∀ S T m n v, v ∈ S → v ∈ T →
    activeBall X S v L = activeBall X T v L →
    (∀ u ∈ activeBall X S v L, m u = n u) →
    (v ∈ out S m ↔ v ∈ out T n)

variable {X}

/-- Definition 4.1. An option value represents either an inactive vertex or
an active vertex together with its mark. -/
noncomputable def FiniteLaw.activate {M : Type v} [Fintype M] (μ : FiniteLaw M)
    (α : ℝ) (h0 : 0 ≤ α) (h1 : α ≤ 1) : FiniteLaw (Option M) where
  mass
    | none => 1 - α
    | some m => α * μ.mass m
  nonneg := by
    intro x
    cases x with
    | none => exact sub_nonneg.mpr h1
    | some m => exact mul_nonneg h0 (μ.nonneg m)
  total := by
    rw [Fintype.sum_option]
    simp only [← Finset.mul_sum, μ.total, mul_one]
    ring

namespace LocalRule

variable {M : Type v} [Fintype M] {L : ℕ} (R : LocalRule X M L)

/-- Definition 4.1. Run a local rule by sampling each coordinate independently. -/
noncomputable def draw : FiniteLaw (V → Option M) :=
  FiniteLaw.independent (fun v =>
    (R.marks v).activate (R.activation v) (R.activation_nonneg v) (R.activation_le_one v))

/-- Definition 4.1. Only active vertices in the allowed set participate. -/
def active (Y : Finset V) (a : V → Option M) : Finset V :=
  Y.filter (fun v => (a v).isSome)

/-- Definition 4.1. Apply a rule to its sampled active set and marks. -/
def output [Inhabited M] (Y : Finset V) (a : V → Option M) : Finset V :=
  R.out (active Y a) (fun v => (a v).getD default)

/-- Definition 4.1. Marginal probability of output on an allowed set. -/
noncomputable def outputProbability [Inhabited M] (Y : Finset V) (v : V) : ℝ :=
  R.draw.chance (fun a => v ∈ R.output Y a)

omit [Fintype V] in
theorem output_subset_allowed [Inhabited M] (Y : Finset V) (a : V → Option M) :
    R.output Y a ⊆ Y :=
  (R.out_subset _ _).trans (Finset.filter_subset _ _)

omit [Fintype V] in
theorem independent_output [Inhabited M] (Y : Finset V) (a : V → Option M)
    {v w : V} (hv : v ∈ R.output Y a) (hw : w ∈ R.output Y a) : ¬X.Adj v w :=
  R.independent _ _ _ _ hv hw

/-- Section 4. Accelerating changes only the activation probabilities. -/
def accelerate (a : ℝ) (ha : 0 ≤ a) (hActivation : ∀ v, a * R.activation v ≤ 1) :
    LocalRule X M L where
  activation v := a * R.activation v
  activation_nonneg v := mul_nonneg ha (R.activation_nonneg v)
  activation_le_one := hActivation
  marks := R.marks
  out := R.out
  out_subset := R.out_subset
  independent := R.independent
  local_out := R.local_out

/-- Definition 4.1. The chance of output is bounded by activation. -/
theorem outputProbability_le_activation [Inhabited M] (Y : Finset V) (v : V) :
    R.outputProbability Y v ≤ R.activation v := by
  classical
  unfold outputProbability FiniteLaw.chance
  refine (R.draw.mean_mono (g := fun a => if (a v).isSome then (1 : ℝ) else 0) ?_).trans_eq ?_
  · intro a
    by_cases ha : v ∈ R.output Y a
    · have hA := R.out_subset (active Y a) (fun u => (a u).getD default) ha
      simp [ha, (Finset.mem_filter.mp hA).2]
    · simp only [ha, ite_false]
      split <;> norm_num
  unfold draw
  rw [FiniteLaw.coordinate_mean _ v (fun o : Option M => if o.isSome then (1 : ℝ) else 0)]
  rw [FiniteLaw.mean, Fintype.sum_option]
  simp [FiniteLaw.activate, ← Finset.mul_sum, FiniteLaw.total]

/-- Section 5, Step 2. To test v on the retained set, v is added back to
the allowed set and tested under the current rule. -/
noncomputable def rootTest [Inhabited M] (Y W : Finset V) (v : V) : ℝ :=
  R.outputProbability (insert v (W ∩ Y)) v

end LocalRule
end EN.Rounding
end

/- EN.Rounding.IterationBudgets -/
section
/- The fixed geometric colour budget in Section 5. -/

namespace EN.Rounding

/-- The next block uses a multiple of k colours, rounded up from γn. -/
theorem round_size_bounds (k : ℕ) (hk : 0 < k) (γ n : ℝ) (hγ : 0 ≤ γ) (hn : 0 ≤ n) :
    let m := ⌈γ * n / (k : ℝ)⌉₊
    γ * n ≤ ((k * m : ℕ) : ℝ) ∧ ((k * m : ℕ) : ℝ) ≤ γ * n + k := by
  intro m
  have hk' : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hL := Nat.le_ceil (γ * n / (k : ℝ))
  have hR := Nat.ceil_lt_add_one (show 0 ≤ γ * n / (k : ℝ) by positivity)
  push_cast
  constructor
  · have := (div_le_iff₀ hk').mp hL
    linarith
  · have := mul_le_mul_of_nonneg_left hR.le hk'.le
    have he : (k : ℝ) * (γ * n / (k : ℝ) + 1) = γ * n + k := by field_simp
    rw [he] at this
    exact this

end EN.Rounding
end

/- EN.Rounding.SmallSetEstimates -/
section
/- Step 1 of Section 5, comparing block survival with independent
retention. The product remainder gives an explicit uniform error. -/

namespace EN.Rounding

open scoped BigOperators

/-- The error from one batch of k colours, compared directly with the
exponential model. The per-vertex mean may differ from p by d. -/
theorem one_block_survival (k s : ℕ) (a p d : ℝ)
    (_ : 0 ≤ a) (hp : 0 ≤ p) (hpa : p ≤ a)
    (hit g : Fin k → ℝ) (hHit : ∀ i, 0 ≤ hit i ∧ hit i ≤ 1)
    (hMarg : ∀ i, hit i ≤ g i ∧ g i - hit i ≤ ((s : ℝ) * a) ^ 2)
    (hBound : ∀ i, g i ≤ s * a)
    (hTotal : |(∑ i, g i) - (k : ℝ) * s * p| ≤ k * s * d) :
    |(∏ i, (1 - hit i)) - Real.exp (-((k : ℝ) * s * p))| ≤
      ((k : ℝ) ^ 2 + k) * ((s : ℝ) * a) ^ 2 + k * s * d := by
  let t := ∑ i, hit i
  let T := (k : ℝ) * s * p
  let L := ((s : ℝ) * a) ^ 2
  have ht : 0 ≤ t := Finset.sum_nonneg fun i _ => (hHit i).1
  have ht' : t ≤ ∑ i, g i := Finset.sum_le_sum fun i _ => (hMarg i).1
  have hf : t ≤ (k : ℝ) * (s * a) := ht'.trans (by
    simpa [nsmul_eq_mul] using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hBound i))
  have hClose : (∑ i, g i) - t ≤ k * L := by
    unfold t
    rw [← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ _i : Fin k, L := Finset.sum_le_sum fun i _ => (hMarg i).2
      _ = _ := by simp [nsmul_eq_mul]
  have hP := product_avoidance_quadratic (Finset.univ : Finset (Fin k)) hit (fun i _ => hHit i)
  change 0 ≤ (∏ i, (1 - hit i)) - (1 - t) ∧
    (∏ i, (1 - hit i)) - (1 - t) ≤ t ^ 2 at hP
  have hT : 0 ≤ T := by unfold T; positivity
  have hQ : Real.exp (-T) ≤ 1 - T + T ^ 2 := by
    refine (exp_neg_le_inv_one_add hT).trans ?_
    rw [← one_div]
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith only [show 0 ≤ T ^ 3 by positivity]
  have hTsq : T ^ 2 ≤ (k : ℝ) ^ 2 * L := by
    have h : T ≤ (k : ℝ) * (s * a) := by
      simpa only [T, mul_assoc] using mul_le_mul_of_nonneg_left hpa (by positivity : 0 ≤ (k : ℝ) *
        s)
    simpa only [L, mul_pow] using pow_le_pow_left₀ hT h 2
  have htsq : t ^ 2 ≤ (k : ℝ) ^ 2 * L := by
    simpa only [L, mul_pow] using pow_le_pow_left₀ ht hf 2
  have hL : 0 ≤ (k : ℝ) * L := by unfold L; positivity
  change |(∑ i, g i) - T| ≤ _ at hTotal
  change |(∏ i, (1 - hit i)) - Real.exp (-T)| ≤ ((k : ℝ) ^ 2 + k) * L + _
  exact abs_le.mpr ⟨by linarith only [hP.1, hQ, ht', hTsq, hL, (abs_le.mp hTotal).2],
    by linarith only [hP.2, Real.add_one_le_exp (-T), hClose, htsq, (abs_le.mp hTotal).1]⟩

/-- Repetition costs a factor m. The last summand is the cost of rounding up
the number of blocks to an integer. -/
theorem repeated_block_survival (k s m : ℕ) (a p d h : ℝ)
    (ha : 0 ≤ a) (hp : 0 ≤ p) (hpa : p ≤ a) (hh : 0 < h)
    (hb : h ≤ ((k * m : ℕ) : ℝ) * p ∧ ((k * m : ℕ) : ℝ) * p ≤ h + k * a)
    (hit g : Fin k → ℝ) (hHit : ∀ i, 0 ≤ hit i ∧ hit i ≤ 1)
    (hMarg : ∀ i, hit i ≤ g i ∧ g i - hit i ≤ ((s : ℝ) * a) ^ 2)
    (hBound : ∀ i, g i ≤ s * a)
    (hTotal : |(∑ i, g i) - (k : ℝ) * s * p| ≤ k * s * d) :
    |(∏ i, (1 - hit i)) ^ m - Real.exp (-h) ^ s| ≤
      (m : ℝ) * (((k : ℝ) ^ 2 + k) * ((s : ℝ) * a) ^ 2 + k * s * d) + s * k * a := by
  let A := ∏ i, (1 - hit i)
  let B := Real.exp (-((k : ℝ) * s * p))
  have hA : 0 ≤ A ∧ A ≤ 1 := ⟨Finset.prod_nonneg (fun i _ => sub_nonneg.mpr (hHit i).2),
    Finset.prod_le_one₀ (fun i _ => sub_nonneg.mpr (hHit i).2) (fun i _ => sub_le_self _ (hHit
      i).1)⟩
  have hB : 0 ≤ B ∧ B ≤ 1 := ⟨(Real.exp_pos _).le,
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))⟩
  have h₀ : |A ^ m - B ^ m| ≤ (m : ℝ) * |A - B| := by
    simpa [nsmul_eq_mul] using product_abs_sub_le (Finset.univ : Finset (Fin m))
      (fun _ => A) (fun _ => B) (fun _ _ => hA) (fun _ _ => hB)
  have h₁ : |B ^ m - Real.exp (-h) ^ s| ≤ s * k * a := by
    let x := (s : ℝ) * (((k * m : ℕ) : ℝ) * p - h)
    have hx : 0 ≤ x := mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hb.1)
    have hx' : x ≤ s * k * a := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (by linarith only [hb.2]) (Nat.cast_nonneg _)
    have he : B ^ m = Real.exp (-h) ^ s * Real.exp (-x) := by
      unfold B x
      rw [← Real.exp_natCast_mul, ← Real.exp_natCast_mul, ← Real.exp_add]
      congr 1
      push_cast
      ring
    have hu : Real.exp (-h) ^ s ≤ 1 :=
      pow_le_one₀ (Real.exp_pos _).le (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hh.le))
    rw [he, ← mul_sub_one, abs_mul, abs_of_pos (by positivity : 0 < Real.exp (-h) ^ s)]
    refine (mul_le_of_le_one_left (abs_nonneg _) hu).trans (le_trans ?_ hx')
    exact abs_le.mpr ⟨by linarith only [Real.add_one_le_exp (-x)],
      by linarith only [Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx), hx]⟩
  refine (abs_sub_le (A ^ m) (B ^ m) _).trans (add_le_add (h₀.trans ?_) h₁)
  exact mul_le_mul_of_nonneg_left
    (one_block_survival k s a p d ha hp hpa hit g hHit hMarg hBound hTotal) (Nat.cast_nonneg _)

end EN.Rounding
end

/- EN.Rounding.ActivationTail -/
section
/- An exponential tail for the sum of activation weights in a colour.
This supplies the truncation estimate for Step 4 of Section 5. -/

namespace EN.Rounding.FiniteLaw

open scoped BigOperators

variable {Ω V : Type*} [Fintype Ω] [Fintype V] [DecidableEq V]

private theorem exp_sub_one_le_mul_exp {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    Real.exp a - 1 ≤ a * Real.exp b := by
  have h₁ := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-a)) (Real.exp_pos a).le
  have he : Real.exp (-a) * Real.exp a = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  rw [he] at h₁
  refine (show Real.exp a - 1 ≤ a * Real.exp a by linarith only [h₁]).trans ?_
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hab) ha

private theorem mean_exp_indicator (q : FiniteLaw Ω) (A : Ω → Prop) (w : ℝ) :
    q.mean (fun a => Real.exp (w * eventIndicator (A a))) =
      1 + q.chance A * (Real.exp w - 1) := by
  classical
  have hf : (fun a => Real.exp (w * eventIndicator (A a))) =
      fun a => 1 + (Real.exp w - 1) * eventIndicator (A a) := by
    funext a
    by_cases h : A a <;> simp [eventIndicator, h]
  rw [hf, mean_add, mean_const, mean_smul, ← chance_eq_mean_indicator, mul_comm]

/-- The weighted activation sum in one colour has an exponential tail,
uniformly over the number of vertices. -/
theorem activation_weight_tail (q : V → FiniteLaw Ω) (active : V → Ω → Prop)
    (w : V → ℝ) (c α M cap : ℝ)
    (hc : ∀ v, 0 ≤ w v ∧ w v ≤ c)
    (hα : ∀ v, (q v).chance (active v) ≤ α)
    (hα₀ : 0 ≤ α) (hM : ∑ v, w v ≤ M) :
    (independent q).chance (fun a => cap < ∑ v, w v * eventIndicator (active v (a v))) ≤
      Real.exp (α * Real.exp c * M - cap) := by
  classical
  let W (a : V → Ω) := ∑ v, w v * eventIndicator (active v (a v))
  let g (v : V) (a : Ω) := Real.exp (w v * eventIndicator (active v a))
  have hFact :
      (independent q).mean (fun a => Real.exp (W a)) = ∏ v, (q v).mean (g v) := by
    simp_rw [W, Real.exp_sum]
    exact independent_product q g
  have hUpper (v : V) : (q v).mean (g v) ≤ Real.exp (α * Real.exp c * w v) := by
    have hw := exp_sub_one_le_mul_exp (hc v).1 (hc v).2
    have hExp : 0 ≤ Real.exp (w v) - 1 :=
      sub_nonneg.mpr (Real.one_le_exp (hc v).1)
    have hα' := mul_le_mul_of_nonneg_right (hα v) hExp
    have hm := mul_le_mul_of_nonneg_left hw hα₀
    rw [show (q v).mean (g v) = 1 + (q v).chance (active v) * (Real.exp (w v) - 1)
      from mean_exp_indicator _ _ _]
    exact (show _ ≤ 1 + α * Real.exp c * w v by linarith only [hα', hm]).trans
      (by simpa only [add_comm] using Real.add_one_le_exp (α * Real.exp c * w v))
  have hMGF : (independent q).mean (fun a => Real.exp (W a)) ≤ Real.exp (α * Real.exp c * M) := by
    rw [hFact]
    calc
      _ ≤ ∏ v, Real.exp (α * Real.exp c * w v) := Finset.prod_le_prod₀
        (fun v _ => (q v).mean_nonneg _ (fun _ => (Real.exp_pos _).le)) (fun v _ => hUpper v)
      _ ≤ _ := by
        rw [← Real.exp_sum, ← Finset.mul_sum, Real.exp_le_exp]
        exact mul_le_mul_of_nonneg_left hM (by positivity)
  rw [chance_eq_mean_indicator]
  change (independent q).mean (fun a => eventIndicator (cap < W a)) ≤ _
  refine ((independent q).mean_mono (g := fun a => Real.exp (-cap) * Real.exp (W a)) ?_).trans ?_
  · intro a
    by_cases ha : cap < W a
    · rw [eventIndicator, ite_eq_left ha, ← Real.exp_add]
      exact Real.one_le_exp (by linarith only [ha])
    · simp only [eventIndicator, ite_eq_right ha]
      positivity
  · rw [mean_smul]
    exact (mul_le_mul_of_nonneg_left hMGF (Real.exp_pos _).le).trans_eq (by
      rw [← Real.exp_add]
      congr 1
      ring)

end EN.Rounding.FiniteLaw
end

/- EN.Rounding.MapLaw -/
section
/- Mapping and restricting finite product laws for acceleration and thinning. -/

namespace EN.Rounding.FiniteLaw

open scoped BigOperators

variable {Ω Ξ : Type*} [Fintype Ω] [Fintype Ξ]

/-- The finite law obtained by applying a map to a sample. -/
noncomputable def map (p : FiniteLaw Ω) (f : Ω → Ξ) : FiniteLaw Ξ := by
  classical
  refine ⟨fun x => ∑ a with f a = x, p.mass a,
    fun x => Finset.sum_nonneg fun a _ => p.nonneg a, ?_⟩
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  simpa using p.total

theorem mean_map (p : FiniteLaw Ω) (f : Ω → Ξ) (g : Ξ → ℝ) :
    (p.map f).mean g = p.mean (fun a => g (f a)) := by
  classical
  unfold map mean
  simp only [Finset.sum_filter, Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  simp [eq_comm]

/-- Independent sampling of two finite laws. -/
noncomputable def pair (p : FiniteLaw Ω) (q : FiniteLaw Ξ) : FiniteLaw (Ω × Ξ) where
  mass a := p.mass a.1 * q.mass a.2
  nonneg a := mul_nonneg (p.nonneg _) (q.nonneg _)
  total := by rw [Fintype.sum_prod_type]; simp [← Finset.mul_sum, p.total, q.total]

/-- Expectation on a pair of independent samples factors for a product. -/
theorem pair_mean_mul (p : FiniteLaw Ω) (q : FiniteLaw Ξ) (f : Ω → ℝ) (g : Ξ → ℝ) :
    (p.pair q).mean (fun a => f a.1 * g a.2) = p.mean f * q.mean g := by
  unfold pair mean
  rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

/-- Taking a coordinatewise image preserves the product law. -/
theorem independent_map {I : Type*} [Fintype I] [DecidableEq I]
    (q : I → FiniteLaw Ω) (f : I → Ω → Ξ) :
    (independent q).map (fun a i => f i (a i)) = independent (fun i => (q i).map (f i)) := by
  classical
  have h {p r : FiniteLaw (I → Ξ)} (hm : p.mass = r.mass) : p = r := by
    cases p
    cases r
    cases hm
    rfl
  apply h
  funext a
  simp only [map, independent, Finset.sum_filter]
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro b _
  by_cases hb : (fun i => f i (b i)) = a
  · rw [ite_eq_left hb]
    apply Finset.prod_congr rfl
    intro i _
    simp [congrFun hb i]
  · rw [ite_eq_right hb]
    obtain ⟨i, hi⟩ : ∃ i, f i (b i) ≠ a i := by
      by_contra! h
      exact hb (funext h)
    exact (Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)).symm

/-- If a test is zero when one coordinate is inactive, multiplying the
active mass at that coordinate multiplies its expectation by the same factor. -/
theorem mean_rescale_active {I : Type*} [Fintype I] [DecidableEq I]
    (q r : I → FiniteLaw (Option Ω)) (i : I) (ρ : ℝ) (f : (I → Option Ω) → ℝ)
    (hRest : ∀ j, j ≠ i → r j = q j)
    (hScale : ∀ a : Ω, (r i).mass (some a) = ρ * (q i).mass (some a))
    (hZero : ∀ a, a i = none → f a = 0) :
    (independent r).mean f = ρ * (independent q).mean f := by
  classical
  simp only [mean, independent, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  cases hA : a i with
  | none => simp [hZero a hA]
  | some m =>
    have hProd : (∏ j ∈ Finset.univ.erase i, (r j).mass (a j)) =
        ∏ j ∈ Finset.univ.erase i, (q j).mass (a j) := by
      apply Finset.prod_congr rfl
      intro j hj
      rw [hRest j (Finset.mem_erase.mp hj).1]
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i),
      ← Finset.prod_erase_mul _ _ (Finset.mem_univ i), hProd, hA, hScale]
    ring

end EN.Rounding.FiniteLaw
end

/- EN.Rounding.Locality -/
section
/- Determining the output from local coordinates, as in the tests and
the dependency bound in Section 5. -/

namespace EN.Rounding

open Finset

universe u v

variable {V : Type u} [Fintype V] [DecidableEq V] (X : SimpleGraph V) [DecidableRel X.Adj]

omit [Fintype V] in
theorem mem_activeBall_iff (S : Finset V) (v w : V) (L : ℕ) :
    w ∈ activeBall X S v L ↔
      ∃ p : X.Walk v w, p.length ≤ L ∧ ∀ z ∈ p.support, z ∈ S := by
  classical
  by_cases hv : v ∈ S
  · rw [activeBall, dite_eq_left hv]
    constructor
    · intro h
      obtain ⟨w', hw, rfl⟩ := mem_map.mp h
      obtain ⟨p, hp⟩ := (roundBall_walk (X.induce (↑S : Set V)) _ _ L).mp hw
      let incl := (SimpleGraph.Embedding.induce (G := X) (↑S : Set V)).toHom
      change ∃ p : X.Walk (incl ⟨v, hv⟩) (incl w'), p.length ≤ L ∧ ∀ z ∈ p.support, z ∈ S
      refine ⟨p.map incl, (p.length_map incl).le.trans hp, ?_⟩
      intro z hz
      rw [SimpleGraph.Walk.support_map] at hz
      obtain ⟨z', _, rfl⟩ := List.mem_map.mp hz
      exact z'.property
    · rintro ⟨p, hp, hs⟩
      let p' := p.induce (↑S : Set V) hs
      have hLen : p'.length = p.length := by
        let incl := (SimpleGraph.Embedding.induce (G := X) (↑S : Set V)).toHom
        rw [← p'.length_map incl]
        exact congrArg SimpleGraph.Walk.length (p.map_induce (s := (↑S : Set V)) hs)
      exact mem_map.mpr ⟨⟨w, hs _ p.end_mem_support⟩,
        (roundBall_walk _ _ _ _).mpr ⟨p', hLen.trans_le hp⟩, rfl⟩
  · rw [activeBall, dite_eq_right hv]
    constructor
    · exact fun h => (notMem_empty _ h).elim
    · rintro ⟨p, _, hs⟩
      exact (hv (hs _ p.start_mem_support)).elim

theorem activeBall_subset_roundBall (S : Finset V) (v : V) (L : ℕ) :
    activeBall X S v L ⊆ roundBall X v L := by
  intro w hw
  obtain ⟨p, hp, _⟩ := (mem_activeBall_iff X S v w L).mp hw
  exact (roundBall_walk X _ _ _).mpr ⟨p, hp⟩

theorem activeBall_congr {S T : Finset V} {v : V} {L : ℕ}
    (h : ∀ w ∈ roundBall X v L, w ∈ S ↔ w ∈ T) :
    activeBall X S v L = activeBall X T v L := by
  ext w
  rw [mem_activeBall_iff, mem_activeBall_iff]
  apply exists_congr
  intro p
  by_cases hp : p.length ≤ L
  · simp only [hp, true_and]
    apply forall_congr'
    intro z
    by_cases hz : z ∈ p.support
    · simpa only [hz, true_implies] using
        h z ((roundBall_walk X _ _ _).mpr ⟨p.takeUntil z hz, (p.length_takeUntil_le_length
          hz).trans hp⟩)
    · simp [hz]
  · simp [hp]

variable {X}

/-- A vertex's output is determined by the sampled coordinates in its
radius-L ball in the host graph. -/
theorem LocalRule.output_determinedBy {M : Type v} [Fintype M] [Inhabited M] {L : ℕ}
    (R : LocalRule X M L) (Y : Finset V) (v : V) :
    FiniteLaw.determinedBy (roundBall X v L) (fun a => v ∈ R.output Y a) := by
  intro a b h
  have hv : v ∈ roundBall X v L := (roundBall_walk X _ _ _).mpr ⟨.nil, Nat.zero_le _⟩
  have hAct (w : V) (hw : w ∈ roundBall X v L) :
      w ∈ LocalRule.active Y a ↔ w ∈ LocalRule.active Y b := by
    simp only [LocalRule.active, mem_filter, h w hw]
  by_cases ha : v ∈ LocalRule.active Y a
  · exact propext (R.local_out _ _ _ _ _ ha ((hAct v hv).mp ha)
      (activeBall_congr X hAct) (fun w hw => congrArg (fun z : Option M => z.getD default)
        (h w (activeBall_subset_roundBall X _ _ _ hw))))
  · have hNot : v ∉ LocalRule.active Y b := fun hb => ha ((hAct v hv).mpr hb)
    exact propext ⟨fun hvOut => (ha (R.out_subset _ _ hvOut)).elim,
      fun hvOut => (hNot (R.out_subset _ _ hvOut)).elim⟩

end EN.Rounding
end

/- EN.Rounding.ActiveWalks -/
section
/- Path counts and their activation probabilities for the local tests
in Steps 2 and 3 of Section 5. -/

namespace EN.Rounding

open FiniteLaw
open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V] (X : SimpleGraph V) [DecidableRel X.Adj]

private theorem walks_zero_card (v u : V) :
    (X.finsetWalkLength 0 v u).card = if v = u then 1 else 0 := by
  by_cases h : v = u
  · subst u
    simp [SimpleGraph.finsetWalkLength]
  · simp [SimpleGraph.finsetWalkLength, h]

private theorem walks_succ_card_le (j : ℕ) (v u : V) :
    (X.finsetWalkLength (j + 1) v u).card ≤
      ∑ w : X.neighborSet v, (X.finsetWalkLength j w.val u).card := by
  let F (w : X.neighborSet v) :=
    (X.finsetWalkLength j w.val u).map
      ⟨fun p => SimpleGraph.Walk.cons w.property p, fun _ _ h => by cases h; rfl⟩
  change (Finset.univ.biUnion F).card ≤ _
  exact (Finset.card_biUnion_le (s := Finset.univ) (t := F)).trans_eq
    (Finset.sum_congr rfl fun _ _ => Finset.card_map _)

/-- The number of length-j walks starting at a vertex. -/
theorem walks_from_card_le (D : ℕ) (hdeg : ∀ v, X.degree v ≤ D) (v : V) (j : ℕ) :
    ∑ u, (X.finsetWalkLength j v u).card ≤ D ^ j := by
  classical
  induction j generalizing v with
  | zero =>
    simp_rw [walks_zero_card X]
    simp
  | succ j ih =>
    calc
      _ ≤ ∑ u : V, ∑ w : X.neighborSet v, (X.finsetWalkLength j w.val u).card := by
        apply Finset.sum_le_sum
        intro u _
        exact walks_succ_card_le X j v u
      _ = ∑ w : X.neighborSet v, ∑ u : V, (X.finsetWalkLength j w.val u).card := Finset.sum_comm
      _ ≤ ∑ _w : X.neighborSet v, D ^ j := Finset.sum_le_sum fun w _ => ih w.val
      _ ≤ _ := by
        rw [Finset.sum_const, Finset.card_univ, SimpleGraph.card_neighborSet_eq_degree,
          nsmul_eq_mul, pow_succ, mul_comm]
        exact Nat.mul_le_mul_left _ (hdeg v)

/-- The number of length-(j+1) walks between specified endpoints. -/
theorem walks_between_card_le (D : ℕ) (hdeg : ∀ v, X.degree v ≤ D) (v u : V) (j : ℕ) :
    (X.finsetWalkLength (j + 1) v u).card ≤ D ^ j := by
  classical
  induction j generalizing v with
  | zero =>
    unfold SimpleGraph.finsetWalkLength
    apply Finset.card_biUnion_le.trans
    simp only [Finset.card_map, walks_zero_card X, pow_zero]
    by_cases h : u ∈ X.neighborSet v
    · let a : X.neighborSet v := ⟨u, h⟩
      have he (w : X.neighborSet v) : w.val = u ↔ w = a := ⟨fun hh => Subtype.ext hh, fun hh =>
        congrArg Subtype.val hh⟩
      simp only [he]
      simp
    · have hn (w : X.neighborSet v) : w.val ≠ u := fun he => h (he ▸ w.property)
      simp [hn]
  | succ j ih =>
    calc
      _ ≤ ∑ w : X.neighborSet v, (X.finsetWalkLength (j + 1) w.val u).card :=
        walks_succ_card_le X (j + 1) v u
      _ ≤ ∑ _w : X.neighborSet v, D ^ j := Finset.sum_le_sum fun w _ => ih w.val
      _ ≤ _ := by
        rw [Finset.sum_const, Finset.card_univ, SimpleGraph.card_neighborSet_eq_degree,
          nsmul_eq_mul, pow_succ, mul_comm]
        exact Nat.mul_le_mul_left _ (hdeg v)

variable {Ω : Type*} [Fintype Ω]

/-- The joint probability of independently sampled coordinate events on a finite set. -/
theorem FiniteLaw.chance_coordinate_intersection (q : V → FiniteLaw Ω) (S : Finset V)
    (A : V → Ω → Prop) :
    (independent q).chance (fun a => ∀ v ∈ S, A v (a v)) = ∏ v ∈ S, (q v).chance (A v) := by
  classical
  let g (v : V) (a : Ω) := if v ∈ S then eventIndicator (A v a) else 1
  have hFact (a : V → Ω) : eventIndicator (∀ v ∈ S, A v (a v)) = ∏ v, g v (a v) := by
    by_cases h : ∀ v ∈ S, A v (a v)
    · rw [eventIndicator, ite_eq_left h]
      symm
      apply Finset.prod_eq_one
      intro v _
      by_cases hv : v ∈ S <;> simp [g, hv, eventIndicator, h v]
    · push Not at h
      obtain ⟨v, hv, hn⟩ := h
      rw [eventIndicator, ite_eq_right fun h => hn (h v hv)]
      exact (Finset.prod_eq_zero (Finset.mem_univ v) (by simp [g, hv, eventIndicator, hn])).symm
  rw [chance_eq_mean_indicator]
  simp_rw [hFact]
  rw [independent_product q g]
  calc
    _ = ∏ v ∈ S, (q v).mean (g v) := by
      symm
      apply Finset.prod_subset (Finset.subset_univ S)
      intro v _ hv
      simp [g, hv]
    _ = _ := by
      apply Finset.prod_congr rfl
      intro v hv
      simp [g, hv, chance_eq_mean_indicator]

end EN.Rounding
end

/- EN.Rounding.AllowedLocality -/
section
/- Restricting a common activation sample to two allowed sets in
Steps 2 and 3 of Section 5. -/

namespace EN.Rounding

variable {V : Type*} [Fintype V] [DecidableEq V] {X : SimpleGraph V} [DecidableRel X.Adj]

omit [Fintype V] in
theorem activeBall_mono {S T : Finset V} (h : S ⊆ T) (v : V) (L : ℕ) :
    activeBall X S v L ⊆ activeBall X T v L := by
  classical
  intro u hu
  obtain ⟨p, hp, hS⟩ := (mem_activeBall_iff X S v u L).mp hu
  exact (mem_activeBall_iff X T v u L).mpr ⟨p, hp, fun z hz => h (hS z hz)⟩

omit [Fintype V] in
theorem activeBall_subset_active (S : Finset V) (v : V) (L : ℕ) :
    activeBall X S v L ⊆ S := by
  classical
  intro u hu
  obtain ⟨p, _, hS⟩ := (mem_activeBall_iff X S v u L).mp hu
  exact hS u p.end_mem_support

omit [Fintype V] in
/-- Restricting a set of active vertices affects an active ball only through
retention of vertices within the original active ball. -/
theorem activeBall_congrWithin {S A B : Finset V} {v : V} {L : ℕ}
    (hA : A ⊆ S) (hB : B ⊆ S)
    (h : ∀ u ∈ activeBall X S v L, u ∈ A ↔ u ∈ B) :
    activeBall X A v L = activeBall X B v L := by
  classical
  have step {A B : Finset V} (hA : A ⊆ S)
      (h : ∀ u ∈ activeBall X S v L, u ∈ A → u ∈ B) :
      activeBall X A v L ⊆ activeBall X B v L := by
    intro u hu
    obtain ⟨p, hp, hPath⟩ := (mem_activeBall_iff X A v u L).mp hu
    apply (mem_activeBall_iff X B v u L).mpr
    refine ⟨p, hp, fun z hz => h z ?_ (hPath z hz)⟩
    apply (mem_activeBall_iff X S v z L).mpr
    exact ⟨p.takeUntil z hz, (p.length_takeUntil_le_length hz).trans hp,
      fun y hy => hA (hPath y (p.support_takeUntil_subset_support hz hy))⟩
  exact Finset.Subset.antisymm (step hA fun u hu => (h u hu).mp)
    (step hB fun u hu => (h u hu).mpr)

variable {M : Type*} [Fintype M] [Inhabited M] {L : ℕ}

omit [Fintype V] in
/-- As a function of the allowed set, a test rooted at v depends only on
retention within the ball of v in the common activation sample. -/
theorem LocalRule.output_congr_allowed (R : LocalRule X M L)
    {Y W W' : Finset V} (hW : W ⊆ Y) (hW' : W' ⊆ Y) (a : V → Option M) (v : V)
    (h : ∀ u ∈ activeBall X (active Y a) v L, u ∈ W ↔ u ∈ W') :
    v ∈ R.output W a ↔ v ∈ R.output W' a := by
  classical
  let A := active W a
  let B := active W' a
  let S := active Y a
  have hA : A ⊆ S := Finset.filter_subset_filter _ hW
  have hB : B ⊆ S := Finset.filter_subset_filter _ hW'
  have hAgree (u : V) (hu : u ∈ activeBall X S v L) : u ∈ A ↔ u ∈ B := by
    simp only [A, B, active, Finset.mem_filter, h u hu]
  have hBall := activeBall_congrWithin hA hB hAgree
  by_cases hv : v ∈ S
  · have hvBall : v ∈ activeBall X S v L :=
      (mem_activeBall_iff X S v v L).mpr ⟨.nil, Nat.zero_le _, by simp [hv]⟩
    by_cases hvA : v ∈ A
    · exact R.local_out _ _ _ _ _ hvA ((hAgree v hvBall).mp hvA) hBall (fun _ _ => rfl)
    · exact ⟨fun h => (hvA (R.out_subset _ _ h)).elim,
        fun h => (hvA ((hAgree v hvBall).mpr (R.out_subset _ _ h))).elim⟩
  · exact ⟨fun h => (hv (hA (R.out_subset _ _ h))).elim,
      fun h => (hv (hB (R.out_subset _ _ h))).elim⟩

omit [Fintype V] in
/-- Changing a single allowed vertex can change a test only when that
vertex belongs to the sampled active ball. -/
theorem LocalRule.output_congr_off_activeBall (R : LocalRule X M L)
    {Y W W' : Finset V} (hW : W ⊆ Y) (hW' : W' ⊆ Y) (a : V → Option M) (v u : V)
    (hu : u ∉ activeBall X (active Y a) v L)
    (h : ∀ z, z ≠ u → (z ∈ W ↔ z ∈ W')) :
    v ∈ R.output W a ↔ v ∈ R.output W' a :=
  R.output_congr_allowed hW hW' a v (fun z hz => h z (fun he => hu (he ▸ hz)))

end EN.Rounding
end

/- EN.Rounding.ColourRound -/
section
/- The colouring and the single-colour marginals in Section 5. -/

namespace EN.Rounding

open scoped BigOperators

universe u v w

variable {V : Type u} [Fintype V] [DecidableEq V] {X : SimpleGraph V} [DecidableRel X.Adj]
variable {M : Type v} [Fintype M] [Inhabited M] {L : ℕ}
variable {J : Type w} [Fintype J] [DecidableEq J]

/-- Section 5. The set that remains uncoloured after an output set has
been chosen for each colour. -/
def uncoloured (Y : Finset V) (O : J → Finset V) : Finset V :=
  Y \ Finset.univ.biUnion O

omit [DecidableEq J] [DecidableRel X.Adj] [Fintype V] in
/-- Section 5. A vertex output by at least one colour receives the least
such colour, and each output is an independent set. -/
theorem colour_of_outputs [LinearOrder J] (Y : Finset V) (O : J → Finset V)
    (hO : ∀ c : J, ∀ v w, v ∈ O c → w ∈ O c → ¬X.Adj v w) :
    ∃ c : ↥(Y \ uncoloured Y O) → J,
      ∀ v w, X.Adj v.val w.val → c v ≠ c w := by
  classical
  let avail (v : ↥(Y \ uncoloured Y O)) : Finset J := Finset.univ.filter (fun j => v.val ∈ O j)
  have hNonempty (v : ↥(Y \ uncoloured Y O)) : (avail v).Nonempty := by
    obtain ⟨hv, hn⟩ := Finset.mem_sdiff.mp v.property
    have hU : v.val ∈ Finset.univ.biUnion O := by
      by_contra h
      exact hn (Finset.mem_sdiff.mpr ⟨hv, h⟩)
    obtain ⟨j, hj, hvj⟩ := Finset.mem_biUnion.mp hU
    exact ⟨j, Finset.mem_filter.mpr ⟨hj, hvj⟩⟩
  let c (v : ↥(Y \ uncoloured Y O)) := (avail v).min' (hNonempty v)
  have hMem (v : ↥(Y \ uncoloured Y O)) : v.val ∈ O (c v) := by
    have h := Finset.min'_mem (avail v) (hNonempty v)
    change c v ∈ avail v at h
    exact (Finset.mem_filter.mp h).2
  exact ⟨c, fun v w hadj heq => hO (c v) _ _ (hMem v) (heq.symm ▸ hMem w) hadj⟩

/-- Section 5. Run the rule corresponding to each colour independently. -/
noncomputable def colourTrial (R : J → LocalRule X M L) : FiniteLaw (J → V → Option M) :=
  FiniteLaw.independent (fun c => (R c).draw)

omit [DecidableEq J] [Fintype V] in
/-- For a set S of allowed vertices, all of S survives the round exactly
when it avoids the output for each colour. -/
theorem subset_uncoloured_iff {Y S : Finset V} (hS : S ⊆ Y) (O : J → Finset V) :
    S ⊆ uncoloured Y O ↔ ∀ c : J, Disjoint S (O c) := by
  classical
  constructor
  · intro h c
    rw [Finset.disjoint_left]
    intro v hv hvc
    exact (Finset.mem_sdiff.mp (h hv)).2
      (Finset.mem_biUnion.mpr ⟨c, Finset.mem_univ _, hvc⟩)
  · intro h v hv
    refine Finset.mem_sdiff.mpr ⟨hS hv, fun h' => ?_⟩
    obtain ⟨c, _, hc⟩ := Finset.mem_biUnion.mp h'
    exact Finset.disjoint_left.mp (h c) hv hc

/-- Section 5, Step 1. The survival probability factors over the colours. -/
theorem subset_uncoloured_chance (R : J → LocalRule X M L) {Y S : Finset V} (hS : S ⊆ Y) :
    (colourTrial R).chance (fun a => S ⊆ uncoloured Y (fun c => (R c).output Y (a c))) =
      ∏ c : J, (R c).draw.chance (fun a => Disjoint S ((R c).output Y a)) := by
  classical
  let g (c : J) (a : V → Option M) := eventIndicator (Disjoint S ((R c).output Y a))
  have hIndicators (a : J → V → Option M) :
      eventIndicator (S ⊆ uncoloured Y (fun c => (R c).output Y (a c))) =
        ∏ c : J, g c (a c) := by
    have he := subset_uncoloured_iff hS (fun c => (R c).output Y (a c))
    by_cases h : ∀ c : J, Disjoint S ((R c).output Y (a c))
    · simp only [eventIndicator, ite_eq_left (he.mpr h)]
      exact (Finset.prod_eq_one fun c _ => by simp [g, eventIndicator, h c]).symm
    · push Not at h
      obtain ⟨c, hc⟩ := h
      rw [eventIndicator, ite_eq_right (fun h => hc (he.mp h c))]
      exact (Finset.prod_eq_zero (Finset.mem_univ c) (by simp [g, eventIndicator, hc])).symm
  change (colourTrial R).mean
      (fun a => eventIndicator (S ⊆ uncoloured Y (fun c => (R c).output Y (a c)))) =
    ∏ c : J, (R c).draw.mean (g c)
  simp_rw [hIndicators]
  exact FiniteLaw.independent_product (fun c => (R c).draw) g

end EN.Rounding
end
end

/- EN.Rounding.Reindex -/
section
/- EN.Rounding.Thinning -/
section
/- Section 4's thinning operation on finite local rules. -/

namespace EN.Rounding

open scoped BigOperators

namespace FiniteLaw

/-- The independent retain-or-discard mark used in thinning. -/
noncomputable def bernoulli (p : ℝ) (h₀ : 0 ≤ p) (h₁ : p ≤ 1) : FiniteLaw Bool where
  mass b := if b then p else 1 - p
  nonneg := by
    intro b
    cases b <;> simp [h₀, sub_nonneg.mpr h₁]
  total := by simp

theorem bernoulli_chance (p : ℝ) (h₀ : 0 ≤ p) (h₁ : p ≤ 1) :
    (bernoulli p h₀ h₁).chance (fun b => b = true) = p := by
  classical
  simp [chance_eq_mean_indicator, mean, bernoulli, eventIndicator]

theorem mean_independent_pair {I A B : Type*} [Fintype I] [DecidableEq I] [Fintype A] [Fintype B]
    (p : I → FiniteLaw A) (q : I → FiniteLaw B) (f : (I → A × B) → ℝ) :
    (independent (fun i => (p i).pair (q i))).mean f =
      ((independent p).pair (independent q)).mean (fun a => f (fun i => (a.1 i, a.2 i))) := by
  classical
  let e : ((I → A) × (I → B)) ≃ (I → A × B) :=
    ⟨fun a i => (a.1 i, a.2 i), fun a => (fun i => (a i).1, fun i => (a i).2),
      fun _ => rfl, fun _ => rfl⟩
  simp only [mean, independent, pair]
  rw [← e.sum_comp]
  apply Finset.sum_congr rfl
  intro a _
  change (∏ i, (p i).mass (a.1 i) * (q i).mass (a.2 i)) * f (e a) =
    ((∏ i, (p i).mass (a.1 i)) * ∏ i, (q i).mass (a.2 i)) * f (e a)
  rw [Finset.prod_mul_distrib]

private theorem activate_pair_bernoulli {M : Type*} [Fintype M] (p : FiniteLaw M)
    (α θ : ℝ) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) :
    (((p.activate α hα₀ hα₁).pair (bernoulli θ hθ₀ hθ₁)).map
      (fun a => a.1.map (fun m => (m, a.2)))) =
      (p.pair (bernoulli θ hθ₀ hθ₁)).activate α hα₀ hα₁ := by
  classical
  have hEq {q r : FiniteLaw (Option (M × Bool))} (h : q.mass = r.mass) : q = r := by
    cases q
    cases r
    cases h
    rfl
  apply hEq
  funext a
  cases a with
  | none =>
    simp only [map, Finset.sum_filter, Fintype.sum_prod_type, Fintype.sum_option]
    simp [activate, pair, bernoulli]
    ring
  | some a =>
    obtain ⟨m, b⟩ := a
    simp only [map, Finset.sum_filter, Fintype.sum_prod_type, Fintype.sum_option]
    cases b <;> simp [activate, pair, bernoulli] <;> ring

end FiniteLaw

namespace LocalRule

variable {V M : Type*} [Fintype V] [DecidableEq V] [Fintype M]
variable {X : SimpleGraph V} [DecidableRel X.Adj] {L : ℕ} (R : LocalRule X M L)

/-- Section 4. Thin each output independently using an extra mark. -/
noncomputable def thin (θ : V → ℝ) (hθ₀ : ∀ v, 0 ≤ θ v) (hθ₁ : ∀ v, θ v ≤ 1) :
    LocalRule X (M × Bool) L where
  activation := R.activation
  activation_nonneg := R.activation_nonneg
  activation_le_one := R.activation_le_one
  marks v := (R.marks v).pair (FiniteLaw.bernoulli (θ v) (hθ₀ v) (hθ₁ v))
  out S m := (R.out S (fun v => (m v).1)).filter (fun v => (m v).2)
  out_subset S m := (Finset.filter_subset _ _).trans (R.out_subset S _)
  independent S m v w hv hw := R.independent S _ v w (Finset.mem_filter.mp hv).1
    (Finset.mem_filter.mp hw).1
  local_out := by
    intro S T m n v hvS hvT hBall hMark
    have hv : v ∈ activeBall X S v L :=
      (mem_activeBall_iff X S v v L).mpr ⟨.nil, Nat.zero_le _, by simp [hvS]⟩
    simp only [Finset.mem_filter, congrArg Prod.snd (hMark v hv)]
    rw [R.local_out S T (fun u => (m u).1) (fun u => (n u).1) v hvS hvT hBall
      (fun u hu => congrArg Prod.fst (hMark u hu))]

/-- Section 4. Thinning multiplies each output probability by its
retention probability, on every allowed set. -/
theorem thin_outputProbability [Inhabited M] (θ : V → ℝ) (hθ₀ : ∀ v, 0 ≤ θ v)
    (hθ₁ : ∀ v, θ v ≤ 1) (Y : Finset V) (v : V) :
    (R.thin θ hθ₀ hθ₁).outputProbability Y v = R.outputProbability Y v * θ v := by
  classical
  let p (u : V) :=
    (R.marks u).activate (R.activation u) (R.activation_nonneg u) (R.activation_le_one u)
  let q (u : V) := FiniteLaw.bernoulli (θ u) (hθ₀ u) (hθ₁ u)
  let combine (u : V) (z : Option M × Bool) := z.1.map (fun a => (a, z.2))
  have hLaw : (R.thin θ hθ₀ hθ₁).draw =
      (FiniteLaw.independent (fun u => (p u).pair (q u))).map (fun a u => combine u (a u)) := by
    rw [FiniteLaw.independent_map]
    unfold draw
    congr 1
    funext u
    exact (FiniteLaw.activate_pair_bernoulli (R.marks u) ..).symm
  have hOut (a : V → Option M) (b : V → Bool) :
      v ∈ (R.thin θ hθ₀ hθ₁).output Y (fun u => combine u (a u, b u)) ↔
        v ∈ R.output Y a ∧ b v = true := by
    have hActive : active Y (fun u => combine u (a u, b u)) = active Y a := by
      ext u
      cases h : a u <;> simp [active, combine, h]
    have hMarks : (fun u => ((combine u (a u, b u)).getD default).1) =
        fun u => (a u).getD default := by
      funext u
      cases h : a u <;> rfl
    simp only [output, thin, Finset.mem_filter, hActive, hMarks]
    cases h : a v with
    | none =>
      have hN : v ∉ R.out (active Y a) (fun u => (a u).getD default) := by
        intro hv
        have ha := R.out_subset _ _ hv
        simp [active, h] at ha
      simp [hN]
    | some m => simp [combine]
  simp only [outputProbability, FiniteLaw.chance_eq_mean_indicator, hLaw, FiniteLaw.mean_map]
  rw [FiniteLaw.mean_independent_pair]
  have hIndicator (a : (V → Option M) × (V → Bool)) :
      eventIndicator (v ∈ (R.thin θ hθ₀ hθ₁).output Y (fun u => combine u (a.1 u, a.2 u))) =
        eventIndicator (v ∈ R.output Y a.1) * eventIndicator (a.2 v = true) := by
    simp only [hOut]
    by_cases h : v ∈ R.output Y a.1 <;> by_cases h' : a.2 v = true <;> simp [eventIndicator, h, h']
  simp_rw [hIndicator]
  rw [FiniteLaw.pair_mean_mul (FiniteLaw.independent p) (FiniteLaw.independent q)
    (fun a => eventIndicator (v ∈ R.output Y a)) (fun a => eventIndicator (a v = true)),
    FiniteLaw.coordinate_mean q v (fun b => eventIndicator (b = true))]
  change R.draw.mean (fun a => eventIndicator (v ∈ R.output Y a)) *
    (q v).chance (fun b => b = true) = _
  rw [FiniteLaw.bernoulli_chance]

end LocalRule
end EN.Rounding
end

/- EN.Rounding.BallWeights -/
section
/- Activation probabilities in a sampled ball, used to weight influences
in Sections 5.1 and 5.2. -/

namespace EN.Rounding

open FiniteLaw
open scoped BigOperators

variable {V Ω : Type*} [Fintype V] [DecidableEq V] [Fintype Ω]
variable (X : SimpleGraph V) [DecidableRel X.Adj]

/-- Section 5, Step 3. A sum over possible lengths of a path from v to u.
Counting all walks gives a convenient upper bound for the path count. -/
noncomputable def influenceWeight (a : ℝ) (L : ℕ) (v u : V) : ℝ :=
  if v = u then 0 else ∑ j ∈ Finset.Icc 1 L, ((X.finsetWalkLength j v u).card : ℝ) * a ^ (j + 1)

theorem influenceWeight_nonneg {a : ℝ} (ha : 0 ≤ a) (L : ℕ) (v u : V) :
    0 ≤ influenceWeight X a L v u := by
  unfold influenceWeight
  split
  · exact le_rfl
  · exact Finset.sum_nonneg fun j _ => by positivity

theorem influenceWeight_of_outside_ball (a : ℝ) (L : ℕ) (v u : V) (h : u ∉ roundBall X v L) :
    influenceWeight X a L v u = 0 := by
  unfold influenceWeight
  split
  · rfl
  · apply Finset.sum_eq_zero
    intro j hj
    have hWalk : X.finsetWalkLength j v u = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro p hp
      have hl := SimpleGraph.mem_finsetWalkLength_iff.mp hp
      exact h ((roundBall_walk X _ _ _).mpr ⟨p, hl.trans_le (Finset.mem_Icc.mp hj).2⟩)
    simp [hWalk]

/-- The common activation sample contains a path to u only with
probability at most its influence weight. -/
theorem activeBall_chance_le_influence (q : V → FiniteLaw Ω) (A : V → Ω → Prop)
    (S : (V → Ω) → Finset V) (hS : ∀ b v, v ∈ S b → A v (b v))
    (a : ℝ) (ha : 0 ≤ a) (hA : ∀ v, (q v).chance (A v) ≤ a)
    (L : ℕ) {v u : V} (hne : v ≠ u) :
    (independent q).chance (fun b => u ∈ activeBall X (S b) v L) ≤ influenceWeight X a L v u := by
  classical
  let P (j : ℕ) := (X.finsetWalkLength j v u).filter (fun w => w.IsPath)
  let pathEvent (p : X.Walk v u) (b : V → Ω) := ∀ z ∈ p.support.toFinset, A z (b z)
  let lengthEvent (j : ℕ) (b : V → Ω) := ∃ p ∈ P j, pathEvent p b
  have hIncl (b : V → Ω) : u ∈ activeBall X (S b) v L →
      ∃ j ∈ Finset.Icc 1 L, lengthEvent j b := by
    intro hu
    obtain ⟨p, hp, hSupp⟩ := (mem_activeBall_iff X (S b) v u L).mp hu
    let p' : X.Walk v u := p.toPath
    have hLength : p'.length ≤ p.length := p.length_bypass_le_length
    have hPos : 1 ≤ p'.length := by
      by_contra! h
      exact hne (p'.eq_of_length_eq_zero (by omega))
    refine ⟨p'.length, Finset.mem_Icc.mpr ⟨hPos, hLength.trans hp⟩, p',
      Finset.mem_filter.mpr ⟨SimpleGraph.mem_finsetWalkLength_iff.mpr rfl, p.toPath.property⟩, ?_⟩
    intro z hz
    exact hS b z (hSupp z (p.support_toPath_subset_support (List.mem_toFinset.mp hz)))
  have hPath (j : ℕ) (p : X.Walk v u) (hp : p ∈ P j) :
      (independent q).chance (pathEvent p) ≤ a ^ (j + 1) := by
    obtain ⟨hlen, hIsPath⟩ := Finset.mem_filter.mp hp
    have hLen := SimpleGraph.mem_finsetWalkLength_iff.mp hlen
    have hsize : p.support.toFinset.card = j + 1 := by
      rw [List.toFinset_card_of_nodup hIsPath.support_nodup, SimpleGraph.Walk.length_support, hLen]
    unfold pathEvent
    rw [chance_coordinate_intersection q _ A]
    calc
      _ ≤ ∏ _z ∈ p.support.toFinset, a := Finset.prod_le_prod₀
        (fun z _ => chance_nonneg _ _) (fun z _ => hA z)
      _ = _ := by rw [Finset.prod_const, hsize]
  have hLength (j : ℕ) : (independent q).chance (lengthEvent j) ≤
      ((X.finsetWalkLength j v u).card : ℝ) * a ^ (j + 1) := by
    refine (chance_finite_union_le (independent q) (P j) pathEvent).trans ?_
    calc
      _ ≤ ∑ _p ∈ P j, a ^ (j + 1) := Finset.sum_le_sum (hPath j)
      _ = (P j).card * a ^ (j + 1) := by simp [nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ _))) (by positivity)
  refine ((independent q).chance_mono hIncl).trans
    ((chance_finite_union_le (independent q) (Finset.Icc 1 L) lengthEvent).trans ?_)
  unfold influenceWeight
  rw [ite_eq_right hne]
  exact Finset.sum_le_sum fun j _ => hLength j

end EN.Rounding
end

/- EN.Rounding.Dependencies -/
section
/- The local dependency graph for the simultaneous tests in Section 5. -/

namespace EN.Rounding

open scoped BigOperators

variable {V Ω J : Type*} [Fintype V] [DecidableEq V] [Fintype J] [DecidableEq J] [Fintype Ω]

/-- Exchange the channel and vertex coordinates of a mark assignment. -/
def transpose : (J → V → Ω) ≃ (V → J → Ω) where
  toFun a v c := a c v
  invFun a c v := a v c
  left_inv _ := rfl
  right_inv _ := rfl

/-- Independent choice for each vertex and colour has the same law when
grouped by vertices as when grouped by colours. -/
theorem mean_by_vertices (q : J → V → FiniteLaw Ω) (f : (J → V → Ω) → ℝ) :
    (FiniteLaw.independent (fun v => FiniteLaw.independent (fun c => q c v))).mean
      (fun x => f (fun c v => x v c)) =
      (FiniteLaw.independent (fun c => FiniteLaw.independent (q c))).mean f := by
  classical
  simp only [FiniteLaw.mean, FiniteLaw.independent]
  rw [← (transpose (J := J) (V := V) (Ω := Ω)).sum_comp]
  apply Finset.sum_congr rfl
  intro a _
  change (∏ v, ∏ c, (q c v).mass (a c v)) * f a = (∏ c, ∏ v, (q c v).mass (a c v)) * f a
  rw [Finset.prod_comm]

theorem chance_by_vertices (q : J → V → FiniteLaw Ω) (A : (J → V → Ω) → Prop) :
    (FiniteLaw.independent (fun v => FiniteLaw.independent (fun c => q c v))).chance
      (fun x => A (fun c v => x v c)) =
      (FiniteLaw.independent (fun c => FiniteLaw.independent (q c))).chance A := by
  simp only [FiniteLaw.chance_eq_mean_indicator]
  exact mean_by_vertices q (fun a => eventIndicator (A a))

variable {X : SimpleGraph V} [DecidableRel X.Adj]

/-- A vertex-indexed family of sufficiently rare bad events can all be
avoided if each is determined by the coordinates in a fixed-radius ball. -/
theorem local_test_avoidance (q : V → FiniteLaw Ω) (A : V → (V → Ω) → Prop)
    (L D : ℕ) (hdeg : ∀ v, X.degree v ≤ D)
    (hdet : ∀ v, FiniteLaw.determinedBy (roundBall X v L) (A v))
    (p : ℝ) (hp₀ : 0 ≤ p) (hp₁ : p < 1 / 2)
    (hprob : ∀ v, (FiniteLaw.independent q).chance (A v) ≤ p)
    (hsmall : ((D : ℝ) + 1) ^ (L + L) * p ≤ 1 / 4) :
    ∃ a : V → Ω, 0 < (FiniteLaw.independent q).mass a ∧ ∀ v, ¬A v a := by
  classical
  apply FiniteLaw.coordinate_lll_small_mass q A (fun v => roundBall X v L) hdet
    (fun v => (hprob v).trans_lt hp₁)
  intro v
  let W := Finset.univ.filter (fun u => ¬Disjoint (roundBall X v L) (roundBall X u L))
  have hCount := roundBall_dependency_count X L D hdeg v
  change W.card ≤ (D + 1) ^ (L + L) at hCount
  calc
    _ ≤ ∑ _u ∈ W, p := Finset.sum_le_sum (fun u _ => hprob u)
    _ = (W.card : ℝ) * p := by simp [nsmul_eq_mul]
    _ ≤ _ := (mul_le_mul_of_nonneg_right (by exact_mod_cast hCount) hp₀).trans hsmall

variable {M : Type*} [Fintype M] [Inhabited M] {L : ℕ}

omit [DecidableEq J] in
/-- The portion of the uncoloured set in a radius-m ball is determined by
the sampled vertex coordinates in the radius-(m+L) ball. Each coordinate
contains one mark for each colour. -/
theorem local_uncoloured_restriction (R : J → LocalRule X M L) (Y : Finset V)
    (v : V) (m : ℕ) :
    FiniteLaw.determinedBy (roundBall X v (m + L))
      (fun a : V → J → Option M =>
        uncoloured Y (fun c => (R c).output Y (fun u => a u c)) ∩ roundBall X v m) := by
  classical
  intro a b h
  ext u
  by_cases hu : u ∈ roundBall X v m
  · simp only [Finset.mem_inter, hu, and_true, uncoloured, Finset.mem_sdiff, Finset.mem_biUnion,
      Finset.mem_univ, true_and]
    have hSame (c : J) : u ∈ (R c).output Y (fun x => a x c) ↔
        u ∈ (R c).output Y (fun x => b x c) := by
      apply Iff.of_eq
      exact (R c).output_determinedBy Y u _ _ (fun w hw =>
        congrFun (h w (roundBall_comp X hu hw)) c)
    simp only [hSame]
  · simp [hu]

end EN.Rounding
end

/- EN.Rounding.OutputMarginals -/
section
/- Single-colour hit probabilities for sets of vertices in Section 5. -/

namespace EN.Rounding

open FiniteLaw
open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V] {X : SimpleGraph V} [DecidableRel X.Adj]
variable {M : Type*} [Fintype M] [Inhabited M] {L : ℕ}

/-- Expected value commutes with a finite sum. -/
theorem FiniteLaw.mean_sum_finset {I Ω : Type*} [Fintype Ω]
    (q : FiniteLaw Ω) (S : Finset I) (f : I → Ω → ℝ) :
    q.mean (fun a => ∑ i ∈ S, f i a) = ∑ i ∈ S, q.mean (f i) := by
  simp only [mean, Finset.mul_sum]
  rw [Finset.sum_comm]

omit [Inhabited M] in
/-- The probability that the sampled activation coordinate is present. -/
theorem LocalRule.activation_chance (R : LocalRule X M L) (v : V) :
    R.draw.chance (fun a => (a v).isSome = true) = R.activation v := by
  classical
  rw [chance_eq_mean_indicator]
  unfold LocalRule.draw
  rw [coordinate_mean _ v (fun o : Option M => eventIndicator (o.isSome = true))]
  rw [mean, Fintype.sum_option]
  simp [activate, eventIndicator, ← Finset.mul_sum, FiniteLaw.total]

/-- Two distinct vertices can both be output only if both were activated
independently. -/
theorem LocalRule.two_output_chance_le (R : LocalRule X M L) (Y : Finset V)
    {u v : V} (hne : u ≠ v) :
    R.draw.chance (fun a => u ∈ R.output Y a ∧ v ∈ R.output Y a) ≤ R.activation u * R.activation v
      := by
  classical
  have hDom (a : V → Option M) :
      u ∈ R.output Y a ∧ v ∈ R.output Y a → (a u).isSome ∧ (a v).isSome := by
    intro h
    constructor
    · exact (Finset.mem_filter.mp (R.out_subset _ _ h.1)).2
    · exact (Finset.mem_filter.mp (R.out_subset _ _ h.2)).2
  refine (R.draw.chance_mono hDom).trans_eq ?_
  let p (z : V) := (R.marks z).activate (R.activation z) (R.activation_nonneg z)
    (R.activation_le_one z)
  let g (z : V) (a : V → Option M) := eventIndicator ((a z).isSome = true)
  have hDet (z : V) : determinedBy {z} (g z) := by
    intro a b h
    unfold g
    rw [h z (Finset.mem_singleton_self _)]
  have hDis : Disjoint ({u} : Finset V) {v} := Finset.disjoint_singleton.mpr hne
  have hEq (a : V → Option M) : eventIndicator ((a u).isSome = true ∧ (a v).isSome = true) =
      g u a * g v a := by
    by_cases hu : (a u).isSome = true <;> by_cases hv : (a v).isSome = true <;>
      simp [eventIndicator, g, hu, hv]
  rw [chance_eq_mean_indicator]
  simp_rw [hEq]
  change (FiniteLaw.independent p).mean (fun a => g u a * g v a) = _
  rw [independent_disjoint p _ _ _ _ (hDet u) (hDet v) hDis]
  exact congrArg₂ (· * ·) (R.activation_chance u) (R.activation_chance v)

omit [DecidableEq V] [Fintype V] in
private theorem hitIndicator_bounds (S O : Finset V) :
    eventIndicator (¬Disjoint S O) ≤ (∑ v ∈ S, eventIndicator (v ∈ O)) ∧
      (∑ v ∈ S, eventIndicator (v ∈ O)) ≤ eventIndicator (¬Disjoint S O) +
        ∑ v ∈ S, ∑ u ∈ S, eventIndicator (v ≠ u ∧ v ∈ O ∧ u ∈ O) := by
  classical
  have hNon (A : Prop) : 0 ≤ eventIndicator A := by unfold eventIndicator; split <;> norm_num
  by_cases h : Disjoint S O
  · have hh (v : V) (hv : v ∈ S) : eventIndicator (v ∈ O) = 0 :=
      by simp [eventIndicator, fun ho => Finset.disjoint_left.mp h hv ho]
    rw [Finset.sum_eq_zero hh]
    exact ⟨by simp [eventIndicator, h],
      add_nonneg (hNon _) (Finset.sum_nonneg fun v _ => Finset.sum_nonneg fun u _ => hNon _)⟩
  obtain ⟨v, hvS, hvO⟩ := Finset.not_disjoint_iff.mp h
  have hInd : eventIndicator (¬Disjoint S O) = 1 := by simp [eventIndicator, h]
  rw [hInd]
  have hSum := Finset.sum_erase_add S (fun v => eventIndicator (v ∈ O)) hvS
  have hvI : eventIndicator (v ∈ O) = 1 := by simp [eventIndicator, hvO]
  rw [hvI] at hSum
  refine ⟨by rw [← hSum]; linarith only [Finset.sum_nonneg (s := S.erase v) (fun u _ => hNon (u ∈
    O))], ?_⟩
  have hOne : (∑ u ∈ S.erase v, eventIndicator (u ∈ O)) =
      ∑ u ∈ S, eventIndicator (v ≠ u ∧ v ∈ O ∧ u ∈ O) := by
    have he : (S.erase v).filter (fun u => u ∈ O) =
        S.filter (fun u => v ≠ u ∧ v ∈ O ∧ u ∈ O) := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_erase, hvO, true_and]
      tauto
    have hCard (A : Finset V) (p : V → Prop) [DecidablePred p] :
        (∑ u ∈ A, eventIndicator (p u)) = ((A.filter p).card : ℝ) := by
      rw [Finset.card_filter, Nat.cast_sum]
      apply Finset.sum_congr rfl
      intro u _
      by_cases hp : p u <;> simp [eventIndicator, hp]
    rw [hCard, hCard, he]
  rw [← hSum, hOne]
  have hBound : (∑ u ∈ S, eventIndicator (v ≠ u ∧ v ∈ O ∧ u ∈ O)) ≤
      ∑ v ∈ S, ∑ u ∈ S, eventIndicator (v ≠ u ∧ v ∈ O ∧ u ∈ O) :=
    Finset.single_le_sum
      (f := fun i => ∑ j ∈ S, eventIndicator (i ≠ j ∧ i ∈ O ∧ j ∈ O))
      (fun i _ => Finset.sum_nonneg fun j _ => hNon _) hvS
  linarith only [hBound]

/-- Section 5, Step 1. The error between the chance of hitting a set and
the sum of its output marginals is at most the square of its total activation
bound. -/
theorem LocalRule.hit_probability_estimate (R : LocalRule X M L) (Y S : Finset V)
    (a : ℝ) (ha : 0 ≤ a) (hAct : ∀ v ∈ S, R.activation v ≤ a) :
    let x := R.draw.chance (fun m => ¬Disjoint S (R.output Y m))
    let total := ∑ v ∈ S, R.outputProbability Y v
    x ≤ total ∧ total - x ≤ ((S.card : ℝ) * a) ^ 2 := by
  classical
  intro x total
  have hl := R.draw.mean_mono (fun m => (hitIndicator_bounds S (R.output Y m)).1)
  have hr := R.draw.mean_mono (fun m => (hitIndicator_bounds S (R.output Y m)).2)
  simp only [mean_add, mean_sum_finset, ← chance_eq_mean_indicator] at hl hr
  change x ≤ total at hl
  change total ≤ x + ∑ v ∈ S, ∑ u ∈ S,
    R.draw.chance (fun m => v ≠ u ∧ v ∈ R.output Y m ∧ u ∈ R.output Y m) at hr
  refine ⟨hl, ?_⟩
  have hSum : (∑ v ∈ S, ∑ u ∈ S,
    R.draw.chance (fun m => v ≠ u ∧ v ∈ R.output Y m ∧ u ∈ R.output Y m)) ≤
      ∑ _v ∈ S, ∑ _u ∈ S, a ^ 2 := by
    apply Finset.sum_le_sum
    intro v hv
    apply Finset.sum_le_sum
    intro u hu
    by_cases h : v = u
    · subst u
      simp [chance, mean, sq_nonneg]
    · have he := R.draw.chance_congr (A := fun m => v ≠ u ∧ v ∈ R.output Y m ∧ u ∈ R.output Y m)
        (B := fun m => v ∈ R.output Y m ∧ u ∈ R.output Y m) (fun _ => by simp [h])
      rw [he, pow_two]
      exact (R.two_output_chance_le Y h).trans (mul_le_mul (hAct v hv) (hAct u hu)
        (R.activation_nonneg u) ha)
  simp only [Finset.sum_const, nsmul_eq_mul] at hSum
  nlinarith only [hr, hSum]

end EN.Rounding
end

/- EN.Rounding.TruncatedTests -/
section
/- Truncating the weighted colour outputs before applying bounded
differences, as in Step 4 of Section 5. -/

namespace EN.Rounding

open scoped BigOperators
open FiniteLaw

variable {V Ω : Type*} [DecidableEq V] [Fintype Ω] {n : ℕ}

/-- Section 5. The sum of vertex weights over a colour output. -/
noncomputable def setWeight (w : V → ℝ) (S : Finset V) : ℝ := ∑ v ∈ S, w v

private theorem remaining_change_subset {Y : Finset V} {O O' : Fin n → Finset V} {i : Fin n}
    (h : ∀ j, j ≠ i → O j = O' j) :
    ((uncoloured Y O \ uncoloured Y O') ∪ (uncoloured Y O' \ uncoloured Y O)) ⊆ O i ∪ O' i := by
  intro v hv
  have left {A B : Fin n → Finset V} (hab : ∀ j, j ≠ i → A j = B j)
      (hv : v ∈ uncoloured Y A \ uncoloured Y B) : v ∈ B i := by
    obtain ⟨hvA, hvB⟩ := Finset.mem_sdiff.mp hv
    obtain ⟨hvY, hvA'⟩ := Finset.mem_sdiff.mp hvA
    have hHit : v ∈ Finset.univ.biUnion B := by
      by_contra h
      exact hvB (Finset.mem_sdiff.mpr ⟨hvY, h⟩)
    obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hHit
    by_cases hji : j = i
    · exact hji ▸ hj
    · exact (hvA' (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, (hab j hji).symm ▸ hj⟩)).elim
  rcases Finset.mem_union.mp hv with hv | hv
  · exact Finset.mem_union_right _ (left h hv)
  · exact Finset.mem_union_left _ (left (fun j hj => (h j hj).symm) hv)

/-- Test concentration after accounting for the discarded colours. The
tail assumption concerns the weight of one colour, and the sensitivity
assumption concerns changes to the set of remaining vertices. -/
theorem truncated_test_tail (q : Fin n → FiniteLaw Ω) (O : Fin n → Ω → Finset V)
    (Y : Finset V) (w : V → ℝ) (hw : ∀ v, 0 ≤ w v)
    (f : Finset V → ℝ) (C N cap β ε t : ℝ)
    (hN : 0 < N) (hc : 0 ≤ cap) (hC : 0 ≤ C) (ht : 0 ≤ t)
    (hf : ∀ S, 0 ≤ f S ∧ f S ≤ C)
    (hLip : ∀ S T, |f S - f T| ≤ setWeight w ((S \ T) ∪ (T \ S)) / N)
    (hTail : ∀ i, (q i).chance (fun a => cap < setWeight w (O i a)) ≤ β)
    (hSmall : C * ((n : ℝ) * β) ≤ ε / 2) :
    let μ := independent q
    let test (a : Fin n → Ω) := f (uncoloured Y fun i => O i (a i))
    μ.chance (fun a => ε < |test a - μ.mean test|) ≤
      (n : ℝ) * β + 2 * Real.exp (t ^ 2 * ((n : ℝ) * (2 * cap / N) ^ 2) / 2 - t * (ε / 2)) := by
  classical
  intro μ test
  let O' (i : Fin n) (a : Ω) := if setWeight w (O i a) ≤ cap then O i a else ∅
  let test' (a : Fin n → Ω) := f (uncoloured Y fun i => O' i (a i))
  let bad (a : Fin n → Ω) := ∃ i : Fin n, cap < setWeight w (O i (a i))
  have hCap (i : Fin n) (a : Ω) : setWeight w (O' i a) ≤ cap := by
    unfold O'
    split
    · assumption
    · simpa [setWeight] using hc
  have hb : μ.chance bad ≤ (n : ℝ) * β := by
    have h := chance_finite_union_le μ (Finset.univ : Finset (Fin n))
      (fun i (a : Fin n → Ω) => cap < setWeight w (O i (a i)))
    refine (le_of_eq ?_).trans (h.trans ?_)
    · apply chance_congr
      intro a
      simp [bad]
    · calc
        _ ≤ ∑ _i : Fin n, β := by
          apply Finset.sum_le_sum
          intro i _
          simp only [chance_eq_mean_indicator]
          change (independent q).mean (fun a => eventIndicator (cap < setWeight w (O i (a i)))) ≤ β
          rw [coordinate_mean q i (fun a => eventIndicator (cap < setWeight w (O i a)))]
          exact hTail i
        _ = _ := by simp [nsmul_eq_mul]
  have hAgree (a : Fin n → Ω) (ha : ¬bad a) : test a = test' a := by
    have hSame (i : Fin n) : O i (a i) = O' i (a i) := by
      exact (ite_eq_left (le_of_not_gt fun h => ha ⟨i, h⟩)).symm
    change f (uncoloured Y fun i => O i (a i)) = f (uncoloured Y fun i => O' i (a i))
    rw [show (fun i => O i (a i)) = (fun i => O' i (a i)) from funext hSame]
  have hMean : |μ.mean test - μ.mean test'| ≤ ε / 2 :=
    (mean_close_of_agrees μ test test' bad C hC (fun _ => hf _) (fun _ => hf _) hAgree).trans
      ((mul_le_mul_of_nonneg_left hb hC).trans hSmall)
  have hDiff (i : Fin n) (a b : Fin n → Ω) (h : ∀ j, j ≠ i → a j = b j) :
      |test' a - test' b| ≤ 2 * cap / N := by
    let A (j : Fin n) := O' j (a j)
    let B (j : Fin n) := O' j (b j)
    let S := uncoloured Y A
    let T := uncoloured Y B
    have hsub : (S \ T) ∪ (T \ S) ⊆ A i ∪ B i :=
      remaining_change_subset (fun j hj => congrArg (O' j) (h j hj))
    have hWeight : setWeight w ((S \ T) ∪ (T \ S)) ≤ 2 * cap := by
      have h₁ := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun v _ _ => hw v)
      change setWeight w ((S \ T) ∪ (T \ S)) ≤ setWeight w (A i ∪ B i) at h₁
      have h₂ := Finset.sum_union_inter (s₁ := A i) (s₂ := B i) (f := w)
      have h₃ := Finset.sum_nonneg (s := A i ∩ B i) (fun v _ => hw v)
      have hA := hCap i (a i)
      have hB := hCap i (b i)
      change setWeight w (A i) ≤ cap at hA
      change setWeight w (B i) ≤ cap at hB
      unfold setWeight at *
      linarith only [h₁, h₂, h₃, hA, hB]
    exact (hLip S T).trans (div_le_div_of_nonneg_right hWeight hN.le)
  have hConc := chance_bounded_differences q test' (fun _ => 2 * cap / N)
    (fun _ => by positivity) hDiff (ε / 2) t ht
  have hImp (a : Fin n → Ω) (ha : ε < |test a - μ.mean test|) :
      bad a ∨ ε / 2 < |test' a - μ.mean test'| := by
    by_cases hb' : bad a
    · exact Or.inl hb'
    · right
      by_contra! hh
      rw [hAgree a hb'] at ha
      have hTriangle := abs_sub_le (test' a) (μ.mean test') (μ.mean test)
      rw [abs_sub_comm (μ.mean test') (μ.mean test)] at hTriangle
      linarith only [ha, hh, hMean, hTriangle]
  refine (μ.chance_mono hImp).trans ((μ.chance_or_le _ _).trans (add_le_add hb ?_))
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using hConc

end EN.Rounding
end

/- EN.Rounding.RoundFinish -/
section
/- Equalizing the initial marginals in Section 4. -/

namespace EN.Rounding

open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V] {X : SimpleGraph V} [DecidableRel X.Adj]
variable {M : Type*} [Fintype M] [Inhabited M] {L : ℕ}

/-- A common thinning factor at each retained vertex attains the target
mean whenever the accelerated mean is at least the target. -/
theorem thin_to_mean (k : ℕ) (hk : 0 < k) (R : Fin k → LocalRule X M L)
    (U : Finset V) (p : ℝ) (hp : 0 ≤ p)
    (hMean : ∀ v ∈ U, (k : ℝ) * p ≤ ∑ i, (R i).outputProbability U v) :
    ∃ θ : V → ℝ, ∃ hθ₀ : ∀ v, 0 ≤ θ v, ∃ hθ₁ : ∀ v, θ v ≤ 1,
      ∀ v ∈ U, (∑ i, ((R i).thin θ hθ₀ hθ₁).outputProbability U v) = (k : ℝ) * p := by
  classical
  let want := (k : ℝ) * p
  let total (v : V) := ∑ i, (R i).outputProbability U v
  let θ (v : V) := if 0 < total v then want / total v else 0
  have hw : 0 ≤ want := by positivity
  have hθ₀ (v : V) : 0 ≤ θ v := by
    unfold θ
    split
    · exact div_nonneg hw (le_of_lt ‹0 < total v›)
    · exact le_rfl
  let θ' (v : V) := if v ∈ U then θ v else 0
  have hθ'₀ (v : V) : 0 ≤ θ' v := by
    unfold θ'
    split <;> first | exact hθ₀ v | exact le_rfl
  have hθ'₁ (v : V) : θ' v ≤ 1 := by
    unfold θ'
    split
    · next hv =>
        unfold θ
        split
        · exact (div_le_one ‹0 < total v›).mpr (hMean v hv)
        · norm_num
    · norm_num
  refine ⟨θ', hθ'₀, hθ'₁, ?_⟩
  intro v hv
  simp_rw [LocalRule.thin_outputProbability]
  rw [← Finset.sum_mul]
  change total v * θ' v = want
  rw [show θ' v = θ v by simp [θ', hv]]
  unfold θ
  split
  · field_simp [ne_of_gt ‹0 < total v›]
  · have he : want = 0 := le_antisymm ((hMean v hv).trans (le_of_not_gt ‹¬0 < total v›)) hw
    simp [he]

end EN.Rounding
end

/- EN.Rounding.IdealRetention -/
section
/- The exact accelerated marginal on an independent retention sample,
as in Step 2 of Section 5. -/

namespace EN.Rounding

open FiniteLaw
open scoped BigOperators

private theorem FiniteLaw.map_keep_option {M : Type*} [Fintype M]
    (p : FiniteLaw M) (α τ : ℝ) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (hτ₀ : 0 ≤ τ) (hτ₁ : τ ≤ 1) (h₀ : 0 ≤ τ * α) (h₁ : τ * α ≤ 1) :
    ((p.activate α hα₀ hα₁).pair (bernoulli τ hτ₀ hτ₁)).map
      (fun z => if z.2 = true then z.1 else none) =
      p.activate (τ * α) h₀ h₁ := by
  classical
  have hEq {q r : FiniteLaw (Option M)} (h : q.mass = r.mass) : q = r := by
    cases q
    cases r
    cases h
    rfl
  apply hEq
  funext a
  cases a with
  | none =>
    simp only [map, Finset.sum_filter, Fintype.sum_prod_type, Fintype.sum_option]
    simp [pair, bernoulli, activate, ← Finset.mul_sum, mul_assoc]
    ring_nf
    rw [Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum, p.total]
    ring
  | some a =>
    simp only [map, Finset.sum_filter, Fintype.sum_prod_type, Fintype.sum_option]
    simp [pair, bernoulli, activate, mul_assoc]
    ring

private theorem FiniteLaw.map_pair_fst {A B : Type*} [Fintype A] [Fintype B]
    (p : FiniteLaw A) (q : FiniteLaw B) :
    (p.pair q).map Prod.fst = p := by
  classical
  have hEq {q r : FiniteLaw A} (h : q.mass = r.mass) : q = r := by
    cases q
    cases r
    cases h
    rfl
  apply hEq
  funext a
  simp only [map, Finset.sum_filter, Fintype.sum_prod_type, pair]
  simp [← Finset.mul_sum, q.total]

variable {V : Type*} [Fintype V] [DecidableEq V] {X : SimpleGraph V} [DecidableRel X.Adj]
variable {M : Type*} [Fintype M] [Inhabited M] {L : ℕ}

namespace LocalRule

/-- Independent retention with probability τ cancels acceleration by
1/τ away from the tested vertex, which is forced to survive. -/
theorem ideal_retention_mean (R : LocalRule X M L)
    (Y : Finset V) {v : V} (hv : v ∈ Y)
    (τ : ℝ) (hτ : 0 < τ) (hτ' : τ ≤ 1) (hAccel : ∀ u, (1 / τ) * R.activation u ≤ 1) :
    let A := R.accelerate (1 / τ) (by positivity) hAccel
    let ν := FiniteLaw.independent (fun _ : V => bernoulli τ hτ.le hτ')
    ν.mean (fun b => A.rootTest Y (Y.filter fun u => b u) v) = R.outputProbability Y v / τ := by
  classical
  intro A ν
  let p (u : V) := (A.marks u).activate (A.activation u) (A.activation_nonneg u)
    (A.activation_le_one u)
  let q (_u : V) := bernoulli τ hτ.le hτ'
  let base (u : V) := (R.marks u).activate (R.activation u) (R.activation_nonneg u)
    (R.activation_le_one u)
  let gate (u : V) (z : Option M × Bool) : Option M :=
    if u = v ∨ z.2 = true then z.1 else none
  let r (u : V) := ((p u).pair (q u)).map (gate u)
  have hGate0 (u : V) (hu : u ≠ v) : r u = base u := by
    have he : gate u = fun z => if z.2 = true then z.1 else none := by
      funext z
      simp [gate, hu]
    have hAct : τ * A.activation u = R.activation u := by
      change τ * ((1 / τ) * R.activation u) = _
      field_simp
    unfold r base p
    rw [he]
    have h := FiniteLaw.map_keep_option (A.marks u) (A.activation u) τ (A.activation_nonneg u)
      (A.activation_le_one u) hτ.le hτ' (by rw [hAct]; exact R.activation_nonneg u)
      (by rw [hAct]; exact R.activation_le_one u)
    have hCongr (p : FiniteLaw M) {α β : ℝ} (ha : 0 ≤ α) (ha' : α ≤ 1)
        (hb : 0 ≤ β) (hb' : β ≤ 1) (he : α = β) :
        p.activate α ha ha' = p.activate β hb hb' := by
      cases he
      rfl
    exact h.trans (hCongr (R.marks u) _ _ _ _ hAct)
  have hGate1 (m : M) : (r v).mass (some m) = (1 / τ) * (base v).mass (some m) := by
    have he : gate v = Prod.fst := by funext z; simp [gate]
    unfold r
    rw [he, FiniteLaw.map_pair_fst]
    change ((1 / τ) * R.activation v) * (R.marks v).mass m =
      (1 / τ) * (R.activation v * (R.marks v).mass m)
    ring
  have hOut (m : V → Option M) (b : V → Bool) :
      v ∈ A.output (insert v ((Y.filter fun u => b u) ∩ Y)) m ↔
        v ∈ R.output Y (fun u => gate u (m u, b u)) := by
    let m' (u : V) := gate u (m u, b u)
    let S := active Y m'
    have hActive : active (insert v ((Y.filter fun u => b u) ∩ Y)) m = S := by
      ext u
      by_cases hu : u = v
      · subst u
        simp [S, active, m', gate, hv]
      · by_cases hb : b u = true <;> simp [S, active, m', gate, hu, hb]
    have hKeep (u : V) (hu : u ∈ S) : m' u = m u := by
      have hSome := (Finset.mem_filter.mp hu).2
      by_cases hb : u = v ∨ b u = true
      · exact ite_eq_left hb
      · simp [m', gate, hb] at hSome
    change (v ∈ R.out (active (insert v ((Y.filter fun u => b u) ∩ Y)) m) _) ↔
      v ∈ R.out S (fun u => (m' u).getD default)
    rw [hActive]
    by_cases h : v ∈ S
    · exact R.local_out S S _ _ v h h rfl (fun u hu => congrArg (fun a : Option M => a.getD default)
        (hKeep u (activeBall_subset_active S v L hu)).symm)
    · exact ⟨fun ho => (h (R.out_subset _ _ ho)).elim, fun ho => (h (R.out_subset _ _ ho)).elim⟩
  let f (a : V → Option M) := eventIndicator (v ∈ R.output Y a)
  have h0 (a : V → Option M) (ha : a v = none) : f a = 0 := by
    have hN : v ∉ R.output Y a := fun h => by
      have hA := (Finset.mem_filter.mp (R.out_subset _ _ h)).2
      simp [ha] at hA
    simp [f, eventIndicator, hN]
  rw [div_eq_mul_inv, mul_comm (R.outputProbability Y v), ← one_div]
  change ν.mean (fun b => (FiniteLaw.independent p).mean
      (fun m => eventIndicator (v ∈ A.output (insert v ((Y.filter fun u => b u) ∩ Y)) m))) = _
  simp_rw [hOut]
  change (FiniteLaw.independent q).mean (fun b => (FiniteLaw.independent p).mean
    (fun m => f (fun u => gate u (m u, b u)))) = _
  have hMap := FiniteLaw.independent_map (fun u => (p u).pair (q u)) gate
  have hMean := (congrArg (fun μ : FiniteLaw (V → Option M) => μ.mean f) hMap).symm
  rw [FiniteLaw.mean_map, FiniteLaw.mean_independent_pair] at hMean
  have hExpectation : (FiniteLaw.independent q).mean (fun b => (FiniteLaw.independent p).mean
      (fun m => f (fun u => gate u (m u, b u)))) = (FiniteLaw.independent r).mean f := by
    rw [hMean]
    simp only [mean, FiniteLaw.pair, Fintype.sum_prod_type, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro m _
    apply Finset.sum_congr rfl
    intro b _
    ring
  exact hExpectation.trans (mean_rescale_active base r v (1 / τ) f hGate0 hGate1 h0)

end LocalRule
end EN.Rounding
end

/- EN.Rounding.Survival -/
section
/- Small-set survival probabilities for a balanced block of colours,
as in Step 1 of Section 5. -/

namespace EN.Rounding

open scoped BigOperators
open FiniteLaw

variable {V : Type*} [Fintype V] [DecidableEq V] {X : SimpleGraph V} [DecidableRel X.Adj]
variable {M : Type*} [Fintype M] [Inhabited M] {L : ℕ}

/-- The probability that all vertices of a queried set remain uncoloured is
within an explicit error of independent retention. -/
theorem survival_scheduled (k m : ℕ) (R : Fin k → LocalRule X M L)
    (Y S : Finset V) (hS : S ⊆ Y) (a p d h : ℝ)
    (ha : 0 ≤ a) (hp : 0 ≤ p) (hpa : p ≤ a) (hh : 0 < h)
    (hb : h ≤ ((k * m : ℕ) : ℝ) * p ∧ ((k * m : ℕ) : ℝ) * p ≤ h + k * a)
    (hAct : ∀ i v, v ∈ Y → (R i).activation v ≤ a)
    (hMean : ∀ v ∈ Y, |(∑ i, (R i).outputProbability Y v) - (k : ℝ) * p| ≤ k * d) :
    let rules (c : Fin m × Fin k) := R c.2
    let U (a : (Fin m × Fin k) → V → Option M) :=
      uncoloured Y (fun c => (rules c).output Y (a c))
    |(colourTrial rules).chance (fun a => S ⊆ U a) - Real.exp (-h) ^ S.card| ≤
      (m : ℝ) * (((k : ℝ) ^ 2 + k) * ((S.card : ℝ) * a) ^ 2 + k * S.card * d) +
        S.card * k * a := by
  classical
  intro rules U
  let x (i : Fin k) := (R i).draw.chance (fun a => ¬Disjoint S ((R i).output Y a))
  let g (i : Fin k) := ∑ v ∈ S, (R i).outputProbability Y v
  have hHit (i : Fin k) : 0 ≤ x i ∧ x i ≤ 1 := by
    refine ⟨chance_nonneg _ _, ?_⟩
    exact ((R i).draw.chance_mono (B := fun _ => True) (fun _ _ => trivial)).trans_eq
      (by simp [chance_eq_mean_indicator, eventIndicator])
  have hMarg (i : Fin k) : x i ≤ g i ∧ g i - x i ≤ ((S.card : ℝ) * a) ^ 2 :=
    (R i).hit_probability_estimate Y S a ha (fun v hv => hAct i v (hS hv))
  have hBound (i : Fin k) : g i ≤ S.card * a := by
    simpa [nsmul_eq_mul] using Finset.sum_le_sum (s := S)
      (fun v hv => ((R i).outputProbability_le_activation Y v).trans (hAct i v (hS hv)))
  have hTotal : |(∑ i, g i) - (k : ℝ) * S.card * p| ≤ k * S.card * d := by
    unfold g
    rw [Finset.sum_comm, show (k : ℝ) * S.card * p = ∑ _v ∈ S, (k : ℝ) * p by
      simp only [Finset.sum_const, nsmul_eq_mul]; ring, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _v ∈ S, (k : ℝ) * d := Finset.sum_le_sum fun v hv => hMean v (hS hv)
      _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul]; ring
  have hNoHit (i : Fin k) : (R i).draw.chance (fun a => Disjoint S ((R i).output Y a)) = 1 - x i
    := by
    rw [(R i).draw.chance_congr (B := fun a => ¬¬Disjoint S ((R i).output Y a))
      (fun _ => by simp), chance_complement]
  have hFact : (colourTrial rules).chance (fun a => S ⊆ U a) = (∏ i, (1 - x i)) ^ m := by
    unfold U
    rw [subset_uncoloured_chance rules hS, Fintype.prod_prod_type]
    simp [rules, hNoHit]
  rw [hFact]
  exact repeated_block_survival k S.card m a p d h ha hp hpa hh hb x g hHit hMarg hBound hTotal

end EN.Rounding
end

/- EN.Rounding.DegreeTest -/
section
/- The residual-degree test in Steps 4 through 6 of Section 5. -/

namespace EN.Rounding

open scoped BigOperators
open FiniteLaw

variable {V Ω : Type*} [Fintype V] [DecidableEq V] [Fintype Ω]
variable (X : SimpleGraph V) [DecidableRel X.Adj]

/-- Section 5. The degree of v into the retained set, normalized by N. -/
noncomputable def degreeTest (N : ℝ) (v : V) (S : Finset V) : ℝ :=
  ((X.neighborFinset v ∩ S).card : ℝ) / N

/-- The degree-test weights are the indicators of membership in the
neighbourhood of the tested vertex. -/
noncomputable def degreeWeight (v u : V) : ℝ := if X.Adj v u then 1 else 0

omit [DecidableEq V] in
theorem degreeWeight_sum (v : V) : ∑ u, degreeWeight X v u = X.degree v := by
  classical
  have h : ((Finset.univ : Finset V).filter (X.Adj v)) = X.neighborFinset v := by
    ext u
    simp
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← h, Finset.card_filter, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro u _
  by_cases ha : X.Adj v u <;> simp [degreeWeight, ha]

theorem degreeTest_congr_ball (N : ℝ) (v : V) (L : ℕ) (hL : 1 ≤ L)
    {S T : Finset V} (h : S ∩ roundBall X v L = T ∩ roundBall X v L) :
    degreeTest X N v S = degreeTest X N v T := by
  have hI : X.neighborFinset v ∩ S = X.neighborFinset v ∩ T := by
    ext u
    by_cases hu : X.Adj v u
    · have hb := roundBall_mono X v hL (roundBall_neighbor X hu)
      have he := Finset.ext_iff.mp h u
      simp only [Finset.mem_inter, hb, and_true] at he
      simp [(X.mem_neighborFinset _ _).mpr hu, he]
    · simp [(X.mem_neighborFinset _ _).not.mpr hu]
  simp [degreeTest, hI]

/-- The degree-test variation is bounded by the weight of the changed
vertices, divided by N. -/
theorem degreeTest_weighted_lip (N : ℝ) (hN : 0 < N) (v : V) (S T : Finset V) :
    |degreeTest X N v S - degreeTest X N v T| ≤
      setWeight (degreeWeight X v) ((S \ T) ∪ (T \ S)) / N := by
  classical
  let A := X.neighborFinset v ∩ S
  let B := X.neighborFinset v ∩ T
  let C := (S \ T) ∪ (T \ S)
  have hW : setWeight (degreeWeight X v) C = ((X.neighborFinset v ∩ C).card : ℝ) := by
    have h : C.filter (X.Adj v) = X.neighborFinset v ∩ C := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_inter, X.mem_neighborFinset]
      tauto
    rw [← h, Finset.card_filter, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro u _
    by_cases hu : X.Adj v u <;> simp [degreeWeight, hu]
  have hSub {A S T : Finset V} :
      (A ∩ S) \ (A ∩ T) ⊆ A ∩ ((S \ T) ∪ (T \ S)) := by
    intro u
    simp only [Finset.mem_sdiff, Finset.mem_inter, Finset.mem_union]
    tauto
  have hA : ((A \ B).card : ℝ) ≤ (X.neighborFinset v ∩ C).card :=
    Nat.cast_le.mpr (Finset.card_le_card hSub)
  have hB : ((B \ A).card : ℝ) ≤ (X.neighborFinset v ∩ C).card := by
    apply Nat.cast_le.mpr
    apply Finset.card_le_card
    unfold C
    rw [Finset.union_comm (S \ T)]
    exact hSub
  have hCommon₁ := Finset.card_sdiff_add_card_eq_card (Finset.inter_subset_left : A ∩ B ⊆ A)
  rw [Finset.sdiff_inter_self_left] at hCommon₁
  have hCommon₂ := Finset.card_sdiff_add_card_eq_card (Finset.inter_subset_left : B ∩ A ⊆ B)
  rw [Finset.sdiff_inter_self_left, Finset.inter_comm] at hCommon₂
  have hA' : ((A \ B).card : ℝ) + (A ∩ B).card = A.card := by exact_mod_cast hCommon₁
  have hB' : ((B \ A).card : ℝ) + (A ∩ B).card = B.card := by exact_mod_cast hCommon₂
  have hAbs : |(A.card : ℝ) - B.card| ≤ setWeight (degreeWeight X v) C := by
    rw [hW]
    exact abs_le.mpr ⟨by linarith only [hA', hB', hB, Nat.cast_nonneg (α := ℝ) (A \ B).card],
      by linarith only [hA', hB', hA, Nat.cast_nonneg (α := ℝ) (B \ A).card]⟩
  change |((A.card : ℝ) / N) - (B.card : ℝ) / N| ≤ setWeight (degreeWeight X v) C / N
  rw [← sub_div, abs_div, abs_of_pos hN]
  exact div_le_div_of_nonneg_right hAbs hN.le

/-- A one-vertex survival bound gives the expected remaining degree. -/
theorem degreeTest_mean_le (μ : FiniteLaw Ω) (U : Ω → Finset V) (Y : Finset V)
    (hU : ∀ ω, U ω ⊆ Y) (N τ e : ℝ) (hN : 0 < N) (v : V)
    (h : ∀ u ∈ Y, μ.chance (fun ω => u ∈ U ω) ≤ τ + e) :
    μ.mean (fun ω => degreeTest X N v (U ω)) ≤
      ((X.neighborFinset v ∩ Y).card : ℝ) * (τ + e) / N := by
  classical
  let A := X.neighborFinset v ∩ Y
  have he (ω : Ω) : ((X.neighborFinset v ∩ U ω).card : ℝ) =
      ∑ u ∈ A, eventIndicator (u ∈ U ω) := by
    have hEq : A.filter (fun u => u ∈ U ω) = X.neighborFinset v ∩ U ω := by
      ext u
      simp only [A, Finset.mem_filter, Finset.mem_inter]
      exact ⟨fun ⟨⟨ha, _⟩, hb⟩ => ⟨ha, hb⟩, fun ⟨ha, hb⟩ => ⟨⟨ha, hU ω hb⟩, hb⟩⟩
    rw [← hEq, Finset.card_filter, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro u _
    by_cases hu : u ∈ U ω <;> simp [eventIndicator, hu]
  unfold degreeTest
  simp_rw [he, Finset.sum_div]
  rw [mean_sum_finset]
  calc
    _ ≤ ∑ _u ∈ A, (τ + e) / N := by
      apply Finset.sum_le_sum
      intro u hu
      simp_rw [div_eq_mul_inv, mul_comm (eventIndicator _) _, mean_smul, ← chance_eq_mean_indicator]
      rw [mul_comm (τ + e)]
      exact mul_le_mul_of_nonneg_left (h u (Finset.mem_inter.mp hu).2) (inv_nonneg.mpr hN.le)
    _ = _ := by simp [nsmul_eq_mul]; ring

end EN.Rounding
end

/- EN.Rounding.Reindex -/
section
/- Reindexing independent trials and their colour sets. -/

namespace EN.Rounding

open scoped BigOperators
open FiniteLaw

variable {I J Ω : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] [Fintype Ω]

/-- Transport expectations along a relabeling of independent coordinates. -/
theorem mean_reindex (e : I ≃ J) (q : J → FiniteLaw Ω) (f : (J → Ω) → ℝ) :
    (independent (q ∘ e)).mean (fun a => f (a ∘ e.symm)) = (independent q).mean f := by
  classical
  let E : (I → Ω) ≃ (J → Ω) :=
    ⟨fun a => a ∘ e.symm, fun a => a ∘ e, fun a => by funext i; simp, fun a => by funext i; simp⟩
  simp only [mean, independent, Function.comp_apply]
  rw [← E.symm.sum_comp (fun a : I → Ω => (∏ i, (q (e i)).mass (a i)) * f (a ∘ e.symm))]
  apply Finset.sum_congr rfl
  intro a _
  change (∏ i, (q (e i)).mass (a (e i))) * f ((a ∘ e) ∘ e.symm) =
    (∏ j, (q j).mass (a j)) * f a
  rw [e.prod_comp (fun j => (q j).mass (a j))]
  rw [show (a ∘ e) ∘ e.symm = a from funext fun j => by simp]

theorem chance_reindex (e : I ≃ J) (q : J → FiniteLaw Ω) (P : (J → Ω) → Prop) :
    (independent (q ∘ e)).chance (fun a => P (a ∘ e.symm)) = (independent q).chance P := by
  simp only [chance_eq_mean_indicator]
  exact mean_reindex e q (fun a => eventIndicator (P a))

variable {V : Type*} [DecidableEq V]

omit [DecidableEq I] [DecidableEq J] in
theorem uncoloured_reindex (e : I ≃ J) (Y : Finset V) (O : J → Finset V) :
    uncoloured Y (O ∘ e) = uncoloured Y O := by
  classical
  ext v
  simp [uncoloured, Equiv.exists_congr_left e]

/-- Section 5, Step 4 with an arbitrary finite colour palette. -/
theorem truncated_test_tail_indexed (q : J → FiniteLaw Ω) (O : J → Ω → Finset V)
    (Y : Finset V) (w : V → ℝ) (hw : ∀ v, 0 ≤ w v)
    (f : Finset V → ℝ) (C N cap β ε t : ℝ)
    (hN : 0 < N) (hc : 0 ≤ cap) (hC : 0 ≤ C) (ht : 0 ≤ t)
    (hf : ∀ S, 0 ≤ f S ∧ f S ≤ C)
    (hLip : ∀ S T, |f S - f T| ≤ setWeight w ((S \ T) ∪ (T \ S)) / N)
    (hTail : ∀ i, (q i).chance (fun a => cap < setWeight w (O i a)) ≤ β)
    (hSmall : C * ((Fintype.card J : ℝ) * β) ≤ ε / 2) :
    let μ := independent q
    let test (a : J → Ω) := f (uncoloured Y fun i => O i (a i))
    μ.chance (fun a => ε < |test a - μ.mean test|) ≤
      (Fintype.card J : ℝ) * β +
        2 * Real.exp (t ^ 2 * ((Fintype.card J : ℝ) * (2 * cap / N) ^ 2) / 2 - t * (ε / 2)) := by
  classical
  intro μ test
  let e := (Fintype.equivFin J).symm
  have h := truncated_test_tail (q ∘ e) (O ∘ e) Y w hw f C N cap β ε t
    hN hc hC ht hf hLip (fun i => hTail (e i)) hSmall
  have hTest (a : Fin (Fintype.card J) → Ω) :
      f (uncoloured Y fun i => (O ∘ e) i (a i)) = test (a ∘ e.symm) := by
    unfold test
    rw [← uncoloured_reindex e]
    simp [Function.comp_def]
  simp_rw [hTest] at h
  rw [mean_reindex e q test, chance_reindex e q (fun a => ε < |test a - μ.mean test|)] at h
  exact h

end EN.Rounding
end
end
