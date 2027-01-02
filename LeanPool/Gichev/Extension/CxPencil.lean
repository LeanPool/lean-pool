/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module

public import LeanPool.Gichev.Extension.CxReduction

/-!
# Cofinite parameter sets for complex pencils of forms
-/

@[expose] public section

noncomputable section
namespace Extremal.Cx
open MvPolynomial Finset Module Filter Topology
open ForgetDB.Harmonics.Signed.Gichev.Higher

variable {ι J : Type} {k : ι} {S : ℂ → Set (ι → ℂ)} {r n : ℕ} {p q : Poly ι}

/-- The coefficient of the parameter and the fixed term both have degree n.
The remaining term is divisible by the distinguished coordinate. -/
def Relation (S : ℂ → Set (ι → ℂ)) (k : ι) (n : ℕ) (p : Poly ι) : Prop :=
  ∃ a : Poly ι, a.IsHomogeneous n ∧ ∀ t : ℂ, ∃ b : Poly ι, b.IsHomogeneous (n - 1) ∧
    ∀ z ∈ S t, eval z a + t * eval z p = z k * eval z b

lemma Relation.add (hp : Relation S k n p) (hq : Relation S k n q) :
    Relation S k n (p + q) := by
  obtain ⟨a, ha, ha'⟩ := hp
  obtain ⟨c, hc, hc'⟩ := hq
  refine ⟨a + c, ha.add hc, fun t => ?_⟩
  obtain ⟨b, hb, hb'⟩ := ha' t
  obtain ⟨d, hd, hd'⟩ := hc' t
  refine ⟨b + d, hb.add hd, fun z hz => ?_⟩
  simp only [map_add]
  linear_combination hb' z hz + hd' z hz

lemma Relation.mul (hp : Relation S k n p) (hn : 0 < n) (hq : q.IsHomogeneous r) :
    Relation S k (r + n) (q * p) := by
  obtain ⟨a, ha, ha'⟩ := hp
  refine ⟨q * a, hq.mul ha, fun t => ?_⟩
  obtain ⟨b, hb, hb'⟩ := ha' t
  refine ⟨q * b, by rw [show r + n - 1 = r + (n - 1) by omega];exact hq.mul hb, fun z hz => ?_⟩
  simp only [map_mul]
  linear_combination eval z q * hb' z hz

lemma Relation.coord (S : ℂ → Set (ι → ℂ)) (k : ι) : Relation S k 1 (X k) := by
  refine ⟨0, isHomogeneous_zero _ _ _, fun t => ⟨C t, isHomogeneous_C _ _, fun z _ => ?_⟩⟩
  simp [mul_comm]

/-- At degree 1 + ∑ (dᵢ - 1), some variable occurs with exponent ≥ dᵢ. -/
theorem cofinite_powers [Fintype ι] (d : ι → ℕ) (hd : ∀ i, 0 < d i)
    (h : ∀ i, Relation S k (d i) (X i ^ d i)) :
    ∀ᶠ t in cofinite, Reduction k (S t) (∑ i, (d i - 1)) := by
  let m := (∑ i, (d i - 1)) + 1
  have aux (q : Poly ι) (hq : q.IsHomogeneous m) : Relation S k m q := by
    induction hq using IsWeightedHomogeneous.induction_on with
    | zero => exact ⟨0, isHomogeneous_zero _ _ _, fun _ =>
        ⟨0, isHomogeneous_zero _ _ _, by simp⟩⟩
    | add p q _ _ a b => exact a.add b
    | monomial w c hw =>
      have hw : w.degree = m := by rw [Finsupp.degree_eq_weight_one];exact hw
      obtain ⟨j, hj⟩ : ∃ j, d j ≤ w j := by
        by_contra! h'
        have hh : ∑ i, w i ≤ ∑ i, (d i - 1) :=
          Finset.sum_le_sum fun i _ => Nat.le_sub_one_of_lt (h' i)
        rw [←Finsupp.degree_eq_sum, hw] at hh
        exact (Nat.not_succ_le_self _) hh
      obtain ⟨u, hu⟩ := exists_add_of_le (Finsupp.single_le_iff.mpr hj)
      rw [add_comm] at hu
      rw [hu, map_add, Finsupp.degree_single] at hw
      rw [hu, monomial_add_single, ←hw]
      exact (h j).mul (hd j) (isHomogeneous_monomial _ rfl)
  apply cofinite_reduction
  intro q
  obtain ⟨a, ha, ha'⟩ := aux q.val q.property
  refine ⟨⟨a, ha⟩, fun t => ?_⟩
  obtain ⟨b, hb, hb'⟩ := ha' t
  exact ⟨⟨b, hb⟩, fun z hz => by simp only [atPoint_eq];exact hb' z hz⟩

/-- Common complex zeros of the pencil with members `p j + t • q j`. -/
def pencil (p q : J → Poly ι) (t : ℂ) : Set (ι → ℂ) :=
  {z | ∀ j, eval z (p j) + t * eval z (q j) = 0}

/-- On the distinguished coordinate hyperplane, each form reduces to a pure power. -/
def Diagonal (e : Option J ≃ ι) (d : J → ℕ) (q : J → Poly ι) : Prop :=
  ∀ j, ∃ b : Poly ι, b.IsHomogeneous (d j - 1) ∧
    q j = X (e (some j)) ^ d j + X (e none) * b

theorem cofinite_pencil [Fintype ι] {e : Option J ≃ ι} {d : J → ℕ} {p q : J → Poly ι}
    (hd : ∀ j, 0 < d j) (hp : ∀ j, (p j).IsHomogeneous (d j)) (hq : Diagonal e d q) :
    ∀ᶠ t in cofinite, (normal (e none) '' (pencil p q t \ {0})).Finite ∧
      (∀ z ∈ pencil p q t, z ≠ 0 → z (e none) ≠ 0) ∧
      {z ∈ pencil p q t | ∑ i, (z i) ^ 2 = 1}.Finite := by
  let D : ι → ℕ := fun i => (e.symm i).elim 1 d
  have hD (i) : 0 < D i := by
    obtain ⟨j, rfl⟩ := e.surjective i
    cases j <;> simp [D, hd]
  have h (i) : Relation (pencil p q) (e none) (D i) (X i ^ D i) := by
    obtain ⟨j, rfl⟩ := e.surjective i
    cases j with
    | none => simpa [D] using Relation.coord (pencil p q) (e none)
    | some j =>
      simp only [D, Equiv.symm_apply_apply, Option.elim_some]
      obtain ⟨b, hb, hb'⟩ := hq j
      refine ⟨p j, hp j, fun t => ⟨C (-t) * b, hb.C_mul _, fun z hz => ?_⟩⟩
      have hh := hz j
      rw [hb', map_add, map_mul, eval_X] at hh
      rw [map_mul, eval_C]
      linear_combination hh
  filter_upwards [cofinite_powers D hD h] with t ht
  exact ⟨ht.projective, fun _ hz => ht.nonzero hz, ht.quadric⟩

end Extremal.Cx
end
