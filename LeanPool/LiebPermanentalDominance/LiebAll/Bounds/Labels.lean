/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Bounds.Endpoint

/-! # Distinct labels for endpoints and internal path vertices -/

public section

namespace Lieb.Phase
open Finset

variable {ι α β : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] [Fintype β]

/-- The multiplicity of a vertex in a labeling. -/
@[expose] def visits (u : α → ι) (i : ι) := #{x | u x = i}

omit [Fintype ι] in
theorem visits_sum (u : α → ι) (v : β → ι) (i : ι) :
    visits (Sum.elim u v) i = visits u i + visits v i := by
  simp only [visits, card_eq_sum_ones, sum_filter, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
  rfl

omit [Fintype ι] in
theorem injective_iff_visits (u : α → ι) :
    Function.Injective u ↔ ∀ i, visits u i ≤ 1 := by
  simp only [visits, card_le_one, mem_filter, mem_univ, true_and]
  constructor
  · exact fun h _ _ hx _ hy => h (hx.trans hy.symm)
  · exact fun h x y he => h (u y) x he y rfl

theorem prod_visits (u : α → ι) (g : ι → ℂ) :
    ∏ x, g (u x) = ∏ i, g i ^ visits u i := by
  simpa only [visits, prod_const] using (prod_fiberwise' univ u g).symm

variable {N b : ℕ} {ζ : ℂ}
/-- The two endpoint slots per path and the prescribed interior slots of each path. -/
abbrev Slots (k : Fin b → ℕ) := (Fin b ⊕ Fin b) ⊕ (Σ l : Fin b, Fin (k l))

/-- Assembles the two endpoint labelings and the interior labels in a common slot type. -/
@[expose] def labels {k : Fin b → ℕ} (p q : Fin b → ι) (u : ∀ l, Fin (k l) → ι) :
    Slots k → ι := Sum.elim (Sum.elim p q) (fun s => u s.1 s.2)

/-- The phase factors contributed by the endpoints and interior vertices of all paths. -/
@[expose] noncomputable def factors {k : Fin b → ℕ} (y : ι → ℝ) (z : ι → ℂ)
    (p q : Fin b → ι) (u : ∀ l, Fin (k l) → ι) :=
  (∏ l, endpoint (y (p l)) (z (p l))) * (∏ l, endpoint (y (q l)) (z (q l))) *
    ∏ l, ∏ t, (2 * (y (u l t) : ℂ) * z (u l t))

theorem filter_slots (hζ : IsPrimitiveRoot ζ N) (hodd : Odd N)
    (y : ι → ℝ) (hy : ∀ i, 0 < y i) {k : Fin b → ℕ} (hk : (∑ l, k l) + 2 < N)
    {p q : Fin b → ι} (hp : Function.Injective p) (hq : Function.Injective q)
    (u : ∀ l, Fin (k l) → ι) [Decidable (Function.Injective (labels p q u))] :
    (∑ f : ι → Fin N, weight N y (grid ζ f) * factors y (grid ζ f) p q u) =
    if Function.Injective (labels p q u) then 1 else 0 := by
  let r := Sum.elim p q
  let s := fun x : Σ l : Fin b, Fin (k l) => u x.1 x.2
  have hr (i : ι) : visits r i ≤ 2 := by
    rw [show r = Sum.elim p q from rfl, visits_sum]
    exact Nat.add_le_add ((injective_iff_visits p).mp hp i) ((injective_iff_visits q).mp hq i)
  have hs (i : ι) : visits s i + 2 < N := by
    have h : visits s i ≤ ∑ l, k l := by
      refine (card_filter_le _ _).trans ?_
      simp [Fintype.card_sigma]
    omega
  refine Eq.trans ?_ ((filter_all hζ hodd y hy (visits r) (visits s) hr hs).trans ?_)
  · refine sum_congr rfl fun f _ => ?_
    rw [prod_mul_distrib, prod_mul_distrib,
      ← prod_visits r (fun i => endpoint (y i) (ζ ^ (f i).val)),
      ← prod_visits s (fun i => 2 * (y i : ℂ) * ζ ^ (f i).val),
      Fintype.prod_sum_type, Fintype.prod_sigma, mul_assoc]
    rfl
  · simp only [labels, injective_iff_visits, visits_sum, r, s]

end Lieb.Phase
