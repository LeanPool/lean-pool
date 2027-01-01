/-
Copyright (c) 2026 Rodrigo Nogueira. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rodrigo Nogueira
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.InformationTheory.KullbackLeibler.KLFun
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Entropy and equivocation of finite chance variables

The facts of "A Mathematical Theory of Communication" that the 1949 paper uses. A chance variable
is a function `X : Ω → α` on a probability space `μ : PMF Ω`, with finitely many values.

* `prob μ X x` is `P(X = x)`.
* `entropy μ X` is `H(X) = -∑ P(x) log P(x)` (p. 682).
* `equivocation μ X Y` is `H_Y(X) = -∑ P(x, y) log P_y(x)`, the equivocation of `X` when `Y` is
  known (p. 685).

Everything follows from Gibbs' inequality, `sum_mul_log_div_nonneg`.
-/

@[expose] public section

open Finset Real

namespace Shannon1949

variable {Ω α β γ : Type*}

/-- **Gibbs' inequality.** -/
theorem sum_mul_log_div_nonneg {ι : Type*} [Fintype ι] {f g : ι → ℝ} (hf : ∀ i, 0 ≤ f i)
    (hg : ∀ i, 0 ≤ g i) (hfg : ∀ i, g i = 0 → f i = 0) (hs : ∑ i, g i ≤ ∑ i, f i) :
    0 ≤ ∑ i, f i * log (f i / g i) ∧ (∑ i, f i * log (f i / g i) = 0 → f = g) := by
  have key : ∀ i, g i * InformationTheory.klFun (f i / g i) =
      f i * log (f i / g i) + g i - f i := by
    intro i
    rcases eq_or_ne (g i) 0 with h | h
    · simp [h, hfg i h]
    · unfold InformationTheory.klFun
      field_simp
  have pos : ∀ i, 0 ≤ g i * InformationTheory.klFun (f i / g i) := fun i =>
    mul_nonneg (hg i) (InformationTheory.klFun_nonneg (div_nonneg (hf i) (hg i)))
  have sum : ∑ i, g i * InformationTheory.klFun (f i / g i) =
      ∑ i, f i * log (f i / g i) + ∑ i, g i - ∑ i, f i := by
    rw [← sum_add_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => key i
  have hpos := sum_nonneg fun i (_ : i ∈ univ) => pos i
  refine ⟨by linarith, fun h0 => funext fun i => ?_⟩
  have hz : ∑ i, g i * InformationTheory.klFun (f i / g i) = 0 := by linarith
  have := (sum_eq_zero_iff_of_nonneg fun i _ => pos i).1 hz i (mem_univ i)
  rcases mul_eq_zero.1 this with h | h
  · rw [h, hfg i h]
  · rw [InformationTheory.klFun_eq_zero_iff (div_nonneg (hf i) (hg i))] at h
    exact eq_of_div_eq_one h

/-- `P(X = x)`. -/
noncomputable def prob (μ : PMF Ω) (X : Ω → α) (x : α) : ℝ := (μ.map X x).toReal

variable (μ : PMF Ω)

theorem prob_nonneg (X : Ω → α) (x : α) : 0 ≤ prob μ X x := ENNReal.toReal_nonneg

theorem sum_prob [Fintype α] (X : Ω → α) : ∑ x, prob μ X x = 1 := by
  unfold prob
  rw [← ENNReal.toReal_sum fun a _ => PMF.apply_ne_top _ a, ← tsum_fintype (L := .unconditional _),
    PMF.tsum_coe, ENNReal.toReal_one]

theorem prob_le_one (X : Ω → α) (x : α) : prob μ X x ≤ 1 :=
  ENNReal.toReal_le_of_le_ofReal zero_le_one (ENNReal.ofReal_one ▸ PMF.coe_le_one _ x)

theorem prob_congr {X : Ω → α} {Y : Ω → β} {x : α} {y : β}
    (h : ∀ ω ∈ μ.support, X ω = x ↔ Y ω = y) : prob μ X x = prob μ Y y := by
  classical
  unfold prob
  rw [PMF.map_apply, PMF.map_apply]
  congr 1
  refine tsum_congr fun ω => ?_
  by_cases hω : ω ∈ μ.support
  · simp only [eq_comm (a := x), eq_comm (a := y), h ω hω]
  · simp [(PMF.apply_eq_zero_iff μ ω).2 hω]

/-- The law of a function of `X`. -/
theorem prob_comp [Fintype α] [DecidableEq β] (X : Ω → α) (f : α → β) (b : β) :
    prob μ (fun ω => f (X ω)) b = ∑ a with f a = b, prob μ X a := by
  unfold prob
  rw [← ENNReal.toReal_sum fun a _ => PMF.apply_ne_top _ a]
  congr 1
  rw [show (fun ω => f (X ω)) = f ∘ X from rfl, ← PMF.map_comp, PMF.map_apply,
    tsum_fintype, sum_filter]
  exact sum_congr rfl fun a _ => by simp [eq_comm]

theorem sum_prob_right [Finite α] [Fintype β] (X : Ω → α) (Y : Ω → β) (x : α) :
    ∑ y, prob μ (fun ω => (X ω, Y ω)) (x, y) = prob μ X x := by
  classical
  have := Fintype.ofFinite α
  rw [show prob μ X x = prob μ (fun ω => Prod.fst (X ω, Y ω)) x from rfl,
    prob_comp μ (fun ω => (X ω, Y ω)) Prod.fst, sum_filter, Fintype.sum_prod_type,
    sum_eq_single x] <;> simp +contextual

theorem prob_swap (X : Ω → α) (Y : Ω → β) (x : α) (y : β) :
    prob μ (fun ω => (X ω, Y ω)) (x, y) = prob μ (fun ω => (Y ω, X ω)) (y, x) := by
  unfold prob
  rw [show (fun ω => (Y ω, X ω)) = Prod.swap ∘ fun ω => (X ω, Y ω) from rfl, ← PMF.map_comp]
  congr 1
  symm
  rw [PMF.map_apply Prod.swap, tsum_eq_single (x, y)]
  · simp
  · rintro ⟨a, b⟩ h
    simp only [Prod.swap_prod_mk, Prod.mk.injEq, ite_eq_right_iff]
    rintro ⟨rfl, rfl⟩
    exact absurd rfl h

theorem sum_prob_left [Fintype α] [Finite β] (X : Ω → α) (Y : Ω → β) (y : β) :
    ∑ x, prob μ (fun ω => (X ω, Y ω)) (x, y) = prob μ Y y := by
  simp_rw [prob_swap μ X Y]
  exact sum_prob_right μ Y X y

theorem prob_pair_le_right [Finite α] [Finite β] (X : Ω → α) (Y : Ω → β) (x : α) (y : β) :
    prob μ (fun ω => (X ω, Y ω)) (x, y) ≤ prob μ Y y := by
  have := Fintype.ofFinite α
  rw [← sum_prob_left μ X Y y]
  exact single_le_sum (f := fun x => prob μ (fun ω => (X ω, Y ω)) (x, y))
    (fun _ _ => prob_nonneg ..) (mem_univ x)

/-- The entropy `H(X)`. -/
noncomputable def entropy [Fintype α] (X : Ω → α) : ℝ := -∑ x, prob μ X x * log (prob μ X x)

/-- The conditional probability `P_y(x)` of `X = x` when `Y = y` is known. -/
noncomputable def post (X : Ω → α) (Y : Ω → β) (y : β) (x : α) : ℝ :=
  prob μ (fun ω => (X ω, Y ω)) (x, y) / prob μ Y y

/-- The equivocation `H_Y(X)`: the mean uncertainty left in `X` when `Y` is known. -/
noncomputable def equivocation [Fintype α] [Fintype β] (X : Ω → α) (Y : Ω → β) : ℝ :=
  -∑ p : α × β, prob μ (fun ω => (X ω, Y ω)) p * log (post μ X Y p.2 p.1)

variable [Fintype α] [Fintype β] [Fintype γ]

/-- `H(X, Y) = H(Y) + H_Y(X)`. -/
theorem entropy_pair (X : Ω → α) (Y : Ω → β) :
    entropy μ (fun ω => (X ω, Y ω)) = entropy μ Y + equivocation μ X Y := by
  unfold entropy equivocation post
  have : ∑ y, prob μ Y y * log (prob μ Y y) =
      ∑ p : α × β, prob μ (fun ω => (X ω, Y ω)) p * log (prob μ Y p.2) := by
    rw [Fintype.sum_prod_type_right]
    exact sum_congr rfl fun y _ => by dsimp only; rw [← sum_mul, sum_prob_left]
  rw [this, ← neg_add, ← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun p _ => ?_
  rcases eq_or_ne (prob μ (fun ω => (X ω, Y ω)) p) 0 with h | h
  · simp [h]
  · have hY : prob μ Y p.2 ≠ 0 := fun h0 =>
      h (le_antisymm (h0 ▸ prob_pair_le_right μ X Y p.1 p.2) (prob_nonneg ..))
    rw [log_div h hY]
    ring

/-- An injective function of `X` has the entropy of `X`. -/
theorem entropy_comp_of_injective (X : Ω → α) {f : α → β} (hf : f.Injective) :
    entropy μ (fun ω => f (X ω)) = entropy μ X := by
  classical
  unfold entropy
  congr 1
  symm
  refine sum_of_injOn f hf.injOn (by simp) (fun b _ hb => ?_) fun a _ => ?_
  · rw [prob_comp μ X f, sum_eq_zero, zero_mul]
    intro a ha
    exact absurd ⟨a, by simp, (mem_filter.1 ha).2⟩ hb
  · rw [prob_comp μ X f, show ({a' | f a' = f a} : Finset α) = {a} by ext; simp [hf.eq_iff],
      sum_singleton]

theorem entropy_swap (X : Ω → α) (Y : Ω → β) :
    entropy μ (fun ω => (X ω, Y ω)) = entropy μ (fun ω => (Y ω, X ω)) :=
  (entropy_comp_of_injective μ (fun ω => (X ω, Y ω)) Prod.swap_injective).symm

theorem equivocation_nonneg (X : Ω → α) (Y : Ω → β) : 0 ≤ equivocation μ X Y := by
  unfold equivocation
  rw [← sum_neg_distrib]
  refine sum_nonneg fun p _ => ?_
  rw [← mul_neg]
  refine mul_nonneg (prob_nonneg ..) (neg_nonneg.2 (log_nonpos ?_ ?_))
  · exact div_nonneg (prob_nonneg ..) (prob_nonneg ..)
  · exact div_le_one_of_le₀ (prob_pair_le_right ..) (prob_nonneg ..)

/-- `H_{Y,Z}(X) ≤ H_Z(X)`: knowing more does not increase the equivocation. -/
theorem equivocation_pair_le (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) :
    equivocation μ X (fun ω => (Y ω, Z ω)) ≤ equivocation μ X Z := by
  set P : α × β × γ → ℝ := prob μ fun ω => (X ω, Y ω, Z ω) with hP
  set XZ := prob μ fun ω => (X ω, Z ω)
  set YZ := prob μ fun ω => (Y ω, Z ω)
  have hXZ : ∀ x z, ∑ y, P (x, y, z) = XZ (x, z) := fun x z => by
    change _ = prob μ (fun ω => (X ω, Z ω)) (x, z)
    rw [← sum_prob_left μ Y (fun ω => (X ω, Z ω)) (x, z)]
    refine sum_congr rfl fun y _ => ?_
    classical
    rw [hP, show (fun ω => (Y ω, X ω, Z ω)) =
      fun ω => (fun p : α × β × γ => (p.2.1, p.1, p.2.2)) (X ω, Y ω, Z ω) from rfl,
      prob_comp μ (fun ω => (X ω, Y ω, Z ω)) fun p : α × β × γ => (p.2.1, p.1, p.2.2),
      show ({a : α × β × γ | (a.2.1, a.1, a.2.2) = (y, x, z)} : Finset _) = {(x, y, z)} by
        ext ⟨a, b, c⟩; simp; tauto, sum_singleton]
  have hYZ : ∀ y z, ∑ x, P (x, y, z) = YZ (y, z) := fun y z =>
    sum_prob_left μ X (fun ω => (Y ω, Z ω)) (y, z)
  have hle1 : ∀ x y z, P (x, y, z) ≤ XZ (x, z) := fun x y z => hXZ x z ▸
    single_le_sum (f := fun y => P (x, y, z)) (fun _ _ => prob_nonneg ..) (mem_univ y)
  have hle2 : ∀ x y z, P (x, y, z) ≤ YZ (y, z) := fun x y z =>
    prob_pair_le_right μ X (fun ω => (Y ω, Z ω)) x (y, z)
  have hle3 : ∀ y z, YZ (y, z) ≤ prob μ Z z := fun y z => prob_pair_le_right μ Y Z y z
  let g : α × β × γ → ℝ := fun p => XZ (p.1, p.2.2) * YZ p.2 / prob μ Z p.2.2
  have hg0 : ∀ p, g p = 0 → P p = 0 := by
    rintro ⟨x, y, z⟩ h
    refine le_antisymm ?_ (prob_nonneg ..)
    rcases div_eq_zero_iff.1 h with h | h
    · rcases mul_eq_zero.1 h with h | h
      · exact h ▸ hle1 x y z
      · exact h ▸ hle2 x y z
    · exact h ▸ (hle2 x y z).trans (hle3 y z)
  have hgs : ∑ p, g p ≤ ∑ p, P p := by
    rw [hP, sum_prob, Fintype.sum_prod_type_right, Fintype.sum_prod_type_right]
    calc ∑ z, ∑ y, ∑ x, g (x, y, z) = ∑ z, prob μ Z z := by
          refine sum_congr rfl fun z _ => ?_
          simp only [g]
          simp_rw [← sum_div, ← sum_mul]
          rw [sum_prob_left μ X Z z, ← mul_sum, sum_prob_left μ Y Z z, mul_self_div_self]
      _ = 1 := sum_prob μ Z
      _ ≤ 1 := le_rfl
  have gibbs := (sum_mul_log_div_nonneg (fun p => prob_nonneg μ _ p)
    (fun p => div_nonneg (mul_nonneg (prob_nonneg ..) (prob_nonneg ..)) (prob_nonneg ..))
    hg0 hgs).1
  have e1 : equivocation μ X Z = -∑ p : α × β × γ, P p * log (post μ X Z p.2.2 p.1) := by
    unfold equivocation
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    congr 1
    refine sum_congr rfl fun x _ => ?_
    rw [Fintype.sum_prod_type_right]
    refine sum_congr rfl fun z _ => ?_
    dsimp only
    rw [← sum_mul, hXZ]
  rw [e1]
  unfold equivocation
  rw [neg_le_neg_iff, ← sub_nonneg, ← sum_sub_distrib]
  refine gibbs.trans_eq (sum_congr rfl ?_)
  rintro ⟨x, y, z⟩ -
  rcases eq_or_ne (P (x, y, z)) 0 with h | h
  · simp [P] at h; simp [P, h]
  · have h0 : 0 < P (x, y, z) := lt_of_le_of_ne (prob_nonneg ..) h.symm
    have h1 := h0.trans_le (hle1 x y z)
    have h2 := h0.trans_le (hle2 x y z)
    have h3 := h2.trans_le (hle3 y z)
    change P (x, y, z) * log (P (x, y, z) / (XZ (x, z) * YZ (y, z) / prob μ Z z)) =
      P (x, y, z) * log (P (x, y, z) / YZ (y, z)) -
      P (x, y, z) * log (XZ (x, z) / prob μ Z z)
    rw [← mul_sub, ← log_div (by positivity) (by positivity)]
    congr 2
    field_simp

theorem equivocation_const (X : Ω → α) : equivocation μ X (fun _ => ()) = entropy μ X := by
  have h := entropy_pair μ X (fun _ => ())
  have h1 : entropy μ (fun ω => (X ω, ())) = entropy μ X :=
    entropy_comp_of_injective μ X (f := fun x => (x, ())) fun _ _ h => (Prod.mk.inj h).1
  have h2 : entropy μ (fun _ : Ω => ()) = 0 := by
    have : prob μ (fun _ : Ω => ()) () = 1 := by simpa using sum_prob μ (fun _ : Ω => ())
    simp [entropy, this]
  linarith

/-- `H_Y(X) = H_{f(Y)}(X)` when `f` is injective. -/
theorem equivocation_comp_right (X : Ω → α) (Y : Ω → β) {f : β → γ} (hf : f.Injective) :
    equivocation μ X (fun ω => f (Y ω)) = equivocation μ X Y := by
  have h1 := entropy_pair μ X Y
  have h2 := entropy_pair μ X (fun ω => f (Y ω))
  have h3 := entropy_comp_of_injective μ (fun ω => (X ω, Y ω)) (f := Prod.map id f)
    (Function.injective_id.prodMap hf)
  have h4 := entropy_comp_of_injective μ Y hf
  simp only [Prod.map_apply, id] at h3
  linarith

/-- `H_Y(X) ≤ H(X)`. -/
theorem equivocation_le_entropy (X : Ω → α) (Y : Ω → β) : equivocation μ X Y ≤ entropy μ X := by
  rw [← equivocation_const μ X, ← equivocation_comp_right μ X Y (f := fun y => (y, ()))
    fun _ _ h => (Prod.mk.inj h).1]
  exact equivocation_pair_le μ X Y _

/-- Forgetting part of what is known does not decrease the equivocation. -/
theorem equivocation_le_comp_right (X : Ω → α) (Y : Ω → β) (f : β → γ) :
    equivocation μ X Y ≤ equivocation μ X (fun ω => f (Y ω)) := by
  rw [← equivocation_comp_right μ X Y (f := fun y => (y, f y)) fun _ _ h => (Prod.mk.inj h).1]
  exact equivocation_pair_le μ X Y _

/-- `H_Z(X, Y) = H_Z(Y) + H_{Y,Z}(X)`. -/
theorem equivocation_pair (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) :
    equivocation μ (fun ω => (X ω, Y ω)) Z =
      equivocation μ Y Z + equivocation μ X (fun ω => (Y ω, Z ω)) := by
  have h1 := entropy_pair μ (fun ω => (X ω, Y ω)) Z
  have h2 := entropy_pair μ Y Z
  have h3 := entropy_pair μ X (fun ω => (Y ω, Z ω))
  have h4 := entropy_comp_of_injective μ (fun ω => ((X ω, Y ω), Z ω))
    (Equiv.prodAssoc α β γ).injective
  simp only [Equiv.prodAssoc_apply] at h4
  linarith

/-- An injective function of `X` has the equivocation of `X`. -/
theorem equivocation_comp_left (X : Ω → α) (Y : Ω → β) {f : α → γ} (hf : f.Injective) :
    equivocation μ (fun ω => f (X ω)) Y = equivocation μ X Y := by
  have h1 := entropy_pair μ X Y
  have h2 := entropy_pair μ (fun ω => f (X ω)) Y
  have h3 := entropy_comp_of_injective μ (fun ω => (X ω, Y ω)) (f := Prod.map f id)
    (hf.prodMap Function.injective_id)
  simp only [Prod.map_apply, id] at h3
  linarith

theorem equivocation_comp_self (X : Ω → α) (f : α → β) :
    equivocation μ (fun ω => f (X ω)) X = 0 := by
  have h1 := entropy_pair μ (fun ω => f (X ω)) X
  have h2 := entropy_comp_of_injective μ X (f := fun x => (f x, x)) fun _ _ h => (Prod.mk.inj h).2
  linarith

/-- If `Y` and `Z` determine `X` then `H_Z(X) ≤ H_Z(Y)`. -/
theorem equivocation_le_of_determined (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) (f : β × γ → α)
    (h : ∀ ω, X ω = f (Y ω, Z ω)) : equivocation μ X Z ≤ equivocation μ Y Z := by
  have h0 : equivocation μ X (fun ω => (Y ω, Z ω)) = 0 := by
    rw [show X = fun ω => f (Y ω, Z ω) from funext h]
    exact equivocation_comp_self μ (fun ω => (Y ω, Z ω)) f
  have h1 := equivocation_pair μ X Y Z
  have h2 := equivocation_pair μ Y X Z
  have h3 := equivocation_nonneg μ Y (fun ω => (X ω, Z ω))
  have h4 : equivocation μ (fun ω => (X ω, Y ω)) Z = equivocation μ (fun ω => (Y ω, X ω)) Z := by
    have h5 := entropy_pair μ (fun ω => (X ω, Y ω)) Z
    have h6 := entropy_pair μ (fun ω => (Y ω, X ω)) Z
    have h7 := entropy_comp_of_injective μ (fun ω => ((X ω, Y ω), Z ω))
      (f := Prod.map Prod.swap id) (Prod.swap_injective.prodMap Function.injective_id)
    simp only [Prod.map_apply, id, Prod.swap_prod_mk] at h7
    linarith
  linarith

/-- `H(X) ≤ log n` when `X` has `n` possible values. -/
theorem entropy_le_log_card (X : Ω → α) : entropy μ X ≤ log (Fintype.card α) := by
  have hne : Nonempty α := ⟨X μ.support_nonempty.some⟩
  have hc : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  have := (sum_mul_log_div_nonneg (f := prob μ X) (g := fun _ => (Fintype.card α : ℝ)⁻¹)
    (prob_nonneg μ X) (fun _ => by positivity) (fun _ h => absurd h (by positivity))
    (by rw [sum_prob]; simp [hc.ne'])).1
  have e : ∑ x, prob μ X x * log (prob μ X x / (Fintype.card α : ℝ)⁻¹) =
      ∑ x, prob μ X x * log (prob μ X x) + log (Fintype.card α) := by
    rw [← one_mul (log (Fintype.card α : ℝ)), ← sum_prob μ X, sum_mul, ← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    rcases eq_or_ne (prob μ X x) 0 with h | h
    · simp [h]
    · rw [div_inv_eq_mul, log_mul h hc.ne', mul_add]
  unfold entropy
  linarith

/-- `H(X, Y) = H(X) + H(Y)` for independent `X` and `Y`, and only then. -/
theorem equivocation_eq_entropy_iff (X : Ω → α) (Y : Ω → β) :
    equivocation μ X Y = entropy μ X ↔
      ∀ x y, prob μ (fun ω => (X ω, Y ω)) (x, y) = prob μ X x * prob μ Y y := by
  have hX : ∀ x y, prob μ (fun ω => (X ω, Y ω)) (x, y) ≤ prob μ X x := fun x y =>
    prob_swap μ X Y x y ▸ prob_pair_le_right μ Y X y x
  have hY := prob_pair_le_right μ X Y
  have gibbs := sum_mul_log_div_nonneg (f := prob μ fun ω => (X ω, Y ω))
    (g := fun p => prob μ X p.1 * prob μ Y p.2) (prob_nonneg μ _)
    (fun p => mul_nonneg (prob_nonneg ..) (prob_nonneg ..))
    (fun p h => le_antisymm (by
      rcases mul_eq_zero.1 h with h | h
      · exact h ▸ hX p.1 p.2
      · exact h ▸ hY p.1 p.2) (prob_nonneg ..))
    (by rw [sum_prob, Fintype.sum_prod_type]
        simp_rw [← mul_sum, sum_prob, mul_one]
        exact (sum_prob μ X).le)
  have e : entropy μ X - equivocation μ X Y = ∑ p : α × β, prob μ (fun ω => (X ω, Y ω)) p *
      log (prob μ (fun ω => (X ω, Y ω)) p / (prob μ X p.1 * prob μ Y p.2)) := by
    have : ∑ x, prob μ X x * log (prob μ X x) =
        ∑ p : α × β, prob μ (fun ω => (X ω, Y ω)) p * log (prob μ X p.1) := by
      rw [Fintype.sum_prod_type]
      exact sum_congr rfl fun x _ => by dsimp only; rw [← sum_mul, sum_prob_right]
    unfold entropy equivocation post
    rw [this, neg_sub_neg, ← sum_sub_distrib]
    refine sum_congr rfl fun p _ => ?_
    rcases eq_or_ne (prob μ (fun ω => (X ω, Y ω)) p) 0 with h | h
    · simp [h]
    · have h0 : 0 < prob μ (fun ω => (X ω, Y ω)) p := lt_of_le_of_ne (prob_nonneg ..) h.symm
      have h1 := h0.trans_le (hX p.1 p.2)
      have h2 := h0.trans_le (hY p.1 p.2)
      rw [← mul_sub, ← log_div (by positivity) (by positivity)]
      congr 2
      field_simp
  constructor
  · intro h x y
    exact congrFun (gibbs.2 (by linarith)) (x, y)
  · intro h
    have : ∑ p : α × β, prob μ (fun ω => (X ω, Y ω)) p *
        log (prob μ (fun ω => (X ω, Y ω)) p / (prob μ X p.1 * prob μ Y p.2)) = 0 := by
      refine sum_eq_zero fun p _ => ?_
      rw [h p.1 p.2]
      rcases eq_or_ne (prob μ X p.1 * prob μ Y p.2) 0 with h | h
      · simp [h]
      · simp [div_self h]
    linarith

/-! ### Changing the probability space -/

omit [Fintype α] in
theorem prob_map {Ω' : Type*} (f : Ω → Ω') (X : Ω' → α) :
    prob (μ.map f) X = prob μ (fun ω => X (f ω)) := by
  funext x
  rw [prob, PMF.map_comp]
  rfl

theorem entropy_map {Ω' : Type*} (f : Ω → Ω') (X : Ω' → α) :
    entropy (μ.map f) X = entropy μ (fun ω => X (f ω)) := by
  rw [entropy, prob_map, entropy]

theorem equivocation_map {Ω' : Type*} (f : Ω → Ω') (X : Ω' → α) (Y : Ω' → β) :
    equivocation (μ.map f) X Y = equivocation μ (fun ω => X (f ω)) (fun ω => Y (f ω)) := by
  simp only [equivocation, post, prob_map]

/-- The law of a pair of independent chance variables with laws `p` and `q`. -/
noncomputable def indep (p : PMF α) (q : PMF β) : PMF (α × β) :=
  p.bind fun a => q.map fun b => (a, b)

/-- First `i` is drawn with the law `w`, then `ω` with the law `ν i`. -/
noncomputable def mix {ι : Type*} (w : PMF ι) (ν : ι → PMF Ω) : PMF (ι × Ω) :=
  w.bind fun i => (ν i).map fun ω => (i, ω)

omit [Fintype α] in
theorem prob_mix {ι : Type*} (w : PMF ι) (ν : ι → PMF Ω) (X : Ω → α) (i : ι) (x : α) :
    prob (mix w ν) (fun p => (p.1, X p.2)) (i, x) = (w i).toReal * prob (ν i) X x := by
  classical
  unfold prob mix
  rw [PMF.map_bind, PMF.bind_apply, tsum_eq_single i, ENNReal.toReal_mul]
  · congr 2
    rw [PMF.map_comp, PMF.map_apply, PMF.map_apply]
    simp
  · intro j hj
    rw [PMF.map_comp, PMF.map_apply]
    simp [hj.symm]

/-- When it is known which `i` was drawn, the equivocation is the mean of the equivocations. -/
theorem equivocation_mix {ι : Type*} [Fintype ι] (w : PMF ι) (ν : ι → PMF Ω) (X : Ω → α)
    (Y : Ω → β) : equivocation (mix w ν) (fun p => X p.2) (fun p => (p.1, Y p.2)) =
      ∑ i, (w i).toReal * equivocation (ν i) X Y := by
  have h1 : ∀ x i y, prob (mix w ν) (fun p => (X p.2, p.1, Y p.2)) (x, i, y) =
      (w i).toReal * prob (ν i) (fun ω => (X ω, Y ω)) (x, y) := fun x i y => by
    classical
    rw [← prob_mix w ν (fun ω => (X ω, Y ω)),
      show (fun p : ι × Ω => (X p.2, p.1, Y p.2)) = fun p =>
        (fun t : ι × α × β => (t.2.1, t.1, t.2.2)) (p.1, X p.2, Y p.2) from rfl,
      prob_comp (mix w ν) (fun p => (p.1, X p.2, Y p.2)) fun t : ι × α × β => (t.2.1, t.1, t.2.2),
      show ({a : ι × α × β | (a.2.1, a.1, a.2.2) = (x, i, y)} : Finset _) = {(i, x, y)} by
        ext ⟨a, b, c⟩; simp; tauto, sum_singleton]
  have h2 := prob_mix w ν Y
  unfold equivocation post
  simp_rw [mul_neg, sum_neg_distrib, mul_sum, Fintype.sum_prod_type, h1, h2]
  rw [sum_comm]
  congr 1
  refine sum_congr rfl fun i _ => sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  rcases eq_or_ne (w i).toReal 0 with h | h
  · simp [h]
  · rw [mul_div_mul_left _ _ h, mul_assoc]

omit [Fintype α] in
theorem prob_id (p : PMF α) (a : α) : prob p id a = (p a).toReal := by rw [prob, PMF.map_id]

omit [Fintype α] [Fintype β] in
theorem prob_indep (p : PMF α) (q : PMF β) (a : α) (b : β) :
    prob (indep p q) id (a, b) = (p a).toReal * (q b).toReal := by
  rw [← prob_id q]
  exact prob_mix p (fun _ => q) id a b

omit [Fintype β] in
theorem sum_toReal (p : PMF α) : ∑ a, (p a).toReal = 1 := by
  simpa only [prob_id] using sum_prob p id

/-! ### Knowing which case holds

The two inequalities behind the bounds for weighted sums (p. 688): `H_A(B) ≤ H(B) ≤ H(A) + H_A(B)`,
here with `Y` known throughout. -/

theorem equivocation_le_add (X : Ω → α) (Y : Ω → β) (I : Ω → γ) :
    equivocation μ X Y ≤ equivocation μ X (fun ω => (I ω, Y ω)) + entropy μ I := by
  have h1 := equivocation_pair μ X I Y
  have h2 := equivocation_le_entropy μ I Y
  have h3 := equivocation_le_of_determined μ X (fun ω => (X ω, I ω)) Y (fun p => p.1.1) fun _ => rfl
  linarith

end Shannon1949
