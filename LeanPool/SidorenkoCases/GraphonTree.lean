/-
Copyright (c) 2026 Eonwoo Yoo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eonwoo Yoo
-/

/- Lean Pool adapted the imports and updated the code for its Lean and Mathlib version. -/

module

public import LeanPool.SidorenkoCases.WeightedEdges
public import LeanPool.SidorenkoCases.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Positivity

/-!
# Sidorenko's inequality for trees in graphons

We first apply the step-graphon `L¹` approximation bridge reducing any graphon
Sidorenko inequality to symmetric `[0, 1]`-valued finite matrices. We then prove
the weighted finite matrix inequality for every finite tree `H` by constructing
a degree-biased Markov random assignment along leaf attachments: the edge weights
cancel pointwise inside the relative entropy, and Gibbs' inequality yields the
weighted homomorphism density bound.
-/

@[expose] public section

open Finset SimpleGraph Matrix SidorenkoCases

namespace TreeGraphon

private lemma gibbs_le_log_sum {X : Type*} [Fintype X] (p w : X → ℝ)
    (hp : ∀ x, 0 ≤ p x) (hw : ∀ x, 0 ≤ w x) (hsupp : ∀ x, w x = 0 → p x = 0)
    (h1 : ∑ x, p x = 1) :
    0 < ∑ x, w x ∧ ∑ x, p x * Real.log (w x / p x) ≤ Real.log (∑ x, w x) := by
  set Z : ℝ := ∑ x, w x
  have hZ0 : 0 ≤ Z := Finset.sum_nonneg fun x _ => hw x
  have hZpos : 0 < Z := by
    refine lt_of_le_of_ne hZ0 fun hZ => ?_
    have hw0 : ∀ x ∈ (univ : Finset X), w x = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun x _ => hw x).mp hZ.symm
    have hp0 : ∑ x : X, p x = 0 :=
      Finset.sum_eq_zero fun x hx => hsupp x (hw0 x hx)
    linarith
  refine ⟨hZpos, ?_⟩
  have hpt : ∀ x : X, p x * Real.log (w x / p x) ≤ w x / Z - p x + p x * Real.log Z := by
    intro x
    by_cases hpx : p x = 0
    · simp only [hpx, zero_mul, sub_zero, add_zero]
      exact div_nonneg (hw x) hZpos.le
    · have hpx_pos : 0 < p x := lt_of_le_of_ne (hp x) (Ne.symm hpx)
      have hwx_ne : w x ≠ 0 := fun h => hpx (hsupp x h)
      have hwx_pos : 0 < w x := lt_of_le_of_ne (hw x) (Ne.symm hwx_ne)
      have hr : 0 < w x / (p x * Z) := by positivity
      have hlog := Real.log_le_sub_one_of_pos hr
      rw [← div_div, Real.log_div (div_ne_zero hwx_ne hpx) hZpos.ne'] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog hpx_pos.le
      have hsimp : p x * (w x / p x / Z - 1) = w x / Z - p x := by
        field_simp
      rw [hsimp] at hmul
      linarith
  calc ∑ x : X, p x * Real.log (w x / p x)
      ≤ ∑ x : X, (w x / Z - p x + p x * Real.log Z) :=
        Finset.sum_le_sum fun x _ => hpt x
    _ = (∑ x : X, w x) / Z - (∑ x : X, p x) + (∑ x : X, p x) * Real.log Z := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.sum_mul]
    _ = Real.log Z := by
        change Z / Z - (∑ x : X, p x) + (∑ x : X, p x) * Real.log Z = Real.log Z
        rw [div_self hZpos.ne', h1]
        ring

private def deg {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) (i : Fin N) : ℝ :=
  ∑ j : Fin N, M i j

private def mass {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) : ℝ :=
  ∑ i : Fin N, deg M i

private noncomputable def law {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) (i : Fin N) : ℝ :=
  deg M i / mass M

private noncomputable def growth {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) : ℝ :=
  ∑ i : Fin N, law M i * Real.log (deg M i)

private def weight {V : Type*} [Fintype V]
    (H : SimpleGraph V) [DecidableRel H.Adj] {N : ℕ}
    (M : Matrix (Fin N) (Fin N) ℝ) (hMsym : ∀ i j, M i j = M j i) (φ : V → Fin N) : ℝ :=
  ∏ e ∈ H.edgeFinset, evalEdgeM M hMsym φ e

private lemma deg_nonneg {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ)
    (hM0 : ∀ i j, 0 ≤ M i j) (i : Fin N) : 0 ≤ deg M i :=
  Finset.sum_nonneg fun j _ => hM0 i j

private lemma weight_nonneg {V : Type*} [Fintype V]
    (H : SimpleGraph V) [DecidableRel H.Adj] {N : ℕ}
    (M : Matrix (Fin N) (Fin N) ℝ) (hM0 : ∀ i j, 0 ≤ M i j)
    (hMsym : ∀ i j, M i j = M j i) (φ : V → Fin N) : 0 ≤ weight H M hMsym φ :=
  Finset.prod_nonneg fun e _ => by
    induction e using Sym2.ind with | _ u v => exact hM0 _ _

private lemma eq_zero_of_deg_eq_zero {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ)
    (hM0 : ∀ i j, 0 ≤ M i j) {i : Fin N} (h : deg M i = 0) (j : Fin N) : M i j = 0 :=
  (Finset.sum_eq_zero_iff_of_nonneg fun k _ => hM0 i k).mp h j (mem_univ j)

private lemma law_nonneg {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ)
    (hM0 : ∀ i j, 0 ≤ M i j) (hm : 0 < mass M) (i : Fin N) : 0 ≤ law M i :=
  div_nonneg (deg_nonneg M hM0 i) hm.le

private lemma law_sum {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) (hm : 0 < mass M) :
    ∑ i : Fin N, law M i = 1 := by
  simp only [law, ← sum_div]
  exact div_self hm.ne'

private lemma law_entropy {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) (hm : 0 < mass M) :
    ∑ i : Fin N, law M i * Real.log (1 / law M i) = Real.log (mass M) - growth M := by
  unfold growth
  conv_rhs => rw [← one_mul (Real.log (mass M)), ← law_sum M hm, sum_mul]
  rw [← sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hd : deg M i = 0
  · simp [law, hd]
  · have h1 : 1 / law M i = mass M / deg M i := by unfold law; field_simp
    rw [h1, Real.log_div hm.ne' hd]
    ring

private lemma weighted_stationary {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ)
    (hM0 : ∀ i j, 0 ≤ M i j) (hMsym : ∀ i j, M i j = M j i) (b : Fin N → ℝ) :
    ∑ i : Fin N, law M i * ((∑ j : Fin N, M i j * b j) / deg M i) =
      ∑ i : Fin N, law M i * b i := by
  calc ∑ i : Fin N, law M i * ((∑ j : Fin N, M i j * b j) / deg M i)
      = ∑ i : Fin N, (∑ j : Fin N, M i j * b j) / mass M := by
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hd : deg M i = 0
        · have hrow : ∑ j : Fin N, M i j * b j = 0 :=
            Finset.sum_eq_zero fun j _ => by rw [eq_zero_of_deg_eq_zero M hM0 hd j, zero_mul]
          simp [law, hd, hrow]
        · unfold law; field_simp
    _ = (∑ i : Fin N, ∑ j : Fin N, M i j * b j) / mass M := (Finset.sum_div _ _ _).symm
    _ = (∑ j : Fin N, ∑ i : Fin N, M i j * b j) / mass M := by rw [Finset.sum_comm]
    _ = (∑ j : Fin N, deg M j * b j) / mass M := by
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [deg, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => by rw [hMsym i j]
    _ = ∑ j : Fin N, law M j * b j := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun j _ => by unfold law; ring

private def leafFunEquiv {V : Type*} [DecidableEq V] {N : ℕ} (v : V) :
    (V → Fin N) ≃ (↑(({v} : Set V)ᶜ) → Fin N) × Fin N where
  toFun φ := (fun x => φ x.val, φ v)
  invFun p x := if h : x = v then p.2 else p.1 ⟨x, h⟩
  left_inv φ := by
    ext x
    by_cases h : x = v <;> simp [h]
  right_inv := by
    rintro ⟨f, y⟩
    refine Prod.ext ?_ (by simp)
    funext x
    exact dite_eq_right (show x.val ≠ v from x.property)

private lemma weight_leaf_eq {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (v : V) (u : ↑(({v} : Set V)ᶜ)) (hu : H.Adj v u) (hun : ∀ w, H.Adj v w → w = ↑u)
    {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) (hMsym : ∀ i j, M i j = M j i)
    [DecidableRel (H.induce ({v} : Set V)ᶜ).Adj]
    (f : ↑(({v} : Set V)ᶜ) → Fin N) (y : Fin N) :
    weight H M hMsym ((leafFunEquiv v).symm (f, y)) =
      weight (H.induce ({v} : Set V)ᶜ) M hMsym f * M (f u) y := by
  let J := H.induce ({v} : Set V)ᶜ
  let emb : Sym2 ↑(({v} : Set V)ᶜ) ↪ Sym2 V :=
    ⟨Sym2.map Subtype.val, Sym2.map.injective Subtype.val_injective⟩
  have hnotmem : s(v, (u : V)) ∉ J.edgeFinset.map emb := by
    intro hmem
    rcases mem_map.mp hmem with ⟨e, _, heq⟩
    induction e using Sym2.ind with
    | _ a b =>
      change Sym2.map Subtype.val s(a, b) = s(v, (u : V)) at heq
      rw [Sym2.map_mk, Sym2.eq_iff] at heq
      rcases heq with ⟨ha, _⟩ | ⟨_, hb⟩
      · exact a.property ha
      · exact b.property hb
  have hedge : H.edgeFinset = insert s(v, (u : V)) (J.edgeFinset.map emb) := by
    ext e
    induction e using Sym2.ind with
    | _ a b =>
      rw [mem_edgeFinset, mem_edgeSet, mem_insert, mem_map]
      constructor
      · intro hab
        by_cases ha : a = v
        · subst ha
          left
          rw [hun b hab]
        · by_cases hb : b = v
          · subst hb
            left
            rw [hun a hab.symm, Sym2.eq_swap]
          · right
            refine ⟨s(⟨a, ha⟩, ⟨b, hb⟩), ?_, rfl⟩
            rw [mem_edgeFinset, mem_edgeSet]
            exact hab
      · rintro (heq | ⟨e', he', heq⟩)
        · rw [Sym2.eq_iff] at heq
          rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hu
          · exact hu.symm
        · induction e' using Sym2.ind with
          | _ x y =>
            change Sym2.map Subtype.val s(x, y) = s(a, b) at heq
            rw [Sym2.map_mk, Sym2.eq_iff] at heq
            have hxy : H.Adj x.val y.val := mem_edgeFinset.mp he'
            rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hxy
            · exact hxy.symm
  unfold weight
  rw [hedge, prod_insert hnotmem, prod_map, mul_comm]
  congr 1
  · refine Finset.prod_congr rfl fun e _ => ?_
    induction e using Sym2.ind with
    | _ a b =>
      change evalEdgeM M hMsym ((leafFunEquiv v).symm (f, y)) s(a.val, b.val) = M (f a) (f b)
      change M (if h : a.val = v then y else f ⟨a.val, h⟩)
        (if h : b.val = v then y else f ⟨b.val, h⟩) = M (f a) (f b)
      have ha : a.val ≠ v := a.property
      have hb : b.val ≠ v := b.property
      rw [dite_eq_right ha, dite_eq_right hb]
  · change M (if h : v = v then y else f ⟨v, h⟩)
      (if h : (u : V) = v then y else f ⟨u, h⟩) = M (f u) y
    have hu' : (u : V) ≠ v := u.property
    rw [dite_eq_left rfl, dite_eq_right hu', hMsym]

private def HasWeightedLaw {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ)
    (hMsym : ∀ i j, M i j = M j i)
    {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj] : Prop :=
  ∃ p : (V → Fin N) → ℝ,
    (∀ φ, 0 ≤ p φ) ∧
    (∀ φ, weight H M hMsym φ = 0 → p φ = 0) ∧
    (∀ φ x, deg M (φ x) = 0 → p φ = 0) ∧
    (∀ x (b : Fin N → ℝ), ∑ φ, p φ * b (φ x) = ∑ i, law M i * b i) ∧
    ∑ φ, p φ * Real.log (weight H M hMsym φ / p φ) =
      Real.log (mass M) + ((Fintype.card V : ℝ) - 2) * growth M

private lemma law_singleton {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ)
    (hM0 : ∀ i j, 0 ≤ M i j) (hMsym : ∀ i j, M i j = M j i) (hm : 0 < mass M)
    {V : Type*} [Fintype V] [DecidableEq V] [Subsingleton V] [Nonempty V]
    (H : SimpleGraph V) [DecidableRel H.Adj] : HasWeightedLaw M hMsym H := by
  let r : V := Classical.arbitrary V
  let : Unique V := ⟨⟨r⟩, fun _ => Subsingleton.elim _ _⟩
  let e : (V → Fin N) ≃ Fin N :=
    { toFun := fun φ => φ r
      invFun := fun i _ => i
      left_inv := fun φ => by funext x; exact congrArg φ (Subsingleton.elim r x)
      right_inv := fun _ => rfl }
  have hedge : H.edgeFinset = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    intro ed hed
    induction ed using Sym2.ind with
    | _ a b => exact H.ne_of_adj (mem_edgeFinset.mp hed) (Subsingleton.elim a b)
  have hw1 : ∀ φ : V → Fin N, weight H M hMsym φ = 1 := fun φ => by
    unfold weight; rw [hedge, prod_empty]
  refine ⟨fun φ => law M (e φ), fun φ => law_nonneg M hM0 hm (e φ), ?_, ?_, ?_, ?_⟩
  · intro φ hw
    rw [hw1] at hw
    norm_num at hw
  · intro φ x hd
    rw [Subsingleton.elim x r] at hd
    change deg M (φ r) / mass M = 0
    simp [hd]
  · intro x b
    rw [Subsingleton.elim x r]
    exact e.sum_comp (fun i => law M i * b i)
  · simp_rw [hw1]
    rw [e.sum_comp (fun i => law M i * Real.log (1 / law M i)), law_entropy M hm,
      @Fintype.card_unique V]
    push_cast
    ring

private lemma law_attach {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ)
    (hM0 : ∀ i j, 0 ≤ M i j) (hMsym : ∀ i j, M i j = M j i)
    {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (v : V) (u : ↑(({v} : Set V)ᶜ)) (hu : H.Adj v u) (hun : ∀ w, H.Adj v w → w = ↑u)
    (hc : Fintype.card ↑(({v} : Set V)ᶜ) + 1 = Fintype.card V)
    [DecidableRel (H.induce ({v} : Set V)ᶜ).Adj]
    (ih : HasWeightedLaw M hMsym (H.induce ({v} : Set V)ᶜ)) : HasWeightedLaw M hMsym H := by
  let J := H.induce ({v} : Set V)ᶜ
  let e := leafFunEquiv (N := N) v
  obtain ⟨p, hp, hsupp_w, hsupp_deg, hM, hE⟩ := ih
  let q' : (↑(({v} : Set V)ᶜ) → Fin N) × Fin N → ℝ :=
    fun z => p z.1 * (M (z.1 u) z.2 / deg M (z.1 u))
  have transport (b : (V → Fin N) → ℝ) :
      ∑ φ, b φ = ∑ f : ↑(({v} : Set V)ᶜ) → Fin N, ∑ y : Fin N, b (e.symm (f, y)) := by
    rw [← Fintype.sum_prod_type' (fun f y => b (e.symm (f, y)))]
    exact (e.symm.sum_comp b).symm
  have hsum_trans : ∀ f : ↑(({v} : Set V)ᶜ) → Fin N,
      p f * ((∑ y : Fin N, M (f u) y) / deg M (f u)) = p f := fun f => by
    change p f * (deg M (f u) / deg M (f u)) = p f
    by_cases hd : deg M (f u) = 0
    · simp [hsupp_deg f u hd]
    · rw [div_self hd, mul_one]
  refine ⟨fun φ => q' (e φ),
    fun φ => mul_nonneg (hp _) (div_nonneg (hM0 _ _) (deg_nonneg M hM0 _)), ?_, ?_, ?_, ?_⟩
  · intro φ hw
    have hφ : φ = e.symm (e φ) := (e.symm_apply_apply φ).symm
    rw [hφ, weight_leaf_eq H v u hu hun M hMsym (e φ).1 (e φ).2] at hw
    rcases mul_eq_zero.mp hw with hwJ | hMy
    · dsimp [q']
      rw [hsupp_w _ hwJ, zero_mul]
    · dsimp [q']
      rw [hMy, zero_div, mul_zero]
  · intro φ x hd
    by_cases hx : x = v
    · subst hx
      have hMy : M (e φ).2 ((e φ).1 u) = 0 := eq_zero_of_deg_eq_zero M hM0 hd _
      rw [hMsym] at hMy
      dsimp [q']
      rw [hMy, zero_div, mul_zero]
    · have hd' : deg M ((e φ).1 ⟨x, hx⟩) = 0 := hd
      dsimp [q']
      rw [hsupp_deg _ ⟨x, hx⟩ hd', zero_mul]
  · intro x b
    rw [transport]
    simp only [e.apply_symm_apply]
    by_cases hx : x = v
    · subst x
      calc ∑ f : ↑(({v} : Set V)ᶜ) → Fin N, ∑ y : Fin N,
              q' (f, y) * b ((e.symm (f, y)) v)
          = ∑ f : ↑(({v} : Set V)ᶜ) → Fin N,
              p f * ((∑ y : Fin N, M (f u) y * b y) / deg M (f u)) := by
            refine Finset.sum_congr rfl fun f _ => ?_
            have hval : ∀ y : Fin N, (e.symm (f, y)) v = y := fun y => dite_eq_left rfl
            simp_rw [hval, q', mul_assoc, ← Finset.mul_sum, div_mul_eq_mul_div, ← Finset.sum_div]
        _ = ∑ i : Fin N, law M i * ((∑ y : Fin N, M i y * b y) / deg M i) :=
            hM u (fun i => (∑ y : Fin N, M i y * b y) / deg M i)
        _ = ∑ i : Fin N, law M i * b i := weighted_stationary M hM0 hMsym b
    · let x' : ↑(({v} : Set V)ᶜ) := ⟨x, hx⟩
      calc ∑ f : ↑(({v} : Set V)ᶜ) → Fin N, ∑ y : Fin N,
              q' (f, y) * b ((e.symm (f, y)) x)
          = ∑ f : ↑(({v} : Set V)ᶜ) → Fin N, p f * b (f x') := by
            refine Finset.sum_congr rfl fun f _ => ?_
            have hval : ∀ y : Fin N, (e.symm (f, y)) x = f x' := fun _ => dite_eq_right hx
            simp_rw [hval, q']
            calc ∑ y : Fin N, p f * (M (f u) y / deg M (f u)) * b (f x')
                = p f * ((∑ y : Fin N, M (f u) y) / deg M (f u)) * b (f x') := by
                  rw [← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_div]
              _ = p f * b (f x') := by rw [hsum_trans f]
        _ = ∑ i : Fin N, law M i * b i := hM x' b
  · rw [transport]
    simp only [e.apply_symm_apply]
    have hterm : ∀ (f : ↑(({v} : Set V)ᶜ) → Fin N) (y : Fin N),
        q' (f, y) * Real.log (weight H M hMsym (e.symm (f, y)) / q' (f, y)) =
          (M (f u) y / deg M (f u)) *
            (p f * Real.log (weight J M hMsym f / p f) + p f * Real.log (deg M (f u))) := by
      intro f y
      rw [weight_leaf_eq H v u hu hun M hMsym f y]
      dsimp [q']
      by_cases hpf : p f = 0
      · simp [hpf]
      by_cases hMy : M (f u) y = 0
      · simp [hMy]
      have hwf : weight J M hMsym f ≠ 0 := fun h => hpf (hsupp_w f h)
      have hdeg : deg M (f u) ≠ 0 := fun h => hpf (hsupp_deg f u h)
      have hfrac : (weight J M hMsym f * M (f u) y) / (p f * (M (f u) y / deg M (f u))) =
          (weight J M hMsym f / p f) * deg M (f u) := by field_simp
      rw [hfrac, Real.log_mul (div_ne_zero hwf hpf) hdeg]
      ring
    simp_rw [hterm, ← Finset.sum_mul, ← Finset.sum_div]
    have hcollapse : ∀ f : ↑(({v} : Set V)ᶜ) → Fin N,
        ((∑ y : Fin N, M (f u) y) / deg M (f u)) *
          (p f * Real.log (weight J M hMsym f / p f) + p f * Real.log (deg M (f u))) =
        p f * Real.log (weight J M hMsym f / p f) + p f * Real.log (deg M (f u)) := fun f => by
      change (deg M (f u) / deg M (f u)) * _ = _
      by_cases hd : deg M (f u) = 0
      · simp [hsupp_deg f u hd]
      · rw [div_self hd, one_mul]
    simp_rw [hcollapse]
    rw [Finset.sum_add_distrib, hE, hM u (fun i => Real.log (deg M i))]
    change _ + growth M = _
    have hc' : (Fintype.card ↑(({v} : Set V)ᶜ) : ℝ) + 1 = Fintype.card V := by exact_mod_cast hc
    rw [← hc']
    ring

private theorem law_tree {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ)
    (hM0 : ∀ i j, 0 ≤ M i j) (hMsym : ∀ i j, M i j = M j i) (hm : 0 < mass M)
    {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj] (ht : T.IsTree) :
    HasWeightedLaw M hMsym T := by
  have := ht.nonempty
  cases subsingleton_or_nontrivial V with
  | inl hs => exact law_singleton M hM0 hMsym hm T
  | inr hn =>
    obtain ⟨v, u, hu, hun, ht', hc⟩ := SidorenkoConjecture.treeRemoveLeaf ht
    exact law_attach M hM0 hMsym T v u hu hun hc (law_tree M hM0 hMsym hm _ ht')
termination_by Fintype.card V
decreasing_by omega

theorem weighted_tree_bound {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (ht : H.IsTree)
    (N : ℕ) (hN : 0 < N) (M : Matrix (Fin N) (Fin N) ℝ)
    (hM0 : ∀ i j, 0 ≤ M i j) (_ : ∀ i j, M i j ≤ 1) (hMsym : ∀ i j, M i j = M j i) :
    ((∑ i : Fin N, ∑ j : Fin N, M i j) / (N : ℝ) ^ 2) ^ H.edgeFinset.card ≤
      (∑ φ : V → Fin N, ∏ e ∈ H.edgeFinset, evalEdgeM M hMsym φ e) /
        (N : ℝ) ^ Fintype.card V := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have := ht.nonempty
  cases subsingleton_or_nontrivial V with
  | inl hs =>
    have hedge : H.edgeFinset = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro ed hed
      induction ed using Sym2.ind with
      | _ a b => exact H.ne_of_adj (mem_edgeFinset.mp hed) (Subsingleton.elim a b)
    let : Unique V := ⟨⟨Classical.arbitrary V⟩, fun _ => Subsingleton.elim _ _⟩
    rw [hedge, card_empty, pow_zero, @Fintype.card_unique V, pow_one]
    simp only [prod_empty, sum_const, card_univ, Fintype.card_fun, Fintype.card_fin,
      @Fintype.card_unique V, pow_one, nsmul_eq_mul, mul_one, div_self hNpos.ne', le_refl]
  | inr hn =>
    have hv := ht.card_edgeFinset
    have he : 0 < H.edgeFinset.card := by
      have := Fintype.one_lt_card (α := V)
      omega
    change (mass M / (N : ℝ) ^ 2) ^ H.edgeFinset.card ≤
      (∑ φ : V → Fin N, weight H M hMsym φ) / (N : ℝ) ^ Fintype.card V
    by_cases h0 : mass M = 0
    · rw [h0, zero_div, zero_pow he.ne']
      exact div_nonneg (Finset.sum_nonneg fun φ _ => weight_nonneg H M hM0 hMsym φ) (by positivity)
    have hm : 0 < mass M :=
      lt_of_le_of_ne (Finset.sum_nonneg fun i _ => deg_nonneg M hM0 i) (Ne.symm h0)
    obtain ⟨p, hp, hsupp_w, _, hmarg, hent⟩ := law_tree M hM0 hMsym hm H ht
    have hp1 : ∑ φ : V → Fin N, p φ = 1 := by
      simpa [law_sum M hm] using hmarg (Classical.arbitrary V) (fun _ => 1)
    obtain ⟨hZpos, hgibbs⟩ := gibbs_le_log_sum p (weight H M hMsym) hp
      (weight_nonneg H M hM0 hMsym) hsupp_w hp1
    rw [hent] at hgibbs
    have hpi := (gibbs_le_log_sum (law M) (fun _ : Fin N => (1 : ℝ)) (law_nonneg M hM0 hm)
      (fun _ => zero_le_one) (fun _ h => by norm_num at h) (law_sum M hm)).2
    rw [law_entropy M hm] at hpi
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hpi
    set Z : ℝ := ∑ φ : V → Fin N, weight H M hMsym φ
    apply (Real.log_le_log_iff (pow_pos (div_pos hm (pow_pos hNpos 2)) _)
      (div_pos hZpos (pow_pos hNpos _))).mp
    simp only [Real.log_pow, Real.log_div hm.ne' (pow_ne_zero 2 hNpos.ne'),
      Real.log_div hZpos.ne' (pow_ne_zero _ hNpos.ne')]
    have hv' : (H.edgeFinset.card : ℝ) + 1 = Fintype.card V := by exact_mod_cast hv
    have he' : (1 : ℝ) ≤ H.edgeFinset.card := by exact_mod_cast he
    rw [← hv'] at hgibbs ⊢
    push_cast
    linarith only [hgibbs, mul_nonneg (sub_nonneg.mpr he') (sub_nonneg.mpr hpi)]

end TreeGraphon
