/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Lift.Kernel
public import LeanPool.OrdinaryChowla.Lift.Raw
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith

/-! # From directed identifications to one symmetric graph -/

@[expose] public section
noncomputable section

/-! ## Reversing comparisons in the two-step quotient -/

section

open Finset Polynomial

namespace Chowla.Lift.Poly
open PrimeTwist.Spectrum

variable {ι : Type*}

theorem eval_neg_integer (d : ℕ) (D : ℕ → ℤ) (t : ℝ) :
    rightEval d (-D) t = -rightEval d D t := by
  simp only [rightEval, coeffEval, Pi.neg_apply, Int.cast_neg, neg_mul, sum_neg_distrib]

theorem eval_neg_vector (d b : ℕ) (c : ℕ → ι → ℤ) (t : ℝ) :
    rightVector d b (-c) t = -rightVector d b c t := by
  funext i
  exact (congrArg (· / (b : ℝ)) (eval_neg_integer d (fun j => c j i) t)).trans
    (neg_div ..)

variable [Fintype ι]

theorem reverse_central (B : Bracket ι)
    {x y u c : ι → ℝ} {z w D g : ℝ} (h : x = u + y + c)
    (hz : z - w = D + g + B.apply u y + B.apply (u + y) c) :
    w - z = -D + -g + B.apply (-u) x + B.apply (-u + x) (-c) := by
  have hn (a b : ι → ℝ) : B.apply (-a) b = -B.apply a b := by
    simp only [Bracket.apply, Pi.neg_apply, mul_neg, neg_mul, sum_neg_distrib]
  have hn' (a b : ι → ℝ) : B.apply a (-b) = -B.apply a b := by
    simp only [Bracket.apply, Pi.neg_apply, mul_neg, sum_neg_distrib]
  rw [h]
  simp only [Bracket.add_right, Bracket.add_left, hn, hn', Bracket.self] at hz ⊢
  linarith

variable {B : Bracket ι} {d b p q : ℕ} {vx vy : ℕ → ι → ℝ} {zx zy : ℕ → ℝ}
    {c : ℕ → ι → ℤ} {D : ℕ → ℤ} {K K' m m' r : ℝ}

/-- Increase in the error bound when reversing the two endpoints. -/
def reverseCost (d : ℕ) (K : ℝ) := windowCost d * K * (((d : ℝ) + 1) * 2) ^ d

/-- Use a raw comparison with a larger error allowance. -/
def RawEdge.weaken (e : RawEdge B d b vx vy zx zy p q c D K m r) (hu : K ≤ K') :
    RawEdge B d b vx vy zx zy p q c D K' m r :=
  ⟨e.e, e.g, e.edeg, e.gdeg, fun t ht i => (e.esmall t ht i).trans hu,
    fun t ht => (e.gsmall t ht).trans hu, e.horizontal, e.central⟩

/-- Reverse a raw comparison and transfer its error bounds to the new center. -/
def RawEdge.inverse (e : RawEdge B d b vx vy zx zy p q c D K m r)
    (hK : 0 ≤ K) (hr : 0 < r) (hmm : |m' - m| ≤ r) (hu : reverseCost d K ≤ K') :
    RawEdge B d b vy vx zy zx q p (-c) (-D) K' m' r := by
  have hs (t : ℝ) (ht : |t - m'| ≤ r) : |t - m| ≤ 2 * r :=
    (abs_sub_le t m' m).trans (by linarith)
  refine ⟨fun i => -e.e i, -e.g, fun i => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using e.edeg i
  · simpa using e.gdeg
  · intro t ht i
    rw [eval_neg, abs_neg]
    exact (window_extension (e.edeg i) hK hr (fun s hh => e.esmall s hh i)
      (hs t ht) (by norm_num)).trans hu
  · intro t ht
    rw [eval_neg, abs_neg]
    exact (window_extension e.gdeg hK hr e.gsmall (hs t ht) (by norm_num)).trans hu
  · intro t
    have he : (fun i => (-e.e i).eval t) = -(fun i => (e.e i).eval t) := by
      funext i
      simp only [eval_neg, Pi.neg_apply]
    rw [eval_neg_vector, he, e.horizontal]
    abel
  · intro t
    have he : (fun i => (-e.e i).eval t) = -(fun i => (e.e i).eval t) := by
      funext i
      simp only [eval_neg, Pi.neg_apply]
    rw [eval_neg_integer, neg_div, eval_neg, eval_neg_vector, he]
    exact reverse_central B (e.horizontal t) (e.central t)

end Chowla.Lift.Poly

end

/-! ## A bipartition keeping directed comparisons -/

section

open Finset

namespace Chowla.Bipartition
open Lift

variable {α : Type*} {E : Edges α} {x y : α} {p q : ℕ}

/-- Edges directed from the false class to the true class of a two-coloring. -/
def forward (σ : α → Bool) (E : Edges α) : Edges α :=
  fun x y => if σ x = false ∧ σ y = true then E x y else ∅

theorem mem_forward {σ : α → Bool} :
    (p, q) ∈ forward σ E x y ↔ σ x = false ∧ σ y = true ∧ (p, q) ∈ E x y := by
  unfold forward
  split <;> simp_all

open scoped Classical in
private def toggle (x : α) : Equiv.Perm (α → Bool) where
  toFun f i := if i = x then !(f i) else f i
  invFun f i := if i = x then !(f i) else f i
  left_inv f := by funext i; by_cases h : i=x <;> simp [h]
  right_inv f := by funext i; by_cases h : i=x <;> simp [h]

open scoped Classical in
private theorem toggle_eval (x i : α) (f : α → Bool) :
    toggle x f i = if i = x then !(f i) else f i := rfl

variable [Fintype α]

open scoped Classical in
private theorem average_pair (E : Edges α) (x y : α)
    (hoff : ∀ ⦃x y p q⦄, (p, q) ∈ E x y → x ≠ y) :
    (∑ _σ : α → Bool, ((E x y).card : ℝ)) =
      4 * ∑ σ : α → Bool, ((forward σ E x y).card : ℝ) := by
  by_cases he : x=y
  · have h₀ : E x y = ∅ := eq_empty_iff_forall_notMem.mpr fun ⟨p, q⟩ hp => hoff hp he
    simp [forward, h₀]
  let f (σ : α → Bool) : ℝ := (forward σ E x y).card
  have ht (σ : α → Bool) :
      ((E x y).card : ℝ) =
        f σ + f (toggle x σ) + f (toggle y σ) + f (toggle x (toggle y σ)) := by
    cases hx : σ x <;> cases hy : σ y <;>
      simp [f, forward, toggle_eval, hx, hy, he, Ne.symm he]
  have h₁ := Equiv.sum_comp (toggle x) f
  have h₂ := Equiv.sum_comp (toggle y) f
  have h₃ := Equiv.sum_comp (toggle y) (fun σ => f (toggle x σ))
  change (∑ σ, f (toggle x (toggle y σ))) = ∑ σ, f (toggle x σ) at h₃
  rw [sum_congr rfl (fun σ _ => ht σ), sum_add_distrib, sum_add_distrib, sum_add_distrib]
  change (∑ σ, f σ) + _ + _ + _ = 4 * ∑ σ, f σ
  linarith

theorem exists_forward (E : Edges α) (hoff : ∀ ⦃x y p q⦄, (p, q) ∈ E x y → x ≠ y) :
    ∃ σ : α → Bool, countEdges E univ univ ≤ 4 * countEdges (forward σ E) univ univ := by
  classical
  have havg : (∑ _σ : α → Bool, countEdges E univ univ) =
      ∑ σ : α → Bool, 4 * countEdges (forward σ E) univ univ := by
    simp only [countEdges, Nat.cast_sum, mul_sum]
    conv_lhs => rw [sum_comm]
    conv_rhs => rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    conv_lhs => rw [sum_comm]
    conv_rhs => rw [sum_comm]
    refine sum_congr rfl fun y _ => ?_
    rw [← mul_sum]
    exact average_pair E x y hoff
  obtain ⟨σ, _, hσ⟩ := exists_le_of_sum_le univ_nonempty havg.le
  exact ⟨σ, hσ⟩

/-- Reverse the comparison and swap the labels on the return edge. -/
def mirror (D : Edges α) : Edges α :=
  fun x y => D x y ∪ (D y x).image Prod.swap

omit [Fintype α] in
theorem mem_mirror : (p, q) ∈ mirror E x y ↔ (p, q) ∈ E x y ∨ (q, p) ∈ E y x := by
  rw [mirror, mem_union]
  constructor
  · rintro (h|h)
    · exact Or.inl h
    obtain ⟨⟨u, v⟩, hu, e⟩ := mem_image.mp h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (show (v, u) = (p, q) from e)
    exact Or.inr hu
  rintro (h|h)
  · exact Or.inl h
  exact Or.inr (mem_image_of_mem Prod.swap h)

omit [Fintype α] in
theorem mirror_balanced (E : Edges α) : Balanced (mirror E) := by
  intro i j a b h
  exact mem_mirror.mpr (mem_mirror.mp h).symm

omit [Fintype α] in
theorem mirror_le {D : Edges α} (h : D ≤ E) (hb : Balanced E) : mirror D ≤ E := by
  rintro i j ⟨p, q⟩ h'
  rcases mem_mirror.mp h' with he|he
  · exact h _ _ he
  · exact hb (h _ _ he)

theorem doubled (E : Edges α) (σ : α → Bool) :
    countEdges (mirror (forward σ E)) univ univ = 2 * countEdges (forward σ E) univ univ := by
  have h (x y : α) : (mirror (forward σ E) x y).card =
      (forward σ E x y).card + (forward σ E y x).card := by
    have hd : Disjoint (forward σ E x y) ((forward σ E y x).image Prod.swap) := by
      refine disjoint_left.mpr ?_
      rintro ⟨p, q⟩ hf hb
      obtain ⟨⟨u, v⟩, hg, _⟩ := mem_image.mp hb
      have ht := mem_forward.mp hf
      have ht' := mem_forward.mp hg
      simp [ht.1] at ht'
    rw [mirror, card_union_of_disjoint hd, card_image_of_injective _ Prod.swap_injective]
  simp only [countEdges, h, sum_add_distrib, Nat.cast_add, two_mul]
  rw [sum_comm (f := fun x y => (forward σ E y x).card)]

/-- There is a balanced subgraph made entirely of the retained directed
edges and their inverses. Its total count is at least half the directed
count before cutting. -/
theorem symmetrize {D : Edges α} (hb : Balanced E) (hs : D ≤ E)
    (hoff : ∀ ⦃x y p q⦄, (p, q) ∈ D x y → x ≠ y) :
    ∃ σ : α → Bool, ∃ E' : Edges α, E' ≤ E ∧ Balanced E' ∧
      countEdges D univ univ ≤ 2 * countEdges E' univ univ ∧
      ∀ ⦃x y p q⦄, (p, q) ∈ E' x y →
        (σ x = false ∧ σ y = true ∧ (p, q) ∈ D x y) ∨
        (σ y = false ∧ σ x = true ∧ (q, p) ∈ D y x) := by
  obtain ⟨σ, hσ⟩ := exists_forward D hoff
  have hf : forward σ D ≤ D := by
    rintro x y ⟨p, q⟩ hxy
    exact (mem_forward.mp hxy).2.2
  refine ⟨σ, _, mirror_le (hf.trans hs) hb, mirror_balanced _, ?_, ?_⟩
  · rw [doubled]
    linarith
  · intro x y p q h
    exact (mem_mirror.mp h).imp mem_forward.mp mem_forward.mp

end Chowla.Bipartition

end

/-! ## Selecting a common rational comparison -/

section

open Finset

namespace Chowla.Bipartition
open Lift

variable {α γ : Type*} [Fintype α] {E : Edges α} {C : Finset γ}

/-- An edge can have more than one admissible label. Overlap only
improves the sum of the counts. -/
theorem pigeonhole (E : Edges α) (h : 0 < countEdges E univ univ)
    (R : γ → α → α → ℕ → ℕ → Prop)
    (hr : ∀ ⦃x y p q⦄, (p, q) ∈ E x y → ∃ c ∈ C, R c x y p q) :
    ∃ c ∈ C, ∃ D : Edges α, D ≤ E ∧
      countEdges E univ univ ≤ C.card * countEdges D univ univ ∧
      ∀ ⦃x y p q⦄, (p, q) ∈ D x y → R c x y p q := by
  classical
  let G : γ → Edges α :=
    fun c x y => (E x y).filter (fun z => R c x y z.1 z.2)
  have hrow (x y : α) : ((E x y).card : ℝ) ≤ ∑ c ∈ C, ((G c x y).card : ℝ) := by
    have hsub : E x y ⊆ C.biUnion (fun c => G c x y) := by
      rintro ⟨p, q⟩ he
      obtain ⟨c, hc, hp⟩ := hr he
      exact mem_biUnion.mpr ⟨c, hc, mem_filter.mpr ⟨he, hp⟩⟩
    exact_mod_cast (card_le_card hsub).trans card_biUnion_le
  have hsum : countEdges E univ univ ≤ ∑ c ∈ C, countEdges (G c) univ univ := by
    simp only [countEdges, Nat.cast_sum]
    conv_rhs => rw [sum_comm]
    refine sum_le_sum fun x _ => ?_
    rw [sum_comm]
    exact sum_le_sum fun y _ => hrow x y
  have hn : C.Nonempty := by
    by_contra h₀
    rw [not_nonempty_iff_eq_empty.mp h₀, sum_empty] at hsum
    exact h.not_ge hsum
  obtain ⟨c, hc, hm⟩ := C.exists_max_image (fun d => countEdges (G d) univ univ) hn
  refine ⟨c, hc, G c, fun _ _ => filter_subset .., hsum.trans ?_,
    fun _ _ _ _ hp => (mem_filter.mp hp).2⟩
  simpa only [sum_const, nsmul_eq_mul] using sum_le_sum hm

/-- First fix the common label, then retain the directed crossing and
its mirror. The second alternative reverses both endpoint and labels. -/
theorem directed (h : 0 < countEdges E univ univ)
    (hb : Balanced E) (ho : ∀ ⦃x y p q⦄, (p, q) ∈ E x y → x ≠ y)
    (R : γ → α → α → ℕ → ℕ → Prop)
    (hr : ∀ ⦃x y p q⦄, (p, q) ∈ E x y → ∃ c ∈ C, R c x y p q) :
    ∃ c ∈ C, ∃ σ : α → Bool, ∃ F : Edges α, F ≤ E ∧ Balanced F ∧
      countEdges E univ univ ≤ 2 * C.card * countEdges F univ univ ∧
      ∀ ⦃x y p q⦄, (p, q) ∈ F x y →
        (σ x = false ∧ σ y = true ∧ R c x y p q) ∨
        (σ y = false ∧ σ x = true ∧ R c y x q p) := by
  obtain ⟨c, hc, D, hD, hd, hp⟩ := pigeonhole E h R hr
  obtain ⟨σ, F, hF, hf, hm, hr⟩ := symmetrize hb hD (fun x y _ _ he => ho (hD x y he))
  refine ⟨c, hc, σ, F, hF, hf, ?_, ?_⟩
  · linarith [mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg C.card)]
  intro x y p q he
  rcases hr he with ⟨ha, hb, hd⟩|⟨ha, hb, hd⟩
  · exact Or.inl ⟨ha, hb, hp hd⟩
  · exact Or.inr ⟨ha, hb, hp hd⟩

end Chowla.Bipartition

end

open Finset

namespace Chowla.Bipartition
open Lift Lift.Poly PrimeTwist.Spectrum

variable {α γ ι : Type*} {E : Edges α} {x : α → ℝ} {P : Finset ℕ}
  {Y Q h K K' : ℝ} {i l : α} {p q d : ℕ}

/-- Either orientation is allowed to center its smooth estimate at the
first endpoint. An enlargement by a factor two contains both windows. -/
theorem nearby (hs : Positions E x P Y Q) (hh : 0 < h)
    (he : (p, q) ∈ E i l) :
    |h * x i / q - h * x l / p| ≤ h / Q := by
  obtain ⟨hp, hq⟩ := hs.labels he
  have h₁ := hs.qpos
  have h₂ := (hs.band _ hp).1
  have h₃ := (hs.band _ hq).1
  have hp' := h₁.trans_le h₂
  have hq' := h₁.trans_le h₃
  have hloc := hs.loc he
  rw [show h * x i / q - h * x l / p = h * (p * x i - q * x l) / (p * q) by field_simp,
    abs_div, abs_mul, abs_of_pos hh, abs_of_pos (mul_pos hp' hq')]
  rw [div_le_div_iff₀ (by positivity) h₁, mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul (by linarith) h₃ h₁.le hp'.le) hh.le

variable [Fintype ι]

/-- Information supplied by one directed edge. The two vertex maps are
evaluated at opposite sides of the cut. -/
def DirectedEdge (B : Bracket ι) (d b : ℕ)
    (v : Bool → α → ℕ → ι → ℝ) (z : Bool → α → ℕ → ℝ) (x : α → ℝ)
    (Q h K : ℝ) (i l : α) (p q : ℕ) : Prop :=
  ∃ c D, Nonempty (RawEdge B d b (v false i) (v true l) (z false i) (z true l)
    p q c D K (h * x i / q) (h / Q))

variable [Fintype α] {C : Finset γ} {B : Bracket ι} {b : γ → ℕ}
  {v : γ → Bool → α → ℕ → ι → ℝ} {z : γ → Bool → α → ℕ → ℝ}

/-- An entire vertex family after the change of coordinates on the
right side of the directed cut. No consistency of the initial color
choices in opposite directions is required. -/
theorem selectRaw (hs : Positions E x P Y Q) (hb : Balanced E)
    (ho : ∀ ⦃i l p q⦄, (p, q) ∈ E i l → i ≠ l)
    (hc : 0 < countEdges E univ univ) (hh : 0 < h) (hK : 0 ≤ K)
    (h₁ : K ≤ K') (h₂ : reverseCost d K ≤ K')
    (he : ∀ ⦃i l p q⦄, (p, q) ∈ E i l → ∃ a ∈ C,
      DirectedEdge B d (b a) (v a) (z a) x Q h K i l p q) :
    ∃ a ∈ C, ∃ σ : α → Bool, ∃ F : Edges α, F ≤ E ∧ Balanced F ∧
      countEdges E univ univ ≤ 2 * C.card * countEdges F univ univ ∧
      Raw B d (b a) F x (fun i => v a (σ i) i) (fun i => z a (σ i) i) Q h K' := by
  let R (a : γ) := DirectedEdge B d (b a) (v a) (z a) x Q h K
  obtain ⟨a, ha, σ, F, hF, hb', hn, hr⟩ := directed hc hb ho R he
  refine ⟨a, ha, σ, F, hF, hb', hn, ?_⟩
  intro i l p q hw
  rcases hr hw with ⟨hi, hl, c, D, ⟨e⟩⟩|⟨hl, hi, c, D, ⟨e⟩⟩
  · simp only [hi, hl]
    exact ⟨c, D, ⟨e.weaken h₁⟩⟩
  · simp only [hi, hl]
    have hm := nearby hs hh (hF i l hw)
    exact ⟨-c, -D, ⟨e.inverse hK (div_pos hh hs.qpos) hm h₂⟩⟩

end Chowla.Bipartition
