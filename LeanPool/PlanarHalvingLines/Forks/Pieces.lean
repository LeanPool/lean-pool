/-
Copyright (c) 2026 Qiyuan (Alex) Gu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qiyuan (Alex) Gu
-/
module

public import Mathlib.Algebra.Order.Field.GeomSum
public import LeanPool.PlanarHalvingLines.Forks.SegmentStarts

/-! # Telescoping bounds for contiguous pieces of a path -/

@[expose] public section

namespace Halving.Forks

open Finset Real

theorem piece_telescope (f : ℕ → ℝ) {a b : ℕ} (h : a ≤ b) :
    ∑ n ∈ Finset.Ico a b, (f n - f (n + 1)) = f a - f b := by
  induction b, h using Nat.le_induction with
  | base => simp
  | succ b hb ih =>
    rw [Finset.sum_Ico_succ_top hb, ih]
    ring

theorem piece_exp_rpow (x q : ℝ) : (Real.exp (-x)) ^ (-q) = Real.exp (q * x) := by
  rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
  ring_nf

theorem piece_exp_lt_one {x : ℝ} (hx : x < 0) : Real.exp x < 1 := by
  have := Real.exp_lt_exp.mpr hx
  rwa [Real.exp_zero] at this

theorem piece_bins {α : Type*} (S : Finset α) (u : α → ℝ) (hu : ∀ E ∈ S, 0 ≤ u E)
    {A B β ρ : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hβρ : β < ρ) (hρ : 0 < ρ)
    (hcnt : ∀ j : ℕ, ((S.filter (fun E => u E < (j : ℝ) + 1)).card : ℝ) ≤
      A * Real.exp (β * ((j : ℝ) + 1)) + B) :
    ∑ E ∈ S, Real.exp (-(ρ * u E)) ≤
      A * Real.exp β / (1 - Real.exp (β - ρ)) + B / (1 - Real.exp (-ρ)) := by
  have hbin := sum_le_bins S u (fun E => Real.exp (-(ρ * u E))) (fun j => Real.exp (-(ρ * j)))
    (fun j : ℕ => A * Real.exp (β * ((j : ℝ) + 1)) + B) 0 (S.sup (fun E => ⌊u E⌋₊) + 1)
    (fun E hE => ⟨Nat.zero_le _, Nat.lt_succ_of_le (Finset.le_sup (f := fun E => ⌊u E⌋₊) hE)⟩)
    (by
      intro E hE
      apply Real.exp_le_exp.mpr
      have := Nat.floor_le (hu E hE)
      nlinarith)
    (fun j => (Real.exp_pos _).le)
    (by
      intro j _
      refine le_trans ?_ (hcnt j)
      exact_mod_cast Finset.card_le_card (by
        intro E hE
        rw [Finset.mem_filter] at hE ⊢
        refine ⟨hE.1, ?_⟩
        have := Nat.lt_floor_add_one (u E)
        rw [hE.2] at this
        exact_mod_cast this))
  refine hbin.trans ?_
  have hr1 : Real.exp (β - ρ) < 1 := piece_exp_lt_one (by linarith)
  have hr2 : Real.exp (-ρ) < 1 := piece_exp_lt_one (by linarith)
  have e : ∀ j : ℕ, (A * Real.exp (β * ((j : ℝ) + 1)) + B) * Real.exp (-(ρ * j)) =
      A * Real.exp β * (Real.exp (β - ρ)) ^ j + B * (Real.exp (-ρ)) ^ j := by
    intro j
    have h1 : Real.exp (β * ((j : ℝ) + 1)) * Real.exp (-(ρ * j)) =
        Real.exp β * (Real.exp (β - ρ)) ^ j := by
      rw [← Real.exp_natCast_mul, ← Real.exp_add, ← Real.exp_add]; ring_nf
    have h2 : Real.exp (-(ρ * j)) = (Real.exp (-ρ)) ^ j := by
      rw [← Real.exp_natCast_mul]; ring_nf
    calc (A * Real.exp (β * ((j : ℝ) + 1)) + B) * Real.exp (-(ρ * j))
        = A * (Real.exp (β * ((j : ℝ) + 1)) * Real.exp (-(ρ * j)))
          + B * Real.exp (-(ρ * j)) := by ring
      _ = _ := by rw [h1, h2]; ring
  rw [Finset.sum_congr rfl (fun j _ => e j), Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum]
  have g1 := geom_sum_Ico_le_of_lt_one (m := 0) (n := S.sup (fun E => ⌊u E⌋₊) + 1)
    (Real.exp_pos (β - ρ)).le hr1
  have g2 := geom_sum_Ico_le_of_lt_one (m := 0) (n := S.sup (fun E => ⌊u E⌋₊) + 1)
    (Real.exp_pos (-ρ)).le hr2
  rw [pow_zero] at g1 g2
  have h1 := mul_le_mul_of_nonneg_left g1 (mul_nonneg hA (Real.exp_pos β).le)
  have h2 := mul_le_mul_of_nonneg_left g2 hB
  calc _ ≤ A * Real.exp β * (1 / (1 - Real.exp (β - ρ))) + B * (1 / (1 - Real.exp (-ρ))) := by
        linarith
    _ = _ := by ring

theorem piece_drop_lt {ι : Type*} {v : Finset ι → ℝ} {V E : Finset ι} (hV : 0 < v V)
    (hE : 0 < v E) {x : ℝ} (h : vdrop v V E < x) : Real.exp (-x) * v V < v E := by
  unfold vdrop at h
  rw [Real.log_lt_iff_lt_exp (div_pos hV hE), div_lt_iff₀ hE] at h
  have := mul_lt_mul_of_pos_left h (Real.exp_pos (-x))
  rwa [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at this

theorem piece_fork_nonneg {c w l : ℝ} (h : 0 ≤ c) (hcw : c ≤ w) :
    0 ≤ c * (2 * (if c < l * w then Real.log (w / c) else 0)) := by
  split_ifs
  · rcases h.eq_or_lt with h0 | h0
    · rw [← h0]; simp
    · exact mul_nonneg h (mul_nonneg (by norm_num)
        (Real.log_nonneg (by rw [le_div_iff₀ h0, one_mul]; exact hcw)))
  · simp

theorem piece_fork1 {c1 c2 w l : ℝ} (h1 : 0 ≤ c1) (h2 : 0 ≤ c2) (hw : c1 + c2 = w)
    (hw0 : 0 < w) (hl1 : l ≤ Real.exp (-1)) (hc1 : c1 < l * w) :
    c1 * Real.log (w / c1) + c2 * Real.log (w / c2) ≤
      c1 * (2 * (if c1 < l * w then Real.log (w / c1) else 0)) +
        c2 * (2 * (if c2 < l * w then Real.log (w / c2) else 0)) := by
  rw [ite_eq_left hc1]
  have hN : 0 ≤ c2 * (2 * (if c2 < l * w then Real.log (w / c2) else 0)) :=
    piece_fork_nonneg h2 (by linarith)
  have hB : c2 * Real.log (w / c2) ≤ c1 := by
    rcases h2.eq_or_lt with h0 | h0
    · rw [← h0, zero_mul]; exact h1
    · have h3 := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hw0 h0)) h0.le
      have h4 : c2 * (w / c2 - 1) = c1 := by
        rw [mul_sub, mul_div_assoc', mul_div_cancel_left₀ _ h0.ne', mul_one]
        linarith
      linarith
  rcases h1.eq_or_lt with h0 | h0
  · subst h0
    simp only [zero_mul]
    linarith
  · have hlog : 1 ≤ Real.log (w / c1) := by
      rw [Real.le_log_iff_exp_le (div_pos hw0 h0), le_div_iff₀ h0]
      have h4 : l * Real.exp 1 ≤ 1 := by
        have := mul_le_mul_of_nonneg_right hl1 (Real.exp_pos 1).le
        rwa [← Real.exp_add, neg_add_cancel, Real.exp_zero] at this
      have h5 : c1 * Real.exp 1 ≤ l * w * Real.exp 1 :=
        mul_le_mul_of_nonneg_right hc1.le (Real.exp_pos 1).le
      have h6 : l * Real.exp 1 * w ≤ 1 * w := mul_le_mul_of_nonneg_right h4 hw0.le
      linarith
    have h7 := mul_le_mul_of_nonneg_left hlog h0.le
    linarith

theorem piece_fork {c1 c2 w l : ℝ} (h1 : 0 ≤ c1) (h2 : 0 ≤ c2) (hw : c1 + c2 = w)
    (hw0 : 0 < w) (hl1 : l ≤ Real.exp (-1)) (hr : min c1 c2 < l * w) :
    c1 * Real.log (w / c1) + c2 * Real.log (w / c2) ≤
      c1 * (2 * (if c1 < l * w then Real.log (w / c1) else 0)) +
        c2 * (2 * (if c2 < l * w then Real.log (w / c2) else 0)) := by
  rcases min_lt_iff.mp hr with h | h
  · exact piece_fork1 h1 h2 hw hw0 hl1 h
  · have := piece_fork1 h2 h1 (by linarith) hw0 hl1 h
    linarith

/-- The pcard given by `(W.card : ℝ)`. -/
noncomputable def pcard {ι : Type*} (W : Finset ι) : ℝ := (W.card : ℝ)

namespace NodeTree

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (T : NodeTree ι)

theorem piece_anti (v : Finset ι → ℝ) (hmono : ∀ n i, v (T.node (n + 1) i) ≤ v (T.node n i))
    (i : ι) {n n' : ℕ} (h : n ≤ n') : v (T.node n' i) ≤ v (T.node n i) := by
  induction n', h using Nat.le_induction with
  | base => exact le_rfl
  | succ m _ ih => exact (hmono m i).trans ih

/-- The p j given by `Real.log (((T.node a i).card : ℝ) / (T.exitNode pcard κ a i).card)`. -/
noncomputable def pJ (κ : ℝ) (i : ι) (a : ℕ) : ℝ :=
  Real.log (((T.node a i).card : ℝ) / (T.exitNode pcard κ a i).card)

/-- The p a given by `((T.exitNode pcard κ a i).card : ℝ) < l * (T.node a i).card`. -/
def pA (κ l : ℝ) (i : ι) (a : ℕ) : Prop :=
  ((T.exitNode pcard κ a i).card : ℝ) < l * (T.node a i).card

noncomputable instance pADec (κ l : ℝ) (i : ι) (a : ℕ) : Decidable (T.pA κ l i a) := by
  unfold pA; infer_instance

/-- The pu given by `vdrop v (T.node a i) (T.exitNode pcard κ a i)`. -/
noncomputable def pu (v : Finset ι → ℝ) (κ : ℝ) (i : ι) (a : ℕ) : ℝ :=
  vdrop v (T.node a i) (T.exitNode pcard κ a i)

/-- The sum over `i` of `∑ a ∈ T.starts pcard κ i, (if T.pA κ l i a then T.pJ κ i a else 0)`. -/
noncomputable def pH (κ l : ℝ) : ℝ :=
  ∑ i, ∑ a ∈ T.starts pcard κ i, (if T.pA κ l i a then T.pJ κ i a else 0)

section start

variable {T} {σ : Finset ι → ℝ} {κ : ℝ} {a : ℕ} {i0 : ι} (ha : T.st σ κ i0 a = a)
  (haD : a < T.D)
include ha haD

theorem piece_hang_congr (v : Finset ι → ℝ) {p p' : ℕ × ι} (hp : p ∈ T.deepPairs σ κ a i0)
    (hp' : p' ∈ T.deepPairs σ κ a i0) (heq : T.node p.1 p.2 = T.node p'.1 p'.2) (t : ℝ) :
    T.hang v a t p = T.hang v a t p' := by
  have hd := deep_depth_eq ha haD hp hp' ⟨p.2, T.mem_node _ _, by rw [← heq]; exact T.mem_node _ _⟩
  obtain ⟨n, i⟩ := p
  obtain ⟨n', i'⟩ := p'
  simp only at hd heq ⊢
  subst hd
  have hi' : i' ∈ T.node n i := by rw [heq]; exact T.mem_node _ _
  have hsib : ∀ m, m < n → T.sib m i = T.sib m i' := by
    intro m hm
    unfold sib
    rw [T.node_eq_of_mem_le hm.le hi', T.node_eq_of_mem_le (by omega : m + 1 ≤ n) hi']
  have hpV : (n, i) ∈ T.segPairs σ κ a i0 := (Finset.mem_filter.mp hp).1
  have ha_le : a ≤ n := ((mem_segPairs ha haD).mp hpV).2.2.1
  have hna : T.node a i' = T.node a i := T.node_eq_of_mem_le ha_le hi'
  unfold hang
  have h1 : (Finset.Ico a n).filter (fun m => (T.sib m i).Nonempty ∧
        t * v (T.node a i) ≤ v (T.sib m i)) =
      (Finset.Ico a n).filter (fun m => (T.sib m i').Nonempty ∧
        t * v (T.node a i') ≤ v (T.sib m i')) := by
    apply Finset.filter_congr
    intro m hm
    rw [Finset.mem_Ico] at hm
    rw [hsib m hm.2, hna]
  rw [h1, heq]
  congr 1
  apply Finset.image_congr
  intro m hm
  simp only [Finset.coe_filter, Finset.mem_Ico, Set.mem_ofPred_eq] at hm
  exact hsib m hm.1.2

theorem piece_exits_count_B (hσ : ∀ W, 0 ≤ σ W) {v : Finset ι → ℝ} {ξ CB : ℝ}
    (hB : T.HypB v ξ CB) {t : ℝ} (ht : 0 < t) :
    (((T.exits σ κ a i0).filter (fun E => t * v (T.node a i0) ≤ v E)).card : ℝ)
      ≤ (T.deepSets σ κ a i0).card * (CB * t ^ (-(1 + ξ)) + 2) := by
  classical
  let rep : Finset ι → ℕ × ι := fun Z =>
    if h : ∃ p ∈ T.deepPairs σ κ a i0, T.node p.1 p.2 = Z then Classical.choose h else (0, i0)
  have hrep : ∀ Z ∈ T.deepSets σ κ a i0, rep Z ∈ T.deepPairs σ κ a i0 ∧
      T.node (rep Z).1 (rep Z).2 = Z := by
    intro Z hZ
    have h : ∃ p ∈ T.deepPairs σ κ a i0, T.node p.1 p.2 = Z := by
      simpa [deepSets] using hZ
    simp only [rep, dite_eq_left h]
    exact Classical.choose_spec h
  have hsub : (T.exits σ κ a i0).filter (fun E => t * v (T.node a i0) ≤ v E) ⊆
      (T.deepSets σ κ a i0).biUnion (fun Z => T.hang v a t (rep Z)) := by
    intro E hE
    rw [Finset.mem_filter] at hE
    obtain ⟨p, hp, hEp⟩ := exit_hangs ha haD hE.1 (t := 0) (by rw [zero_mul]; exact hσ E)
    have hpV : p.2 ∈ T.node a i0 :=
      ((mem_segPairs ha haD).mp (Finset.mem_filter.mp hp).1).2.1
    have hEp' : E ∈ T.hang v a t p := by
      unfold hang at hEp ⊢
      rw [Finset.mem_union] at hEp ⊢
      rcases hEp with h | h
      · left
        rw [Finset.mem_image] at h ⊢
        obtain ⟨n, hn, hnE⟩ := h
        rw [Finset.mem_filter] at hn
        refine ⟨n, Finset.mem_filter.mpr ⟨hn.1, hn.2.1, ?_⟩, hnE⟩
        rw [node_start ha haD hpV, hnE]
        exact hE.2
      · right; exact h
    rw [Finset.mem_biUnion]
    have hZ : T.node p.1 p.2 ∈ T.deepSets σ κ a i0 := Finset.mem_image_of_mem _ hp
    refine ⟨_, hZ, ?_⟩
    obtain ⟨h1, h2⟩ := hrep _ hZ
    rw [← piece_hang_congr ha haD v hp h1 h2.symm t]
    exact hEp'
  calc (((T.exits σ κ a i0).filter (fun E => t * v (T.node a i0) ≤ v E)).card : ℝ)
      ≤ ((T.deepSets σ κ a i0).biUnion (fun Z => T.hang v a t (rep Z))).card := by
        exact_mod_cast Finset.card_le_card hsub
    _ ≤ ∑ Z ∈ T.deepSets σ κ a i0, ((T.hang v a t (rep Z)).card : ℝ) := by
        exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ Z ∈ T.deepSets σ κ a i0, (CB * t ^ (-(1 + ξ)) + 2) :=
        Finset.sum_le_sum (fun Z _ => T.hang_card v hB ht _)
    _ = (T.deepSets σ κ a i0).card * (CB * t ^ (-(1 + ξ)) + 2) := by
        rw [Finset.sum_const, nsmul_eq_mul]

theorem piece_drop_nonneg (v : Finset ι → ℝ) (hpos : ∀ n i, 0 < v (T.node n i))
    (hmono : ∀ n i, v (T.node (n + 1) i) ≤ v (T.node n i)) {E : Finset ι}
    (hE : E ∈ T.exits σ κ a i0) : 0 ≤ vdrop v (T.node a i0) E := by
  simp only [exits, Finset.mem_image] at hE
  obtain ⟨j, hj, rfl⟩ := hE
  unfold vdrop exitNode
  rw [← node_start ha haD hj]
  apply Real.log_nonneg
  rw [le_div_iff₀ (hpos _ _), one_mul]
  exact T.piece_anti v hmono j (T.lt_ex σ κ haD).le

theorem piece_sum_q {v : Finset ι → ℝ} (hpos : ∀ n i, 0 < v (T.node n i))
    (hmono : ∀ n i, v (T.node (n + 1) i) ≤ v (T.node n i)) {q₁ CA ρ : ℝ}
    (hA : T.HypA v q₁ CA) (hρ : q₁ < ρ) (hρ0 : 0 < ρ) :
    ∑ E ∈ T.exits σ κ a i0, Real.exp (-(ρ * vdrop v (T.node a i0) E)) ≤
      CA * Real.exp q₁ / (1 - Real.exp (q₁ - ρ)) := by
  have hCA : 0 ≤ CA := by
    have h := hA a i0 ∅ 1 one_pos (by simp) (by simp)
    simpa using h
  have hb := piece_bins (T.exits σ κ a i0) (fun E => vdrop v (T.node a i0) E)
    (fun E hE => piece_drop_nonneg ha haD v hpos hmono hE) hCA le_rfl hρ hρ0 (by
      intro j
      rw [add_zero]
      have hF : ∀ W ∈ (T.exits σ κ a i0).filter
          (fun E => vdrop v (T.node a i0) E < (j : ℝ) + 1),
          T.IsNode W ∧ W ⊆ T.node a i0 ∧
            Real.exp (-((j : ℝ) + 1)) * v (T.node a i0) ≤ v W := by
        intro W hW
        rw [Finset.mem_filter] at hW
        refine ⟨exits_isNode ha haD hW.1, exits_sub ha haD hW.1, ?_⟩
        have hWpos : 0 < v W := by
          obtain ⟨n, i, hni⟩ := exits_isNode ha haD hW.1
          rw [hni]
          exact hpos n i
        exact (piece_drop_lt (hpos a i0) hWpos hW.2).le
      have h := hA a i0 _ (Real.exp (-((j : ℝ) + 1))) (Real.exp_pos _) hF
        ((exits_disjoint ha haD).subset (Finset.coe_subset.mpr (Finset.filter_subset _ _)))
      rw [piece_exp_rpow] at h
      exact h)
  rw [zero_div, add_zero] at hb
  exact hb

theorem piece_gibbs (P : Finset ι → Prop) [DecidablePred P] (w : Finset ι → ℝ) {Z : ℝ}
    (hw : ∀ E ∈ T.exits σ κ a i0, 0 < w E) (hZ : ∑ E ∈ T.exits σ κ a i0, w E ≤ Z) :
    ∑ i ∈ (T.node a i0).filter (fun j => P (T.exitNode σ κ a j)),
        Real.log (((T.node a i0).card : ℝ) / (T.exitNode σ κ a i).card)
      ≤ (T.node a i0).card + ∑ i ∈ (T.node a i0).filter (fun j => P (T.exitNode σ κ a j)),
        Real.log (Z / w (T.exitNode σ κ a i)) := by
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ, Ψ = (T.node a i0).filter (fun j => P (T.exitNode σ κ a j)) := ⟨_, rfl⟩
  rw [← hΨ]
  have hVpos : (0 : ℝ) < (T.node a i0).card := by exact_mod_cast T.node_card_pos a i0
  rcases Ψ.eq_empty_or_nonempty with he | ⟨i1, hi1⟩
  · rw [he, Finset.sum_empty, Finset.sum_empty]; linarith
  have hΨV : Ψ ⊆ T.node a i0 := by rw [hΨ]; exact Finset.filter_subset _ _
  have hmemX : ∀ i ∈ T.node a i0, T.exitNode σ κ a i ∈ T.exits σ κ a i0 :=
    fun i hi => Finset.mem_image_of_mem _ hi
  have hZpos : 0 < Z := by
    have h1 : w (T.exitNode σ κ a i1) ≤ ∑ E ∈ T.exits σ κ a i0, w E :=
      Finset.single_le_sum (fun E hE => (hw E hE).le) (hmemX i1 (hΨV hi1))
    linarith [hw _ (hmemX i1 (hΨV hi1))]
  have hfib : ∀ i ∈ Ψ, Ψ.filter (fun j => T.exitNode σ κ a j = T.exitNode σ κ a i) =
      T.exitNode σ κ a i := by
    intro i hi
    ext j
    rw [Finset.mem_filter]
    constructor
    · rintro ⟨_, hj⟩
      rw [← hj]; exact mem_exitNode ha haD j
    · intro hj
      have he := exitNode_eq ha haD hj
      refine ⟨?_, he⟩
      rw [hΨ, Finset.mem_filter] at hi ⊢
      exact ⟨exitNode_sub ha haD hi.1 hj, by rw [he]; exact hi.2⟩
  have hg := gibbs_fiber Ψ (T.exitNode σ κ a) (fun E => w E / Z)
    (fun f hf => div_pos (hw _ (hmemX f (hΨV hf))) hZpos)
    (by
      rw [← Finset.sum_div, div_le_one hZpos]
      refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun E hE _ => (hw E hE).le)) hZ
      intro E hE
      rw [Finset.mem_image] at hE
      obtain ⟨i, hi, rfl⟩ := hE
      exact hmemX i (hΨV hi))
  have hΨpos : (0 : ℝ) < Ψ.card := by exact_mod_cast Finset.card_pos.mpr ⟨i1, hi1⟩
  have hg' : ∑ f ∈ Ψ, Real.log ((Ψ.card : ℝ) / (T.exitNode σ κ a f).card) ≤
      ∑ f ∈ Ψ, Real.log (Z / w (T.exitNode σ κ a f)) := by
    calc ∑ f ∈ Ψ, Real.log ((Ψ.card : ℝ) / (T.exitNode σ κ a f).card)
        = ∑ f ∈ Ψ, Real.log ((Ψ.card : ℝ) /
            (Ψ.filter (fun g => T.exitNode σ κ a g = T.exitNode σ κ a f)).card) :=
          Finset.sum_congr rfl (fun f hf => by rw [hfib f hf])
      _ ≤ ∑ f ∈ Ψ, Real.log (1 / (w (T.exitNode σ κ a f) / Z)) := hg
      _ = ∑ f ∈ Ψ, Real.log (Z / w (T.exitNode σ κ a f)) :=
          Finset.sum_congr rfl (fun f _ => by rw [one_div_div])
  have hsplit : ∀ f ∈ Ψ, Real.log (((T.node a i0).card : ℝ) / (T.exitNode σ κ a f).card) =
      Real.log (((T.node a i0).card : ℝ) / Ψ.card) +
        Real.log ((Ψ.card : ℝ) / (T.exitNode σ κ a f).card) := by
    intro f _
    have hE : (0 : ℝ) < (T.exitNode σ κ a f).card := by
      exact_mod_cast Finset.card_pos.mpr ⟨f, mem_exitNode ha haD f⟩
    rw [← Real.log_mul (div_pos hVpos hΨpos).ne' (div_pos hΨpos hE).ne', div_mul_div_comm,
      mul_comm ((T.node a i0).card : ℝ) (Ψ.card : ℝ), mul_div_mul_left _ _ hΨpos.ne']
  have hlog : (Ψ.card : ℝ) * Real.log (((T.node a i0).card : ℝ) / Ψ.card) ≤
      (T.node a i0).card := by
    have h1 := Real.log_le_sub_one_of_pos (div_pos hVpos hΨpos)
    have h2 := mul_le_mul_of_nonneg_left h1 hΨpos.le
    have h3 : (Ψ.card : ℝ) * (((T.node a i0).card : ℝ) / Ψ.card - 1) =
        (T.node a i0).card - Ψ.card := by
      rw [mul_sub, mul_div_assoc', mul_div_cancel_left₀ _ hΨpos.ne', mul_one]
    linarith
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  linarith

end start

section card

variable {T} {κ : ℝ} {a : ℕ} {i0 : ι} (ha : T.st pcard κ i0 a = a) (haD : a < T.D)
include ha haD

theorem piece_deep_card (hκ : 0 < κ) :
    ((T.deepSets pcard κ a i0).card : ℝ) ≤ Real.exp κ := by
  have hV : (0 : ℝ) < (T.node a i0).card := by exact_mod_cast T.node_card_pos a i0
  have hW : ∀ W ∈ T.deepSets pcard κ a i0,
      Real.exp (-κ) * (T.node a i0).card < W.card ∧ W ⊆ T.node a i0 := by
    intro W hW
    simp only [deepSets, Finset.mem_image] at hW
    obtain ⟨p, hp, rfl⟩ := hW
    have hp' : p ∈ T.segPairs pcard κ a i0 := (Finset.mem_filter.mp hp).1
    have hp'' := (mem_segPairs ha haD).mp hp'
    refine ⟨seg_value_pair ha haD hκ hV hp', ?_⟩
    rw [← node_start ha haD hp''.2.1]
    exact T.node_mono hp''.2.2.1 _
  have hsum : ∑ W ∈ T.deepSets pcard κ a i0, (W.card : ℝ) ≤ (T.node a i0).card := by
    have h1 := Finset.card_biUnion (s := T.deepSets pcard κ a i0) (t := id)
      (deepSets_disjoint ha haD)
    have h2 : (T.deepSets pcard κ a i0).biUnion id ⊆ T.node a i0 := by
      intro x hx
      rw [Finset.mem_biUnion] at hx
      obtain ⟨W, hW', hx⟩ := hx
      exact (hW W hW').2 hx
    have h3 := Finset.card_le_card h2
    rw [h1] at h3
    exact_mod_cast h3
  have hlow : ∑ W ∈ T.deepSets pcard κ a i0, Real.exp (-κ) * ((T.node a i0).card : ℝ)
      ≤ ∑ W ∈ T.deepSets pcard κ a i0, (W.card : ℝ) :=
    Finset.sum_le_sum (fun W hW' => (hW W hW').1.le)
  rw [Finset.sum_const, nsmul_eq_mul] at hlow
  have h4 : ((T.deepSets pcard κ a i0).card : ℝ) * Real.exp (-κ) ≤ 1 := by
    have h := hlow.trans hsum
    by_contra hc
    push Not at hc
    have := mul_lt_mul_of_pos_right hc hV
    linarith
  have he : Real.exp (-κ) * Real.exp κ = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  calc ((T.deepSets pcard κ a i0).card : ℝ)
      = (T.deepSets pcard κ a i0).card * Real.exp (-κ) * Real.exp κ := by
        rw [mul_assoc, he, mul_one]
    _ ≤ 1 * Real.exp κ := mul_le_mul_of_nonneg_right h4 (Real.exp_pos _).le
    _ = Real.exp κ := one_mul _

theorem piece_sum_r {v : Finset ι → ℝ} (hpos : ∀ n i, 0 < v (T.node n i))
    (hmono : ∀ n i, v (T.node (n + 1) i) ≤ v (T.node n i)) {ξ CB ρ : ℝ}
    (hB : T.HypB v ξ CB) (hρ : 1 + ξ < ρ) (hρ0 : 0 < ρ) (hκ : 0 < κ) :
    ∑ E ∈ T.exits pcard κ a i0, Real.exp (-(ρ * vdrop v (T.node a i0) E)) ≤
      Real.exp κ * CB * Real.exp (1 + ξ) / (1 - Real.exp (1 + ξ - ρ)) +
        2 * Real.exp κ / (1 - Real.exp (-ρ)) := by
  have hCB : 0 ≤ CB := by
    have := hB a i0 a 1 one_pos
    simpa using this
  refine piece_bins (T.exits pcard κ a i0) (fun E => vdrop v (T.node a i0) E)
    (fun E hE => piece_drop_nonneg ha haD v hpos hmono hE)
    (mul_nonneg (Real.exp_pos _).le hCB) (by positivity) hρ hρ0 ?_
  intro j
  have hD := piece_deep_card ha haD hκ
  have hc := piece_exits_count_B ha haD (fun W => by unfold pcard; positivity) hB
    (Real.exp_pos (-((j : ℝ) + 1)))
  rw [piece_exp_rpow] at hc
  have hsub : (T.exits pcard κ a i0).filter (fun E => vdrop v (T.node a i0) E < (j : ℝ) + 1) ⊆
      (T.exits pcard κ a i0).filter
        (fun E => Real.exp (-((j : ℝ) + 1)) * v (T.node a i0) ≤ v E) := by
    intro E hE
    rw [Finset.mem_filter] at hE ⊢
    refine ⟨hE.1, ?_⟩
    have hEpos : 0 < v E := by
      obtain ⟨n, i, rfl⟩ := exits_isNode ha haD hE.1
      exact hpos n i
    exact (piece_drop_lt (hpos a i0) hEpos hE.2).le
  have h1 : (((T.exits pcard κ a i0).filter
      (fun E => vdrop v (T.node a i0) E < (j : ℝ) + 1)).card : ℝ) ≤
      (T.deepSets pcard κ a i0).card * (CB * Real.exp ((1 + ξ) * ((j : ℝ) + 1)) + 2) :=
    le_trans (by exact_mod_cast Finset.card_le_card hsub) hc
  have hX : 0 ≤ CB * Real.exp ((1 + ξ) * ((j : ℝ) + 1)) + 2 :=
    add_nonneg (mul_nonneg hCB (Real.exp_pos _).le) (by norm_num)
  calc _ ≤ _ := h1
    _ ≤ Real.exp κ * (CB * Real.exp ((1 + ξ) * ((j : ℝ) + 1)) + 2) :=
        mul_le_mul_of_nonneg_right hD hX
    _ = Real.exp κ * CB * Real.exp ((1 + ξ) * ((j : ℝ) + 1)) + 2 * Real.exp κ := by ring

theorem piece_seg {v : Finset ι → ℝ} {l q r Zq Zr : ℝ} (hr : 0 < r) (hq : 0 ≤ q)
    (hZq1 : 1 ≤ Zq) (hZr1 : 1 ≤ Zr)
    (hZq : ∑ E ∈ T.exits pcard κ a i0, Real.exp (-(q * vdrop v (T.node a i0) E)) ≤ Zq)
    (hZr : ∑ E ∈ T.exits pcard κ a i0, Real.exp (-(r * vdrop v (T.node a i0) E)) ≤ Zr) :
    ∑ i ∈ T.node a i0, (T.pJ κ i a + (q / r - 1) * (if T.pA κ l i a then T.pJ κ i a else 0))
      ≤ ∑ i ∈ T.node a i0, ((1 + q / r) + Real.log Zq + q * T.pu v κ i a
          + (if T.pA κ l i a then q / r * Real.log Zr else 0)) := by
  have hc0 : 0 ≤ q / r := div_nonneg hq hr.le
  have hcr : q / r * r = q := div_mul_cancel₀ q hr.ne'
  have hlZq : 0 ≤ Real.log Zq := Real.log_nonneg hZq1
  have hZq0 : 0 < Zq := by linarith
  have hZr0 : 0 < Zr := by linarith
  have hLog : ∀ {Z : ℝ}, 0 < Z → ∀ ρ x : ℝ,
      Real.log (Z / Real.exp (-(ρ * x))) = Real.log Z + ρ * x := by
    intro Z hZ ρ x
    rw [Real.log_div hZ.ne' (Real.exp_pos _).ne', Real.log_exp]
    ring
  have hnode : ∀ i ∈ T.node a i0, T.node a i = T.node a i0 := fun i hi => node_start ha haD hi
  have hPA : ∀ i ∈ T.node a i0, (T.pA κ l i a ↔
      ((T.exitNode pcard κ a i).card : ℝ) < l * (T.node a i0).card) := by
    intro i hi
    unfold pA
    rw [hnode i hi]
  have hJ : ∀ i ∈ T.node a i0, T.pJ κ i a =
      Real.log (((T.node a i0).card : ℝ) / (T.exitNode pcard κ a i).card) := by
    intro i hi
    unfold pJ
    rw [hnode i hi]
  have hU : ∀ i ∈ T.node a i0,
      T.pu v κ i a = vdrop v (T.node a i0) (T.exitNode pcard κ a i) := by
    intro i hi
    unfold pu
    rw [hnode i hi]
  have GA := piece_gibbs ha haD (fun E : Finset ι => (E.card : ℝ) < l * (T.node a i0).card)
    (fun E => Real.exp (-(r * vdrop v (T.node a i0) E))) (fun E _ => Real.exp_pos _) hZr
  have GB := piece_gibbs ha haD
    (fun E : Finset ι => ¬ ((E.card : ℝ) < l * (T.node a i0).card))
    (fun E => Real.exp (-(q * vdrop v (T.node a i0) E))) (fun E _ => Real.exp_pos _) hZq
  rw [Finset.sum_filter, Finset.sum_filter] at GA GB
  calc ∑ i ∈ T.node a i0, (T.pJ κ i a + (q / r - 1) * (if T.pA κ l i a then T.pJ κ i a else 0))
      = ∑ i ∈ T.node a i0,
          (if ¬ (((T.exitNode pcard κ a i).card : ℝ) < l * (T.node a i0).card)
            then Real.log (((T.node a i0).card : ℝ) / (T.exitNode pcard κ a i).card) else 0)
        + q / r * ∑ i ∈ T.node a i0,
          (if ((T.exitNode pcard κ a i).card : ℝ) < l * (T.node a i0).card
            then Real.log (((T.node a i0).card : ℝ) / (T.exitNode pcard κ a i).card) else 0) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i hi
        rw [hJ i hi]
        by_cases h : ((T.exitNode pcard κ a i).card : ℝ) < l * (T.node a i0).card
        · rw [ite_eq_left ((hPA i hi).mpr h), ite_eq_right (not_not.mpr h), ite_eq_left h]
          ring
        · rw [ite_eq_right (fun h' => h ((hPA i hi).mp h')), ite_eq_left h, ite_eq_right h]
          ring
    _ ≤ _ := add_le_add GB (mul_le_mul_of_nonneg_left GA hc0)
    _ = ∑ i ∈ T.node a i0, ((1 + q / r)
          + (if ¬ (((T.exitNode pcard κ a i).card : ℝ) < l * (T.node a i0).card) then
              Real.log (Zq / Real.exp (-(q * vdrop v (T.node a i0) (T.exitNode pcard κ a i))))
              else 0)
          + q / r * (if ((T.exitNode pcard κ a i).card : ℝ) < l * (T.node a i0).card then
              Real.log (Zr / Real.exp (-(r * vdrop v (T.node a i0) (T.exitNode pcard κ a i))))
              else 0)) := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
          ← Finset.mul_sum]
        ring
    _ ≤ _ := by
        apply Finset.sum_le_sum
        intro i hi
        rw [hU i hi, hLog hZq0, hLog hZr0]
        by_cases h : ((T.exitNode pcard κ a i).card : ℝ) < l * (T.node a i0).card
        · rw [ite_eq_right (not_not.mpr h), ite_eq_left h, ite_eq_left ((hPA i hi).mpr h)]
          have h1 : q / r * (r * vdrop v (T.node a i0) (T.exitNode pcard κ a i)) =
              q * vdrop v (T.node a i0) (T.exitNode pcard κ a i) := by
            rw [← mul_assoc, hcr]
          linarith
        · rw [ite_eq_left h, ite_eq_right h, ite_eq_right (fun h' => h ((hPA i hi).mp h'))]
          linarith

end card

theorem piece_sumJ (κ : ℝ) (i : ι) :
    ∑ a ∈ T.starts pcard κ i, T.pJ κ i a = Real.log (Fintype.card ι) := by
  rw [← T.sum_inc i, T.sum_by_starts pcard κ i]
  apply Finset.sum_congr rfl
  intro a ha
  unfold pJ
  rw [T.seg_inc pcard κ i (T.start_mem pcard κ ha).2]

theorem piece_pJ_nonneg (κ : ℝ) (i : ι) {a : ℕ} (haD : a < T.D) : 0 ≤ T.pJ κ i a := by
  unfold pJ exitNode
  apply Real.log_nonneg
  rw [le_div_iff₀ (by exact_mod_cast T.node_card_pos _ _), one_mul]
  exact_mod_cast Finset.card_le_card (T.node_mono (T.lt_ex pcard κ haD).le i)

theorem piece_pH_nonneg (κ l : ℝ) : 0 ≤ T.pH κ l := by
  unfold pH
  apply Finset.sum_nonneg
  intro i _
  apply Finset.sum_nonneg
  intro a ha
  split_ifs
  · exact T.piece_pJ_nonneg κ i (T.start_mem pcard κ ha).2
  · exact le_rfl

theorem piece_sum_pu {v : Finset ι → ℝ} {b κ : ℝ} (hb : 0 < b)
    (hs2b : ∀ n i, 2 * b ≤ v (T.node n i)) (_hmono : ∀ n i, v (T.node (n + 1) i) ≤ v (T.node n i))
    (hroot : v Finset.univ ≤ 1) (i : ι) :
    ∑ a ∈ T.starts pcard κ i, T.pu v κ i a ≤ Real.log (1 / (2 * b)) := by
  have hpos : ∀ n i, 0 < v (T.node n i) := fun n i => by linarith [hs2b n i]
  have h1 : ∀ a ∈ T.starts pcard κ i, T.pu v κ i a = ∑ n ∈ Finset.Ico a (T.ex pcard κ i a),
      (Real.log (v (T.node n i)) - Real.log (v (T.node (n + 1) i))) := by
    intro a ha
    rw [piece_telescope (fun n => Real.log (v (T.node n i)))
      (T.lt_ex pcard κ (T.start_mem pcard κ ha).2).le]
    unfold pu vdrop exitNode
    rw [Real.log_div (hpos _ _).ne' (hpos _ _).ne']
  rw [Finset.sum_congr rfl h1, ← T.sum_by_starts pcard κ i,
    Finset.sum_range_sub' (fun n => Real.log (v (T.node n i))),
    ← Real.log_div (hpos _ _).ne' (hpos _ _).ne']
  apply Real.log_le_log (div_pos (hpos _ _) (hpos _ _))
  rw [div_le_div_iff₀ (hpos _ _) (by linarith), T.node_zero]
  have := hs2b T.D i
  have h0 : 0 < v (T.node 0 i) := hpos 0 i
  rw [T.node_zero] at h0
  nlinarith

theorem piece_total {v : Finset ι → ℝ} {b κ l q r Zq Zr : ℝ} (hb : 0 < b)
    (hs2b : ∀ n i, 2 * b ≤ v (T.node n i)) (hmono : ∀ n i, v (T.node (n + 1) i) ≤ v (T.node n i))
    (hroot : v Finset.univ ≤ 1) (hr : 0 < r) (hq : 0 ≤ q) (hZq1 : 1 ≤ Zq) (hZr1 : 1 ≤ Zr)
    (hZq : ∀ a i0, T.st pcard κ i0 a = a → a < T.D →
      ∑ E ∈ T.exits pcard κ a i0, Real.exp (-(q * vdrop v (T.node a i0) E)) ≤ Zq)
    (hZr : ∀ a i0, T.st pcard κ i0 a = a → a < T.D →
      ∑ E ∈ T.exits pcard κ a i0, Real.exp (-(r * vdrop v (T.node a i0) E)) ≤ Zr) :
    (Fintype.card ι : ℝ) * Real.log (Fintype.card ι) + (q / r - 1) * T.pH κ l
      ≤ ∑ i, (((T.starts pcard κ i).card : ℝ) * (1 + q / r + Real.log Zq)
          + q * Real.log (1 / (2 * b))
          + q / r * Real.log Zr * (((T.starts pcard κ i).filter
              (fun a => T.pA κ l i a)).card : ℝ)) := by
  have hL := T.lift_starts pcard κ
    (fun i a => T.pJ κ i a + (q / r - 1) * (if T.pA κ l i a then T.pJ κ i a else 0))
    (fun i a => (1 + q / r) + Real.log Zq + q * T.pu v κ i a
      + (if T.pA κ l i a then q / r * Real.log Zr else 0))
    (fun a i0 ha haD => piece_seg ha haD hr hq hZq1 hZr1 (hZq a i0 ha haD) (hZr a i0 ha haD))
  have e1 : ∀ i, ∑ a ∈ T.starts pcard κ i,
      (T.pJ κ i a + (q / r - 1) * (if T.pA κ l i a then T.pJ κ i a else 0))
      = Real.log (Fintype.card ι) + (q / r - 1) *
        ∑ a ∈ T.starts pcard κ i, (if T.pA κ l i a then T.pJ κ i a else 0) := by
    intro i
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, T.piece_sumJ κ i]
  have e2 : ∑ i, ∑ a ∈ T.starts pcard κ i,
      (T.pJ κ i a + (q / r - 1) * (if T.pA κ l i a then T.pJ κ i a else 0))
      = (Fintype.card ι : ℝ) * Real.log (Fintype.card ι) + (q / r - 1) * T.pH κ l := by
    unfold pH
    rw [Finset.sum_congr rfl (fun i _ => e1 i), Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← e2]
  refine le_trans hL (Finset.sum_le_sum fun i _ => ?_)
  change ∑ a ∈ T.starts pcard κ i, ((1 + q / r) + Real.log Zq + q * T.pu v κ i a
      + (if T.pA κ l i a then q / r * Real.log Zr else 0)) ≤ _
  have h1 : ∑ a ∈ T.starts pcard κ i, ((1 + q / r) + Real.log Zq + q * T.pu v κ i a
      + (if T.pA κ l i a then q / r * Real.log Zr else 0))
      = ((T.starts pcard κ i).card : ℝ) * (1 + q / r + Real.log Zq)
        + q * ∑ a ∈ T.starts pcard κ i, T.pu v κ i a
        + q / r * Real.log Zr *
          (((T.starts pcard κ i).filter (fun a => T.pA κ l i a)).card : ℝ) := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_filter,
      Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
    ring
  rw [h1]
  have h2 := mul_le_mul_of_nonneg_left (T.piece_sum_pu (κ := κ) hb hs2b hmono hroot i) hq
  linarith

theorem piece_split (n : ℕ) (i1 : ι) (F : Finset ι → ℝ) :
    ∑ i ∈ T.node n i1, F (T.node (n + 1) i) =
      ((T.node (n + 1) i1).card : ℝ) * F (T.node (n + 1) i1) +
        ((T.sib n i1).card : ℝ) * F (T.sib n i1) := by
  rw [← Finset.sum_filter_add_sum_filter_not (T.node n i1) (fun i => i ∈ T.node (n + 1) i1)]
  have hf1 : (T.node n i1).filter (fun i => i ∈ T.node (n + 1) i1) = T.node (n + 1) i1 := by
    ext j
    rw [Finset.mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨T.node_succ_sub n i1 h, h⟩⟩
  have hf2 : (T.node n i1).filter (fun i => i ∉ T.node (n + 1) i1) = T.sib n i1 := by
    ext j
    rw [Finset.mem_filter, sib, Finset.mem_sdiff]
  have s1 : ∑ i ∈ T.node (n + 1) i1, F (T.node (n + 1) i) =
      ∑ i ∈ T.node (n + 1) i1, F (T.node (n + 1) i1) :=
    Finset.sum_congr rfl (fun i hi => by rw [T.node_eq _ _ _ hi])
  have s2 : ∑ i ∈ T.sib n i1, F (T.node (n + 1) i) = ∑ i ∈ T.sib n i1, F (T.sib n i1) :=
    Finset.sum_congr rfl (fun i hi => by rw [T.sib_eq_node hi])
  rw [hf1, hf2, s1, s2, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]

theorem piece_rare_node {l : ℝ} (hl1 : l ≤ Real.exp (-1)) (n : ℕ) (i1 : ι) :
    ∑ i ∈ T.node n i1, (if T.rare l n i then T.inc n i else 0)
      ≤ ∑ i ∈ T.node n i1, 2 * (if ((T.node (n + 1) i).card : ℝ) < l * (T.node n i).card
          then T.inc n i else 0) := by
  have hW : (0 : ℝ) < (T.node n i1).card := by exact_mod_cast T.node_card_pos n i1
  have hcard : ((T.node (n + 1) i1).card : ℝ) + (T.sib n i1).card = (T.node n i1).card := by
    have h := Finset.card_sdiff_add_card_eq_card (T.node_succ_sub n i1)
    rw [add_comm]
    exact_mod_cast h
  have eL : ∑ i ∈ T.node n i1, (if T.rare l n i then T.inc n i else 0) =
      ∑ i ∈ T.node n i1, (if T.rare l n i1 then
        Real.log (((T.node n i1).card : ℝ) / (T.node (n + 1) i).card) else 0) := by
    apply Finset.sum_congr rfl
    intro i hi
    unfold inc
    rw [T.node_eq _ _ _ hi]
    by_cases hr : T.rare l n i1
    · rw [ite_eq_left ((T.rare_congr hi).mpr hr), ite_eq_left hr]
    · rw [ite_eq_right (fun h => hr ((T.rare_congr hi).mp h)), ite_eq_right hr]
  have eR : ∑ i ∈ T.node n i1, 2 * (if ((T.node (n + 1) i).card : ℝ) < l * (T.node n i).card
        then T.inc n i else 0) =
      ∑ i ∈ T.node n i1, 2 * (if ((T.node (n + 1) i).card : ℝ) < l * (T.node n i1).card then
        Real.log (((T.node n i1).card : ℝ) / (T.node (n + 1) i).card) else 0) := by
    apply Finset.sum_congr rfl
    intro i hi
    unfold inc
    rw [T.node_eq _ _ _ hi]
  have hL := T.piece_split n i1 (fun C => if T.rare l n i1 then
      Real.log (((T.node n i1).card : ℝ) / C.card) else 0)
  have hR := T.piece_split n i1 (fun C => 2 * (if (C.card : ℝ) < l * (T.node n i1).card then
      Real.log (((T.node n i1).card : ℝ) / C.card) else 0))
  beta_reduce at hL hR
  rw [eL, eR, hL, hR]
  have hC1 : ((T.node (n + 1) i1).card : ℝ) ≤ (T.node n i1).card := by
    exact_mod_cast Finset.card_le_card (T.node_succ_sub n i1)
  have hC2 : ((T.sib n i1).card : ℝ) ≤ (T.node n i1).card := by
    exact_mod_cast Finset.card_le_card (T.sib_subset n i1)
  by_cases hr : T.rare l n i1
  · rw [ite_eq_left hr, ite_eq_left hr]
    exact piece_fork (Nat.cast_nonneg _) (Nat.cast_nonneg _) hcard hW hl1 hr
  · rw [ite_eq_right hr, ite_eq_right hr, mul_zero, mul_zero, add_zero]
    exact add_nonneg (piece_fork_nonneg (Nat.cast_nonneg _) hC1)
      (piece_fork_nonneg (Nat.cast_nonneg _) hC2)

theorem piece_rare_le {l : ℝ} (hl1 : l ≤ Real.exp (-1)) :
    T.rareSum l ≤ ∑ i, ∑ n ∈ Finset.range T.D,
      2 * (if ((T.node (n + 1) i).card : ℝ) < l * (T.node n i).card then T.inc n i else 0) := by
  unfold rareSum
  rw [Finset.sum_comm]
  refine le_of_le_of_eq (Finset.sum_le_sum fun n _ => ?_) Finset.sum_comm
  rw [T.sum_group (n := n) Finset.univ (fun _ _ _ _ => Finset.mem_univ _),
    T.sum_group (n := n) Finset.univ (fun _ _ _ _ => Finset.mem_univ _)]
  apply Finset.sum_le_sum
  intro W hW
  obtain ⟨i1, _, rfl⟩ := Finset.mem_image.mp hW
  exact T.piece_rare_node hl1 n i1

theorem piece_rare_leaf {l κ : ℝ} (hlκ : l ≤ Real.exp (-κ)) (hl0 : 0 ≤ l) (i : ι) :
    ∑ n ∈ Finset.range T.D,
        2 * (if ((T.node (n + 1) i).card : ℝ) < l * (T.node n i).card then T.inc n i else 0)
      ≤ 2 * ∑ a ∈ T.starts pcard κ i, (if T.pA κ l i a then T.pJ κ i a else 0) := by
  rw [T.sum_by_starts pcard κ i, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro a ha
  obtain ⟨hst, haD⟩ := T.start_mem pcard κ ha
  have hinc : ∀ n, 0 ≤ T.inc n i := by
    intro n
    unfold inc
    apply Real.log_nonneg
    rw [le_div_iff₀ (by exact_mod_cast T.node_card_pos (n + 1) i), one_mul]
    exact_mod_cast Finset.card_le_card (T.node_succ_sub n i)
  by_cases hA : T.pA κ l i a
  · rw [ite_eq_left hA]
    have hJ : T.pJ κ i a = ∑ n ∈ Finset.Ico a (T.ex pcard κ i a), T.inc n i := by
      unfold pJ
      rw [T.seg_inc pcard κ i haD]
    rw [hJ, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro n _
    split_ifs
    · exact le_rfl
    · have := hinc n; linarith
  · rw [ite_eq_right hA, mul_zero]
    apply le_of_eq
    apply Finset.sum_eq_zero
    intro n hn
    rw [Finset.mem_Ico] at hn
    obtain ⟨hn1, hn2⟩ := hn
    rw [ite_eq_right, mul_zero]
    intro hc
    apply hA
    have hsn : T.st pcard κ i n = a := T.st_in_seg pcard κ hst haD n hn1 hn2
    have hna : ((T.node n i).card : ℝ) ≤ (T.node a i).card := by
      exact_mod_cast Finset.card_le_card (T.node_mono hn1 i)
    have hlt : ((T.node (n + 1) i).card : ℝ) < l * (T.node a i).card :=
      lt_of_lt_of_le hc (mul_le_mul_of_nonneg_left hna hl0)
    have hcond : pcard (T.node (n + 1) i) ≤
        Real.exp (-κ) * pcard (T.node (T.st pcard κ i n) i) := by
      rw [hsn]
      unfold pcard
      have := mul_le_mul_of_nonneg_right hlκ
        (Nat.cast_nonneg (T.node a i).card : (0 : ℝ) ≤ (T.node a i).card)
      linarith
    have hjump : T.st pcard κ i (n + 1) = n + 1 := by
      rw [T.st_succ, ite_eq_left (Or.inr hcond)]
    have hex : T.ex pcard κ i a = n + 1 :=
      le_antisymm (T.ex_min pcard κ haD (by omega) hjump) (by omega)
    unfold pA exitNode
    rw [hex]
    exact hlt

theorem piece_rare_pH {κ l : ℝ} (hl0 : 0 ≤ l) (hl1 : l ≤ Real.exp (-1))
    (hlκ : l ≤ Real.exp (-κ)) : T.rareSum l ≤ 2 * T.pH κ l := by
  refine (T.piece_rare_le hl1).trans ?_
  unfold pH
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => T.piece_rare_leaf hlκ hl0 i

theorem piece_countA {κ l M : ℝ} (hl : l = Real.exp (-M)) (i : ι) :
    M * (((T.starts pcard κ i).filter (fun a => T.pA κ l i a)).card : ℝ) ≤
      Real.log (Fintype.card ι) := by
  rw [← T.piece_sumJ κ i]
  calc M * (((T.starts pcard κ i).filter (fun a => T.pA κ l i a)).card : ℝ)
      = ∑ a ∈ (T.starts pcard κ i).filter (fun a => T.pA κ l i a), M := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ a ∈ (T.starts pcard κ i).filter (fun a => T.pA κ l i a), T.pJ κ i a := by
        apply Finset.sum_le_sum
        intro a ha
        rw [Finset.mem_filter] at ha
        have hA := ha.2
        unfold pA at hA
        unfold pJ
        have hE : (0 : ℝ) < (T.exitNode pcard κ a i).card := by
          exact_mod_cast Finset.card_pos.mpr ⟨i, T.mem_node _ _⟩
        rw [Real.le_log_iff_exp_le (div_pos (by exact_mod_cast T.node_card_pos a i) hE),
          le_div_iff₀ hE]
        rw [hl] at hA
        have := mul_lt_mul_of_pos_left hA (Real.exp_pos M)
        rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at this
        linarith
    _ ≤ ∑ a ∈ T.starts pcard κ i, T.pJ κ i a :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun a ha _ => T.piece_pJ_nonneg κ i (T.start_mem pcard κ ha).2)

theorem rep_rare_small (p : ℝ) (hp : 1 < p) (CA CB : ℝ → ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ l : ℝ, 0 < l ∧ l ≤ 1 ∧ ∃ δ : ℝ, 0 < δ ∧ ∃ L0 : ℝ, ∀ {ι : Type} [Fintype ι] [DecidableEq ι]
      (T : NodeTree ι) (s : Finset ι → ℝ) (b : ℝ), 0 < b → (∀ n i, 2 * b ≤ s (T.node n i)) →
      (∀ n i, s (T.node (n + 1) i) ≤ s (T.node n i)) → s Finset.univ ≤ 1 →
      (∀ q, p < q → T.HypA s q (CA q)) → (∀ ξ, 0 < ξ → T.HypB s ξ (CB ξ)) →
      Real.log (1 / b) ≤ (1 / p + δ) * Real.log (Fintype.card ι) →
      L0 ≤ Real.log (Fintype.card ι) →
      T.rareSum l ≤ η * ((Fintype.card ι : ℝ) * Real.log (Fintype.card ι)) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  obtain ⟨d, hd⟩ : ∃ d, d = 1 / p := ⟨_, rfl⟩
  obtain ⟨r, hr_def⟩ : ∃ r, r = (p + 1) / 2 := ⟨_, rfl⟩
  have hr1 : 1 < r := by rw [hr_def]; linarith only [hp]
  have hr0 : 0 < r := zero_lt_one.trans hr1
  obtain ⟨γ, hγ_def⟩ : ∃ γ, γ = p / r - 1 := ⟨_, rfl⟩
  have hγ : 0 < γ := by
    rw [hγ_def, sub_pos, lt_div_iff₀ hr0]
    rw [hr_def]; linarith only [hp]
  obtain ⟨θ, hθ_def⟩ : ∃ θ, θ = η * γ / 10 := ⟨_, rfl⟩
  have hθ : 0 < θ := by rw [hθ_def]; positivity
  obtain ⟨ε, hε_def⟩ : ∃ ε, ε = min 1 (θ * p / 2) := ⟨_, rfl⟩
  have hε : 0 < ε := by rw [hε_def]; exact lt_min one_pos (by positivity)
  have hε2 : 2 * ε ≤ θ * p := by
    have h := min_le_right 1 (θ * p / 2)
    rw [← hε_def] at h
    linarith only [h]
  obtain ⟨q₁, hq₁⟩ : ∃ q₁, q₁ = p + ε := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = p + 2 * ε := ⟨_, rfl⟩
  have hpq₁ : p < q₁ := by linarith only [hq₁, hε]
  have hq₁q : q₁ < q := by linarith only [hq₁, hq, hε]
  have hq0 : 0 < q := hp0.trans (hpq₁.trans hq₁q)
  obtain ⟨Zq, hZq_def⟩ : ∃ Zq, Zq = max 1 (|CA q₁| * Real.exp q₁ / (1 - Real.exp (q₁ - q))) :=
    ⟨_, rfl⟩
  have hZq1 : 1 ≤ Zq := by rw [hZq_def]; exact le_max_left _ _
  obtain ⟨Kq, hKq_def⟩ : ∃ Kq, Kq = 1 + q / r + Real.log Zq := ⟨_, rfl⟩
  obtain ⟨κ, hκ_def⟩ : ∃ κ, κ = max 1 (Kq / θ) := ⟨_, rfl⟩
  have hκ1 : 1 ≤ κ := by rw [hκ_def]; exact le_max_left _ _
  have hκ : 0 < κ := zero_lt_one.trans_le hκ1
  have hKqκ : Kq ≤ θ * κ := by
    have h := le_max_right 1 (Kq / θ)
    rw [← hκ_def, div_le_iff₀ hθ] at h
    rwa [mul_comm] at h
  obtain ⟨ξ, hξ_def⟩ : ∃ ξ, ξ = (r - 1) / 2 := ⟨_, rfl⟩
  have hξ0 : 0 < ξ := by rw [hξ_def]; linarith only [hr1]
  have hξr : 1 + ξ < r := by rw [hξ_def]; linarith only [hr1]
  obtain ⟨Zr, hZr_def⟩ : ∃ Zr, Zr = max 1 (Real.exp κ * |CB ξ| * Real.exp (1 + ξ) /
      (1 - Real.exp (1 + ξ - r)) + 2 * Real.exp κ / (1 - Real.exp (-r))) := ⟨_, rfl⟩
  have hZr1 : 1 ≤ Zr := by rw [hZr_def]; exact le_max_left _ _
  obtain ⟨Kr, hKr_def⟩ : ∃ Kr, Kr = q / r * Real.log Zr := ⟨_, rfl⟩
  obtain ⟨M, hM_def⟩ : ∃ M, M = max κ (Kr / θ) := ⟨_, rfl⟩
  have hMκ : κ ≤ M := by rw [hM_def]; exact le_max_left _ _
  have hKrM : Kr ≤ θ * M := by
    have h := le_max_right κ (Kr / θ)
    rw [← hM_def, div_le_iff₀ hθ] at h
    rwa [mul_comm] at h
  obtain ⟨l, hl_def⟩ : ∃ l, l = Real.exp (-M) := ⟨_, rfl⟩
  have hl0 : 0 < l := by rw [hl_def]; exact Real.exp_pos _
  have hle : l ≤ Real.exp (-1) := by
    rw [hl_def]
    exact Real.exp_le_exp.mpr (neg_le_neg (hκ1.trans hMκ))
  have hlκ : l ≤ Real.exp (-κ) := by
    rw [hl_def]
    exact Real.exp_le_exp.mpr (neg_le_neg hMκ)
  have hl1 : l ≤ 1 := le_trans hle (piece_exp_lt_one (show (-1 : ℝ) < 0 by norm_num)).le
  obtain ⟨δ, hδ_def⟩ : ∃ δ, δ = θ / q := ⟨_, rfl⟩
  have hδ : 0 < δ := by rw [hδ_def]; positivity
  have hqδ : q * δ = θ := by
    rw [hδ_def, ← mul_div_assoc, mul_div_cancel_left₀ _ hq0.ne']
  refine ⟨l, hl0, hl1, δ, hδ, κ, ?_⟩
  intro ι _ _ T s b hb hs2b hmono hroot hA hB hbL hL0
  have hL1 : 1 ≤ Real.log (Fintype.card ι) := le_trans hκ1 hL0
  have hpos : ∀ n i, 0 < s (T.node n i) := fun n i => by linarith [hs2b n i]
  have hAq := hA q₁ hpq₁
  have hBx := hB ξ hξ0
  have hZq : ∀ a i0, T.st pcard κ i0 a = a → a < T.D →
      ∑ E ∈ T.exits pcard κ a i0, Real.exp (-(q * vdrop s (T.node a i0) E)) ≤ Zq := by
    intro a i0 ha haD
    refine (piece_sum_q ha haD hpos hmono hAq hq₁q hq0).trans ?_
    rw [hZq_def]
    refine le_trans ?_ (le_max_right _ _)
    have h1 : 0 < 1 - Real.exp (q₁ - q) :=
      sub_pos.mpr (piece_exp_lt_one (sub_neg.mpr hq₁q))
    apply div_le_div_of_nonneg_right _ h1.le
    exact mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le
  have hZr : ∀ a i0, T.st pcard κ i0 a = a → a < T.D →
      ∑ E ∈ T.exits pcard κ a i0, Real.exp (-(r * vdrop s (T.node a i0) E)) ≤ Zr := by
    intro a i0 ha haD
    refine (piece_sum_r ha haD hpos hmono hBx hξr hr0 hκ).trans ?_
    rw [hZr_def]
    refine le_trans ?_ (le_max_right _ _)
    have h1 : 0 < 1 - Real.exp (1 + ξ - r) :=
      sub_pos.mpr (piece_exp_lt_one (sub_neg.mpr hξr))
    have h2 : Real.exp κ * CB ξ * Real.exp (1 + ξ) ≤ Real.exp κ * |CB ξ| * Real.exp (1 + ξ) := by
      apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
      exact mul_le_mul_of_nonneg_left (le_abs_self _) (Real.exp_pos _).le
    have h3 := div_le_div_of_nonneg_right h2 h1.le
    exact add_le_add_left h3 _
  have hTot := T.piece_total (v := s) (l := l) hb hs2b hmono hroot hr0 hq0.le hZq1 hZr1 hZq hZr
  have hRare := T.piece_rare_pH (κ := κ) hl0.le hle hlκ
  have hpH0 := T.piece_pH_nonneg κ l
  have hs2c : ∀ n i, 2 * (1 / 2 : ℝ) ≤ pcard (T.node n i) := by
    intro n i
    unfold pcard
    have : (1 : ℝ) ≤ (T.node n i).card :=
      Nat.one_le_cast_iff_ne_zero.mpr (T.node_card_pos n i).ne'
    linarith only [this]
  have hmc : ∀ n i, pcard (T.node (n + 1) i) ≤ pcard (T.node n i) := by
    intro n i
    unfold pcard
    exact_mod_cast Finset.card_le_card (T.node_succ_sub n i)
  have hΛ : Real.log (1 / (2 * b)) ≤ (d + δ) * Real.log (Fintype.card ι) := by
    rw [hd]
    refine le_trans ?_ hbL
    apply Real.log_le_log (by positivity)
    exact div_le_div_of_nonneg_left (by norm_num) hb (by linarith only [hb])
  have e4 : q * d ≤ 1 + θ := by
    rw [hd, hq, mul_one_div, div_le_iff₀ hp0]
    linarith only [hε2]
  have hleaf : ∀ i : ι, ((T.starts pcard κ i).card : ℝ) * (1 + q / r + Real.log Zq)
      + q * Real.log (1 / (2 * b))
      + q / r * Real.log Zr * (((T.starts pcard κ i).filter (fun a => T.pA κ l i a)).card : ℝ)
      ≤ Real.log (Fintype.card ι) + 5 * θ * Real.log (Fintype.card ι) := by
    intro i
    have hsc := T.starts_card pcard κ (b := 1 / 2) (by norm_num) hs2c hmc hκ i
    have hsJ : ∑ a ∈ T.starts pcard κ i, T.udrop pcard κ i a = Real.log (Fintype.card ι) :=
      (Finset.sum_congr rfl (fun a _ => rfl)).trans (T.piece_sumJ κ i)
    rw [hsJ] at hsc
    have hcA := T.piece_countA (κ := κ) hl_def i
    have hn0 : (0 : ℝ) ≤ (T.starts pcard κ i).card := Nat.cast_nonneg _
    have hA0 : (0 : ℝ) ≤ (((T.starts pcard κ i).filter (fun a => T.pA κ l i a)).card : ℝ) :=
      Nat.cast_nonneg _
    have f1 : ((T.starts pcard κ i).card : ℝ) * (1 + q / r + Real.log Zq)
        ≤ ((T.starts pcard κ i).card : ℝ) * (θ * κ) :=
      mul_le_mul_of_nonneg_left (by rw [← hKq_def]; exact hKqκ) hn0
    have f2 : θ * (κ * ((T.starts pcard κ i).card : ℝ)) ≤
        θ * (κ + Real.log (Fintype.card ι)) :=
      mul_le_mul_of_nonneg_left hsc hθ.le
    have f3 : θ * κ ≤ θ * Real.log (Fintype.card ι) := mul_le_mul_of_nonneg_left hL0 hθ.le
    have f4 : q * Real.log (1 / (2 * b)) ≤ q * ((d + δ) * Real.log (Fintype.card ι)) :=
      mul_le_mul_of_nonneg_left hΛ hq0.le
    have f5 : q * d * Real.log (Fintype.card ι) ≤ (1 + θ) * Real.log (Fintype.card ι) :=
      mul_le_mul_of_nonneg_right e4 (zero_le_one.trans hL1)
    have f6 : q / r * Real.log Zr *
          (((T.starts pcard κ i).filter (fun a => T.pA κ l i a)).card : ℝ)
        ≤ θ * M * (((T.starts pcard κ i).filter (fun a => T.pA κ l i a)).card : ℝ) :=
      mul_le_mul_of_nonneg_right (by rw [← hKr_def]; exact hKrM) hA0
    have f7 : θ * (M * (((T.starts pcard κ i).filter (fun a => T.pA κ l i a)).card : ℝ))
        ≤ θ * Real.log (Fintype.card ι) := mul_le_mul_of_nonneg_left hcA hθ.le
    have f8 : q * ((d + δ) * Real.log (Fintype.card ι)) =
        q * d * Real.log (Fintype.card ι) + q * δ * Real.log (Fintype.card ι) := by ring
    rw [hqδ] at f8
    linarith only [f1, f2, f3, f4, f5, f6, f7, f8]
  have hsum : ∑ i : ι, (((T.starts pcard κ i).card : ℝ) * (1 + q / r + Real.log Zq)
        + q * Real.log (1 / (2 * b))
        + q / r * Real.log Zr * (((T.starts pcard κ i).filter (fun a => T.pA κ l i a)).card : ℝ))
      ≤ (Fintype.card ι : ℝ) *
        (Real.log (Fintype.card ι) + 5 * θ * Real.log (Fintype.card ι)) := by
    calc _ ≤ ∑ _i : ι, (Real.log (Fintype.card ι) + 5 * θ * Real.log (Fintype.card ι)) :=
          Finset.sum_le_sum (fun i _ => hleaf i)
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hqr : γ ≤ q / r - 1 := by
    rw [hγ_def]
    exact sub_le_sub_right (div_le_div_of_nonneg_right (hpq₁.trans hq₁q).le hr0.le) 1
  have h5 : γ * T.pH κ l ≤ 5 * θ * ((Fintype.card ι : ℝ) * Real.log (Fintype.card ι)) := by
    have h := mul_le_mul_of_nonneg_right hqr hpH0
    linarith only [h, hTot, hsum]
  have h6 : T.pH κ l ≤ η / 2 * ((Fintype.card ι : ℝ) * Real.log (Fintype.card ι)) := by
    have h7 : γ * T.pH κ l ≤ γ * (η / 2 * ((Fintype.card ι : ℝ) * Real.log (Fintype.card ι))) := by
      rw [hθ_def] at h5
      linarith only [h5]
    exact le_of_mul_le_mul_left h7 hγ
  linarith only [h6, hRare]

end NodeTree

end Halving.Forks
