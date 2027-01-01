/-
Copyright (c) 2026 Qiyuan (Alex) Gu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qiyuan (Alex) Gu
-/
module

public import LeanPool.PlanarHalvingLines.Forks.IntervalEnds

/-! # Bounds on the size and activity of sibling nodes -/

@[expose] public section

namespace Halving.Forks

open Finset Real

namespace FlagConfig

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] (C : FlagConfig Φ)

open Classical in
/-- The uniform condition on lemma4 1 int used in the flag config argument. -/
def Lemma41Int (act : ℝ → ℝ → ℝ) (CI : ℝ → ℕ → ℝ) : Prop :=
  ∀ ξ, 0 < ξ → ∀ b1 : ℕ, ∀ (α β s₀ τ' : ℝ) (K : Finset ℕ) (J : ℕ → ℝ × ℝ), 0 < τ' →
    (∀ k ∈ K, α ≤ (J k).1 ∧ (J k).1 ≤ (J k).2 ∧ (J k).2 ≤ β ∧ ((J k).2 < s₀ ∨ s₀ < (J k).1) ∧
      τ' ≤ act (J k).1 (J k).2) →
    (∀ k ∈ K, ∀ k' ∈ K, k ≠ k' → (J k).2 ≤ (J k').1 ∨ (J k').2 ≤ (J k).1) →
    (∀ pos i, ((K.image (fun k => (J k).1) ∪ K.image (fun k => (J k).2)).filter
      (fun e => inDyadicRange s₀ pos i e)).card ≤ b1) →
    (K.card : ℝ) * τ' ≤ CI ξ b1 * (K.card : ℝ) ^ ξ * act α β

theorem rep_node_mem {n : ℕ} {t t' : Fin C.m} :
    t' ∈ C.repTree.node n t ↔ cidx C.θ n (C.r t') = cidx C.θ n (C.r t) := by
  change t' ∈ Finset.univ.filter (fun j => cidx C.θ n (C.r j) = cidx C.θ n (C.r t)) ↔ _
  simp

theorem mem_rep_sib {n : ℕ} {t t' : Fin C.m} :
    t' ∈ C.repTree.sib n t ↔
      sibL C.θ (C.r t) n ≤ C.r t' ∧ C.r t' < sibL C.θ (C.r t) n + cw (n + 1) := by
  rw [← mem_sib_iff]
  unfold NodeTree.sib
  rw [Finset.mem_sdiff, C.rep_node_mem, C.rep_node_mem]

theorem straddle_or_cross {s₀ : ℝ} {pos : Bool} {i : ℤ} {x e uu vv : ℝ} (hx1 : uu ≤ x) (hx2 : x ≤
    vv)
    (he1 : uu ≤ e) (he2 : e ≤ vv) (hxb : ¬ inDyadicRange s₀ pos i x)
        (heb : inDyadicRange s₀ pos i e) :
    (pos = true ∧ ((uu < s₀ + 2 ^ i ∧ s₀ + 2 ^ i ≤ vv) ∨ (uu < s₀ + 2 ^ (i + 1) ∧ s₀ + 2 ^ (i +
        1) ≤ vv))) ∨
    (pos = false ∧ ((uu ≤ s₀ - 2 ^ i ∧ s₀ - 2 ^ i < vv) ∨ (uu ≤ s₀ - 2 ^ (i + 1) ∧ s₀ - 2 ^ (i +
        1) < vv))) := by
  cases pos
  · right
    refine ⟨rfl, ?_⟩
    rw [inDyadicRange_neg] at hxb heb
    push Not at hxb
    by_cases hq : x ≤ s₀ - 2 ^ (i + 1)
    · right; exact ⟨by linarith, by linarith [heb.1]⟩
    · left; push Not at hq; have := hxb hq; exact ⟨by linarith [heb.2], by linarith⟩
  · left
    refine ⟨rfl, ?_⟩
    rw [inDyadicRange_pos] at hxb heb
    push Not at hxb
    by_cases hq : x < s₀ + 2 ^ i
    · left; exact ⟨by linarith, by linarith [heb.1]⟩
    · right; push Not at hq; have := hxb hq; exact ⟨by linarith [heb.2], by linarith⟩

end FlagConfig

namespace FlagConfig

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] (C : FlagConfig Φ)
variable {p b : ℝ} {CA : ℝ → ℝ} (G : ActData C p CA b)

theorem r_inj : Function.Injective C.r := fun t t' h => C.sepr t t' (by rw [h])

theorem sval_sub {V W : Finset (Fin C.m)} (hW : W.Nonempty) (hWV : W ⊆ V) :
    C.sval G W ≤ C.sval G V := by
  have hV : V.Nonempty := hW.mono hWV
  rw [C.sval_eq G hW, C.sval_eq G hV]
  exact G.act_mono _ _ _ _ (C.u_mono (Finset.min'_subset hW hWV)) (C.v_mono
      (Finset.max'_subset hW hWV))

theorem rep_sib_contig (n : ℕ) (i : Fin C.m) :
    ∀ x y z, x ≤ y → y ≤ z → x ∈ C.repTree.sib n i → z ∈ C.repTree.sib n i →
        y ∈ C.repTree.sib n i := by
  intro x y z hxy hyz hx hz
  rw [← C.repTree.sib_eq_node hx] at hz ⊢
  rw [← C.repTree.sib_eq_node hx] at hx
  have hx' : x ∈ C.repTree.node (n + 1) x := C.repTree.mem_node _ _
  exact C.rep_node_contig (n + 1) x x y z hxy hyz hx' hz

theorem rep_sib_disjoint {n n' : ℕ} (h : n < n') (i : Fin C.m) :
    Disjoint (C.repTree.sib n i) (C.repTree.sib n' i) := by
  rw [Finset.disjoint_left]
  intro x hx hx'
  have h1 : x ∈ C.repTree.node (n + 1) i :=
    C.repTree.node_mono (by omega : n + 1 ≤ n') i (C.repTree.sib_subset n' i hx')
  unfold NodeTree.sib at hx
  exact (Finset.mem_sdiff.mp hx).2 h1

theorem not_mem_rep_sib (n : ℕ) (i : Fin C.m) : i ∉ C.repTree.sib n i := by
  unfold NodeTree.sib
  rw [Finset.mem_sdiff]; push Not
  intro _; exact C.repTree.mem_node _ _

theorem rep_sib_side {n : ℕ} {i : Fin C.m} (hW : (C.repTree.sib n i).Nonempty) :
    (C.repTree.sib n i).max' hW < i ∨ i < (C.repTree.sib n i).min' hW := by
  by_contra hc
  push Not at hc
  have hmem := C.rep_sib_contig n i _ i _ hc.2 hc.1 ((C.repTree.sib n i).min'_mem hW)
    ((C.repTree.sib n i).max'_mem hW)
  exact C.not_mem_rep_sib n i hmem

end FlagConfig
namespace FlagConfig

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] (C : FlagConfig Φ)

/-- The first w given by `if h : W.Nonempty then W.min' h else i`. -/
noncomputable def fstW (i : Fin C.m) (W : Finset (Fin C.m)) : Fin C.m :=
  if h : W.Nonempty then W.min' h else i
/-- The lst w given by `if h : W.Nonempty then W.max' h else i`. -/
noncomputable def lstW (i : Fin C.m) (W : Finset (Fin C.m)) : Fin C.m :=
  if h : W.Nonempty then W.max' h else i

theorem fstW_eq {i : Fin C.m} {W : Finset (Fin C.m)} (h : W.Nonempty) : C.fstW i W = W.min' h := by
  unfold fstW; rw [dite_eq_left h]
theorem lstW_eq {i : Fin C.m} {W : Finset (Fin C.m)} (h : W.Nonempty) : C.lstW i W = W.max' h := by
  unfold lstW; rw [dite_eq_left h]
theorem contain_s0_le_two (i : Fin C.m) (S : Finset ℕ) :
    (S.filter (fun n => (C.repTree.sib n i).Nonempty ∧
      C.u (C.fstW i (C.repTree.sib n i)) ≤ C.r i ∧ C.r i ≤
          C.v (C.lstW i (C.repTree.sib n i)))).card ≤ 2 := by
  classical
  set P := S.filter (fun n => (C.repTree.sib n i).Nonempty ∧
      C.u (C.fstW i (C.repTree.sib n i)) ≤ C.r i ∧ C.r i ≤
          C.v (C.lstW i (C.repTree.sib n i))) with hP
  have hsplit : P ⊆ P.filter (fun n => C.lstW i (C.repTree.sib n i) < i) ∪
      P.filter (fun n => i < C.fstW i (C.repTree.sib n i)) := by
    intro n hn
    have hn' := (Finset.mem_filter.mp hn).2
    rcases C.rep_sib_side hn'.1 with h | h
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hn, by rw [C.lstW_eq hn'.1]; exact h⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hn, by rw [C.fstW_eq hn'.1]; exact h⟩)
  have hdisj : ∀ n n' : ℕ, n ≠ n' → Disjoint (C.repTree.sib n i) (C.repTree.sib n' i) := by
    intro n n' h
    rcases lt_or_gt_of_ne h with h | h
    · exact C.rep_sib_disjoint h i
    · exact (C.rep_sib_disjoint h i).symm
  have hb : (P.filter (fun n => C.lstW i (C.repTree.sib n i) < i)).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro n hn n' hn'
    rw [Finset.mem_filter, hP, Finset.mem_filter] at hn hn'
    obtain ⟨⟨_, hne, _, h2⟩, hlt⟩ := hn
    obtain ⟨⟨_, hne', _, h2'⟩, hlt'⟩ := hn'
    by_contra hnn
    have e1 : C.v (C.lstW i (C.repTree.sib n i)) = C.r i := by
      have := C.disj _ _ hlt; linarith [(C.hr i).1]
    have e2 : C.v (C.lstW i (C.repTree.sib n' i)) = C.r i := by
      have := C.disj _ _ hlt'; linarith [(C.hr i).1]
    have hm : C.lstW i (C.repTree.sib n i) ≠ C.lstW i (C.repTree.sib n' i) := by
      intro heq
      have h1 : C.lstW i (C.repTree.sib n i) ∈ C.repTree.sib n i := by
        rw [C.lstW_eq hne]; exact Finset.max'_mem _ _
      have h2 : C.lstW i (C.repTree.sib n' i) ∈ C.repTree.sib n' i := by
        rw [C.lstW_eq hne']; exact Finset.max'_mem _ _
      rw [heq] at h1
      exact Finset.disjoint_left.mp (hdisj n n' hnn) h1 h2
    rcases lt_or_gt_of_ne hm with h | h
    · have := C.disj _ _ h
      have hr := C.hr (C.lstW i (C.repTree.sib n' i))
      have : C.r (C.lstW i (C.repTree.sib n' i)) = C.r i := by linarith [hr.1, hr.2]
      have := C.r_inj this
      rw [this] at hlt'; exact lt_irrefl _ hlt'
    · have := C.disj _ _ h
      have hr := C.hr (C.lstW i (C.repTree.sib n i))
      have : C.r (C.lstW i (C.repTree.sib n i)) = C.r i := by linarith [hr.1, hr.2]
      have := C.r_inj this
      rw [this] at hlt; exact lt_irrefl _ hlt
  have ha : (P.filter (fun n => i < C.fstW i (C.repTree.sib n i))).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro n hn n' hn'
    rw [Finset.mem_filter, hP, Finset.mem_filter] at hn hn'
    obtain ⟨⟨_, hne, h1, _⟩, hlt⟩ := hn
    obtain ⟨⟨_, hne', h1', _⟩, hlt'⟩ := hn'
    by_contra hnn
    have e1 : C.u (C.fstW i (C.repTree.sib n i)) = C.r i := by
      have := C.disj _ _ hlt; linarith [(C.hr i).2]
    have e2 : C.u (C.fstW i (C.repTree.sib n' i)) = C.r i := by
      have := C.disj _ _ hlt'; linarith [(C.hr i).2]
    have hm : C.fstW i (C.repTree.sib n i) ≠ C.fstW i (C.repTree.sib n' i) := by
      intro heq
      have h1 : C.fstW i (C.repTree.sib n i) ∈ C.repTree.sib n i := by
        rw [C.fstW_eq hne]; exact Finset.min'_mem _ _
      have h2 : C.fstW i (C.repTree.sib n' i) ∈ C.repTree.sib n' i := by
        rw [C.fstW_eq hne']; exact Finset.min'_mem _ _
      rw [heq] at h1
      exact Finset.disjoint_left.mp (hdisj n n' hnn) h1 h2
    rcases lt_or_gt_of_ne hm with h | h
    · have := C.disj _ _ h
      have hr := C.hr (C.fstW i (C.repTree.sib n i))
      have : C.r (C.fstW i (C.repTree.sib n i)) = C.r i := by linarith [hr.1, hr.2]
      have := C.r_inj this
      rw [this] at hlt; exact lt_irrefl _ hlt
    · have := C.disj _ _ h
      have hr := C.hr (C.fstW i (C.repTree.sib n' i))
      have : C.r (C.fstW i (C.repTree.sib n' i)) = C.r i := by linarith [hr.1, hr.2]
      have := C.r_inj this
      rw [this] at hlt'; exact lt_irrefl _ hlt'
  have := (Finset.card_le_card hsplit).trans (Finset.card_union_le _ _)
  omega

end FlagConfig

theorem pow_bound_aux {k t Cc S ξ : ℝ} (hk : 1 ≤ k) (ht : 0 < t) (hS : 0 < S) (hξ : 0 < ξ)
    (hC : 1 ≤ Cc) (h : k * (t * S) ≤ Cc * k ^ (ξ / (1 + ξ)) * S) :
    k ≤ Cc ^ (1 + ξ) * t ^ (-(1 + ξ)) := by
  have hk0 : 0 < k := by linarith
  set ξ0 := ξ / (1 + ξ) with hξ0
  have h1 : k * t ≤ Cc * k ^ ξ0 := by
    have := h
    rw [show k * (t * S) = (k * t) * S by ring] at this
    exact le_of_mul_le_mul_right this hS
  have hkx : 0 < k ^ ξ0 := Real.rpow_pos_of_pos hk0 _
  have h2 : k ^ (1 - ξ0) ≤ Cc / t := by
    rw [Real.rpow_sub hk0, Real.rpow_one, div_le_div_iff₀ hkx ht]
    linarith
  have hexp : (1 - ξ0) * (1 + ξ) = 1 := by rw [hξ0]; field_simp; ring
  have h3 : k = (k ^ (1 - ξ0)) ^ (1 + ξ) := by
    rw [← Real.rpow_mul hk0.le, hexp, Real.rpow_one]
  rw [h3]
  calc (k ^ (1 - ξ0)) ^ (1 + ξ) ≤ (Cc / t) ^ (1 + ξ) :=
        Real.rpow_le_rpow (Real.rpow_nonneg hk0.le _) h2 (by linarith)
    _ = Cc ^ (1 + ξ) * t ^ (-(1 + ξ)) := by
        rw [Real.div_rpow (by linarith) ht.le, Real.rpow_neg ht.le, div_eq_mul_inv]

namespace FlagConfig

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] (C : FlagConfig Φ)

open Classical in
private theorem sibling_intervals_card_bound
    {Φ : Type}
    [Fintype Φ]
    [DecidableEq Φ]
    (C : FlagConfig Φ)
    {p b : ℝ}
    {CA : ℝ → ℝ}
    (G : ActData C p CA b)
    (a : ℕ)
    (i : Fin C.m)
    (b' : ℕ)
    (t : ℝ)
    (s₀ : ℝ)
    (K0 : Finset ℕ)
    (hK0 : K0 = (Ico a b').filter (fun n ↦ (C.repTree.sib n i).Nonempty ∧
      t * C.sval G (C.repTree.node a i) ≤ C.sval G (C.repTree.sib n i)))
    (J : ℕ → ℝ × ℝ)
    (hJ : J = fun n ↦ (C.u (C.fstW i (C.repTree.sib n i)),
      C.v (C.lstW i (C.repTree.sib n i))))
    (hs₀ : s₀ = C.r i)
    (K : Finset ℕ) (hK : K = K0.filter (fun n ↦ (J n).2 < s₀ ∨ s₀ < (J n).1)) :
    #K0 ≤ #K + 2 := by
  have hsub : K0 ⊆ K ∪ (Finset.Ico a b').filter (fun n => (C.repTree.sib n i).Nonempty ∧
      C.u (C.fstW i (C.repTree.sib n i)) ≤ C.r i ∧ C.r i ≤
          C.v (C.lstW i (C.repTree.sib n i))) := by
    intro n hn
    by_cases hc : (J n).2 < s₀ ∨ s₀ < (J n).1
    · exact Finset.mem_union_left _ (hK.symm ▸ Finset.mem_filter.mpr ⟨hn, hc⟩)
    · apply Finset.mem_union_right
      rw [hK0, Finset.mem_filter] at hn
      rw [Finset.mem_filter]
      rw [hJ, hs₀] at hc
      push Not at hc
      exact ⟨hn.1, hn.2.1, hc.2, hc.1⟩
  have := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have := C.contain_s0_le_two i (Finset.Ico a b')
  omega

theorem hypB_of_lemma4_1 {p b : ℝ} {CA : ℝ → ℝ} (G : ActData C p CA b) (hb : 0 < b)
    {CI : ℝ → ℕ → ℝ} (hL3 : Lemma41Int G.act CI) {ξ : ℝ} (hξ : 0 < ξ) :
    C.repTree.HypB (C.sval G) ξ ((max (CI (ξ / (1 + ξ)) 8) 1) ^ (1 + ξ) + 2) := by
  intro a i b' t ht
  set V := C.repTree.node a i with hV
  have hVn : V.Nonempty := C.node_nonempty a i
  set sV := C.sval G V with hsVdef
  have hsV : 0 < sV := lt_of_lt_of_le (by linarith) (C.sval_ge G a i)
  set s₀ := C.r i with hs₀
  set K0 := (Finset.Ico a b').filter (fun n => (C.repTree.sib n i).Nonempty ∧
    t * C.sval G (C.repTree.node a i) ≤ C.sval G (C.repTree.sib n i)) with hK0
  set Cc := max (CI (ξ / (1 + ξ)) 8) 1 with hCc
  have hCc1 : 1 ≤ Cc := le_max_right _ _
  have htp : 0 < t ^ (-(1 + ξ)) := Real.rpow_pos_of_pos ht _
  have hRHS0 : 0 ≤ (Cc ^ (1 + ξ) + 2) * t ^ (-(1 + ξ)) :=
    mul_nonneg (add_nonneg (Real.rpow_nonneg (by linarith) _) (by norm_num)) htp.le
  have hWV : ∀ n ∈ Finset.Ico a b', C.repTree.sib n i ⊆ V := by
    intro n hn
    exact (C.repTree.sib_subset n i).trans (C.repTree.node_mono (Finset.mem_Ico.mp hn).1 i)
  by_cases ht1 : 1 < t
  · have : K0 = ∅ := by
      rw [hK0, Finset.filter_eq_empty_iff]
      rintro n hn ⟨hne, hge⟩
      have := C.sval_sub G hne (hWV n hn)
      nlinarith
    rw [this, Finset.card_empty, Nat.cast_zero]
    exact hRHS0
  push Not at ht1
  set J : ℕ → ℝ × ℝ := fun n => (C.u (C.fstW i (C.repTree.sib n i)),
      C.v (C.lstW i (C.repTree.sib n i)))
    with hJ
  set K := K0.filter (fun n => (J n).2 < s₀ ∨ s₀ < (J n).1) with hK
  have hK0K : K0.card ≤ K.card + 2 := by
    exact sibling_intervals_card_bound C G a i b' t s₀ K0 hK0 J hJ hs₀ K hK
  have hKsub : K ⊆ K0 := Finset.filter_subset _ _
  have hmemK0 : ∀ n ∈ K0, n ∈ Finset.Ico a b' ∧ (C.repTree.sib n i).Nonempty ∧
      t * sV ≤ C.sval G (C.repTree.sib n i) := by
    intro n hn
    rw [hK0, Finset.mem_filter] at hn
    exact ⟨hn.1, hn.2.1, hn.2.2⟩
  have hL := hL3 (ξ / (1 + ξ)) (by positivity) 8 (C.u (V.min' hVn)) (C.v (V.max' hVn)) s₀ (t *
      sV) K J
    (by positivity)
    (by
      intro k hk
      obtain ⟨hkI, hne, hge⟩ := hmemK0 k (hKsub hk)
      have hkc := (Finset.mem_filter.mp hk).2
      have hsub := hWV k hkI
      simp only [hJ]
      rw [C.fstW_eq hne, C.lstW_eq hne]
      refine ⟨C.u_mono (Finset.min'_subset hne hsub), ?_, C.v_mono (Finset.max'_subset hne hsub),
          ?_, ?_⟩
      · exact le_trans (C.uv _) (C.v_mono (Finset.min'_le _ _ (Finset.max'_mem _ hne)))
      · simp only [hJ] at hkc; rw [C.fstW_eq hne, C.lstW_eq hne] at hkc; exact hkc
      · rw [← C.sval_eq G hne]; exact hge)
    (by
      intro k hk k' hk' hkk
      obtain ⟨_, hne, _⟩ := hmemK0 k (hKsub hk)
      obtain ⟨_, hne', _⟩ := hmemK0 k' (hKsub hk')
      have hd : Disjoint (C.repTree.sib k i) (C.repTree.sib k' i) := by
        rcases lt_or_gt_of_ne hkk with h | h
        · exact C.rep_sib_disjoint h i
        · exact (C.rep_sib_disjoint h i).symm
      simp only [hJ]
      rw [C.fstW_eq hne, C.lstW_eq hne, C.fstW_eq hne', C.lstW_eq hne']
      rcases C.contig_order (C.rep_sib_contig k i) (C.rep_sib_contig k' i) hd hne hne' with h | h
      · left; exact C.disj _ _ h
      · right; exact C.disj _ _ h)
    (by
      classical
      intro pos i0
      set Kb := K.filter (fun n => inDyadicRange s₀ pos i0 (J n).1 ∨ inDyadicRange s₀ pos i0
          (J n).2) with hKb
      have hE : (K.image (fun k => (J k).1) ∪ K.image (fun k => (J k).2)).filter
          (fun e => inDyadicRange s₀ pos i0 e) ⊆
          Kb.image (fun k => (J k).1) ∪ Kb.image (fun k => (J k).2) := by
        intro e he
        simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_image] at he ⊢
        obtain ⟨he1 | he1, he2⟩ := he
        · obtain ⟨k, hk, rfl⟩ := he1
          left; exact ⟨k, by rw [hKb, Finset.mem_filter]; exact ⟨hk, Or.inl he2⟩, rfl⟩
        · obtain ⟨k, hk, rfl⟩ := he1
          right; exact ⟨k, by rw [hKb, Finset.mem_filter]; exact ⟨hk, Or.inr he2⟩, rfl⟩
      have hE2 := (Finset.card_le_card hE).trans ((Finset.card_union_le _ _).trans
        (Nat.add_le_add Finset.card_image_le Finset.card_image_le))
      set X : Finset (Fin C.m) := if pos then
          Finset.univ.filter (fun t : Fin C.m => C.u t < s₀ + 2 ^ i0 ∧ s₀ + 2 ^ i0 ≤ C.v t) ∪
          Finset.univ.filter (fun t : Fin C.m => C.u t < s₀ + 2 ^ (i0 + 1) ∧ s₀ + 2 ^ (i0 + 1) ≤
              C.v t)
        else Finset.univ.filter (fun t : Fin C.m => C.u t ≤ s₀ - 2 ^ i0 ∧ s₀ - 2 ^ i0 < C.v t) ∪
          Finset.univ.filter (fun t : Fin C.m => C.u t ≤ s₀ - 2 ^ (i0 + 1) ∧ s₀ - 2 ^ (i0 +
              1) < C.v t) with hX
      have hXc : X.card ≤ 2 := by
        rw [hX]
        split_ifs
        · exact (Finset.card_union_le _ _).trans (Nat.add_le_add (C.straddle_le_one _)
            (C.straddle_le_one _))
        · exact (Finset.card_union_le _ _).trans (Nat.add_le_add (C.straddleR_le_one _)
            (C.straddleR_le_one _))
      have hcross : ∀ {uu vv x e : ℝ}, uu ≤ x → x ≤ vv → uu ≤ e → e ≤ vv →
          ¬ inDyadicRange s₀ pos i0 x →
          inDyadicRange s₀ pos i0 e → ∀ w : Fin C.m, C.u w = uu → C.v w = vv → w ∈ X := by
        intro uu vv x e h1 h2 h3 h4 h5 h6 w hu hv
        rcases straddle_or_cross h1 h2 h3 h4 h5 h6 with ⟨hp, hc⟩ | ⟨hp, hc⟩
        · rw [hX, ite_eq_left hp, Finset.mem_union, Finset.mem_filter, Finset.mem_filter, hu, hv]
          rcases hc with hc | hc
          · left; exact ⟨Finset.mem_univ _, hc⟩
          · right; exact ⟨Finset.mem_univ _, hc⟩
        · rw [hX, ite_eq_right (by rw [hp]; simp), Finset.mem_union, Finset.mem_filter,
            Finset.mem_filter, hu, hv]
          rcases hc with hc | hc
          · left; exact ⟨Finset.mem_univ _, hc⟩
          · right; exact ⟨Finset.mem_univ _, hc⟩
      set Kx := Kb.filter (fun n => C.fstW i (C.repTree.sib n i) ∈ X ∨ C.lstW i
          (C.repTree.sib n i) ∈ X)
        with hKx
      have hKbsub : Kb ⊆ (Finset.Ico a b').filter (fun n => sibMeets C.θ s₀ pos i0 n) ∪ Kx := by
        intro n hn
        have hn' := hn
        rw [hKb, Finset.mem_filter] at hn'
        obtain ⟨hnK, hdyadicRange'⟩ := hn'
        obtain ⟨hnI, hne, _⟩ := hmemK0 n (hKsub hnK)
        by_cases hmeet : sibMeets C.θ s₀ pos i0 n
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hnI, hmeet⟩)
        · apply Finset.mem_union_right
          rw [hKx, Finset.mem_filter]
          refine ⟨hn, ?_⟩
          have hf := C.mem_rep_sib.mp (show C.fstW i (C.repTree.sib n i) ∈ C.repTree.sib n i by
            rw [C.fstW_eq hne]; exact Finset.min'_mem _ _)
          have hl := C.mem_rep_sib.mp (show C.lstW i (C.repTree.sib n i) ∈ C.repTree.sib n i by
            rw [C.lstW_eq hne]; exact Finset.max'_mem _ _)
          have hfn : ¬ inDyadicRange s₀ pos i0 (C.r (C.fstW i (C.repTree.sib n i))) :=
            fun hb' => hmeet ⟨_, hf.1, hf.2, hb'⟩
          have hln : ¬ inDyadicRange s₀ pos i0 (C.r (C.lstW i (C.repTree.sib n i))) :=
            fun hb' => hmeet ⟨_, hl.1, hl.2, hb'⟩
          rcases hdyadicRange' with hb1 | hb2
          · left
            have hr := C.hr (C.fstW i (C.repTree.sib n i))
            exact hcross hr.1 hr.2 le_rfl (C.uv _) hfn hb1 _ rfl rfl
          · right
            have hr := C.hr (C.lstW i (C.repTree.sib n i))
            exact hcross hr.1 hr.2 (C.uv _) le_rfl hln hb2 _ rfl rfl
      have hKx2 : Kx.card ≤ 2 := by
        refine le_trans (Finset.card_le_card_of_injOn (fun n => if C.fstW i (C.repTree.sib n i) ∈ X
          then C.fstW i (C.repTree.sib n i) else C.lstW i (C.repTree.sib n i)) ?_ ?_) hXc
        · intro n hn
          rw [Finset.mem_coe, hKx, Finset.mem_filter] at hn
          simp only
          split_ifs with h
          · exact h
          · exact hn.2.resolve_left h
        · intro n hn n' hn' heq
          rw [Finset.mem_coe, hKx, Finset.mem_filter] at hn hn'
          obtain ⟨_, hne, _⟩ := hmemK0 n (hKsub (Finset.mem_filter.mp hn.1).1)
          obtain ⟨_, hne', _⟩ := hmemK0 n' (hKsub (Finset.mem_filter.mp hn'.1).1)
          simp only at heq
          by_contra hnn
          have hd : Disjoint (C.repTree.sib n i) (C.repTree.sib n' i) := by
            rcases lt_or_gt_of_ne hnn with h | h
            · exact C.rep_sib_disjoint h i
            · exact (C.rep_sib_disjoint h i).symm
          have m1 : C.fstW i (C.repTree.sib n i) ∈ C.repTree.sib n i := by
            rw [C.fstW_eq hne]; exact Finset.min'_mem _ _
          have m2 : C.lstW i (C.repTree.sib n i) ∈ C.repTree.sib n i := by
            rw [C.lstW_eq hne]; exact Finset.max'_mem _ _
          have m1' : C.fstW i (C.repTree.sib n' i) ∈ C.repTree.sib n' i := by
            rw [C.fstW_eq hne']; exact Finset.min'_mem _ _
          have m2' : C.lstW i (C.repTree.sib n' i) ∈ C.repTree.sib n' i := by
            rw [C.lstW_eq hne']; exact Finset.max'_mem _ _
          have key : ∀ w w', w ∈ C.repTree.sib n i → w' ∈ C.repTree.sib n' i → w ≠ w' := by
            intro w w' hw hw' h
            rw [h] at hw
            exact Finset.disjoint_left.mp hd hw hw'
          split_ifs at heq
          · exact key _ _ m1 m1' heq
          · exact key _ _ m1 m2' heq
          · exact key _ _ m2 m1' heq
          · exact key _ _ m2 m2' heq
      have hNs := sib_dyadicRange_count C.θ s₀ pos i0 (Finset.Ico a b')
      have hKb4 : Kb.card ≤ 4 := by
        have := (Finset.card_le_card hKbsub).trans (Finset.card_union_le _ _)
        omega
      omega)
  have hact : G.act (C.u (V.min' hVn)) (C.v (V.max' hVn)) = sV := by rw [hsVdef, C.sval_eq G hVn]
  rw [hact] at hL
  have hK0' : (K0.card : ℝ) ≤ K.card + 2 := by exact_mod_cast hK0K
  have ht1' : 1 ≤ t ^ (-(1 + ξ)) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht ht1 (by linarith)
  rcases Nat.eq_zero_or_pos K.card with hk0 | hkpos
  · rw [hk0, Nat.cast_zero] at hK0'
    have : 0 ≤ Cc ^ (1 + ξ) * t ^ (-(1 + ξ)) := mul_nonneg (Real.rpow_nonneg (by linarith) _) htp.le
    nlinarith
  · have hk1 : (1 : ℝ) ≤ K.card := by exact_mod_cast hkpos
    have hL' : (K.card : ℝ) * (t * sV) ≤ Cc * (K.card : ℝ) ^ (ξ / (1 + ξ)) * sV := by
      refine hL.trans ?_
      apply mul_le_mul_of_nonneg_right _ hsV.le
      apply mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (by linarith) _)
    have := pow_bound_aux hk1 ht hsV hξ hCc1 hL'
    nlinarith

end FlagConfig

end Halving.Forks
