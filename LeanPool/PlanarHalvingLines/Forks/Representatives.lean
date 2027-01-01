/-
Copyright (c) 2026 Qiyuan (Alex) Gu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qiyuan (Alex) Gu
-/
module

public import LeanPool.PlanarHalvingLines.Forks.Transfer

/-! # Selecting representatives of the slope cells -/

@[expose] public section

namespace Halving.Forks

open Finset Real

theorem split_le_two {a o b l : ℝ} (ha : 0 ≤ a) (ho : 0 ≤ o) (hb : b = a + o) (hl3 : l ≤ 1 / 3)
    (hal : a < l * b) :
    a * Real.log (b / a) + o * Real.log (b / o) ≤ 2 * (a * Real.log (b / a)) := by
  rcases ha.eq_or_lt with h0 | hapos
  · rw [← h0] at hb ⊢
    rw [zero_add] at hb
    rw [hb]
    rcases ho.eq_or_lt with h1 | h1
    · rw [← h1]; simp
    · rw [div_self h1.ne', Real.log_one]; simp
  · have hbpos : 0 < b := by linarith
    have hl0 : 0 < l := by
      by_contra h
      push Not at h
      nlinarith
    have h3 : 3 ≤ b / a := by
      rw [le_div_iff₀ hapos]; nlinarith
    have hlog1 : 1 ≤ Real.log (b / a) := by
      have := Real.log_le_log (by norm_num) h3
      linarith [log_three_gt_one]
    have hot : o * Real.log (b / o) ≤ a := by
      rcases ho.eq_or_lt with h1 | h1
      · rw [← h1]; simp [hapos.le]
      · have h2 := Real.log_le_sub_one_of_pos (div_pos hbpos h1)
        have e : o * (b / o) = b := by field_simp
        have := mul_le_mul_of_nonneg_left h2 h1.le
        nlinarith
    have := le_mul_of_one_le_right hapos.le hlog1
    linarith

theorem choice_core {N m b a ρ ρj τ c l l' : ℝ} (hm : 0 < m) (hN : 0 < N) (hτm : 4 ≤ τ * m)
    (hτN : 1 / (τ * m) ≤ (1 / N) ^ c) (hb : τ * N < b) (hbN : b ≤ N) (ha1 : 1 ≤ a)
    (hal : a < l * b) (hl3 : l ≤ 1 / 3) (hl0 : 0 < l) (hc0 : 0 < c) (hc1 : c ≤ 1)
    (hρj : 0 < ρj) (hcV : |b / N - ρ / m| ≤ 2 / m) (hcj : |a / N - ρj / m| ≤ 2 / m)
    (hl6 : Real.log 6 ≤ c / 2 * Real.log (1 / l)) (hll' : 6 * l ^ c ≤ l') :
    ρj < l' * ρ ∧ c / 2 * Real.log (b / a) ≤ Real.log (ρ / ρj) := by
  have hτ : 0 < τ := by
    by_contra h
    push Not at h
    nlinarith
  have hb0 : 0 < b := by have := mul_pos hτ hN; linarith
  have ha0 : 0 < a := by linarith
  obtain ⟨t, ht⟩ : ∃ t, t = a / b := ⟨_, rfl⟩
  have ht0 : 0 < t := by rw [ht]; exact div_pos ha0 hb0
  have htl : t < l := by rw [ht, div_lt_iff₀ hb0]; exact hal
  have hNt : 1 / N ≤ t := by
    rw [ht, div_le_div_iff₀ hN hb0]; nlinarith
  obtain ⟨T, hT⟩ : ∃ T, T = t ^ c := ⟨_, rfl⟩
  have hT0 : 0 < T := by rw [hT]; exact Real.rpow_pos_of_pos ht0 c
  have htT : t ≤ T := by
    have := Real.rpow_le_rpow_of_exponent_ge ht0 (by linarith) hc1
    rw [Real.rpow_one] at this
    rw [hT]; exact this
  have hNT : 1 / (τ * m) ≤ T :=
    hτN.trans (by rw [hT]; exact Real.rpow_le_rpow (div_pos one_pos hN).le hNt hc0.le)
  have hTl : 6 * T < l' := by
    have : T < l ^ c := by rw [hT]; exact Real.rpow_lt_rpow ht0.le htl hc0
    linarith
  have hτmT : 1 ≤ τ * m * T := by
    rw [div_le_iff₀ (mul_pos hτ hm)] at hNT; linarith
  have haT : a ≤ T * b := by
    have : a / b ≤ T := by rw [← ht]; exact htT
    rwa [div_le_iff₀ hb0] at this
  have e1 : b * m ≤ (ρ + 2) * N := by
    have h := (abs_le.mp hcV).2
    have : b / N ≤ (ρ + 2) / m := by rw [add_div]; linarith
    rwa [div_le_div_iff₀ hN hm] at this
  have e2 : (ρj - 2) * N ≤ a * m := by
    have h := (abs_le.mp hcj).1
    have : (ρj - 2) / m ≤ a / N := by rw [sub_div]; linarith
    rwa [div_le_div_iff₀ hm hN] at this
  have f1 : 4 * N ≤ τ * m * N := mul_le_mul_of_nonneg_right hτm hN.le
  have f2 : τ * N * m < b * m := mul_lt_mul_of_pos_right hb hm
  have f3 : 1 * N ≤ τ * m * T * N := mul_le_mul_of_nonneg_right hτmT hN.le
  have f4 : τ * N * (m * T) < b * (m * T) := mul_lt_mul_of_pos_right hb (mul_pos hm hT0)
  have f5 : a * m ≤ T * b * m := mul_le_mul_of_nonneg_right haT hm.le
  have g1 : b * m < 2 * (ρ * N) := by linarith
  have g2 : ρj * N < 3 * (T * b * m) := by linarith
  have hρ0 : 0 < ρ := by
    by_contra h
    push Not at h
    nlinarith [mul_pos hb0 hm]
  have g3 : 3 * T * (b * m) < 3 * T * (2 * (ρ * N)) :=
    mul_lt_mul_of_pos_left g1 (mul_pos (by norm_num) hT0)
  have h6 : ρj < 6 * T * ρ := by
    have : ρj * N < 6 * T * ρ * N := by linarith
    exact lt_of_mul_lt_mul_right this hN.le
  refine ⟨?_, ?_⟩
  · calc ρj < 6 * T * ρ := h6
      _ ≤ l' * ρ := mul_le_mul_of_nonneg_right hTl.le hρ0.le
  · have hlog := Real.log_lt_log hρj h6
    have h6T : (6 : ℝ) * T ≠ 0 := (mul_pos (by norm_num) hT0).ne'
    rw [Real.log_mul h6T hρ0.ne', Real.log_mul (by norm_num : (6 : ℝ) ≠ 0) hT0.ne'] at hlog
    have hlogT : Real.log T = c * (Real.log a - Real.log b) := by
      rw [hT, Real.log_rpow ht0, ht, Real.log_div ha0.ne' hb0.ne']
    have hlba : Real.log (b / a) = Real.log b - Real.log a := Real.log_div hb0.ne' ha0.ne'
    have hlρ : Real.log (ρ / ρj) = Real.log ρ - Real.log ρj := Real.log_div hρ0.ne' hρj.ne'
    have hl1 : Real.log (1 / l) ≤ Real.log (b / a) := by
      apply Real.log_le_log (div_pos one_pos hl0)
      rw [div_le_div_iff₀ hl0 ha0]; linarith
    have hl2 : c / 2 * Real.log (1 / l) ≤ c / 2 * Real.log (b / a) :=
      mul_le_mul_of_nonneg_left hl1 (by linarith)
    rw [hlρ]
    rw [hlba] at hl2 ⊢
    linarith

namespace FlagConfig

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] (C : FlagConfig Φ)

theorem rep_cell_lb {l l' τ c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1) (hl0 : 0 < l) (hl3 : l ≤ 1 / 3)
    (hl6 : Real.log 6 ≤ c / 2 * Real.log (1 / l)) (hll' : 6 * l ^ c ≤ l')
    (hτm : 4 ≤ τ * C.m) (hτN : 1 / (τ * C.m) ≤ (1 / (Fintype.card Φ : ℝ)) ^ c)
    (n : ℕ) (k j : ℤ) (hj : j = 2 * k ∨ j = 2 * k + 1)
    (hV : τ * Fintype.card Φ < ((cellSet C.θ C.S n k).card : ℝ))
    (ha1 : 1 ≤ ((cellSet C.θ C.S (n + 1) j).card : ℝ))
    (hal : ((cellSet C.θ C.S (n + 1) j).card : ℝ) < l * (cellSet C.θ C.S n k).card) :
    ((cellSet C.θ C.r (n + 1) j).card : ℝ) *
        (c / 2 * Real.log (((cellSet C.θ C.S n k).card : ℝ) / (cellSet C.θ C.S (n + 1) j).card)) ≤
      ∑ t ∈ cellSet C.θ C.r n k, (if C.repTree.rare l' n t then C.repTree.inc n t else 0) := by
  have hnn : 0 ≤ ∑ t ∈ cellSet C.θ C.r n k,
      (if C.repTree.rare l' n t then C.repTree.inc n t else 0) := by
    apply Finset.sum_nonneg; intro t _; split_ifs
    · exact inc_nonneg _ n t
    · exact le_rfl
  rcases (Nat.cast_nonneg ((cellSet C.θ C.r (n + 1) j).card) : (0 : ℝ) ≤ _).eq_or_lt with h0 | hρj
  · rw [← h0, zero_mul]; exact hnn
  have hm : (0 : ℝ) < C.m := by exact_mod_cast C.hm
  have hN : (0 : ℝ) < Fintype.card Φ := by
    rw [C.card_flags]; push_cast; exact mul_pos hm (by exact_mod_cast C.hF)
  have hbN : ((cellSet C.θ C.S n k).card : ℝ) ≤ Fintype.card Φ := by
    exact_mod_cast Finset.card_le_univ _
  obtain ⟨hrare, hlog⟩ := choice_core hm hN hτm hτN hV hbN ha1 hal hl3 hl0 hc0 hc1 hρj
    (C.cell_compare n k) (C.cell_compare (n + 1) j) hl6 hll'
  have hRc := cellSet_card_split (θ := C.θ) (x := C.r) n k
  have hmin : min ((cellSet C.θ C.r (n + 1) (2 * k)).card : ℝ)
      ((cellSet C.θ C.r (n + 1) (2 * k + 1)).card : ℝ) ≤ (cellSet C.θ C.r (n + 1) j).card := by
    rcases hj with rfl | rfl
    · exact min_le_left _ _
    · exact min_le_right _ _
  have hsum : ∑ t ∈ cellSet C.θ C.r n k, (if C.repTree.rare l' n t then C.repTree.inc n t else 0)
      = ((cellSet C.θ C.r (n + 1) (2 * k)).card : ℝ) *
          Real.log (((cellSet C.θ C.r n k).card : ℝ) / (cellSet C.θ C.r (n + 1) (2 * k)).card) +
        ((cellSet C.θ C.r (n + 1) (2 * k + 1)).card : ℝ) *
          Real.log (((cellSet C.θ C.r n k).card : ℝ) / (cellSet C.θ C.r (n + 1) (2 * k +
              1)).card) := by
    rw [Finset.sum_congr rfl (g := fun t => C.repTree.inc n t) (fun t ht => by
      have h' : C.repTree.rare l' n t := (cellTree_rare_iff ht).mpr (lt_of_le_of_lt hmin hrare)
      rw [ite_eq_left h'])]
    exact cellTree_sum_inc (θ := C.θ) (x := C.r) (hroot := C.rootr) (D := C.D) (hsep := C.sepr) n k
  have hterm : ∀ y : ℝ, 0 ≤ y → y ≤ ((cellSet C.θ C.r n k).card : ℝ) →
      0 ≤ y * Real.log (((cellSet C.θ C.r n k).card : ℝ) / y) := by
    intro y hy0 hyR
    rcases hy0.eq_or_lt with h | h
    · rw [← h]; simp
    · exact mul_nonneg hy0 (Real.log_nonneg (by rw [le_div_iff₀ h]; linarith))
  have hjterm : ((cellSet C.θ C.r (n + 1) j).card : ℝ) *
      Real.log (((cellSet C.θ C.r n k).card : ℝ) / (cellSet C.θ C.r (n + 1) j).card) ≤
      ∑ t ∈ cellSet C.θ C.r n k, (if C.repTree.rare l' n t then C.repTree.inc n t else 0) := by
    rw [hsum]
    have p1 : (0 : ℝ) ≤ (cellSet C.θ C.r (n + 1) (2 * k)).card := Nat.cast_nonneg _
    have p2 : (0 : ℝ) ≤ (cellSet C.θ C.r (n + 1) (2 * k + 1)).card := Nat.cast_nonneg _
    rcases hj with rfl | rfl
    · have := hterm _ p2 (by linarith)
      linarith
    · have := hterm _ p1 (by linarith)
      linarith
  calc _ ≤ ((cellSet C.θ C.r (n + 1) j).card : ℝ) *
        Real.log (((cellSet C.θ C.r n k).card : ℝ) / (cellSet C.θ C.r (n + 1) j).card) :=
        mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg _)
    _ ≤ _ := hjterm

/--
The filtered set `Fintype.piFinset (fun t => Finset.univ.filter (fun f => C.itv f = t))` used
by `FlagConfig`.
-/
noncomputable def choices : Finset (Fin C.m → Φ) :=
  Fintype.piFinset (fun t => Finset.univ.filter (fun f => C.itv f = t))

theorem mem_choices {ω : Fin C.m → Φ} : ω ∈ C.choices ↔ ∀ t, C.itv (ω t) = t := by
  unfold choices
  rw [Fintype.mem_piFinset]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

theorem card_choices : (C.choices.card : ℝ) = (C.F : ℝ) ^ C.m := by
  unfold choices
  rw [Fintype.card_piFinset, Finset.prod_congr rfl (fun t _ => C.hitv t), Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, Nat.cast_pow]

theorem sum_choices_card (p : Φ → Prop) [DecidablePred p] :
    ∑ ω ∈ C.choices, ((Finset.univ.filter (fun t => p (ω t))).card : ℝ) =
      ((Finset.univ.filter p).card : ℝ) * (C.F : ℝ) ^ (C.m - 1) := by
  have hfib : ∀ (t : Fin C.m) (f : Φ), C.itv f = t →
      ((C.choices.filter (fun ω => ω t = f)).card : ℝ) = (C.F : ℝ) ^ (C.m - 1) := by
    intro t f hf
    have hmem : f ∈ Finset.univ.filter (fun g => C.itv g = t) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hf
    unfold choices
    rw [Fintype.card_filter_piFinset_eq_of_mem
        (fun t => Finset.univ.filter (fun g => C.itv g = t)) t hmem,
      Finset.prod_congr rfl (fun j _ => C.hitv j), Finset.prod_const,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
      Nat.cast_pow]
  have hmaps : ∀ t : Fin C.m, ∀ ω ∈ C.choices, ω t ∈ Finset.univ.filter (fun f => C.itv f = t) := by
    intro t ω hω
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact C.mem_choices.mp hω t
  have h1 : ∀ t : Fin C.m, ∑ ω ∈ C.choices, (if p (ω t) then (1 : ℝ) else 0) =
      (∑ f ∈ Finset.univ.filter (fun f => C.itv f = t), (if p f then (1 : ℝ) else 0)) *
        (C.F : ℝ) ^ (C.m - 1) := by
    intro t
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun ω : Fin C.m → Φ => ω t) (hmaps t),
      Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro f hf
    have hf' : C.itv f = t := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf; exact hf
    rw [Finset.sum_congr rfl (g := fun _ => if p f then (1 : ℝ) else 0) (fun ω hω => by
      simp only [Finset.mem_filter] at hω
      rw [hω.2]), Finset.sum_const, nsmul_eq_mul, hfib t f hf']
    ring
  calc ∑ ω ∈ C.choices, ((Finset.univ.filter (fun t => p (ω t))).card : ℝ)
      = ∑ ω ∈ C.choices, ∑ t, (if p (ω t) then (1 : ℝ) else 0) := by
        apply Finset.sum_congr rfl; intro ω _
        rw [Finset.card_filter]; push_cast; rfl
    _ = ∑ t, ∑ ω ∈ C.choices, (if p (ω t) then (1 : ℝ) else 0) := Finset.sum_comm
    _ = ∑ t, (∑ f ∈ Finset.univ.filter (fun f => C.itv f = t), (if p f then (1 : ℝ) else 0)) *
          (C.F : ℝ) ^ (C.m - 1) := Finset.sum_congr rfl (fun t _ => h1 t)
    _ = (∑ f, (if p f then (1 : ℝ) else 0)) * (C.F : ℝ) ^ (C.m - 1) := by
        rw [← Finset.sum_mul,
          Finset.sum_fiberwise_of_maps_to (g := C.itv) (fun f _ => Finset.mem_univ _)]
    _ = ((Finset.univ.filter p).card : ℝ) * (C.F : ℝ) ^ (C.m - 1) := by
        rw [Finset.card_filter]; push_cast; rfl

/-- The of choice given by `C.withRep x.1 (C.mem_choices.mp x.2)`. -/
noncomputable def ofChoice (x : C.choices) : FlagConfig Φ :=
    C.withRep x.val (C.mem_choices.mp x.property)

/--
The sum over `t ∈ cellSet C.θ (C.ofChoice x).r n k` of `(if (C.ofChoice x).repTree.rare l' n
t then (C.ofChoice x).repTree.inc n t else 0)`.
-/
noncomputable def repCell (l' : ℝ) (x : C.choices) (n : ℕ) (k : ℤ) : ℝ :=
  ∑ t ∈ cellSet C.θ (C.ofChoice x).r n k,
    (if (C.ofChoice x).repTree.rare l' n t then (C.ofChoice x).repTree.inc n t else 0)

theorem cell_choice {l l' τ c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1) (hl0 : 0 < l) (hl3 : l ≤ 1 / 3)
    (hl6 : Real.log 6 ≤ c / 2 * Real.log (1 / l)) (hll' : 6 * l ^ c ≤ l')
    (hτm : 4 ≤ τ * C.m) (hτN : 1 / (τ * C.m) ≤ (1 / (Fintype.card Φ : ℝ)) ^ c) (n : ℕ) (k : ℤ) :
    (∑ f ∈ cellSet C.θ C.S n k,
      (if τ * Fintype.card Φ < (C.realTree.node n f).card ∧ C.realTree.rare l n f
        then C.realTree.inc n f else 0)) * (C.F : ℝ) ^ (C.m - 1)
      ≤ 4 / c * ∑ x ∈ C.choices.attach, C.repCell l' x n k := by
  classical
  have hF : (0 : ℝ) < C.F := by exact_mod_cast C.hF
  have hK : (0 : ℝ) < (C.F : ℝ) ^ (C.m - 1) := by positivity
  have hRnn : ∀ x : C.choices, 0 ≤ C.repCell l' x n k := by
    intro x; unfold repCell; apply Finset.sum_nonneg; intro t _; split_ifs
    · exact inc_nonneg _ n t
    · exact le_rfl
  have hRHS : 0 ≤ 4 / c * ∑ x ∈ C.choices.attach, C.repCell l' x n k :=
    mul_nonneg (by positivity) (Finset.sum_nonneg (fun x _ => hRnn x))
  set N : ℝ := ((Fintype.card Φ : ℕ) : ℝ) with hN
  set W := cellSet C.θ C.S n k with hW
  set W1 := cellSet C.θ C.S (n + 1) (2 * k) with hW1
  set W2 := cellSet C.θ C.S (n + 1) (2 * k + 1) with hW2
  by_cases hcase : W.Nonempty ∧ τ * N < W.card ∧ min (W1.card : ℝ) (W2.card : ℝ) < l * W.card
  swap
  · have : ∑ f ∈ W, (if τ * N < (C.realTree.node n f).card ∧ C.realTree.rare l n f
        then C.realTree.inc n f else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro f hf
      rw [ite_eq_right]
      rintro ⟨h1, h2⟩
      apply hcase
      refine ⟨⟨f, hf⟩, ?_, ?_⟩
      · rw [show C.realTree.node n f = W from cellTree_node_eq hf] at h1; exact h1
      · exact (cellTree_rare_iff hf).mp h2
    rw [this, zero_mul]
    exact hRHS
  obtain ⟨⟨f0, hf0⟩, hpre, hrare⟩ := hcase
  have hsumW : ∑ f ∈ W, (if τ * N < (C.realTree.node n f).card ∧ C.realTree.rare l n f
      then C.realTree.inc n f else 0) = ∑ f ∈ W, C.realTree.inc n f := by
    apply Finset.sum_congr rfl
    intro f hf
    rw [ite_eq_left]
    refine ⟨?_, (cellTree_rare_iff hf).mpr hrare⟩
    rw [show C.realTree.node n f = W from cellTree_node_eq hf]; exact hpre
  have hinc := cellTree_sum_inc (θ := C.θ) (x := C.S) (hroot := C.rootS) (D := C.D)
    (hsep := C.sepS) n k
  change ∑ i ∈ W, C.realTree.inc n i = _ at hinc
  have hWc := cellSet_card_split (θ := C.θ) (x := C.S) n k
  rw [← hW1, ← hW2, ← hW] at hWc
  rw [← hW1, ← hW2, ← hW] at hinc
  rw [hsumW, hinc]
  obtain ⟨j, hj, hjl, hreal⟩ : ∃ j : ℤ, (j = 2 * k ∨ j = 2 * k + 1) ∧
      ((cellSet C.θ C.S (n + 1) j).card : ℝ) < l * W.card ∧
      (W1.card : ℝ) * Real.log ((W.card : ℝ) / W1.card) +
          (W2.card : ℝ) * Real.log ((W.card : ℝ) / W2.card) ≤
        2 * (((cellSet C.θ C.S (n + 1) j).card : ℝ) *
          Real.log ((W.card : ℝ) / (cellSet C.θ C.S (n + 1) j).card)) := by
    rcases min_choice (W1.card : ℝ) (W2.card : ℝ) with h | h
    · rw [h] at hrare
      refine ⟨2 * k, Or.inl rfl, hrare, ?_⟩
      change (W1.card : ℝ) * Real.log ((W.card : ℝ) / W1.card) +
          (W2.card : ℝ) * Real.log ((W.card : ℝ) / W2.card) ≤
        2 * ((W1.card : ℝ) * Real.log ((W.card : ℝ) / W1.card))
      exact split_le_two (Nat.cast_nonneg _) (Nat.cast_nonneg _) hWc hl3 hrare
    · rw [h] at hrare
      refine ⟨2 * k + 1, Or.inr rfl, hrare, ?_⟩
      change (W1.card : ℝ) * Real.log ((W.card : ℝ) / W1.card) +
          (W2.card : ℝ) * Real.log ((W.card : ℝ) / W2.card) ≤
        2 * ((W2.card : ℝ) * Real.log ((W.card : ℝ) / W2.card))
      have := split_le_two (o := (W1.card : ℝ)) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
        (by rw [hWc]; ring) hl3 hrare
      linarith
  rcases (Nat.cast_nonneg ((cellSet C.θ C.S (n + 1) j).card) : (0 : ℝ) ≤ _).eq_or_lt
    with h0 | hapos
  · rw [← h0, zero_mul, mul_zero] at hreal
    calc _ ≤ 0 * (C.F : ℝ) ^ (C.m - 1) := mul_le_mul_of_nonneg_right hreal hK.le
      _ = 0 := zero_mul _
      _ ≤ _ := hRHS
  have ha1 : (1 : ℝ) ≤ (cellSet C.θ C.S (n + 1) j).card := by
    have : (cellSet C.θ C.S (n + 1) j).card ≠ 0 := by exact_mod_cast hapos.ne'
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr this
  set aj : ℝ := ((cellSet C.θ C.S (n + 1) j).card : ℝ) with haj
  set Lg : ℝ := c / 2 * Real.log ((W.card : ℝ) / aj) with hLg
  have hper : ∀ x : C.choices, ((cellSet C.θ (C.ofChoice x).r (n + 1) j).card : ℝ) * Lg ≤
      C.repCell l' x n k := fun x =>
    (C.ofChoice x).rep_cell_lb hc0 hc1 hl0 hl3 hl6 hll' hτm hτN n k j hj hpre ha1 hjl
  have havg : ∑ x ∈ C.choices.attach, ((cellSet C.θ (C.ofChoice x).r (n + 1) j).card : ℝ) =
      aj * (C.F : ℝ) ^ (C.m - 1) := by
    calc ∑ x ∈ C.choices.attach, ((cellSet C.θ (C.ofChoice x).r (n + 1) j).card : ℝ)
        = ∑ ω ∈ C.choices,
            ((Finset.univ.filter (fun t => cidx C.θ (n + 1) (C.S (ω t)) = j)).card : ℝ) :=
          Finset.sum_attach C.choices
            (fun ω => ((Finset.univ.filter (fun t => cidx C.θ (n + 1) (C.S (ω t)) = j)).card : ℝ))
      _ = aj * (C.F : ℝ) ^ (C.m - 1) := C.sum_choices_card (fun f => cidx C.θ (n + 1) (C.S f) = j)
  have hsumlb : aj * (C.F : ℝ) ^ (C.m - 1) * Lg ≤ ∑ x ∈ C.choices.attach, C.repCell l' x n k := by
    rw [← havg, Finset.sum_mul]
    exact Finset.sum_le_sum (fun x _ => hper x)
  calc _ ≤ 2 * (aj * Real.log ((W.card : ℝ) / aj)) * (C.F : ℝ) ^ (C.m - 1) :=
        mul_le_mul_of_nonneg_right hreal hK.le
    _ = c / c * (2 * (aj * Real.log ((W.card : ℝ) / aj)) * (C.F : ℝ) ^ (C.m - 1)) := by
        rw [div_self hc0.ne', one_mul]
    _ = 4 / c * (aj * (C.F : ℝ) ^ (C.m - 1) * Lg) := by rw [hLg]; ring
    _ ≤ 4 / c * ∑ x ∈ C.choices.attach, C.repCell l' x n k :=
        mul_le_mul_of_nonneg_left hsumlb (by positivity)

theorem transfer_choice {l l' τ c X : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1)
    (hl0 : 0 < l) (hl3 : l ≤ 1 / 3) (hl6 : Real.log 6 ≤ c / 2 * Real.log (1 / l))
    (hll' : 6 * l ^ c ≤ l')
    (hτm : 4 ≤ τ * C.m) (hτN : 1 / (τ * C.m) ≤ (1 / (Fintype.card Φ : ℝ)) ^ c)
    (hX : ∀ (ω : Fin C.m → Φ) (hω : ∀ t, C.itv (ω t) = t),
      (C.withRep ω hω).repTree.rareSum l' ≤ X) :
    C.RR l τ ≤ 4 / c * C.F * X := by
  classical
  have hF : (0 : ℝ) < C.F := by exact_mod_cast C.hF
  have hK : (0 : ℝ) < (C.F : ℝ) ^ (C.m - 1) := by positivity
  set U : ℕ → Finset ℤ := fun n => Finset.univ.image (fun f => cidx C.θ n (C.S f)) with hU
  have hUS : ∀ n f, cidx C.θ n (C.S f) ∈ U n := fun n f =>
    Finset.mem_image_of_mem _ (Finset.mem_univ f)
  have hRR : C.RR l τ = ∑ n ∈ Finset.range C.D, ∑ k ∈ U n, ∑ f ∈ cellSet C.θ C.S n k,
      (if τ * Fintype.card Φ < (C.realTree.node n f).card ∧ C.realTree.rare l n f
        then C.realTree.inc n f else 0) := by
    unfold RR
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro n _
    exact sum_by_cells C.θ C.S n (U n) (hUS n) _
  have hRep : ∀ x : C.choices, (C.ofChoice x).repTree.rareSum l' =
      ∑ n ∈ Finset.range C.D, ∑ k ∈ U n, C.repCell l' x n k := by
    intro x
    unfold NodeTree.rareSum
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro n _
    exact sum_by_cells C.θ (C.ofChoice x).r n (U n) (fun t => hUS n (x.val t)) _
  have htot : ∑ x ∈ C.choices.attach, (C.ofChoice x).repTree.rareSum l' ≤
      (C.F : ℝ) ^ C.m * X := by
    calc ∑ x ∈ C.choices.attach, (C.ofChoice x).repTree.rareSum l'
        ≤ ∑ x ∈ C.choices.attach, X :=
          Finset.sum_le_sum (fun x _ => hX x.val (C.mem_choices.mp x.property))
      _ = (C.F : ℝ) ^ C.m * X := by
          rw [Finset.sum_const, Finset.card_attach, nsmul_eq_mul, C.card_choices]
  have hmain : C.RR l τ * (C.F : ℝ) ^ (C.m - 1) ≤
      4 / c * ∑ x ∈ C.choices.attach, (C.ofChoice x).repTree.rareSum l' := by
    rw [hRR, Finset.sum_mul]
    calc ∑ n ∈ Finset.range C.D, (∑ k ∈ U n, ∑ f ∈ cellSet C.θ C.S n k,
          (if τ * Fintype.card Φ < (C.realTree.node n f).card ∧ C.realTree.rare l n f
            then C.realTree.inc n f else 0)) * (C.F : ℝ) ^ (C.m - 1)
        = ∑ n ∈ Finset.range C.D, ∑ k ∈ U n, (∑ f ∈ cellSet C.θ C.S n k,
          (if τ * Fintype.card Φ < (C.realTree.node n f).card ∧ C.realTree.rare l n f
            then C.realTree.inc n f else 0)) * (C.F : ℝ) ^ (C.m - 1) := by
          apply Finset.sum_congr rfl; intro n _; rw [Finset.sum_mul]
      _ ≤ ∑ n ∈ Finset.range C.D, ∑ k ∈ U n, 4 / c * ∑ x ∈ C.choices.attach, C.repCell l' x n k :=
          Finset.sum_le_sum (fun n _ => Finset.sum_le_sum (fun k _ =>
            C.cell_choice hc0 hc1 hl0 hl3 hl6 hll' hτm hτN n k))
      _ = ∑ n ∈ Finset.range C.D, ∑ k ∈ U n, ∑ x ∈ C.choices.attach, 4 / c *
          C.repCell l' x n k := by
          simp_rw [Finset.mul_sum]
      _ = ∑ x ∈ C.choices.attach, ∑ n ∈ Finset.range C.D, ∑ k ∈ U n, 4 / c *
          C.repCell l' x n k := by
          symm
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro n _
          exact Finset.sum_comm
      _ = 4 / c * ∑ x ∈ C.choices.attach, (C.ofChoice x).repTree.rareSum l' := by
          simp_rw [hRep, Finset.mul_sum]
  have hFm : (C.F : ℝ) ^ C.m = (C.F : ℝ) ^ (C.m - 1) * C.F := by
    rw [← pow_succ, Nat.sub_add_cancel C.hm]
  have hfin : C.RR l τ * (C.F : ℝ) ^ (C.m - 1) ≤ 4 / c * C.F * X * (C.F : ℝ) ^ (C.m - 1) := by
    calc _ ≤ 4 / c * ∑ x ∈ C.choices.attach, (C.ofChoice x).repTree.rareSum l' := hmain
      _ ≤ 4 / c * ((C.F : ℝ) ^ C.m * X) := mul_le_mul_of_nonneg_left htot (by positivity)
      _ = _ := by rw [hFm]; ring
  exact le_of_mul_le_mul_right hfin hK

end FlagConfig

end Halving.Forks
