/-
Copyright (c) 2026 Qiyuan (Alex) Gu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qiyuan (Alex) Gu
-/
module

public import LeanPool.PlanarHalvingLines.SlopeTree.Lemma41Sweep
public import LeanPool.PlanarHalvingLines.SlopeTree.Activity

/-! # The variation estimate on sweep intervals -/

@[expose] public section

namespace Halving.SlopeTreeGeom

open Finset
open Halving.Flags Halving.Forks Halving.SlopeTree

/-- The ci lemma4 1 given by `8 * 2 ^ ξ * CL_lemma4_1 ξ (2 * b1 + 8)`. -/
noncomputable def CI_lemma4_1 (ξ : ℝ) (b1 : ℕ) : ℝ := 8 * 2 ^ ξ * CL_lemma4_1 ξ (2 * b1 + 8)

theorem card_sub {N : ℕ} (A : Finset (Fin N)) (p : Fin N → Prop) [DecidablePred p] :
    ((univ : Finset {i // i ∈ A}).filter fun P => p P.val).card = (A.filter p).card := by
  rw [← card_map (Function.Embedding.subtype (· ∈ A))]
  congr 1
  ext i
  simp only [mem_map, mem_filter, mem_univ, true_and, Function.Embedding.coe_subtype]
  constructor
  · rintro ⟨P, hP, rfl⟩
    exact ⟨P.property, hP⟩
  · rintro ⟨hi, hp⟩
    exact ⟨⟨i, hi⟩, hp, rfl⟩
theorem marked_eq_of_thr {ι : Type*} [Fintype ι] (C : Sweep ι) (s θ : ℝ)
    (S : Finset ι) (hS : ∀ P, P ∈ S ↔ θ < C.val P s) : C.marked S.card s = S := by
  classical
  ext P
  rw [DFunAux.mem_marked]
  constructor
  · intro h
    by_contra hP
    have hle : C.val P s ≤ θ := not_lt.1 (fun h' => hP ((hS P).2 h'))
    have hsub : S ⊆ univ.filter fun Q => C.val P s < C.val Q s := by
      intro Q hQ
      simp only [mem_filter, mem_univ, true_and]
      exact lt_of_le_of_lt hle ((hS Q).1 hQ)
    exact absurd (card_le_card hsub) (not_le.2 h)
  · intro hP
    have h1 : (univ.filter fun Q => C.val P s < C.val Q s) ⊆ S.erase P := by
      intro Q hQ
      simp only [mem_filter, mem_univ, true_and] at hQ
      refine mem_erase.2 ⟨fun h => ?_, (hS Q).2 (lt_trans ((hS P).1 hP) hQ)⟩
      rw [h] at hQ
      exact lt_irrefl _ hQ
    calc _ ≤ (S.erase P).card := card_le_card h1
      _ < S.card := card_erase_lt_of_mem hP

section Setup

variable {N : ℕ} (F : FlagSetup N)

theorem exists_perturb : ∃ y' : Fin N → ℝ,
    (∀ j ≤ F.T, ∀ i, i ∈ F.M j ↔ F.θ j < F.σ j * F.x i - y' i) ∧
    (∀ j ≤ F.T, Function.Injective fun i => F.σ j * F.x i - y' i) := by
  classical
  obtain ⟨γ, hγ, hγle⟩ : ∃ γ : ℝ, 0 < γ ∧
      ∀ j ≤ F.T, ∀ i, γ ≤ |F.σ j * F.x i - F.y i - F.θ j| := by
    by_cases hP : ((range (F.T + 1)) ×ˢ (univ : Finset (Fin N))).Nonempty
    · refine ⟨((range (F.T + 1)) ×ˢ (univ : Finset (Fin N))).inf' hP
        (fun p => |F.σ p.1 * F.x p.2 - F.y p.2 - F.θ p.1|), ?_, ?_⟩
      · rw [Finset.lt_inf'_iff]
        rintro ⟨j, i⟩ hp
        have hj : j ≤ F.T := by
          have := (mem_product.1 hp).1
          rw [mem_range] at this
          omega
        exact abs_pos.2 (sub_ne_zero.2 (F.thr.noTie j (Nat.zero_le _) hj i))
      · intro j hj i
        have hmem : (j, i) ∈ (range (F.T + 1)) ×ˢ (univ : Finset (Fin N)) :=
          mem_product.2 ⟨mem_range.2 (by omega), mem_univ i⟩
        exact Finset.inf'_le (fun p : ℕ × Fin N => |F.σ p.1 * F.x p.2 - F.y p.2 - F.θ p.1|) hmem
    · refine ⟨1, one_pos, fun j hj i => ?_⟩
      exact absurd ⟨(j, i), mem_product.2 ⟨mem_range.2 (by omega), mem_univ i⟩⟩ hP
  set Bad : Finset ℝ := ((range (F.T + 1)) ×ˢ (univ : Finset (Fin N × Fin N))).image
    (fun p => ((F.σ p.1 * F.x p.2.1 - F.y p.2.1) - (F.σ p.1 * F.x p.2.2 - F.y p.2.2)) /
      (((p.2.1 : ℕ) : ℝ) - ((p.2.2 : ℕ) : ℝ))) with hBad
  have hpos : (0 : ℝ) < γ / (N + 1) := by positivity
  obtain ⟨ε, hε, hεB⟩ := (Set.Ioo_infinite hpos).exists_notMem_finset Bad
  rw [Set.mem_Ioo] at hε
  have hεi : ∀ i : Fin N, 0 ≤ ε * ((i : ℕ) : ℝ) ∧ ε * ((i : ℕ) : ℝ) < γ := by
    intro i
    have hi : ((i : ℕ) : ℝ) ≤ N := by exact_mod_cast i.isLt.le
    refine ⟨mul_nonneg hε.1.le (Nat.cast_nonneg _), ?_⟩
    have h1 : ε * (N + 1) < γ := by
      have := hε.2
      rw [lt_div_iff₀ (by positivity)] at this
      exact this
    nlinarith [hε.1]
  refine ⟨fun i => F.y i + ε * ((i : ℕ) : ℝ), ?_, ?_⟩
  · intro j hj i
    rw [F.mem_M]
    have hg := hγle j hj i
    obtain ⟨h0, h1⟩ := hεi i
    constructor
    · intro h
      rw [abs_of_pos (by linarith)] at hg
      linarith
    · intro h
      by_contra h'
      rw [not_lt] at h'
      rw [abs_of_nonpos (by linarith)] at hg
      linarith
  · intro j hj i i' h
    by_contra hne
    apply hεB
    rw [hBad, mem_image]
    refine ⟨(j, i, i'), mem_product.2 ⟨mem_range.2 (by omega), mem_univ _⟩, ?_⟩
    have hii : ((i : ℕ) : ℝ) - ((i' : ℕ) : ℝ) ≠ 0 := by
      intro h0
      apply hne
      exact Fin.ext (by exact_mod_cast sub_eq_zero.1 h0)
    simp only at h ⊢
    rw [div_eq_iff hii]
    linear_combination h

/--
The activity sw given by `⟨fun P => F.x P.1, fun P => y' P.1, fun _ _ h => Subtype.ext (F.hx
h)⟩`.
-/
def actSw (y' : Fin N → ℝ) (A : Finset (Fin N)) : Sweep {i // i ∈ A} :=
  ⟨fun P => F.x P.val, fun P => y' P.val, fun _ _ h => Subtype.ext (F.hx h)⟩

theorem actSw_generic {y' : Fin N → ℝ}
    (hy2 : ∀ j ≤ F.T, Function.Injective fun i => F.σ j * F.x i - y' i) (A : Finset (Fin N))
    {j : ℕ} (hj : j ≤ F.T) : (actSw F y' A).Generic (F.σ j) :=
  fun _ _ h => Subtype.ext (hy2 j hj h)

theorem cardA_const {α β : ℝ} {j j' : ℕ} (hj : j ∈ St F α β) (hj' : j' ∈ St F α β) :
    ((actSet F α β).filter (· ∈ F.M j)).card = ((actSet F α β).filter (· ∈ F.M j')).card := by
  set A := actSet F α β with hA
  have e1 : ∀ j, (A.filter (· ∈ F.M j)).card + ((F.M j).filter (· ∉ A)).card = (F.M j).card := by
    intro j
    rw [Finset.filter_mem_eq_inter, Finset.inter_comm, ← Finset.filter_mem_eq_inter]
    exact Finset.card_filter_add_card_filter_not _
  have e2 : (F.M j).filter (· ∉ A) = (F.M j').filter (· ∉ A) := by
    ext i
    simp only [mem_filter]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨?_, h2⟩
      by_contra h3
      exact h2 ((mem_actSet F).2 ⟨j, hj, j', hj', h1, h3⟩)
    · rintro ⟨h1, h2⟩
      refine ⟨?_, h2⟩
      by_contra h3
      exact h2 ((mem_actSet F).2 ⟨j', hj', j, hj, h1, h3⟩)
  have e3 : (F.M j).card = (F.M j').card := by
    have h1 : (F.M j).card = (F.M 0).card := F.thr.rank j (Nat.zero_le _) ((mem_St F).1 hj).1
    have h2 : (F.M j').card = (F.M 0).card := F.thr.rank j' (Nat.zero_le _) ((mem_St F).1 hj').1
    rw [h1, h2]
  have := e1 j
  have := e1 j'
  rw [e2] at *
  omega

theorem marked_St {y' : Fin N → ℝ}
    (hy1 : ∀ j ≤ F.T, ∀ i, i ∈ F.M j ↔ F.θ j < F.σ j * F.x i - y' i)
    {α β : ℝ} {j j0 : ℕ} (hj : j ∈ St F α β) (hj0 : j0 ∈ St F α β) :
    (actSw F y' (actSet F α β)).marked ((actSet F α β).filter (· ∈ F.M j0)).card (F.σ j) =
      univ.filter fun P => P.val ∈ F.M j := by
  rw [cardA_const F hj0 hj, ← card_sub (actSet F α β) (· ∈ F.M j)]
  apply marked_eq_of_thr _ (F.σ j) (F.θ j)
  intro P
  simp only [mem_filter, mem_univ, true_and]
  exact hy1 j ((mem_St F).1 hj).1 P.val

open Classical in
theorem lemma4_1itv {y' : Fin N → ℝ}
    (hy1 : ∀ j ≤ F.T, ∀ i, i ∈ F.M j ↔ F.θ j < F.σ j * F.x i - y' i)
    (hy2 : ∀ j ≤ F.T, Function.Injective fun i => F.σ j * F.x i - y' i)
    {ξ : ℝ} (hξ : 0 < ξ) (b1 : ℕ) (α β s₀ : ℝ) (W : Finset (Fin F.m))
    (hW : ∀ t ∈ W, α ≤ F.σ (F.u t) ∧ F.σ (F.v t) ≤ β ∧ (F.σ (F.v t) < s₀ ∨ s₀ < F.σ (F.u t)))
    (hB : ∀ (pos : Bool) (i : ℤ), ((W.image (fun t : Fin F.m => F.σ (F.u t)) ∪
      W.image (fun t : Fin F.m => F.σ (F.v t))).filter (fun e => inDyadicRange s₀ pos i e)).card
          ≤ b1) :
    (W.card : ℝ) * F.b ≤ CL_lemma4_1 ξ b1 * (2 * W.card : ℝ) ^ ξ * actF F α β := by
  classical
  have hRHS : 0 ≤ CL_lemma4_1 ξ b1 * (2 * W.card : ℝ) ^ ξ * actF F α β := by
    have := CL_lemma4_1_nonneg ξ b1
    have := actF_nonneg F α β
    positivity
  rcases W.eq_empty_or_nonempty with hWe | ⟨t0, ht0⟩
  · calc (W.card : ℝ) * F.b = 0 := by rw [hWe]; simp
      _ ≤ _ := hRHS
  set A := actSet F α β with hA
  have huT : ∀ t : Fin F.m, F.u t ≤ F.T := fun t => u_le_T F t.isLt
  have hvT : ∀ t : Fin F.m, F.v t ≤ F.T := fun t => F.vT t t.isLt
  have huv : ∀ t : Fin F.m, F.u t < F.v t := fun t => F.uv t t.isLt
  have huSt : ∀ t ∈ W, F.u t ∈ St F α β := fun t ht =>
    (mem_St F).2 ⟨huT t, (hW t ht).1, (F.σ_le_σ (huv t).le (hvT t)).trans (hW t ht).2.1⟩
  have hvSt : ∀ t ∈ W, F.v t ∈ St F α β := fun t ht =>
    (mem_St F).2 ⟨hvT t, (hW t ht).1.trans (F.σ_le_σ (huv t).le (hvT t)), (hW t ht).2.1⟩
  set R0 := (A.filter (· ∈ F.M (F.u t0))).card with hR0
  set Cs := actSw F y' A with hCs
  have hmk : ∀ j ∈ St F α β, Cs.marked R0 (F.σ j) = univ.filter fun P => P.val ∈ F.M j :=
    fun j hj => marked_St F hy1 hj (huSt t0 ht0)
  set E : Finset ℕ := W.image (fun t : Fin F.m => F.u t) ∪ W.image (fun t : Fin F.m => F.v t)
    with hE
  have hEmem : ∀ e ∈ E, ∃ t ∈ W, e = F.u t ∨ e = F.v t := by
    intro e he
    rcases mem_union.1 he with h | h
    · obtain ⟨t, ht, rfl⟩ := mem_image.1 h
      exact ⟨t, ht, Or.inl rfl⟩
    · obtain ⟨t, ht, rfl⟩ := mem_image.1 h
      exact ⟨t, ht, Or.inr rfl⟩
  have hET : ∀ e ∈ E, e ≤ F.T := by
    intro e he
    obtain ⟨t, -, h | h⟩ := hEmem e he <;> rw [h]
    · exact huT t
    · exact hvT t
  have hσE : ∀ e ∈ E, ∀ e' ∈ E, e < e' → F.σ e < F.σ e' :=
    fun e _ e' he' h => F.σ_lt_σ h (hET e' he')
  have hgen : ∀ e ∈ E, Cs.Generic (F.σ e) := fun e he => actSw_generic F hy2 A (hET e he)
  have hne : ∀ e ∈ E, F.σ e ≠ s₀ := by
    intro e he
    obtain ⟨t, ht, h | h⟩ := hEmem e he <;> rw [h] <;> have h2 := F.σ_le_σ (huv t).le (hvT t) <;>
      rcases (hW t ht).2.2 with h1 | h1
    · exact ne_of_lt (lt_of_le_of_lt h2 h1)
    · exact ne_of_gt h1
    · exact ne_of_lt h1
    · exact ne_of_gt (lt_of_lt_of_le h1 h2)
  have hdyadicRange : ∀ (pos : Bool) (i : ℤ), (E.filter fun e => inDyadicRange s₀ pos i
      (F.σ e)).card ≤ b1 := by
    intro pos i
    refine le_trans ?_ (hB pos i)
    rw [← card_image_of_injOn (f := F.σ) (s := E.filter fun e => inDyadicRange s₀ pos i (F.σ e)) ?_]
    · apply card_le_card
      intro x hx
      obtain ⟨e, he, rfl⟩ := mem_image.1 hx
      simp only [mem_filter] at he ⊢
      refine ⟨?_, he.2⟩
      obtain ⟨t, ht, h | h⟩ := hEmem e he.1 <;> rw [h]
      · exact mem_union_left _ (mem_image_of_mem (fun t : Fin F.m => F.σ (F.u t)) ht)
      · exact mem_union_right _ (mem_image_of_mem (fun t : Fin F.m => F.σ (F.v t)) ht)
    · intro e he e' he' h
      simp only [coe_filter, Set.mem_ofPred_eq] at he he'
      exact σ_inj F (hET e he.1) (hET e' he'.1) h
  have hcons : ∀ t ∈ W, ∀ e ∈ E, ¬ (F.u t < e ∧ e < F.v t) := by
    intro t _ e he ⟨h1, h2⟩
    obtain ⟨t', _, h | h⟩ := hEmem e he <;> rw [h] at h1 h2
    · rcases lt_trichotomy t t' with htt | htt | htt
      · have := F.v_le_u (show (t : ℕ) < t' from htt) t'.isLt
        omega
      · rw [htt] at h1
        omega
      · have := F.v_le_u (show (t' : ℕ) < t from htt) t.isLt
        have := huv t'
        omega
    · rcases lt_trichotomy t t' with htt | htt | htt
      · have := F.v_le_u (show (t : ℕ) < t' from htt) t'.isLt
        have := huv t'
        omega
      · rw [htt] at h2
        omega
      · have := F.v_le_u (show (t' : ℕ) < t from htt) t.isLt
        omega
  have hinj : ∀ t ∈ W, ∀ t' ∈ W, F.u t = F.u t' → t = t' := by
    intro t _ t' _ h
    rcases lt_trichotomy t t' with htt | htt | htt
    · have := F.v_le_u (show (t : ℕ) < t' from htt) t'.isLt
      have := huv t
      omega
    · exact htt
    · have := F.v_le_u (show (t' : ℕ) < t from htt) t.isLt
      have := huv t'
      omega
  have key := rk_bound hξ b1 Cs R0 (w := 1 / (N : ℝ)) (by positivity) F.σ E hσE hgen s₀ hne
    hdyadicRange W (fun t : Fin F.m => F.u t) (fun t : Fin F.m => F.v t)
    (fun t ht => mem_union_left _ (mem_image_of_mem (fun t : Fin F.m => F.u t) ht))
    (fun t ht => mem_union_right _ (mem_image_of_mem (fun t : Fin F.m => F.v t) ht))
    (fun t _ => huv t) hcons hinj
  have hterm : ∀ t ∈ W, (1 / (N : ℝ)) *
      ((Cs.marked R0 (F.σ (F.u t)) \ Cs.marked R0 (F.σ (F.v t))).card : ℝ) = F.b := by
    intro t ht
    rw [hmk _ (huSt t ht), hmk _ (hvSt t ht)]
    have hL : (univ.filter fun P : {i // i ∈ A} => P.val ∈ F.M (F.u t)) \
        (univ.filter fun P : {i // i ∈ A} => P.val ∈ F.M (F.v t)) =
        univ.filter fun P : {i // i ∈ A} => P.val ∈ F.L t := by
      ext P
      simp only [mem_sdiff, mem_filter, mem_univ, true_and, FlagSetup.L]
    rw [hL, card_sub A (· ∈ F.L t)]
    have hLA : A.filter (· ∈ F.L t) = F.L t := by
      ext i
      simp only [mem_filter]
      constructor
      · exact fun h => h.2
      · intro h
        refine ⟨?_, h⟩
        rw [hA, mem_actSet]
        have h' := h
        unfold FlagSetup.L at h'
        rw [mem_sdiff] at h'
        exact ⟨F.u t, huSt t ht, F.v t, hvSt t ht, h'.1, h'.2⟩
    rw [hLA, F.card_L t.isLt]
    unfold FlagSetup.b
    ring
  have hsum : ∑ t ∈ W, (1 / (N : ℝ)) *
      ((Cs.marked R0 (F.σ (F.u t)) \ Cs.marked R0 (F.σ (F.v t))).card : ℝ) = W.card * F.b := by
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
  have hcardA : (1 / (N : ℝ)) * (Fintype.card {i // i ∈ A} : ℝ) = actF F α β := by
    rw [Fintype.card_coe]
    unfold actF
    ring
  have hE2 : (E.card : ℝ) ≤ 2 * W.card := by
    have h1 : E.card ≤ _ :=
      card_union_le (W.image fun t : Fin F.m => F.u t) (W.image fun t : Fin F.m => F.v t)
    have h2 := card_image_le (s := W) (f := fun t : Fin F.m => F.u t)
    have h3 := card_image_le (s := W) (f := fun t : Fin F.m => F.v t)
    have : E.card ≤ 2 * W.card := by omega
    exact_mod_cast this
  have hpow : (E.card : ℝ) ^ ξ ≤ (2 * W.card : ℝ) ^ ξ :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) hE2 hξ.le
  rw [← hsum]
  have hC := CL_lemma4_1_nonneg ξ b1
  have hact := actF_nonneg F α β
  calc _ ≤ CL_lemma4_1 ξ b1 * (E.card : ℝ) ^ ξ * ((1 / (N : ℝ)) * Fintype.card {i // i ∈ A}) := key
    _ = CL_lemma4_1 ξ b1 * (E.card : ℝ) ^ ξ * actF F α β := by rw [hcardA]
    _ ≤ CL_lemma4_1 ξ b1 * (2 * W.card : ℝ) ^ ξ * actF F α β := by gcongr

end Setup

open Classical in
theorem dyadicRange_count (K K' : Finset ℕ) (hK' : K' ⊆ K) (J : ℕ → ℝ × ℝ) (s₀ : ℝ) (b1 : ℕ)
    (hdisj : ∀ k ∈ K, ∀ k' ∈ K, k ≠ k' → (J k).2 ≤ (J k').1 ∨ (J k').2 ≤ (J k).1)
    (hnd : ∀ k ∈ K', (J k).1 < (J k).2)
    (hdyadicRange : ∀ (pos : Bool) (i : ℤ), ((K.image (fun k => (J k).1) ∪
      K.image (fun k => (J k).2)).filter (fun e => inDyadicRange s₀ pos i e)).card ≤ b1)
    (σ : ℕ → ℝ) (f g : ℕ → ℕ)
    (hfg : ∀ k ∈ K', (J k).1 ≤ σ (f k) ∧ σ (f k) ≤ (J k).2 ∧ (J k).1 ≤ σ (g k) ∧ σ (g k) ≤ (J k).2)
    (pos : Bool) (i : ℤ) :
    ((K'.image f ∪ K'.image g).filter fun e => inDyadicRange s₀ pos i (σ e)).card ≤ 2 * b1 + 8 := by
  classical
  set Kb := K'.filter fun k => inDyadicRange s₀ pos i (σ (f k)) ∨ inDyadicRange s₀ pos i (σ
      (g k)) with hKb
  have h1 : ((K'.image f ∪ K'.image g).filter fun e => inDyadicRange s₀ pos i (σ e)) ⊆
      Kb.image f ∪ Kb.image g := by
    intro e he
    simp only [mem_filter, mem_union, mem_image] at he
    obtain ⟨h | h, hb⟩ := he
    · obtain ⟨k, hk, rfl⟩ := h
      apply mem_union_left
      apply mem_image_of_mem
      simp only [hKb, mem_filter]
      exact ⟨hk, Or.inl hb⟩
    · obtain ⟨k, hk, rfl⟩ := h
      apply mem_union_right
      apply mem_image_of_mem
      simp only [hKb, mem_filter]
      exact ⟨hk, Or.inr hb⟩
  have h2 : (Kb.image f ∪ Kb.image g).card ≤ 2 * Kb.card := by
    have := card_union_le (Kb.image f) (Kb.image g)
    have := card_image_le (s := Kb) (f := f)
    have := card_image_le (s := Kb) (f := g)
    omega
  set Cr : ℝ → Finset ℕ := fun p => K'.filter fun k => (J k).1 < p ∧ p ≤ (J k).2 with hCr
  set Cr' : ℝ → Finset ℕ := fun p => K'.filter fun k => (J k).1 ≤ p ∧ p < (J k).2 with hCr'
  have hCr1 : ∀ p, (Cr p).card ≤ 1 := by
    intro p
    rw [Finset.card_le_one]
    intro k hk k' hk'
    simp only [hCr, mem_filter] at hk hk'
    by_contra hne
    rcases hdisj k (hK' hk.1) k' (hK' hk'.1) hne with h | h
    · linarith [hk.2.2, hk'.2.1]
    · linarith [hk'.2.2, hk.2.1]
  have hCr1' : ∀ p, (Cr' p).card ≤ 1 := by
    intro p
    rw [Finset.card_le_one]
    intro k hk k' hk'
    simp only [hCr', mem_filter] at hk hk'
    by_contra hne
    rcases hdisj k (hK' hk.1) k' (hK' hk'.1) hne with h | h
    · linarith [hk.2.2, hk'.2.1]
    · linarith [hk'.2.2, hk.2.1]
  set K1 := K'.filter fun k => inDyadicRange s₀ pos i (J k).1 with hK1
  have hK1c : K1.card ≤ b1 := by
    refine le_trans ?_ (hdyadicRange pos i)
    rw [← card_image_of_injOn (f := fun k => (J k).1) (s := K1) ?_]
    · apply card_le_card
      intro x hx
      obtain ⟨k, hk, rfl⟩ := mem_image.1 hx
      simp only [hK1, mem_filter] at hk
      simp only [mem_filter, mem_union, mem_image]
      exact ⟨Or.inl ⟨k, hK' hk.1, rfl⟩, hk.2⟩
    · intro k hk k' hk' h
      simp only [hK1, coe_filter, Set.mem_ofPred_eq] at hk hk'
      simp only at h
      by_contra hne
      rcases hdisj k (hK' hk.1) k' (hK' hk'.1) hne with h' | h'
      · have := hnd k hk.1
        linarith
      · have := hnd k' hk'.1
        linarith
  set U4 := ((Cr (s₀ + 2 ^ i) ∪ Cr (s₀ + 2 ^ (i + 1))) ∪ Cr' (s₀ - 2 ^ i)) ∪
    Cr' (s₀ - 2 ^ (i + 1)) with hU4
  have hsub : Kb ⊆ K1 ∪ U4 := by
    intro k hk
    simp only [hKb, mem_filter] at hk
    obtain ⟨hk', hb⟩ := hk
    by_cases hx : inDyadicRange s₀ pos i (J k).1
    · apply mem_union_left
      simp only [hK1, mem_filter]
      exact ⟨hk', hx⟩
    · apply mem_union_right
      obtain ⟨a1, a2, a3, a4⟩ := hfg k hk'
      obtain ⟨e, he1, he2, heb⟩ : ∃ e, (J k).1 ≤ e ∧ e ≤ (J k).2 ∧ inDyadicRange s₀ pos i e := by
        rcases hb with hb | hb
        · exact ⟨_, a1, a2, hb⟩
        · exact ⟨_, a3, a4, hb⟩
      rcases FlagConfig.straddle_or_cross le_rfl (hnd k hk').le he1 he2 hx heb with
        ⟨_, h | h⟩ | ⟨_, h | h⟩
      · refine mem_union_left _ (mem_union_left _ (mem_union_left _ ?_))
        simp only [hCr, mem_filter]
        exact ⟨hk', h⟩
      · refine mem_union_left _ (mem_union_left _ (mem_union_right _ ?_))
        simp only [hCr, mem_filter]
        exact ⟨hk', h⟩
      · refine mem_union_left _ (mem_union_right _ ?_)
        simp only [hCr', mem_filter]
        exact ⟨hk', h⟩
      · refine mem_union_right _ ?_
        simp only [hCr', mem_filter]
        exact ⟨hk', h⟩
  have hU4c : U4.card ≤ 4 := by
    rw [hU4]
    have := card_union_le (Cr (s₀ + 2 ^ i)) (Cr (s₀ + 2 ^ (i + 1)))
    have := card_union_le (Cr (s₀ + 2 ^ i) ∪ Cr (s₀ + 2 ^ (i + 1))) (Cr' (s₀ - 2 ^ i))
    have := card_union_le ((Cr (s₀ + 2 ^ i) ∪ Cr (s₀ + 2 ^ (i + 1))) ∪ Cr' (s₀ - 2 ^ i))
      (Cr' (s₀ - 2 ^ (i + 1)))
    have := hCr1 (s₀ + 2 ^ i)
    have := hCr1 (s₀ + 2 ^ (i + 1))
    have := hCr1' (s₀ - 2 ^ i)
    have := hCr1' (s₀ - 2 ^ (i + 1))
    omega
  have hKbc : Kb.card ≤ b1 + 4 := by
    have := card_le_card hsub
    have := card_union_le K1 U4
    omega
  calc _ ≤ (Kb.image f ∪ Kb.image g).card := card_le_card h1
    _ ≤ 2 * Kb.card := h2
    _ ≤ 2 * b1 + 8 := by omega

section Int

variable {N : ℕ} (F : FlagSetup N)

/-- The st lo given by `if h : (St F x y).Nonempty then (St F x y).min' h else 0`. -/
noncomputable def stLo (x y : ℝ) : ℕ := if h : (St F x y).Nonempty then (St F x y).min' h else 0

/-- The st hi given by `if h : (St F x y).Nonempty then (St F x y).max' h else 0`. -/
noncomputable def stHi (x y : ℝ) : ℕ := if h : (St F x y).Nonempty then (St F x y).max' h else 0

theorem stLo_hi_of_act {x y : ℝ} (h : (actSet F x y).Nonempty) :
    stLo F x y ∈ St F x y ∧ stHi F x y ∈ St F x y ∧ stLo F x y < stHi F x y ∧
      ∀ j ∈ St F x y, stLo F x y ≤ j ∧ j ≤ stHi F x y := by
  obtain ⟨i, hi'⟩ := h
  rw [mem_actSet] at hi'
  obtain ⟨j, hj, j', hj', h1, h2⟩ := hi'
  have hne : (St F x y).Nonempty := ⟨j, hj⟩
  have elo : stLo F x y = (St F x y).min' hne := dite_eq_left hne
  have ehi : stHi F x y = (St F x y).max' hne := dite_eq_left hne
  rw [elo, ehi]
  refine ⟨min'_mem _ _, max'_mem _ _, ?_, fun j'' hj'' => ⟨min'_le _ _ hj'', le_max' _ _ hj''⟩⟩
  have hjj : j ≠ j' := fun h => h2 (h ▸ h1)
  rcases lt_or_gt_of_ne hjj with h | h
  · exact lt_of_le_of_lt (min'_le _ _ hj) (lt_of_lt_of_le h (le_max' _ _ hj'))
  · exact lt_of_le_of_lt (min'_le _ _ hj') (lt_of_lt_of_le h (le_max' _ _ hj))

theorem actSet_nonempty_of {x y τ' : ℝ} (hτ : 0 < τ') (h : τ' ≤ actF F x y) :
    (actSet F x y).Nonempty := by
  rw [← Finset.card_pos]
  by_contra h0
  rw [not_lt, Nat.le_zero] at h0
  unfold actF at h
  rw [h0, Nat.cast_zero, zero_div] at h
  linarith

open Classical in
theorem int_half {ξ : ℝ} (hξ : 0 < ξ) (b1 : ℕ) {α β s₀ τ' : ℝ} (hτ : 0 < τ') (K : Finset ℕ)
    (J : ℕ → ℝ × ℝ)
    (hJ : ∀ k ∈ K, α ≤ (J k).1 ∧ (J k).1 ≤ (J k).2 ∧ (J k).2 ≤ β ∧
      ((J k).2 < s₀ ∨ s₀ < (J k).1) ∧ τ' ≤ actF F (J k).1 (J k).2)
    (hdisj : ∀ k ∈ K, ∀ k' ∈ K, k ≠ k' → (J k).2 ≤ (J k').1 ∨ (J k').2 ≤ (J k).1)
    (hdyadicRange : ∀ (pos : Bool) (i : ℤ), ((K.image (fun k => (J k).1) ∪
      K.image (fun k => (J k).2)).filter (fun e => inDyadicRange s₀ pos i e)).card ≤ b1)
    (C' : Sweep {i // i ∈ actSet F α β}) (hgen : ∀ j ≤ F.T, C'.Generic (F.σ j)) (R' : ℕ)
    (K' : Finset ℕ) (hK' : K' ⊆ K) (U : ℕ → Finset {i // i ∈ actSet F α β})
    (hU : ∀ k ∈ K', τ' * N / 2 ≤ ((U k).card : ℝ))
    (hUP : ∀ k ∈ K', ∀ P ∈ U k, P ∉ C'.marked R' (F.σ (stLo F (J k).1 (J k).2)) ∧
      ∃ s, F.σ (stLo F (J k).1 (J k).2) ≤ s ∧ s ≤ F.σ (stHi F (J k).1 (J k).2) ∧
        P ∈ C'.marked R' s) :
    (K'.card : ℝ) * (τ' / 4) ≤ CL_lemma4_1 ξ (2 * b1 + 8) * (2 * K'.card : ℝ) ^ ξ * actF F α β := by
  classical
  have hC := CL_lemma4_1_nonneg ξ (2 * b1 + 8)
  have hact := actF_nonneg F α β
  have hRHS : 0 ≤ CL_lemma4_1 ξ (2 * b1 + 8) * (2 * K'.card : ℝ) ^ ξ * actF F α β := by positivity
  rcases K'.eq_empty_or_nonempty with hKe | ⟨k0, hk0⟩
  · calc (K'.card : ℝ) * (τ' / 4) = 0 := by rw [hKe]; simp
      _ ≤ _ := hRHS
  set lo' : ℕ → ℕ := fun k => stLo F (J k).1 (J k).2 with hlo'
  set hi' : ℕ → ℕ := fun k => stHi F (J k).1 (J k).2 with hhi'
  have hfacts : ∀ k ∈ K', lo' k ∈ St F (J k).1 (J k).2 ∧ hi' k ∈ St F (J k).1 (J k).2 ∧
      lo' k < hi' k ∧ ∀ j ∈ St F (J k).1 (J k).2, lo' k ≤ j ∧ j ≤ hi' k :=
    fun k hk => stLo_hi_of_act F (actSet_nonempty_of F hτ (hJ k (hK' hk)).2.2.2.2)
  have hNpos : 0 < N := by
    obtain ⟨i, -⟩ := actSet_nonempty_of F hτ (hJ k0 (hK' hk0)).2.2.2.2
    exact Fin.pos i
  have hNR : (0 : ℝ) < N := by exact_mod_cast hNpos
  have hloT : ∀ k ∈ K', lo' k ≤ F.T := fun k hk => ((mem_St F).1 (hfacts k hk).1).1
  have hhiT : ∀ k ∈ K', hi' k ≤ F.T := fun k hk => ((mem_St F).1 (hfacts k hk).2.1).1
  have hlo1 : ∀ k ∈ K', (J k).1 ≤ F.σ (lo' k) ∧ F.σ (lo' k) ≤ (J k).2 :=
    fun k hk => ((mem_St F).1 (hfacts k hk).1).2
  have hhi1 : ∀ k ∈ K', (J k).1 ≤ F.σ (hi' k) ∧ F.σ (hi' k) ≤ (J k).2 :=
    fun k hk => ((mem_St F).1 (hfacts k hk).2.1).2
  have hlohi : ∀ k ∈ K', F.σ (lo' k) < F.σ (hi' k) :=
    fun k hk => F.σ_lt_σ (hfacts k hk).2.2.1 (hhiT k hk)
  have hnd : ∀ k ∈ K', (J k).1 < (J k).2 := fun k hk =>
    lt_of_le_of_lt (hlo1 k hk).1 (lt_of_lt_of_le (hlohi k hk) (hhi1 k hk).2)
  set c := ⌊τ' * N / 4⌋₊ with hc
  have hdist : ∀ k ∈ K', τ' * N / 4 ≤
      ((C'.marked (R' + c) (F.σ (lo' k)) \ C'.marked (R' + c) (F.σ (hi' k))).card : ℝ) := by
    intro k hk
    exact DFunAux.dist_of_manyIn C' (by positivity) (hgen _ (hloT k hk)) (hgen _ (hhiT k hk))
      ⟨U k, hU k hk, hUP k hk⟩
  set E : Finset ℕ := K'.image lo' ∪ K'.image hi' with hE
  have hEmem : ∀ e ∈ E, ∃ k ∈ K', e = lo' k ∨ e = hi' k := by
    intro e he
    rcases mem_union.1 he with h | h
    · obtain ⟨k, hk, rfl⟩ := mem_image.1 h
      exact ⟨k, hk, Or.inl rfl⟩
    · obtain ⟨k, hk, rfl⟩ := mem_image.1 h
      exact ⟨k, hk, Or.inr rfl⟩
  have hET : ∀ e ∈ E, e ≤ F.T := by
    intro e he
    obtain ⟨k, hk, h | h⟩ := hEmem e he <;> rw [h]
    · exact hloT k hk
    · exact hhiT k hk
  have hEJ : ∀ e ∈ E, ∃ k ∈ K', (e = lo' k ∨ e = hi' k) ∧ (J k).1 ≤ F.σ e ∧ F.σ e ≤ (J k).2 := by
    intro e he
    obtain ⟨k, hk, h⟩ := hEmem e he
    refine ⟨k, hk, h, ?_⟩
    rcases h with h | h <;> rw [h]
    · exact hlo1 k hk
    · exact hhi1 k hk
  have hσE : ∀ e ∈ E, ∀ e' ∈ E, e < e' → F.σ e < F.σ e' :=
    fun e _ e' he' h => F.σ_lt_σ h (hET e' he')
  have hgenE : ∀ e ∈ E, C'.Generic (F.σ e) := fun e he => hgen e (hET e he)
  have hneE : ∀ e ∈ E, F.σ e ≠ s₀ := by
    intro e he
    obtain ⟨k, hk, -, hb1, hb2⟩ := hEJ e he
    rcases (hJ k (hK' hk)).2.2.2.1 with h' | h'
    · exact ne_of_lt (lt_of_le_of_lt hb2 h')
    · exact ne_of_gt (lt_of_lt_of_le h' hb1)
  have hdyadicRangeE : ∀ (pos : Bool) (i : ℤ), (E.filter fun e => inDyadicRange s₀ pos i
      (F.σ e)).card ≤
      2 * b1 + 8 := fun pos i =>
    dyadicRange_count K K' hK' J s₀ b1 hdisj hnd hdyadicRange F.σ lo' hi'
      (fun k hk => ⟨(hlo1 k hk).1, (hlo1 k hk).2, (hhi1 k hk).1, (hhi1 k hk).2⟩) pos i
  have hcons : ∀ k ∈ K', ∀ e ∈ E, ¬ (lo' k < e ∧ e < hi' k) := by
    intro k hk e he ⟨h1, h2⟩
    obtain ⟨k', hk', h, hb1, hb2⟩ := hEJ e he
    have heT := hET e he
    by_cases hkk : k = k'
    · subst hkk
      rcases h with h | h <;> rw [h] at h1 h2 <;> omega
    · rcases hdisj k (hK' hk) k' (hK' hk') hkk with hd | hd
      · have : F.σ (hi' k) ≤ F.σ e := (hhi1 k hk).2.trans (hd.trans hb1)
        have := (σ_le_iff F (hhiT k hk) heT).1 this
        omega
      · have : F.σ e ≤ F.σ (lo' k) := hb2.trans (hd.trans (hlo1 k hk).1)
        have := (σ_le_iff F heT (hloT k hk)).1 this
        omega
  have hinj : ∀ k ∈ K', ∀ k' ∈ K', lo' k = lo' k' → k = k' := by
    intro k hk k' hk' h
    by_contra hkk
    rcases hdisj k (hK' hk) k' (hK' hk') hkk with hd | hd
    · have h1 := (hhi1 k hk).2
      have h2 := (hlo1 k' hk').1
      have h3 := hlohi k hk
      rw [← h] at h2
      linarith
    · have h1 := (hhi1 k' hk').2
      have h2 := (hlo1 k hk).1
      have h3 := hlohi k' hk'
      rw [h] at h2
      linarith
  have key := rk_bound hξ (2 * b1 + 8) C' (R' + c) (w := 1 / (N : ℝ)) (by positivity) F.σ E hσE
    hgenE s₀ hneE hdyadicRangeE K' lo' hi'
    (fun k hk => mem_union_left _ (mem_image_of_mem lo' hk))
    (fun k hk => mem_union_right _ (mem_image_of_mem hi' hk))
    (fun k hk => (hfacts k hk).2.2.1) hcons hinj
  have hlow : (K'.card : ℝ) * (τ' / 4) ≤ ∑ k ∈ K', (1 / (N : ℝ)) *
      ((C'.marked (R' + c) (F.σ (lo' k)) \ C'.marked (R' + c) (F.σ (hi' k))).card : ℝ) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    apply Finset.sum_le_sum
    intro k hk
    have := hdist k hk
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hNR]
    linarith
  have hcardA : (1 / (N : ℝ)) * (Fintype.card {i // i ∈ actSet F α β} : ℝ) = actF F α β := by
    rw [Fintype.card_coe]
    unfold actF
    ring
  have hE2 : (E.card : ℝ) ≤ 2 * K'.card := by
    have h1 : E.card ≤ _ := card_union_le (K'.image lo') (K'.image hi')
    have h2 := card_image_le (s := K') (f := lo')
    have h3 := card_image_le (s := K') (f := hi')
    have : E.card ≤ 2 * K'.card := by omega
    exact_mod_cast this
  have hpow : (E.card : ℝ) ^ ξ ≤ (2 * K'.card : ℝ) ^ ξ :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) hE2 hξ.le
  calc (K'.card : ℝ) * (τ' / 4) ≤ _ := hlow
    _ ≤ CL_lemma4_1 ξ (2 * b1 + 8) * (E.card : ℝ) ^ ξ *
        ((1 / (N : ℝ)) * Fintype.card {i // i ∈ actSet F α β}) := key
    _ = CL_lemma4_1 ξ (2 * b1 + 8) * (E.card : ℝ) ^ ξ * actF F α β := by rw [hcardA]
    _ ≤ CL_lemma4_1 ξ (2 * b1 + 8) * (2 * K'.card : ℝ) ^ ξ * actF F α β := by gcongr

open Classical in
theorem lemma4_1int {y' : Fin N → ℝ}
    (hy1 : ∀ j ≤ F.T, ∀ i, i ∈ F.M j ↔ F.θ j < F.σ j * F.x i - y' i)
    (hy2 : ∀ j ≤ F.T, Function.Injective fun i => F.σ j * F.x i - y' i)
    {ξ : ℝ} (hξ : 0 < ξ) (b1 : ℕ) (α β s₀ τ' : ℝ) (K : Finset ℕ) (J : ℕ → ℝ × ℝ) (hτ : 0 < τ')
    (hJ : ∀ k ∈ K, α ≤ (J k).1 ∧ (J k).1 ≤ (J k).2 ∧ (J k).2 ≤ β ∧
      ((J k).2 < s₀ ∨ s₀ < (J k).1) ∧ τ' ≤ actF F (J k).1 (J k).2)
    (hdisj : ∀ k ∈ K, ∀ k' ∈ K, k ≠ k' → (J k).2 ≤ (J k').1 ∨ (J k').2 ≤ (J k).1)
    (hdyadicRange : ∀ (pos : Bool) (i : ℤ), ((K.image (fun k => (J k).1) ∪
      K.image (fun k => (J k).2)).filter (fun e => inDyadicRange s₀ pos i e)).card ≤ b1) :
    (K.card : ℝ) * τ' ≤ CI_lemma4_1 ξ b1 * (K.card : ℝ) ^ ξ * actF F α β := by
  classical
  have hC := CL_lemma4_1_nonneg ξ (2 * b1 + 8)
  have hact := actF_nonneg F α β
  rcases K.eq_empty_or_nonempty with hKe | ⟨k0, hk0⟩
  · rw [hKe, Finset.card_empty, Nat.cast_zero, zero_mul]
    unfold CI_lemma4_1
    positivity
  set A := actSet F α β with hA
  have hStK : ∀ k ∈ K, St F (J k).1 (J k).2 ⊆ St F α β :=
    fun k hk => St_mono F (hJ k hk).1 (hJ k hk).2.2.1
  have hfacts : ∀ k ∈ K, stLo F (J k).1 (J k).2 ∈ St F (J k).1 (J k).2 ∧
      stHi F (J k).1 (J k).2 ∈ St F (J k).1 (J k).2 ∧
      stLo F (J k).1 (J k).2 < stHi F (J k).1 (J k).2 ∧
      ∀ j ∈ St F (J k).1 (J k).2, stLo F (J k).1 (J k).2 ≤ j ∧ j ≤ stHi F (J k).1 (J k).2 :=
    fun k hk => stLo_hi_of_act F (actSet_nonempty_of F hτ (hJ k hk).2.2.2.2)
  set j0 := stLo F (J k0).1 (J k0).2 with hj0def
  have hj0 : j0 ∈ St F α β := hStK k0 hk0 (hfacts k0 hk0).1
  set R0 := (A.filter (· ∈ F.M j0)).card with hR0
  set Cs := actSw F y' A with hCs
  have hgen : ∀ j ≤ F.T, Cs.Generic (F.σ j) := fun j hj => actSw_generic F hy2 A hj
  have hmem_mk : ∀ j ∈ St F α β, ∀ P : {i // i ∈ A}, P ∈ Cs.marked R0 (F.σ j) ↔ P.val ∈ F.M j := by
    intro j hj P
    rw [hCs, hR0, marked_St F hy1 hj hj0]
    simp only [mem_filter, mem_univ, true_and]
  have hNpos : (0 : ℝ) < N := by
    obtain ⟨i, -⟩ := actSet_nonempty_of F hτ (hJ k0 hk0).2.2.2.2
    exact_mod_cast Fin.pos i
  have hActCard : ∀ k ∈ K, τ' * N ≤ ((actSet F (J k).1 (J k).2).card : ℝ) := by
    intro k hk
    have := (hJ k hk).2.2.2.2
    unfold actF at this
    rwa [le_div_iff₀ hNpos] at this
  set In : ℕ → Finset (Fin N) := fun k =>
    (actSet F (J k).1 (J k).2).filter fun i => i ∉ F.M (stLo F (J k).1 (J k).2) with hIn
  set Out : ℕ → Finset (Fin N) := fun k =>
    (actSet F (J k).1 (J k).2).filter fun i => i ∈ F.M (stLo F (J k).1 (J k).2) with hOut
  have hIO : ∀ k, (Out k).card + (In k).card = (actSet F (J k).1 (J k).2).card :=
    fun k => card_filter_add_card_filter_not _
  have hsubA : ∀ k ∈ K, ∀ (V : Finset (Fin N)), V ⊆ actSet F (J k).1 (J k).2 →
      ((univ : Finset {i // i ∈ A}).filter fun P => P.val ∈ V).card = V.card := by
    intro k hk V hV
    rw [card_sub A (· ∈ V), Finset.filter_mem_eq_inter, Finset.inter_eq_right.2]
    exact hV.trans (actSet_mono F (hJ k hk).1 (hJ k hk).2.2.1)
  set Kin := K.filter fun k => τ' * N / 2 ≤ ((In k).card : ℝ) with hKin
  set Kout := K.filter fun k => ¬ (τ' * N / 2 ≤ ((In k).card : ℝ)) with hKout
  have hsplit : Kin.card + Kout.card = K.card := card_filter_add_card_filter_not _
  have finish : ∀ K' : Finset ℕ, K' ⊆ K → K.card ≤ 2 * K'.card →
      (K'.card : ℝ) * (τ' / 4) ≤ CL_lemma4_1 ξ (2 * b1 + 8) * (2 * K'.card : ℝ) ^ ξ * actF F α β →
      (K.card : ℝ) * τ' ≤ CI_lemma4_1 ξ b1 * (K.card : ℝ) ^ ξ * actF F α β := by
    intro K' hK' h2 h
    have hK'K : (K'.card : ℝ) ≤ K.card := by exact_mod_cast card_le_card hK'
    have h2' : (K.card : ℝ) ≤ 2 * K'.card := by exact_mod_cast h2
    have hpow : (2 * K'.card : ℝ) ^ ξ ≤ (2 * K.card : ℝ) ^ ξ :=
      Real.rpow_le_rpow (by positivity) (by linarith) hξ.le
    have e2 : (2 * K.card : ℝ) ^ ξ = 2 ^ ξ * (K.card : ℝ) ^ ξ :=
      Real.mul_rpow (by norm_num) (Nat.cast_nonneg _)
    unfold CI_lemma4_1
    calc (K.card : ℝ) * τ' ≤ 2 * K'.card * τ' := by nlinarith
      _ = 8 * ((K'.card : ℝ) * (τ' / 4)) := by ring
      _ ≤ 8 * (CL_lemma4_1 ξ (2 * b1 + 8) * (2 * K'.card : ℝ) ^ ξ * actF F α β) := by linarith
      _ ≤ 8 * (CL_lemma4_1 ξ (2 * b1 + 8) * (2 * K.card : ℝ) ^ ξ * actF F α β) := by gcongr
      _ = 8 * 2 ^ ξ * CL_lemma4_1 ξ (2 * b1 + 8) * (K.card : ℝ) ^ ξ * actF F α β := by rw [e2]; ring
  by_cases hcase : Kout.card ≤ Kin.card
  · apply finish Kin (filter_subset _ _) (by omega)
    refine int_half F hξ b1 hτ K J hJ hdisj hdyadicRange Cs hgen R0 Kin (filter_subset _ _)
      (fun k => univ.filter fun P => P.val ∈ In k) ?_ ?_
    · intro k hk
      have hk' := mem_filter.1 hk
      rw [hsubA k hk'.1 (In k) (filter_subset _ _)]
      exact hk'.2
    · intro k hk P hP
      have hkK := (mem_filter.1 hk).1
      simp only [mem_filter, mem_univ, true_and, hIn] at hP
      obtain ⟨hPa, hPlo⟩ := hP
      have hloSt := hStK k hkK (hfacts k hkK).1
      refine ⟨fun h => hPlo ((hmem_mk _ hloSt P).1 h), ?_⟩
      obtain ⟨j, hj, j', hj', h1, h2⟩ := (mem_actSet F).1 hPa
      have hjT := ((mem_St F).1 hj).1
      have hhiT := ((mem_St F).1 (hfacts k hkK).2.1).1
      refine ⟨F.σ j, F.σ_le_σ ((hfacts k hkK).2.2.2 j hj).1 hjT,
        F.σ_le_σ ((hfacts k hkK).2.2.2 j hj).2 hhiT, ?_⟩
      exact (hmem_mk j (hStK k hkK hj) P).2 h1
  · have hR0le : R0 ≤ Fintype.card {i // i ∈ A} := by
      rw [Fintype.card_coe, hR0]
      exact card_filter_le _ _
    apply finish Kout (filter_subset _ _) (by omega)
    refine int_half F hξ b1 hτ K J hJ hdisj hdyadicRange (DFunAux.negSweep Cs)
      (fun j hj => DFunAux.negSweep_generic Cs (hgen j hj))
      (Fintype.card {i // i ∈ A} - R0) Kout (filter_subset _ _)
      (fun k => univ.filter fun P => P.val ∈ Out k) ?_ ?_
    · intro k hk
      have hk' := mem_filter.1 hk
      rw [hsubA k hk'.1 (Out k) (filter_subset _ _)]
      have h1 := hActCard k hk'.1
      have h2 : ((Out k).card : ℝ) + (In k).card = (actSet F (J k).1 (J k).2).card := by
        exact_mod_cast hIO k
      have h3 := not_le.1 hk'.2
      linarith
    · intro k hk P hP
      have hkK := (mem_filter.1 hk).1
      simp only [mem_filter, mem_univ, true_and, hOut] at hP
      obtain ⟨hPa, hPlo⟩ := hP
      have hloSt := hStK k hkK (hfacts k hkK).1
      have hloT := ((mem_St F).1 hloSt).1
      refine ⟨?_, ?_⟩
      · rw [DFunAux.mem_negSweep_marked Cs (hgen _ hloT) hR0le P, not_not]
        exact (hmem_mk _ hloSt P).2 hPlo
      obtain ⟨j, hj, j', hj', h1, h2⟩ := (mem_actSet F).1 hPa
      have hjT := ((mem_St F).1 hj').1
      have hhiT := ((mem_St F).1 (hfacts k hkK).2.1).1
      refine ⟨F.σ j', F.σ_le_σ ((hfacts k hkK).2.2.2 j' hj').1 hjT,
        F.σ_le_σ ((hfacts k hkK).2.2.2 j' hj').2 hhiT, ?_⟩
      rw [DFunAux.mem_negSweep_marked Cs (hgen _ hjT) hR0le P]
      exact fun h => h2 ((hmem_mk j' (hStK k hkK hj') P).1 h)

/-- The activity data data in the slope tree geometric construction. -/
noncomputable def actData (hm : 0 < F.m) (θ : ℝ) (hθ : RootOK F θ) :
    ActData (cfg F hm θ hθ) (1 / dExp) CA_eq2_1 F.b where
  act := actF F
  act_nonneg := actF_nonneg F
  act_le_one := actF_le_one F
  act_mono := actF_mono F
  act_itv := fun t => actF_itv F t.isLt
  h4 := fun _ hq κ s J x y hin hd => actF_h_eq2_1 F hq κ s J x y hin hd

end Int

end Halving.SlopeTreeGeom
