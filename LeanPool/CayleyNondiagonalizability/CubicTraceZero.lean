/-
Copyright (c) 2026 Linh V. H. Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Linh V. H. Le
-/

module

public import LeanPool.CayleyNondiagonalizability.ReducedOperator

/-!
# A square-zero subspace of the reduced adjacency operator

Computes the action on explicit vectors and constructs a nonzero nilpotent part.
-/

@[expose] public section

namespace Razafimahatratra2612

section CubicTraceZero

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
variable [Fintype (PSL2 F)] [DecidableEq (PSL2 F)]

omit [DecidableEq (PSL2 F)] in
/-- `∑_{k ∈ G_q} fix(k) = |G_q|`. -/
lemma sum_fixCount (hq : Fintype.card F % 4 = 3) :
    ∑ k : PSL2 F, (fixCount k : ℚ) = (Fintype.card (PSL2 F) : ℚ) := by
  set B := Finset.univ.filter (fun g : PSL2 F => pslPerm F g none = none)
  have h1 : ∑ k : PSL2 F, (fixCount k : ℚ) =
      ∑ P : PG1 F, ((Finset.univ.filter (fun k : PSL2 F => pslPerm F k P = P)).card : ℚ) := by
    have hstep : ∀ k : PSL2 F, (fixCount k : ℚ) =
        ∑ P : PG1 F, if pslPerm F k P = P then (1 : ℚ) else 0 := by
      intro k; unfold fixCount; rw [Finset.sum_boole]
    simp_rw [hstep]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun P _ => by rw [Finset.sum_boole]
  have hconst : ∀ P : PG1 F,
      (Finset.univ.filter (fun k : PSL2 F => pslPerm F k P = P)).card = B.card := by
    intro P
    rcases psl2_transitive P with ⟨g₀, hg₀⟩
    refine Finset.card_bij (fun k _ => g₀⁻¹ * k * g₀) ?_ ?_ ?_
    · intro k hk
      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      simp only [map_mul, Equiv.Perm.mul_apply, hg₀, hk]
      rw [← hg₀, ← Equiv.Perm.mul_apply, ← map_mul, inv_mul_cancel, map_one]; rfl
    · intro k₁ _ k₂ _ h; exact mul_left_cancel (mul_right_cancel h)
    · intro b hb
      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hb
      refine ⟨g₀ * b * g₀⁻¹, ?_, by group⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hg₀' : pslPerm F g₀⁻¹ P = none := by
        rw [← hg₀, ← Equiv.Perm.mul_apply, ← map_mul, inv_mul_cancel, map_one]; rfl
      simp only [map_mul, Equiv.Perm.mul_apply, hg₀', hb, hg₀]
  rw [h1]
  simp_rw [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_option, nsmul_eq_mul,
    Nat.cast_add, Nat.cast_one]
  dsimp only [B]
  rw [card_BInf_rat hq, card_psl2_rat hq]
  ring

omit [DecidableEq (PSL2 F)] in
/-- `∑_{k ∈ G_q} fix(k) * fix(h^r * k) = |G_q|` for every `r ≠ 0` in `F`. -/
lemma sum_fixCount_pair (hq : Fintype.card F % 4 = 3) {r : F} (hr : r ≠ 0) :
    ∑ k : PSL2 F, (fixCount k : ℚ) * (fixCount (hPow r * k) : ℚ) =
      (Fintype.card (PSL2 F) : ℚ) := by
  have h1 : ∑ k : PSL2 F, (fixCount k : ℚ) * (fixCount (hPow r * k) : ℚ) =
      ∑ P : PG1 F × PG1 F,
        ((Finset.univ.filter (fun k : PSL2 F =>
            pslPerm F k P.1 = P.1 ∧ pslPerm F k P.2 = pslPerm F (hPow (-r)) P.2)).card : ℚ) := by
    have hprod : ∀ k : PSL2 F, (fixCount k : ℚ) * (fixCount (hPow r * k) : ℚ) =
        ∑ P : PG1 F × PG1 F,
          if pslPerm F k P.1 = P.1 ∧ pslPerm F k P.2 = pslPerm F (hPow (-r)) P.2 then
            (1 : ℚ) else 0 := by
      intro k
      have hf1 : (fixCount k : ℚ) = ∑ P₁ : PG1 F, if pslPerm F k P₁ = P₁ then (1 : ℚ) else 0 := by
        unfold fixCount; rw [Finset.sum_boole]
      have hf2 : (fixCount (hPow r * k) : ℚ) =
          ∑ P₂ : PG1 F, if pslPerm F k P₂ = pslPerm F (hPow (-r)) P₂ then (1 : ℚ) else 0 := by
        unfold fixCount
        rw [Finset.sum_boole]
        congr 2
        ext P₂
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [map_mul, Equiv.Perm.mul_apply, ← hPow_neg]
        constructor
        · intro h
          have h' := congrArg (pslPerm F (hPow r)⁻¹) h
          rwa [← Equiv.Perm.mul_apply, ← map_mul, inv_mul_cancel, map_one,
            Equiv.Perm.one_apply] at h'
        · intro h
          rw [h, ← Equiv.Perm.mul_apply, ← map_mul, mul_inv_cancel, map_one]; rfl
      rw [hf1, hf2, Fintype.sum_prod_type, Finset.sum_mul]
      refine Finset.sum_congr rfl fun P₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun P₂ _ => ?_
      split_ifs <;> simp_all
    simp_rw [hprod]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun P _ => by rw [Finset.sum_boole]
  rw [h1]
  set q : ℚ := (Fintype.card F : ℚ)
  -- Split into P.1 = P.2 and P.1 ≠ P.2
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun P : PG1 F × PG1 F => P.1 = P.2)]
  -- Case P.1 = P.2: only P = (none, none) contributes |B_∞|
  have hdiag :
      ∑ P ∈ Finset.univ.filter (fun P : PG1 F × PG1 F => P.1 = P.2),
        ((Finset.univ.filter (fun k : PSL2 F =>
            pslPerm F k P.1 = P.1 ∧ pslPerm F k P.2 = pslPerm F (hPow (-r)) P.2)).card : ℚ) =
        q * (q - 1) / 2 := by
    rw [Finset.sum_eq_single (none, none)]
    · simp only [pslPerm_hPow_none, and_self]
      exact card_BInf_rat hq
    · intro ⟨P₁, P₂⟩ hmem hne
      have heq : P₁ = P₂ := (Finset.mem_filter.mp hmem).2
      subst heq
      have hPne : P₁ ≠ none := fun h0 => hne (by simp [h0])
      have hempty : Finset.univ.filter (fun k : PSL2 F =>
          pslPerm F k P₁ = P₁ ∧ pslPerm F k P₁ = pslPerm F (hPow (-r)) P₁) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro k _ ⟨hk1, hk2⟩
        have hfix : pslPerm F (hPow (-r)) P₁ = P₁ := hk2.symm.trans hk1
        exact hPne ((pslPerm_hPow_fix_iff (neg_ne_zero.mpr hr) P₁).mp hfix)
      simp [hempty]
    · intro habs; exact (habs (by simp)).elim
  -- Case P.1 ≠ P.2: good pairs have P.1 ≠ h^{-r} • P.2, count = q^2, each gives (q - 1)/2
  have hoff :
      ∑ P ∈ Finset.univ.filter (fun P : PG1 F × PG1 F => ¬ P.1 = P.2),
        ((Finset.univ.filter (fun k : PSL2 F =>
            pslPerm F k P.1 = P.1 ∧ pslPerm F k P.2 = pslPerm F (hPow (-r)) P.2)).card : ℚ) =
        q ^ 2 * ((q - 1) / 2) := by
    set S := Finset.univ.filter (fun P : PG1 F × PG1 F => ¬ P.1 = P.2)
    have hterm : ∀ P ∈ S,
        ((Finset.univ.filter (fun k : PSL2 F =>
            pslPerm F k P.1 = P.1 ∧ pslPerm F k P.2 = pslPerm F (hPow (-r)) P.2)).card : ℚ) =
          if P.1 ≠ pslPerm F (hPow (-r)) P.2 then (q - 1) / 2 else 0 := by
      intro ⟨P₁, P₂⟩ hP
      have h12 : P₁ ≠ P₂ := (Finset.mem_filter.mp hP).2
      by_cases hQ : P₁ ≠ pslPerm F (hPow (-r)) P₂
      · dsimp only; rw [ite_eq_left hQ]
        have h2 := card_stab_two_points hq h12 hQ
        have h1' : 1 ≤ Fintype.card F := by have := card_ge_three hq; omega
        have hq' := congrArg (fun n : ℕ => (n : ℚ)) h2
        push_cast [Nat.cast_sub h1'] at hq'
        dsimp only [q]; linarith
      · dsimp only; rw [ite_eq_right hQ]
        push Not at hQ
        have hempty : Finset.univ.filter (fun k : PSL2 F =>
            pslPerm F k P₁ = P₁ ∧ pslPerm F k P₂ = pslPerm F (hPow (-r)) P₂) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro k _ ⟨hk1, hk2⟩
          exact h12 ((pslPerm F k).injective (hk1.trans (hQ.trans hk2.symm)))
        simp [hempty]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite, Finset.sum_const_zero, add_zero,
      Finset.sum_const, nsmul_eq_mul]
    congr 1
    -- Count {(P₁, P₂) : P₁ ≠ P₂ ∧ P₁ ≠ h^{-r} • P₂} = q^2
    have hgood : (S.filter (fun P : PG1 F × PG1 F => P.1 ≠ pslPerm F (hPow (-r)) P.2)).card =
        Fintype.card F * Fintype.card F := by
      have hcard_S : S.card = (Fintype.card F + 1) * Fintype.card F := by
        have htot : S.card + (Finset.univ.filter (fun P : PG1 F × PG1 F => P.1 = P.2)).card =
            Fintype.card (PG1 F × PG1 F) := by
          have h := Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset
            (PG1 F × PG1 F)))
            (p := fun P : PG1 F × PG1 F => P.1 = P.2) (fun _ => (1 : ℕ))
          simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ] at h
          linarith
        have hdiag_c : (Finset.univ.filter (fun P : PG1 F × PG1 F => P.1 = P.2)).card =
            Fintype.card F + 1 := by
          have hbij : (Finset.univ.filter (fun P : PG1 F × PG1 F => P.1 = P.2)).card =
              Fintype.card (PG1 F) := by
            refine Finset.card_bij (fun P _ => P.1) (fun _ _ => Finset.mem_univ _) ?_ ?_
            · intro ⟨a₁, b₁⟩ h1 ⟨a₂, b₂⟩ h2 h
              have e1 : a₁ = b₁ := (Finset.mem_filter.mp h1).2
              have e2 : a₂ = b₂ := (Finset.mem_filter.mp h2).2
              exact Prod.ext h (e1.symm.trans (h.trans e2))
            · intro a _; exact ⟨(a, a), by simp, rfl⟩
          rw [hbij, Fintype.card_option]
        rw [Fintype.card_prod, Fintype.card_option, hdiag_c] at htot
        nlinarith
      have hbad : (S.filter (fun P : PG1 F × PG1 F => ¬ P.1 ≠ pslPerm F (hPow (-r)) P.2)).card =
          Fintype.card F := by
        refine Finset.card_bij (fun P _ => match P.2 with | none => (0 : F) | some x => x) ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro ⟨P₁, P₂⟩ h1 ⟨Q₁, Q₂⟩ h2 h
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at h1 h2
          cases P₂ with
          | none =>
            rw [pslPerm_hPow_none] at h1
            exact (h1.1 h1.2).elim
          | some x =>
            cases Q₂ with
            | none =>
              rw [pslPerm_hPow_none] at h2
              exact (h2.1 h2.2).elim
            | some y =>
              dsimp only at h
              subst h
              exact Prod.ext (h1.2.trans h2.2.symm) rfl
        · intro x _
          refine ⟨(some (x + (-r)), some x), ?_, rfl⟩
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_not, pslPerm_hPow_some,
            Option.some.injEq]
          exact ⟨fun h => hr (by linear_combination -h), trivial⟩
      have hsum : (S.filter (fun P : PG1 F × PG1 F => P.1 ≠ pslPerm F (hPow (-r)) P.2)).card +
          (S.filter (fun P : PG1 F × PG1 F => ¬ P.1 ≠ pslPerm F (hPow (-r)) P.2)).card = S.card
            := by
        have h := Finset.sum_filter_add_sum_filter_not (s := S)
          (p := fun P : PG1 F × PG1 F => P.1 ≠ pslPerm F (hPow (-r)) P.2) (fun _ => (1 : ℕ))
        simpa using h
      rw [hcard_S, hbad] at hsum
      nlinarith
    rw [hgood, Nat.cast_mul]; ring
  rw [hdiag, hoff, card_psl2_rat hq]
  ring

omit [DecidableEq (PSL2 F)] [Fintype (PSL2 F)] in
/-- Odd-cubic character sum evaluation for all branches `(α, β) ∈ branches F`. -/
lemma cubic_char_sum_eq (hq : Fintype.card F % 4 = 3) {α β : ℤ}
    (hab : (α, β) ∈ branches F) :
    let a : F := (α : F)
    let b : F := (β : F)
    ∑ p ∈ (Finset.univ.erase (0 : F) ×ˢ Finset.univ.erase (0 : F)).filter
        (fun p : F × F => p.1 ≠ p.2),
      eta F (((p.1 - a) * (p.2 - b) * ((p.1 - p.2) + (b - a))) / (p.1 * p.2 * (p.1 - p.2))) =
      -((Fintype.card F : ℚ) - 2) := by
  set a : F := (α : F)
  set b : F := (β : F)
  have h2 : (2 : F) ≠ 0 := two_ne_zero_of_mod4 hq
  -- Reparametrize (x, y) by (t, z) ∈ (F \ {0, 1}) × Fˣ via x = t / z, y = 1 / z
  set Dom := (Finset.univ.erase (0 : F) ×ˢ Finset.univ.erase (0 : F)).filter
    (fun p : F × F => p.1 ≠ p.2)
  set Tset := (Finset.univ.erase (0 : F)).erase (1 : F)
  set Zset := Finset.univ.erase (0 : F)
  have hreparam :
      ∑ p ∈ Dom,
        eta F (((p.1 - a) * (p.2 - b) * ((p.1 - p.2) + (b - a))) / (p.1 * p.2 * (p.1 - p.2))) =
      ∑ t ∈ Tset, ∑ z ∈ Zset,
        eta F (((t - a * z) * (1 - b * z) * ((t - 1) + (b - a) * z)) / (t * (t - 1))) := by
    have hprod_rhs :
        ∑ t ∈ Tset, ∑ z ∈ Zset,
          eta F (((t - a * z) * (1 - b * z) * ((t - 1) + (b - a) * z)) / (t * (t - 1))) =
        ∑ tz ∈ Tset ×ˢ Zset,
          eta F (((tz.1 - a * tz.2) * (1 - b * tz.2) * ((tz.1 - 1) + (b - a) * tz.2)) /
            (tz.1 * (tz.1 - 1))) :=
      (Finset.sum_product Tset Zset (fun tz : F × F =>
        eta F (((tz.1 - a * tz.2) * (1 - b * tz.2) * ((tz.1 - 1) + (b - a) * tz.2)) /
          (tz.1 * (tz.1 - 1))))).symm
    rw [hprod_rhs]
    refine Finset.sum_bij (fun p _ => (p.1 / p.2, p.2⁻¹)) ?_ ?_ ?_ ?_
    · intro ⟨x, y⟩ hp
      simp only [Dom, Tset, Zset, Finset.mem_filter, Finset.mem_product, Finset.mem_erase,
        Finset.mem_univ, and_true] at hp ⊢
      rcases hp with ⟨⟨hx0, hy0⟩, hxy⟩
      refine ⟨⟨?_, div_ne_zero hx0 hy0⟩, inv_ne_zero hy0⟩
      intro hdiv
      exact hxy (by rw [div_eq_one_iff_eq hy0] at hdiv; exact hdiv)
    · intro ⟨x₁, y₁⟩ h1 ⟨x₂, y₂⟩ h2 h
      simp only [Dom, Finset.mem_filter, Finset.mem_product, Finset.mem_erase,
        Finset.mem_univ, and_true] at h1 h2
      rcases Prod.mk.inj h with ⟨ht, hz⟩
      have hy : y₁ = y₂ := inv_injective hz
      subst hy
      have hx : x₁ = x₂ := by
        have := congrArg (· * y₁) ht
        rwa [div_mul_cancel₀ _ h1.1.2, div_mul_cancel₀ _ h1.1.2] at this
      exact Prod.ext hx rfl
    · intro ⟨t, z⟩ htz
      simp only [Dom, Tset, Zset, Finset.mem_filter, Finset.mem_product, Finset.mem_erase,
        Finset.mem_univ, and_true] at htz ⊢
      rcases htz with ⟨⟨ht1, ht0⟩, hz0⟩
      refine ⟨(t / z, 1 / z), ⟨⟨div_ne_zero ht0 hz0, div_ne_zero one_ne_zero hz0⟩, ?_⟩, ?_⟩
      · intro h; apply ht1; field_simp at h; exact h
      · ext
        · field_simp
        · field_simp
    · intro ⟨x, y⟩ hp
      simp only [Dom, Finset.mem_filter, Finset.mem_product, Finset.mem_erase,
        Finset.mem_univ, and_true] at hp
      rcases hp with ⟨⟨hx0, hy0⟩, hxy⟩
      congr 1
      have hxy' : x - y ≠ 0 := sub_ne_zero.mpr hxy
      have hdiv1 : x / y - 1 ≠ 0 := by
        intro h0; exact hxy ((div_eq_one_iff_eq hy0).mp (sub_eq_zero.mp h0))
      field_simp
  dsimp only
  rw [hreparam]
  -- Show inner sum over z ∈ Zset is -1 for every t ∈ Tset
  have hinner : ∀ t ∈ Tset,
      ∑ z ∈ Zset,
        eta F (((t - a * z) * (1 - b * z) * ((t - 1) + (b - a) * z)) / (t * (t - 1))) = -1 := by
    intro t ht
    simp only [Tset, Finset.mem_erase, Finset.mem_univ, and_true] at ht
    rcases ht with ⟨ht1, ht0⟩
    have ht1' : t - 1 ≠ 0 := sub_ne_zero.mpr ht1
    let P : F → F := fun z =>
      ((t - a * z) * (1 - b * z) * ((t - 1) + (b - a) * z)) / (t * (t - 1))
    have hP0 : P 0 = 1 := by
      simp only [P, mul_zero, sub_zero, add_zero, mul_one]
      exact div_self (mul_ne_zero ht0 ht1')
    have hodd_exists : ∃ z₀ : F, ∀ w : F, P (z₀ - w) = - P (z₀ + w) := by
      unfold branches at hab
      by_cases h3 : (3 : F) = 0
      · simp only [h3, ↓reduceIte, List.mem_singleton, Prod.mk.injEq] at hab
        rcases hab with ⟨rfl, rfl⟩
        refine ⟨(t - 1) / 2, fun w => ?_⟩
        simp only [P, a, b]; push_cast; field_simp; ring
      · simp only [h3, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hab
        rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · refine ⟨(t - 1) / 2, fun w => ?_⟩
          simp only [P, a, b]; push_cast; field_simp; ring
        · refine ⟨1 / 2, fun w => ?_⟩
          simp only [P, a, b]; push_cast; field_simp; ring
        · refine ⟨-t / 2, fun w => ?_⟩
          simp only [P, a, b]; push_cast; field_simp; ring
    rcases hodd_exists with ⟨z₀, hodd⟩
    have htot : ∑ z : F, eta F (P z) = 0 := sum_eta_odd_shifted hq P z₀ hodd
    have hsplit : eta F (P 0) + ∑ z ∈ Zset, eta F (P z) = ∑ z : F, eta F (P z) :=
      Finset.add_sum_erase Finset.univ (fun z => eta F (P z)) (Finset.mem_univ 0)
    rw [hP0, eta_one, htot] at hsplit
    linarith
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul]
  have hTcard : Tset.card = Fintype.card F - 2 := by
    have h10 : (1 : F) ∈ Finset.univ.erase (0 : F) := by simp
    rw [Finset.card_erase_of_mem h10, Finset.card_erase_of_mem (Finset.mem_univ (0 : F)),
      Finset.card_univ]
    omega
  rw [hTcard]
  have h2le : 2 ≤ Fintype.card F := by have := card_ge_three hq; omega
  rw [Nat.cast_sub h2le, Nat.cast_ofNat]
  ring

omit [DecidableEq (PSL2 F)] [Fintype (PSL2 F)] in
/-- The finite-pair count in the proof of Lemma 3 of the archived note is `q^2 - 6q + 10`. -/
lemma card_valid_pairs (hq : Fintype.card F % 4 = 3) {α β : ℤ}
    (hab : (α, β) ∈ branches F) :
    let a : F := (α : F)
    let b : F := (β : F)
    (((Finset.univ.erase (0 : F) ×ˢ Finset.univ.erase (0 : F)).filter
        (fun p : F × F => p.1 ≠ p.2 ∧
          ((p.1 - a) * (p.2 - b) * ((p.1 - p.2) + (b - a))) / (p.1 * p.2 * (p.1 - p.2)) ≠ 0)).card
            : ℚ) =
      (Fintype.card F : ℚ) ^ 2 - 6 * (Fintype.card F : ℚ) + 10 := by
  set a : F := (α : F)
  set b : F := (β : F)
  have h2 : (2 : F) ≠ 0 := two_ne_zero_of_mod4 hq
  -- Key distinctness facts for all branches
  have hdist : a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b ∧ a - b ≠ 0 ∧ a - b ≠ a := by
    unfold branches at hab
    by_cases h3 : (3 : F) = 0
    · simp only [h3, ↓reduceIte, List.mem_singleton, Prod.mk.injEq] at hab
      rcases hab with ⟨rfl, rfl⟩
      simp only [a, b]; push_cast
      refine ⟨one_ne_zero, neg_ne_zero.mpr one_ne_zero, ?_, ?_, ?_⟩
      · intro h; exact h2 (by linear_combination h)
      · intro h; exact h2 (by linear_combination h)
      · intro h; exact neg_ne_zero.mpr one_ne_zero (by linear_combination -h)
    · simp only [h3, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hab
      rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp only [a, b]; push_cast
        refine ⟨one_ne_zero, neg_ne_zero.mpr one_ne_zero, ?_, ?_, ?_⟩
        · intro h; exact h2 (by linear_combination h)
        · intro h; exact h2 (by linear_combination h)
        · intro h; exact one_ne_zero (by linear_combination h)
      · simp only [a, b]; push_cast
        refine ⟨one_ne_zero, h2, ?_, ?_, ?_⟩
        · intro h; exact one_ne_zero (by linear_combination -h)
        · intro h; exact one_ne_zero (by linear_combination -h)
        · intro h; exact h2 (by linear_combination -h)
      · simp only [a, b]; push_cast
        refine ⟨neg_ne_zero.mpr h2, neg_ne_zero.mpr one_ne_zero, ?_, ?_, ?_⟩
        · intro h; exact one_ne_zero (by linear_combination -h)
        · intro h; exact one_ne_zero (by linear_combination -h)
        · intro h; exact one_ne_zero (by linear_combination h)
  rcases hdist with ⟨ha0, hb0, hab_ne, hab_sub, hab_ne_a⟩
  -- Rewrite the valid set as Box \ (L1 ∪ L2)
  set Box := (Finset.univ.erase (0 : F)).erase a ×ˢ (Finset.univ.erase (0 : F)).erase b
  set L1 := Box.filter (fun p : F × F => p.1 = p.2)
  set L2 := Box.filter (fun p : F × F => p.2 = p.1 - a + b)
  set V := (Finset.univ.erase (0 : F) ×ˢ Finset.univ.erase (0 : F)).filter
    (fun p : F × F => p.1 ≠ p.2 ∧
      ((p.1 - a) * (p.2 - b) * ((p.1 - p.2) + (b - a))) / (p.1 * p.2 * (p.1 - p.2)) ≠ 0)
  have hV_eq : V = (Box \ L1) \ L2 := by
    ext ⟨x, y⟩
    simp only [V, Box, L1, L2, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_product,
      Finset.mem_erase, Finset.mem_univ, and_true]
    constructor
    · rintro ⟨⟨hx0, hy0⟩, hxy, hdiv⟩
      have hnum : (x - a) * (y - b) * (x - y + (b - a)) ≠ 0 :=
        (div_ne_zero_iff.mp hdiv).1
      have hxa : x ≠ a := fun h => hnum (by simp [h])
      have hyb : y ≠ b := fun h => hnum (by simp [h])
      have hline : y ≠ x - a + b := fun h => hnum (by rw [h]; ring_nf)
      refine ⟨⟨⟨⟨hxa, hx0⟩, ⟨hyb, hy0⟩⟩, fun h => hxy h.2⟩, fun h => hline h.2⟩
    · rintro ⟨⟨⟨⟨hxa, hx0⟩, ⟨hyb, hy0⟩⟩, hnot1⟩, hnot2⟩
      have hxy : x ≠ y := fun h => hnot1 ⟨⟨⟨hxa, hx0⟩, ⟨hyb, hy0⟩⟩, h⟩
      have hline : y ≠ x - a + b := fun h => hnot2 ⟨⟨⟨hxa, hx0⟩, ⟨hyb, hy0⟩⟩, h⟩
      refine ⟨⟨hx0, hy0⟩, hxy, div_ne_zero ?_ ?_⟩
      · refine mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hxa) (sub_ne_zero.mpr hyb)) ?_
        intro h0; exact hline (by linear_combination -h0)
      · exact mul_ne_zero (mul_ne_zero hx0 hy0) (sub_ne_zero.mpr hxy)
  have hL1_sub : L1 ⊆ Box := Finset.filter_subset _ _
  have hL2_sub : L2 ⊆ Box \ L1 := by
    intro ⟨x, y⟩ hp
    simp only [L2, L1, Finset.mem_sdiff, Finset.mem_filter] at hp ⊢
    refine ⟨hp.1, fun h => hab_ne ?_⟩
    linear_combination hp.2 + h.2
  have hBox_card : Box.card = (Fintype.card F - 2) * (Fintype.card F - 2) := by
    rw [Finset.card_product,
      Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨ha0, Finset.mem_univ a⟩),
      Finset.card_erase_of_mem (Finset.mem_univ (0 : F)),
      Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hb0, Finset.mem_univ b⟩),
      Finset.card_erase_of_mem (Finset.mem_univ (0 : F)), Finset.card_univ]
    congr 1
  have hL1_card : L1.card = Fintype.card F - 3 := by
    have hbij : L1.card = (((Finset.univ.erase (0 : F)).erase a).erase b).card := by
      refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
      · intro ⟨x, y⟩ hp
        simp only [L1, Box, Finset.mem_filter, Finset.mem_product, Finset.mem_erase,
          Finset.mem_univ, and_true] at hp ⊢
        rcases hp with ⟨⟨⟨hxa, hx0⟩, ⟨hyb, _⟩⟩, rfl⟩
        exact ⟨hyb, hxa, hx0⟩
      · intro ⟨x₁, y₁⟩ h1 ⟨x₂, y₂⟩ h2 h
        have e1 : x₁ = y₁ := (Finset.mem_filter.mp h1).2
        have e2 : x₂ = y₂ := (Finset.mem_filter.mp h2).2
        exact Prod.ext h (e1.symm.trans (h.trans e2))
      · intro x hx
        simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hx
        refine ⟨(x, x), ?_, rfl⟩
        simp [L1, Box, hx.1, hx.2.1, hx.2.2]
    rw [hbij,
      Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab_ne.symm, Finset.mem_erase.mpr ⟨hb0,
        Finset.mem_univ b⟩⟩),
      Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨ha0, Finset.mem_univ a⟩),
      Finset.card_erase_of_mem (Finset.mem_univ (0 : F)), Finset.card_univ]
    omega
  have hL2_card : L2.card = Fintype.card F - 3 := by
    have hbij : L2.card = (((Finset.univ.erase (0 : F)).erase a).erase (a - b)).card := by
      refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
      · intro ⟨x, y⟩ hp
        simp only [L2, Box, Finset.mem_filter, Finset.mem_product, Finset.mem_erase,
          Finset.mem_univ, and_true] at hp ⊢
        rcases hp with ⟨⟨⟨hxa, hx0⟩, ⟨hyb, hy0⟩⟩, hy_eq⟩
        refine ⟨?_, hxa, hx0⟩
        intro h; apply hy0; rw [hy_eq, h]; ring
      · intro ⟨x₁, y₁⟩ h1 ⟨x₂, y₂⟩ h2 h
        dsimp only at h
        have e1 : y₁ = x₁ - a + b := (Finset.mem_filter.mp h1).2
        have e2 : y₂ = x₂ - a + b := (Finset.mem_filter.mp h2).2
        exact Prod.ext h (by rw [e1, e2, h])
      · intro x hx
        simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hx
        refine ⟨(x, x - a + b), ?_, rfl⟩
        have h1 : x - a + b ≠ b := fun h => hx.2.1 (by linear_combination h)
        have h2 : x - a + b ≠ 0 := fun h => hx.1 (by linear_combination h)
        simp [L2, Box, hx.2.1, hx.2.2, h1, h2]
    rw [hbij,
      Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab_ne_a, Finset.mem_erase.mpr ⟨hab_sub,
        Finset.mem_univ (a - b)⟩⟩),
      Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨ha0, Finset.mem_univ a⟩),
      Finset.card_erase_of_mem (Finset.mem_univ (0 : F)), Finset.card_univ]
    omega
  have hVcard : V.card = Box.card - L1.card - L2.card := by
    rw [hV_eq, Finset.card_sdiff_of_subset hL2_sub, Finset.card_sdiff_of_subset hL1_sub]
  have hq3 : 3 ≤ Fintype.card F := card_ge_three hq
  have hsub1 : L1.card ≤ Box.card := Finset.card_le_card hL1_sub
  have hsub2 : L2.card ≤ Box.card - L1.card := by
    rw [← Finset.card_sdiff_of_subset hL1_sub]; exact Finset.card_le_card hL2_sub
  dsimp only
  change (V.card : ℚ) = _
  rw [hVcard, Nat.cast_sub hsub2, Nat.cast_sub hsub1, hBox_card, hL1_card, hL2_card]
  have h2le : 2 ≤ Fintype.card F := by omega
  push_cast [Nat.cast_sub h2le, Nat.cast_sub hq3]
  ring

private noncomputable def cTriple (a b : F) (P : PG1 F × PG1 F × PG1 F) : ℚ :=
  ((Finset.univ.filter (fun k : PSL2 F =>
      pslPerm F k P.1 = P.1 ∧
      pslPerm F k P.2.1 = pslPerm F (hPow (-a)) P.2.1 ∧
      pslPerm F k P.2.2 = pslPerm F (hPow (-b)) P.2.2)).card : ℚ)

private def tripleCls (P : PG1 F × PG1 F × PG1 F) : Fin 4 :=
  if P.1 = P.2.1 ∧ P.2.1 = P.2.2 then 0
  else if P.1 = P.2.1 ∨ P.1 = P.2.2 ∨ P.2.1 = P.2.2 then 1
  else if P.1 = none ∨ P.2.1 = none ∨ P.2.2 = none then 2
  else 3

omit [DecidableEq (PSL2 F)] in
private lemma lemma5_case1 (hq : Fintype.card F % 4 = 3) {a b : F} (ha0 : a ≠ 0) :
    ∑ P ∈ Finset.univ.filter (fun P : PG1 F × PG1 F × PG1 F => tripleCls P = 0), cTriple a b P =
      (Fintype.card F : ℚ) * ((Fintype.card F : ℚ) - 1) / 2 := by
  rw [Finset.sum_eq_single (none, none, none)]
  · simp only [cTriple, pslPerm_hPow_none, and_self]
    exact card_BInf_rat hq
  · intro ⟨P₁, P₂, P₃⟩ hmem hne
    have h0 : P₁ = P₂ ∧ P₂ = P₃ := by
      have h1 := (Finset.mem_filter.mp hmem).2
      unfold tripleCls at h1; dsimp only at h1
      split_ifs at h1 with c1 c2 c3
      · exact c1
      · exact absurd h1 (by decide)
      · exact absurd h1 (by decide)
      · exact absurd h1 (by decide)
    rcases h0 with ⟨rfl, rfl⟩
    have hPne : P₁ ≠ none := fun h => hne (by simp [h])
    have hempty : Finset.univ.filter (fun k : PSL2 F =>
        pslPerm F k P₁ = P₁ ∧ pslPerm F k P₁ = pslPerm F (hPow (-a)) P₁ ∧
        pslPerm F k P₁ = pslPerm F (hPow (-b)) P₁) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro k _ ⟨hk1, hk2, _⟩
      exact hPne ((pslPerm_hPow_fix_iff (neg_ne_zero.mpr ha0) P₁).mp (hk2.symm.trans hk1))
    simp [cTriple, hempty]
  · intro habs; exact (habs (by simp [tripleCls])).elim

omit [DecidableEq (PSL2 F)] in
private lemma lemma5_case2 (hq : Fintype.card F % 4 = 3) {a b : F}
    (ha0 : a ≠ 0) (hb0 : b ≠ 0) (hab_ne : a ≠ b) :
    ∑ P ∈ Finset.univ.filter (fun P : PG1 F × PG1 F × PG1 F => tripleCls P = 1), cTriple a b P =
      3 * ((Fintype.card F : ℚ) * ((Fintype.card F : ℚ) - 1) / 2) := by
  set q : ℚ := (Fintype.card F : ℚ)
  have h2_val : ∀ (P₁ P₂ Q₁ Q₂ : PG1 F), P₁ ≠ P₂ → Q₁ ≠ Q₂ →
      ((Finset.univ.filter (fun k : PSL2 F => pslPerm F k P₁ = Q₁ ∧ pslPerm F k P₂ = Q₂)).card :
        ℚ) =
        (q - 1) / 2 := by
    intro P₁ P₂ Q₁ Q₂ hP hQ
    have h := card_stab_two_points hq hP hQ
    have h1' : 1 ≤ Fintype.card F := by have := card_ge_three hq; omega
    have hq' := congrArg (fun n : ℕ => (n : ℚ)) h
    push_cast [Nat.cast_sub h1'] at hq'
    dsimp only [q]; linarith
  set S12 := Finset.univ.image (fun x : F => ((none : PG1 F), (none : PG1 F), some x))
  set S13 := Finset.univ.image (fun x : F => ((none : PG1 F), some x, (none : PG1 F)))
  set S23 := Finset.univ.image (fun x : F => (some x, (none : PG1 F), (none : PG1 F)))
  have hsub : S12 ∪ S13 ∪ S23 ⊆ Finset.univ.filter (fun P => tripleCls P = 1) := by
    intro P hP
    simp only [S12, S13, S23, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hP
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rcases hP with (⟨x, rfl⟩ | ⟨x, rfl⟩) | ⟨x, rfl⟩ <;> simp [tripleCls]
  have hzero_out : ∀ P ∈ Finset.univ.filter (fun P => tripleCls P = 1),
      P ∉ S12 ∪ S13 ∪ S23 → cTriple a b P = 0 := by
    intro ⟨P₁, P₂, P₃⟩ hmem hnot
    have hcond : ¬ (P₁ = P₂ ∧ P₂ = P₃) ∧ (P₁ = P₂ ∨ P₁ = P₃ ∨ P₂ = P₃) := by
      have h1 := (Finset.mem_filter.mp hmem).2
      unfold tripleCls at h1; dsimp only at h1
      split_ifs at h1 with c1 c2 c3
      · exact absurd h1 (by decide)
      · exact ⟨c1, c2⟩
      · exact absurd h1 (by decide)
      · exact absurd h1 (by decide)
    have hempty : Finset.univ.filter (fun k : PSL2 F =>
        pslPerm F k P₁ = P₁ ∧ pslPerm F k P₂ = pslPerm F (hPow (-a)) P₂ ∧
        pslPerm F k P₃ = pslPerm F (hPow (-b)) P₃) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro k _ ⟨hk1, hk2, hk3⟩
      rcases hcond.2 with rfl | rfl | rfl
      · have hfix : pslPerm F (hPow (-a)) P₁ = P₁ := hk2.symm.trans hk1
        have hP1 : P₁ = none := (pslPerm_hPow_fix_iff (neg_ne_zero.mpr ha0) P₁).mp hfix
        subst hP1
        cases P₃ with
        | none => exact hcond.1 ⟨rfl, rfl⟩
        | some x => exact hnot (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩)))
      · have hfix : pslPerm F (hPow (-b)) P₁ = P₁ := hk3.symm.trans hk1
        have hP1 : P₁ = none := (pslPerm_hPow_fix_iff (neg_ne_zero.mpr hb0) P₁).mp hfix
        subst hP1
        cases P₂ with
        | none => exact hcond.1 ⟨rfl, rfl⟩
        | some x => exact hnot (Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩)))
      · have hfix : pslPerm F (hPow (a - b)) P₂ = P₂ := by
          have h := hk2.symm.trans hk3
          have h' := congrArg (pslPerm F (hPow a)) h
          rw [← Equiv.Perm.mul_apply, ← map_mul, ← hPow_add, add_neg_cancel, hPow_zero,
            map_one, Equiv.Perm.one_apply, ← Equiv.Perm.mul_apply, ← map_mul, ← hPow_add] at h'
          simpa [sub_eq_add_neg] using h'.symm
        have hP2 : P₂ = none := (pslPerm_hPow_fix_iff (sub_ne_zero.mpr hab_ne) P₂).mp hfix
        subst hP2
        cases P₁ with
        | none => exact hcond.1 ⟨rfl, rfl⟩
        | some x => exact hnot (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x,
          Finset.mem_univ _, rfl⟩))
    simp [cTriple, hempty]
  rw [← Finset.sum_subset hsub hzero_out]
  have hd12 : Disjoint S12 S13 := by
    rw [Finset.disjoint_left]; intro P h1 h2
    simp only [S12, S13, Finset.mem_image] at h1 h2
    rcases h1 with ⟨x, _, rfl⟩; rcases h2 with ⟨y, _, h⟩; simp at h
  have hd13 : Disjoint S12 S23 := by
    rw [Finset.disjoint_left]; intro P h1 h2
    simp only [S12, S23, Finset.mem_image] at h1 h2
    rcases h1 with ⟨x, _, rfl⟩; rcases h2 with ⟨y, _, h⟩; simp at h
  have hd23 : Disjoint S13 S23 := by
    rw [Finset.disjoint_left]; intro P h1 h2
    simp only [S13, S23, Finset.mem_image] at h1 h2
    rcases h1 with ⟨x, _, rfl⟩; rcases h2 with ⟨y, _, h⟩; simp at h
  rw [Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hd13, hd23⟩), Finset.sum_union hd12]
  have hsum12 : ∑ P ∈ S12, cTriple a b P = q * (q - 1) / 2 := by
    rw [Finset.sum_image (fun x _ y _ h => by simpa using h)]
    have hterm : ∀ x : F, cTriple a b (none, none, some x) = (q - 1) / 2 := fun x => by
      simp only [cTriple, pslPerm_hPow_none, and_self_left, pslPerm_hPow_some]
      exact h2_val none (some x) none (some (x + -b)) (by simp) (by simp)
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  have hsum13 : ∑ P ∈ S13, cTriple a b P = q * (q - 1) / 2 := by
    rw [Finset.sum_image (fun x _ y _ h => by simpa using h)]
    have hterm : ∀ x : F, cTriple a b (none, some x, none) = (q - 1) / 2 := fun x => by
      simp only [cTriple, pslPerm_hPow_none, pslPerm_hPow_some]
      have hfilt : Finset.univ.filter (fun k : PSL2 F =>
          pslPerm F k none = none ∧ pslPerm F k (some x) = some (x + -a) ∧
          pslPerm F k none = none) =
        Finset.univ.filter (fun k : PSL2 F =>
          pslPerm F k none = none ∧ pslPerm F k (some x) = some (x + -a)) := by
        ext k; simp; tauto
      rw [hfilt]
      exact h2_val none (some x) none (some (x + -a)) (by simp) (by simp)
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  have hsum23 : ∑ P ∈ S23, cTriple a b P = q * (q - 1) / 2 := by
    rw [Finset.sum_image (fun x _ y _ h => by simpa using h)]
    have hterm : ∀ x : F, cTriple a b (some x, none, none) = (q - 1) / 2 := fun x => by
      simp only [cTriple, pslPerm_hPow_none, and_self]
      exact h2_val (some x) none (some x) none (by simp) (by simp)
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  rw [hsum12, hsum13, hsum23]; ring

omit [DecidableEq (PSL2 F)] in
private lemma lemma5_case3_sub (hq : Fintype.card F % 4 = 3) {r₁ r₂ : F} (hr : r₁ ≠ r₂) :
    ∑ p ∈ (Finset.univ ×ˢ Finset.univ).filter (fun p : F × F => p.1 ≠ p.2),
      ((Finset.univ.filter (fun k : PSL2 F =>
          pslPerm F k none = none ∧
          pslPerm F k (some p.1) = some (p.1 - r₁) ∧
          pslPerm F k (some p.2) = some (p.2 - r₂))).card : ℚ) =
      (Fintype.card F : ℚ) * ((Fintype.card F : ℚ) - 3) / 2 := by
  set q : ℚ := (Fintype.card F : ℚ)
  have hr' : r₁ - r₂ ≠ 0 := sub_ne_zero.mpr hr
  have hterm : ∀ p ∈ (Finset.univ ×ˢ Finset.univ).filter (fun p : F × F => p.1 ≠ p.2),
      ((Finset.univ.filter (fun k : PSL2 F =>
          pslPerm F k none = none ∧
          pslPerm F k (some p.1) = some (p.1 - r₁) ∧
          pslPerm F k (some p.2) = some (p.2 - r₂))).card : ℚ) =
        if p.1 - r₁ ≠ p.2 - r₂ ∧ IsSquare (((p.2 - r₂) - (p.1 - r₁)) / (p.2 - p.1)) then 1 else 0
          := by
    intro ⟨x, y⟩ hp
    have hxy : x ≠ y := (Finset.mem_filter.mp hp).2
    by_cases hex : (x - r₁ ≠ y - r₂ ∧ IsSquare (((y - r₂) - (x - r₁)) / (y - x)))
    · dsimp only; rw [ite_eq_left hex]
      rcases (psl2_exists_BInf_two_some_iff hxy).mpr hex with ⟨g, hg1, hg2, hg3⟩
      have hsing : Finset.univ.filter (fun k : PSL2 F =>
          pslPerm F k none = none ∧
          pslPerm F k (some x) = some (x - r₁) ∧
          pslPerm F k (some y) = some (y - r₂)) = {g} := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · rintro ⟨hk1, hk2, hk3⟩
          exact psl2_stab_three_unique (P₁ := none) (P₂ := some x) (P₃ := some y)
            (by simp) (by simp) (by simp [hxy])
            (hk1.trans hg1.symm) (hk2.trans hg2.symm) (hk3.trans hg3.symm)
        · rintro rfl; exact ⟨hg1, hg2, hg3⟩
      simp [hsing]
    · dsimp only; rw [ite_eq_right hex]
      have hempty : Finset.univ.filter (fun k : PSL2 F =>
          pslPerm F k none = none ∧
          pslPerm F k (some x) = some (x - r₁) ∧
          pslPerm F k (some y) = some (y - r₂)) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro k _ hk
        exact hex ((psl2_exists_BInf_two_some_iff hxy).mp ⟨k, hk⟩)
      simp [hempty]
  rw [Finset.sum_congr rfl hterm, Finset.sum_boole]
  set S1 := (Finset.univ.filter (fun u : F => u ≠ 0 ∧ IsSquare u)).erase (1 : F)
  have hbij :
      (((Finset.univ ×ˢ Finset.univ).filter (fun p : F × F => p.1 ≠ p.2)).filter
        (fun p : F × F => p.1 - r₁ ≠ p.2 - r₂ ∧ IsSquare (((p.2 - r₂) - (p.1 - r₁)) /
          (p.2 - p.1)))).card =
      ((Finset.univ : Finset F) ×ˢ S1).card := by
    refine Finset.card_bij (fun p _ => (p.1, 1 + (r₁ - r₂) / (p.2 - p.1))) ?_ ?_ ?_
    · intro ⟨x, y⟩ hp
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and, S1,
        Finset.mem_erase] at hp ⊢
      rcases hp with ⟨hxy, hne, hsq⟩
      have hyx : y - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hxy)
      have hratio : ((y - r₂) - (x - r₁)) / (y - x) = 1 + (r₁ - r₂) / (y - x) := by
        field_simp; ring
      rw [hratio] at hsq
      refine ⟨?_, ?_, hsq⟩
      · intro h1
        have : (r₁ - r₂) / (y - x) = 0 := by linear_combination h1
        exact hr' ((div_eq_zero_iff.mp this).resolve_right hyx)
      · intro h0
        rw [← hratio] at h0
        have : (y - r₂) - (x - r₁) = 0 := (div_eq_zero_iff.mp h0).resolve_right hyx
        exact hne (by linear_combination -this)
    · intro ⟨x₁, y₁⟩ h1 ⟨x₂, y₂⟩ h2 h
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at h1 h2
      rcases Prod.mk.inj h with ⟨rfl, hy⟩
      have hd1 : y₁ - x₁ ≠ 0 := sub_ne_zero.mpr (Ne.symm h1.1)
      have hd2 : y₂ - x₁ ≠ 0 := sub_ne_zero.mpr (Ne.symm h2.1)
      have hdiv : (r₁ - r₂) / (y₁ - x₁) = (r₁ - r₂) / (y₂ - x₁) := by linear_combination hy
      have hsub : y₁ - x₁ = y₂ - x₁ := by
        field_simp at hdiv
        exact hdiv.symm
      exact Prod.ext rfl (by linear_combination hsub)
    · intro ⟨x, u⟩ hxu
      simp only [Finset.mem_product, Finset.mem_univ, true_and, S1, Finset.mem_erase,
        Finset.mem_filter] at hxu
      rcases hxu with ⟨hu1, hu0, hsq⟩
      have hu1' : u - 1 ≠ 0 := sub_ne_zero.mpr hu1
      refine ⟨(x, x + (r₁ - r₂) / (u - 1)), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
        have hxy : x ≠ x + (r₁ - r₂) / (u - 1) := by
          intro h
          have : (r₁ - r₂) / (u - 1) = 0 := by linear_combination -h
          exact hr' ((div_eq_zero_iff.mp this).resolve_right hu1')
        have hratio : ((x + (r₁ - r₂) / (u - 1) - r₂) - (x - r₁)) /
            (x + (r₁ - r₂) / (u - 1) - x) = u := by
          field_simp [hu1', hr']; ring
        refine ⟨hxy, ?_, by rw [hratio]; exact hsq⟩
        intro h
        apply hu0; rw [← hratio, h, sub_self, zero_div]
      · ext
        · rfl
        · field_simp [hu1', hr']; ring
  rw [hbij, Finset.card_product, Finset.card_univ, Nat.cast_mul]
  have h1mem : (1 : F) ∈ Finset.univ.filter (fun u : F => u ≠ 0 ∧ IsSquare u) := by
    simp [IsSquare.one]
  have hS1_card : (S1.card : ℚ) = (q - 3) / 2 := by
    rw [Finset.card_erase_of_mem h1mem]
    have hpos : 1 ≤ (Finset.univ.filter (fun u : F => u ≠ 0 ∧ IsSquare u)).card :=
      Finset.card_pos.mpr ⟨1, h1mem⟩
    rw [Nat.cast_sub hpos, card_isSquare_nz_rat hq, Nat.cast_one]
    dsimp only [q]; ring
  rw [hS1_card]; dsimp only [q]; ring

omit [DecidableEq (PSL2 F)] in
private lemma lemma5_case3 (hq : Fintype.card F % 4 = 3) {a b : F}
    (ha0 : a ≠ 0) (hb0 : b ≠ 0) (hab_ne : a ≠ b) :
    ∑ P ∈ Finset.univ.filter (fun P : PG1 F × PG1 F × PG1 F => tripleCls P = 2), cTriple a b P =
      3 * ((Fintype.card F : ℚ) * ((Fintype.card F : ℚ) - 3) / 2) := by
  set D2 := (Finset.univ ×ˢ Finset.univ).filter (fun p : F × F => p.1 ≠ p.2)
  set U1 := D2.image (fun p : F × F => ((none : PG1 F), some p.1, some p.2))
  set U2 := D2.image (fun p : F × F => (some p.1, (none : PG1 F), some p.2))
  set U3 := D2.image (fun p : F × F => (some p.1, some p.2, (none : PG1 F)))
  have hUeq : Finset.univ.filter (fun P => tripleCls P = 2) = U1 ∪ U2 ∪ U3 := by
    ext ⟨P₁, P₂, P₃⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, U1, U2, U3, D2, Finset.mem_union,
      Finset.mem_image, Finset.mem_product, Prod.mk.injEq]
    cases P₁ <;> cases P₂ <;> cases P₃ <;> simp [tripleCls]; split_ifs <;> simp
  have hd12 : Disjoint U1 U2 := by
    rw [Finset.disjoint_left]; intro P h1 h2
    simp only [U1, U2, Finset.mem_image] at h1 h2
    rcases h1 with ⟨_, _, rfl⟩; rcases h2 with ⟨_, _, h⟩; simp at h
  have hd13 : Disjoint U1 U3 := by
    rw [Finset.disjoint_left]; intro P h1 h2
    simp only [U1, U3, Finset.mem_image] at h1 h2
    rcases h1 with ⟨_, _, rfl⟩; rcases h2 with ⟨_, _, h⟩; simp at h
  have hd23 : Disjoint U2 U3 := by
    rw [Finset.disjoint_left]; intro P h1 h2
    simp only [U2, U3, Finset.mem_image] at h1 h2
    rcases h1 with ⟨_, _, rfl⟩; rcases h2 with ⟨_, _, h⟩; simp at h
  rw [hUeq, Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hd13, hd23⟩), Finset.sum_union hd12]
  have hS1 : ∑ P ∈ U1, cTriple a b P = (Fintype.card F : ℚ) * ((Fintype.card F : ℚ) - 3) / 2 := by
    rw [Finset.sum_image (fun ⟨x₁, y₁⟩ _ ⟨x₂, y₂⟩ _ h => by simpa using h)]
    have hc : ∀ p ∈ D2, cTriple a b (none, some p.1, some p.2) =
        ((Finset.univ.filter (fun k : PSL2 F =>
            pslPerm F k none = none ∧
            pslPerm F k (some p.1) = some (p.1 - a) ∧
            pslPerm F k (some p.2) = some (p.2 - b))).card : ℚ) := fun ⟨x, y⟩ _ => by
      simp [cTriple, pslPerm_hPow_some, sub_eq_add_neg]
    rw [Finset.sum_congr rfl hc]
    exact lemma5_case3_sub hq hab_ne
  have hS2 : ∑ P ∈ U2, cTriple a b P = (Fintype.card F : ℚ) * ((Fintype.card F : ℚ) - 3) / 2 := by
    rw [Finset.sum_image (fun ⟨x₁, y₁⟩ _ ⟨x₂, y₂⟩ _ h => by simpa using h)]
    have hc : ∀ p ∈ D2, cTriple a b (some p.1, none, some p.2) =
        ((Finset.univ.filter (fun k : PSL2 F =>
            pslPerm F k none = none ∧
            pslPerm F k (some p.1) = some (p.1 - 0) ∧
            pslPerm F k (some p.2) = some (p.2 - b))).card : ℚ) := fun ⟨x, y⟩ _ => by
      simp only [cTriple, pslPerm_hPow_none, pslPerm_hPow_some, sub_eq_add_neg]
      congr 2; ext k; simp; tauto
    rw [Finset.sum_congr rfl hc]
    exact lemma5_case3_sub hq hb0.symm
  have hS3 : ∑ P ∈ U3, cTriple a b P = (Fintype.card F : ℚ) * ((Fintype.card F : ℚ) - 3) / 2 := by
    rw [Finset.sum_image (fun ⟨x₁, y₁⟩ _ ⟨x₂, y₂⟩ _ h => by simpa using h)]
    have hc : ∀ p ∈ D2, cTriple a b (some p.1, some p.2, none) =
        ((Finset.univ.filter (fun k : PSL2 F =>
            pslPerm F k none = none ∧
            pslPerm F k (some p.1) = some (p.1 - 0) ∧
            pslPerm F k (some p.2) = some (p.2 - a))).card : ℚ) := fun ⟨x, y⟩ _ => by
      simp only [cTriple, pslPerm_hPow_none, pslPerm_hPow_some, sub_eq_add_neg]
      congr 2; ext k; simp; tauto
    rw [Finset.sum_congr rfl hc]
    exact lemma5_case3_sub hq ha0.symm
  rw [hS1, hS2, hS3]; ring

omit [DecidableEq (PSL2 F)] in
private lemma lemma5_case4 (hq : Fintype.card F % 4 = 3) {α β : ℤ}
    (hab : (α, β) ∈ branches F) :
    let a : F := (α : F)
    let b : F := (β : F)
    ∑ P ∈ Finset.univ.filter (fun P : PG1 F × PG1 F × PG1 F => tripleCls P = 3), cTriple a b P =
      (Fintype.card F : ℚ) * ((Fintype.card F : ℚ) ^ 2 - 7 * (Fintype.card F : ℚ) + 12) / 2 := by
  dsimp only
  set a : F := (α : F)
  set b : F := (β : F)
  set q : ℚ := (Fintype.card F : ℚ)
  set Dom := (Finset.univ.erase (0 : F) ×ˢ Finset.univ.erase (0 : F)).filter
    (fun p : F × F => p.1 ≠ p.2)
  let R : F × F → F := fun p =>
    ((p.1 - a) * (p.2 - b) * ((p.1 - p.2) + (b - a))) / (p.1 * p.2 * (p.1 - p.2))
  have hbij :
      ∑ P ∈ Finset.univ.filter (fun P => tripleCls P = 3), cTriple a b P =
      ∑ P₁ : F, ∑ p ∈ Dom,
        if R p ≠ 0 ∧ IsSquare (R p) then (1 : ℚ) else 0 := by
    have hprod_rhs :
        ∑ P₁ : F, ∑ p ∈ Dom, (if R p ≠ 0 ∧ IsSquare (R p) then (1 : ℚ) else 0) =
        ∑ q3 ∈ (Finset.univ : Finset F) ×ˢ Dom,
          (if R q3.2 ≠ 0 ∧ IsSquare (R q3.2) then (1 : ℚ) else 0) :=
      (Finset.sum_product (Finset.univ : Finset F) Dom
        (fun q3 : F × F × F => if R q3.2 ≠ 0 ∧ IsSquare (R q3.2) then (1 : ℚ) else 0)).symm
    rw [hprod_rhs]
    refine (Finset.sum_bij
      (fun (q3 : F × F × F) _ => (some q3.1, some (q3.1 + q3.2.1), some (q3.1 + q3.2.2)))
      ?_ ?_ ?_ ?_).symm
    · intro ⟨P₁, x, y⟩ h
      simp only [Finset.mem_product, Finset.mem_univ, true_and, and_true, Dom, Finset.mem_filter,
        Finset.mem_erase] at h ⊢
      rcases h with ⟨⟨hx0, hy0⟩, hxy⟩
      have h12 : P₁ ≠ P₁ + x := fun e => hx0 (by linear_combination -e)
      have h13 : P₁ ≠ P₁ + y := fun e => hy0 (by linear_combination -e)
      have h23 : P₁ + x ≠ P₁ + y := fun e => hxy (by linear_combination e)
      simp [tripleCls, h12, h13, h23]
    · intro ⟨P₁, x₁, y₁⟩ _ ⟨P₂, x₂, y₂⟩ _ h
      simp only [Prod.mk.injEq, Option.some.injEq] at h
      rcases h with ⟨rfl, hx, hy⟩
      exact Prod.ext rfl (Prod.ext (by linear_combination hx) (by linear_combination hy))
    · intro ⟨P₁, P₂, P₃⟩ h
      have hcls := (Finset.mem_filter.mp h).2
      unfold tripleCls at hcls; dsimp only at hcls
      have hcond : ¬(P₁ = P₂ ∧ P₂ = P₃) ∧ ¬(P₁ = P₂ ∨ P₁ = P₃ ∨ P₂ = P₃) ∧
          ¬(P₁ = none ∨ P₂ = none ∨ P₃ = none) := by
        split_ifs at hcls with c1 c2 c3
        · exact absurd hcls (by decide)
        · exact absurd hcls (by decide)
        · exact absurd hcls (by decide)
        · exact ⟨c1, c2, c3⟩
      cases P₁ with
      | none => exact (hcond.2.2 (Or.inl rfl)).elim
      | some u₁ =>
        cases P₂ with
        | none => exact (hcond.2.2 (Or.inr (Or.inl rfl))).elim
        | some u₂ =>
          cases P₃ with
          | none => exact (hcond.2.2 (Or.inr (Or.inr rfl))).elim
          | some u₃ =>
            have hne : u₁ ≠ u₂ ∧ u₁ ≠ u₃ ∧ u₂ ≠ u₃ := by
              have h2 := hcond.2.1
              simp only [Option.some.injEq, not_or] at h2
              exact ⟨h2.1, h2.2.1, h2.2.2⟩
            refine ⟨(u₁, u₂ - u₁, u₃ - u₁), ?_, ?_⟩
            · simp only [Finset.mem_product, Finset.mem_univ, true_and, and_true, Dom,
                Finset.mem_filter, Finset.mem_erase]
              exact ⟨⟨sub_ne_zero.mpr hne.1.symm, sub_ne_zero.mpr hne.2.1.symm⟩,
                fun e => hne.2.2 (by linear_combination e)⟩
            · simp
    · intro ⟨P₁, x, y⟩ h
      simp only [Finset.mem_product, Finset.mem_univ, true_and, and_true, Dom, Finset.mem_filter,
        Finset.mem_erase] at h
      rcases h with ⟨⟨hx0, hy0⟩, hxy⟩
      have h12 : P₁ ≠ P₁ + x := fun e => hx0 (by linear_combination -e)
      have h13 : P₁ ≠ P₁ + y := fun e => hy0 (by linear_combination -e)
      have h23 : P₁ + x ≠ P₁ + y := fun e => hxy (by linear_combination e)
      have hratio_eq :
          ((P₁ - (P₁ + x + -a)) * ((P₁ + x + -a) - (P₁ + y + -b)) * ((P₁ + y + -b) - P₁)) /
            ((P₁ - (P₁ + x)) * ((P₁ + x) - (P₁ + y)) * ((P₁ + y) - P₁)) = R (x, y) := by
        simp only [R]
        have hden1 : (P₁ - (P₁ + x)) * (P₁ + x - (P₁ + y)) * (P₁ + y - P₁) =
            -(x * y * (x - y)) := by ring
        have hnum1 : (P₁ - (P₁ + x + -a)) * (P₁ + x + -a - (P₁ + y + -b)) * (P₁ + y + -b - P₁) =
            -((x - a) * (y - b) * (x - y + (b - a))) := by ring
        rw [hden1, hnum1, neg_div_neg_eq]
      have hiff : (∃ k : PSL2 F,
          pslPerm F k (some P₁) = some P₁ ∧
          pslPerm F k (some (P₁ + x)) = some (P₁ + x + -a) ∧
          pslPerm F k (some (P₁ + y)) = some (P₁ + y + -b)) ↔
          (R (x, y) ≠ 0 ∧ IsSquare (R (x, y))) := by
        rw [psl2_exists_three_some_iff h12 h13 h23, hratio_eq]
        constructor
        · rintro ⟨hq12, hq13, hq23, hsq⟩
          refine ⟨?_, hsq⟩
          simp only [R]
          refine div_ne_zero ?_ (mul_ne_zero (mul_ne_zero hx0 hy0) (sub_ne_zero.mpr hxy))
          refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_
          · intro h0; exact hq12 (by linear_combination -h0)
          · intro h0; exact hq13 (by linear_combination -h0)
          · intro h0; exact hq23 (by linear_combination h0)
        · rintro ⟨hr0, hsq⟩
          have hnum := (div_ne_zero_iff.mp hr0).1
          refine ⟨?_, ?_, ?_, hsq⟩
          · intro h; apply hnum; have : x - a = 0 := by linear_combination -h
            simp [this]
          · intro h; apply hnum; have : y - b = 0 := by linear_combination -h
            simp [this]
          · intro h; apply hnum; have : x - y + (b - a) = 0 := by linear_combination h
            simp [this]
      dsimp only [cTriple]
      simp only [pslPerm_hPow_some]
      by_cases hex : R (x, y) ≠ 0 ∧ IsSquare (R (x, y))
      · rw [ite_eq_left hex]
        rcases hiff.mpr hex with ⟨g, hg1, hg2, hg3⟩
        have hsing : Finset.univ.filter (fun k : PSL2 F =>
            pslPerm F k (some P₁) = some P₁ ∧
            pslPerm F k (some (P₁ + x)) = some (P₁ + x + -a) ∧
            pslPerm F k (some (P₁ + y)) = some (P₁ + y + -b)) = {g} := by
          ext k
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · rintro ⟨hk1, hk2, hk3⟩
            exact psl2_stab_three_unique (by simp [h12]) (by simp [h13]) (by simp [h23])
              (hk1.trans hg1.symm) (hk2.trans hg2.symm) (hk3.trans hg3.symm)
          · rintro rfl; exact ⟨hg1, hg2, hg3⟩
        simp [hsing]
      · rw [ite_eq_right hex]
        have hempty : Finset.univ.filter (fun k : PSL2 F =>
            pslPerm F k (some P₁) = some P₁ ∧
            pslPerm F k (some (P₁ + x)) = some (P₁ + x + -a) ∧
            pslPerm F k (some (P₁ + y)) = some (P₁ + y + -b)) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro k _ hk
          exact hex (hiff.mp ⟨k, hk⟩)
        simp [hempty]
  rw [hbij, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.sum_boole]
  have hsq_count := two_mul_card_sq_eq Dom R
  have hvalid := card_valid_pairs hq hab
  have hsum_eta := cubic_char_sum_eq hq hab
  have hvalid' : ((Dom.filter (fun p => R p ≠ 0)).card : ℚ) = q ^ 2 - 6 * q + 10 := by
    have hfilt : Dom.filter (fun p => R p ≠ 0) =
        (Finset.univ.erase (0 : F) ×ˢ Finset.univ.erase (0 : F)).filter
          (fun p : F × F => p.1 ≠ p.2 ∧ R p ≠ 0) := by
      ext p; simp [Dom, and_assoc]
    rw [hfilt]; exact hvalid
  rw [hvalid', hsum_eta] at hsq_count
  dsimp only [q] at hsq_count ⊢
  linear_combination (Fintype.card F : ℚ) / 2 * hsq_count

omit [DecidableEq (PSL2 F)] in
/-- Every branch has zero triple sum, as in the proof of Lemma 3 of the archived note. -/
lemma lemma5_triple_sum_zero (hq : Fintype.card F % 4 = 3) {α β : ℤ}
    (hab : (α, β) ∈ branches F) :
    ∑ k : PSL2 F,
      ((fixCount k : ℚ) - 1) *
      ((fixCount ((hElem F) ^ α * k) : ℚ) - 1) *
      ((fixCount ((hElem F) ^ β * k) : ℚ) - 1) = 0 := by
  set a : F := (α : F)
  set b : F := (β : F)
  have h2 : (2 : F) ≠ 0 := two_ne_zero_of_mod4 hq
  have hdist : a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b := by
    unfold branches at hab
    by_cases h3 : (3 : F) = 0
    · simp only [h3, ↓reduceIte, List.mem_singleton, Prod.mk.injEq] at hab
      rcases hab with ⟨rfl, rfl⟩
      simp only [a, b]; push_cast
      exact ⟨one_ne_zero, neg_ne_zero.mpr one_ne_zero, fun h => h2 (by linear_combination h)⟩
    · simp only [h3, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hab
      rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp only [a, b]; push_cast
        exact ⟨one_ne_zero, neg_ne_zero.mpr one_ne_zero, fun h => h2 (by linear_combination h)⟩
      · simp only [a, b]; push_cast
        exact ⟨one_ne_zero, h2, fun h => one_ne_zero (by linear_combination -h)⟩
      · simp only [a, b]; push_cast
        exact ⟨neg_ne_zero.mpr h2, neg_ne_zero.mpr one_ne_zero,
          fun h => one_ne_zero (by linear_combination -h)⟩
  rcases hdist with ⟨ha0, hb0, hab_ne⟩
  have hba0 : b - a ≠ 0 := sub_ne_zero.mpr hab_ne.symm
  have hT1_0 : ∑ k : PSL2 F, (fixCount k : ℚ) = (Fintype.card (PSL2 F) : ℚ) := sum_fixCount hq
  have hT1_a : ∑ k : PSL2 F, (fixCount ((hElem F) ^ α * k) : ℚ) = (Fintype.card (PSL2 F) : ℚ) :=
    (Equiv.sum_comp (Equiv.mulLeft ((hElem F) ^ α)) (fun k => (fixCount k : ℚ))).trans hT1_0
  have hT1_b : ∑ k : PSL2 F, (fixCount ((hElem F) ^ β * k) : ℚ) = (Fintype.card (PSL2 F) : ℚ) :=
    (Equiv.sum_comp (Equiv.mulLeft ((hElem F) ^ β)) (fun k => (fixCount k : ℚ))).trans hT1_0
  have hT2_a : ∑ k : PSL2 F, (fixCount k : ℚ) * (fixCount ((hElem F) ^ α * k) : ℚ) =
      (Fintype.card (PSL2 F) : ℚ) := by
    simp_rw [hPow_zpow]; exact sum_fixCount_pair hq ha0
  have hT2_b : ∑ k : PSL2 F, (fixCount k : ℚ) * (fixCount ((hElem F) ^ β * k) : ℚ) =
      (Fintype.card (PSL2 F) : ℚ) := by
    simp_rw [hPow_zpow]; exact sum_fixCount_pair hq hb0
  have hT2_ab : ∑ k : PSL2 F, (fixCount ((hElem F) ^ α * k) : ℚ) * (fixCount ((hElem F) ^ β * k) :
    ℚ) =
      (Fintype.card (PSL2 F) : ℚ) := by
    have hshift :
        ∑ k : PSL2 F, (fixCount ((hElem F) ^ α * k) : ℚ) * (fixCount ((hElem F) ^ β * k) : ℚ) =
        ∑ k : PSL2 F, (fixCount k : ℚ) * (fixCount (hPow (b - a) * k) : ℚ) := by
      calc ∑ k : PSL2 F, (fixCount ((hElem F) ^ α * k) : ℚ) * (fixCount ((hElem F) ^ β * k) : ℚ)
          = ∑ k : PSL2 F, (fixCount ((hElem F) ^ α * k) : ℚ) *
              (fixCount (hPow (b - a) * ((hElem F) ^ α * k)) : ℚ) := by
            refine Finset.sum_congr rfl fun k _ => ?_
            congr 2
            rw [hPow_zpow, hPow_zpow, ← mul_assoc, ← hPow_add]
            simp [a, b]
        _ = ∑ k : PSL2 F, (fixCount k : ℚ) * (fixCount (hPow (b - a) * k) : ℚ) :=
            Equiv.sum_comp (Equiv.mulLeft ((hElem F) ^ α))
              (fun k => (fixCount k : ℚ) * (fixCount (hPow (b - a) * k) : ℚ))
    rw [hshift]
    exact sum_fixCount_pair hq hba0
  suffices hT3 : ∑ k : PSL2 F,
      (fixCount k : ℚ) * (fixCount (hPow a * k) : ℚ) * (fixCount (hPow b * k) : ℚ) =
      (Fintype.card (PSL2 F) : ℚ) by
    have hexp : ∀ k : PSL2 F,
        ((fixCount k : ℚ) - 1) * ((fixCount ((hElem F) ^ α * k) : ℚ) - 1) *
          ((fixCount ((hElem F) ^ β * k) : ℚ) - 1) =
        (fixCount k : ℚ) * (fixCount ((hElem F) ^ α * k) : ℚ) * (fixCount ((hElem F) ^ β * k) : ℚ)
        - (fixCount k : ℚ) * (fixCount ((hElem F) ^ α * k) : ℚ)
        - (fixCount k : ℚ) * (fixCount ((hElem F) ^ β * k) : ℚ)
        - (fixCount ((hElem F) ^ α * k) : ℚ) * (fixCount ((hElem F) ^ β * k) : ℚ)
        + (fixCount k : ℚ) + (fixCount ((hElem F) ^ α * k) : ℚ)
        + (fixCount ((hElem F) ^ β * k) : ℚ) - 1 := fun k => by ring
    simp_rw [hexp]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, mul_one]
    have hT3' : ∑ k : PSL2 F,
        (fixCount k : ℚ) * (fixCount ((hElem F) ^ α * k) : ℚ) * (fixCount ((hElem F) ^ β * k) : ℚ) =
        (Fintype.card (PSL2 F) : ℚ) := by
      simp_rw [hPow_zpow]; exact hT3
    rw [hT3', hT2_a, hT2_b, hT2_ab, hT1_0, hT1_a, hT1_b]
    ring
  have hT3_eq : ∑ k : PSL2 F,
      (fixCount k : ℚ) * (fixCount (hPow a * k) : ℚ) * (fixCount (hPow b * k) : ℚ) =
      ∑ P : PG1 F × PG1 F × PG1 F, cTriple a b P := by
    have hfix_shift : ∀ (r : F) (k : PSL2 F),
        (fixCount (hPow r * k) : ℚ) =
          ∑ P : PG1 F, if pslPerm F k P = pslPerm F (hPow (-r)) P then (1 : ℚ) else 0 := by
      intro r k
      unfold fixCount
      rw [Finset.sum_boole]
      congr 2
      ext P
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [map_mul, Equiv.Perm.mul_apply, ← hPow_neg]
      constructor
      · intro h
        have h' := congrArg (pslPerm F (hPow r)⁻¹) h
        rwa [← Equiv.Perm.mul_apply, ← map_mul, inv_mul_cancel, map_one,
          Equiv.Perm.one_apply] at h'
      · intro h
        rw [h, ← Equiv.Perm.mul_apply, ← map_mul, mul_inv_cancel, map_one]; rfl
    have hprod : ∀ k : PSL2 F,
        (fixCount k : ℚ) * (fixCount (hPow a * k) : ℚ) * (fixCount (hPow b * k) : ℚ) =
        ∑ P : PG1 F × PG1 F × PG1 F,
          if pslPerm F k P.1 = P.1 ∧ pslPerm F k P.2.1 = pslPerm F (hPow (-a)) P.2.1 ∧
            pslPerm F k P.2.2 = pslPerm F (hPow (-b)) P.2.2 then (1 : ℚ) else 0 := by
      intro k
      have hf0 : (fixCount k : ℚ) = ∑ P₁ : PG1 F, if pslPerm F k P₁ = P₁ then (1 : ℚ) else 0 := by
        unfold fixCount; rw [Finset.sum_boole]
      rw [hf0, hfix_shift a k, hfix_shift b k, mul_assoc, Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun P₁ _ => ?_
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun P₂ _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun P₃ _ => ?_
      split_ifs <;> simp_all
    simp_rw [hprod]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun P _ => by simp only [cTriple]; rw [Finset.sum_boole]
  rw [hT3_eq]
  have hpart4 : ∑ P : PG1 F × PG1 F × PG1 F, cTriple a b P =
      ∑ P ∈ Finset.univ.filter (fun P => tripleCls P = 0), cTriple a b P +
      ∑ P ∈ Finset.univ.filter (fun P => tripleCls P = 1), cTriple a b P +
      ∑ P ∈ Finset.univ.filter (fun P => tripleCls P = 2), cTriple a b P +
      ∑ P ∈ Finset.univ.filter (fun P => tripleCls P = 3), cTriple a b P := by
    have hsum : ∑ i : Fin 4, ∑ P ∈ Finset.univ.filter (fun P => tripleCls P = i), cTriple a b P =
        ∑ P : PG1 F × PG1 F × PG1 F, cTriple a b P := by
      rw [← Finset.sum_biUnion]
      · congr 1; ext P; simp
      · intro i _ j _ hne
        exact Finset.disjoint_filter.mpr fun P _ h1 h2 => hne (h1.symm.trans h2)
    rw [← hsum, Fin.sum_univ_four]
  rw [hpart4, lemma5_case1 hq ha0, lemma5_case2 hq ha0 hb0 hab_ne,
    lemma5_case3 hq ha0 hb0 hab_ne, lemma5_case4 hq hab, card_psl2_rat hq]
  ring

end CubicTraceZero

end Razafimahatratra2612

end
