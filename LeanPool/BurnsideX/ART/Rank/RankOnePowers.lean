/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideART for Lean Pool.

module

public import LeanPool.BurnsideX.ART.Rank.RankOneNormalForms
public import LeanPool.BurnsideX.ART.Word.Reduction

/-!
# Powers of cyclic coproduct normal forms

All normalization here uses the existing indexed-coproduct `Word` equivalence.
The statements do not assume the paper's rank invariants.
-/

@[expose] public section

namespace ART.RankOnePowers

/-- A list satisfying the coproduct reduced-word laws is its own normal form.
This only packages the existing `Word` constructor and inverse equivalence. -/
theorem normalForm_prod_list {ι : Type*} [DecidableEq ι]
    {G : ι → Type*} [∀ i, Group (G i)] [∀ i, DecidableEq (G i)]
    (L : List (Σ i, G i)) (hL : ∀ l ∈ L, l.2 ≠ 1)
    (hc : L.IsChain (fun a b => a.1 ≠ b.1)) :
    (Monoid.CoprodI.Word.equiv (L.map (fun l => Monoid.CoprodI.of l.2)).prod).toList = L := by
  let w : Monoid.CoprodI.Word G := ⟨L, hL, hc⟩
  exact congrArg Monoid.CoprodI.Word.toList (Monoid.CoprodI.Word.equiv.apply_symm_apply w)

/-- The powers of a reduced coproduct word with distinct end factors are literal
repetitions: no syllable reduction occurs at a joining seam. -/
theorem normalForm_pow_of_cyclic_seam {ι : Type*} [DecidableEq ι]
    {G : ι → Type*} [∀ i, Group (G i)] [∀ i, DecidableEq (G i)]
    (w : Monoid.CoprodI.Word G)
    (hseam : ∀ a ∈ w.toList.getLast?, ∀ b ∈ w.toList.head?, a.1 ≠ b.1)
    (k : ℕ) :
    (Monoid.CoprodI.Word.equiv (w.prod ^ k)).toList =
      (List.replicate k w.toList).flatten := by
  have hprod : (((List.replicate k w.toList).flatten).map
      (fun l => Monoid.CoprodI.of l.2)).prod = w.prod ^ k := by
    rw [List.map_flatten, List.map_replicate, List.prod_flatten,
      List.map_replicate, List.prod_replicate]
    rfl
  rw [← hprod]
  apply normalForm_prod_list
  · intro l hl
    obtain ⟨L, hL, hl⟩ := List.mem_flatten.mp hl
    have hLw : L = w.toList := List.eq_of_mem_replicate hL
    subst L
    exact w.ne_one l hl
  · by_cases hw : w.toList = []
    · simp only [hw, List.flatten_replicate_nil, List.isChain_nil]
    · have hnil : [] ∉ List.replicate k w.toList := by
        intro hempty
        exact hw (List.eq_of_mem_replicate hempty).symm
      apply (List.isChain_flatten hnil).mpr
      constructor
      · intro L hL
        have hLw : L = w.toList := List.eq_of_mem_replicate hL
        subst L
        exact w.chain_ne
      · exact List.isChain_replicate_of_rel k hseam

/-- Decoding a cyclically reduced coproduct power gives a literal power of its
balanced free-group word. This is the no-conjugating-context branch of IH 13. -/
theorem balanced_normalForm_pow_of_cyclic_seam {ι : Type*} [DecidableEq ι]
    (n : ℕ) (w : Monoid.CoprodI.Word (fun _ : ι => Multiplicative (ZMod n)))
    (hseam : ∀ a ∈ w.toList.getLast?, ∀ b ∈ w.toList.head?, a.1 ≠ b.1)
    (k : ℕ) :
    ((((Monoid.CoprodI.Word.equiv (w.prod ^ k)).toList.map
      (fun l => FreeGroup.of l.1 ^ l.2.toAdd.valMinAbs)).prod).toWord) =
      (List.replicate k (((w.toList.map
        (fun l => FreeGroup.of l.1 ^ l.2.toAdd.valMinAbs)).prod).toWord)).flatten := by
  rw [RankOneNormalForms.toWord_balanced_prod,
    normalForm_pow_of_cyclic_seam w hseam k,
    List.map_flatten, List.map_replicate, List.flatten_flatten,
    List.map_replicate, ← RankOneNormalForms.toWord_balanced_prod n w]

/-- Equal end-factor indices allow a conjugate with strictly fewer syllables.
The rotated end syllables multiply inside their common factor; if their product
is one, that syllable disappears as well. -/
theorem exists_shorter_conjugate_of_equal_end_indices
    {ι : Type*} {G : ι → Type*}
    [∀ i, Group (G i)]
    (w : Monoid.CoprodI.Word G) (a b : Σ i, G i) (V : List (Σ i, G i))
    (hlist : w.toList = a :: (V ++ [b])) (hab : a.1 = b.1) :
    ∃ v : Monoid.CoprodI.Word G,
      IsConj w.prod v.prod ∧ v.toList.length < w.toList.length := by
  classical
  rcases a with ⟨i, a⟩
  rcases b with ⟨j, b⟩
  dsimp only at hab
  subst j
  have hne (l : Σ i, G i) (hl : l ∈ V) : l.2 ≠ 1 := by
    apply w.ne_one l
    rw [hlist]
    exact List.mem_cons_of_mem _ (List.mem_append_left _ hl)
  have hchain : (V ++ [(⟨i, b⟩ : Σ i, G i)]).IsChain (fun a b => a.1 ≠ b.1) := by
    have h := w.chain_ne
    rw [hlist] at h
    exact h.tail
  have hprod : w.prod = Monoid.CoprodI.of a *
      (V.map (fun l => Monoid.CoprodI.of l.2)).prod * Monoid.CoprodI.of b := by
    change (w.toList.map _).prod = _
    rw [hlist, List.map_cons, List.map_append, List.prod_cons, List.prod_append,
      List.map_singleton, List.prod_singleton, mul_assoc]
  by_cases hba : b * a = 1
  · let v : Monoid.CoprodI.Word G := ⟨V, hne, hchain.left_of_append⟩
    refine ⟨v, ?_, ?_⟩
    · apply isConj_iff.mpr
      refine ⟨(Monoid.CoprodI.of a)⁻¹, ?_⟩
      rw [hprod]
      simp only [mul_assoc, inv_mul_cancel_left, inv_inv, ← map_mul, hba, map_one, mul_one]
      rfl
    · change V.length < w.toList.length
      rw [hlist, List.length_cons, List.length_append, List.length_singleton]
      omega
  · have hc : (V ++ [(⟨i, b * a⟩ : Σ i, G i)]).IsChain (fun a b => a.1 ≠ b.1) := by
      apply List.isChain_append.mpr
      refine ⟨hchain.left_of_append, List.isChain_singleton _, ?_⟩
      intro x hx y hy
      have hy' : y = ⟨i, b * a⟩ := by
        simpa only [List.head?_cons, Option.mem_def, Option.some.injEq] using hy.symm
      subst y
      exact (List.isChain_append.mp hchain).2.2 x hx ⟨i, b⟩ (by simp)
    let v : Monoid.CoprodI.Word G := ⟨V ++ [⟨i, b * a⟩], by
      intro l hl
      rcases List.mem_append.mp hl with hl | hl
      · exact hne l hl
      · have hl' : l = ⟨i, b * a⟩ := List.mem_singleton.mp hl
        subst l
        exact hba, hc⟩
    refine ⟨v, ?_, ?_⟩
    · apply isConj_iff.mpr
      refine ⟨(Monoid.CoprodI.of a)⁻¹, ?_⟩
      rw [hprod]
      change _ = ((V ++ [(⟨i, b * a⟩ : Σ i, G i)]).map
        (fun l => Monoid.CoprodI.of l.2)).prod
      rw [List.map_append, List.prod_append, List.map_singleton, List.prod_singleton]
      simp only [mul_assoc, inv_mul_cancel_left, inv_inv, map_mul]
    · change (V ++ [_]).length < w.toList.length
      rw [hlist, List.length_cons, List.length_append, List.length_singleton,
        List.length_append, List.length_singleton]
      omega

/-- If each factor has exponent dividing n, an element with nontrivial n-th
power has a conjugate whose reduced normal form has distinct end factors.
The proof descends strictly in syllable length when the ends match. -/
theorem exists_cyclic_conjugate_of_pow_ne_one
    {ι : Type*} {G : ι → Type*}
    [∀ i, Group (G i)]
    (n : ℕ) (hfactors : ∀ i (x : G i), x ^ n = 1)
    (w : Monoid.CoprodI.Word G) (hnon : w.prod ^ n ≠ 1) :
    ∃ v : Monoid.CoprodI.Word G, IsConj w.prod v.prod ∧
      ∀ a ∈ v.toList.getLast?, ∀ b ∈ v.toList.head?, a.1 ≠ b.1 := by
  classical
  suffices h : ∀ L : ℕ, ∀ w : Monoid.CoprodI.Word G,
      w.toList.length = L → w.prod ^ n ≠ 1 →
        ∃ v : Monoid.CoprodI.Word G, IsConj w.prod v.prod ∧
          ∀ a ∈ v.toList.getLast?, ∀ b ∈ v.toList.head?, a.1 ≠ b.1 from
    h w.toList.length w rfl hnon
  intro L
  induction L using Nat.strong_induction_on with
  | ind L ih =>
    intro w hlen hnon
    cases hL : w.toList with
    | nil =>
      have hp : w.prod = 1 := by
        change (w.toList.map _).prod = 1
        rw [hL, List.map_nil, List.prod_nil]
      exact False.elim (hnon (by rw [hp, one_pow]))
    | cons a T =>
      rcases List.eq_nil_or_concat T with hT | ⟨V, b, hT⟩
      · have hp : w.prod = Monoid.CoprodI.of a.2 := by
          change (w.toList.map _).prod = _
          rw [hL, hT, List.map_cons, List.map_nil, List.prod_cons,
            List.prod_nil, mul_one]
        exact False.elim (hnon (by rw [hp, ← map_pow, hfactors a.1 a.2, map_one]))
      · have hlist : w.toList = a :: (V ++ [b]) := by
          simpa only [List.concat_eq_append, hT] using hL
        by_cases hab : a.1 ≠ b.1
        · refine ⟨w, IsConj.refl _, ?_⟩
          have hhead : w.toList.head? = some a := by rw [hlist]; rfl
          have hlast : w.toList.getLast? = some b := by
            rw [hlist, ← List.cons_append, List.getLast?_append]
            rfl
          intro x hx y hy
          have hx' : x = b := by
            simpa only [hlast, Option.mem_def, Option.some.injEq] using hx.symm
          have hy' : y = a := by
            simpa only [hhead, Option.mem_def, Option.some.injEq] using hy.symm
          subst x
          subst y
          exact Ne.symm hab
        · obtain ⟨v, hwv, hvlen⟩ :=
            exists_shorter_conjugate_of_equal_end_indices w a b V hlist (not_not.mp hab)
          have hvnon : v.prod ^ n ≠ 1 := by
            intro hv
            have hc := IsConj.pow n hwv
            rw [hv] at hc
            exact hnon (isConj_one_left.mp hc)
          obtain ⟨z, hvz, hz⟩ := ih v.toList.length (by omega) v rfl hvnon
          exact ⟨z, hwv.trans hvz, hz⟩

/-- Every cyclic factor used at rank one has exponent dividing the modulus. -/
theorem cyclic_factor_pow_modulus (n : ℕ) (x : Multiplicative (ZMod n)) : x ^ n = 1 := by
  apply Multiplicative.ext
  simp only [toAdd_pow, toAdd_one, nsmul_eq_mul, ZMod.natCast_self, zero_mul]

/-- A rank-one quotient element whose n-th power is nontrivial has a balanced
free-group period with literal canonical powers. No rank-one canonical-form
definition or construction theorem is used here. -/
theorem exists_balanced_cyclic_period {ι : Type*} [DecidableEq ι]
    (n : ℕ)
    (φ : FreeGroup ι →* Monoid.CoprodI (fun _ : ι => Multiplicative (ZMod n)))
    (hφ : ∀ i : ι, φ (FreeGroup.of i) =
      Monoid.CoprodI.of (i := i) (Multiplicative.ofAdd 1))
    (g : Monoid.CoprodI (fun _ : ι => Multiplicative (ZMod n)))
    (hg : g ^ n ≠ 1) :
    ∃ b : FreeGroup ι, IsConj g (φ b) ∧
      FreeGroup.IsCyclicallyReduced b.toWord ∧
      ∀ k : ℕ,
        ((((Monoid.CoprodI.Word.equiv (φ (b ^ k))).toList.map
          (fun l => FreeGroup.of l.1 ^ l.2.toAdd.valMinAbs)).prod).toWord) =
            (List.replicate k b.toWord).flatten := by
  have hprod : (Monoid.CoprodI.Word.equiv g).prod = g :=
    Monoid.CoprodI.Word.equiv.symm_apply_apply g
  obtain ⟨w, hgw, hseam⟩ := exists_cyclic_conjugate_of_pow_ne_one n
    (fun _ => cyclic_factor_pow_modulus n) (Monoid.CoprodI.Word.equiv g)
      (by rwa [hprod])
  rw [hprod] at hgw
  let b : FreeGroup ι :=
    (w.toList.map (fun l => FreeGroup.of l.1 ^ l.2.toAdd.valMinAbs)).prod
  have hφb : φ b = w.prod := RankOneNormalForms.map_balanced_prod n φ hφ w
  have hshape (k : ℕ) :
      ((((Monoid.CoprodI.Word.equiv (φ (b ^ k))).toList.map
        (fun l => FreeGroup.of l.1 ^ l.2.toAdd.valMinAbs)).prod).toWord) =
          (List.replicate k b.toWord).flatten := by
    rw [map_pow, hφb]
    exact balanced_normalForm_pow_of_cyclic_seam n w hseam k
  refine ⟨b, ?_, ?_, hshape⟩
  · rwa [hφb]
  · have hred := FreeGroup.isReduced_toWord (x :=
        ((Monoid.CoprodI.Word.equiv (φ (b ^ 2))).toList.map
          (fun l => FreeGroup.of l.1 ^ l.2.toAdd.valMinAbs)).prod)
    rw [hshape 2] at hred
    apply cyclicallyReduced_of_repeated_infix b.toWord _ hred
    simpa only [List.replicate_succ, List.replicate_zero, List.flatten_cons,
      List.flatten_nil, List.append_nil] using List.infix_refl (b.toWord ++ b.toWord)

/-- The same period witness has every power fixed by explicit balanced
normalization. This is a group-equality convenience form of the literal-word
conclusion above. -/
theorem exists_balanced_period_with_fixed_powers {ι : Type*} [DecidableEq ι]
    (n : ℕ)
    (φ : FreeGroup ι →* Monoid.CoprodI (fun _ : ι => Multiplicative (ZMod n)))
    (hφ : ∀ i : ι, φ (FreeGroup.of i) =
      Monoid.CoprodI.of (i := i) (Multiplicative.ofAdd 1))
    (g : Monoid.CoprodI (fun _ : ι => Multiplicative (ZMod n)))
    (hg : g ^ n ≠ 1) :
    ∃ b : FreeGroup ι, IsConj g (φ b) ∧
      FreeGroup.IsCyclicallyReduced b.toWord ∧
      ∀ k : ℕ, (((Monoid.CoprodI.Word.equiv (φ (b ^ k))).toList.map
        (fun l => FreeGroup.of l.1 ^ l.2.toAdd.valMinAbs)).prod) = b ^ k := by
  obtain ⟨b, hconj, hcyc, hshape⟩ := exists_balanced_cyclic_period n φ hφ g hg
  refine ⟨b, hconj, hcyc, ?_⟩
  intro k
  have h := congrArg FreeGroup.mk (hshape k)
  simpa only [FreeGroup.mk_toWord, ← FreeGroup.pow_mk] using h

end ART.RankOnePowers
