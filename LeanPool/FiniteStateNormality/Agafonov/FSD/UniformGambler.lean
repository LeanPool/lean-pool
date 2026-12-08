/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.FSD.AccountCapital
public import Mathlib.Data.Fintype.EquivFin

/-!
# Transport of binary fair capital

Dai, Lathrop, Lutz and Mayordomo (2004), Sections 3–4.
One rational account and a rational-wager gambler under the fair coin
have the same unit-seed capital. For ordinary success on a fixed stream,
a finite sum of account balances succeeds exactly when one account does.
-/

@[expose] public section



namespace Agafonov.FSD

open scoped BigOperators

noncomputable section

open Classical in
/-- The uniform reference distribution for the binary transport (DLLM, Section 3). -/
def binaryLaw : LetterDistribution 2 := LetterDistribution.uniform 2 (by decide)

open Classical in
private theorem binary_prob (a : Fin 2) : binaryLaw.prob a = 1 / 2 := by
  change ((2 : ℕ) : ℝ)⁻¹ = _
  norm_num

open Classical in
private theorem binary_support : binaryLaw.FullSupport :=
  fun a => by rw [binary_prob]; norm_num

open Classical in
private def decodeBit (a : Fin 2) : Bool := decide (a = 1)

open Classical in
private theorem decode_encode (b : Bool) : decodeBit (encodeBit b) = b := by
  cases b <;> decide

open Classical in
private theorem map_pref (S : Sequence) (n : ℕ) :
    (pref S n).map encodeBit = prefixList (encodeBit ∘ S) n :=
  List.map_ofFn

open Classical in
private theorem binary_mass_gale (s : ℝ) (w : List (Fin 2)) :
    binaryLaw.wordMass w ^ (1 - s) = (2 : ℝ) ^ ((s - 1) * w.length) := by
  rw [binaryLaw, LetterDistribution.uniform_wordMass]
  have hn : (0 : ℝ) ≤ ((2 : ℕ) : ℝ) := Nat.cast_nonneg _
  rw [Real.inv_rpow (pow_nonneg hn _) (1 - s),
    ← Real.rpow_neg (pow_nonneg hn _) (1 - s),
    show -(1 - s) = s - 1 by ring, ← Real.rpow_natCast, ← Real.rpow_mul hn]
  push_cast
  congr 1
  ring

open Classical in
private theorem gale_transport {Q : Type} (G : Gambler) (hone : G.accounts = 1)
    (H : WeightedGambler binaryLaw Q) (e : Fin G.states ≃ Q)
    (hstart : e G.start = H.start)
    (hstep : ∀ q b, e (G.step q b) = H.step (e q) (encodeBit b))
    (hfactor : ∀ q b, H.factor (e q) (encodeBit b) =
      2 * (if b then (G.bet q (G.sole hone) : ℝ) else 1 -
        G.bet q (G.sole hone))) (s : ℝ) (w : Word) :
    G.gale s w = (G.seed (G.sole hone) : ℝ) * H.galeValue s H.start (w.map encodeBit) := by
  have h (q : Fin G.states) (v : Word) :
      H.capital (e q) (v.map encodeBit) = G.multiplier (G.sole hone) q v := by
    induction v generalizing q with
    | nil => simp only [List.map_nil, WeightedGambler.capital, Gambler.multiplier, Rat.cast_one]
    | cons b v ih =>
      rw [List.map_cons, WeightedGambler.capital, hfactor, ← hstep, ih, Gambler.multiplier]
      push_cast
      cases b <;> simp
  rw [Gambler.gale, G.capital_single hone, WeightedGambler.galeValue, binary_mass_gale, ← hstart, h]
  simp only [List.length_map, Rat.cast_mul]
  ring

open Classical in
/-- A one-account machine has its unit-seed weighted realization on all words (DLLM, Section 3). -/
theorem exists_weighted_transport (G : Gambler) (hone : G.accounts = 1) :
    ∃ H : WeightedGambler binaryLaw (Fin G.states), H.RationalWagers ∧
      ∀ s w, G.gale s w =
        (G.seed (G.sole hone) : ℝ) * H.galeValue s H.start (w.map encodeBit) := by
  let p (q : Fin G.states) (a : Fin 2) : ℚ :=
    if decodeBit a then G.bet q (G.sole hone) else 1 - G.bet q (G.sole hone)
  have hp (q) (a) : 0 ≤ p q a := by
    unfold p
    split
    · exact (G.bet_mem q (G.sole hone)).1
    · exact sub_nonneg.mpr (G.bet_mem q (G.sole hone)).2
  let H : WeightedGambler binaryLaw (Fin G.states) :=
    { start := G.start
      step := fun q a => G.step q (decodeBit a)
      factor := fun q a => 2 * (p q a : ℝ)
      factor_nonneg := fun q a => mul_nonneg (by norm_num) (by exact_mod_cast hp q a)
      fair := by
        intro q
        simp_rw [binary_prob]
        simp only [Fin.sum_univ_two]
        have hf : decodeBit 0 = false := rfl
        have ht : decodeBit 1 = true := rfl
        simp only [p, hf, ht, Bool.false_eq_true, ite_false, ite_true, Rat.cast_sub, Rat.cast_one]
        ring }
  refine ⟨H, ?_, ?_⟩
  · intro q a
    refine ⟨p q a, ?_⟩
    change _ = binaryLaw.prob a * (2 * (p q a : ℝ))
    rw [binary_prob]
    ring
  · apply gale_transport G hone H (Equiv.refl _)
    · rfl
    · intro q b
      change _ = G.step q (decodeBit (encodeBit b))
      rw [decode_encode]
      rfl
    · intro q b
      change 2 * (p q (encodeBit b) : ℝ) = _
      cases b <;> simp [p, decode_encode]

open Classical in
/-- Rational wagers give a one-account unit-seed machine on all words (DLLM, Section 3). -/
theorem exists_account_transport {Q : Type} [Finite Q]
    (H : WeightedGambler binaryLaw Q) (hH : H.RationalWagers) :
    ∃ (G : Gambler) (hone : G.accounts = 1), G.seed (G.sole hone) = 1 ∧
      ∀ s w, G.gale s w = H.galeValue s H.start (w.map encodeBit) := by
  let := Fintype.ofFinite Q
  obtain ⟨β, hb, hsum, hfac⟩ := hH.exists_betting_distribution binary_support
  let e := Fintype.equivFin Q
  have htotal (q : Q) : β q 0 + β q 1 = 1 := by
    simpa only [Fin.sum_univ_two] using hsum q
  have hfalse (q : Q) : β q 0 = 1 - β q 1 := by linarith [htotal q]
  let G : Gambler :=
    { states := Fintype.card Q
      accounts := 1
      positive := Nat.zero_lt_succ 0
      start := e H.start
      step := fun q b => e (H.step (e.symm q) (encodeBit b))
      bet := fun q _ => β (e.symm q) 1
      bet_mem := fun q _ => ⟨hb _ _, by linarith [htotal (e.symm q), hb (e.symm q) 0]⟩
      seed := fun _ => 1
      seed_nonneg := fun _ => zero_le_one }
  have hone : G.accounts = 1 := rfl
  refine ⟨G, hone, rfl, fun s w => ?_⟩
  have he := gale_transport G hone H e.symm (by exact Equiv.symm_apply_apply e _)
    (fun q b => by exact Equiv.symm_apply_apply e _) (fun q b => by
      rw [hfac, binary_prob]
      change _ = 2 * (if b then (β (e.symm q) 1 : ℝ) else 1 - β (e.symm q) 1)
      cases b
      · change (β (e.symm q) 0 : ℝ) / (1 / 2) = 2 * (1 - β (e.symm q) 1)
        rw [hfalse, Rat.cast_sub, Rat.cast_one]
        ring
      · change (β (e.symm q) 1 : ℝ) / (1 / 2) = 2 * β (e.symm q) 1
        ring) s w
  simpa only [show G.seed (G.sole hone) = 1 from rfl, Rat.cast_one, one_mul] using he

open Classical in
/-- A fixed positive change of seed preserves ordinary success (DLLM, Sections 3–4). -/
theorem succeeds_mul_const {d : Word → ℝ} {S : Sequence} {c : ℝ} (hc : 0 < c) :
    Succeeds (fun w => c * d w) S ↔ Succeeds d S := by
  constructor
  · intro h M N
    obtain ⟨n, hn, hm⟩ := h (c * M) N
    exact ⟨n, hn, lt_of_mul_lt_mul_left hm hc.le⟩
  · intro h M N
    obtain ⟨n, hn, hm⟩ := h (M / c) N
    exact ⟨n, hn, by simpa only [mul_comm c] using (div_lt_iff₀ hc).mp hm⟩

open Classical in
/-- The total gale is the sum of the separately funded gales (DLLM, Section 4). -/
theorem gale_eq_sum_accounts (G : Gambler) (s : ℝ) (w : Word) :
    G.gale s w = ∑ j, (G.account j).gale s w := by
  simp only [Gambler.gale, Gambler.account_capital]
  rw [Gambler.capital, Rat.cast_sum, Finset.mul_sum]

open Classical in
/-- Ordinary success of several accounts on one stream yields a successful fixed account (DLLM,
  Section 4). -/
theorem exists_succeeding_account (G : Gambler) (s : ℝ) (S : Sequence)
    (h : Succeeds (G.gale s) S) : ∃ j, Succeeds ((G.account j).gale s) S := by
  by_contra hnone
  unfold Succeeds at hnone
  push Not at hnone
  choose M N hN using hnone
  obtain ⟨n, hn, hm⟩ := h (∑ j, M j) (∑ j, N j)
  rw [gale_eq_sum_accounts] at hm
  refine hm.not_ge (Finset.sum_le_sum (fun j _ => hN j n ?_))
  exact (Finset.single_le_sum (fun i _ => Nat.zero_le (N i)) (Finset.mem_univ j)).trans hn

open Classical in
/-- On single streams the two fair-coin exponent sets coincide (DLLM, Sections 3–4). -/
theorem uniform_exponents (S : Sequence) :
    exponents {S} = finiteStateSuccessExponents binaryLaw (encodeBit ∘ S) := by
  ext s
  constructor
  · rintro ⟨hs, G, hG⟩
    have h := hG S (Set.mem_singleton S)
    obtain ⟨j, hj⟩ := exists_succeeding_account G s S h
    let K := G.account j
    have hone : K.accounts = 1 := rfl
    obtain ⟨H, hrat, he⟩ := exists_weighted_transport K hone
    have hc : 0 < (K.seed (K.sole hone) : ℝ) := by
      have hnon : 0 ≤ (K.seed (K.sole hone) : ℝ) := by exact_mod_cast K.seed_nonneg _
      refine lt_of_le_of_ne hnon ?_
      intro hz
      obtain ⟨n, _, hh⟩ := hj 0 0
      change 0 < K.gale s (pref S n) at hh
      rw [he, ← hz, zero_mul] at hh
      exact lt_irrefl _ hh
    refine ⟨hs, Fin K.states, inferInstance, H, hrat, ?_⟩
    intro M N
    obtain ⟨n, hn, hh⟩ := hj ((K.seed (K.sole hone) : ℝ) * M) N
    change _ < K.gale s (pref S n) at hh
    rw [he, map_pref] at hh
    exact ⟨n, hn, lt_of_mul_lt_mul_left hh hc.le⟩
  · rintro ⟨hs, Q, hQ, H, hrat, hH⟩
    let : Fintype Q := hQ
    obtain ⟨G, _, _, he⟩ := exists_account_transport H hrat
    refine ⟨hs, G, ?_⟩
    intro T hT M N
    have ht : T = S := hT
    subst T
    obtain ⟨n, hn, hh⟩ := hH M N
    refine ⟨n, hn, ?_⟩
    rw [he, map_pref]
    exact hh

open Classical in
/-- The paper and repository binary finite-state dimensions agree (DLLM, Sections 3–4). -/
theorem uniformDimension_holds : uniformDimensionStatement := by
  intro S
  exact congrArg sInf (uniform_exponents S)


end

end Agafonov.FSD
