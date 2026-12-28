/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.PositiveWord.AnalyticInverseTube
public import LeanPool.Hilbert16.Proof.PositiveWord.InverseCharts
public import LeanPool.Hilbert16.Proof.PositiveWord.ExponentAppend
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Tactic.IntervalCases
public import LeanPool.Hilbert16.Proof.PositiveWord
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Topology.Order.Basic

import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Exact two-segment power flows and their source conjugates

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §1.1, lines 53–68,
and §3.3, lines 328–334. DAG node: `C05_ExactPowerFlows`.

The actual two-atom words are defined here; their evaluation is `PositiveWord.eval`.
There is no second scalar power-flow definition. The formula clause below agrees, after
unfolding, with `ChainVariation.powerFlow`, without importing that downstream module.
All domains require positive inputs and radicands, and all lists are in traversal order.
The finite-inventory clauses include every block prefix and its inverse on its moving image.
The exponent and every coefficient and conjugating word are fixed before the parameter varies.
-/

@[expose] public section

namespace Hilbert16.ExactPowerFlows

open PositiveWord

/-- The two source atoms `(p κ η, 1, p)` and `(0, 1, p⁻¹)`, where `p = m+1`.
Source: §3.3, line 330. Even at zero parameter this representation has length two.
The proof fields merely check positivity of these explicitly supplied real parameters. -/
noncomputable def word (m : ℕ) (κ η : ℝ) : PositiveWord :=
  let p : ℝ := (m : ℝ) + 1
  have hp : 0 < p := add_pos_of_nonneg_of_pos (Nat.cast_nonneg m) zero_lt_one
  [{ a := p * κ * η, c := 1, nu := p, c_pos := zero_lt_one, nu_pos := hp },
   { a := 0, c := 1, nu := p⁻¹, c_pos := zero_lt_one, nu_pos := inv_pos.mpr hp }]

/-- The positive domain of the source flow in §3.3, line 330.
The natural inner power is the same one used by `ChainVariation.radicand`. -/
def domain (m : ℕ) (κ η : ℝ) : Set ℝ :=
  {z | 0 < z ∧ 0 < z ^ (m + 1) + ((m : ℝ) + 1) * κ * η}

/-- Concatenate the two-atom flows for a fixed finite coefficient list in traversal order.
Source: iteration of the exact flow in §3.3, lines 330–355. -/
noncomputable def sequenceWord (m : ℕ) (c : List ℝ) (η : ℝ) : PositiveWord :=
  c.flatMap (fun κ ↦ word m κ η)

/-- The source conjugate word `W`, then `Ψ_{η,-δ}`, then the supplied inverse word `G`.
Source: §3.3, lines 330–334. No inverse identity or legality is built into this data. -/
noncomputable def conjugateWord (m : ℕ) (W G : PositiveWord) (δ η : ℝ) : PositiveWord :=
  W ++ word m (-δ) η ++ G

/-- The domain on which a conjugate can use inverse charts `U,V`.
Source: §3.3, lines 330–334, with the local-domain convention made explicit.
Both radicand positivity and membership of the flow output in the inverse chart are required. -/
def conjugateDomain (m : ℕ) (W : PositiveWord) (U V : Set ℝ) (δ η : ℝ) : Set ℝ :=
  {x | x ∈ U ∧ eval W x ∈ domain m (-δ) η ∧ eval (word m (-δ) η) (eval W x) ∈ V}

/-- Concatenate source conjugates, allowing a different fixed word pair at every step.
Source: the finite path built from the three frequencies in §3.3, lines 330–355. -/
noncomputable def conjugateSequence {ι : Type*} (m : ℕ) (W G : ι → PositiveWord)
    (c : List (ι × ℝ)) (η : ℝ) : PositiveWord :=
  c.flatMap (fun s ↦ conjugateWord m (W s.1) (G s.1) s.2 η)

/-- Reverse the traversal order and negate each increment, retaining the conjugating index.
Source: exact inverse of the source path, §3.3, lines 330–355.
This is a list operation, not a claim of global invertibility. -/
def reverseIncrements {ι : Type*} (c : List (ι × ℝ)) : List (ι × ℝ) :=
  c.reverse.map (fun s ↦ (s.1, -s.2))

/-- The source two-atom flow evaluates to its positive-root formula (§3.3, line 330). -/
theorem eval_word (m : ℕ) (κ η z : ℝ) : eval (word m κ η) z =
    Real.rpow (z ^ (m + 1) + ((m : ℝ) + 1) * κ * η) (((m : ℝ) + 1)⁻¹) := by
  have hpow : z ^ ((m : ℝ) + 1) = z ^ (m + 1) := by
    simpa only [Nat.cast_add, Nat.cast_one] using Real.rpow_natCast z (m + 1)
  simp [word, eval, PowerSegment.eval, hpow, add_comm]

/-- The represented flow has exponent product one, including at zero time (§3.3). -/
theorem word_exponentProduct (m : ℕ) (κ η : ℝ) : exponentProduct (word m κ η) = 1 := by
  have hp : 0 < (m : ℝ) + 1 := by positivity
  simp [word, exponentProduct, ne_of_gt hp]

/-- Strict positivity of the three prefixes is precisely the stated domain (§1.1, §3.3). -/
theorem word_legalOn (m : ℕ) (κ η : ℝ) (K : Set ℝ) :
    LegalOn (word m κ η) K ↔ K ⊆ domain m κ η := by
  have hpow (z : ℝ) : z ^ ((m : ℝ) + 1) = z ^ (m + 1) := by
    simpa only [Nat.cast_add, Nat.cast_one] using Real.rpow_natCast z (m + 1)
  constructor
  · intro h z hz
    constructor
    · simpa [prefixEval, eval] using h z hz 0 (by simp [word])
    · simpa [word, prefixEval, eval, PowerSegment.eval, hpow, add_comm]
        using h z hz 1 (by simp [word])
  · intro h z hz k hk
    have hz' := h hz
    change k ≤ 2 at hk
    interval_cases k
    · exact hz'.1
    · simpa [word, prefixEval, eval, PowerSegment.eval, hpow, add_comm] using hz'.2
    · simpa [word, prefixEval, eval, PowerSegment.eval, hpow, add_comm]
        using Real.rpow_pos_of_pos hz'.2 (((m : ℝ) + 1)⁻¹)

/-- Raising a legal flow output to its inner power recovers the radicand (§3.3). -/
theorem eval_word_pow (m : ℕ) (κ η z : ℝ) (hz : z ∈ domain m κ η) :
    eval (word m κ η) z ^ (m + 1) = z ^ (m + 1) + ((m : ℝ) + 1) * κ * η := by
  rw [eval_word]
  simpa only [Real.rpow_eq_pow, Nat.cast_add, Nat.cast_one] using
    Real.rpow_inv_natCast_pow (n := m + 1) hz.2.le (Nat.succ_ne_zero m)

/-- Negating the coefficient gives a legal inverse on the moving image (§3.3). -/
theorem word_inverse (m : ℕ) (κ η z : ℝ) (hz : z ∈ domain m κ η) :
    eval (word m κ η) z ∈ domain m (-κ) η ∧
      eval (word m (-κ) η) (eval (word m κ η) z) = z := by
  have hrad : eval (word m κ η) z ^ (m + 1) + ((m : ℝ) + 1) * (-κ) * η =
      z ^ (m + 1) := by rw [eval_word_pow m κ η z hz]; ring
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [eval_word]; exact Real.rpow_pos_of_pos hz.2 _
  · rw [hrad]; exact pow_pos hz.1 _
  · rw [eval_word, hrad]
    simpa only [Real.rpow_eq_pow, Nat.cast_add, Nat.cast_one] using
      Real.pow_rpow_inv_natCast (n := m + 1) hz.1.le (Nat.succ_ne_zero m)

/-- The inverse identities yield bijectivity between the two signed domains (§3.3). -/
theorem word_bijOn (m : ℕ) (κ η : ℝ) :
    Set.BijOn (eval (word m κ η)) (domain m κ η) (domain m (-κ) η) := by
  refine ⟨fun z hz ↦ (word_inverse m κ η z hz).1, ?_, ?_⟩
  · intro x hx y hy hxy
    calc x = eval (word m (-κ) η) (eval (word m κ η) x) :=
          (word_inverse m κ η x hx).2.symm
         _ = eval (word m (-κ) η) (eval (word m κ η) y) := congrArg _ hxy
         _ = y := (word_inverse m κ η y hy).2
  · intro y hy
    have h := word_inverse m (-κ) η y hy
    simp only [neg_neg] at h
    exact ⟨eval (word m (-κ) η) y, h.1, h.2⟩

/-- Addition of increments holds on the first and combined legal domains (§3.3). -/
theorem word_add (m : ℕ) (κ₁ κ₂ η z : ℝ)
    (h₁ : z ∈ domain m κ₁ η) (h₂ : z ∈ domain m (κ₁ + κ₂) η) :
    eval (word m κ₁ η) z ∈ domain m κ₂ η ∧
    eval (word m κ₂ η) (eval (word m κ₁ η) z) = eval (word m (κ₁ + κ₂) η) z := by
  have hrad : eval (word m κ₁ η) z ^ (m + 1) + ((m : ℝ) + 1) * κ₂ * η =
      z ^ (m + 1) + ((m : ℝ) + 1) * (κ₁ + κ₂) * η := by
    rw [eval_word_pow m κ₁ η z h₁]; ring
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [eval_word]; exact Real.rpow_pos_of_pos h₁.2 _
  · rw [hrad]; exact h₂.2
  · rw [eval_word, hrad, eval_word]

/-- The zero-parameter flow is the identity on positive inputs (§3.3). -/
theorem word_zero (m : ℕ) (κ z : ℝ) (hz : 0 < z) : eval (word m κ 0) z = z := by
  rw [eval_word, mul_zero, add_zero]
  simpa only [Real.rpow_eq_pow, Nat.cast_add, Nat.cast_one] using
    Real.pow_rpow_inv_natCast (n := m + 1) hz.le (Nat.succ_ne_zero m)

/-- Spatial differentiation of the positive root gives a strictly positive derivative (§3.3). -/
theorem word_spatial (m : ℕ) (κ η z : ℝ) (hz : z ∈ domain m κ η) :
    HasDerivAt (eval (word m κ η))
      (Real.rpow (z ^ (m + 1) + ((m : ℝ) + 1) * κ * η)
        (((m : ℝ) + 1)⁻¹ - 1) * z ^ m) z ∧
    0 < deriv (eval (word m κ η)) z := by
  have hp : (m : ℝ) + 1 ≠ 0 := by positivity
  have hi := ((hasDerivAt_id z).pow (m + 1)).add_const (((m : ℝ) + 1) * κ * η)
  have ho := (Real.hasDerivAt_rpow_const (p := ((m : ℝ) + 1)⁻¹)
    (Or.inl (ne_of_gt hz.2))).comp z hi
  have he : (((m : ℝ) + 1)⁻¹ *
      (z ^ (m + 1) + ((m : ℝ) + 1) * κ * η) ^ (((m : ℝ) + 1)⁻¹ - 1)) *
      (((m : ℝ) + 1) * z ^ m) =
      (z ^ (m + 1) + ((m : ℝ) + 1) * κ * η) ^ (((m : ℝ) + 1)⁻¹ - 1) * z ^ m := by
    field_simp
  have hd : HasDerivAt (eval (word m κ η))
      (Real.rpow (z ^ (m + 1) + ((m : ℝ) + 1) * κ * η)
        (((m : ℝ) + 1)⁻¹ - 1) * z ^ m) z := by
    convert ho using 1
    · ext x; simp [eval_word, Real.rpow_eq_pow]
    · simpa only [Real.rpow_eq_pow, Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel,
        mul_one, id_eq] using he.symm
  refine ⟨hd, ?_⟩
  rw [hd.deriv]
  exact mul_pos (Real.rpow_pos_of_pos hz.2 _) (pow_pos hz.1 m)

/-- Chain differentiation along a moving positive input, as in §3.3's first variation. -/
theorem word_moving_deriv (m : ℕ) (κ : ℝ) (y : ℝ → ℝ) (b : ℝ)
    (hy : 0 < y 0) (hd : HasDerivAt y b 0) :
    HasDerivAt (fun η ↦ eval (word m κ η) (y η))
      (b + κ * Real.rpow (y 0) (-(m : ℝ))) 0 := by
  let p : ℝ := (m : ℝ) + 1
  have hp : p ≠ 0 := by dsimp [p]; positivity
  have hz : y 0 ^ m ≠ 0 := ne_of_gt (pow_pos hy m)
  have hroot : (y 0 ^ (m + 1) : ℝ) ^ (p⁻¹ - 1) = (y 0 ^ m)⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hy.le]
    have he : ((m + 1 : ℕ) : ℝ) * (p⁻¹ - 1) = -(m : ℝ) := by
      push_cast
      dsimp [p] at *
      field_simp
      ring
    rw [he, Real.rpow_neg hy.le, Real.rpow_natCast]
  have hi := (hd.pow (m + 1)).add ((hasDerivAt_id (0 : ℝ)).const_mul (p * κ))
  have ho := (Real.hasDerivAt_rpow_const (p := p⁻¹)
    (Or.inl (ne_of_gt (pow_pos hy (m + 1))))).comp_of_eq (0 : ℝ) hi (by simp)
  convert ho using 1
  · ext η; simp [eval_word, Real.rpow_eq_pow, p]
  · simp only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel, mul_one,
      hroot, Real.rpow_eq_pow, Real.rpow_neg hy.le, Real.rpow_natCast]
    change b + κ * (y 0 ^ m)⁻¹ = p⁻¹ * (y 0 ^ m)⁻¹ * (p * y 0 ^ m * b + p * κ)
    field_simp

/-- The joint legal domain is open: its defining inequalities have polynomial left sides. -/
theorem word_domain_open (m : ℕ) (κ : ℝ) :
    IsOpen {q : ℝ × ℝ | q.2 ∈ domain m κ q.1} := by
  exact (isOpen_lt continuous_const continuous_snd).inter
    (isOpen_lt continuous_const
      ((continuous_snd.pow (m + 1)).add (continuous_const.mul continuous_fst)))

/-- On its positive radicand domain the explicit root is jointly analytic (§3.3). -/
theorem word_analytic (m : ℕ) (κ : ℝ) :
    AnalyticOnNhd ℝ (fun q : ℝ × ℝ ↦ eval (word m κ q.1) q.2)
      {q | q.2 ∈ domain m κ q.1} := by
  intro q hq
  have hr : AnalyticAt ℝ
      (fun q : ℝ × ℝ ↦ q.2 ^ (m + 1) + ((m : ℝ) + 1) * κ * q.1) q :=
    (analyticAt_snd.pow (m + 1)).add ((analyticAt_const).mul analyticAt_fst)
  have ha := (((analyticAt_log hq.2).comp_of_eq hr rfl).mul
    (analyticAt_const (v := ((m : ℝ) + 1)⁻¹))).rexp
  apply ha.congr
  have hpos : ∀ᶠ r in nhds q, 0 < r.2 ^ (m + 1) + ((m : ℝ) + 1) * κ * r.1 :=
    hr.continuousAt (isOpen_Ioi.mem_nhds hq.2)
  filter_upwards [hpos] with r hrpos
  simp [eval_word, Real.rpow_eq_pow, Real.rpow_def_of_pos hrpos]

/-- Exact raw flow laws and regularity from the two source atoms (§3.3, line 330). -/
theorem raw_power_flows (m : ℕ) :
    let p : ℝ := (m : ℝ) + 1
    let Ψ := fun κ η z ↦ eval (word m κ η) z
    (∀ κ η : ℝ,
      (word m κ η).length = 2 ∧ exponentProduct (word m κ η) = 1 ∧
      (∀ z : ℝ, Ψ κ η z = Real.rpow (z ^ (m + 1) + p * κ * η) p⁻¹) ∧
      (∀ K : Set ℝ, LegalOn (word m κ η) K ↔ K ⊆ domain m κ η) ∧
      Set.BijOn (Ψ κ η) (domain m κ η) (domain m (-κ) η) ∧
      (∀ z ∈ domain m κ η, Ψ (-κ) η (Ψ κ η z) = z) ∧
      (∀ z ∈ domain m κ η,
        HasDerivAt (Ψ κ η)
          (Real.rpow (z ^ (m + 1) + p * κ * η) (p⁻¹ - 1) * z ^ m) z ∧
        0 < deriv (Ψ κ η) z)) ∧
    (∀ κ : ℝ,
      IsOpen {q : ℝ × ℝ | q.2 ∈ domain m κ q.1} ∧
      AnalyticOnNhd ℝ (fun q : ℝ × ℝ ↦ Ψ κ q.1 q.2)
        {q | q.2 ∈ domain m κ q.1} ∧
      (∀ z : ℝ, 0 < z → Ψ κ 0 z = z ∧
        HasDerivAt (fun η ↦ Ψ κ η z) (κ * Real.rpow z (-(m : ℝ))) 0) ∧
      (∀ (y : ℝ → ℝ) (b : ℝ), 0 < y 0 → HasDerivAt y b 0 →
        HasDerivAt (fun η ↦ Ψ κ η (y η)) (b + κ * Real.rpow (y 0) (-(m : ℝ))) 0)) ∧
    (∀ κ₁ κ₂ η z : ℝ, z ∈ domain m κ₁ η → z ∈ domain m (κ₁ + κ₂) η →
      Ψ κ₁ η z ∈ domain m κ₂ η ∧ Ψ κ₂ η (Ψ κ₁ η z) = Ψ (κ₁ + κ₂) η z) := by
  dsimp only
  refine ⟨?_, ?_, word_add m⟩
  · intro κ η
    exact ⟨rfl, word_exponentProduct m κ η, eval_word m κ η,
      word_legalOn m κ η, word_bijOn m κ η,
      fun z hz ↦ (word_inverse m κ η z hz).2, word_spatial m κ η⟩
  · intro κ
    refine ⟨word_domain_open m κ, word_analytic m κ, ?_, word_moving_deriv m κ⟩
    intro z hz
    refine ⟨word_zero m κ z hz, ?_⟩
    simpa using word_moving_deriv m κ (fun _ ↦ z) 0 hz (hasDerivAt_const 0 z)

/-- A common legal tube for every listed flow prefix and its inverse.
Source: §3.3, lines 330–355. Apply PositiveWord.analytic_inverse_inventory_tube to the raw flow
atoms. Its open set contains the compact zero-time slice. The generalized
tube lemma gives a product neighborhood; a small interval around zero and the positive
part of the spatial neighborhood give the assertion. Pointwise legality implies legality
on the neighborhood and on each moving image. This includes empty inventories and compacts. -/
theorem sequence_tube (m : ℕ) (inventory : List (List ℝ)) (K : Set ℝ)
    (hK : IsCompact K) (hKpos : K ⊆ Set.Ioi 0) :
      ∃ ε : ℝ, 0 < ε ∧ ∃ O : Set ℝ, IsOpen O ∧ K ⊆ O ∧ O ⊆ Set.Ioi 0 ∧
        ∀ c ∈ inventory, ∀ j : ℕ, j ≤ c.length →
          let f := fun η ↦ sequenceWord m (c.take j) η
          let g := fun η ↦ sequenceWord m ((c.take j).reverse.map (fun κ ↦ -κ)) η
          AnalyticOnNhd ℝ (fun q : ℝ × ℝ ↦ eval (f q.1) q.2)
            (Set.Ioo (-ε) ε ×ˢ O) ∧
          ∀ η : ℝ, |η| < ε →
            LegalOn (f η) O ∧ LegalOn (g η) (eval (f η) '' O) ∧
            ∀ x ∈ O, eval (g η) (eval (f η) x) = x := by
  apply analytic_inverse_inventory_tube (word m) Neg.neg (Set.Ioi 0) (fun _ hx ↦ hx)
    ?_ ?_ inventory K hK hKpos
  · intro κ
    refine ⟨{q | q.2 ∈ domain m κ q.1}, word_domain_open m κ, ?_, ?_⟩
    · intro z hz
      exact ⟨hz, by simpa using pow_pos hz (m + 1)⟩
    · intro q hq
      have hi := word_inverse m κ q.1 q.2 hq
      refine ⟨word_analytic m κ q hq, ?_, ?_, hi.2⟩
      · exact (word_legalOn m κ q.1 {q.2}).2 (by simpa using hq)
      · exact (word_legalOn m (-κ) q.1 {eval (word m κ q.1) q.2}).2 (by simpa using hi.1)
  · intro κ z hz
    exact word_zero m κ z hz

/-- Analytic inverse charts for the supplied words and their exact conjugate flows.
Source: literature/source/Hilbert16_PowerLowerBound_Proof.tex, §1.1 lines 53–78,
§3.2 lines 311–318, and §3.3 lines 330–334. Node C05_ConjugateFlows.

Proof: Apply PositiveWord.inverse_word_charts to the supplied words. This uses
inverse_exponent_product on (a,b) to extend the inverse identity to the maximal legal
domain D of W++G. The word legal-domain theorem makes D an open interval, and prefix
legality makes W analytic there and G analytic on W(D). The open legal neighborhood
theorem gives positive derivative. Continuity makes W(D) an interval; strict increase
and the intermediate value theorem on small closed subintervals make W(D) open.
Thus U=D and V=W(D) are positive open analytic inverse charts containing the given
closed interval. The same extension theorem supplies reciprocal exponent products.

Append the two exact flow atoms between W and G. Length is |W|+|G|+2; exponent product
is one by reciprocal products. On conjugateDomain, the W prefix, raw flow and G suffix
are legal by their respective domain conditions. The raw inverse returns to W(x), and
W(G(y))=y holds for every intermediate y in V, proving inverse legality and the exact
inverse identity. Apply this twice for bijectivity. For composition, cancel W∘G on V;
the raw addition law proves the combined radicand positive, and the second output in V
proves the combined conjugate domain condition. This yields the stated local group law.

Joint openness follows by intersecting U, the raw open domain pulled back by W, and
the open preimage of V under the analytic raw output. Analytic composition gives F.
At zero the raw flow is identity. Differentiate G(W(x))=x on U to get
G'(W(x))*W'(x)=1, with W'(x)>0. Composing the raw parameter derivative with G therefore
gives -delta*W(x)^(-m)/W'(x), exactly the source sign. All conclusions use the supplied
short word G rather than replacing its representation. -/
theorem conjugate_flows (m : ℕ) (_hm : 1 ≤ m) :
    (∀ (W G : PositiveWord) (a b : ℝ), 0 < a → a < b →
      LegalOn W (Set.Icc a b) → LegalOn G (eval W '' Set.Icc a b) →
      (∀ x ∈ Set.Icc a b, eval G (eval W x) = x) →
      ∃ U V : Set ℝ,
        IsOpen U ∧ Set.OrdConnected U ∧ Set.Icc a b ⊆ U ∧ U ⊆ Set.Ioi 0 ∧
        IsOpen V ∧ Set.OrdConnected V ∧ V ⊆ Set.Ioi 0 ∧ eval W '' U = V ∧
        LegalOn W U ∧ LegalOn G V ∧
        AnalyticOnNhd ℝ (eval W) U ∧ AnalyticOnNhd ℝ (eval G) V ∧
        Set.BijOn (eval W) U V ∧ Set.BijOn (eval G) V U ∧
        (∀ x ∈ U, eval G (eval W x) = x ∧ 0 < deriv (eval W) x) ∧
        (∀ y ∈ V, eval W (eval G y) = y) ∧
        exponentProduct G * exponentProduct W = 1 ∧
        let F := fun δ η x ↦ eval (conjugateWord m W G δ η) x
        let D := fun δ η ↦ conjugateDomain m W U V δ η
        (∀ δ η : ℝ,
          (conjugateWord m W G δ η).length = W.length + G.length + 2 ∧
          exponentProduct (conjugateWord m W G δ η) = 1 ∧
          (∀ n : ℕ, W.length ≤ n → G.length ≤ n →
            (conjugateWord m W G δ η).length ≤ 2 * n + 2) ∧
          LegalOn (conjugateWord m W G δ η) (D δ η) ∧
          Set.BijOn (F δ η) (D δ η) (D (-δ) η) ∧
          (∀ x ∈ D δ η, F δ η x ∈ D (-δ) η ∧ F (-δ) η (F δ η x) = x)) ∧
        (∀ δ : ℝ,
          IsOpen {q : ℝ × ℝ | q.2 ∈ D δ q.1} ∧
          AnalyticOnNhd ℝ (fun q : ℝ × ℝ ↦ F δ q.1 q.2) {q | q.2 ∈ D δ q.1} ∧
          (∀ x ∈ U, x ∈ D δ 0 ∧ F δ 0 x = x ∧
            HasDerivAt (fun η ↦ F δ η x)
              (-δ * Real.rpow (eval W x) (-(m : ℝ)) / deriv (eval W) x) 0)) ∧
        (∀ δ₁ δ₂ η x : ℝ, x ∈ D δ₁ η → F δ₁ η x ∈ D δ₂ η →
          x ∈ D (δ₁ + δ₂) η ∧ F δ₂ η (F δ₁ η x) = F (δ₁ + δ₂) η x)) := by
  intro W G a b ha hab hW hG hInv
  obtain ⟨U, V, hU, hUord, hIU, hUp, hV, hVord, hVp, hWV, hWU, hGV,
    hWa, hGa, hBW, hBG, hleft, hright, hprod⟩ :=
    inverse_word_charts W G a b ha hab hW hG hInv
  let Ψ := fun κ η x ↦ eval (word m κ η) x
  let F := fun δ η x ↦ eval (conjugateWord m W G δ η) x
  let D := fun δ η ↦ conjugateDomain m W U V δ η
  have heval (δ η x : ℝ) : F δ η x = G.eval (Ψ (-δ) η (W.eval x)) := by
    simp only [F, Ψ, conjugateWord, eval_append]
  have hcancel (δ η x : ℝ) (hx : x ∈ D δ η) :
      W.eval (F δ η x) = Ψ (-δ) η (W.eval x) := by
    rw [heval]
    exact hright _ hx.2.2
  have hinverse (δ η x : ℝ) (hx : x ∈ D δ η) :
      F δ η x ∈ D (-δ) η ∧ F (-δ) η (F δ η x) = x := by
    have hi := word_inverse m (-δ) η (W.eval x) hx.2.1
    simp only [neg_neg] at hi
    change Ψ (-δ) η (W.eval x) ∈ domain m δ η ∧
      Ψ δ η (Ψ (-δ) η (W.eval x)) = W.eval x at hi
    constructor
    · change F δ η x ∈ U ∧ W.eval (F δ η x) ∈ domain m (-(-δ)) η ∧
        Ψ (-(-δ)) η (W.eval (F δ η x)) ∈ V
      simp only [neg_neg]
      refine ⟨?_, ?_, ?_⟩
      · rw [heval]; exact hBG.mapsTo hx.2.2
      · rw [hcancel δ η x hx]; exact hi.1
      · rw [hcancel δ η x hx, hi.2]; exact hBW.mapsTo hx.1
    · rw [heval, hcancel δ η x hx, neg_neg, hi.2]
      exact (hleft x hx.1).1
  have hlegal (δ η : ℝ) : LegalOn (conjugateWord m W G δ η) (D δ η) := by
    have hflow : LegalOn (word m (-δ) η) (W.eval '' D δ η) := by
      apply (word_legalOn m (-δ) η _).mpr
      rintro y ⟨x, hx, rfl⟩
      exact hx.2.1
    apply ((hWU.mono (fun _ (hx : _ ∈ D δ η) ↦ hx.1)).append hflow).append
    apply hGV.mono
    rintro y ⟨x, hx, rfl⟩
    rw [eval_append]
    exact hx.2.2
  have hzero (δ x : ℝ) (hx : x ∈ U) :
      x ∈ D δ 0 ∧ F δ 0 x = x := by
    have hwpos := hVp (hBW.mapsTo hx)
    have he : Ψ (-δ) 0 (W.eval x) = W.eval x := word_zero m (-δ) (W.eval x) hwpos
    refine ⟨⟨hx, ⟨hwpos, by simpa using pow_pos hwpos (m + 1)⟩, ?_⟩, ?_⟩
    · change Ψ (-δ) 0 (W.eval x) ∈ V
      rw [he]; exact hBW.mapsTo hx
    · rw [heval, he]; exact (hleft x hx).1
  refine ⟨U, V, hU, hUord, hIU, hUp, hV, hVord, hVp, hWV, hWU, hGV,
    hWa, hGa, hBW, hBG, hleft, hright, hprod, ?_, ?_, ?_⟩
  · intro δ η
    refine ⟨?_, ?_, ?_, hlegal δ η, ?_, hinverse δ η⟩
    · simp [conjugateWord, word, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
    · simp only [conjugateWord, exponentProduct_append, word_exponentProduct, mul_one]
      simpa only [mul_comm] using hprod
    · intro n hnW hnG
      simp only [conjugateWord, List.length_append, word, List.length_cons, List.length_nil]
      omega
    · change Set.BijOn (F δ η) (D δ η) (D (-δ) η)
      refine ⟨fun x hx ↦ (hinverse δ η x hx).1, ?_, ?_⟩
      · intro x hx y hy he
        calc x = F (-δ) η (F δ η x) := (hinverse δ η x hx).2.symm
             _ = F (-δ) η (F δ η y) := congrArg _ he
             _ = y := (hinverse δ η y hy).2
      · intro y hy
        have hi := hinverse (-δ) η y hy
        simp only [neg_neg] at hi
        exact ⟨F (-δ) η y, hi.1, hi.2⟩
  · intro δ
    let S : Set (ℝ × ℝ) := {q | q.2 ∈ U}
    let T : ℝ × ℝ → ℝ × ℝ := fun q ↦ (q.1, W.eval q.2)
    let O : Set (ℝ × ℝ) := S ∩ T ⁻¹' {q | q.2 ∈ domain m (-δ) q.1}
    let E : ℝ × ℝ → ℝ := fun q ↦ Ψ (-δ) q.1 (W.eval q.2)
    have hTa : AnalyticOnNhd ℝ T S := fun q hq ↦
      analyticAt_fst.prod ((hWa q.2 hq).comp_of_eq analyticAt_snd rfl)
    have hOo : IsOpen O := hTa.continuousOn.isOpen_inter_preimage
      (hU.preimage continuous_snd) (word_domain_open m (-δ))
    have hEa : AnalyticOnNhd ℝ E O := fun q hq ↦
      (word_analytic m (-δ) (T q) hq.2).comp_of_eq (hTa q hq.1) rfl
    have hDset : {q : ℝ × ℝ | q.2 ∈ D δ q.1} = O ∩ E ⁻¹' V := by
      ext q
      simp only [D, conjugateDomain, O, S, T, E, Ψ, Set.mem_ofPred_eq,
        Set.mem_inter_iff, Set.mem_preimage, and_assoc]
    refine ⟨?_, ?_, ?_⟩
    · rw [hDset]
      exact hEa.continuousOn.isOpen_inter_preimage hOo hV
    · intro q hq
      have hq' : q ∈ O ∩ E ⁻¹' V := hDset ▸ hq
      have he := (hGa (E q) hq'.2).comp_of_eq (hEa q hq'.1) rfl
      convert he using 1
      ext r
      exact heval δ r.1 r.2
    · intro x hx
      refine ⟨(hzero δ x hx).1, (hzero δ x hx).2, ?_⟩
      have hw := (hWa x hx).differentiableAt.hasDerivAt
      have hg := (hGa (W.eval x) (hBW.mapsTo hx)).differentiableAt.hasDerivAt
      have hc := hg.comp x hw
      have hc' : HasDerivAt (id : ℝ → ℝ)
          (deriv G.eval (W.eval x) * deriv W.eval x) x := by
        apply hc.congr_of_eventuallyEq
        filter_upwards [hU.mem_nhds hx] with t ht
        exact (hleft t ht).1.symm
      have hder := hc'.unique (hasDerivAt_id x)
      have hparam : HasDerivAt (fun η ↦ Ψ (-δ) η (W.eval x))
          (-δ * Real.rpow (W.eval x) (-(m : ℝ))) 0 := by
        simpa only [zero_add] using word_moving_deriv m (-δ) (fun _ ↦ W.eval x) 0
          (hVp (hBW.mapsTo hx)) (hasDerivAt_const 0 (W.eval x))
      have he := hg.comp_of_eq 0 hparam (word_zero m (-δ) (W.eval x) (hVp (hBW.mapsTo hx))).symm
      convert he using 1
      · ext η; exact heval δ η x
      · have hwne : deriv W.eval x ≠ 0 := ne_of_gt (hleft x hx).2
        simp only [Real.rpow_eq_pow]
        apply (div_eq_iff hwne).mpr
        calc
          -δ * W.eval x ^ (-(m : ℝ)) =
              (deriv G.eval (W.eval x) * deriv W.eval x) *
                (-δ * W.eval x ^ (-(m : ℝ))) := by rw [hder, one_mul]
          _ = _ := by ring
  · intro δ₁ δ₂ η x hx hy
    change x ∈ D (δ₁ + δ₂) η ∧ F δ₂ η (F δ₁ η x) = F (δ₁ + δ₂) η x
    have hyraw : Ψ (-δ₁) η (W.eval x) ∈ domain m (-δ₂) η := by
      rw [← hcancel δ₁ η x hx]
      exact hy.2.1
    have hr : W.eval x ∈ domain m (-δ₁ + -δ₂) η := by
      refine ⟨hx.2.1.1, ?_⟩
      have he := eval_word_pow m (-δ₁) η (W.eval x) hx.2.1
      have hh := hyraw.2
      dsimp only [Ψ] at hh
      rw [he] at hh
      nlinarith
    have hadd := (word_add m (-δ₁) (-δ₂) η (W.eval x) hx.2.1 hr).2
    have hneg : -δ₁ + -δ₂ = -(δ₁ + δ₂) := by ring
    rw [hneg] at hr hadd
    change Ψ (-δ₂) η (Ψ (-δ₁) η (W.eval x)) = Ψ (-(δ₁ + δ₂)) η (W.eval x) at hadd
    have hyV : Ψ (-δ₂) η (Ψ (-δ₁) η (W.eval x)) ∈ V := by
      rw [← hcancel δ₁ η x hx]
      exact hy.2.2
    refine ⟨⟨hx.1, hr, ?_⟩, ?_⟩
    · change Ψ (-(δ₁ + δ₂)) η (W.eval x) ∈ V
      rwa [hadd] at hyV
    · rw [heval, hcancel δ₁ η x hx, hadd, heval]

/-- The fixed conjugate charts give one legal tube for every finite prefix and inverse.
Source: §3.3, lines 330–355. Use conjugate_flows for each supplied word pair. Each
conjugate has an open analytic domain containing the compact interval at zero time,
and the opposite increment is a legal exact inverse on its moving image. Apply
analytic_inverse_inventory_tube to these atoms, with reversal (i,delta) ↦ (i,-delta).
This retains the source order and requires no preservation of the fixed input interval. -/
theorem conjugate_tube (m : ℕ) (hm : 1 ≤ m) :
    (∀ (t : ℕ) (W G : Fin t → PositiveWord) (a b : ℝ), 0 < a → a < b →
      (∀ i : Fin t, LegalOn (W i) (Set.Icc a b) ∧
        LegalOn (G i) (eval (W i) '' Set.Icc a b) ∧
        ∀ x ∈ Set.Icc a b, eval (G i) (eval (W i) x) = x) →
      ∀ inventory : List (List (Fin t × ℝ)),
        ∃ ε : ℝ, 0 < ε ∧ ∃ O : Set ℝ,
          IsOpen O ∧ Set.Icc a b ⊆ O ∧ O ⊆ Set.Ioi 0 ∧
          ∀ c ∈ inventory, ∀ j : ℕ, j ≤ c.length →
            let f := fun η ↦ conjugateSequence m W G (c.take j) η
            let g := fun η ↦ conjugateSequence m W G (reverseIncrements (c.take j)) η
            AnalyticOnNhd ℝ (fun q : ℝ × ℝ ↦ eval (f q.1) q.2)
              (Set.Ioo (-ε) ε ×ˢ O) ∧
            ∀ η : ℝ, |η| < ε →
              LegalOn (f η) O ∧ LegalOn (g η) (eval (f η) '' O) ∧
              ∀ x ∈ O, eval (g η) (eval (f η) x) = x) := by
  intro t W G a b ha hab hWG inventory
  choose U V hcharts using fun i ↦
    conjugate_flows m hm (W i) (G i) a b ha hab (hWG i).1 (hWG i).2.1 (hWG i).2.2
  let A : (Fin t × ℝ) → ℝ → PositiveWord :=
    fun s η ↦ conjugateWord m (W s.1) (G s.1) s.2 η
  let rev : (Fin t × ℝ) → (Fin t × ℝ) := fun s ↦ (s.1, -s.2)
  have hIpos : Set.Icc a b ⊆ Set.Ioi (0 : ℝ) := fun x hx ↦ lt_of_lt_of_le ha hx.1
  have hatom (s : Fin t × ℝ) : ∃ S : Set (ℝ × ℝ), IsOpen S ∧
      (∀ z ∈ Set.Icc a b, (0, z) ∈ S) ∧
      ∀ q ∈ S,
        AnalyticAt ℝ (fun r : ℝ × ℝ ↦ eval (A s r.1) r.2) q ∧
        LegalOn (A s q.1) {q.2} ∧
        LegalOn (A (rev s) q.1) {eval (A s q.1) q.2} ∧
        eval (A (rev s) q.1) (eval (A s q.1) q.2) = q.2 := by
    rcases hcharts s.1 with
      ⟨_, _, hIU, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hflows, hreg, _⟩
    refine ⟨{q | q.2 ∈ conjugateDomain m (W s.1) (U s.1) (V s.1) s.2 q.1},
      (hreg s.2).1, ?_, ?_⟩
    · intro z hz
      exact ((hreg s.2).2.2 z (hIU hz)).1
    · intro q hq
      have hinv := (hflows s.2 q.1).2.2.2.2.2 q.2 hq
      refine ⟨(hreg s.2).2.1 q hq, ?_, ?_, hinv.2⟩
      · intro x hx k hk
        have hx' : x = q.2 := hx
        subst x
        exact (hflows s.2 q.1).2.2.2.1 q.2 hq k hk
      · intro y hy k hk
        have hy' : y = eval (A s q.1) q.2 := hy
        subst y
        exact (hflows (-s.2) q.1).2.2.2.1 _ hinv.1 k hk
  have hzero (s : Fin t × ℝ) (z : ℝ) (hz : z ∈ Set.Icc a b) : eval (A s 0) z = z := by
    rcases hcharts s.1 with
      ⟨_, _, hIU, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hreg, _⟩
    exact ((hreg s.2).2.2 z (hIU hz)).2.1
  simpa only [A, rev, conjugateSequence, reverseIncrements] using
    analytic_inverse_inventory_tube A rev (Set.Icc a b) hIpos hatom hzero inventory
      (Set.Icc a b) isCompact_Icc (fun _ hx ↦ hx)

/-- Exact flow, inverse, group law, first variation, and finite common legal neighborhoods.

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §1.1, lines 53–68,
§3.2, lines 311–318, and §3.3, lines 328–334. Node `C05_ExactPowerFlows`.

Natural-language proof (the eleven steps recorded in the node):

1. Put `p=m+1>0`. The two atoms have positive coefficients and exponents, length two,
   and exponent product `p*p⁻¹=1`. Their evaluation is the displayed root expression,
   using `Real.rpow_natCast`. The three prefixes are `z`, `z^p+pκη`, and its positive
   `p`th root. Thus legality on any set is exactly inclusion in `domain`.
2. At a legal point put `R=z^p+pκη` and `y=R^(1/p)`. Positive-base power cancellation
   gives `y^p=R`, so the inverse radicand is `y^p-pκη=z^p>0`. Negating κ returns z.
   Repeating with -κ gives the other inverse identity and bijectivity onto the stated
   moving domain. At η=0 the same cancellation gives identity.
3. For two coefficients the first positive radicand gives `Ψ₁(z)^p=z^p+pκ₁η`.
   The second radicand is consequently `z^p+p(κ₁+κ₂)η`. Its assumed positivity
   verifies composition and proves the coefficient-addition identity.
4. For a moving input y with y(0)>0 and derivative b, positivity persists near zero.
   The inner derivative is `p*y(0)^(p-1)*b+pκ`; multiply by
   `(1/p)*(y(0)^p)^(1/p-1)`. The positive-base product and sum power laws simplify
   this to `b+κ*y(0)^(-m)`. Constant y gives the parameter derivative.
5. Spatial differentiation yields `R^(1/p-1)*z^(p-1)>0`. The legal domain is open.
   Each real power on a positive base is `exp(ν*log x)`, hence jointly analytic
   after composition with the affine parameter. This also follows by the generic
   `C09_UniformLegalTube` singleton specialization.
6. For a finite inventory, include each prefix and its forward-then-reverse word.
   At η=0 each complete flow is identity and its intermediate power is positive.
   Apply `C09_UniformLegalTube` to the compact K and this finite inventory. It gives
   one open positive O and parameter radius. Positivity in the reverse suffix is
   exactly inverse legality on the moving prefix image. Step 2 proves inversion
   inductively. Analyticity follows from the same generic lemma. Empty inventories,
   empty prefixes and empty K satisfy the same assertion.
7. Given W,G inverse on the nondegenerate positive interval I, their concatenation
   is legal on I. The generic tube lemma extends legality to a neighborhood.
   `C09_InverseExponentProduct` extends G∘W=id from (a,b) to this neighborhood
   and proves the reciprocal exponent products. Choose a positive open interval
   U around I in that neighborhood. Each atom has positive derivative
   `c*ν*x^(ν-1)`, so B=eval W has positive derivative there. Its explicit local
   atom inverses `((y-a)/c)^(1/ν)` show that B is open. Strict monotonicity shows
   V=B(U) is an interval. On V, G is its inverse; both words are analytic on
   their legal domains. This gives the asserted analytic inverse charts without
   replacing the supplied short inverse word by a longer representation.
8. Insert the two flow atoms between W and G. Length is |W|+|G|+2, and exponent
   product is one by step 7. Negating δ gives the same length and product.
   The displayed inequality follows whenever the input lengths are at most n.
9. The conjugate domain explicitly checks that the raw flow is legal and its
   output belongs to V. Cancel B∘G only there. The inverse raw flow returns to
   B(x)∈V, so the inverse conjugate is legal and returns x. The two intermediate
   domain assumptions in the group law verify both raw radicands; step 3 then
   gives coefficient addition. At zero the conjugate is identity on U. The
   domain is open and composition of the analytic factors is jointly analytic.
10. Differentiate G(B(x))=x on U: G′(B(x))*B′(x)=1 and B′(x)>0. Apply step 4
    with coefficient -δ and the chain rule to obtain `-δ*B(x)^(-m)/B′(x)`.
11. For finitely many word pairs and finitely many lists of increments, apply
    step 7 to each pair and keep these charts fixed. At η=0 each conjugate
    returns to its input, with all W, flow and G prefixes positive on I.
    Apply the generic tube lemma to all prefixes and their round trips. Shrink
    inside the finitely many charts and require every flow output to remain
    in its inverse chart. These are finitely many open conditions satisfied on
    the compact zero-parameter tube. A finite subcover supplies a common radius.
    Step 9 proves all reverse-prefix identities on the actual moving images.
    The same positive-base analytic formulas give the joint analyticity clause.

No hypothesis asserts reciprocal inverse exponents, analytic regularity or a common
legal radius: these are conclusions. No flow is asserted to preserve a fixed compact tube.
-/
theorem exact_power_flows (m : ℕ) (hm : 1 ≤ m) :
    let p : ℝ := (m : ℝ) + 1
    let Ψ := fun κ η z ↦ eval (word m κ η) z
    (∀ κ η : ℝ,
      (word m κ η).length = 2 ∧ exponentProduct (word m κ η) = 1 ∧
      (∀ z : ℝ, Ψ κ η z = Real.rpow (z ^ (m + 1) + p * κ * η) p⁻¹) ∧
      (∀ K : Set ℝ, LegalOn (word m κ η) K ↔ K ⊆ domain m κ η) ∧
      Set.BijOn (Ψ κ η) (domain m κ η) (domain m (-κ) η) ∧
      (∀ z ∈ domain m κ η, Ψ (-κ) η (Ψ κ η z) = z) ∧
      (∀ z ∈ domain m κ η,
        HasDerivAt (Ψ κ η)
          (Real.rpow (z ^ (m + 1) + p * κ * η) (p⁻¹ - 1) * z ^ m) z ∧
        0 < deriv (Ψ κ η) z)) ∧
    (∀ κ : ℝ,
      IsOpen {q : ℝ × ℝ | q.2 ∈ domain m κ q.1} ∧
      AnalyticOnNhd ℝ (fun q : ℝ × ℝ ↦ Ψ κ q.1 q.2)
        {q | q.2 ∈ domain m κ q.1} ∧
      (∀ z : ℝ, 0 < z → Ψ κ 0 z = z ∧
        HasDerivAt (fun η ↦ Ψ κ η z) (κ * Real.rpow z (-(m : ℝ))) 0) ∧
      (∀ (y : ℝ → ℝ) (b : ℝ), 0 < y 0 → HasDerivAt y b 0 →
        HasDerivAt (fun η ↦ Ψ κ η (y η)) (b + κ * Real.rpow (y 0) (-(m : ℝ))) 0)) ∧
    (∀ κ₁ κ₂ η z : ℝ, z ∈ domain m κ₁ η → z ∈ domain m (κ₁ + κ₂) η →
      Ψ κ₁ η z ∈ domain m κ₂ η ∧ Ψ κ₂ η (Ψ κ₁ η z) = Ψ (κ₁ + κ₂) η z) ∧
    (∀ (inventory : List (List ℝ)) (K : Set ℝ), IsCompact K → K ⊆ Set.Ioi 0 →
      ∃ ε : ℝ, 0 < ε ∧ ∃ O : Set ℝ, IsOpen O ∧ K ⊆ O ∧ O ⊆ Set.Ioi 0 ∧
        ∀ c ∈ inventory, ∀ j : ℕ, j ≤ c.length →
          let f := fun η ↦ sequenceWord m (c.take j) η
          let g := fun η ↦ sequenceWord m ((c.take j).reverse.map (fun κ ↦ -κ)) η
          AnalyticOnNhd ℝ (fun q : ℝ × ℝ ↦ eval (f q.1) q.2)
            (Set.Ioo (-ε) ε ×ˢ O) ∧
          ∀ η : ℝ, |η| < ε →
            LegalOn (f η) O ∧ LegalOn (g η) (eval (f η) '' O) ∧
            ∀ x ∈ O, eval (g η) (eval (f η) x) = x) ∧
    (∀ (W G : PositiveWord) (a b : ℝ), 0 < a → a < b →
      LegalOn W (Set.Icc a b) → LegalOn G (eval W '' Set.Icc a b) →
      (∀ x ∈ Set.Icc a b, eval G (eval W x) = x) →
      ∃ U V : Set ℝ,
        IsOpen U ∧ Set.OrdConnected U ∧ Set.Icc a b ⊆ U ∧ U ⊆ Set.Ioi 0 ∧
        IsOpen V ∧ Set.OrdConnected V ∧ V ⊆ Set.Ioi 0 ∧ eval W '' U = V ∧
        LegalOn W U ∧ LegalOn G V ∧
        AnalyticOnNhd ℝ (eval W) U ∧ AnalyticOnNhd ℝ (eval G) V ∧
        Set.BijOn (eval W) U V ∧ Set.BijOn (eval G) V U ∧
        (∀ x ∈ U, eval G (eval W x) = x ∧ 0 < deriv (eval W) x) ∧
        (∀ y ∈ V, eval W (eval G y) = y) ∧
        exponentProduct G * exponentProduct W = 1 ∧
        let F := fun δ η x ↦ eval (conjugateWord m W G δ η) x
        let D := fun δ η ↦ conjugateDomain m W U V δ η
        (∀ δ η : ℝ,
          (conjugateWord m W G δ η).length = W.length + G.length + 2 ∧
          exponentProduct (conjugateWord m W G δ η) = 1 ∧
          (∀ n : ℕ, W.length ≤ n → G.length ≤ n →
            (conjugateWord m W G δ η).length ≤ 2 * n + 2) ∧
          LegalOn (conjugateWord m W G δ η) (D δ η) ∧
          Set.BijOn (F δ η) (D δ η) (D (-δ) η) ∧
          (∀ x ∈ D δ η, F δ η x ∈ D (-δ) η ∧ F (-δ) η (F δ η x) = x)) ∧
        (∀ δ : ℝ,
          IsOpen {q : ℝ × ℝ | q.2 ∈ D δ q.1} ∧
          AnalyticOnNhd ℝ (fun q : ℝ × ℝ ↦ F δ q.1 q.2) {q | q.2 ∈ D δ q.1} ∧
          (∀ x ∈ U, x ∈ D δ 0 ∧ F δ 0 x = x ∧
            HasDerivAt (fun η ↦ F δ η x)
              (-δ * Real.rpow (eval W x) (-(m : ℝ)) / deriv (eval W) x) 0)) ∧
        (∀ δ₁ δ₂ η x : ℝ, x ∈ D δ₁ η → F δ₁ η x ∈ D δ₂ η →
          x ∈ D (δ₁ + δ₂) η ∧ F δ₂ η (F δ₁ η x) = F (δ₁ + δ₂) η x)) ∧
    (∀ (t : ℕ) (W G : Fin t → PositiveWord) (a b : ℝ), 0 < a → a < b →
      (∀ i : Fin t, LegalOn (W i) (Set.Icc a b) ∧
        LegalOn (G i) (eval (W i) '' Set.Icc a b) ∧
        ∀ x ∈ Set.Icc a b, eval (G i) (eval (W i) x) = x) →
      ∀ inventory : List (List (Fin t × ℝ)),
        ∃ ε : ℝ, 0 < ε ∧ ∃ O : Set ℝ,
          IsOpen O ∧ Set.Icc a b ⊆ O ∧ O ⊆ Set.Ioi 0 ∧
          ∀ c ∈ inventory, ∀ j : ℕ, j ≤ c.length →
            let f := fun η ↦ conjugateSequence m W G (c.take j) η
            let g := fun η ↦ conjugateSequence m W G (reverseIncrements (c.take j)) η
            AnalyticOnNhd ℝ (fun q : ℝ × ℝ ↦ eval (f q.1) q.2)
              (Set.Ioo (-ε) ε ×ˢ O) ∧
            ∀ η : ℝ, |η| < ε →
              LegalOn (f η) O ∧ LegalOn (g η) (eval (f η) '' O) ∧
              ∀ x ∈ O, eval (g η) (eval (f η) x) = x) := by
  obtain ⟨hraw, hreg, hadd⟩ := raw_power_flows m
  exact ⟨hraw, hreg, hadd, sequence_tube m, conjugate_flows m hm, conjugate_tube m hm⟩

end Hilbert16.ExactPowerFlows
