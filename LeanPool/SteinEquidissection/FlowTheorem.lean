/-
Copyright (c) 2026 Eonwoo Yoo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eonwoo Yoo
-/

/- Modified for Lean Pool. The port updates the imports and module layout for Lean 4.36. -/

module

public import LeanPool.SteinEquidissection.FlowGeneral
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.DedekindDomain.AdicValuation.Valuation
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.Valuation.ValuationSubring

/-!
# The cancellation theorem for flows on trivalent graphs

This file specialises the cancellation theorem of `SteinEquidissection.FlowGeneral` to trivalent
graphs and states it in terms of valuations: Theorem 3 of Krachun's paper, for an arbitrary
discrete valuation ring whose residue field has characteristic `2`
(`flow_cancellation_dvr_proved`), and in the literal form for a number field and a prime above
`2` (`flow_cancellation_numberField_proved`).
-/

@[expose] public section

namespace SteinEquidissection

variable {K : Type*}

section CardThree

variable [CommRing K] {ι : Type*}

theorem sum_three {M : Type*} [AddCommMonoid M] [DecidableEq ι] {a b c : ι} (hab : a ≠ b)
    (hac : a ≠ c) (hbc : b ≠ c) (F : ι → M) :
    ∑ d ∈ ({a, b, c} : Finset ι), F d = F a + F b + F c := by
  rw [Finset.sum_insert (by simp [hab, hac]), Finset.sum_pair hbc, add_assoc]

/-- Three vectors with sum zero: the third one in coordinates. -/
theorem card_three_aux [DecidableEq ι] {D : Finset ι} (hD : D.card = 3) (x : ι → K × K)
    (hsum : ∑ d ∈ D, x d = 0) :
    ∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ D = {a, b, c} ∧ (x c).1 = -((x a).1 + (x b).1) ∧
      (x c).2 = -((x a).2 + (x b).2) := by
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.1 hD
  rw [sum_three hab hac hbc] at hsum
  have hc : x c = -(x a + x b) := eq_neg_of_add_eq_zero_right hsum
  refine ⟨a, b, c, hab, hac, hbc, rfl, ?_, ?_⟩
  · rw [hc]; simp
  · rw [hc]; simp

/-- At a vertex with exactly three darts whose labels sum to zero, the area form of any two
labels is `0` or `± ω(x p, x q)`, where `p ≠ q` are any two of the darts. -/
theorem areaForm_of_card_three {D : Finset ι} (hD : D.card = 3) (x : ι → K × K)
    (hsum : ∑ d ∈ D, x d = 0) {p q : ι} (hp : p ∈ D) (hq : q ∈ D) (hpq : p ≠ q) :
    ∀ d ∈ D, ∀ d' ∈ D, areaForm (x d) (x d') = 0 ∨
      areaForm (x d) (x d') = areaForm (x p) (x q) ∨
      areaForm (x d) (x d') = -areaForm (x p) (x q) := by
  classical
  obtain ⟨a, b, c, hab, hac, hbc, rfl, hc1, hc2⟩ := card_three_aux hD x hsum
  have key : ∀ d ∈ ({a, b, c} : Finset ι), ∀ d' ∈ ({a, b, c} : Finset ι),
      areaForm (x d) (x d') = 0 ∨ areaForm (x d) (x d') = areaForm (x a) (x b) ∨
        areaForm (x d) (x d') = -areaForm (x a) (x b) := by
    intro d hd d' hd'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd hd'
    rcases hd with rfl | rfl | rfl <;> rcases hd' with rfl | rfl | rfl <;>
      first
        | exact Or.inr (Or.inl rfl)
        | (left; simp only [areaForm, hc1, hc2]; ring1)
        | (right; left; simp only [areaForm, hc1, hc2]; ring1)
        | (right; right; simp only [areaForm, hc1, hc2]; ring1)
  have hpq' : areaForm (x a) (x b) = areaForm (x p) (x q) ∨
      areaForm (x a) (x b) = -areaForm (x p) (x q) := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq
    rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl <;>
      first
        | exact absurd rfl hpq
        | exact Or.inl rfl
        | (left; simp only [areaForm, hc1, hc2]; ring1)
        | (right; simp only [areaForm, hc1, hc2]; ring1)
  intro d hd d' hd'
  rcases key d hd d' hd' with h0 | h1 | h1
  · exact Or.inl h0
  · rcases hpq' with h2 | h2
    · exact Or.inr (Or.inl (h1.trans h2))
    · exact Or.inr (Or.inr (h1.trans h2))
  · rcases hpq' with h2 | h2
    · exact Or.inr (Or.inr (by rw [h1, h2]))
    · exact Or.inr (Or.inl (by rw [h1, h2, neg_neg]))

/-- At a vertex with exactly three darts whose labels sum to zero, the ranked sum of the area
forms is `± ω(x p, x q)`, where `p ≠ q` are any two of the darts. -/
theorem rankedSum_of_card_three {D : Finset ι} (hD : D.card = 3) (x : ι → K × K)
    (hsum : ∑ d ∈ D, x d = 0) (r : ι → ℕ) (hr : Function.Injective r) {p q : ι} (hp : p ∈ D)
    (hq : q ∈ D) (hpq : p ≠ q) :
    (∑ d ∈ D, ∑ d' ∈ D, if r d < r d' then areaForm (x d) (x d') else 0) = areaForm (x p) (x q) ∨
      (∑ d ∈ D, ∑ d' ∈ D, if r d < r d' then areaForm (x d) (x d') else 0) =
        -areaForm (x p) (x q) := by
  classical
  obtain ⟨a, b, c, hab, hac, hbc, rfl, hc1, hc2⟩ := card_three_aux hD x hsum
  have key : (∑ d ∈ ({a, b, c} : Finset ι), ∑ d' ∈ ({a, b, c} : Finset ι),
        if r d < r d' then areaForm (x d) (x d') else 0) = areaForm (x a) (x b) ∨
      (∑ d ∈ ({a, b, c} : Finset ι), ∑ d' ∈ ({a, b, c} : Finset ι),
        if r d < r d' then areaForm (x d) (x d') else 0) = -areaForm (x a) (x b) := by
    simp only [sum_three hab hac hbc]
    rcases lt_or_gt_of_ne (hr.ne hab) with h1 | h1 <;>
      rcases lt_or_gt_of_ne (hr.ne hac) with h2 | h2 <;>
      rcases lt_or_gt_of_ne (hr.ne hbc) with h3 | h3 <;>
      first
        | (exfalso; omega)
        | (simp only [h1, h2, h3, lt_asymm h1, lt_asymm h2, lt_asymm h3, lt_self_iff_false,
             ite_true, ite_false]
           first
            | (left; simp only [areaForm, hc1, hc2]; ring1)
            | (right; simp only [areaForm, hc1, hc2]; ring1))
  have hpq' : areaForm (x a) (x b) = areaForm (x p) (x q) ∨
      areaForm (x a) (x b) = -areaForm (x p) (x q) := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq
    rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl <;>
      first
        | exact absurd rfl hpq
        | exact Or.inl rfl
        | (left; simp only [areaForm, hc1, hc2]; ring1)
        | (right; simp only [areaForm, hc1, hc2]; ring1)
  rcases key with h1 | h1
  · rcases hpq' with h2 | h2
    · exact Or.inl (h1.trans h2)
    · exact Or.inr (h1.trans h2)
  · rcases hpq' with h2 | h2
    · exact Or.inr (by rw [h1, h2])
    · exact Or.inl (by rw [h1, h2, neg_neg])

end CardThree

section Trivalent

variable [Field K] {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀] {val : Valuation K Γ₀} {π : K}
variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]

open scoped Classical in
/-- **Theorem 3 for an abstract discrete valuation.** Let `val` be a discrete valuation on `K`
with uniformiser `π` and `val 2 < 1`, let `f` be a `K²`-valued flow on a finite loopless trivalent
multigraph, and let `A` be a choice of vertex areas. If `v₀` is a vertex of minimal weight with
`A v₀ ≠ 0`, then the sum of `A v` over the vertices of minimal weight has valuation strictly
smaller than `val (A v₀)`, that is, strictly larger additive valuation. -/
theorem flow_cancellation_of_isDiscreteAt (h : IsDiscreteAt val π) (h2 : val 2 < 1)
    {src dst : E → V} (hΓ : IsTrivalent src dst) {f : E × Bool → K × K} (hf : IsFlow src dst f)
    {A : V → K} (hA : IsVertexArea src dst f A) (v₀ : V) (hv₀ : A v₀ ≠ 0)
    (hmin : ∀ v, val (A v) ≤ val (A v₀)) :
    val (∑ v with val (A v) = val (A v₀), A v) < val (A v₀) := by
  obtain ⟨m, hm⟩ := h.discrete _ hv₀
  have h2' : (2 : K) ∈ lvl val π 1 := h.mem_lvl_one_of_lt_one h2
  let r : E × Bool → ℕ := fun d => (Fintype.equivFin (E × Bool) d : ℕ)
  have hr : Function.Injective r := fun d d' hdd' =>
    (Fintype.equivFin (E × Bool)).injective (Fin.ext hdd')
  have hvert : ∀ v,
      (∀ d ∈ dartsAt src dst v, ∀ d' ∈ dartsAt src dst v, areaForm (f d) (f d') = 0 ∨
        areaForm (f d) (f d') = A v ∨ areaForm (f d) (f d') = -A v) ∧
      (ordArea src dst r f v = A v ∨ ordArea src dst r f v = -A v) := by
    intro v
    obtain ⟨d₁, hd₁, d₂, hd₂, hne, hAv⟩ := hA v
    rw [hAv]
    exact ⟨areaForm_of_card_three (hΓ.2 v) f (hf.2 v) hd₁ hd₂ hne,
      rankedSum_of_card_three (hΓ.2 v) f (hf.2 v) r hr hd₁ hd₂ hne⟩
  have hAmem : ∀ v, A v ∈ lvl val π m := fun v => by
    rw [mem_lvl, ← hm]; exact hmin v
  have hyp : ∀ v, ∀ d ∈ dartsAt src dst v, ∀ d' ∈ dartsAt src dst v,
      areaForm (f d) (f d') ∈ lvl val π m := by
    intro v d hd d' hd'
    rcases (hvert v).1 d hd d' hd' with h0 | h1 | h1
    · rw [h0]; exact (lvl val π m).zero_mem
    · rw [h1]; exact hAmem v
    · rw [h1]; exact (lvl val π m).neg_mem (hAmem v)
  have key := sum_ordArea_mem_lvl h h2' r hr m f hf hyp
  have hset : ∀ v, AttainsLvl val π src dst f m v ↔ val (A v) = val (A v₀) := by
    intro v
    constructor
    · rintro ⟨d, hd, d', hd', hdd'⟩
      have hAv : A v ∉ lvl val π (m + 1) := by
        rcases (hvert v).1 d hd d' hd' with h0 | h1 | h1
        · rw [h0] at hdd'; exact absurd (lvl val π (m + 1)).zero_mem hdd'
        · rwa [h1] at hdd'
        · rw [h1] at hdd'; exact fun hc => hdd' ((lvl val π (m + 1)).neg_mem hc)
      refine le_antisymm (hmin v) ?_
      by_contra hlt
      rw [not_le, hm] at hlt
      exact hAv (h.mem_lvl_succ_of_lt hlt)
    · intro hv
      obtain ⟨d₁, hd₁, d₂, hd₂, -, hAv⟩ := hA v
      refine ⟨d₁, hd₁, d₂, hd₂, ?_⟩
      rw [← hAv, mem_lvl, hv, hm, zpow_le_zpow_iff_right_of_lt_one₀ h.val_pos h.lt_one]
      omega
  have hdiff : ∀ v, ordArea src dst r f v - A v ∈ lvl val π (m + 1) := by
    intro v
    rcases (hvert v).2 with h1 | h1
    · rw [h1, sub_self]; exact (lvl val π (m + 1)).zero_mem
    · rw [h1]
      have e : -A v - A v = 2 * (-A v) := by ring
      rw [e]
      exact h.mul_mem_lvl' h2' ((lvl val π m).neg_mem (hAmem v)) (by omega)
  have hsum : ∑ v with val (A v) = val (A v₀), A v ∈ lvl val π (m + 1) := by
    have e : ∑ v with val (A v) = val (A v₀), A v =
        ∑ v with AttainsLvl val π src dst f m v, ordArea src dst r f v -
          ∑ v with AttainsLvl val π src dst f m v, (ordArea src dst r f v - A v) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr (Finset.filter_congr fun v _ => (hset v).symm) fun v _ => by ring
    rw [e]
    exact (lvl val π (m + 1)).sub_mem key ((lvl val π (m + 1)).sum_mem fun v _ => hdiff v)
  refine lt_of_le_of_lt (mem_lvl.1 hsum) ?_
  rw [hm, zpow_lt_zpow_iff_right_of_lt_one₀ h.val_pos h.lt_one]
  omega

end Trivalent

section DVR

variable [Field K]

/-- The valuation of a discrete valuation subring is discrete, with uniformiser any irreducible
element. -/
theorem exists_isDiscreteAt_valuationSubring (O : ValuationSubring K)
    [IsDiscreteValuationRing O] : ∃ π : K, IsDiscreteAt O.valuation π := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  have hval : ∀ y : O, y ≠ 0 → ∃ n : ℕ, O.valuation (y : K) = O.valuation (ϖ : K) ^ n := by
    intro y hy
    obtain ⟨n, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hy hϖ
    refine ⟨n, ?_⟩
    have hu1 : O.valuation ((u : O) : K) = 1 := (O.valuation_eq_one_iff (u : O)).1 u.isUnit
    rw [hu]
    push_cast
    rw [map_mul, map_pow, hu1, one_mul]
  refine ⟨(ϖ : K), ?_, ?_, ?_⟩
  · refine (O.valuation_lt_one_iff ϖ).1 ?_
    rw [IsLocalRing.mem_maximalIdeal]
    exact hϖ.not_isUnit
  · intro h0
    exact hϖ.ne_zero (Subtype.ext h0)
  · intro x hx
    rcases O.mem_or_inv_mem x with hxO | hxO
    · obtain ⟨n, hn⟩ := hval ⟨x, hxO⟩ (fun h0 => hx (congrArg Subtype.val h0))
      exact ⟨n, by rw [zpow_natCast]; exact hn⟩
    · obtain ⟨n, hn⟩ := hval ⟨x⁻¹, hxO⟩
        (fun h0 => inv_ne_zero hx (congrArg Subtype.val h0))
      refine ⟨-n, ?_⟩
      have h1 : O.valuation x = (O.valuation x⁻¹)⁻¹ := by rw [map_inv₀, inv_inv]
      rw [h1]
      change (O.valuation x⁻¹)⁻¹ = _
      rw [zpow_neg, zpow_natCast]
      exact congrArg _ hn

theorem valuation_two_lt_one (O : ValuationSubring K)
    [CharP (IsLocalRing.ResidueField O) 2] : O.valuation 2 < 1 := by
  have h1 : IsLocalRing.residue O (2 : O) = 0 := by
    have := CharP.cast_eq_zero (IsLocalRing.ResidueField O) 2
    rw [map_ofNat]
    exact_mod_cast this
  have h2 := (O.valuation_lt_one_iff (2 : O)).1 ((IsLocalRing.residue_eq_zero_iff _).1 h1)
  exact_mod_cast h2

open scoped Classical in
/-- **Theorem 3 of the paper for a discrete valuation ring** (the general form indicated in the
remark of Section 3). Let `O` be a discrete valuation subring of a field `K` whose residue field
has characteristic `2`, let `f` be a `K²`-valued flow on a finite loopless trivalent multigraph,
and let `A` be a choice of vertex areas. If `v₀` is a vertex of minimal weight with `A v₀ ≠ 0`,
then the sum of `A v` over the vertices of minimal weight has strictly larger (additive)
valuation than `A v₀`. -/
theorem flow_cancellation_dvr_proved (O : ValuationSubring K) [IsDiscreteValuationRing O]
    [CharP (IsLocalRing.ResidueField O) 2] {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    {src dst : E → V} (hΓ : IsTrivalent src dst) {f : E × Bool → K × K} (hf : IsFlow src dst f)
    {A : V → K} (hA : IsVertexArea src dst f A) (v₀ : V) (hv₀ : A v₀ ≠ 0)
    (hmin : ∀ v, O.valuation (A v) ≤ O.valuation (A v₀)) :
    O.valuation (∑ v with O.valuation (A v) = O.valuation (A v₀), A v) <
      O.valuation (A v₀) := by
  obtain ⟨π, hπ⟩ := exists_isDiscreteAt_valuationSubring O
  exact flow_cancellation_of_isDiscreteAt hπ (valuation_two_lt_one O) hΓ hf hA v₀ hv₀ hmin

end DVR

section NumberField

open IsDedekindDomain

/-- The adic valuation at a height-one prime of a Dedekind domain is discrete. -/
theorem exists_isDiscreteAt_adic {R : Type*} [CommRing R] [IsDedekindDomain R] {K : Type*}
    [Field K] [Algebra R K] [IsFractionRing R K] (p : HeightOneSpectrum R) :
    ∃ π : K, IsDiscreteAt (p.valuation K) π := by
  obtain ⟨π, hπ⟩ := p.valuation_exists_uniformizer K
  refine ⟨π, ?_, ?_, ?_⟩
  · rw [hπ, WithZero.exp_lt_one_iff]
    norm_num
  · intro h0
    rw [h0, map_zero] at hπ
    exact WithZero.exp_ne_zero hπ.symm
  · intro x hx
    have hx' : p.valuation K x ≠ 0 := (Valuation.ne_zero_iff _).2 hx
    refine ⟨-WithZero.log (p.valuation K x), ?_⟩
    rw [hπ, ← WithZero.exp_zsmul]
    simp [WithZero.exp_log hx']

open scoped Classical in
/-- **Theorem 3 of the paper.** Let `K` be a number field, `p` a prime of its ring of integers
dividing `2`, `f` a `K²`-valued flow on a finite loopless trivalent multigraph, and `A` a choice
of vertex areas. If `v₀` is a vertex of minimal weight with `A v₀ ≠ 0`, then the sum of `A v`
over the vertices of minimal weight has strictly larger `p`-adic (additive) valuation than
`A v₀`. -/
theorem flow_cancellation_numberField_proved {K : Type*} [Field K] [NumberField K]
    (p : HeightOneSpectrum (NumberField.RingOfIntegers K))
    (hp : (2 : NumberField.RingOfIntegers K) ∈ p.asIdeal) {V E : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] {src dst : E → V} (hΓ : IsTrivalent src dst) {f : E × Bool → K × K}
    (hf : IsFlow src dst f) {A : V → K} (hA : IsVertexArea src dst f A) (v₀ : V)
    (hv₀ : A v₀ ≠ 0) (hmin : ∀ v, p.valuation K (A v) ≤ p.valuation K (A v₀)) :
    p.valuation K (∑ v with p.valuation K (A v) = p.valuation K (A v₀), A v) <
      p.valuation K (A v₀) := by
  obtain ⟨π, hπ⟩ := exists_isDiscreteAt_adic (K := K) p
  have h2 : p.valuation K 2 < 1 := by
    have := (p.valuation_lt_one_iff_mem (K := K) 2).2 hp
    exact_mod_cast this
  exact flow_cancellation_of_isDiscreteAt hπ h2 hΓ hf hA v₀ hv₀ hmin

end NumberField

end SteinEquidissection
