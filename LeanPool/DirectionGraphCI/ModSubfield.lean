/-
Copyright (c) 2026 Linh V. H. Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Linh V. H. Le
-/

module

public import Mathlib.FieldTheory.Finite.GaloisField

/-! # Subfield cardinalities and linearity over the prime subfield -/

@[expose] public section

namespace MPY2612Sec1

section SubfieldHelpers

/-- For any finite field `F` with characteristic `p = ringChar F`, its cardinality is
`p ^ Module.finrank (ZMod p) F`. -/
theorem natCard_eq_ringChar_pow_finrank (F : Type*) [Field F] [Finite F]
    [Algebra (ZMod (ringChar F)) F] :
    Nat.card F = ringChar F ^ Module.finrank (ZMod (ringChar F)) F := by
  have hp : Fact (ringChar F).Prime := ⟨CharP.char_is_prime F (ringChar F)⟩
  rw [Module.natCard_eq_pow_finrank (K := ZMod (ringChar F)) (V := F), Nat.card_zmod]

/-- Every finite subfield `K` of a field `F` has cardinality at least `2`. -/
theorem two_le_natCard_subfield {F : Type*} [Field F] [Finite F] (K : Subfield F) :
    2 ≤ Nat.card K := by
  let _ := Fintype.ofFinite K
  rw [Nat.card_eq_fintype_card]
  exact Fintype.one_lt_card

/-- Every element `x` of a finite subfield `K ≤ F` satisfies `x ^ Nat.card K = x`. -/
theorem pow_natCard_subfield_eq_self {F : Type*} [Field F] [Finite F] (K : Subfield F)
    {x : F} (hx : x ∈ K) : x ^ Nat.card K = x := by
  let _ := Fintype.ofFinite K
  have hcard : Nat.card K = Fintype.card K := Nat.card_eq_fintype_card
  rw [hcard]
  have hmem : (⟨x, hx⟩ : K) ^ Fintype.card K = (⟨x, hx⟩ : K) :=
    FiniteField.pow_card (⟨x, hx⟩ : K)
  exact congrArg Subtype.val hmem

/-- Every nonzero element `x` of a finite subfield `K ≤ F` satisfies
`x ^ (Nat.card K - 1) = 1`. -/
theorem pow_natCard_subfield_sub_one_eq_one {F : Type*} [Field F] [Finite F] (K : Subfield F)
    {x : F} (hx : x ∈ K) (hx0 : x ≠ 0) : x ^ (Nat.card K - 1) = 1 := by
  have h2 : 2 ≤ Nat.card K := two_le_natCard_subfield K
  have hpow : x ^ (Nat.card K - 1) * x = 1 * x := by
    rw [one_mul, ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ Nat.card K)]
    exact pow_natCard_subfield_eq_self K hx
  exact mul_right_cancel₀ hx0 hpow

/-- In any field `F`, `{x : F | x ^ s = x}` has at most `s` elements for every `s ≥ 2`. -/
theorem card_filter_pow_eq_self_le {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {s : ℕ} (hs : 2 ≤ s) :
    (Finset.univ.filter (fun x : F => x ^ s = x)).card ≤ s := by
  let P : Polynomial F := Polynomial.X ^ s - Polynomial.X
  have hP_ne : P ≠ 0 := by
    intro h0
    have hc : P.coeff s = 0 := by rw [h0, Polynomial.coeff_zero]
    rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow_self,
      Polynomial.coeff_X_of_ne_one (by omega : s ≠ 1), sub_zero] at hc
    exact one_ne_zero hc
  have hdeg : P.natDegree ≤ s := by
    calc P.natDegree ≤ max (Polynomial.X ^ s : Polynomial F).natDegree Polynomial.X.natDegree :=
          Polynomial.natDegree_sub_le _ _
      _ ≤ s := by
          rw [Polynomial.natDegree_X_pow, Polynomial.natDegree_X]
          omega
  have hsub : Finset.univ.filter (fun x : F => x ^ s = x) ⊆ P.roots.toFinset := by
    intro x hx
    rw [Finset.mem_filter] at hx
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne, Polynomial.IsRoot.def]
    simp [P, hx.2]
  calc (Finset.univ.filter (fun x : F => x ^ s = x)).card
      ≤ P.roots.toFinset.card := Finset.card_le_card hsub
    _ ≤ P.roots.card := Multiset.toFinset_card_le _
    _ ≤ P.natDegree := Polynomial.card_roots' P
    _ ≤ s := hdeg

/-- Sharp characterization of any subfield `K` of a finite field `F` by its cardinality:
`x ∈ K ↔ x ^ Nat.card K = x`. -/
theorem mem_subfield_iff_pow_natCard_eq_self {F : Type*} [Field F] [Finite F] (K : Subfield F)
    (x : F) : x ∈ K ↔ x ^ Nat.card K = x := by
  classical
  let _ := Fintype.ofFinite F
  constructor
  · exact pow_natCard_subfield_eq_self K
  · intro hx
    let S₁ : Finset F := Finset.univ.filter (fun y : F => y ∈ K)
    let S₂ : Finset F := Finset.univ.filter (fun y : F => y ^ Nat.card K = y)
    have hsub : S₁ ⊆ S₂ := by
      intro y hy
      rw [Finset.mem_filter] at hy ⊢
      exact ⟨hy.1, pow_natCard_subfield_eq_self K hy.2⟩
    have hcard₁ : S₁.card = Nat.card K := by
      rw [Nat.card_eq_fintype_card]
      refine (Fintype.card_of_subtype S₁ (fun y => ?_)).symm
      simp [S₁]
    have hcard₂ : S₂.card ≤ Nat.card K :=
      card_filter_pow_eq_self_le (two_le_natCard_subfield K)
    have heq : S₁ = S₂ := Finset.eq_of_subset_of_card_le hsub (hcard₁ ▸ hcard₂)
    have hxS₂ : x ∈ S₂ := Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩
    rw [← heq, Finset.mem_filter] at hxS₂
    exact hxS₂.2

/-- Two subfields of a finite field with the same cardinality are equal. -/
theorem subfield_eq_of_natCard_eq {F : Type*} [Field F] [Finite F] {K₁ K₂ : Subfield F}
    (h : Nat.card K₁ = Nat.card K₂) : K₁ = K₂ := by
  ext x
  rw [mem_subfield_iff_pow_natCard_eq_self, mem_subfield_iff_pow_natCard_eq_self, h]

/-- The subfield `{x : F | x ^ (ringChar F ^ e) = x}` of a finite field `F`. -/
def subfieldOfPow (F : Type*) [Field F] [Finite F] (e : ℕ) : Subfield F where
  carrier := {x : F | x ^ (ringChar F ^ e) = x}
  mul_mem' {a b} ha hb := by
    change (a * b) ^ (ringChar F ^ e) = a * b
    rw [mul_pow, ha, hb]
  one_mem' := one_pow _
  add_mem' {a b} ha hb := by
    have hp : Fact (ringChar F).Prime := ⟨CharP.char_is_prime F (ringChar F)⟩
    change (a + b) ^ (ringChar F ^ e) = a + b
    rw [add_pow_char_pow, ha, hb]
  zero_mem' := by
    have hp : (ringChar F).Prime := CharP.char_is_prime F (ringChar F)
    exact zero_pow (pow_ne_zero e hp.ne_zero)
  neg_mem' {a} ha := by
    have hp : Fact (ringChar F).Prime := ⟨CharP.char_is_prime F (ringChar F)⟩
    have h0 : (-a + a) ^ (ringChar F ^ e) = 0 := by
      rw [neg_add_cancel]
      exact zero_pow (pow_ne_zero e hp.out.ne_zero)
    rw [add_pow_char_pow, ha] at h0
    exact eq_neg_of_add_eq_zero_left h0
  inv_mem' {a} ha := by
    change a⁻¹ ^ (ringChar F ^ e) = a⁻¹
    rw [inv_pow, ha]

@[simp]
theorem mem_subfieldOfPow {F : Type*} [Field F] [Finite F] {e : ℕ} {x : F} :
    x ∈ subfieldOfPow F e ↔ x ^ (ringChar F ^ e) = x :=
  Iff.rfl

/-- When `1 ≤ e` and `e` divides the prime-field degree `h` (`Nat.card F = p ^ h`),
`subfieldOfPow F e` has cardinality `ringChar F ^ e`. -/
theorem natCard_subfieldOfPow {F : Type*} [Field F] [Finite F] {e h : ℕ}
    (he : 1 ≤ e) (hq : Nat.card F = ringChar F ^ h) (hdvd : e ∣ h) :
    Nat.card (subfieldOfPow F e) = ringChar F ^ e := by
  classical
  let _ := Fintype.ofFinite F
  have hp : (ringChar F).Prime := CharP.char_is_prime F (ringChar F)
  set s := ringChar F ^ e
  have hs2 : 2 ≤ s :=
    calc 2 ≤ ringChar F ^ 1 := by rw [pow_one]; exact hp.two_le
      _ ≤ ringChar F ^ e := Nat.pow_le_pow_right hp.pos he
  have hcardF : Fintype.card F = ringChar F ^ h := by
    rwa [Nat.card_eq_fintype_card] at hq
  have hh_pos : 1 ≤ h := by
    by_contra hh0
    have hh0' : h = 0 := by omega
    rw [hh0', pow_zero] at hcardF
    exact absurd hcardF (ne_of_gt Fintype.one_lt_card)
  obtain ⟨k, rfl⟩ := hdvd
  have hk_pos : 1 ≤ k := by
    by_contra hk0
    have hk0' : k = 0 := by omega
    rw [hk0', mul_zero] at hh_pos
    omega
  have hq_eq : Fintype.card F = s ^ k := by
    rw [hcardF, pow_mul]
  have hs_dvd : (s - 1) ∣ (Fintype.card F - 1) := by
    rw [hq_eq]
    simpa using Nat.sub_dvd_pow_sub_pow s 1 k
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Fˣ)
  have hord_g : orderOf g = Fintype.card F - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, Fintype.card_units]
  set m := (Fintype.card F - 1) / (s - 1)
  have hm_mul : m * (s - 1) = Fintype.card F - 1 := Nat.div_mul_cancel hs_dvd
  have hm_pos : 0 < m := by
    have hpos : 0 < Fintype.card F - 1 := by
      have := Fintype.one_lt_card (α := F)
      omega
    exact Nat.pos_of_ne_zero (fun hm0 => by rw [hm0, zero_mul] at hm_mul; omega)
  set g₀ : Fˣ := g ^ m
  have hg₀_pow : g₀ ^ (s - 1) = 1 := by
    rw [← pow_mul, hm_mul, ← hord_g, pow_orderOf_eq_one]
  let S_sub : Finset F := Finset.univ.filter (fun x : F => x ∈ subfieldOfPow F e)
  have hcard_eq : Nat.card (subfieldOfPow F e) = S_sub.card := by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_of_subtype S_sub (fun x => by simp [S_sub])
  rw [hcard_eq]
  have hle : S_sub.card ≤ s := card_filter_pow_eq_self_le hs2
  let imgUnits : Finset F := (Finset.range (s - 1)).image (fun i => ((g₀ ^ i : Fˣ) : F))
  have hinj : Set.InjOn (fun i : ℕ => ((g₀ ^ i : Fˣ) : F)) (Finset.range (s - 1)) := by
    intro i hi j hj hij
    rw [Finset.mem_coe, Finset.mem_range] at hi hj
    have hij_u : g₀ ^ i = g₀ ^ j := Units.ext hij
    have hord_g₀ : orderOf g₀ = s - 1 := by
      rw [orderOf_pow' g hm_pos.ne', hord_g,
        Nat.gcd_eq_right (⟨s - 1, hm_mul.symm⟩ : m ∣ Fintype.card F - 1), ← hm_mul]
      exact Nat.mul_div_cancel_left (s - 1) hm_pos
    exact (pow_injOn_Iio_orderOf.eq_iff (hord_g₀.symm ▸ hi) (hord_g₀.symm ▸ hj)).mp hij_u
  have hcard_img : imgUnits.card = s - 1 := by
    rw [Finset.card_image_of_injOn hinj, Finset.card_range]
  have h0_not_mem : (0 : F) ∉ imgUnits := by
    simp only [imgUnits, Finset.mem_image, Finset.mem_range, not_exists, not_and]
    intro i _
    exact Units.ne_zero _
  have hins_sub : insert (0 : F) imgUnits ⊆ S_sub := by
    intro x hx
    rw [Finset.mem_insert] at hx
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ x, ?_⟩
    rcases hx with rfl | hx_img
    · exact (subfieldOfPow F e).zero_mem
    · rw [Finset.mem_image] at hx_img
      obtain ⟨i, _, rfl⟩ := hx_img
      rw [mem_subfieldOfPow]
      have hu1 : (g₀ ^ i) ^ (s - 1) = 1 := by
        rw [← pow_mul, mul_comm, pow_mul, hg₀_pow, one_pow]
      have hval1 : (((g₀ ^ i : Fˣ) : F)) ^ (s - 1) = 1 := by
        rw [← Units.val_pow_eq_pow_val, hu1, Units.val_one]
      calc (((g₀ ^ i : Fˣ) : F)) ^ s
          = (((g₀ ^ i : Fˣ) : F)) ^ (s - 1) * ((g₀ ^ i : Fˣ) : F) := by
              rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ s)]
        _ = ((g₀ ^ i : Fˣ) : F) := by rw [hval1, one_mul]
  have hge : s ≤ S_sub.card := by
    calc s = (s - 1) + 1 := by omega
      _ = (insert (0 : F) imgUnits).card := by
          rw [Finset.card_insert_of_notMem h0_not_mem, hcard_img]
      _ ≤ S_sub.card := Finset.card_le_card hins_sub
  exact le_antisymm hle hge

/-- Every subring of a finite field is automatically a subfield. -/
def subfieldOfSubring {F : Type*} [Field F] [Finite F] (R : Subring F) : Subfield F where
  toSubring := R
  inv_mem' {x} hx := by
    by_cases hx0 : x = 0
    · rw [hx0, inv_zero]; exact R.zero_mem
    · have hinj : Function.Injective (fun y : R => (⟨x, hx⟩ : R) * y) := by
        intro y₁ y₂ heq
        apply Subtype.ext
        exact mul_left_cancel₀ hx0 (congrArg Subtype.val heq)
      obtain ⟨y, hy⟩ := Finite.surjective_of_injective hinj 1
      have hmul : x * y.val = 1 := congrArg Subtype.val hy
      have hinv : x⁻¹ = y.val := inv_eq_of_mul_eq_one_right hmul
      rw [hinv]
      exact y.property

@[simp]
theorem mem_subfieldOfSubring {F : Type*} [Field F] [Finite F] {R : Subring F} {x : F} :
    x ∈ subfieldOfSubring R ↔ x ∈ R :=
  Iff.rfl

/-- An element `a : F` of a field of characteristic `p = ringChar F` satisfies `a ^ p = a`
if and only if `a` lies in the image of `ZMod p →+* F`. -/
theorem pow_ringChar_eq_self_iff_mem_range_zmod {F : Type*} [Field F] [Finite F]
    [Algebra (ZMod (ringChar F)) F] (a : F) :
    a ^ ringChar F = a ↔ a ∈ Set.range (algebraMap (ZMod (ringChar F)) F) := by
  classical
  let _ := Fintype.ofFinite F
  have hp : Fact (ringChar F).Prime := ⟨CharP.char_is_prime F (ringChar F)⟩
  constructor
  · intro ha
    let S₁ : Finset F := Finset.univ.image (algebraMap (ZMod (ringChar F)) F)
    let S₂ : Finset F := Finset.univ.filter (fun x : F => x ^ ringChar F = x)
    have hcard₁ : S₁.card = ringChar F := by
      rw [Finset.card_image_of_injective _ (RingHom.injective _), Finset.card_univ, ZMod.card]
    have hsub : S₁ ⊆ S₂ := by
      intro x hx
      rw [Finset.mem_image] at hx
      obtain ⟨c, _, rfl⟩ := hx
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [← map_pow, ZMod.pow_card]
    have hcard₂ : S₂.card ≤ ringChar F := card_filter_pow_eq_self_le hp.out.two_le
    have heq : S₁ = S₂ := Finset.eq_of_subset_of_card_le hsub (hcard₁ ▸ hcard₂)
    have ha₂ : a ∈ S₂ := Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha⟩
    rw [← heq, Finset.mem_image] at ha₂
    obtain ⟨c, _, hc⟩ := ha₂
    exact ⟨c, hc⟩
  · rintro ⟨c, rfl⟩
    rw [← map_pow, ZMod.pow_card]

/-- For any element `α` of a finite field `F` of characteristic `p = ringChar F` and degree `d ≥ 1`
(`Nat.card F = p ^ d`), there exist a Finset `S ⊆ {α ^ (p ^ t) | t < d}` and a polynomial
`Q₀ ∈ (ZMod p)[X]` whose image in `F[X]` is `∏ β ∈ S, (X - C β)` with `aeval α Q₀ = 0`. -/
theorem exists_zmod_poly_frobenius_orbit {F : Type*} [Field F] [Finite F]
    [Algebra (ZMod (ringChar F)) F] {d : ℕ} (hd : 1 ≤ d)
    (hq : Nat.card F = ringChar F ^ d) (α : F) :
    ∃ (S : Finset F) (Q₀ : Polynomial (ZMod (ringChar F))),
      (∀ β ∈ S, ∃ t < d, β = α ^ (ringChar F ^ t)) ∧
      Q₀.map (algebraMap (ZMod (ringChar F)) F) =
        S.prod (fun β => Polynomial.X - Polynomial.C β) ∧
      Polynomial.aeval α Q₀ = 0 := by
  classical
  let _ := Fintype.ofFinite F
  have hp : Fact (ringChar F).Prime := ⟨CharP.char_is_prime F (ringChar F)⟩
  let S : Finset F := (Finset.range d).image (fun t => α ^ (ringChar F ^ t))
  let Q : Polynomial F := S.prod (fun β => Polynomial.X - Polynomial.C β)
  have hα_pow_d : α ^ (ringChar F ^ d) = α := by
    have hcard : Fintype.card F = ringChar F ^ d := by rwa [Nat.card_eq_fintype_card] at hq
    rw [← hcard]
    exact FiniteField.pow_card α
  have hS_frob : S.image (frobenius F (ringChar F)) = S := by
    apply Finset.eq_of_subset_of_card_le
    · intro y hy
      rw [Finset.mem_image] at hy
      obtain ⟨β, hβ, rfl⟩ := hy
      rw [Finset.mem_image] at hβ ⊢
      obtain ⟨t, ht, rfl⟩ := hβ
      rw [Finset.mem_range] at ht
      simp only [frobenius_def]
      rw [← pow_mul, ← pow_succ]
      by_cases htd : t + 1 < d
      · exact ⟨t + 1, Finset.mem_range.mpr htd, rfl⟩
      · have heq : t + 1 = d := by omega
        rw [heq, hα_pow_d]
        exact ⟨0, Finset.mem_range.mpr (by omega), by simp⟩
    · rw [Finset.card_image_of_injective S (frobenius_inj F (ringChar F))]
  have hQ_frob : Q.map (frobenius F (ringChar F)) = Q := by
    have hinj : Set.InjOn (frobenius F (ringChar F)) S :=
      (frobenius_inj F (ringChar F)).injOn
    calc Q.map (frobenius F (ringChar F))
        = S.prod (fun β => (Polynomial.X - Polynomial.C β).map (frobenius F (ringChar F))) :=
            Polynomial.map_prod (frobenius F (ringChar F)) _ S
      _ = S.prod (fun β => Polynomial.X - Polynomial.C (frobenius F (ringChar F) β)) := by
            refine Finset.prod_congr rfl fun β _ => ?_
            rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
      _ = (S.image (frobenius F (ringChar F))).prod
            (fun β => Polynomial.X - Polynomial.C β) :=
            (Finset.prod_image (f := fun β => Polynomial.X - Polynomial.C β) hinj).symm
      _ = Q := by rw [hS_frob]
  have hcoeff : ∀ n : ℕ, ∃ c : ZMod (ringChar F),
      algebraMap (ZMod (ringChar F)) F c = Q.coeff n := by
    intro n
    apply (pow_ringChar_eq_self_iff_mem_range_zmod (Q.coeff n)).mp
    have h := congrArg (fun P : Polynomial F => P.coeff n) hQ_frob
    simpa [Polynomial.coeff_map, frobenius_def] using h
  choose f hf using hcoeff
  let Q₀ : Polynomial (ZMod (ringChar F)) :=
    (Finset.range (Q.natDegree + 1)).sum (fun n => Polynomial.monomial n (f n))
  have hmap : Q₀.map (algebraMap (ZMod (ringChar F)) F) = Q := by
    ext n
    rw [Polynomial.coeff_map]
    simp only [Q₀, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial_apply]
    rw [Finset.sum_ite_eq]
    split_ifs with hn
    · exact hf n
    · rw [Finset.mem_range, not_lt] at hn
      rw [map_zero]
      exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm
  refine ⟨S, Q₀, ?_, hmap, ?_⟩
  · intro β hβ
    rw [Finset.mem_image] at hβ
    obtain ⟨t, ht, rfl⟩ := hβ
    exact ⟨t, Finset.mem_range.mp ht, rfl⟩
  · rw [Polynomial.aeval_def, ← Polynomial.eval_map, hmap]
    have hαS : α ∈ S := by
      rw [Finset.mem_image]
      exact ⟨0, Finset.mem_range.mpr (by omega), by simp⟩
    rw [Polynomial.eval_prod]
    exact Finset.prod_eq_zero hαS (by simp)

/-- Every ring homomorphism `σ : K →+* F` from a subfield `K ≤ F` into a finite field `F`
(`Nat.card F = p ^ d`, `d ≥ 1`) agrees on `K` with a Frobenius iterate `x ↦ x ^ (p ^ k)`
for some `k < d`. -/
theorem exists_frobenius_pow_eq_of_ringHom {F : Type*} [Field F] [Finite F]
    {d : ℕ} (hd : 1 ≤ d) (hq : Nat.card F = ringChar F ^ d)
    (K : Subfield F) (σ : K →+* F) :
    ∃ k < d, ∀ x : K, σ x = (x : F) ^ (ringChar F ^ k) := by
  classical
  let _ := Fintype.ofFinite F
  let _ := Fintype.ofFinite K
  have _ : CharP F (ringChar F) := ringChar.charP F
  have _ : CharP K (ringChar F) := Subfield.charP K (ringChar F)
  have hp : Fact (ringChar F).Prime := ⟨CharP.char_is_prime F (ringChar F)⟩
  let _ : Algebra (ZMod (ringChar F)) F := ZMod.algebra F (ringChar F)
  let _ : Algebra (ZMod (ringChar F)) K := ZMod.algebra K (ringChar F)
  obtain ⟨γ, hγ⟩ := IsCyclic.exists_generator (α := Kˣ)
  obtain ⟨S, Q₀, hS, hmap, haeval⟩ :=
    exists_zmod_poly_frobenius_orbit hd hq ((γ : K) : F)
  have hK_zero : Polynomial.eval₂ (algebraMap (ZMod (ringChar F)) K) (γ : K) Q₀ = 0 := by
    apply K.subtype.injective
    rw [map_zero, Polynomial.hom_eval₂,
      show K.subtype.comp (algebraMap (ZMod (ringChar F)) K) =
        algebraMap (ZMod (ringChar F)) F from Subsingleton.elim _ _]
    exact haeval
  have hσ_zero : Polynomial.eval (σ (γ : K)) (Q₀.map (algebraMap (ZMod (ringChar F)) F)) = 0 := by
    rw [Polynomial.eval_map,
      show algebraMap (ZMod (ringChar F)) F =
        σ.comp (algebraMap (ZMod (ringChar F)) K) from Subsingleton.elim _ _,
      ← Polynomial.hom_eval₂, hK_zero, map_zero]
  rw [hmap, Polynomial.eval_prod, Finset.prod_eq_zero_iff] at hσ_zero
  obtain ⟨β, hβ, hβ_eq⟩ := hσ_zero
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hβ_eq
  obtain ⟨k, hk, rfl⟩ := hS β hβ
  refine ⟨k, hk, fun x => ?_⟩
  by_cases hx0 : x = 0
  · subst hx0
    rw [map_zero, Subfield.coe_zero, zero_pow (pow_ne_zero k hp.out.ne_zero)]
  · let u : Kˣ := Units.mk0 x hx0
    have hu_mem : u ∈ Subgroup.zpowers γ := hγ u
    have hpow_n : ∃ n : ℕ, γ ^ n = u := by
      obtain ⟨z, hz⟩ := Subgroup.mem_zpowers_iff.mp hu_mem
      have hord : 0 < orderOf γ := orderOf_pos γ
      refine ⟨(z % (orderOf γ : ℤ)).toNat, ?_⟩
      rw [← hz, ← zpow_natCast, Int.toNat_of_nonneg (Int.emod_nonneg z (by omega)),
        zpow_mod_orderOf]
    obtain ⟨n, hn⟩ := hpow_n
    have hx_eq : x = (γ : K) ^ n := by
      have := congrArg Units.val hn
      simpa [u] using this.symm
    rw [hx_eq, map_pow, hβ_eq, SubmonoidClass.coe_pow, ← pow_mul, mul_comm, pow_mul]

end SubfieldHelpers

end MPY2612Sec1
