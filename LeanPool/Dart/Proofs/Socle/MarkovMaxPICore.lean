/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.Socle.MarkovMaxPICoreRing
public import LeanPool.Dart.Proofs.Socle.MarkovMaxPICoreLocal
public import LeanPool.Dart.Proofs.Socle.MarkovMaxPIReduction
public import LeanPool.Dart.Proofs.Socle.MarkovMaxPIPrime
public import LeanPool.Dart.Proofs.PI.PIRowenCenter

/-! # Markov 1981: the core, `CoreMax` and `CoreSPR`

V. T. Markov, *On B-rings with a polynomial identity*, Trudy Sem. Petrovsk. **7** (1981)
232–238; J. Soviet Math. **31** (1985) 3238–3242, Lemmas 2.3–2.5 and 2.7: **a semiprime PI ring
`R` in which every semiprime image has a von Neumann regular centre (condition (4)) is a left max
ring and strongly π-regular** (`coreMax`, `coreSPR`).

Route (Markov's induction on the PI degree, with Artin–Procesi replaced by central coordinates):

* Rowen's theorem (`PIRowen.exists_mem_center`) gives Markov's (4) ⟹ (3): every prime image is
  simple, hence (Kaplansky) central simple of dimension `cdim ≤ d²/4`.  We induct on a bound
  `t` for `cdim` of all prime images (`DimLe R t`).
* Razmyslov's polynomial `razVal` of level `t` is then central-valued on `R` and satisfies the
  Cramer identity (`razVal_comm`, `razVal_cramer`), so every value `c` gives central
  coordinates `c s = ∑ φᵢ(s) vᵢ` (`exists_coords`).
* Fix a maximal ideal `𝔪` of the regular centre and `A = R ⧸ 𝔪R` (Markov Lemma 2.3).
  - If some value `c ∉ 𝔪`, then `A` is finite-dimensional over `C ⧸ 𝔪`, so Artinian
    (`isArtinianRing_quotient_of_coords`) — this replaces Markov's Lemma 2.4 (Azumaya algebras,
    Artin–Procesi).
  - Otherwise every prime image of `A ⧸ rad A` has `cdim < t`, the induction hypothesis applies
    to it, and `rad A` is nilpotent of index `≤ t` (`prod_eq_zero_of_mem_primeRadical`: the prime
    radical is locally nilpotent, and a nilpotent subset of a simple ring of `cdim ≤ t` has
    index `≤ t`, transported through `𝔪R` by central idempotents — Markov's Lemma 2.3).  Max and
    strong π-regularity lift through it (`P148_left_of_quotient_of_isLeftTNilpotent`,
    `P45_of_lift`).
* Globalize over the maximal ideals of the centre (`P148_left_of_local`, `P45_of_local`).
-/

@[expose] public section



universe u

namespace DartLean

namespace MarkovMaxPICore

open MarkovMaxPI PIRowen CentralPoly P51 Pointwise

/-- Rowen's theorem in the form `MarkovMaxPI.RowenCentral`. -/
theorem rowenCentral : RowenCentral.{u} := fun _ _ h9 h51 _ hI =>
  PIRowen.exists_mem_center (fun a ha => (h9 a a ha).elim id id) h51 hI

/-- Every nontrivial prime image of `R` has dimension `≤ t` over its centre. -/
def DimLe (R : Type u) [Ring R] (t : ℕ) : Prop :=
  ∀ (B : Type u) [Ring B] (f : R →+* B), Function.Surjective f → Nontrivial B → P9 B →
    cdim B ≤ t

variable {R : Type u} [Ring R]

theorem DimLe.comp {S : Type u} [Ring S] {t : ℕ} (h : DimLe R t) (f : R →+* S)
    (hf : Function.Surjective f) : DimLe S t := fun B _ g hg => h B (g.comp f) (hg.comp hf)

theorem CenterRegularQuot.comp {S : Type u} [Ring S] (h : CenterRegularQuot R) (f : R →+* S)
    (hf : Function.Surjective f) : CenterRegularQuot S := fun B _ g hg =>
  h B (g.comp f) (hg.comp hf)

/-- A multilinear identity of `R` holds in every surjective image. -/
theorem evalPI_eq_zero_of_surjective {B : Type*} [Ring B] (f : R →+* B)
    (hf : Function.Surjective f) {d : ℕ} {P : FreeIntAlgebra d}
    (hid : ∀ r : Fin d → R, evalPI r P = 0) (r : Fin d → B) : evalPI r P = 0 := by
  obtain ⟨r', hr'⟩ : ∃ r' : Fin d → R, (fun i => f (r' i)) = r :=
    ⟨fun i => (hf (r i)).choose, funext fun i => (hf (r i)).choose_spec⟩
  rw [← hr', ← evalPI_map, hid, map_zero]

/-- Kaplansky's bound: a PI ring whose prime images are simple has bounded `cdim`. -/
theorem exists_dimLe (h51 : P51 R) (hps : PrimesSimple R) : ∃ t, DimLe R t := by
  obtain ⟨d, f, hf, h1, hid⟩ := exists_multilinear h51
  refine ⟨d ^ 2, fun B _ g hg hnt h9 => ?_⟩
  have := hps B g hg hnt h9
  have := four_mul_cdim_le (P51.P51_of_surjective g hg h51) hf h1
    (evalPI_eq_zero_of_surjective g hg hid)
  omega

/-- A nontrivial ring has a prime image. -/
theorem exists_isPrimeIdeal [Nontrivial R] : ∃ P : TwoSidedIdeal R, IsPrimeIdeal P := by
  obtain ⟨P, hP, -⟩ := exists_isPrimeIdeal_disjoint (R := R) (N := {1})
    (fun x hx y hy => ⟨1, by simp_all⟩) ⟨1, rfl⟩ (by simp)
  exact ⟨P, hP⟩

theorem eq_zero_of_forall_prime (h11 : P11 R) {x : R}
    (hx : ∀ P : TwoSidedIdeal R, IsPrimeIdeal P → x ∈ P) : x = 0 :=
  eq_zero_of_semiprime_of_mem_minimalPrimes h11 fun P hP => hx P hP.1

section coords

variable {t : ℕ} (h11 : P11 R) (h51 : P51 R) (hps : PrimesSimple R) (hdim : DimLe R t)
include h11 h51 hps hdim

/-- Razmyslov's polynomial of level `t` is central-valued when all prime images have
`cdim ≤ t`. -/
theorem razVal_comm (v w : Fin t → R) (z s : R) : razVal v w z * s = s * razVal v w z := by
  rw [← sub_eq_zero]
  refine eq_zero_of_forall_prime h11 fun P hP => ?_
  obtain ⟨hnt, h9⟩ := quotient_of_isPrimeIdeal hP
  have := hps _ P.ringCon.mk' P.ringCon.mk'_surjective hnt h9
  have h51B := P51.P51_of_surjective _ P.ringCon.mk'_surjective h51
  have hle := hdim _ P.ringCon.mk' P.ringCon.mk'_surjective hnt h9
  rw [← mk'_eq_zero_iff, map_sub, map_mul, map_mul, map_razVal, sub_eq_zero]
  rcases hle.lt_or_eq with hlt | heq
  · rw [razVal_eq_zero_of_cdim_lt h51B hlt, zero_mul, mul_zero]
  · exact razVal_commute_of_cdim_eq h51B heq _ _ _ _

/-- The Cramer identity of level `t` holds when all prime images have `cdim ≤ t`. -/
theorem razVal_cramer (w : Fin t → R) (z : R) (u : Fin (t + 1) → R) :
    ∑ i : Fin (t + 1), (-1 : ℤ) ^ (i : ℕ) • (razVal (Fin.removeNth i u) w z * u i) = 0 := by
  refine eq_zero_of_forall_prime h11 fun P hP => ?_
  obtain ⟨hnt, h9⟩ := quotient_of_isPrimeIdeal hP
  have := hps _ P.ringCon.mk' P.ringCon.mk'_surjective hnt h9
  have h51B := P51.P51_of_surjective _ P.ringCon.mk'_surjective h51
  have hle := hdim _ P.ringCon.mk' P.ringCon.mk'_surjective hnt h9
  rw [← mk'_eq_zero_iff, map_sum,
    ← sum_razVal_removeNth_mul_of_cdim_le h51B hle (fun i => P.ringCon.mk' (w i))
      (P.ringCon.mk' z) (fun i => P.ringCon.mk' (u i))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_zsmul, map_mul, map_razVal]
  rfl

/-- **Central coordinates** (Formanek, McConnell–Robson 13.6.10) for every value of Razmyslov's
polynomial of level `t`. -/
theorem exists_coords (v w : Fin t → R) (z : R) :
    ∃ φ : R → Fin t → R, (∀ s i, φ s i ∈ Subring.center R) ∧
      ∀ s, razVal v w z * s = ∑ i, φ s i * v i := by
  have hcen : ∀ v' : Fin t → R, razVal v' w z ∈ Subring.center R := fun v' =>
    Subring.mem_center_iff.mpr fun a => (razVal_comm h11 h51 hps hdim v' w z a).symm
  refine ⟨fun s j => (-1 : ℤ) ^ (j : ℕ) •
      razVal (Fin.removeNth j.succ (Fin.cons s v : Fin (t + 1) → R)) w z,
    fun s j => Subring.zsmul_mem _ (hcen _) _, fun s => ?_⟩
  have h := razVal_cramer h11 h51 hps hdim w z (Fin.cons s v)
  rw [Fin.sum_univ_succ] at h
  have h0 : Fin.removeNth 0 (Fin.cons s v : Fin (t + 1) → R) = v := by
    simp [Fin.removeNth_zero]
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.cons_zero, Fin.val_succ, Fin.cons_succ,
    h0] at h
  rw [eq_neg_of_add_eq_zero_left h, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [pow_succ, mul_neg_one, neg_smul, neg_neg, smul_mul_assoc]

end coords

/-! ### Nilpotent subsets of a simple PI ring -/

/-- **Index bound** (Markov Lemma 2.3, the matrix step): in a simple PI ring of dimension `≤ n`
over its centre, a set `T` with `T ^ q = 0` already has `T ^ n = 0`.  The left ideals
`Vⱼ = R Tʲ` decrease strictly until they vanish. -/
theorem pow_eq_zero_of_simple {B : Type u} [Ring B] [IsSimpleRing B] (h51 : P51 B) {n : ℕ}
    (hn : cdim B ≤ n) {T : Set B} {q : ℕ} (hq : ∀ x ∈ T ^ q, x = 0) : ∀ x ∈ T ^ n, x = 0 := by
  let _ : Field (Subring.center B) := (IsSimpleRing.isField_center B).toField
  have := PICentralSimple.isCentral_center B
  have := PICentralSimple.finiteDimensional_of_isSimpleRing (Subring.center B) h51
  set V : ℕ → Submodule B B := fun j => Submodule.span B (T ^ j) with hV
  have hanti : ∀ j, V (j + 1) ≤ V j := fun j => by
    refine Submodule.span_le.mpr fun x hx => ?_
    rw [pow_succ'] at hx
    obtain ⟨a, -, b, hb, rfl⟩ := Set.mem_mul.mp hx
    exact Submodule.smul_mem _ a (Submodule.subset_span hb)
  have hanti' : Antitone V := antitone_nat_of_succ_le hanti
  have hΦ : ∀ X : Set B, Submodule.span B (X * T) =
      Submodule.span B ((Submodule.span B X : Set B) * T) := fun X => by
    refine le_antisymm (Submodule.span_mono (Set.mul_subset_mul_right Submodule.subset_span))
      (Submodule.span_le.mpr fun x hx => ?_)
    obtain ⟨w, hw, s, hs, rfl⟩ := Set.mem_mul.mp hx
    clear hx
    induction hw using Submodule.span_induction with
    | mem y hy => exact Submodule.subset_span (Set.mul_mem_mul hy hs)
    | zero => rw [zero_mul]; exact Submodule.zero_mem _
    | add y y' _ _ h h' => rw [add_mul]; exact Submodule.add_mem _ h h'
    | smul b y _ h => rw [smul_mul_assoc]; exact Submodule.smul_mem _ b h
  have hstep : ∀ j, V (j + 1) = Submodule.span B ((V j : Set B) * T) := fun j => by
    rw [hV]; dsimp only; rw [pow_succ, hΦ]
  have hstab : ∀ j, V j = V (j + 1) → ∀ k, V j = V (j + k) := by
    intro j hj k
    induction k with
    | zero => rfl
    | succ k ih => rw [← add_assoc, hstep, ← ih, ← hstep, hj]
  have hVq : V q = ⊥ := Submodule.span_eq_bot.mpr hq
  have hzero : ∀ j, V j = V (j + 1) → V j = ⊥ := fun j hj => by
    rw [hstab j hj q, eq_bot_iff, ← hVq]
    exact hanti' (by omega)
  have claim : ∀ j, V j = ⊥ ∨
      Module.finrank (Subring.center B) ((V j).restrictScalars (Subring.center B)) + j ≤ n := by
    intro j
    induction j with
    | zero =>
      right
      have : V 0 = ⊤ := by
        rw [hV]; dsimp only
        rw [eq_top_iff]
        intro x _
        simp
      rw [this, Submodule.restrictScalars_top, finrank_top]
      simpa using hn
    | succ j ih =>
      rcases ih with h | h
      · exact Or.inl (eq_bot_iff.mpr (h ▸ hanti j))
      · by_cases h1 : V (j + 1) = ⊥
        · exact Or.inl h1
        · right
          have hne : V (j + 1) ≠ V j := fun he => h1 (by rw [he]; exact hzero j he.symm)
          have hlt : (V (j + 1)).restrictScalars (Subring.center B) <
              (V j).restrictScalars (Subring.center B) :=
            lt_of_le_of_ne (Submodule.restrictScalars_mono _ (hanti j))
              ((Submodule.restrictScalars_injective _ _ _).ne hne)
          have := Submodule.finrank_lt_finrank_of_lt hlt
          omega
  have hVn : V n = ⊥ := by
    rcases claim n with h | h
    · exact h
    · have h0 : Module.finrank (Subring.center B)
          ((V n).restrictScalars (Subring.center B)) = 0 := by omega
      rw [Submodule.finrank_eq_zero] at h0
      exact (Submodule.restrictScalars_eq_bot_iff _ _ _).mp h0
  intro x hx
  have : x ∈ V n := Submodule.subset_span hx
  rwa [hVn, Submodule.mem_bot] at this

/-! ### Transport of pointwise powers -/

theorem map_mem_pow {S : Type*} [Ring S] (φ : R →+* S) {X : Set R} :
    ∀ (k : ℕ) {x : R}, x ∈ X ^ k → φ x ∈ (φ '' X) ^ k
  | 0, x, hx => by
    rw [pow_zero, Set.mem_one] at hx ⊢; rw [hx, map_one]
  | k + 1, x, hx => by
    rw [pow_succ'] at hx ⊢
    obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_mul.mp hx
    rw [map_mul]
    exact Set.mul_mem_mul ⟨a, ha, rfl⟩ (map_mem_pow φ k hb)

theorem mem_image_of_mem_pow {S : Type*} [Ring S] (φ : R →+* S) {X : Set R} :
    ∀ (k : ℕ) {y : S}, y ∈ (φ '' X) ^ k → ∃ x ∈ X ^ k, φ x = y
  | 0, y, hy => ⟨1, by simp, by rw [pow_zero, Set.mem_one] at hy; rw [hy, map_one]⟩
  | k + 1, y, hy => by
    rw [pow_succ'] at hy
    obtain ⟨_, ⟨a, ha, rfl⟩, b, hb, rfl⟩ := Set.mem_mul.mp hy
    obtain ⟨x, hx, rfl⟩ := mem_image_of_mem_pow φ k hb
    exact ⟨a * x, by rw [pow_succ']; exact Set.mul_mem_mul ha hx, map_mul _ _ _⟩

/-- Multiplying a set by a central idempotent `f`: powers pick up a single `f`. -/
theorem mem_pow_central_idem {f : R} (hf : f ∈ Subring.center R) (hff : f * f = f) {X : Set R} :
    ∀ (k : ℕ) {x : R}, x ∈ ((f * ·) '' X) ^ (k + 1) → ∃ x' ∈ X ^ (k + 1), x = f * x'
  | 0, x, hx => by
    rw [zero_add, pow_one] at hx
    obtain ⟨x', hx', rfl⟩ := hx
    exact ⟨x', by rwa [zero_add, pow_one], rfl⟩
  | k + 1, x, hx => by
    rw [pow_succ'] at hx
    obtain ⟨_, ⟨a, ha, rfl⟩, b, hb, rfl⟩ := Set.mem_mul.mp hx
    obtain ⟨x', hx', rfl⟩ := mem_pow_central_idem hf hff k hb
    refine ⟨a * x', by rw [pow_succ']; exact Set.mul_mem_mul ha hx', ?_⟩
    rw [show f * a * (f * x') = (f * f) * (a * x') by
      rw [mul_assoc f a, ← mul_assoc a f, Subring.mem_center_iff.mp hf a]; noncomm_ring, hff]

theorem list_map_prod_central {f : R} (hf : f ∈ Subring.center R) :
    ∀ l : List R, (l.map (f * ·)).prod = f ^ l.length * l.prod
  | [] => by simp
  | x :: l => by
    rw [List.map_cons, List.prod_cons, list_map_prod_central hf l, List.length_cons,
      List.prod_cons, pow_succ']
    rw [mul_assoc, ← mul_assoc x, ← (Commute.pow_left
      (Subring.mem_center_iff.mp hf x).symm l.length).eq]
    noncomm_ring

/-! ### The prime radical of `R ⧸ 𝔪R` is nilpotent (Markov Lemma 2.3) -/

/-- **Markov Lemma 2.3**: every product of `n + 1` elements of the prime radical of `R ⧸ 𝔪R`
vanishes, when all prime images of the semiprime PI ring `R` have `cdim ≤ n + 1`. -/
theorem prod_eq_zero_of_mem_primeRadical {n : ℕ} (h11 : P11 R) (h51 : P51 R)
    (hps : PrimesSimple R) (hdim : DimLe R (n + 1))
    {m : Ideal (Subring.center R)} (l : List (R ⧸ (locIdeal m).asIdeal))
    (hl : ∀ x ∈ l, x ∈ primeRadical (R ⧸ (locIdeal m).asIdeal)) (hlen : l.length = n + 1) :
    l.prod = 0 := by
  classical
  set π : R →+* R ⧸ (locIdeal m).asIdeal := Ideal.Quotient.mk _
  have hπ : ∀ x : R, π x = 0 ↔ x ∈ locIdeal m := fun x => by
    rw [Ideal.Quotient.eq_zero_iff_mem, TwoSidedIdeal.mem_asIdeal]
  set S : Set (R ⧸ (locIdeal m).asIdeal) := {x | x ∈ l}
  have hSfin : S.Finite := l.finite_toSet
  obtain ⟨q, hq⟩ := exists_pow_eq_zero_of_subset_primeRadical hSfin hl
  rcases subsingleton_or_nontrivial (R ⧸ (locIdeal m).asIdeal) with hA | hA
  · exact Subsingleton.elim _ _
  obtain ⟨q, rfl⟩ : ∃ q', q = q' + 1 := by
    rcases q with _ | q
    · exfalso
      exact one_ne_zero (hq 1 (by simp))
    · exact ⟨q, rfl⟩
  set σ : R ⧸ (locIdeal m).asIdeal → R := Function.surjInv Ideal.Quotient.mk_surjective
  have hσ : ∀ a, π (σ a) = a := Function.surjInv_eq _
  set S' : Set R := σ '' S
  have hS' : π '' S' = S := by
    ext a; constructor
    · rintro ⟨_, ⟨b, hb, rfl⟩, rfl⟩; rwa [hσ]
    · intro ha; exact ⟨σ a, ⟨a, ha, rfl⟩, hσ a⟩
  have hS'q : ∀ x ∈ S' ^ (q + 1), x ∈ locIdeal m := fun x hx => by
    rw [← hπ]; exact hq _ (hS' ▸ map_mem_pow π _ hx)
  obtain ⟨e, hem, he, hex⟩ := exists_idem_of_finite (finite_pow (hSfin.image σ) (q + 1)) hS'q
  set f : R := 1 - (e : R)
  have hfc : f ∈ Subring.center R := Subring.sub_mem _ (Subring.one_mem _) e.property
  have hee : (e : R) * e = e := congrArg Subtype.val he
  have hff : f * f = f := by simp only [f]; noncomm_ring; rw [hee]; abel
  set U : Set R := (f * ·) '' S'
  have hU : ∀ x ∈ U ^ (q + 1), x = 0 := fun x hx => by
    obtain ⟨x', hx', rfl⟩ := mem_pow_central_idem hfc hff q hx
    simp only [f, sub_mul, one_mul, hex x' hx', sub_self]
  -- lift the list
  set l' : List R := l.map σ
  have hl'S : ∀ x ∈ l'.map (f * ·), x ∈ U := by
    intro x hx
    simp only [l', List.map_map, List.mem_map, Function.comp] at hx
    obtain ⟨a, ha, rfl⟩ := hx
    exact ⟨σ a, ⟨a, ha, rfl⟩, rfl⟩
  have hlen' : (l'.map (f * ·)).length = n + 1 := by simp [l', hlen]
  have hprod0 : (l'.map (f * ·)).prod = 0 := by
    refine eq_zero_of_forall_prime h11 fun P hP => ?_
    obtain ⟨hnt, h9⟩ := quotient_of_isPrimeIdeal hP
    have := hps _ P.ringCon.mk' P.ringCon.mk'_surjective hnt h9
    have h51B := P51.P51_of_surjective _ P.ringCon.mk'_surjective h51
    have hle := hdim _ P.ringCon.mk' P.ringCon.mk'_surjective hnt h9
    have hT : ∀ y ∈ (P.ringCon.mk' '' U) ^ (q + 1), y = 0 := fun y hy => by
      obtain ⟨x, hx, rfl⟩ := mem_image_of_mem_pow P.ringCon.mk' _ hy
      rw [hU x hx, map_zero]
    have hmem := map_mem_pow P.ringCon.mk' _
      (hlen' ▸ list_prod_mem_pow (S := U) _ hl'S)
    rw [← mk'_eq_zero_iff]
    exact pow_eq_zero_of_simple h51B hle hT _ (hlen' ▸ hmem)
  rw [list_map_prod_central hfc, show l'.length = n + 1 by simp [l', hlen]] at hprod0
  have hfprod : f * l'.prod = 0 := by
    have hpow : f ^ (n + 1) = f := (show IsIdempotentElem f from hff).pow_succ_eq n
    rwa [hpow] at hprod0
  have hmemL : l'.prod ∈ locIdeal m := by
    refine mem_locIdeal.mpr ⟨e, ?_, he, ?_⟩
    · exact hem
    · simp only [f, sub_mul, one_mul, sub_eq_zero] at hfprod
      exact hfprod.symm
  have : π l'.prod = l.prod := by
    rw [map_list_prod]; simp only [l', List.map_map]
    congr 1
    conv_rhs => rw [← List.map_id l]
    exact List.map_congr_left fun a _ => hσ a
  rw [← this, hπ]
  exact hmemL

/-! ### The induction -/

/-- Over a trivial ring everything holds. -/
theorem P148_left_and_P45_of_subsingleton [Subsingleton R] : P148.left R ∧ P45 R := by
  refine ⟨?_, fun x => ⟨1, 0, one_pos, Subsingleton.elim _ _⟩⟩
  dsimp only [P148, RingProperty.left]
  intro M _ _ hnt
  exfalso
  obtain ⟨x, y, hxy⟩ := hnt
  apply hxy
  rw [← one_smul R x, ← one_smul R y, Subsingleton.elim (1 : R) 0, zero_smul, zero_smul]

/-- `DimLe R 0` forces `R` to be trivial. -/
theorem subsingleton_of_dimLe_zero (h51 : P51 R) (hps : PrimesSimple R) (hdim : DimLe R 0) :
    Subsingleton R := by
  rcases subsingleton_or_nontrivial R with h | h
  · exact h
  exfalso
  obtain ⟨P, hP⟩ := exists_isPrimeIdeal (R := R)
  obtain ⟨hnt, h9⟩ := quotient_of_isPrimeIdeal hP
  have := hps _ P.ringCon.mk' P.ringCon.mk'_surjective hnt h9
  have hle := hdim _ P.ringCon.mk' P.ringCon.mk'_surjective hnt h9
  let _ : Field (Subring.center P.ringCon.Quotient) :=
    (IsSimpleRing.isField_center P.ringCon.Quotient).toField
  have := PICentralSimple.isCentral_center P.ringCon.Quotient
  have := PICentralSimple.finiteDimensional_of_isSimpleRing (Subring.center P.ringCon.Quotient)
    (P51.P51_of_surjective _ P.ringCon.mk'_surjective h51)
  have := Module.finrank_pos (R := Subring.center P.ringCon.Quotient) (M := P.ringCon.Quotient)
  simp only [cdim] at hle
  omega

/-- **Markov's core, by induction on the dimension bound `t`** (Lemmas 2.3–2.5, 2.7). -/
theorem core_aux : ∀ (t : ℕ) (R : Type u) [Ring R], P11 R → P51 R → CenterRegularQuot R →
    DimLe R t → P148.left R ∧ P45 R := by
  intro t
  induction t with
  | zero =>
    intro R _ h11 h51 h4 hdim
    have := subsingleton_of_dimLe_zero h51
      (primesSimple_of_centerRegularQuot_of_rowen rowenCentral h51 h4) hdim
    exact P148_left_and_P45_of_subsingleton
  | succ t ih =>
    intro R _ h11 h51 h4 hdim
    have hps := primesSimple_of_centerRegularQuot_of_rowen rowenCentral h51 h4
    have hreg : ∀ c : Subring.center R, ∃ y : Subring.center R, c * y * c = c := fun c => by
      obtain ⟨y, hy, hcy⟩ := h4 R (RingHom.id R) Function.surjective_id h11 c c.property
      exact ⟨⟨y, hy⟩, Subtype.ext hcy⟩
    have hloc : ∀ m : Ideal (Subring.center R), m.IsMaximal →
        P148.left (R ⧸ (locIdeal m).asIdeal) ∧ P45 (R ⧸ (locIdeal m).asIdeal) := by
      intro m hm
      by_cases hgood : ∃ (v w : Fin (t + 1) → R) (z : R)
          (hc : razVal v w z ∈ Subring.center R), (⟨_, hc⟩ : Subring.center R) ∉ m
      · obtain ⟨v, w, z, hc, hcm⟩ := hgood
        obtain ⟨φ, hφ, hcoord⟩ := exists_coords h11 h51 hps hdim v w z
        have := isArtinianRing_quotient_of_coords hreg (hm := hm) _ hcm v φ hφ hcoord
        exact P148_left_and_P45_of_isArtinianRing
      · push Not at hgood
        set L := locIdeal m
        set K := primeRadical (R ⧸ L.asIdeal)
        let g : R →+* (R ⧸ L.asIdeal) ⧸ K.asIdeal :=
          (Ideal.Quotient.mk K.asIdeal).comp (Ideal.Quotient.mk L.asIdeal)
        have hg : Function.Surjective g :=
          Ideal.Quotient.mk_surjective.comp Ideal.Quotient.mk_surjective
        have hgL : ∀ x ∈ L, g x = 0 := fun x hx => by
          simp only [g, RingHom.comp_apply]
          rw [Ideal.Quotient.eq_zero_iff_mem.mpr ((TwoSidedIdeal.mem_asIdeal).mpr hx), map_zero]
        have hdim' : DimLe ((R ⧸ L.asIdeal) ⧸ K.asIdeal) t := by
          intro B _ k hk hnt h9
          have hle := hdim B (k.comp g) (hk.comp hg) hnt h9
          have := hps B (k.comp g) (hk.comp hg) hnt h9
          refine Nat.le_of_lt_succ (lt_of_le_of_ne hle fun heq => ?_)
          have hsurj : Function.Surjective (k.comp g) := hk.comp hg
          obtain ⟨v, w, z, hne⟩ := exists_razVal_ne_zero_of_cdim_eq
            (P51.P51_of_surjective (k.comp g) hsurj h51) heq
          obtain ⟨v', rfl⟩ : ∃ v' : Fin (t + 1) → R, (fun i => (k.comp g) (v' i)) = v :=
            ⟨fun i => (hsurj (v i)).choose, funext fun i => (hsurj (v i)).choose_spec⟩
          obtain ⟨w', rfl⟩ : ∃ w' : Fin (t + 1) → R, (fun i => (k.comp g) (w' i)) = w :=
            ⟨fun i => (hsurj (w i)).choose, funext fun i => (hsurj (w i)).choose_spec⟩
          obtain ⟨z', rfl⟩ := hsurj z
          apply hne
          rw [← map_razVal]
          have hc : razVal v' w' z' ∈ Subring.center R := Subring.mem_center_iff.mpr fun a =>
            (razVal_comm h11 h51 hps hdim v' w' z' a).symm
          have hcm := hgood v' w' z' hc
          rw [RingHom.comp_apply, hgL _ (coe_mem_locIdeal (c := ⟨_, hc⟩) hreg hcm), map_zero]
        obtain ⟨hmax1, hspr1⟩ := ih ((R ⧸ L.asIdeal) ⧸ K.asIdeal) P11_quotient_primeRadical
          (P51.P51_of_surjective g hg h51) (CenterRegularQuot.comp h4 g hg) hdim'
        have hnil : ∀ l : List (R ⧸ L.asIdeal), (∀ x ∈ l, x ∈ K) → l.length = t + 1 →
            l.prod = 0 := fun l hl hlen =>
          prod_eq_zero_of_mem_primeRadical h11 h51 hps hdim l hl hlen
        refine ⟨P148_left_of_quotient_of_isLeftTNilpotent K.asIdeal hmax1
          (isLeftTNilpotent_of_prod K t hnil), P45_of_lift K (t + 1) hnil fun a => ?_⟩
        obtain ⟨n, y, hn, hy⟩ := hspr1 (Ideal.Quotient.mk K.asIdeal a)
        obtain ⟨y', rfl⟩ := Ideal.Quotient.mk_surjective y
        refine ⟨n, y', hn, ?_⟩
        rw [← TwoSidedIdeal.mem_asIdeal, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul,
          map_pow, map_pow, hy, sub_self]
    refine ⟨P148_left_of_local hreg fun m hm => (hloc m hm).1,
      P45_of_local fun m hm a => ?_⟩
    obtain ⟨n, y, -, hy⟩ := (hloc m hm).2 (Ideal.Quotient.mk _ a)
    obtain ⟨y', rfl⟩ := Ideal.Quotient.mk_surjective y
    refine ⟨n, y', ?_⟩
    rw [← TwoSidedIdeal.mem_asIdeal, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul,
      map_pow, map_pow, hy, sub_self]

/-- **`CoreMax` holds** (Markov Lemma 2.5): a semiprime PI ring satisfying condition (4) is a left
max ring. -/
theorem coreMax : CoreMax.{u} := fun R _ h11 h51 h4 =>
  have hps := primesSimple_of_centerRegularQuot_of_rowen rowenCentral h51 h4
  (core_aux _ R h11 h51 h4 (exists_dimLe h51 hps).choose_spec).1

/-- **`CoreSPR` holds** (Markov Lemma 2.7): a semiprime PI ring satisfying condition (4) is
strongly π-regular. -/
theorem coreSPR : CoreSPR.{u} := fun R _ h11 h51 h4 =>
  have hps := primesSimple_of_centerRegularQuot_of_rowen rowenCentral h51 h4
  (core_aux _ R h11 h51 h4 (exists_dimLe h51 hps).choose_spec).2

/-- **Markov Thm 1.5, (4) ⟹ (3)**, now unconditional: in a PI ring satisfying condition (4)
every prime image is simple. -/
theorem primesSimple_of_centerRegularQuot (h51 : P51 R) (h4 : CenterRegularQuot R) :
    PrimesSimple R :=
  primesSimple_of_centerRegularQuot_of_rowen rowenCentral h51 h4

end MarkovMaxPICore

end DartLean
