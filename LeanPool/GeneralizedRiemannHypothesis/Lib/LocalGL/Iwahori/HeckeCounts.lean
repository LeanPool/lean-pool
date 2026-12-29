/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import LeanPool.GeneralizedRiemannHypothesis.Lib.LocalGL.Iwahori.IwahoriInjective
public import Mathlib.Algebra.Module.LinearMap.DivisionRing

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).

/-! Part of: Exponents, U-operators and spherical vectors at pro-p Iwahori level; conjugacy in I t I
(known result; see Lib.LocalGL.Tadic.ChainLemma).

This file: Degree of I t I; spherical T_j acts on exponents by elementary symmetric functions. -/

@[expose] public section

namespace GRH

open Fin Module Nat Pi DoubleCoset Finset Matrix Valued WithZero Function.HasFiniteSupport
  Ideal.Quotient

attribute [-simp] coe_units_inv

attribute [local simp] mulSingle_apply Set.indicator transposeGL ite_apply

variable {E V} [Field E] [NumberField E] {w : FinPlace E} [AddCommGroup V] [Module ℂ V] {N j}
  {ρ : Representation ℂ (GL (Fin N) (LocField w)) V} {ϖ : (LocField w)ˣ} (hϖ : v ϖ.val =
  exp (-1)) {g k m x} (hx : x ∈ levelSpace ρ (Kw ..)) (r : Fin N) (t : Fin N → (LocField w)ˣ)

attribute [-simp] WithZero.inv_exp
attribute [local simp] WithZero.exp_neg

/-- The number ∏_{i<j} ‖t_j/t_i‖ for a family t of units of E_w; for dominant t it is the factor
in `hecke_dominant_eq_iwahoriDegree_smul`. -/
@[simp] noncomputable def iwahoriDegree : ℂ := ∏ p with Prod.fst p < p.2, ‖(t p.2 / t p.1).val‖

/-- Multiplying on the left by an upper unitriangular `u` keeps the difference of the entries
`(i, l)` of two matrices whose columns `l` agree below row `i`. -/
private lemma mul_apply_sub_mul_apply_of_unitriangular {u : GL (Fin N) (LocField w)}
    (hu : u ∈ unitriangular id (LocField w)) {A B : Matrix (Fin N) (Fin N) (LocField w)}
    {i l : Fin N} (h_below : ∀ a : Fin N, i < a → A a l = B a l) :
    (u.val * A) i l - (u.val * B) i l = A i l - B i l := by
  have h_entry (a : Fin N) (ha : a ≤ i) :
      u.val i a = (1 : Matrix (Fin N) (Fin N) (LocField w)) i a :=
    mem_agreeWithOneOn.mp hu i a ha
  rw [Matrix.mul_apply, Matrix.mul_apply, ← sum_sub_distrib, sum_eq_single i _ (by simp)]
  · simp [h_entry i le_rfl]
  · intro a _ ha
    obtain ha | ha := ha.lt_or_gt
    · simp [h_entry a ha.le, ha.ne']
    · simp [h_below a ha]

/-- Let `t` be a torus element and `x` be fixed by `K = proIwahori`. If the `r c * t`, for `c` in a
finite type `C` and `r c ∈ K`, represent each coset of `K t K / K` exactly once, then the operator
of the double coset `K t K` sends `x` to `#C` times the mean over `K` of `ρ t x`. -/
private lemma heckeFun_iwahoriDoubleCoset_eq_card_smul [IsSmoothRep ρ] {t : Fin N → (LocField w)ˣ}
    {C : Type*} [Fintype C] {r : C → GL (Fin N) (LocField w)} (hr_mem : ∀ c : C, r c ∈ proIwahori)
    (h_unique : ∀ k ∈ proIwahori, ∃! c : C, (k * diagGL t)⁻¹ * (r c * diagGL t) ∈ proIwahori)
    (hx : x ∈ levelSpace ρ proIwahori) :
    heckeFun ρ proIwahori ((iwahoriDoubleCoset t).indicator 1) x =
      (Fintype.card C : ℂ) • compactMean ρ proIwahori (ρ (diagGL t) x) := by
  set f : GL (Fin N) (LocField w) → ℂ := (iwahoriDoubleCoset t).indicator 1
  have hf : IsBiInvariant proIwahori f := isBiInvariant_doubleCoset isOpen_proIwahori (diagGL t)
  -- The `r c * t` represent the cosets of the double coset, each once.
  have h_distinct : Set.InjOn
      (fun c ↦ (↑(r c * diagGL t) : GL (Fin N) (LocField w) ⧸ proIwahori)) (univ : Finset C) :=
    fun c _ d _ hcd ↦
      (h_unique (r c) (hr_mem c)).unique (by simp [one_mem]) (QuotientGroup.eq.mp hcd)
  have h_cover (g : GL (Fin N) (LocField w)) (hg : f g ≠ 0) :
      ∃ c ∈ (univ : Finset C), (↑(r c * diagGL t) : GL (Fin N) (LocField w) ⧸ proIwahori) = g := by
    obtain ⟨k, hk, l, hl, rfl⟩ : ∃ k ∈ proIwahori, ∃ l ∈ proIwahori, g = k * diagGL t * l :=
      mem_doubleCoset.mp (Set.mem_of_indicator_ne_zero hg)
    obtain ⟨c, hc, -⟩ := h_unique k hk
    exact ⟨c, mem_univ c,
      (QuotientGroup.eq.mpr hc).symm.trans (QuotientGroup.mk_mul_of_mem _ hl).symm⟩
  have hf_one (c : C) : f (r c * diagGL t) = 1 :=
    Set.indicator_of_mem (mem_doubleCoset.mpr ⟨r c, hr_mem c, 1, one_mem _, (mul_one _).symm⟩) 1
  have h_sum : heckeFun ρ proIwahori f x = ∑ c : C, ρ (r c) (ρ (diagGL t) x) := by
    rw [(heckeFun_eq_sum (fun g k ↦ (hf.2 g k.val k.prop).1) hx h_distinct h_cover).2]
    simp [hf_one]
  -- The left side is fixed by `K`, so it equals its mean.
  calc heckeFun ρ proIwahori f x
      = compactMean ρ proIwahori (heckeFun ρ proIwahori f x) :=
        (compactMean_eq_self _ (hf.heckeFun_mem hx)).symm
    _ = ∑ _c : C, compactMean ρ proIwahori (ρ (diagGL t) x) := by
        simp [h_sum, map_sum, compactMean_apply (hr_mem _)]
    _ = (Fintype.card C : ℂ) • compactMean ρ proIwahori (ρ (diagGL t) x) := by
        simp [cast_smul_eq_nsmul]

/-- For dominant `t` and `i ≤ j`, the quotient `t i / t j` is integral. -/
private lemma coe_div_mem_integer_of_mem_dominantTorus {t : Fin N → (LocField w)ˣ}
    (ht : t ∈ dominantTorus) {i j : Fin N} (hij : i ≤ j) : (t i / t j).val ∈ 𝒪[LocField w] := by
  simp [v.mem_integer_iff, ht hij, div_le_one_of_le₀]

/-- For dominant `t`, the families `c` of classes `c (i, j)` in `𝒪 / (t i / t j)`, over the pairs
`i < j`. -/
private abbrev UnitriangularClasses (t : Fin N → (LocField w)ˣ) (ht : t ∈ dominantTorus) : Type _ :=
  ∀ p : {p : Fin N × Fin N // p.fst < p.snd}, 𝒪[LocField w] ⧸
    Ideal.span {(⟨(t p.val.fst / t p.val.snd).val,
      coe_div_mem_integer_of_mem_dominantTorus ht p.property.le⟩ : 𝒪[LocField w])}

/-- The upper unitriangular integral matrix whose entries above the diagonal are representatives of
the classes `c`. -/
private noncomputable def unitriangularOfClasses {t : Fin N → (LocField w)ˣ}
    {ht : t ∈ dominantTorus}
    (c : UnitriangularClasses t ht) : Matrix (Fin N) (Fin N) (LocField w) :=
  of fun i j ↦
    let entry : 𝒪[LocField w] :=
      if h : i < j then (c ⟨(i, j), h⟩).out else diagonal 1 i j
    entry.val

/-- Let `t` be dominant, and let `r c ∈ K = proIwahori` have the matrix `unitriangularOfClasses c`
for each family `c` of classes. Then for each `k ∈ K` exactly one `c` has `(k t)⁻¹ (r c t) ∈ K`: the
cosets `r c * t * K` are those of the double coset `K t K`, each once. -/
private lemma existsUnique_inv_mul_mem_proIwahori {t : Fin N → (LocField w)ˣ}
    (ht : t ∈ dominantTorus) [Finite (UnitriangularClasses t ht)]
    {r : UnitriangularClasses t ht → GL (Fin N) (LocField w)}
    (hr_mem : ∀ c : UnitriangularClasses t ht, r c ∈ proIwahori)
    (hr : ∀ c : UnitriangularClasses t ht, (r c).val = unitriangularOfClasses c)
    (hr_tri : ∀ c : UnitriangularClasses t ht, r c ∈ unitriangular id (LocField w))
    {k : GL (Fin N) (LocField w)} (hk : k ∈ proIwahori) :
    ∃! c : UnitriangularClasses t ht, (k * diagGL t)⁻¹ * (r c * diagGL t) ∈ proIwahori := by
  -- Replace `k` by an upper unitriangular `u` with `k t K = u t K`, and let `Ψ c` be the classes
  -- of the entries of `u⁻¹ * r c` above the diagonal.
  obtain ⟨u, ⟨hu_tri, hu_mem⟩, huk⟩ : ∃ u ∈ unitriangular id (LocField w) ⊓ proIwahori,
      (diagGL t)⁻¹ * (u⁻¹ * k) * diagGL t ∈ proIwahori :=
    exists_unipotent_conj_mem_proIwahori ht hk
  have h_entry_int (c : UnitriangularClasses t ht) (p : {p : Fin N × Fin N // p.fst < p.snd}) :
      (u⁻¹ * r c).val p.val.fst p.val.snd ∈ 𝒪[LocField w] :=
    (mem_proIwahori.mp (proIwahori.mul_mem (inv_mem hu_mem) (hr_mem c))).left _ _
  let Ψ (c : UnitriangularClasses t ht) : UnitriangularClasses t ht := fun p ↦
    Ideal.Quotient.mk _ ⟨(u⁻¹ * r c).val p.val.fst p.val.snd, h_entry_int c p⟩
  have h_iff (c : UnitriangularClasses t ht) :
      (k * diagGL t)⁻¹ * (r c * diagGL t) ∈ proIwahori ↔ Ψ c = 0 := by
    have h_conj_tri : (diagGL t)⁻¹ * (u⁻¹ * r c * diagGL t) ∈ unitriangular id (LocField w) := by
      rw [← mul_assoc]
      exact conj_mem_unitriangular (blockTriangular_diagonal _)
        (mul_mem (inv_mem hu_tri) (hr_tri c))
    rw [← mul_mem_cancel_left huk]
    -- Conjugation by `t` divides the entry `(i, j)` by `t i / t j`.
    simp only [mul_assoc, _root_.mul_inv_rev, mul_inv_cancel_left]
    rw [← mul_assoc u⁻¹, mem_proIwahori_iff_of_unitriangular h_conj_tri]
    simp [Ψ, UnitriangularClasses, funext_iff, Ideal.Quotient.eq_zero_iff_dvd, diagGL,
      inv_mul_le_iff₀, le_div_iff₀, _root_.pos_iff_ne_zero,
          (Valuation.integer.integers v).dvd_iff_le,
      Algebra.algebraMap_ofSubring]
  -- `Ψ` is injective: in each column compare the entries from the bottom up.
  have h_inj : Ψ.Injective := by
    refine fun c d hcd ↦ funext fun ⟨(i, j), hij⟩ ↦ ?_
    induction i using WellFoundedGT.induction with | ind i ih =>
    have h_below (a : Fin N) (ha : i < a) : (r c).val a j = (r d).val a j := by
      by_cases haj : a < j
      · simp [hr, unitriangularOfClasses, haj, ih a ha haj]
      · simp [hr, unitriangularOfClasses, haj]
    have h_sub : (r c).val i j - (r d).val i j = (u⁻¹ * r c).val i j - (u⁻¹ * r d).val i j :=
      (mul_apply_sub_mul_apply_of_unitriangular (inv_mem hu_tri) h_below).symm
    -- The representatives of `c` and `d` at `(i, j)` differ by the difference of the entries of
    -- `u⁻¹ * r c` and `u⁻¹ * r d`, which lies in the ideal as `Ψ c = Ψ d`.
    have h_out : (c ⟨(i, j), hij⟩).out - (d ⟨(i, j), hij⟩).out =
        ⟨(u⁻¹ * r c).val i j, h_entry_int c ⟨(i, j), hij⟩⟩ -
          ⟨(u⁻¹ * r d).val i j, h_entry_int d ⟨(i, j), hij⟩⟩ := by
      apply Subtype.ext
      simpa [hr, unitriangularOfClasses, show i < j from hij] using h_sub
    refine Quotient.out_equiv_out.mp ((Submodule.quotientRel_def _).mpr ?_)
    rw [h_out]
    exact Ideal.Quotient.eq.mp (congrFun hcd ⟨(i, j), hij⟩)
  exact (existsUnique_congr h_iff).mpr (h_inj.bijective_of_finite.existsUnique 0)

/-- Let `K = proIwahori` be the pro-`p` Iwahori subgroup (upper unitriangular modulo the maximal
ideal), `ρ` smooth, and `t` dominant (`v (t i) ≤ v (t j)` for `i ≤ j`). Then for `x` fixed by `K`,
the Hecke operator of the indicator of the double coset `K diag(t) K` sends `x` to `iwahoriDegree t`
times the mean over `K` of `ρ (diag t) x`. Here `iwahoriDegree t` is the product of `‖t j / t i‖`
over `i < j`, the number of cosets in `K t K / K`. -/
@[simp↓] lemma hecke_dominant_eq_iwahoriDegree_smul [IsSmoothRep ρ]
    {t : Fin N → (LocField w)ˣ} (ht : t ∈ dominantTorus) (hx : x ∈ levelSpace ρ proIwahori) :
    heckeFun ρ proIwahori ((iwahoriDoubleCoset t).indicator 1) x =
      iwahoriDegree t • compactMean ρ proIwahori (ρ (diagGL t) x) := by
  -- The cosets in `K t K / K` are those of `r c * t`, where `r c` is upper unitriangular with
  -- entries `(i, j)` running over `𝒪 / (t i / t j)`. There are `iwahoriDegree t` of them, and each
  -- contributes the same vector after the mean over `K`.
  let C : Type _ := UnitriangularClasses t ht
  have h_card : iwahoriDegree t = (Nat.card C : ℝ) := by
    -- `𝒪 / (a)` has `‖a‖⁻¹` elements.
    rw [Nat.card_pi, Nat.cast_prod]
    -- `↓` makes both rewrites fire before their subterms are simplified.
    simp [↓genIndex_eq_inv_norm, ↓← genIndex_eq_card (isOpen_integer _) (isCompact_LocInt _),
      prod_subtype _ mem_filter_univ]
  have h_card_ne : Nat.card C ≠ 0 := by
    have h_degree_ne : iwahoriDegree t ≠ 0 := by simp [prod_eq_zero_iff]
    rw [h_card] at h_degree_ne
    exact_mod_cast h_degree_ne
  have : Finite C := Nat.finite_of_card_ne_zero h_card_ne
  let : Fintype C := Fintype.ofFinite C
  -- An element `r c` of `K` with the matrix `unitriangularOfClasses c`.
  have hM_tri (c : C) : (∀ i j : Fin N, j < i → v (unitriangularOfClasses c i j) < 1) ∧
      ∀ i : Fin N, v (unitriangularOfClasses c i i - 1) < 1 := by
    simp +contextual [unitriangularOfClasses, lt_asymm, ne_of_gt]
  have h_lift (c : C) : ∃ g ∈ proIwahori, g.val = unitriangularOfClasses c :=
    exists_proIwahori_coe_eq (unitriangularOfClasses c)
      (fun i j ↦ (if h : i <
          j then (c ⟨(i, j), h⟩).out else diagonal 1 i j : 𝒪[LocField w]).property)
      (hM_tri c)
  choose r hr_mem hr using h_lift
  have hr_tri (c : C) : r c ∈ unitriangular id (LocField w) := by
    simp +contextual [hr, unitriangularOfClasses, not_lt_of_ge, apply_ite, Matrix.one_apply]
  have h_unique (k : GL (Fin N) (LocField w)) (hk : k ∈ proIwahori) :
      ∃! c : C, (k * diagGL t)⁻¹ * (r c * diagGL t) ∈ proIwahori :=
    existsUnique_inv_mul_mem_proIwahori ht hr_mem hr hr_tri hk
  rw [heckeFun_iwahoriDoubleCoset_eq_card_smul hr_mem h_unique hx, h_card,
    Fintype.card_eq_nat_card, Complex.ofReal_natCast]

lemma coe_normAbsChar_locField (x : (LocField w)ˣ) :
  (normAbsChar x).val = ‖x.val‖ := by
  simp [normAbsChar, norm_locField_eq_q_zpow, ← card_ResField]; rfl

lemma heckeCoset_mulSingle_zero_eq (hϖ : v ϖ.val = exp (-1)) [IsSmoothRep ρ] [NeZero N] (h :
  x ∈ levelSpace ρ proIwahori) : let t := mulSingle 0 ϖ; t ∈ dominantTorus ∧ heckeCoset ρ proIwahori
    (diagGL t) x = (w.q : ℂ) ^ (N - 1) • compactMean ρ proIwahori (ρ (diagGL t) x) := by
  cases N <;> simp_all +decide [heckeCoset, dominantTorus, Monotone, norm_locField_eq_q_zpow,
    prod_filter, forall_fin_succ, Fintype.prod_prod_type, prod_univ_succ, univ_eq_empty]

/-- The g in `basicDoubleCoset` (the double coset of the j-th Hecke operator) whose lattice g𝒪^N
contains the first r basis vectors, i.e. the first r columns of g⁻¹ are integral. -/
def partialCosets r j := {g ∈ basicDoubleCoset (Fin N) w j | ∀ b a, b.val < r → v (g⁻¹ a b) ≤ 1}

variable (ρ) in
/-- The sum of ρ(g) over the lattices g𝒪^N of `partialCosets` r j: the operator T^r_j. -/
noncomputable def partialHecke r j := heckeFun ρ (Kw ..) ((partialCosets r j).indicator 1)

@[simp] lemma mul_mem_partialCosets_iff : (k ∈ blockParahoric (· + 1 - m) →
  (k * g ∈ partialCosets m j ↔ g ∈ partialCosets m j)) ∧
  (k ∈ Kw (Fin N) w → (g * k ∈ partialCosets m j ↔ g ∈ partialCosets m j)) := by
  have H g k l o (p : k ∈ blockParahoric (· + 1 - m)) (h : g ∈ @partialCosets _ _ _ w N m j) :
    _ * l ∈ partialCosets m j := ⟨mul_mul_mem_basicDoubleCoset h.1 p.1 o, fun b a c ↦
    sum_mem fun i _ ↦ mul_mem (o.isIntMatrix_inv ..)
    (sum_mem fun l _ ↦ (map_mul ..).trans_le (if e : _ then mul_le_one (h.2 l i e)
    (p.1.isIntMatrix_inv ..) else by grw [h.1.2.1]; simp [← lt_mul_exp_iff_le]; grind [inv_mem p]))⟩
  obtain _ := H (k * g) k⁻¹ 1, H (g * k) 1 k⁻¹, H g k 1, H g 1; aesop

lemma hasFiniteCosets_partialCosets : HasFiniteCosets (A := ℂ) (Kw (Fin N) w)
  ((partialCosets m j).indicator 1) := (isBiInvariant_basicDoubleCoset (A := ℂ) j).1.subset
  (by simp; grind [partialCosets])

/-- T⁰_j = T_j: with no condition on basis vectors (r = 0), the operator summing ρ over the
cosets of `partialCosets` is the j-th Hecke operator of GL_N(E_w). -/
lemma partialHecke_zero_eq_heckeGL : partialHecke ρ 0 j =
  heckeGL ρ j := by simp [partialHecke, partialCosets, heckeGL]

@[simp] lemma partialHecke_top_eq_zero : partialHecke ρ N (j + 1) = 0 :=
  finsum_eq_zero_of_forall_eq_zero (by
  simpa using fun _ ⟨a, b⟩ ↦ nomatch a.2.2 ▸ (mem_intGL_iff_det.1 (mem_intGL.2 ⟨a.1, by bound⟩)).2)

include hx

lemma partialHecke_mem_levelSpace : partialHecke ρ m j x ∈ levelSpace ρ (blockParahoric
  (· + 1 - m)) := by simp_all [partialHecke, heckeFun_mem_levelSpace hasFiniteCosets_partialCosets]

lemma partialHecke_zero_right : partialHecke ρ m 0 x =
  x := by erw [partialHecke, partialCosets, Set.sep_eq_self_iff_mem_true.2 fun _ h ↦ by
  bound [(mem_intGL_iff_det.2 ⟨h.1, h.2.2⟩).isIntMatrix_inv], heckeGL_zero hx]

include hϖ

/-- Let T^r_j be the Hecke operator of `partialCosets` r j, x fixed by GL_N(𝒪_w), b diagonal with ϖ
at index r (from 0), 1 elsewhere, and ψ linear, invariant under the k⁻¹ ∈ I₁ with k diagonal off row
r. Then q^(N−1−r) ψ(ρ(b)T^(r+1)_j x) = q^j ψ(T^r_(j+1) x − T^(r+1)_(j+1) x). -/
lemma partialHecke_hyperplane_count {W} [AddCommGroup W] [Module ℂ W] {ψ : V →ₗ[ℂ] W} (hψ : ∀ k,
  (∀ i ≠ r, ∀ l ≠ i, k.val i l = 0) → k⁻¹ ∈ proIwahori → ∀ z, ψ (ρ k⁻¹ z) = ψ z) j :
  (w.q ^ r.rev.val : ℂ) • ψ (ρ (diagGL (mulSingle r ϖ)) (partialHecke ρ (r + 1) j x)) =
  ψ ((w.q : ℂ) ^ j • (partialHecke ρ r (j + 1) x - partialHecke ρ (r + 1) (j + 1) x)) := by
  have I g : (diagGL (mulSingle r ϖ))⁻¹ * g ∈ partialCosets (r + 1) j ↔ g ∈ partialCosets r (j + 1)
    ∧ g.val.map residueOrZero r = 0 := by simp [partialCosets, basicDoubleCoset, diagGL, apply_ite,
                                          funext_iff, *, field, ← @lt_mul_exp_iff_le (exp 1 * _)]
                                          grind [@exp_le_exp ℤ _ 1 2]
  let S := Fintype.piFinset fun i ↦ ite (r < i) (@univ (ResField w) (.ofFinite _)) {ite (r = i) 1 0}
  choose n m b using fun u : _ → ResField w ↦ exists_proIwahori_coe_eq (of _) (fun i k ↦
    (ite (k ≤ i ∨ i ≠ r) (diagonal 1 i k) (u k).out).property) (by simp_all [le_of_lt, ne_of_gt])
  have A := apply_heckeFun (hasFiniteCosets_partialCosets (j := j) (m := r + 1)) (by simp) hx
  convert ← congr(ψ (∑ u ∈ S, $((A ((n u)⁻¹ * diagGL (mulSingle r ϖ))).2))).symm
  · simp +contextual [S, partialHecke, apply_ite card, prod_ite, card_ResField, filter_lt_eq_Ioi, *,
      eq_comm, tsub_add_eq_tsub_tsub_swap, ← cast_smul_eq_nsmul ℂ, Fintype.card_eq_nat_card]
  simp only [partialHecke, heckeFun, ← End.smul_def, finsum_smul', smul_assoc, ← sum_smul,
    ← finsum_sum_comm, smul_finsum, ← finsum_sub_distrib,
    fun_smul_left hasFiniteCosets_partialCosets, fun_smul_left (A _).1, implies_true]
  congr with g
  by_cases! h : g.out ∉ partialCosets r (j + 1)
  · simp only [Set.indicator, _root_.mul_inv_rev, inv_inv, mul_assoc, I,
      mul_mem_partialCosets_iff.1 (proIwahori_le_blockParahoric (by lia) (m _)), h, Units.val_mul,
      false_and, ↓reduceIte, sum_const_zero, End.smul_def, zero_smul, Pi.one_apply, ite_smul,
      one_smul, zero_sub, smul_neg, smul_ite, smul_zero, zero_eq_neg, ite_eq_right_iff,
      smul_eq_zero, pow_eq_zero_iff', Nat.cast_eq_zero, Ideal.absNorm_eq_zero_iff, ne_eq]
    grind [partialCosets]
  simp only [Set.indicator, _root_.mul_inv_rev, inv_inv, mul_assoc, I,
    mul_mem_partialCosets_iff.1 (proIwahori_le_blockParahoric (by lia) (m _)), h, Units.val_mul,
    true_and, Pi.one_apply, sum_boole, End.smul_def, ↓reduceIte, one_smul, ite_smul, zero_smul]
  have basic := h.1
  let L := residueKer (transposeGL g.out).val
  have residueEquivalence (level : ℕ) :
      g.out ∈ partialCosets level (j + 1) ↔
        ∀ u ∈ L, ∀ i : Fin N, i.val < level → u i = 0 := by
    let z : Matrix (Fin N) (Fin N) (LocField w) := diagonal fun i ↦ if i.val < level then 1 else 0
    have integral := v_mul_inv_le_one_iff (z := z) (transposeGL_mem_basicDoubleCoset.2 basic)
    simpa [z, L, partialCosets, basic, le_iff_mem_imp_mem, funext_iff, mulVec_diagonal,
      apply_ite, diagonal_apply, ite_apply, ← transpose_nonsing_inv] using integral
  have zeroBelow := (residueEquivalence r).1 h
  rw [residueEquivalence (r + 1), filter_congr (q := (· ∈ L)) fun u _ ↦ by
    simp only [map_residueOrZero_mul (m u).1.isIntMatrix basic.1, mul_apply_eq_vecMul,
      transposeGL, LinearMap.mem_ker, transpose_map, mulVecLin_transpose, LinearMap.flip_apply,
      vecMulBilin_apply, L]
    congr!
    ext
    simp only [b, ne_eq, diagonal_one', Matrix.one_apply, Matrix.map_apply, of_apply,
      not_true_eq_false, or_false, residueOrZero_coe, apply_ite (IsLocalRing.residue _),
      map_one, map_zero]
    split; exacts [show ite _ 1 0 = _ by grind, (u _).out_eq]] at *
  let p := L.dualRestrict (.proj r)
  simp_all only [Int.reduceNeg, exp_neg, mem_levelSpace, MonoidHom.one_apply, one_smul,
    Subtype.forall, ne_eq, inv_mem_iff, le_iff_lt_or_eq, diagonal_one', Matrix.one_apply,
    Set.indicator, Pi.one_apply, val_fin_lt, implies_true, Order.lt_add_one_iff, Fin.val_inj,
    or_imp, true_and, forall_eq]
  split
  · rename_i rowsZero
    have emptyRows : S.filter (· ∈ L) = ∅ := by
      apply filter_eq_empty_iff.2
      intro row member inKernel
      have pivot : row r = 1 := by
        simpa [S] using (Fintype.mem_piFinset.1 member) r
      exact one_ne_zero (pivot.symm.trans (rowsZero row inKernel))
    simp [emptyRows]
  simp only [sub_zero]
  have F : p ≠ 0 := by simp [*, p, DFunLike.ext_iff]
  have kernelDimension : finrank (ResField w) p.ker = j :=
    Nat.succ_injective ((p.finrank_ker_add_one_of_ne_zero F).trans
      (finrank_residueKer (transposeGL_mem_basicDoubleCoset.2 basic)))
  have fibreCount : Nat.card (p.toAddMonoidHom ⁻¹' {1}) = w.q ^ j := by
    rw [Nat.card_congr (p.toAddMonoidHom.fiberEquivKerOfSurjective (p.surjective F) 1)]
    exact (natCard_eq_pow_finrank (K := ResField w) (V := p.ker)).trans
      (by rw [card_ResField, kernelDimension])
  have memFibre (u : L) : u.val ∈ S ↔ u.val r = 1 := by
    rw [show u.val ∈ S ↔ ∀ i, u.val i ∈ ite (r < i) (@univ (ResField w) (.ofFinite _))
      {ite (r = i) 1 0} from
      Fintype.mem_piFinset]
    constructor
    · intro values
      simpa using values r
    · intro entry i
      by_cases above : r < i
      · simp [above]
      by_cases same : r = i
      · subst i
        simp [entry]
      have below : i < r := lt_of_le_of_ne (not_lt.mp above) (Ne.symm same)
      simp [above, same, zeroBelow u u.property i below]
  have countRows : #({u ∈ S | u ∈ L}) = w.q ^ j := by
    erw [← card_subtype, ← Nat.subtype_card _ (p := fun u : L ↦ u.val r = 1)
      (by simpa using memFibre), fibreCount]
  simp [countRows]

open Multiset

/-- Satake's formula, in stages: for an exponent (ξ, l), ξ = `torusChar` θ, y_i = θ_i(ϖ), x fixed by
GL_N(𝒪_w), r ≤ N, and T^r_j the Hecke operator of `partialCosets` r j, l(T^r_j x) =
q^(−j(j−1)/2) e_j(y_r, …, y_(N−1)) l(x). -/
lemma IsExponent.apply_partialHecke [IsSmoothRep ρ] {θ l} (hl :
  IsExponent (.of ρ) (torusChar θ) l) {r} (h : r ≤ N) : ∀ j, l (GRH.partialHecke
  ρ r j x) = esymm ((List.ofFn fun i ↦ (θ i ϖ).val).drop r) j / w.q ^ j.choose 2 * l x := by
  intro j
  induction h using decreasingInduction generalizing j with
  | self => cases j <;> simp [partialHecke_zero_right hx, esymm]
  | of_succ r h ih =>
    cases j with
    | zero => simp [partialHecke_zero_right hx, esymm]
    | succ j =>
      obtain _ := partialHecke_hyperplane_count hϖ hx ⟨r, h⟩
          (by bound [hl.apply_proIwahori]) j,
        hl.apply_monomial_translate hϖ (partialHecke_mem_levelSpace hx (m := r + 1)
          (j := j)) (·.1) 1 (t := mulSingle ⟨_, h⟩ ϖ) (by simp +decide [apply_ite, *]; lia)
      simp_all [List.drop_eq_getElem_cons, coe_normAbsChar_locField, norm_locField_eq_q_zpow,
        esymm, sum_map_mul_left, Nat.choose, ← cons_coe]
      grind [pow_ne_zero, cast_ne_zero, w.q_bounds]

/-- Duality of lattices. Let T^r_j sum over the cosets in `partialCosets` r j, x be GL_N(𝒪_w)-fixed,
r + i + j = N. Then T^r_j for the representation g ↦ ρ((gᵀ)⁻¹) sends x to ρ(diag(1_r,
ϖ⁻¹1_{N−r})) T^r_i x, with T^r_i taken for ρ. -/
lemma partialHecke_dual i (e : m + (i + j) = N) : partialHecke (ρ.comp invTransposeGL.toMonoidHom) m
  j x = ρ (diagGL (if ·.val < m then 1 else ϖ⁻¹)) (partialHecke ρ m i x) :=
  (heckeFun_comp _ (by simp [← mul_assoc]) hx hasFiniteCosets_partialCosets
  invTransposeGL.surjective invTransposeGL_mem_intGL (by tauto) fun g ↦ by
  subst e; have := g.det_ne_zero; simp [invTransposeGL, partialCosets, basicDoubleCoset, diagGL,
  apply_ite, *, prod_univ_add, field, ← g⁻¹.val_det_apply]; grind [le_of_lt, lt_mul_exp_iff_le
  one_ne_zero]).trans (apply_heckeFun hasFiniteCosets_partialCosets (by simp) hx _).2

end GRH
