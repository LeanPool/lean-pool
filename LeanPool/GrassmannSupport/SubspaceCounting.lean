/-
Copyright (c) 2026 Linh V. H. Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Linh V. H. Le
-/

/- Modified by Lean Pool for its pinned Lean and Mathlib versions. -/

module

public import LeanPool.GrassmannSupport.GaussianBinomial
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.TypeStar
import Mathlib.Tactic.Lemma

/-!
# Counting finite-field subspaces by intersection dimension

Proves the finite-field subspace-counting identities over `V = (Fin n → K)` (`q = |K|`)
without quotient spaces or explicit bases, via a single double-counting theorem
`card_extSubspaces` for extensions `Y` of `U` disjoint from `E` modulo `U`:

* `card_subspaceOfDim` — `|Ω_k(V)| = [n choose k]_q` (Le, Section 2);
* `card_star` — every `d`-subspace star `{Y ∈ Ω_k(V) : A ≤ Y}` has size `[n - d choose k - d]_q`
  (Le, Section 2);
* `card_tail_slice` — the intersection-slice count
  `|{Y ∈ Ω_k(V) : A ≤ Y, dim(X ∩ Y) = s}| = C_{r, s}` (Le, Lemma 3, eq. (2));
* `exists_subspaceOfDim` — nonemptiness of `Ω_k(V)` for `k ≤ n`.
-/

@[expose] public section

namespace GrassmannMinSupport

/-! ## Tuple-Extension Machinery over a Finite Vector Space -/

/-- Adjoining a vector `w ∉ M` increases `finrank` by `1`. -/
private lemma finrank_sup_span_singleton {K W : Type*} [Field K] [AddCommGroup W] [Module K W]
    [FiniteDimensional K W] (M : Submodule K W) {w : W} (hw : w ∉ M) :
    Module.finrank K ↥(M ⊔ Submodule.span K ({w} : Set W)) = Module.finrank K ↥M + 1 := by
  have hw0 : w ≠ 0 := fun h => hw (h ▸ M.zero_mem)
  have hinf : M ⊓ Submodule.span K ({w} : Set W) = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    have hxM : x ∈ M := hx.1
    have hxw : x ∈ Submodule.span K ({w} : Set W) := hx.2
    rw [Submodule.mem_span_singleton] at hxw
    obtain ⟨c, rfl⟩ := hxw
    by_cases hc : c = 0
    · simp [hc]
    · exfalso
      apply hw
      have hsmul : c⁻¹ • (c • w) ∈ M := M.smul_mem c⁻¹ hxM
      rwa [inv_smul_smul₀ hc] at hsmul
  have h := Submodule.finrank_sup_add_finrank_inf_eq M (Submodule.span K ({w} : Set W))
  rw [hinf, finrank_bot, add_zero, finrank_span_singleton hw0] at h
  exact h

/-- Splitting the span of a `(t + 1)`-tuple into its `init` and `last` entry. -/
private lemma span_range_succ {K W : Type*} [Field K] [AddCommGroup W] [Module K W]
    {t : ℕ} (v : Fin (t + 1) → W) :
    Submodule.span K (Set.range v) =
      Submodule.span K (Set.range (Fin.init v)) ⊔ Submodule.span K ({v (Fin.last t)} : Set W) := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    refine Fin.lastCases ?_ ?_ i
    · exact Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _))
    · intro j
      exact Submodule.mem_sup_left (Submodule.subset_span ⟨j, rfl⟩)
  · refine sup_le (Submodule.span_mono ?_) ?_
    · rintro _ ⟨j, rfl⟩
      exact ⟨j.castSucc, rfl⟩
    · rw [Submodule.span_singleton_le_iff_mem]
      exact Submodule.subset_span ⟨Fin.last t, rfl⟩

/-- Ordered `t`-tuples `(v_0, …, v_{t-1})` in `W` where each entry lies outside the span of `E`
and the previous entries. -/
private def IsValidTuple {K W : Type*} [Field K] [AddCommGroup W] [Module K W]
    (E : Submodule K W) : (t : ℕ) → (Fin t → W) → Prop :=
  Nat.rec (fun _ => True) fun _ ih v =>
    ih (Fin.init v) ∧ v (Fin.last _) ∉ E ⊔ Submodule.span K (Set.range (Fin.init v))

private lemma finrank_sup_span_of_valid {K W : Type*} [Field K] [AddCommGroup W] [Module K W]
    [FiniteDimensional K W] (E : Submodule K W) {t : ℕ} {v : Fin t → W}
    (hv : IsValidTuple E t v) :
    Module.finrank K ↥(E ⊔ Submodule.span K (Set.range v)) = Module.finrank K ↥E + t := by
  induction t with
  | zero =>
    have hr : Set.range v = ∅ := Set.range_eq_empty_iff.mpr inferInstance
    rw [hr, Submodule.span_empty, sup_bot_eq, add_zero]
  | succ t ih =>
    rcases hv with ⟨hv_init, hv_last⟩
    rw [span_range_succ, ← sup_assoc, finrank_sup_span_singleton _ hv_last,
      ih hv_init, Nat.add_assoc]

private lemma card_validTuples {K W : Type*} [Field K] [Fintype K]
    [AddCommGroup W] [Module K W] [Finite W]
    (E : Submodule K W) (t : ℕ) :
    Nat.card { v : Fin t → W // IsValidTuple E t v } =
      (Finset.range t).prod
        (fun i => Fintype.card K ^ Module.finrank K W -
          Fintype.card K ^ (Module.finrank K ↥E + i)) := by
  classical
  let : Fintype W := Fintype.ofFinite W
  have : FiniteDimensional K W := Module.Finite.of_finite
  induction t with
  | zero =>
    simp only [Finset.range_zero, Finset.prod_empty]
    rw [Nat.card_eq_fintype_card, Fintype.card_eq_one_iff]
    refine ⟨⟨Fin.elim0, trivial⟩, fun ⟨v, _⟩ => Subtype.ext (funext fun i => i.elim0)⟩
  | succ t ih =>
    let e : { v : Fin (t + 1) → W // IsValidTuple E (t + 1) v } ≃
        Σ v₀ : { u : Fin t → W // IsValidTuple E t u },
          { w : W // w ∉ E ⊔ Submodule.span K (Set.range v₀.val) } :=
      { toFun := fun ⟨v, hv⟩ => ⟨⟨Fin.init v, hv.1⟩, ⟨v (Fin.last t), hv.2⟩⟩
        invFun := fun ⟨⟨v₀, hv₀⟩, ⟨w, hw⟩⟩ =>
          ⟨Fin.snoc (α := fun _ => W) v₀ w, by
            change IsValidTuple E t (Fin.init (Fin.snoc (α := fun _ => W) v₀ w)) ∧
              Fin.snoc (α := fun _ => W) v₀ w (Fin.last t) ∉
                E ⊔ Submodule.span K (Set.range (Fin.init (Fin.snoc (α := fun _ => W) v₀ w)))
            rw [Fin.init_snoc (α := fun _ => W) w v₀, Fin.snoc_last (α := fun _ => W) w v₀]
            exact ⟨hv₀, hw⟩⟩
        left_inv := fun ⟨v, _⟩ => Subtype.ext (Fin.snoc_init_self v)
        right_inv := fun ⟨⟨v₀, _⟩, ⟨w, _⟩⟩ => by
          have h1 : Fin.init (Fin.snoc (α := fun _ => W) v₀ w) = v₀ :=
            Fin.init_snoc (α := fun _ => W) w v₀
          have h2 : Fin.snoc (α := fun _ => W) v₀ w (Fin.last t) = w :=
            Fin.snoc_last (α := fun _ => W) w v₀
          refine Sigma.ext (Subtype.ext h1) ?_
          exact (Subtype.heq_iff_coe_eq (fun _ => by simp only [h1])).mpr h2 }
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_sigma]
    have hfiber : ∀ v₀ : { u : Fin t → W // IsValidTuple E t u },
        Fintype.card { w : W // w ∉ E ⊔ Submodule.span K (Set.range v₀.val) } =
          Fintype.card K ^ Module.finrank K W - Fintype.card K ^ (Module.finrank K ↥E + t) := by
      intro v₀
      let M := E ⊔ Submodule.span K (Set.range v₀.val)
      have hcompl := Fintype.card_subtype_compl (fun w : W => w ∈ M)
      have hW : Fintype.card W = Fintype.card K ^ Module.finrank K W :=
        Module.card_eq_pow_finrank
      have hM : Fintype.card { w : W // w ∈ M } = Fintype.card K ^ Module.finrank K ↥M :=
        Module.card_eq_pow_finrank
      have hdim : Module.finrank K ↥M = Module.finrank K ↥E + t :=
        finrank_sup_span_of_valid E v₀.property
      rw [hcompl, hW, hM, hdim]
    simp_rw [hfiber]
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card, ih,
      Finset.prod_range_succ]

private lemma validTuple_mono {K W : Type*} [Field K] [AddCommGroup W] [Module K W]
    {U E : Submodule K W} (hUE : U ≤ E) {t : ℕ} {v : Fin t → W} (hv : IsValidTuple E t v) :
    IsValidTuple U t v := by
  induction t with
  | zero => trivial
  | succ t ih =>
    rcases hv with ⟨hv_init, hv_last⟩
    exact ⟨ih hv_init, fun hmem => hv_last (sup_le_sup_right hUE _ hmem)⟩

private lemma inf_sup_span_eq_of_valid {K W : Type*} [Field K] [AddCommGroup W] [Module K W]
    {U E : Submodule K W} (hUE : U ≤ E) {t : ℕ} {v : Fin t → W} (hv : IsValidTuple E t v) :
    E ⊓ (U ⊔ Submodule.span K (Set.range v)) = U := by
  induction t with
  | zero =>
    have hr : Set.range v = ∅ := Set.range_eq_empty_iff.mpr inferInstance
    rw [hr, Submodule.span_empty, sup_bot_eq, inf_eq_right.mpr hUE]
  | succ t ih =>
    rcases hv with ⟨hv_init, hv_last⟩
    apply le_antisymm
    · intro x hx
      have hxE : x ∈ E := hx.1
      have hxU : x ∈ U ⊔ Submodule.span K (Set.range v) := hx.2
      rw [span_range_succ, ← sup_assoc] at hxU
      rw [Submodule.mem_sup] at hxU
      obtain ⟨y, hy, z, hz, rfl⟩ := hxU
      rw [Submodule.mem_span_singleton] at hz
      obtain ⟨c, rfl⟩ := hz
      by_cases hc : c = 0
      · simp only [hc, zero_smul, add_zero] at hxE ⊢
        rw [← ih hv_init]
        exact ⟨hxE, hy⟩
      · exfalso
        apply hv_last
        have h1 : y + c • v (Fin.last t) ∈ E ⊔ Submodule.span K (Set.range (Fin.init v)) :=
          Submodule.mem_sup_left hxE
        have h2 : y ∈ E ⊔ Submodule.span K (Set.range (Fin.init v)) :=
          sup_le_sup_right hUE _ hy
        have h3 : c • v (Fin.last t) ∈ E ⊔ Submodule.span K (Set.range (Fin.init v)) := by
          have hsub := (E ⊔ Submodule.span K (Set.range (Fin.init v))).sub_mem h1 h2
          simpa using hsub
        have h4 := (E ⊔ Submodule.span K (Set.range (Fin.init v))).smul_mem c⁻¹ h3
        rwa [inv_smul_smul₀ hc] at h4
    · exact le_inf hUE le_sup_left

private lemma validTuple_iff_mem_and_valid {K W : Type*} [Field K] [AddCommGroup W] [Module K W]
    [FiniteDimensional K W] {U E Y : Submodule K W} {t : ℕ}
    (hUE : U ≤ E) (hUY : U ≤ Y) (hEY : E ⊓ Y = U)
    (hdimY : Module.finrank K ↥Y = Module.finrank K ↥U + t) (v : Fin t → W) :
    (IsValidTuple E t v ∧ U ⊔ Submodule.span K (Set.range v) = Y) ↔
      ((∀ i, v i ∈ Y) ∧ IsValidTuple U t v) := by
  constructor
  · rintro ⟨hvE, hspan⟩
    refine ⟨fun i => ?_, validTuple_mono hUE hvE⟩
    rw [← hspan]
    exact Submodule.mem_sup_right (Submodule.subset_span ⟨i, rfl⟩)
  · rintro ⟨hvY, hvU⟩
    have hvE : IsValidTuple E t v := by
      clear hdimY
      induction t with
      | zero => trivial
      | succ t ih =>
        refine ⟨ih (Fin.init v) (fun j => hvY j.castSucc) hvU.1, fun hmem => hvU.2 ?_⟩
        rw [Submodule.mem_sup] at hmem
        obtain ⟨e, heE, s, hs, heq⟩ := hmem
        have hsY : s ∈ Y := by
          have hle : Submodule.span K (Set.range (Fin.init v)) ≤ Y := by
            rw [Submodule.span_le]
            rintro _ ⟨j, rfl⟩
            exact hvY j.castSucc
          exact hle hs
        have heY : e ∈ Y := by
          have hsub := Y.sub_mem (hvY (Fin.last t)) hsY
          rw [← heq] at hsub
          simpa using hsub
        have heU : e ∈ U := by
          rw [← hEY]
          exact ⟨heE, heY⟩
        rw [← heq]
        exact Submodule.add_mem_sup heU hs
    refine ⟨hvE, ?_⟩
    have hle : U ⊔ Submodule.span K (Set.range v) ≤ Y := by
      refine sup_le hUY ?_
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact hvY i
    have hdim : Module.finrank K ↥(U ⊔ Submodule.span K (Set.range v)) = Module.finrank K ↥Y := by
      rw [finrank_sup_span_of_valid U hvU, hdimY]
    exact Submodule.eq_of_le_of_finrank_eq hle hdim

private lemma isValidTuple_comap_iff {K W : Type*} [Field K] [AddCommGroup W] [Module K W]
    {U Y : Submodule K W} (hUY : U ≤ Y) {t : ℕ} (v : Fin t → ↥Y) :
    IsValidTuple (U.comap Y.subtype) t v ↔ IsValidTuple U t (fun i => (v i).val) := by
  induction t with
  | zero => exact Iff.rfl
  | succ t ih =>
    have hinit : Fin.init (fun i => (v i).val) = fun j => (Fin.init v j).val := rfl
    have hmem :
        v (Fin.last t) ∈ U.comap Y.subtype ⊔ Submodule.span K (Set.range (Fin.init v)) ↔
          (v (Fin.last t)).val ∈ U ⊔ Submodule.span K (Set.range (fun j =>
              (Fin.init v j).val)) := by
      have hmap_iff : ∀ (M : Submodule K ↥Y) (x : ↥Y), x ∈ M ↔ x.val ∈ M.map Y.subtype := by
        intro M x
        constructor
        · intro hx
          exact Submodule.mem_map_of_mem hx
        · rintro ⟨y, hyM, hyx⟩
          have : y = x := Subtype.val_injective hyx
          rwa [← this]
      rw [hmap_iff, Submodule.map_sup, Submodule.map_span]
      have hmap_comap : (U.comap Y.subtype).map Y.subtype = U := by
        rw [Submodule.map_comap_eq, Submodule.range_subtype, inf_eq_right.mpr hUY]
      have himg : Y.subtype '' Set.range (Fin.init v) =
          Set.range (fun j => (Fin.init v j).val) := by
        ext x
        simp
      rw [hmap_comap, himg]
    change (IsValidTuple (U.comap Y.subtype) t (Fin.init v) ∧
        v (Fin.last t) ∉ U.comap Y.subtype ⊔ Submodule.span K (Set.range (Fin.init v))) ↔
      (IsValidTuple U t (Fin.init (fun i => (v i).val)) ∧
        (v (Fin.last t)).val ∉ U ⊔ Submodule.span K (Set.range (Fin.init (fun i => (v i).val))))
    rw [hinit, ih (Fin.init v), hmem]

private lemma finrank_comap_subtype {K W : Type*} [Field K] [AddCommGroup W] [Module K W]
    {U Y : Submodule K W} (hUY : U ≤ Y) :
    Module.finrank K ↥(U.comap Y.subtype) = Module.finrank K ↥U := by
  let e : ↥(U.comap Y.subtype) ≃ₗ[K] ↥U :=
    { toFun := fun x => ⟨x.val.val, x.property⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun x => ⟨⟨x.val, hUY x.property⟩, x.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact e.finrank_eq

/-- Master double-counting theorem: over a finite `K`-vector space `W` of cardinality `q^n`
(`q = |K|`), for subspaces `U ≤ E ≤ W` and `t : ℕ` with `dim E + t ≤ dim W`, the number of
subspaces `Y ≤ W` satisfying `U ≤ Y`, `E ∩ Y = U`, and `dim Y = dim U + t` equals
`q^(t · (dim E - dim U)) · [dim W - dim E choose t]_q`. -/
private theorem card_extSubspaces {K W : Type*} [Field K] [Fintype K]
    [AddCommGroup W] [Module K W] [Finite W]
    (U E : Submodule K W) (hUE : U ≤ E) (t : ℕ)
    (ht : Module.finrank K ↥E + t ≤ Module.finrank K W) :
    Nat.card { Y : Submodule K W // U ≤ Y ∧ E ⊓ Y = U ∧
      Module.finrank K ↥Y = Module.finrank K ↥U + t } =
      Fintype.card K ^ (t * (Module.finrank K ↥E - Module.finrank K ↥U)) *
        gaussBinom (Fintype.card K) (Module.finrank K W - Module.finrank K ↥E) t := by
  classical
  let : Fintype W := Fintype.ofFinite W
  have : Finite (Submodule K W) := Finite.of_injective _ SetLike.coe_injective
  set q := Fintype.card K
  set n := Module.finrank K W
  set u := Module.finrank K ↥U
  set e := Module.finrank K ↥E
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  have hu_le_e : u ≤ e := Submodule.finrank_mono hUE
  let Ext := { Y : Submodule K W // U ≤ Y ∧ E ⊓ Y = U ∧ Module.finrank K ↥Y = u + t }
  let : Fintype Ext := Fintype.ofFinite _
  let toExt : { v : Fin t → W // IsValidTuple E t v } → Ext := fun ⟨v, hv⟩ =>
    ⟨U ⊔ Submodule.span K (Set.range v),
      le_sup_left,
      inf_sup_span_eq_of_valid hUE hv,
      finrank_sup_span_of_valid U (validTuple_mono hUE hv)⟩
  have hdouble :
      Nat.card { v : Fin t → W // IsValidTuple E t v } =
        Nat.card Ext * (Finset.range t).prod (fun i => q ^ (u + t) - q ^ (u + i)) := by
    rw [Nat.card_congr (Equiv.sigmaFiberEquiv toExt).symm, Nat.card_eq_fintype_card,
      Fintype.card_sigma]
    have hfiber : ∀ Y : Ext,
        Fintype.card { v : { v : Fin t → W // IsValidTuple E t v } // toExt v = Y } =
          (Finset.range t).prod (fun i => q ^ (u + t) - q ^ (u + i)) := by
      intro Y
      rw [← Nat.card_eq_fintype_card]
      let e0 : { v : { v : Fin t → W // IsValidTuple E t v } // toExt v = Y } ≃
          { v : Fin t → W // IsValidTuple E t v ∧ U ⊔ Submodule.span K (Set.range v) = Y.val } :=
        { toFun := fun ⟨⟨v, hv⟩, hY⟩ => ⟨v, hv, congrArg Subtype.val hY⟩
          invFun := fun ⟨v, hv, hY⟩ => ⟨⟨v, hv⟩, Subtype.ext hY⟩
          left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
          right_inv := fun ⟨_, _, _⟩ => rfl }
      let e1 : { v : Fin t → W // IsValidTuple E t v ∧
            U ⊔ Submodule.span K (Set.range v) = Y.val } ≃
          { v : Fin t → W // (∀ i, v i ∈ Y.val) ∧ IsValidTuple U t v } :=
        Equiv.subtypeEquivRight (fun v => validTuple_iff_mem_and_valid hUE Y.property.1
            Y.property.2.1 Y.property.2.2 v)
      let e2 : { v : Fin t → W // (∀ i, v i ∈ Y.val) ∧ IsValidTuple U t v } ≃
          { v : Fin t → ↥Y.val // IsValidTuple (U.comap Y.val.subtype) t v } :=
        { toFun := fun ⟨v, hvY, hvU⟩ =>
            ⟨fun i => ⟨v i, hvY i⟩, (isValidTuple_comap_iff Y.property.1 _).mpr hvU⟩
          invFun := fun ⟨v, hv⟩ =>
            ⟨fun i => (v i).val, fun i => (v i).property,
                (isValidTuple_comap_iff Y.property.1 v).mp hv⟩
          left_inv := fun ⟨_, _, _⟩ => rfl
          right_inv := fun ⟨_, _⟩ => rfl }
      rw [Nat.card_congr (e0.trans (e1.trans e2)), card_validTuples (U.comap Y.val.subtype) t,
        Y.property.2.2, finrank_comap_subtype Y.property.1]
    simp_rw [hfiber]
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card]
  rw [card_validTuples E t] at hdouble
  have hfac_lhs :
      (Finset.range t).prod (fun i => q ^ n - q ^ (e + i)) =
        q ^ (t * e) * (Finset.range t).prod (fun i => q ^ (n - e) - q ^ i) := by
    have hpow : q ^ (t * e) = (Finset.range t).prod (fun _ => q ^ e) := by
      rw [Finset.prod_const, Finset.card_range, ← pow_mul, mul_comm]
    rw [hpow, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i hi
    have hie : e + i ≤ n := by have := Finset.mem_range.mp hi; omega
    rw [Nat.mul_sub_left_distrib, ← pow_add, ← pow_add, Nat.add_sub_cancel' (by omega : e ≤ n)]
  have hfac_rhs :
      (Finset.range t).prod (fun i => q ^ (u + t) - q ^ (u + i)) =
        q ^ (t * u) * (Finset.range t).prod (fun i => q ^ t - q ^ i) := by
    have hpow : q ^ (t * u) = (Finset.range t).prod (fun _ => q ^ u) := by
      rw [Finset.prod_const, Finset.card_range, ← pow_mul, mul_comm]
    rw [hpow, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    rw [Nat.mul_sub_left_distrib, ← pow_add, ← pow_add]
  have hpos_factor : 0 < q ^ (t * u) * (Finset.range t).prod (fun i => q ^ t - q ^ i) := by
    apply Nat.mul_pos (Nat.pow_pos (by omega))
    have hprod_pos : ∀ m ≤ t, 0 < (Finset.range m).prod (fun i => q ^ t - q ^ i) := by
      intro m
      induction m with
      | zero => intro _; simp
      | succ m ih =>
        intro hm
        rw [Finset.prod_range_succ]
        apply Nat.mul_pos (ih (by omega))
        have hlt : q ^ m < q ^ t := Nat.pow_lt_pow_right (by omega) (by omega)
        omega
    exact hprod_pos t le_rfl
  have hpow_split : q ^ (t * e) = q ^ (t * (e - u)) * q ^ (t * u) := by
    rw [← pow_add, ← mul_add, Nat.sub_add_cancel hu_le_e]
  have heq :
      Nat.card Ext * (q ^ (t * u) * (Finset.range t).prod (fun i => q ^ t - q ^ i)) =
        q ^ (t * (e - u)) * gaussBinom q (n - e) t *
          (q ^ (t * u) * (Finset.range t).prod (fun i => q ^ t - q ^ i)) := by
    calc
      Nat.card Ext * (q ^ (t * u) * (Finset.range t).prod (fun i => q ^ t - q ^ i))
          = (Finset.range t).prod (fun i => q ^ n - q ^ (e + i)) := by
            rw [← hfac_rhs, ← hdouble]
      _ = q ^ (t * e) * (Finset.range t).prod (fun i => q ^ (n - e) - q ^ i) := hfac_lhs
      _ = q ^ (t * e) * (gaussBinom q (n - e) t *
            (Finset.range t).prod (fun i => q ^ t - q ^ i)) := by
            rw [← gaussBinom_mul_prod (by omega : 1 ≤ q) (by omega : t ≤ n - e)]
      _ = q ^ (t * (e - u)) * gaussBinom q (n - e) t *
            (q ^ (t * u) * (Finset.range t).prod (fun i => q ^ t - q ^ i)) := by
            rw [hpow_split]; ring
  exact Nat.eq_of_mul_eq_mul_right hpos_factor heq

/-! ## Consequences: `|Ω_k(V)|`, `d`-Stars, and Intersection Slices (Le, Lemma 3) -/

/-- Cardinality of `Ω_k(V)`: there are `[n choose k]_q` subspaces of dimension `k` in `𝔽_q^n`. -/
theorem card_subspaceOfDim (K : Type) [Field K] [Fintype K] {n k : ℕ}
    [Fintype (SubspaceOfDim K n k)] (hk : k ≤ n) :
    Fintype.card (SubspaceOfDim K n k) = gaussBinom (Fintype.card K) n k := by
  rw [← Nat.card_eq_fintype_card]
  let e : SubspaceOfDim K n k ≃
      { Y : Submodule K (Fin n → K) // (⊥ : Submodule K (Fin n → K)) ≤ Y ∧
        (⊥ : Submodule K (Fin n → K)) ⊓ Y = ⊥ ∧
        Module.finrank K ↥Y = Module.finrank K ↥(⊥ : Submodule K (Fin n → K)) + k } :=
    { toFun := fun ⟨Y, hY⟩ => ⟨Y, bot_le, bot_inf_eq Y, by simpa using hY⟩
      invFun := fun ⟨Y, _, _, hY⟩ => ⟨Y, by simpa using hY⟩
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨_, _, _, _⟩ => rfl }
  rw [Nat.card_congr e]
  have h := card_extSubspaces (⊥ : Submodule K (Fin n → K)) ⊥ le_rfl k (by
    rw [finrank_bot, zero_add, Module.finrank_fin_fun]; exact hk)
  simpa [finrank_bot, Module.finrank_fin_fun] using h

/-- For `k ≤ n`, `Ω_k(V)` is nonempty. -/
theorem exists_subspaceOfDim (K : Type) [Field K] [Finite K] {n k : ℕ} (hk : k ≤ n) :
    Nonempty (SubspaceOfDim K n k) := by
  classical
  let : Fintype K := Fintype.ofFinite K
  have : Finite (Submodule K (Fin n → K)) := Finite.of_injective _ SetLike.coe_injective
  let : Fintype (SubspaceOfDim K n k) := Fintype.ofFinite _
  rw [← Fintype.card_pos_iff, card_subspaceOfDim K hk]
  exact gaussBinom_pos (Fintype.card K) hk

/-- Every `d`-subspace star `S_A = {Y ∈ Ω_k(V) : A ≤ Y}` has size `[n - d choose k - d]_q`. -/
theorem card_star {K : Type} [Field K] [Fintype K] {n k d : ℕ}
    (hd : d ≤ k) (hk : k ≤ n) (A : SubspaceOfDim K n d)
    [Fintype { Y : SubspaceOfDim K n k // A.val ≤ Y.val }] :
    Fintype.card { Y : SubspaceOfDim K n k // A.val ≤ Y.val } =
      gaussBinom (Fintype.card K) (n - d) (k - d) := by
  rw [← Nat.card_eq_fintype_card]
  let e : { Y : SubspaceOfDim K n k // A.val ≤ Y.val } ≃
      { Y : Submodule K (Fin n → K) // A.val ≤ Y ∧ A.val ⊓ Y = A.val ∧
        Module.finrank K ↥Y = Module.finrank K ↥A.val + (k - d) } :=
    { toFun := fun ⟨⟨Y, hY⟩, hAY⟩ =>
        ⟨Y, hAY, inf_eq_left.mpr hAY, by rw [hY, A.property]; omega⟩
      invFun := fun ⟨Y, hAY, _, hY⟩ =>
        ⟨⟨Y, by rw [hY, A.property]; omega⟩, hAY⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      right_inv := fun ⟨_, _, _, _⟩ => rfl }
  rw [Nat.card_congr e]
  have h := card_extSubspaces A.val A.val le_rfl (k - d) (by
    rw [A.property, Module.finrank_fin_fun]; omega)
  simpa [A.property, Module.finrank_fin_fun] using h

/-- Le, Lemma 3 (Subspace-intersection count): for `n ≥ 2k`, `d < k`, a fixed
`k`-subspace `X`, and a fixed `d`-subspace `A` with `r = dim (A ∩ X) < d`, the number of
`k`-subspaces `Y` satisfying `A ≤ Y` and `dim (X ∩ Y) = s` (`r ≤ s < d`) equals
`tailCount |K| n k d r s`. -/
theorem card_tail_slice {K : Type} [Field K] [Fintype K] {n k d r s : ℕ}
    (hn : 2 * k ≤ n) (hd : d < k)
    (X : SubspaceOfDim K n k) (A : SubspaceOfDim K n d)
    (hr : Module.finrank K ↥(A.val ⊓ X.val) = r) (hrd : r < d)
    (hrs : r ≤ s) (hsd : s < d)
    [Fintype { Y : SubspaceOfDim K n k // A.val ≤ Y.val ∧ Module.finrank K ↥(X.val ⊓ Y.val) = s }] :
    Fintype.card { Y : SubspaceOfDim K n k // A.val ≤ Y.val ∧ Module.finrank K ↥(X.val ⊓ Y.val) =
        s } =
      tailCount (Fintype.card K) n k d r s := by
  classical
  rw [← Nat.card_eq_fintype_card]
  have : Finite (Submodule K (Fin n → K)) := Finite.of_injective _ SetLike.coe_injective
  let InterType := { I : Submodule K (Fin n → K) //
    A.val ⊓ X.val ≤ I ∧ I ≤ X.val ∧ Module.finrank K ↥I = s }
  let : Fintype InterType := Fintype.ofFinite _
  let toInter :
      { Y : SubspaceOfDim K n k // A.val ≤ Y.val ∧ Module.finrank K ↥(X.val ⊓ Y.val) = s } →
      InterType := fun ⟨Y, hAY, hdim⟩ =>
    ⟨X.val ⊓ Y.val, le_inf inf_le_right (inf_le_left.trans hAY), inf_le_left, hdim⟩
  let : ∀ I : InterType,
      Fintype { Y : { Y : SubspaceOfDim K n k // A.val ≤ Y.val ∧ Module.finrank K ↥(X.val ⊓ Y.val) =
          s } //
        toInter Y = I } :=
    fun _ => Fintype.ofFinite _
  rw [Nat.card_congr (Equiv.sigmaFiberEquiv toInter).symm, Nat.card_eq_fintype_card,
    Fintype.card_sigma]
  have hfiber_equiv : ∀ I : InterType,
      Fintype.card { Y : { Y : SubspaceOfDim K n k // A.val ≤ Y.val ∧
          Module.finrank K ↥(X.val ⊓ Y.val) =
        s } //
          toInter Y = I } =
        Nat.card { Y : SubspaceOfDim K n k // A.val ≤ Y.val ∧ X.val ⊓ Y.val = I.val } := by
    intro I
    rw [← Nat.card_eq_fintype_card]
    let eF :
        { Y : { Y : SubspaceOfDim K n k // A.val ≤ Y.val ∧ Module.finrank K ↥(X.val ⊓ Y.val) =
            s } //
            toInter Y = I } ≃
        { Y : SubspaceOfDim K n k // A.val ≤ Y.val ∧ X.val ⊓ Y.val = I.val } :=
      { toFun := fun ⟨⟨Y, hAY, _⟩, hI⟩ => ⟨Y, hAY, congrArg Subtype.val hI⟩
        invFun := fun ⟨Y, hAY, hI⟩ => ⟨⟨Y, hAY, hI.symm ▸ I.property.2.2⟩, Subtype.ext hI⟩
        left_inv := fun ⟨⟨_, _, _⟩, _⟩ => rfl
        right_inv := fun ⟨_, _, _⟩ => rfl }
    exact Nat.card_congr eF
  simp_rw [hfiber_equiv]
  have hcard_Inter : Fintype.card InterType = gaussBinom (Fintype.card K) (k - r) (s - r) := by
    rw [← Nat.card_eq_fintype_card]
    let U₀ : Submodule K ↥X.val := (A.val ⊓ X.val).comap X.val.subtype
    have hU₀_dim : Module.finrank K ↥U₀ = r := by
      rw [finrank_comap_subtype inf_le_right, hr]
    let eI : InterType ≃
        { J : Submodule K ↥X.val // U₀ ≤ J ∧ U₀ ⊓ J = U₀ ∧
          Module.finrank K ↥J = Module.finrank K ↥U₀ + (s - r) } :=
      { toFun := fun ⟨I, h1, h2, h3⟩ =>
          ⟨I.comap X.val.subtype,
            Submodule.comap_mono h1,
            inf_eq_left.mpr (Submodule.comap_mono h1),
            by rw [finrank_comap_subtype h2, hU₀_dim, h3]; omega⟩
        invFun := fun ⟨J, h1, _, h3⟩ =>
          ⟨J.map X.val.subtype,
            by
              have hm : U₀.map X.val.subtype ≤ J.map X.val.subtype := Submodule.map_mono h1
              rwa [Submodule.map_comap_eq, Submodule.range_subtype,
                inf_eq_right.mpr inf_le_right] at hm,
            by
              intro y hy
              rcases Submodule.mem_map.mp hy with ⟨x, _, rfl⟩
              exact x.property,
            by
              have heq : (J.map X.val.subtype).comap X.val.subtype = J :=
                Submodule.comap_map_eq_of_injective Subtype.val_injective J
              have hle : J.map X.val.subtype ≤ X.val := by
                intro y hy
                rcases Submodule.mem_map.mp hy with ⟨x, _, rfl⟩
                exact x.property
              have hdim := finrank_comap_subtype hle
              rw [heq] at hdim
              rw [← hdim, h3, hU₀_dim]
              omega⟩
        left_inv := fun ⟨I, _, h2, _⟩ => by
          apply Subtype.ext
          dsimp only
          rw [Submodule.map_comap_eq, Submodule.range_subtype, inf_eq_right.mpr h2]
        right_inv := fun ⟨J, _, _, _⟩ => by
          apply Subtype.ext
          dsimp only
          exact Submodule.comap_map_eq_of_injective Subtype.val_injective J }
    rw [Nat.card_congr eI]
    have h := card_extSubspaces U₀ U₀ le_rfl (s - r) (by
      rw [hU₀_dim, X.property]; omega)
    simpa [hU₀_dim, X.property] using h
  by_cases hsm : s ≤ k - d + r
  · have hfiber : ∀ I : InterType,
        Nat.card { Y : SubspaceOfDim K n k // A.val ≤ Y.val ∧ X.val ⊓ Y.val = I.val } =
          Fintype.card K ^ ((k - s) * (k - d + r - s)) *
            gaussBinom (Fintype.card K) (n - k - d + r) (k - d + r - s) := by
      intro I
      let U := A.val ⊔ I.val
      let E := A.val ⊔ X.val
      have hUE : U ≤ E := sup_le_sup_left I.property.2.1 A.val
      have hAI : A.val ⊓ I.val = A.val ⊓ X.val := by
        apply le_antisymm
        · exact inf_le_inf_left A.val I.property.2.1
        · exact le_inf inf_le_left I.property.1
      have hU_dim : Module.finrank K ↥U = d + s - r := by
        have h := Submodule.finrank_sup_add_finrank_inf_eq A.val I.val
        rw [hAI, A.property, I.property.2.2, hr] at h
        dsimp only [U]
        omega
      have hE_dim : Module.finrank K ↥E = d + k - r := by
        have h := Submodule.finrank_sup_add_finrank_inf_eq A.val X.val
        rw [A.property, X.property, hr] at h
        dsimp only [E]
        omega
      have hUX : U ⊓ X.val = I.val := by
        apply le_antisymm
        · intro u hu
          have huU : u ∈ U := hu.1
          have huX : u ∈ X.val := hu.2
          rw [Submodule.mem_sup] at huU
          obtain ⟨a, haA, xI, hxI, rfl⟩ := huU
          have haX : a ∈ X.val := by
            have hsub := X.val.sub_mem huX (I.property.2.1 hxI)
            simpa using hsub
          have haI : a ∈ I.val := I.property.1 ⟨haA, haX⟩
          exact I.val.add_mem haI hxI
        · exact le_inf le_sup_right I.property.2.1
      have hiff : ∀ Y : Submodule K (Fin n → K),
          (A.val ≤ Y ∧ X.val ⊓ Y = I.val) ↔ (U ≤ Y ∧ E ⊓ Y = U) := by
        intro Y
        constructor
        · rintro ⟨hAY, hXY⟩
          have hUY : U ≤ Y := sup_le hAY (hXY ▸ inf_le_right)
          refine ⟨hUY, le_antisymm ?_ (le_inf hUE hUY)⟩
          intro y hy
          have hyE : y ∈ E := hy.1
          have hyY : y ∈ Y := hy.2
          rw [Submodule.mem_sup] at hyE
          obtain ⟨a, haA, x, hxX, rfl⟩ := hyE
          have hxY : x ∈ Y := by
            have hsub := Y.sub_mem hyY (hAY haA)
            simpa using hsub
          have hxI : x ∈ I.val := hXY ▸ ⟨hxX, hxY⟩
          exact Submodule.add_mem_sup haA hxI
        · rintro ⟨hUY, hEY⟩
          refine ⟨le_sup_left.trans hUY, ?_⟩
          calc
            X.val ⊓ Y = (X.val ⊓ E) ⊓ Y := by
              rw [show X.val ⊓ E = X.val from inf_eq_left.mpr le_sup_right]
            _ = X.val ⊓ (E ⊓ Y) := inf_assoc X.val E Y
            _ = U ⊓ X.val := by rw [hEY, inf_comm]
            _ = I.val := hUX
      let t := k - d + r - s
      let eY : { Y : SubspaceOfDim K n k // A.val ≤ Y.val ∧ X.val ⊓ Y.val = I.val } ≃
          { Y : Submodule K (Fin n → K) // U ≤ Y ∧ E ⊓ Y = U ∧
            Module.finrank K ↥Y = Module.finrank K ↥U + t } :=
        { toFun := fun ⟨⟨Y, hY⟩, hcond⟩ =>
            ⟨Y, (hiff Y).mp hcond |>.1, (hiff Y).mp hcond |>.2, by rw [hY, hU_dim]; omega⟩
          invFun := fun ⟨Y, hUY, hEY, hY⟩ =>
            ⟨⟨Y, by rw [hY, hU_dim]; omega⟩, (hiff Y).mpr ⟨hUY, hEY⟩⟩
          left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
          right_inv := fun ⟨_, _, _, _⟩ => rfl }
      rw [Nat.card_congr eY]
      have h := card_extSubspaces U E hUE t (by
        rw [hE_dim, Module.finrank_fin_fun]; omega)
      rw [h, hE_dim, hU_dim, Module.finrank_fin_fun]
      have hexp : t * (d + k - r - (d + s - r)) = (k - s) * (k - d + r - s) := by
        have h1 : d + k - r - (d + s - r) = k - s := by omega
        rw [h1, mul_comm]
      have hsub : n - (d + k - r) = n - k - d + r := by omega
      rw [hexp, hsub]
    simp_rw [hfiber, Finset.sum_const, Finset.card_univ, smul_eq_mul, hcard_Inter]
    have hcond : r ≤ s ∧ s ≤ k - d + r := ⟨hrs, hsm⟩
    simp only [tailCount, hcond, and_self, ↓reduceIte]
    ring
  · have hzero : ∀ I : InterType,
        Nat.card { Y : SubspaceOfDim K n k // A.val ≤ Y.val ∧ X.val ⊓ Y.val = I.val } = 0 := by
      intro I
      let : Fintype { Y : SubspaceOfDim K n k // A.val ≤ Y.val ∧ X.val ⊓ Y.val = I.val } :=
          Fintype.ofFinite _
      rw [Nat.card_eq_fintype_card, Fintype.card_eq_zero_iff]
      refine ⟨fun ⟨Y, hAY, hXY⟩ => ?_⟩
      have hAI : A.val ⊓ I.val = A.val ⊓ X.val :=
        le_antisymm (inf_le_inf_left A.val I.property.2.1) (le_inf inf_le_left I.property.1)
      have hU_dim : Module.finrank K ↥(A.val ⊔ I.val) = d + s - r := by
        have h := Submodule.finrank_sup_add_finrank_inf_eq A.val I.val
        rw [hAI, A.property, I.property.2.2, hr] at h
        omega
      have hle : A.val ⊔ I.val ≤ Y.val := sup_le hAY (hXY ▸ inf_le_right)
      have hdim_le : Module.finrank K ↥(A.val ⊔ I.val) ≤ Module.finrank K ↥Y.val :=
        Submodule.finrank_mono hle
      rw [hU_dim, Y.property] at hdim_le
      omega
    simp_rw [hzero, Finset.sum_const_zero]
    simp [tailCount, hsm]

end GrassmannMinSupport
