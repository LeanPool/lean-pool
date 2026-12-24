/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import Mathlib.ModelTheory.Ultraproducts
public import LeanPool.AbstractElementaryCategoricity.Section8.Lemma83GeneralStages
public import Mathlib.Order.Filter.Ultrafilter.Basic
public import LeanPool.AbstractElementaryCategoricity.Section8.ComponentwiseIso
public import LeanPool.AbstractElementaryCategoricity.Section8.TiedAlongGeneral

/-!
- result: Lemma 8.3 (The marked-pair template)
- source: source/openai-tex/build/sections/08-marked-increments.tex:132-139
- step: Evaluate the extracted term data on H: the homogeneous colours on H.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- A finite set of size at most `#α` maps strictly increasingly into `α`. -/
theorem Hull83.exists_strictMonoOn_finset {I α : Type u} [LinearOrder I] [LinearOrder α]
    [Nonempty α] (U : Finset I) (hU : (U.card : Cardinal.{u}) ≤ #α) :
    ∃ φ : I → α, StrictMonoOn φ U := by
  classical
  obtain ⟨p, hp⟩ := Cardinal.le_mk_iff_exists_set.1 hU
  obtain ⟨t, -, ht⟩ := Cardinal.mk_set_eq_nat_iff_finset.1 hp
  refine ⟨fun a => if h : a ∈ U then t.orderEmbOfFin ht ((U.orderIsoOfFin rfl).symm ⟨a, h⟩)
    else Classical.arbitrary α, ?_⟩
  intro a ha b hb hab
  have ha' : a ∈ U := ha
  have hb' : b ∈ U := hb
  simp only [ha', hb', ↓reduceDIte]
  exact (t.orderEmbOfFin ht).strictMono
    ((U.orderIsoOfFin rfl).symm.strictMono (show (⟨a, ha'⟩ : U) < ⟨b, hb'⟩ from hab))

/-- Bundles along a map strictly increasing on a finite set `U` are the bundles of the image. -/
theorem Hull83.bundleOf_comp_strictMonoOn {I α M : Type u} [LinearOrder I] [LinearOrder α]
    {r : ℕ} (base : α → Fin r → M) (φ : I → α) (U : Finset I) (hφ : StrictMonoOn φ U)
    (s : Finset I) (hs : s ⊆ U) {m : ℕ} (h : s.card = m) :
    ∃ h' : (s.image φ).card = m,
      Hull83.bundleOf (fun a => base (φ a)) s h = Hull83.bundleOf base (s.image φ) h' := by
  classical
  have hφs : StrictMonoOn φ s := hφ.mono (Finset.coe_subset.2 hs)
  have h' : (s.image φ).card = m := by rw [Finset.card_image_of_injOn hφs.injOn, h]
  refine ⟨h', ?_⟩
  have hf : (fun i => φ (s.orderEmbOfFin h i)) = (s.image φ).orderEmbOfFin h' := by
    apply Finset.orderEmbOfFin_unique h'
    · intro x
      exact Finset.mem_image_of_mem _ (s.orderEmbOfFin_mem h x)
    · intro x y hxy
      exact hφs (Finset.mem_coe.2 (s.orderEmbOfFin_mem h x))
        (Finset.mem_coe.2 (s.orderEmbOfFin_mem h y)) ((s.orderEmbOfFin h).strictMono hxy)
  funext p
  change base (φ (s.orderEmbOfFin h p.1)) p.2 = base ((s.image φ).orderEmbOfFin h' p.1) p.2
  rw [← hf]

/-- The homogeneous colours realized along one order `I`: an `SL.L`-structure with an
`I`-indexed sequence, injective in each slot, whose increasing bundles have the colours. -/
structure EvalOn83G {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W} {R : Set Cardinal.{u}}
    (SL : SampleLang83G W P R) (Hc : Hulls83G SL) (I : Type u) [LinearOrder I] : Type (u + 1) where
  /-- The carrier of the evaluation obtained on the given order. -/
  E : Type u
  /-- The expanded-language structure used by the evaluation. -/
  str : SL.L.Structure E
  /-- The evaluated sample block at each index of the given order. -/
  sq : I → Fin SL.r → E
  inj : ∀ i, Function.Injective fun a => sq a i
  ev : ∀ (m : ℕ) (hm : 0 < m) (s : Finset I) (h : s.card = m),
    @Hull83.tpCode SL.L E str _ (Hull83.bundleOf sq s h) = Hc.c m hm

/-- **Ehrenfeucht-Mostowski realization of the colours** (aec.tex 3360-3363): the ultraproduct,
over an ultrafilter on the finite subsets of `I` extending the cofinite cones, of actual homogeneous
admissible samples (`Hc.hc`) into which each finite `U ⊆ I` is mapped increasingly. Łoś's theorem
(Mathlib `Ultraproduct.realize_formula_cast`) gives every bundle the colour of the samples. -/
theorem evalOn83G_nonempty {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W} {R : Set Cardinal.{u}}
    (SL : SampleLang83G W P R) (Hc : Hulls83G SL) (I : Type u) [LinearOrder I] :
    Nonempty (EvalOn83G SL Hc I) := by
  classical
  have hU : ∀ U : Finset I, ∃ (Sm : Hull83.ColorSample (Hull83.TpColorB SL.L SL.r)) (M : Type u)
      (_ : SL.L.Structure M) (base : Sm.α → Fin SL.r → M) (φ : I → Sm.α),
      (∀ i, Function.Injective fun a => base a i) ∧
      (∀ (m : ℕ) (t : Finset Sm.α) (h : t.card = m),
        Sm.col m t = Hull83.tpCode (Hull83.bundleOf base t h)) ∧
      Hull83.Homog Sm (max U.card 2) Hc.c ∧ StrictMonoOn φ U ∧ Nonempty M := by
    intro U
    obtain ⟨Sm, ⟨M, inst, ⟨hAdm, -⟩, base, hinj, hcol⟩, hκ, hhom⟩ :=
      Hc.hc (max U.card 2) ((max U.card 2 : ℕ) : Cardinal.{u})
    have hne : Nonempty Sm.α := by
      rw [← Cardinal.mk_ne_zero_iff]
      intro h0
      rw [h0] at hκ
      have h1 : max U.card 2 ≤ 0 := by exact_mod_cast hκ
      omega
    obtain ⟨φ, hφ⟩ := Hull83.exists_strictMonoOn_finset U
      (le_trans (by exact_mod_cast le_max_left _ _) hκ)
    have hM : Nonempty M := by
      obtain ⟨μ, -, Sm', occ, -, -, -, -, -, -, -, ⟨cJ, -⟩, -⟩ := SL.expands M hAdm
      exact ⟨cJ (Classical.arbitrary _)⟩
    exact ⟨Sm, M, inst, base, φ, hinj, hcol, hhom, hφ, hM⟩
  choose Sm M inst base φ hinj hcol hhom hφ hne using hU
  let _i : ∀ U, SL.L.Structure (M U) := inst
  have _ne : ∀ U, Nonempty (M U) := hne
  let 𝒰 : Ultrafilter (Finset I) := Ultrafilter.of Filter.atTop
  have hev : ∀ s : Finset I, ∀ᶠ U in (𝒰 : Filter (Finset I)), s ⊆ U := fun s =>
    Ultrafilter.of_le _ (Filter.eventually_ge_atTop s)
  let sq : I → Fin SL.r → (𝒰 : Filter (Finset I)).Product M := fun a j =>
    ((fun U => base U (φ U a) j : ∀ U, M U) : (𝒰 : Filter (Finset I)).Product M)
  refine ⟨⟨(𝒰 : Filter (Finset I)).Product M, inferInstance, sq, ?_, ?_⟩⟩
  · intro j a a' h
    by_contra hne'
    have h2 := (Language.Ultraproduct.realize_formula_cast
      (Language.Term.equal (Language.Term.var 0) (Language.Term.var 1) : SL.L.Formula (Fin 2))
      ![fun U => base U (φ U a) j, fun U => base U (φ U a') j]).1 (by
        simp only [Language.Formula.realize_equal, Language.Term.realize_var]
        exact h)
    obtain ⟨U, hU1, hU2⟩ := (h2.and (hev {a, a'})).exists
    simp only [Language.Formula.realize_equal, Language.Term.realize_var] at hU1
    have h3 := hinj U j hU1
    exact hne' ((hφ U).injOn (Finset.mem_coe.2 (hU2 (by simp)))
      (Finset.mem_coe.2 (hU2 (by simp))) h3)
  · intro m hm s h
    ext ψ
    have key : ∀ᶠ U in (𝒰 : Filter (Finset I)),
        (ψ.Realize (fun p => base U (φ U (s.orderEmbOfFin h p.1)) p.2) ↔ ψ ∈ Hc.c m hm) := by
      filter_upwards [hev s] with U hsU
      obtain ⟨h', heq⟩ := Hull83.bundleOf_comp_strictMonoOn (base U) (φ U) U (hφ U) s hsU h
      have hmU : m ≤ max U.card 2 := by
        rw [← h]; exact le_trans (Finset.card_le_card hsU) (le_max_left _ _)
      rw [← hhom U m hm hmU _ h', hcol U m _ h', ← heq]
      exact Iff.rfl
    change ψ.Realize (fun p => (((fun U => base U (φ U (s.orderEmbOfFin h p.1)) p.2 : ∀ U, M U)) :
      (𝒰 : Filter (Finset I)).Product M)) ↔ ψ ∈ Hc.c m hm
    rw [Language.Ultraproduct.realize_formula_cast]
    constructor
    · intro hr
      by_contra hn
      obtain ⟨U, h1, h2⟩ := (hr.and key).exists
      exact hn (h2.1 h1)
    · intro hψ
      filter_upwards [key] with U hU
      exact hU.2 hψ

/-- English (Lemma 8.3 proof, aec.tex 3360-3363): "The finite-arity extraction used in Theorem 2.6
chooses compatible colors at all finite arities while retaining arbitrarily large homogeneous
samples. ... Let H be a well-order of a sufficiently closed input size λ, and evaluate the extracted
term data on H." The coherent colours of `Hc` are realized along every well-order `H` at a tail of
levels of `R` (Ehrenfeucht-Mostowski: every finite part is realized in an actual homogeneous
sample). REPAIR OF STUB DECOMPOSITION (Dec 9; not of the paper): first piece of
`infra_83_evaluate_on_H_general`. -/
theorem infra_83_eval_colours_general {K : AbstractElementaryClass.{u}}
    {S : SystemShape.{u}} (W : WorkingScheme K S)
    (P : StationaryPrescription K S W)
    (_hpack : IsWorkingPackage W) {DD : DistinguishedData W} (_harr : Section8Arrows W DD)
    (_hiso : P.CommutesWithIso)
    (_hTA : P.TiedAlongGeneral) (_hcompIso : ComponentwiseIso W)
    (_hElig : EligibleSubclass W.eligible W.eligible)
    (R : Set Cardinal.{u}) (hR : EligibleSubclass W.eligible R)
    (SL : SampleLang83G W P R) (Hc : Hulls83G SL) :
    Nonempty (EvalCol83G SL Hc) := by
  classical
  let T : Set Cardinal.{u} :=
    {μ | μ ∈ R ∧ ℵ₀ < μ ∧ SL.L.card < μ ∧ ∀ v, #(SL.fs.Lab v) < μ}
  have hT : Tail W.eligible T := by
    refine ⟨fun μ hμ => hR.1 hμ.1, fun κ => ?_⟩
    let κL : Cardinal.{u} := ⨆ v, #(SL.fs.Lab v)
    have hκL : ∀ v, #(SL.fs.Lab v) ≤ κL := fun v => le_ciSup Cardinal.bddAbove_of_small v
    obtain ⟨μ, hle, hμ⟩ := hR.2.1 (max κ (Order.succ (max ℵ₀ (max SL.L.card κL))))
    have h2 : Order.succ (max ℵ₀ (max SL.L.card κL)) ≤ μ := le_trans (le_max_right _ _) hle
    have h3 : max ℵ₀ (max SL.L.card κL) < μ :=
      lt_of_lt_of_le (Order.lt_succ_of_not_isMax (not_isMax _)) h2
    exact ⟨μ, le_trans (le_max_left _ _) hle, hμ, lt_of_le_of_lt (le_max_left _ _) h3,
      lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) h3,
      fun v => lt_of_le_of_lt (((hκL v).trans (le_max_right _ _)).trans (le_max_right _ _)) h3⟩
  let e : ∀ (I : Type u) [LinearOrder I], EvalOn83G SL Hc I := fun I _ =>
    Classical.choice (evalOn83G_nonempty SL Hc I)
  exact ⟨{
    T := T
    hT := hT
    hTEligible := by
      refine ⟨fun μ hμ => hR.1 hμ.1, hT.2, ⟨?_⟩⟩
      intro f hf hstrict
      have hsupR : sSup (Set.range f) ∈ R :=
        hR.2.2.sup f (fun n => (hf n).1) hstrict
      have h0le : f 0 ≤ sSup (Set.range f) :=
        le_csSup bddAbove_of_small (Set.mem_range_self 0)
      refine ⟨hsupR, ?_, ?_, ?_⟩
      · exact lt_of_lt_of_le (hf 0).2.1 h0le
      · exact lt_of_lt_of_le (hf 0).2.2.1 h0le
      · intro v
        exact lt_of_lt_of_le ((hf 0).2.2.2 v) h0le
    hTR := fun μ hμ => hμ.1
    hTL := fun μ hμ => hμ.2
    EH := fun I _ _ _ _ => (e I).E
    lstr := fun I _ _ _ _ => (e I).str
    seq := fun I _ _ _ _ => (e I).sq
    seq_inj := fun I _ _ _ _ => (e I).inj
    evaluates := fun I _ _ _ _ => (e I).ev
  }⟩

end
end AEC
