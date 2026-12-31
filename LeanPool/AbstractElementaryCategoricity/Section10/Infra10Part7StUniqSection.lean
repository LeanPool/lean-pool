/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section10.Infra10Part7StUniqSupport

/-!
- result: Proposition 10.7 (Change of base for the geometry), converse
- source: source/openai-tex/build/sections/10-geometry.tex:355-357
- step: In particular D^K(x_j, Z) is determined by p₀ and tp(Z/M₀).
- note: a product over a λ₀-model is already a product inside any λ₀-section containing the base,
  the list and the witnessing models (aec.tex 4054: "These definitions do not depend on the
  section. Two sections lie in a third section of size λ₀, by the Löwenheim--Skolem axiom and
  coherence. The embeddings into that section preserve their types over M₀").
- excerpt: The base-change identity in Proposition 6.12 therefore says that $ x_{j}$ has product
  with Z over $ M_{0}.$ In particular $ D^{K} (x_{j},$ Z) is determined by $ p_{0}$ and $
  tp(Z/M_{0}).$
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- A product `u` over the λ₀-model `A` in `X` is a product inside a λ₀-section of `X`
containing `A`, `u`, and any further set `Ext` of size at most λ₀. -/
theorem infra_10_7_st_uniq_section (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) (hD0 : D.LamClosed) (hls0 : ls K ≤ D.lam0)
    (A X : Model K.τ) (fa : Language.Embedding K.τ D.M0.carrier A.carrier)
    (a : Language.Embedding K.τ A.carrier X.carrier) (_hA : K.Mem A) (hX : K.Mem X)
    (hfa : K.Strong fa) (ha : K.Strong a) (hAc : Model.card A = D.lam0)
    (u : List X.carrier) (hu : IsProductOverModel D fa a u) (Ext : Set X.carrier)
    (hExt : #Ext ≤ D.lam0) :
    ∃ (S : Model K.τ) (s : Language.Embedding K.τ S.carrier X.carrier)
      (a' : Language.Embedding K.τ A.carrier S.carrier) (u' : List S.carrier),
      K.Mem S ∧ K.Strong s ∧ K.Strong a' ∧ Model.card S = D.lam0 ∧ (∀ x, s (a' x) = a x) ∧
      u'.map s = u ∧ IsProductOverModel D fa a' u' ∧ ∀ y ∈ Ext, ∃ x, s x = y := by
  classical
  have hinf : aleph0 ≤ D.lam0 := hD0.1.le
  obtain ⟨hreal, hwit⟩ := hu
  choose M' k b hM' hk hb hM'c hkb hprev hout using hwit
  let T : Set X.carrier := ((Set.range a ∪ ⋃ i : ULift.{u} (Fin u.length),
    Set.range (k i.down)) ∪ {y | y ∈ u}) ∪ Ext
  have hU : #(⋃ i : ULift.{u} (Fin u.length), Set.range (k i.down)) ≤ D.lam0 := by
    refine (Cardinal.mk_iUnion_le _).trans ?_
    refine (mul_le_mul' (b := D.lam0) (d := D.lam0) ?_ ?_).trans
      (Cardinal.mul_eq_self hinf).le
    · exact Cardinal.mk_le_aleph0.trans hinf
    · exact ciSup_le' fun i => Cardinal.mk_range_le.trans (hM'c i.down).le
  have hT : #T ≤ D.lam0 := by
    refine (Cardinal.mk_union_le _ _).trans (Cardinal.add_le_of_le hinf ?_ hExt)
    refine (Cardinal.mk_union_le _ _).trans (Cardinal.add_le_of_le hinf ?_ ?_)
    · refine (Cardinal.mk_union_le _ _).trans (Cardinal.add_le_of_le hinf ?_ hU)
      exact Cardinal.mk_range_le.trans hAc.le
    · exact (List.finite_toSet u).mk_lt_aleph0.le.trans hinf
  have hXc : D.lam0 ≤ Model.card X := by
    rw [← hAc]; exact Cardinal.mk_le_of_injective a.injective
  obtain ⟨S, s, hS, hs, hSc, hcov⟩ := exists_strong_hull_exact_card K D.lam0 hls0 hinf X hX hXc
    T hT
  have ca : ∀ x, ∃ y, s y = a x := fun x => hcov _ (Or.inl (Or.inl (Or.inl ⟨x, rfl⟩)))
  have ck : ∀ i x, ∃ y, s y = k i x := fun i x =>
    hcov _ (Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨⟨i⟩, x, rfl⟩))))
  have cu : ∀ y ∈ u, ∃ x, s x = y := fun y hy => hcov _ (Or.inl (Or.inr hy))
  let a' := factorEmbedding a s ca
  have ha' : K.Strong a' := strongFactorEmbedding a s ha hs ca
  have has : ∀ x, s (a' x) = a x := fun x => congrArg (fun e => e x) (factorEmbedding_comp a s ca)
  let k' : ∀ i, Language.Embedding K.τ (M' i).carrier S.carrier := fun i =>
    factorEmbedding (k i) s (ck i)
  have hk' : ∀ i, K.Strong (k' i) := fun i => strongFactorEmbedding (k i) s (hk i) hs (ck i)
  have hks : ∀ i x, s (k' i x) = k i x := fun i x =>
    congrArg (fun e => e x) (factorEmbedding_comp (k i) s (ck i))
  let u' : List S.carrier := u.attach.map fun y => Classical.choose (cu y.val y.property)
  have hu'm : u'.map s = u := by
    simp only [u', List.map_map]
    conv_rhs => rw [← List.attach_map_subtype_val u]
    exact List.map_congr_left fun y _ => Classical.choose_spec (cu y.val y.property)
  have hlen : u'.length = u.length := by simp [u']
  have hget : ∀ (j : ℕ) (h1 : j < u'.length) (h2 : j < u.length), s u'[j] = u[j] := by
    intro j h1 h2
    have := List.getElem_of_eq hu'm (by simpa using h1)
    simpa using this
  refine ⟨S, s, a', u', hS, hs, ha', hSc, has, hu'm, ⟨?_, ?_⟩, fun y hy => hcov _ (Or.inr hy)⟩
  · intro x hx
    have hfa' : K.Strong (a'.comp fa) := K.strong_trans _ _ hfa ha'
    refine (D.realizes_strong hD (a'.comp fa) s hS hX hfa' hs x).mp ?_
    have h1 : s.comp (a'.comp fa) = a.comp fa := by ext m; simp [has]
    rw [h1]
    exact hreal (s x) (by rw [← hu'm]; exact List.mem_map_of_mem hx)
  · intro i
    let i' : Fin u.length := Fin.cast hlen i
    refine ⟨M' i', k' i', b i', hM' i', hk' i', hb i', hM'c i', ?_, ?_, ?_⟩
    · intro x; apply s.injective; rw [hks, has, hkb]
    · intro j hj
      obtain ⟨y, hy⟩ := hprev i' (Fin.cast hlen j) (Fin.lt_def.mpr (Fin.lt_def.mp hj))
      refine ⟨y, s.injective ?_⟩
      rw [hks, hy]
      simp only [List.get_eq_getElem, Fin.val_cast]
      exact (hget _ _ _).symm
    · intro y hy
      apply hout i' y
      have := congrArg s hy
      rw [hks] at this
      rw [this]
      simp only [List.get_eq_getElem]
      exact hget _ _ _

end
end AEC
