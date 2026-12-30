/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section7.ChainEngine

/-!
- result: Claim 11.10, internal lemma
- source: source/openai-tex/build/sections/11-geometric-systems.tex:620-643
- step: the transfinite recursion along a branch: the coherent-chain engine with associativity
  required only for composable arrows.
- excerpt: aec.tex 4494 "Build a tree of extensions of X at level µ. ... At limit nodes take unions
  along the branch."
- note: copy (Dec 14) of `infra_78_coherent_chain_engine` (AEC/Section7/ChainEngine.lean, same
  recursion `infra78Engine`, same proof), REPAIR OF STUB DECOMPOSITION for
  `infra_11_10_tb_branch`. The only change is that associativity `hassoc` is assumed only for
  composable arrows (`Arr s t f → Arr t u g → Arr u v h → ...`). The stages of a branch are
  `TbStage` values and the arrows are tagged with their end stages (`Option (Σ ...)`, with `none`
  the identity), so composition is only meaningful on composable pairs. The original asks for
  associativity of all maps, which fails off-domain (handoff of Dec 14).
-/

@[expose] public section


namespace AEC

section
variable {ι : Type*} [LinearOrder ι] [WellFoundedLT ι]
variable {S M : Type*}
variable (s0 : S) (idM : M) (compM : M → M → M) (sop : ι → S → S × M)
    (lop : (k : ι) → (Set.Iio k → S) → (Set.Iio k → Set.Iio k → M) → S × (Set.Iio k → M))

/-- **Generic coherent-chain engine.** From a successor operator `sop` and a limit operator
`lop` (each producing valid arrows when fed a valid chain; `lop` only at limit indices),
well-founded recursion yields a
total chain of stages with arrows for all `i ≤ k`, satisfying the arrow, identity and
composition laws, and computed by `sop` at successors and by `lop` at limits. Stages and maps
are non-dependent data (`S`, `M`), so no casts are needed. -/
theorem infra_11_10_tb_engine (Arr : S → S → M → Prop)
    (hArrId : ∀ s, Arr s s idM)
    (hArrComp : ∀ {s t u : S} {f g : M}, Arr s t f → Arr t u g → Arr s u (compM f g))
    (hidr : ∀ f, compM f idM = f)
    (hassoc : ∀ {s t u v : S} {f g h : M}, Arr s t f → Arr t u g → Arr u v h →
      compM (compM f g) h = compM f (compM g h))
    (hsop : ∀ β s, Arr s (sop β s).1 (sop β s).2)
    (hlop : ∀ (k : ι), ¬ IsMin k → (¬ ∃ β, β ⋖ k) →
      ∀ (cf : Set.Iio k → S) (mf : Set.Iio k → Set.Iio k → M),
      (∀ i j, i ≤ j → Arr (cf i) (cf j) (mf i j)) → (∀ i, mf i i = idM) →
      (∀ i j l, i ≤ j → j ≤ l → mf i l = compM (mf i j) (mf j l)) →
      (∀ j, Arr (cf j) (lop k cf mf).1 ((lop k cf mf).2 j)) ∧
      (∀ i j, i ≤ j → compM (mf i j) ((lop k cf mf).2 j) = (lop k cf mf).2 i)) :
    (∀ i k, i ≤ k → Arr (infra78EngineObj s0 idM compM sop lop i)
      (infra78EngineObj s0 idM compM sop lop k) (infra78EngineMap s0 idM compM sop lop i k)) ∧
    (∀ k, infra78EngineMap s0 idM compM sop lop k k = idM) ∧
    (∀ i j k, i ≤ j → j ≤ k → infra78EngineMap s0 idM compM sop lop i k =
      compM (infra78EngineMap s0 idM compM sop lop i j)
        (infra78EngineMap s0 idM compM sop lop j k)) := by
  set c := infra78EngineObj s0 idM compM sop lop with hc
  set m := infra78EngineMap s0 idM compM sop lop with hm
  have key : ∀ k, (∀ i, i ≤ k → Arr (c i) (c k) (m i k)) ∧ m k k = idM ∧
      (∀ i j, i ≤ j → j ≤ k → m i k = compM (m i j) (m j k)) := by
    intro k
    induction k using WellFoundedLT.induction with
    | _ k IH =>
    by_cases hs : ∃ β, β ⋖ k
    · obtain ⟨β, hβ⟩ := hs
      obtain ⟨hck, hmk⟩ := infra_78_engine_succ_eq s0 idM compM sop lop hβ
      simp only [← hc, ← hm] at hck hmk
      have hle : ∀ i, i < k → i ≤ β := fun i hi => hβ.le_of_lt hi
      have hkk : m k k = idM := by rw [hmk]; simp
      refine ⟨fun i hi => ?_, hkk, fun i j hij hjk => ?_⟩
      · rcases hi.lt_or_eq with hi | rfl
        · rw [hmk, ite_eq_left hi, hck]
          exact hArrComp ((IH β hβ.lt).1 i (hle i hi)) (hsop _ _)
        · rw [hkk]; exact hArrId _
      · rcases hjk.lt_or_eq with hjk | rfl
        · rw [hmk i, hmk j, ite_eq_left (hij.trans_lt hjk), ite_eq_left hjk,
            (IH β hβ.lt).2.2 i j hij (hle j hjk),
            hassoc ((IH j ((hle j hjk).trans_lt hβ.lt)).1 i hij) ((IH β hβ.lt).1 j (hle j hjk))
              (hsop β (c β))]
        · rw [hkk, hidr]
    by_cases hmin : IsMin k
    · obtain ⟨hck, hmk⟩ := infra_78_engine_min_eq s0 idM compM sop lop hmin
      simp only [← hc, ← hm] at hck hmk
      have hkk : m k k = idM := hmk k
      refine ⟨fun i hi => ?_, hkk, fun i j hij hjk => ?_⟩
      · obtain rfl := le_antisymm hi (hmin hi); rw [hkk]; exact hArrId _
      · obtain rfl := le_antisymm hjk (hmin hjk)
        rw [hkk, hidr]
    obtain ⟨hck, hmk⟩ := infra_78_engine_lim_eq s0 idM compM sop lop hmin hs
    simp only [← hc, ← hm] at hck hmk
    have hkk : m k k = idM := by rw [hmk]; simp
    obtain ⟨hA, hC⟩ := hlop k hmin hs (fun j => c j.val) (fun i j => m i.val j.val)
      (fun i j hij => (IH j.val j.property).1 i.val hij) (fun i => (IH i.val i.property).2.1)
      (fun i j l hij hjl => (IH l.val l.property).2.2 i.val j.val hij hjl)
    refine ⟨fun i hi => ?_, hkk, fun i j hij hjk => ?_⟩
    · rcases hi.lt_or_eq with hi | rfl
      · rw [hmk, dite_eq_left hi, hck]; exact hA ⟨i, hi⟩
      · rw [hkk]; exact hArrId _
    · rcases hjk.lt_or_eq with hjk | rfl
      · rw [hmk i, hmk j, dite_eq_left (hij.trans_lt hjk), dite_eq_left hjk]
        exact (hC ⟨i, hij.trans_lt hjk⟩ ⟨j, hjk⟩ hij).symm
      · rw [hkk, hidr]
  exact ⟨fun i k hik => (key k).1 i hik, fun k => (key k).2.1,
    fun i j k hij hjk => (key k).2.2 i j hij hjk⟩

end

end AEC
