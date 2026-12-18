/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section10.SemProduct
public import LeanPool.AbstractElementaryCategoricity.Section10.ResultsSupport

/-!
- result: Definition 10.3 (products of copies of p₀)
- source: source/openai-tex/build/sections/10-geometry.tex:108-111
- step: products computed in a section are reflected to a smaller section (compose the witness map
  with the strong map).
- excerpt: aec.tex 3963 "These definitions do not depend on the section. Two sections lie in a
  third section of size \(λ_{0},\) by the Löwenheim--Skolem axiom and coherence. The embeddings
  into that section preserve their types over $ M_{0}.$"
- note: REPAIR OF STUB DECOMPOSITION (Dec 15): the reverse half of section independence, used by
  the product clause map_strong.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

theorem infra_10_3_sem_transfer_bwd (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (_hD0 : D.LamClosed) (hreal : D.RealizesStrong) :
    ∀ (S T : Model K.τ) (fS : Language.Embedding K.τ D.M0.carrier S.carrier)
      (a : Language.Embedding K.τ S.carrier T.carrier) (ys : List S.carrier),
      K.Mem S → K.Mem T → K.Strong fS → K.Strong a →
      D.SemProductIn T (a.comp fS) (ys.map a) → D.SemProductIn S fS ys := by
  intro S T fS a ys hS hT hfS ha hp
  suffices key : ∀ zs, D.SemProductIn T (a.comp fS) zs →
      ∀ ys : List S.carrier, ys.map a = zs → D.SemProductIn S fS ys from key _ hp ys rfl
  intro zs hz
  induction hz with
  | nil =>
    intro ys hys
    rw [List.map_eq_nil_iff] at hys
    subst hys
    exact .nil
  | single b hb =>
    intro ys hys
    rcases ys with _ | ⟨c, _ | ⟨c', t⟩⟩
    · simp at hys
    · simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hys
      subst hys
      exact .single c ((hreal S T fS a c hS hT hfS ha).mpr hb)
    · simp at hys
  | snoc zs z hzs hz hw ih =>
    intro ys hys
    obtain ⟨l1, l2, rfl, h1, h2⟩ := List.map_eq_append_iff.mp hys
    rcases l2 with _ | ⟨c, _ | ⟨c', t⟩⟩
    · simp at h2
    · simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at h2
      subst h2
      obtain ⟨W, h, B, d0, dW, hW, hB, hh, hd0, hdW, hBc, hcomm, hxs, hx⟩ := hw
      refine .snoc l1 c (ih l1 h1) ((hreal S T fS a c hS hT hfS ha).mpr hz)
        ⟨W, h.comp a, B, d0, dW, hW, hB, K.strong_trans _ _ ha hh, hd0, hdW, hBc, ?_, ?_, ?_⟩
      · rw [← hcomm]
        rfl
      · intro y hy
        exact hxs (a y) (by rw [← h1]; exact List.mem_map_of_mem hy)
      · intro d
        exact hx d
    · simp at h2

end
end AEC
