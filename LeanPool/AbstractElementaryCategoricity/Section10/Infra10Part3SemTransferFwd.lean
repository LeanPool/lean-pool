/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section10.SemProduct
public import LeanPool.AbstractElementaryCategoricity.Section10.ResultsSupport
public import LeanPool.AbstractElementaryCategoricity.Section10.Infra10Part7StUniqSupport

/-!
- result: Definition 10.3 (products of copies of p₀)
- source: source/openai-tex/build/sections/10-geometry.tex:108-111
- step: products computed in a size-λ₀ section are preserved by a strong map into a larger size-λ₀
  section (amalgamate the witness amalgam with the larger section at λ₀).
- excerpt: aec.tex 3963 "These definitions do not depend on the section. Two sections lie in a
  third section of size \(λ_{0},\) by the Löwenheim--Skolem axiom and coherence. The embeddings
  into that section preserve their types over $ M_{0}.$"
- note: REPAIR OF STUB DECOMPOSITION (Dec 15): the forward half of section independence, used by
  the product clauses map_strong, step and tower.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

theorem infra_10_3_sem_transfer_fwd (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD0 : D.LamClosed) (hreal : D.RealizesStrong) :
    ∀ (S T : Model K.τ) (fS : Language.Embedding K.τ D.M0.carrier S.carrier)
      (a : Language.Embedding K.τ S.carrier T.carrier) (ys : List S.carrier),
      K.Mem S → K.Mem T → K.Strong fS → K.Strong a → Model.card S = D.lam0 →
      Model.card T = D.lam0 →
      D.SemProductIn S fS ys → D.SemProductIn T (a.comp fS) (ys.map a) := by
  intro S T fS a ys hS hT hfS ha hSc hTc hp
  have hcl := hD0.closedLevel
  induction hp with
  | nil => exact .nil
  | single b hb => exact .single (a b) ((hreal S T fS a b hS hT hfS ha).mp hb)
  | snoc xs x hxs hx hw ih =>
    rw [List.map_append, List.map_singleton]
    refine .snoc _ _ ih ((hreal S T fS a x hS hT hfS ha).mp hx) ?_
    obtain ⟨W, h, B, d0, dW, hW, hB, hh, hd0, hdW, hBc, hcomm, hxs', hx'⟩ := hw
    obtain ⟨W0, w, h0, dW0, hW0, hw, hh0, hdW0, hW0c, ew1, ew2⟩ :=
      exists_section_two K D.lam0 hcl.ls_lt.le hcl.inf hW h dW hh hdW hSc hBc
    obtain ⟨P, j1, j2, hP, hj1, hj2, hPc, hj⟩ :=
      hcl.amalgamation S W0 T h0 a hS hW0 hT hh0 ha hSc hW0c hTc
    refine ⟨P, j2, B, d0, j1.comp dW0, hP, hB, hj2, hd0, K.strong_trans _ _ hdW0 hj1, hBc,
      ?_, ?_, ?_⟩
    · ext m
      change j2 (a (fS m)) = j1 (dW0 (d0 m))
      rw [← hj]
      congr 1
      apply w.injective
      rw [ew1, ew2]
      exact congrArg (fun e => e m) hcomm
    · intro y hy
      obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
      obtain ⟨d, hd⟩ := hxs' z hz
      refine ⟨d, ?_⟩
      change j1 (dW0 d) = j2 (a z)
      rw [← hj]
      congr 1
      apply w.injective
      rw [ew1, ew2, hd]
    · intro d hd
      apply hx' d
      have hd' : j1 (dW0 d) = j1 (h0 x) := by
        rw [hj]
        exact hd
      have h3 := j1.injective hd'
      rw [← ew2, ← ew1, h3]

end
end AEC
