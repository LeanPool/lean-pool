/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section14.ResultsSupport
public import LeanPool.AbstractElementaryCategoricity.Section1.LoewenheimSkolem
public import LeanPool.AbstractElementaryCategoricity.Section10.ResultsSupport
public import LeanPool.AbstractElementaryCategoricity.Section10.Results
public import LeanPool.AbstractElementaryCategoricity.Section10.SemProduct
public import LeanPool.AbstractElementaryCategoricity.Section10.Infra10Part3SemNodup
public import LeanPool.AbstractElementaryCategoricity.Section10.Infra10Part3Data
public import LeanPool.AbstractElementaryCategoricity.Section10.Infra10Part3SemPerm
public import LeanPool.AbstractElementaryCategoricity.Section10.Infra10Part3SemSublist
public import LeanPool.AbstractElementaryCategoricity.Section10.Infra10Part3SemMapStrong
public import LeanPool.AbstractElementaryCategoricity.Section10.Infra10Part3SemStep
public import LeanPool.AbstractElementaryCategoricity.Section10.Infra10Part3SemTower

/-!
- result: Theorem 14.5 (Categoricity on a tail)
- source: source/openai-tex/build/sections/14-cardinal-transfer.tex:363-366
- step: Choose γ as above.
- excerpt: aec.tex 5298 "Proof. All preceding constructions were made for this fixed AEC under the
  hypothesis of unbounded categoricity. Choose γ as above."; the minimal data is that of
  Proposition 10.2 at "a sufficiently closed single-model level λ₀", with the product clauses of
  Definition 10.3.
- note: REPAIR OF STUB DECOMPOSITION (Dec 15): the choice of the minimal data in
  `infra_14_5_point`. Proposition 10.2 (`proposition_10_2`) supplies the level, `M₀`, `p₀` and
  `D.LamClosed`. The paper does not assume the product clauses: Definition 10.3 constructs the
  products ("A finite ordered list of distinct points in $ P(M) $ is independent if its type over $
  M\_0 $, computed in such a section, is the product of the corresponding copies of $ p\_0 $",
  aec.tex 3961) and states their properties (3963). So the data is Proposition 10.2's with its
  products replaced by `MinimalData.SemProduct` (Definition 10.3, built as in Proposition 6.12),
  and the six clauses of `MinimalData.ProductAxioms` are the stubs `infra_10_3_sem_nodup`, `_perm`,
  `_sublist`, `_map_strong`, `_step`, `_tower` (Section 10). Its assembly is here. The data comes
  from `infra_10_3_data` (Proposition 10.2's data with realization of p₀ invariant under strong
  maps, aec.tex 3963).
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

theorem infra_14_5_point_data (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K] :
    ∃ D : MinimalData K, D.ProductAxioms ∧ D.LamClosed := by
  obtain ⟨D, -, hD0, hreal, hloc⟩ := infra_10_3_data K
  let D' : MinimalData K :=
    { D with
      productCopies := D.SemProduct
      singleton := MinimalData.SemProduct.singleton_iff D hreal hloc
      empty := fun M f => MinimalData.SemProduct.nil D M f }
  exact ⟨D', ⟨infra_10_3_sem_nodup K D hD0, infra_10_3_sem_perm K D hD0 hreal,
    infra_10_3_sem_sublist K D hD0 hreal, infra_10_3_sem_map_strong K D hD0 hreal,
    infra_10_3_sem_step K D hD0 hreal, infra_10_3_sem_tower K D hD0 hreal⟩, hD0⟩

end
end AEC
