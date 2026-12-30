/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section12.ResultsSupport
public import LeanPool.AbstractElementaryCategoricity.Section12.JointDiagram
public import LeanPool.AbstractElementaryCategoricity.Section10.ResultsSupport
public import LeanPool.AbstractElementaryCategoricity.Section12.SplitLastAxis
public import LeanPool.AbstractElementaryCategoricity.Section12.BranchTree
public import LeanPool.AbstractElementaryCategoricity.Section12.Infra12Part3UpScale
public import LeanPool.AbstractElementaryCategoricity.Section12.Infra12Part3UpFailing
public import LeanPool.AbstractElementaryCategoricity.Section12.Infra12Part3UpReturn
public import LeanPool.AbstractElementaryCategoricity.Section12.Infra12Part3UpPlus
public import LeanPool.AbstractElementaryCategoricity.Section12.Infra12Part3UpLimit
public import LeanPool.AbstractElementaryCategoricity.Section12.Infra12Part3UpTree
public import LeanPool.AbstractElementaryCategoricity.Section12.Infra12Part3UpLeaf
public import LeanPool.AbstractElementaryCategoricity.Section12.Infra12Part3UpSeparate
public import LeanPool.AbstractElementaryCategoricity.Section12.Infra12Part3UpCount

/-!
- result: Lemma 12.3 (Joint boundary comparisons)
- source: source/openai-tex/build/sections/12-geometric-boundaries.tex:72-77
- step: upper test present: split off the last axis k (X⁻ → Y⁻, X⁺ → Y⁺, steps of shape Q in G_L on
  a), take failing lists (13) f from X⁻ and d⁻ from the proper upper vertices, build the binary
  tree of branch worlds and the reference chain with boundary maps (14), lift at the leaves by the
  induction hypothesis, and contradict the orbit bound of Lemma 6.1.
- excerpt: aec.tex 4682 "Write the axis set as a ∪ \{k\}, with k last and \textbar a\textbar{} = n
  - 1. Splitting off k writes the two systems as $X^{-} \longrightarrow Y^{-}, X^{+}
  \longrightarrow Y^{+}$ in the scheme $ G_{L}$ on a."; 4690 "If joint comparison fails, choose
  bounded lists f from $ X^{-}$ and $ d^{-}$ from the proper vertices of $ Y^{-}$ witnessing
  failure"; 4698 "We construct a binary tree of branch worlds"; 4720 "Consequently the $ 2^{ε}$
  lists $ j_{η} (f_{η}) $ lie in different orbits over A. This contradicts the bound χ."
- note: REPAIR OF STUB DECOMPOSITION (Dec 15, split): assembly proved from (a)
  `infra_12_3_up_scale`, (b) `infra_12_3_up_failing`, the tree `infra_12_3_up_tree` (from (c)
  `infra_12_3_up_return`, (d) `infra_12_3_up_plus`, (e) `infra_12_3_up_limit`), (f)
  `infra_12_3_up_leaf`, (g) `infra_12_3_up_separate`, (h) `infra_12_3_up_count`: a failure of joint
  comparison yields the children (13), the tree of height ε, the leaf isomorphisms and 2^ε
  separated lists, against Lemma 6.1. Levels: intersection of the stubs' eligible subclasses
  (`EligibleSubclass.inter`). Definitions in UpperTree.lean.
- note: REPAIR OF STUB DECOMPOSITION (Dec 15): case of `infra_12_3_active` on one more axis with
  some occurrence face containing the last axis. Next split (machinery in SplitLastAxis.lean,
  BranchTree.lean; scale `TreeScale` and orbit bound `general_lemma_6_1_scheme` as in Claim 11.10):
  (a) levels and scale (4696: σ, χ^σ = χ, ε least with 2^ε > χ, 2^ε < µ); (b) failing lists (13)
  and the working-diagram difference (4690–4696); (c) successor stage: return isomorphism X⁻ ≃ C_η
  taking f to f_η and the two children with opposite comparisons (4706–4712); (d) plus-child
  boundary extension over s ⊊ a by the induction hypothesis on s ∪ {k} (4714); (e) limit stage by
  unions (4716, Lemma 11.5); (f) leaf isomorphisms j_η : C_η ≃ R_ε (4718); (g) separation of the
  2^ε lists j_η(f_η) over A (4720); (h) the count contradiction.
-/
@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

theorem infra_12_3_act_upper (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) (hD0 : D.LamClosed) (hls0 : ls K ≤ D.lam0)
    (SD : StableDiagram K) {m : ℕ}
    {L Q : Set (Finset (Fin m))} (hL : Admissible m L) (hQ : Q ⊆ L) (hup : UpwardClosed L Q)
    (htop : Finset.univ ∈ extendFamily m L Q) :
    ∃ T : Set Cardinal.{u}, EligibleSubclass Set.univ T ∧
      ∀ μ ∈ T, (∀ m' < m + 1, ∀ L' : Set (Finset (Fin m')), Admissible m' L' →
          ExactBoundaryLiftingAt D m' L' μ) →
      ∀ (X Y : GeometricSystem K (m + 1) (extendFamily m L Q))
        (PX : X.IsPointed D) (PY : Y.IsPointed D), X.UniformAt μ → Y.UniformAt μ →
        ∀ h : PrescribedBoundaryIso K X Y, h.IsPointed PX PY →
        ∀ {α : Type u} (occ : α → Σ s : {s : Finset (Fin (m + 1)) // s ≠ Finset.univ},
            (X.vertex s.val).carrier),
          #α < μ → (∃ i, Fin.last m ∈ (occ i).1.val) → h.JointDiagramAt SD occ := by
  classical
  obtain ⟨W, hpack, Gb, Pd, Ta, hTa, hTaW, hsc⟩ := infra_12_3_up_scale K D hD hD0 hls0 hL
  obtain ⟨Tb, hTb, hfailT⟩ := infra_12_3_up_failing K D hD hD0 hls0 SD hL hQ hup htop
  obtain ⟨Tc, hTc, hretT⟩ := infra_12_3_up_return K D hD hD0 hls0 SD hL hQ hup W hpack Gb
  obtain ⟨Td, hTd, hplusT⟩ := infra_12_3_up_plus K D hD hD0 hls0 SD hL hQ hup
  obtain ⟨Te, hTe, hlimT⟩ := infra_12_3_up_limit K D hD hD0 hls0 hL
  obtain ⟨Tg, hTg, hsepT⟩ := infra_12_3_up_separate K D hD hD0 hls0 SD (Q := Q) hL W hpack Gb
  have hT := ((((hTa.inter hTb).inter hTc).inter hTd).inter hTe).inter hTg
  refine ⟨_, hT, ?_⟩
  rintro μ ⟨⟨⟨⟨⟨hμa, hμb⟩, hμc⟩, hμd⟩, hμe⟩, hμg⟩ hlift X Y PX PY hX hY h hh α occ hα hu
  by_contra hfail
  obtain ⟨PXm, hXm, αf, β, f, σ, hσ, hσμ, hαf, hβ, ⟨ch0⟩⟩ :=
    hfailT μ hμb X Y PX PY hX hY h hh occ hα hu hfail
  obtain ⟨hSL, hscale⟩ := hsc μ hμa
  obtain ⟨sc, hscσ, hlab⟩ := hscale σ hσ hσμ
  subst hscσ
  have hμW : μ ∈ W.eligible := hTaW hμa
  have hεμ : sc.ε.ord.card < μ := by
    rw [Cardinal.card_ord]; exact sc.eps_le.trans_lt sc.chi_lt
  obtain ⟨Tr, hTr⟩ := infra_12_3_up_tree K D SD PXm hXm f ch0
    (hretT μ hμc hμW PXm hXm f ch0 (hαf.trans_lt hσμ)) (fun hC ch => hplusT μ hμd hlift hC ch)
    (hlimT μ hμe) sc.ε.ord hεμ
  have hleaf : ∀ η, Tr.LeafIsoAt η := fun η =>
    infra_12_3_up_leaf K D (hlift m (Nat.lt_succ_self m) L hL) Tr η
  obtain ⟨F, hcard, hsep⟩ := hsepT μ hμg hμW sc hαf hβ Tr hTr hleaf
  exact infra_12_3_up_count W Pd hμW hlab hαf F hcard hsep

end
end AEC
