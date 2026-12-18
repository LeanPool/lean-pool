/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section12.BoundaryMatch
public import LeanPool.AbstractElementaryCategoricity.Section10.ResultsSupport
public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part9ScRootIso
public import LeanPool.AbstractElementaryCategoricity.Section12.Infra12Part2FwDatum
public import LeanPool.AbstractElementaryCategoricity.Section12.Infra12Part2FwPresent
public import LeanPool.AbstractElementaryCategoricity.Section12.Infra12Part2FwStrip
public import LeanPool.AbstractElementaryCategoricity.Section12.Infra12Part2FwLocal
public import LeanPool.AbstractElementaryCategoricity.Section12.Infra12Part2FwPad
public import LeanPool.AbstractElementaryCategoricity.Section12.Infra12Part2FwIdent
public import LeanPool.AbstractElementaryCategoricity.Section12.Infra12Part2FwRealize
public import LeanPool.AbstractElementaryCategoricity.Section12.Infra12Part2ActCard

/-!
- result: Theorem 12.2 (Exact geometric boundary lifting)
- source: source/openai-tex/build/sections/12-geometric-boundaries.tex:456-459
- step: (e) forward step: a bounded match satisfying (15) extends to any requested bounded tuple of
  the source top, by a tuple of the actual target top (tiled presentations with a top-only tile,
  Lemma 6.4's padded clause at the Lemma 12.5 bound, realization by Lemma 12.6 in an unoccupied
  convex substrip).
- excerpt: aec.tex 4778 "For a forward step, enlarge a⁻ to a requested bounded tuple v⁻ in the
  source top. Prescribe its joint comparisons with B⁺ by transport along h, and prescribe the
  actual values a⁺ for the old coordinates."; 4784 "Apply Lemma 12.6 to this substrip. It realizes
  the placed comparison by a tuple v⁺ inside the actual target, retaining a⁺ and satisfying (15)
  for the larger tuple. This completes the forward step."
- note: stub (Dec 15), REPAIR OF STUB DECOMPOSITION: piece of `infra_12_2_succ_active` (fewer-axis
  lifting on one common class `infra_12_2_act_fewer`, top cardinality `infra_12_2_act_card`, the
  empty match `infra_12_2_act_match_empty`, the forward step `infra_12_2_act_forward`, the backward
  step `infra_12_2_act_backward`, the alternating chain `infra_12_2_act_chain`, the union map
  `infra_12_2_act_unionmap` with atomic preservation `infra_12_2_act_atomic`, and the assembly); no
  hypothesis beyond `infra_12_2_succ_active`'s own. Split (Dec 15, REPAIR OF STUB DECOMPOSITION)
  into `infra_12_2_fw_datum`, `infra_12_2_fw_present` (with `infra_12_2_fw_present_transport`),
  `infra_12_2_fw_strip`, `infra_12_2_fw_local`, `infra_12_2_fw_pad`, `infra_12_2_fw_ident`,
  `infra_12_2_fw_realize`; the assembly below is proved (Dec 15, REPAIR OF STUB DECOMPOSITION: it
  also supplies the top cardinalities from `infra_12_2_act_card` to `infra_12_2_fw_ident`, and the
  rational tiling of the datum to `infra_12_2_fw_realize`): fix a concatenation order of the active
  labels, take the tiled datum, present the target, represent the old target tuple, choose a strip
  avoiding its positions, and chain local possibility, placement, identification and realization.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

theorem infra_12_2_act_forward (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) (hD0 : D.LamClosed) (hls0 : ls K ≤ D.lam0)
      (SD : StableDiagram K) {n : ℕ}
    {L : Set (Finset (Fin (n + 1)))} (hL : Admissible (n + 1) L) (htop : Finset.univ ∈ L) :
    ∃ T : Set Cardinal.{u}, EligibleSubclass Set.univ T ∧
      ∀ μ ∈ T, (∀ m < n + 1, ∀ L' : Set (Finset (Fin m)), Admissible m L' →
          ExactBoundaryLiftingAt D m L' μ) →
      ∀ (X Y : GeometricSystem K (n + 1) L) (PX : X.IsPointed D) (PY : Y.IsPointed D),
        X.UniformAt μ → Y.UniformAt μ →
        ∀ h : PrescribedBoundaryIso K X Y, h.IsPointed PX PY →
        ∀ {α β : Type u} (a : α → (X.vertex Finset.univ).carrier)
          (b : α → (Y.vertex Finset.univ).carrier), #α < μ → BoundaryMatch SD h μ a b →
        ∀ v : β → (X.vertex Finset.univ).carrier, #β < μ →
          ∃ w : β → (Y.vertex Finset.univ).carrier,
            BoundaryMatch SD h μ (Sum.elim a v) (Sum.elim b w) := by
  classical
  obtain ⟨Tm, T1, hT1, hpres⟩ := infra_12_2_fw_present K D hD hD0 hls0 hL
  obtain ⟨T2, hT2, hloc⟩ := infra_12_2_fw_local K D hD hD0 hls0 SD hL
  obtain ⟨T3, hT3, hpad⟩ := infra_12_2_fw_pad K D SD Tm hL htop
  obtain ⟨T4, hT4, hid⟩ := infra_12_2_fw_ident K D SD Tm hL htop
  obtain ⟨T5, hT5, hreal⟩ := infra_12_2_fw_realize K D SD Tm
  obtain ⟨T6, hT6, hcard⟩ := infra_12_2_act_card K D hD hD0 hls0 hL
  refine ⟨eligibleTail (((((T1 ∩ T2) ∩ T3) ∩ T4) ∩ T5) ∩ T6) (Order.succ aleph0),
    (((((hT1.inter hT2).inter hT3).inter hT4).inter hT5).inter hT6).tail _, ?_⟩
  rintro μ ⟨⟨⟨⟨⟨⟨hμ1, hμ2⟩, hμ3⟩, hμ4⟩, hμ5⟩, hμ6⟩, hμω⟩ hfew X Y PX PY hXu hYu h hPt α β a b ha hab
    v hv
  have hμ0 : aleph0 < μ := Order.succ_le_iff.mp hμω
  obtain ⟨hJ₀, hpresμ⟩ := hpres μ hμ1
  -- a fixed concatenation order of the active labels (aec.tex 4388)
  let σ' : ActiveLabel L ↪ ℕ :=
    ⟨_, (Countable.exists_injective_nat (ActiveLabel L)).choose_spec⟩
  -- the tiled datum with a top-only tile (aec.tex 4770)
  obtain ⟨d, hdAt, hdRat, hdTop, hdcard⟩ :=
    infra_12_2_fw_datum Tm.J₀ σ' htop μ hμ0.le hJ₀.le
  obtain ⟨pY⟩ := hpresμ σ' d hdAt Y PY hYu
  obtain ⟨pX⟩ := hpresμ σ' d hdAt X PX hXu
  -- representations of the old target tuple
  choose rb hrb using fun i => Tm.E.realize_surjective (pY.iso Finset.univ (b i))
  let P : Set (d.Vertex Finset.univ) := ⋃ i, Set.range (rb i).pos
  have hPμ : #P < μ := by
    refine (Cardinal.mk_iUnion_le _).trans_lt (Cardinal.mul_lt_of_lt hμ0.le ha ?_)
    exact (ciSup_le' fun i => (Cardinal.lt_aleph0_of_finite _).le).trans_lt hμ0
  -- an unoccupied convex strip in the top-only tile (aec.tex 4784)
  obtain ⟨V, hVc, hVcard, hVP, hVtop⟩ := infra_12_2_fw_strip d htop μ hμ0.le hdTop P hPμ
  have hrbV : ∀ i k, (rb i).pos k ∉ V := fun i k hk =>
    Set.disjoint_left.1 hVP hk (Set.mem_iUnion.2 ⟨i, k, rfl⟩)
  -- local possibility, placement at every test size, identification (aec.tex 4778–4782)
  have hpad' := hpad μ hμ3 σ' d hdAt hdRat hdTop hdcard X Y PX PY hXu hYu h hPt pY pX a b ha hab
    v hv rb hrb (fun occ hlt => hloc μ hμ2 X Y PX PY hXu hYu h hPt a b hab v occ hlt)
  obtain ⟨Jstar, _, _, incl, zStar, hold, hplace⟩ :=
    hid μ hμ4 σ' d hdAt hdRat hdTop hdcard X Y PX PY hXu hYu (hcard μ hμ6 X PX hXu)
      (hcard μ hμ6 Y PY hYu) h hPt pY a b ha hab v hv rb hrb hpad'
  -- realization by Lemma 12.6 (aec.tex 4784)
  exact hreal μ hμ5 σ' htop d hdRat hdcard X Y PX PY h pY a b v ha hv rb hrb V hVc hVcard hVtop hrbV
    incl zStar hold hplace

end
end AEC
