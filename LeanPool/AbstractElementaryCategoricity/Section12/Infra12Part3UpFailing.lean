/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section12.UpperTree
public import LeanPool.AbstractElementaryCategoricity.Section12.SplitLastAxis
public import LeanPool.AbstractElementaryCategoricity.Section10.ResultsSupport
public import LeanPool.AbstractElementaryCategoricity.Section12.Infra12Part3FailMinus
public import LeanPool.AbstractElementaryCategoricity.Section12.Infra12Part3FailPlus
public import LeanPool.AbstractElementaryCategoricity.Section12.Infra12Part3FailLists
public import LeanPool.AbstractElementaryCategoricity.Section12.Infra12Part3VertexCard

/-!
- result: Lemma 12.3 (Joint boundary comparisons)
- source: source/openai-tex/build/sections/12-geometric-boundaries.tex:90-101
- step: (b) failing lists (13): from a failure of joint comparison with an upper occurrence, the
  lower layer X⁻ (pointed, uniform), a bounded list f of its top, an upper test d⁻ in the proper
  upper vertices with d⁺ = h(d⁻), and the two children Y⁻, Y⁺ over X⁻ (the plus one through e)
  whose comparisons (13) differ.
- excerpt: aec.tex 4690 "If joint comparison fails, choose bounded lists f from X⁻ and d⁻ from the
  proper vertices of Y⁻ witnessing failure, and put d⁺ = h(d⁻). All occurrences from the lower
  layer may be included in f; all the remaining occurrences lie in these upper proper vertices. The
  comparisons of (f, d⁻) in Y⁻ and (e(f), d⁺) in Y⁺ (13) differ."; 4694 "Choose an infinite
  cardinal σ < µ bounding the lengths of the lists."
- note: assembly proved (Dec 15) from `infra_12_3_fail_minus` (minus child), `infra_12_3_fail_plus`
  (plus child, re-pieced by the e-images of X⁻'s pieces), `infra_12_3_fail_lists` (the failing
  lists (13)) and `infra_12_3_vertex_card`; REPAIR OF STUB DECOMPOSITION (split, Dec 15).
  Originally a piece of `infra_12_3_act_upper` (split (a)–(h) of its file note). The two children
  of X⁻ are the paper's minus and plus extensions X⁻ → Y⁻ and X⁻ →e X⁺ → Y⁺ (4710 "using e on the
  plus base"), with the identification h on the proper upper vertices (`splitUpper`).
-/
@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

theorem infra_12_3_up_failing (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) (hD0 : D.LamClosed) (hls0 : ls K ≤ D.lam0)
    (SD : StableDiagram K) {m : ℕ} {L Q : Set (Finset (Fin m))} (hL : Admissible m L)
    (hQ : Q ⊆ L) (hup : UpwardClosed L Q) (_htop : Finset.univ ∈ extendFamily m L Q) :
    ∃ T : Set Cardinal.{u}, EligibleSubclass Set.univ T ∧ ∀ μ ∈ T,
      ∀ (X Y : GeometricSystem K (m + 1) (extendFamily m L Q))
        (PX : X.IsPointed D) (PY : Y.IsPointed D), X.UniformAt μ → Y.UniformAt μ →
        ∀ h : PrescribedBoundaryIso K X Y, h.IsPointed PX PY →
        ∀ {α : Type u} (occ : α → Σ s : {s : Finset (Fin (m + 1)) // s ≠ Finset.univ},
            (X.vertex s.val).carrier),
          #α < μ → (∃ i, Fin.last m ∈ (occ i).1.val) → ¬ h.JointDiagramAt SD occ →
          ∃ (PXm : (X.lowerLayer hL).IsPointed D) (_ : (X.lowerLayer hL).UniformAt μ)
            (αf β : Type u) (f : αf → ((X.lowerLayer hL).vertex Finset.univ).carrier)
            (σ : Cardinal.{u}), ℵ₀ ≤ σ ∧ σ < μ ∧ #αf ≤ σ ∧ #β ≤ σ ∧
            Nonempty (BranchChildren D SD Q μ β PXm f) := by
  classical
  obtain ⟨θ1, hθ1⟩ := infra_12_3_fail_minus K D hD hls0 hL hQ hup
  obtain ⟨θ2, hθ2⟩ := infra_12_3_fail_plus K D hD hls0 hL hQ hup
  obtain ⟨lam, hlam⟩ := infra_12_3_vertex_card K D hD hD0 hls0
  have hUniv : EligibleSubclass (Set.univ : Set Cardinal.{u}) Set.univ :=
    ⟨subset_rfl, fun κ => ⟨κ, le_rfl, trivial⟩, ⟨fun _ _ _ => trivial⟩⟩
  refine ⟨eligibleTail Set.univ (Order.succ (max (max θ1 θ2) (max lam (SD.t (ls K))))),
    hUniv.tail _, ?_⟩
  rintro μ ⟨-, hμ⟩ X Y PX PY hX hY h hh α occ hα hu hfail
  have hb : max (max θ1 θ2) (max lam (SD.t (ls K))) < μ := Order.succ_le_iff.mp hμ
  have h1 : θ1 ≤ μ := ((le_max_left _ _).trans (le_max_left _ _)).trans hb.le
  have h2 : θ2 ≤ μ := ((le_max_right _ _).trans (le_max_left _ _)).trans hb.le
  have hl : lam < μ := ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hb
  have ht : SD.t (ls K) ≤ μ := ((le_max_right _ _).trans (le_max_right _ _)).trans hb.le
  obtain ⟨PXm, PXp, hcm, hcp, hXm, hXp, gm, hgm, hgmp, hgms, -⟩ := hθ1 μ h1 X PX hX
  obtain ⟨P, PYp, hcy, hYp, gp, hgp, hgpp, hgps⟩ := hθ2 μ h2 X Y PX PY hX hY h hh PXm hcm hXm
  obtain ⟨αf, β, f, tf, d, σ, hσ, hσμ, hαf, hβ, hdiff⟩ := infra_12_3_fail_lists K SD hL hQ X Y h
    (hlam μ hl X PX hX _) (hlam μ hl Y PY hY _) ht occ hfail
  refine ⟨PXm, hXm, αf, β, f, σ, hσ, hσμ, hαf, hβ, ⟨?_⟩⟩
  let Yp := (Y.upperLayer hL hQ).repiece P
  let ident : PrescribedBoundaryIso K (X.upperLayer hL hQ) Yp :=
    { onFace := (h.splitUpper hL hQ).onFace
      onFace_strong := (h.splitUpper hL hQ).onFace_strong
      comm := (h.splitUpper hL hQ).comm }
  refine
    { child := fun c => cond c Yp (X.upperLayer hL hQ)
      P := fun c => match c with | false => PXp | true => PYp
      uniform := fun c => match c with | false => hXp | true => hYp
      inc := fun c => match c with | false => gm | true => gp
      inc_pointed := fun c => match c with | false => hgmp | true => hgpp
      inc_step := fun c => match c with | false => hgms | true => hgps
      testFace := tf
      test := fun c => match c with
        | false => d
        | true => fun j => ident.onFace _ (tf j).property (d j)
      ident := ident
      ident_pointed := ?_
      ident_inc := ?_
      ident_test := fun j => rfl
      opposite := ?_ }
  · intro s hs a
    change (h.splitUpper hL hQ).onFace s hs (PXp.copy s a) = PYp.copy s a
    rw [hcp, hcy]
    exact hh _ _ a
  · intro s hs x
    change (h.splitUpper hL hQ).onFace s hs (gm.onVertex s x) = gp.onVertex s x
    rw [hgm, hgp]
    exact h.splitUpper_layerMap hL hQ s hs x
  · change TopListsDiffer SD (X.upperLayer hL hQ) Yp
      (topTestList _ (fun a => gm.onVertex _ (f a)) tf d)
      (topTestList _ (fun a => gp.onVertex _ (f a)) tf
        (fun j => ident.onFace _ (tf j).property (d j)))
    simp only [hgm, hgp]
    unfold TopListsDiffer topTestList at hdiff ⊢
    exact hdiff

end
end AEC
