/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part11FreshPi
public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part11FreshOne
public import LeanPool.AbstractElementaryCategoricity.Section7.GeneralTheorem713Scheme
public import LeanPool.AbstractElementaryCategoricity.Section7.GeneralPackage
public import LeanPool.AbstractElementaryCategoricity.Section7.Infra74AlldomReindex

/-!
- result: Claim 11.11 (Free lifts preserve freshness)
- source: source/openai-tex/build/sections/11-geometric-systems.tex:730-740
- step: A bounded jointly fresh list is consequently product-independent in the sense of Theorem
  7.13.
- excerpt: A bounded jointly fresh list is consequently product-independent in the sense of Theorem
  7.13. That theorem gives its unique whole type and its witnessing free chains; its
  all-dominated-hull conclusion gives existence over the list.

Theorem 7.13 holds "at a sufficiently closed eligible level" (aec.tex 3270), so the bounded clause
is asserted on an eligible subclass `T'` of the tail `T` (the levels of Theorem 7.13). Proof: the
list is product-independent
(`infra_11_11_fresh_pi`); its singletons have the types fixed by their labels
(`infra_11_11_fresh_one`); Theorem 7.13 (1) gives the unique whole type and 7.13 (3) the
all-dominated hull.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

theorem infra_11_11_dominated (K : AbstractElementaryClass.{u}) (S : SystemShape.{u})
    (W : WorkingScheme K S) (hpack : IsWorkingPackage W) [CategoricalUnbounded K] {n : ℕ}
    {L : Set (Finset (Fin n))} {D : MinimalData K} (Gd : GLSchemeData W D n L)
      (T : Set Cardinal.{u}) (hTe : EligibleSubclass W.eligible T)
    (hT : Tail W.eligible T)
    (hprod : FiniteFreshProduct K S W Gd T hT) :
    ∃ T', EligibleSubclass T T' ∧ ∃ hT' : Tail W.eligible T',
      BoundedFreshHull K S W Gd T' hT' := by
  obtain ⟨Cl⟩ := general_levelClosure W hpack T hTe
  obtain ⟨T13, h13, H13⟩ := general_theorem_7_13_scheme W hpack T hTe Cl
  refine ⟨T13, h13, ⟨fun μ h => hTe.1 (h13.1 h), h13.2.1⟩, ?_⟩
  intro μ hμ X Y0 Y1 ι sf0 hf0 sf1 hf1 g0 g1 labs hlabs b0 b1
    hcard hp0 hp1 hface0 hface1 hfr0 hfr1
  have hμT : μ ∈ T := h13.1 hμ
  have hPI0 := infra_11_11_fresh_pi K S W Gd T hT hprod μ hμT X Y0 sf0 hf0 g0
    labs hlabs b0 hp0 hface0 hfr0
  have hPI1 := infra_11_11_fresh_pi K S W Gd T hT hprod μ hμT X Y1 sf1 hf1 g1
    labs hlabs b1 hp1 hface1 hfr1
  obtain ⟨lo, hwf⟩ := exists_wellFoundedLT (α := ι)
  let : LinearOrder (freshList sf0 hf0 (Gd.F Y0) labs hlabs b0).δ := lo
  have : WellFoundedLT (freshList sf0 hf0 (Gd.F Y0) labs hlabs b0).δ := hwf
  have hcard' : #(Σ i, (freshList sf0 hf0 (Gd.F Y0) labs hlabs b0).indexAt i) < μ := by
    change #(Σ _ : ι, PUnit.{u+1}) < μ
    rw [Cardinal.mk_congr (Equiv.sigmaPUnit ι)]
    exact hcard
  obtain ⟨h1a, -, -, h3⟩ := H13 μ hμ (Tail.mem hT hμT) X
    (freshList sf0 hf0 (Gd.F Y0) labs hlabs b0) hPI0 hcard'
  refine ⟨?_, ?_⟩
  · have hone : ∀ i : ι, SameGaloisType ((freshList sf0 hf0 (Gd.F Y0) labs hlabs b0).one i)
        ((freshList sf1 hf1 (Gd.F Y1) labs hlabs b1).one ((Equiv.refl ι) i))
        (Equiv.refl _) (Equiv.refl _) := fun i =>
      infra_11_11_fresh_one K S W Gd μ (Tail.mem hT hμT) X Y0 Y1 sf0 hf0 sf1 hf1 g0 g1
        (labs i) (hlabs i) (b0 i) (b1 i) hp0 hp1 hface0 hface1
        (hfr0.comp (fun _ : PUnit.{u+1} => i) (fun _ _ _ => rfl))
        (hfr1.comp (fun _ : PUnit.{u+1} => i) (fun _ _ _ => rfl))
    obtain ⟨ρ, hρ, top, f1, f2, p1, p2, hc, hv⟩ :=
      h1a (freshList sf1 hf1 (Gd.F Y1) labs hlabs b1) (Equiv.refl ι) (fun _ =>
        Equiv.refl _) hPI1 hone
    exact ⟨ρ, hρ, top, f1, f2, p1, p2, hc, fun i => hv ⟨i, PUnit.unit⟩⟩
  · obtain ⟨Z, f, hf, c, hAll, hgal, -⟩ := h3
    refine ⟨Z, f, hf, fun i => c ⟨i, PUnit.unit⟩,
      infra_74_alldom_reindex f hf c (Equiv.sigmaPUnit ι).symm hAll, ?_⟩
    obtain ⟨ρ, hρ, top, f1, f2, p1, p2, hc, hv⟩ := hgal
    exact ⟨ρ, hρ, top, f1, f2, p1, p2, hc, fun i => hv ⟨i, PUnit.unit⟩⟩

end
end AEC
