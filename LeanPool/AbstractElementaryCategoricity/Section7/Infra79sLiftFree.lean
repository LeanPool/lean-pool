/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section7.GeneralPackage
public import LeanPool.AbstractElementaryCategoricity.Section6.Infra610sExist
public import LeanPool.AbstractElementaryCategoricity.Section7.Infra79sIdTesting

/-!
- result: Theorem 7.9 (all-dominated realization), arbitrary working scheme
- step: a bounded type over A is realized at the larger level, tied free over A (Theorem 6.10,
  mixed levels)
- excerpt: aec.tex 3010 "Choose a much larger eligible λ > ν and lift the type to a level-λ base by
  a presentation arrow."
- note: piece of `infra_79s_lift` and of `infra_79s_m76_free_lift` (aec.tex 2920 "Lift q_{A'}
  freely to B."); single-model source `infra_78_tied_free_lift_mixed`. Interpretation, not a
  repair: `qA` is hosted at the level of `A` (`qA.ν = ν`; aec.tex 2802 "All objects and extensions
  in a displayed type are at one eligible level, unless a change of level is stated"; 3008 "p =
  tp(b/X)"). Interpretation, not a repair: `qA` is hosted at the level of `A` (`qA.ν = ν`; aec.tex
  2802 "All objects and extensions in a displayed type are at one eligible level, unless a change
  of level is stated"; 3008 "p = tp(b/X)").
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- Tied-free lifts across levels: a type over `A` with fewer than `ν` coordinates is realized over
  `B` (along `f : A → B`) by a tied-free lift. -/
theorem infra_79s_lift_free {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalUnbounded K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ ν l, ν ∈ T → l ∈ T → ∀ (hν : ν ∈ W.eligible) (hl : l ∈ W.eligible), ν ≤ l →
      ∀ {A : W.Object ν hν} {B : W.Object l hl}
        (f : SystemArrow K S (W.asSystem hν A) (W.asSystem hl B))
        (hf : W.permitted (X := A) (Y := B) f)
        (qA : TupleOver K S W hν A), qA.ν = ν → #qA.idx < ν →
        ∃ (Y : W.Object l hl) (g : SystemArrow K S (W.asSystem hl B) (W.asSystem hl Y))
          (hg : W.permitted (X := B) (Y := Y) g) (bq : qA.idx → Occurrence K S (W.asSystem hl Y)),
          SameGaloisType qA ((asTuple g hg bq).restrict f hf) (Equiv.refl _) (Equiv.refl _) ∧
          General.IsTiedFreeMixed f qA (asTuple g hg bq) (Equiv.refl _) := by
  classical
  obtain ⟨T1, h1, H1⟩ := infra_610s_exist W hW T5 hT5
  obtain ⟨T2, h2, H2⟩ := infra_79s_id_testing W hW T5 hT5
  refine ⟨T1 ∩ T2, h1.inter h2, ?_⟩
  rintro ν l ⟨n1, n2⟩ ⟨l1, l2⟩ hν hl hνl A B f hf qA hqν hlen
  -- Theorem 6.10 (aec.tex 2710): the tied free lift `qB` of `qA` along `f`, hosted at `l`.
  obtain ⟨qB, eB, hqB, hdiag, htied⟩ := H1 ν l n1 l1 hν hl hνl f hf qA hqν hlen
  obtain ⟨l', hl', host, incl, hincl, idx, val⟩ := qB
  dsimp only at hqB eB hdiag htied
  subst hqB
  refine ⟨host, incl, hincl, fun i => val (eB i), ?_, ?_⟩
  · -- "extending p": bounded diagrams over `A` agree, so Corollary 6.7 / Theorem 6.6
    -- (`infra_79s_id_testing`, aec.tex 2802) identify the restriction with `qA`.
    obtain ⟨τ0, hτ0, Htest⟩ := H2 ν l' n2 l2 hν hl' hνl (#qA.idx) hlen
    refine SameGaloisType.symm (Htest A ((asTuple incl hincl fun i => val (eB i)).restrict f hf)
      qA (Equiv.refl _) rfl hqν le_rfl (fun {β} Z0 hβ => ?_))
    have hd := W.diagram_symm _ _ _ _ (hdiag Z0 (hβ.trans_lt hτ0))
    exact hd
  · intro seq ι Z Z0 hlong hι hιν hmove
    exact htied seq Z Z0 hlong hι hιν hmove

end
end AEC
