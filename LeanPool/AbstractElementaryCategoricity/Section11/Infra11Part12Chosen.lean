/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part12BdLimit
public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part12ChSupport
public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part12ChInclude
public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part12ChUnion

/-!
- result: Claim 11.12, third assertion, in `G_L`
- source: source/openai-tex/build/sections/11-geometric-systems.tex:811-836
- step: "For the final assertion fix the target partition ... Starting with a bounded-rank
  subextension containing d, repeat the following construction countably many times. ... The C_s are
  precisely complementary pieces of the union, have total size at most κ, and are subsets of the
  prescribed C_{s^Y}."
- assembly: the first stage from the bounded assertion; each round requests the supports
  (`infra_11_12_ch_support`) and includes them (`infra_11_12_ch_include`); the union of the rounds
  (`infra_11_12_ch_union`) at the levels of the limit step (`infra_11_12_bd_limit`).
- Interpretation (aec.tex 4536 "κ = max(τ, ℵ₀) < µ"): the levels are refined to `µ > ℵ₀`, so that
  `κ < µ` also for finite `d`; and to `µ ≥ λ₀` (aec.tex 4316 "All model sizes exceed the threshold
  of Corollary 10.10"), used by the span calculation of the union (`infra_11_12_ch_union`).
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- Claim 11.12, third assertion, from the second. -/
theorem infra_11_12_chosen (K : AbstractElementaryClass.{u}) (S : SystemShape.{u})
    (W : WorkingScheme K S) (hpack : IsWorkingPackage W) [CategoricalUnbounded K] {n : ℕ}
    {L : Set (Finset (Fin n))} {D : MinimalData K} (Gd : GLSchemeData W D n L)
    (hD : D.ProductAxioms) (hls0 : ls K ≤ D.lam0)
    (T : Set Cardinal.{u}) (hTe : EligibleSubclass W.eligible T) (hT : Tail W.eligible T)
    (hbd : BoundedRankCost K S W Gd T hT) :
    ∃ T', EligibleSubclass T T' ∧ ∃ hT' : Tail W.eligible T',
      ChosenRankCost K S W Gd T' hT' := by
  classical
  obtain ⟨T2, hE2, hT2, hlim⟩ := infra_11_12_bd_limit K S W hpack Gd hD hls0 T hTe hT
  have hE3 : EligibleSubclass T (eligibleTail T2 (Order.succ ℵ₀ ⊔ D.lam0)) :=
    EligibleSubclass.tail hE2 _
  have hT3 : Tail W.eligible (eligibleTail T2 (Order.succ ℵ₀ ⊔ D.lam0)) :=
    ⟨fun μ hμ => hT2.1 hμ.1, hE3.2.1⟩
  refine ⟨_, hE3, hT3, ?_⟩
  intro μ hμ X Y sf hsf f hfa Q hQ hfQ ι d hι
  have hμ2 : μ ∈ T2 := hμ.1
  have hℵμ : ℵ₀ < μ := Order.succ_le_iff.mp (le_sup_left.trans hμ.2)
  have hlam0 : D.lam0 ≤ μ := le_sup_right.trans hμ.2
  have hκ : ℵ₀ ≤ max #ι ℵ₀ := le_max_right _ _
  have hκμ : max #ι ℵ₀ < μ := max_lt hι hℵμ
  obtain ⟨U0, sg0, hsg0, sh0, hsh0, g0, h0, extra0, hsub0, hcov0, htot0⟩ :=
    hbd μ (hE2.1 hμ2) X Y sf hsf f hfa d hι
  let a0 : {a : GLSubext Gd sf f // complementTotal a.extra ≤ max #ι ℵ₀} :=
    ⟨⟨U0, sg0, hsg0, sh0, hsh0, g0, h0, extra0, hsub0⟩, htot0⟩
  have hstep : ∀ a : {a : GLSubext Gd sf f // complementTotal a.extra ≤ max #ι ℵ₀},
      ∃ (R : ∀ s, s ∈ L → Set ((Gd.G Y).vertex s).carrier)
        (b : {a : GLSubext Gd sf f // complementTotal a.extra ≤ max #ι ℵ₀}),
        ((∀ s hs, R s hs ⊆ targetComplement Gd f Q s hs) ∧ (∀ s hs, #(R s hs) ≤ max #ι ℵ₀) ∧
          a.val.SupportedBy Gd R) ∧ a.val.Le b.val ∧
          ∀ s hs y, y ∈ R s hs → ∃ x, b.val.h.onVertex s x = y := by
    intro a
    obtain ⟨R, hRC, hRκ, hsupp⟩ :=
      infra_11_12_ch_support K S W Gd hD hls0 Q hQ hfQ a.val hκ a.property
    obtain ⟨b, hab, hb, hreq⟩ := infra_11_12_ch_include K S W Gd T hT hbd μ (hE2.1 hμ2) X Y sf f
      a.val R hκ hκμ a.property hRκ
    exact ⟨R, ⟨b, hb⟩, ⟨hRC, hRκ, hsupp⟩, hab, hreq⟩
  choose R nxt hR using hstep
  let seq : ℕ → {a : GLSubext Gd sf f // complementTotal a.extra ≤ max #ι ℵ₀} :=
    fun m => Nat.rec a0 (fun _ a => nxt a) m
  obtain ⟨U, sg, hsg, sh, hsh, g, h, extra, hsub, hcov, htot, hQ'⟩ :=
    infra_11_12_ch_union K S W Gd hD hls0 T2 hT2 hlim μ hμ2 hlam0 X Y sf hsf f hfa Q hQ hfQ hκ hκμ
      (fun m => (seq m).val) (fun m => R (seq m))
      (fun m => (hR (seq m)).2.1) (fun m => (hR (seq m)).1.1) (fun m => (hR (seq m)).1.2.1)
      (fun m => (hR (seq m)).1.2.2) (fun m => (hR (seq m)).2.2)
  refine ⟨U, sg, hsg, sh, hsh, g, h, extra, hsub, fun i => ?_, htot, hQ'⟩
  obtain ⟨x, hx⟩ := hcov0 i
  obtain ⟨x', hx'⟩ := hcov (d i).1 x
  exact ⟨x', hx'.trans hx⟩

end
end AEC
