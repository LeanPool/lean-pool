/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.WeightProj
public import LeanPool.MandelbrotLocalConnectivity.WeightTestB

/-!
# The weights of `Align` for actual maps: `Act.WeightH`

[Jas26a, Section 2.3 (a)–(c), Lemma 3.4 (b), Section 3.3, proof of Lemma 4.1]; the lemmas [Kah06,
2.4–2.6] that the paper cites (unpublished) are proved, not assumed.

For each segment, `Act.test_data'` (MLC/WeightTestB.lean) gives the annular covers, the lift `Θ`
with its normal form and the lifts of the homotopic segments; `QuadMap` (with `cf_Jv_Ioo`)
gives the uniformization of `Q(I, J)`, of width `a`; `WeightProj.proj_seg` gives the image pair in
`U \ 𝒦` and its listing, for the same `Θ`. This is `SegQ`, and
`Act.weightH_of_segQ` (MLC/AlignWeightZ.lean) gives `WeightH`.

Hypotheses, all ACCEPTED (see their docstrings): `CoverFacts.PlaneUnif`, `Annul.ExtRiemann`,
`CoverFacts.SmoothMRMT`, `Pseudo.DiskChart`, `Ident.RiemannMapping`,
`CanonProof.QuadMap`. No NEW hypothesis.
-/

public section

open Set Filter Topology Complex Metric unitInterval MeasureTheory
open scoped ENNReal

noncomputable section
namespace MLC.AlignActual
open MLC.Surf MLC.AmpFinal MLC.CanonProof MLC.Funnel MLC.AlignWeight

variable {hS : Annul.Schoenflies} {hBJ : AlignM.BasinJordan}

namespace Act

/-- **The data `SegQ` of every segment exist** for actual maps. -/
theorem segQ (h1 : CoverFacts.PlaneUnif) (h2 : Annul.ExtRiemann)
    (h3 : CoverFacts.SmoothMRMT) (hDC : Pseudo.DiskChart) (hRM : Ident.RiemannMapping)
    (hQM : QuadMap) (X : Act hS hBJ 53 FullC) {t : ℕ} {ℓ : X.B.Leaf} {n : ℕ}
    (hs : X.Seg t ℓ n) : Nonempty (SegQ X t ℓ n) :=
  by
  obtain
    ⟨Y, Y', G, G', Θ, Θ', r, r', ca, cb, cc, cd, e1, e2, T, ⟨ψ, J, hE⟩, C, C', L, cf, hl⟩ :=
    X.test_data' h1 h2 h3 hDC hs.1 hs.2.1 hs.2.2
  obtain ⟨lo, hi, hlh, hJ⟩ := cf_Jv_Ioo cf L.m
  obtain ⟨a, Φ, Ψ, q⟩ := hQM r lo hi cf.hh hlh
  obtain ⟨a', comp, listed⟩ :=
    WeightProj.proj_seg X hRM h1 hQM hDC hs e1 e2 C C' T J hE cf hJ q
  refine
    ⟨{  r := r
        r' := r'
        lo := lo
        hi := hi
        a := a
        cA := ca
        cB := cb
        cC := cc
        cD := cd
        δ₁ := 1 / 50
        δ₂ := 1 / 50
        Φ := Φ
        Ψ := Ψ
        Θ := Θ
        Θ' := Θ'
        G := G
        Pa := _
        Pb := _
        q := q
        cf := cf
        L := L
        hJ := hJ
        hP := C.hol
        hG := C.cont
        hGW := fun z hz => (C.maps hz).1
        hδ := by norm_num
        lifts := fun ℓ' n' hℓ' hn' e => ?_
        a' := a'
        comp := comp
        listed := listed }⟩
  obtain ⟨c', d', w, k1, -, k3, k4, k5, k6, k7, k8, k9⟩ := hl ℓ' n' hℓ' hn' e
  refine
    ⟨c', d', w, fun y => X.F^[8 * X.p] (lp X.D.qh (ℓ'.val, y)), X.vel ℓ'.val, ∅, k1.le, k3, k4,
      fun y hy => by rw [k5 y hy], k6, countable_empty, fun y hy =>
      k7 y (Ioo_subset_Icc_self hy.1), k8, fun ρ => (k9 ρ).symm.le⟩

/--
**`WeightH` for actual maps** ([Jas26a, 2.3 (a)–(c), 3.4 (b), 4.1]; [Kah06, 2.4–2.6], proved). All
hypotheses ACCEPTED.
-/
theorem weightH (h1 : CoverFacts.PlaneUnif) (h2 : Annul.ExtRiemann)
    (h3 : CoverFacts.SmoothMRMT) (hDC : Pseudo.DiskChart) (hRM : Ident.RiemannMapping)
    (hQM : QuadMap) (X : Act hS hBJ 53 FullC) : X.WeightH :=
  X.weightH_of_segQ fun _ _ _ hs => segQ h1 h2 h3 hDC hRM hQM X hs

end Act
end MLC.AlignActual
