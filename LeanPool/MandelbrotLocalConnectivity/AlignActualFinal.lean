/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.AlignActualZ
public import LeanPool.MandelbrotLocalConnectivity.AlignCut
public import LeanPool.MandelbrotLocalConnectivity.AlignWeightFinal
public import LeanPool.MandelbrotLocalConnectivity.SurfaceCoverX
public import LeanPool.MandelbrotLocalConnectivity.FunnelFacts
public import LeanPool.MandelbrotLocalConnectivity.SurfaceCoverCountD

/-!
# [Jas26a, Theorem 3.1] for actual maps: the final assembly

`theorem31_final` is `AlignActual.theorem31_canon` with its inputs proved elsewhere filled in:
`hQ` by `CoverFacts.qcFacts`, `hFun` by `FunnelFacts.funnelFacts`, `hCov` by `SCov.exists_cover`,
`hCut` and `hWP` by `AlignCut.cutH` and
`AlignCut.wholePos` (whose time-`0` case is `Act.whole0_of` with `Act.leafHom`), and `hWt` by
`Act.weightH`.

The remaining hypotheses and their labels (see their docstrings):
* ACCEPTED, textbook-level: `hS`, `hBJ`, `hCF`, `hDC`, `hE`, `hO` (PROVED: `PlaneArcs.outerArc`),
  `hPM`, `hRM`, `hQM`, `hPU`, `hCA`, `hAC`, `hMal`, `hSM`, `hR`, `hA`, `hB`, `hP`.
* `hK` (`AlignM.KahnFact`, [Kah06, Section 4]): labelled ACCEPTED at its definition, but the
  source is an unpublished preprint. `MLC/KahnFinal.lean`
  derives it from textbook facts; that is not used here.
No hypothesis is labelled NEW. The labels are those of the docstrings of the definitions.
-/

public section

namespace MLC.AlignActual

/--
**[Jas26a, Theorem 3.1]**, linear amplification, from the hypotheses listed at the top of the
file, all labelled ACCEPTED.
-/
theorem theorem31_of (hS : Annul.Schoenflies) (hBJ : AlignM.BasinJordan)
    (hCF : Pseudo.CollapseFact) (hDC : Pseudo.DiskChart) (hE : Annul.ExtRiemann)
    (hO : AlignM.OuterArc) (hK : AlignM.KahnFact hS hBJ) (hPM : ModelFacts)
    (hRM : Ident.RiemannMapping) (hQM : CanonProof.QuadMap) (hPU : CoverFacts.PlaneUnif)
    (hCA : CanonProof.CoreArea) (hAC : CanonProof.ArcCount) (hMal : AlignM.Malnormal)
    (hSM : CoverFacts.SmoothMRMT) (hR : SCov.RectFact)
    (hN : ∃ T₀ : ℕ → ℕ → ℕ → ℕ, SCov.CountFor T₀) (hP : SCov.PunctFact) :
    Height.Theorem31 :=
  by
  obtain ⟨Tc, hTc⟩ := SCov.exists_cover_of hR hN hP
  exact
    theorem31_canon hCF hDC (CoverFacts.qcFacts hPU) hS hBJ hE hO hK hPM
      (FunnelFacts.funnelFacts hPU hRM hSM) hRM hQM hPU hCA hAC Tc
      (fun X => by
        have := X.inst
        exact
          (hTc X.Z X.T X.H X.Tu X.hRU X.hF X.pp.loc X.hdet X.hd X.hκ X.hκ' X.hw X.h1 X.h2
              X.hv).some)
      (fun X => AlignCut.cutH X hDC hMal)
      (fun X =>
        AlignCut.wholePos X hDC hMal (X.whole0_of hDC (X.leafHom hDC hRM hPU X.full.2)))
      (fun X => X.weightH hPU hE hSM hDC hRM hQM)

/-- the same with the count from `ArcFact` and `CovFact` -/
theorem theorem31_final (hS : Annul.Schoenflies) (hBJ : AlignM.BasinJordan)
    (hCF : Pseudo.CollapseFact) (hDC : Pseudo.DiskChart) (hE : Annul.ExtRiemann)
    (hO : AlignM.OuterArc) (hK : AlignM.KahnFact hS hBJ) (hPM : ModelFacts)
    (hRM : Ident.RiemannMapping) (hQM : CanonProof.QuadMap) (hPU : CoverFacts.PlaneUnif)
    (hCA : CanonProof.CoreArea) (hAC : CanonProof.ArcCount) (hMal : AlignM.Malnormal)
    (hSM : CoverFacts.SmoothMRMT) (hR : SCov.RectFact) (hA : SCov.ArcFact)
    (hB : SCov.CovFact) (hP : SCov.PunctFact) : Height.Theorem31 :=
  theorem31_of hS hBJ hCF hDC hE hO hK hPM hRM hQM hPU hCA hAC hMal hSM hR
    (SCov.exists_countFor hA hB) hP

end MLC.AlignActual
