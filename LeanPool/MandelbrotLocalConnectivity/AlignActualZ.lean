/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.AlignActualE
public import LeanPool.MandelbrotLocalConnectivity.Canonical
public import LeanPool.MandelbrotLocalConnectivity.AlignActualC
public import LeanPool.MandelbrotLocalConnectivity.SurfaceTrimF

/-!
# Theorem 3.1 of [Jas26a] from the parts

`theorem31` derives `Height.Theorem31` from `AmpFinal.amplification`, with `Walks.Base` from
`Surf.Trimmed.base` (for `SegData.trimmed`),
`Walks.Cover` and `AmpFinal.Align` (`Act.align`). The remaining hypotheses, with labels:

* ACCEPTED (textbook or cited): `hCF : Pseudo.CollapseFact`, `hDC : Pseudo.DiskChart`, `hQ :
  Funnel.QCFacts Q`, `hS : Annul.Schoenflies`,
  `hBJ : AlignM.BasinJordan`, `hE : Annul.ExtRiemann`, `hO : AlignM.OuterArc`, `hK :
  AlignM.KahnFact` ([Kah06, Section 4]),
  `hPM : ModelFacts` (the structure of a superattracting polynomial, `Prim.Model`), `hFun :
  FunnelFacts Q` (the annular covers and their pullbacks).
* ACCEPTED and PREPRINT: `hCD : EssQuads Cerr` (`Surf.CanonicalQuads` [Kah06, 2.2, 2.3], [KL26,
  Theorem 3.9], [KKL26, Theorem A.3], with
  `AlignM.Essential`), `0 ≤ Cerr`.
* NEW, proved in other files: `hCov` (`Walks.Cover`, `MLC/SurfaceCover*.lean`), `hCut`
  (`Act.CutH`), `hWP` (`Act.WholePos`)
  (`MLC/AlignCut*.lean`), `hWt` (`Act.WeightH`, `MLC/AlignWeight*.lean`), and here: `hLH`
  (`Act.LeafHom`: the prolonged time-`0` run is homotopic to the middle leaf of its rectangle;
  `Act.Whole0` follows,
  `Act.whole0_of`).

`Act.InjH` is proved (`Act.injH`, `MLC/AlignActualC.lean`).

`same` is `Surf.same_base` (`MLC/SurfaceSame.lean`), `tseg_arc` is `Act.tseg_arc`. No UNPUBLISHED
hypothesis enters except through the
labels above: [Kah06] only for ACCEPTED textbook-level facts.
-/

@[expose] public section

open Set Filter Topology Complex Metric unitInterval

noncomputable section
namespace MLC.AlignActual
open MLC.Surf MLC.AmpFinal

/--
PROVED where used (`MFacts.modelFacts'`; the structure theory of a superattracting quadratic
polynomial, [Mil90, 6.7], [McM94, Theorem 3.2], cited in [Jas26a, A.3]):
every superstable model has the internal rays and Böttcher coordinates of `Prim.Model`. -/
def ModelFacts : Prop :=
  ∀ (a : ℂ) (p : ℕ), Height.Model a p → 2 ≤ p → ∃ φ, Prim.Model a p φ

/--
ACCEPTED (textbook covering theory and hyperbolic geometry, as in `PlanarPairs.lemma_2_2`,
`Surf.exists_base'`): the annular covers of
`U \ 𝒦` at all ends `K i`, with their pullbacks, the first of which is the given one (annular
covers of an end are unique up to isomorphism, so
their heights agree). -/
def FunnelFacts (Q : ℝ → ℝ → ℝ → (ℂ → ℂ) → Prop) : Prop :=
  ∀ (F : ℂ → ℂ) (U : Set ℂ) (x₀ : ℂ) (p : ℕ) (K : ℕ → Set ℂ) (h₀ : ℝ) (P₀ : ℂ → ℂ),
    Height.PlanarPair F U x₀ →
      Height.PrimitiveCycle F U x₀ p K →
        Height.DilLE F U (8 * p) 1.05 →
          Height.AnnularCover U (Height.cyc p K) (K 0) h₀ P₀ →
            ∃ (h : ℕ → ℝ) (P χ J : ℕ → ℂ → ℂ) (m : ℕ → ℝ),
              Funnel.Funnels F (F ⁻¹' U) U p K h P ∧
                Funnel.Pull Q F (F ⁻¹' U) p h P 1.05 χ J m ∧
                  (∀ j < p,
                      1 ≤ j → ∃ m' χ' J', Q 1.05 (h j / 2) m' χ' ∧ Funnel.Hol J' m' (h 0)) ∧
                    (∀ i < p, Height.AnnularCover U (Height.cyc p K) (K i) (h i) (P i)) ∧
                      h 0 = h₀

/--
ACCEPTED and PREPRINT: `Surf.CanonicalQuads`, with the essential arcs (`AlignM.Essential`,
ACCEPTED: the arcs of the canonical diagram have
positive weight and are not trivial) and the completeness `Full` of the list of arcs (every pair
of ideal intervals of width greater than `2` is
listed; ACCEPTED and PREPRINT as `CanonicalQuads`, the exact form from `MLC/CanonA.lean`).
PROVED where used (`AlignActual.essQuads_of`); the labels give the origin. -/
def EssQuads (Cerr : ℝ) (Full : CanonPred Cerr) : Prop :=
  ∀ (U : Set ℂ) (p : ℕ) [NeZero p] (K : ZMod p → Set ℂ) (h : ZMod p → ℝ)
    (P : ZMod p → ℂ → ℂ),
    2 ≤ p →
      (∃ ψ a, Unif ψ U a) →
        (∀ i, IsCompact (K i)) →
          (∀ i, IsConnected (K i)) →
            (∀ i, (K i).Nontrivial) →
              (∀ i, IsPreconnected (K i)ᶜ) →
                (∀ i, K i ⊆ U) →
                  (∀ i j, i ≠ j → Disjoint (K i) (K j)) →
                    (∀ i, Height.AnnularCover U (⋃ i, K i) (K i) (h i) (P i)) →
                      ∃ D : Canon U K (fun i => 1 / h i) Cerr,
                        AlignM.Essential D ∧ ∃ E : D.Quads h P, Full U p K h P D E

/--
**[Jas26a, Theorem 3.1]** from the parts; the hypotheses and their labels are listed in the file
header.
-/
theorem theorem31 {Q : ℝ → ℝ → ℝ → (ℂ → ℂ) → Prop} (hCF : Pseudo.CollapseFact)
    (hDC : Pseudo.DiskChart) (hQ : Funnel.QCFacts Q) (hS : Annul.Schoenflies)
    (hBJ : AlignM.BasinJordan) (hE : Annul.ExtRiemann) (hO : AlignM.OuterArc)
    (hK : AlignM.KahnFact hS hBJ) (hPM : ModelFacts) (hFun : FunnelFacts Q) {Cerr : ℝ}
    (hCerr : 0 ≤ Cerr) {Full : CanonPred Cerr} (hCD : EssQuads Cerr Full)
    (Tc : ℕ → ℕ → ℕ → ℕ) (hCov : ∀ X : Act hS hBJ Cerr Full, Walks.Cover X.B Tc)
    (hCut : ∀ X : Act hS hBJ Cerr Full, X.CutH)
    (hLH : ∀ X : Act hS hBJ Cerr Full, X.LeafHom)
    (hWP : ∀ X : Act hS hBJ Cerr Full, X.WholePos)
    (hWt : ∀ X : Act hS hBJ Cerr Full, X.WeightH) : Height.Theorem31 :=
  by
  obtain ⟨c₀, hc₀, hamp⟩ := amplification Tc hCerr
  refine ⟨c₀, hc₀, fun F U x₀ p K a h₀ P₀ H C hhol Mk hd hA0 μ hμ hA => ?_⟩
  have : NeZero p := ⟨by have := C.two_le; omega⟩
  obtain ⟨h, P, χ, J, m, A, B, hχ, hcov, e0⟩ := hFun F U x₀ p K h₀ P₀ H C hd hA0
  obtain ⟨φ, hP⟩ := hPM a p Mk.model C.two_le
  have hDb := (⟨PlanarPairs.double_of_planarPair H⟩ : Dbl F x₀)
  have hC := cyc_of_primitive hDb C
  have hun : (⋃ i, KK K p i) = Height.cyc p K :=
    by
    ext z; simp only [KK, mem_iUnion, Height.cyc, mem_Iio]
    constructor
    · rintro ⟨i, hi⟩; exact ⟨_, i.val_lt, hi⟩
    · rintro ⟨j, hj, hz⟩; exact ⟨(j : ZMod p), by rwa [ZMod.val_natCast_of_lt hj]⟩
  have hUo : IsOpen U := PlanarPairs.isOpen_of_unif H.disk
  obtain ⟨R, hRU⟩ := exists_frame hCF hDb C (8 * p) hUo (fun i hi z hz => (C.sub i hi hz).2)
  have hsub : ∀ i, KK K p i ⊆ U := fun i z hz => (C.sub _ i.val_lt hz).2
  obtain ⟨D, hD, E, hfull⟩ :=
    hCD U p (KK K p) (fun i => h i.val) (fun i => P i.val) C.two_le H.disk hC.compact
      hC.conn (fun i => C.nondeg _ i.val_lt) (fun i => C.full _ i.val_lt) hsub hC.disj
      fun i => hun ▸ hcov _ i.val_lt
  have hκ1 := one_le_of_dil ⟨_, H.val⟩ hd
  have h22 := fun i : ZMod p => PlanarPairs.lemma_2_2 hQ A B hκ1 i.val_lt (hχ _ i.val_lt)
  have hv := D.vert H.disk hμ (hun ▸ hA)
  have T : Strips R U (fun i => h i.val) (fun i => P i.val) :=
    ⟨hUo, hsub, fun i => C.full _ i.val_lt, fun i => hun ▸ hcov _ i.val_lt,
      iter_sub (subset_closure.trans H.sub) _⟩
  have hdet : ∀ w ∈ F^[8 * p] ⁻¹' U, 0 ≤ (fderiv ℝ F^[8 * p] w).det := fun w hw =>
    nonneg_of_mul_nonneg_right ((sq_nonneg _).trans (hd _ le_rfl w hw)) (by norm_num)
  obtain ⟨t₀, H₀⟩ := T.exists_thin
  obtain ⟨η₀, hη₀, hT⟩ := exists_tuned E T.pos (fun _ => rfl) H₀.pos
  have hp := H₀.pos
  have hn : ((8 * p : ℕ) : ZMod p) = 0 := by simp
  have hh0 := A.h_pos 0 A.p_pos
  obtain ⟨η, τ, hη, Hf, ⟨Z⟩⟩ :=
    exists_segData hDC T hn E H₀ (η₀ := min (min η₀ (t₀ / 4)) (h 0 / 30)) (by positivity)
      (by linarith [min_le_left (min η₀ (t₀ / 4)) (h 0 / 30), min_le_right η₀ (t₀ / 4)])
  have hη1 : η ≤ η₀ := hη.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hη2 : η ≤ h 0 / 30 := hη.trans (min_le_right _ _)
  have hsmall : ∀ i < p, 50 * τ ≤ h i := fun i hi =>
    by
    have e1 := (PlanarPairs.lemma_2_2 hQ A B hκ1 hi (hχ i hi)).2
    have e2 := A.h_pos i hi
    have e3 := Hf.le_η
    rw [div_le_iff₀ e2] at e1
    have e4 : 1 ≤ 1.05 * (1 / h 0) * h i := e1
    have e5 : 1 / h 0 * h i = h i / h 0 := by ring
    have e6 : h 0 ≤ 1.05 * h i :=
      by
      have : 1 ≤ 1.05 * (h i / h 0) := by rw [← e5]; linarith
      rw [mul_div_assoc', le_div_iff₀ hh0] at this; linarith
    nlinarith
  have hN : 1 ≤ 8 * p := by have := C.two_le; omega
  obtain ⟨sV, sW, sφ, sΘ, sφ', sΘ', mh, mk, hh, kk, Tm, x, hsd, hmk, hx⟩ :=
    AlignM.marks_of_marked hS hBJ hE hCF H C hN Mk φ hD
  have hw : 0 < 1 / h 0 := by have := A.h_pos 0 A.p_pos; positivity
  let X : Act hS hBJ Cerr Full :=
    { F := F, U := U, x₀ := x₀, p := p, inst := inferInstance, two_le := C.two_le, K := K,
      h := h, P := P, κ := 1.05, w := 1 / h 0, Wout := 1 / μ, hn := hn, R := R, hRU := hRU,
      D := D, E := E, t₀ := t₀, η := η, τ := τ, Z := Z, T := T, H := Hf, Tu := hT η hη1,
      pp := H, pc := C, hol := hhol, μ := μ, hμ := hμ, hA := hA, eW := rfl, fun_ := A,
      cov := hcov, ess := hD, full := hfull, small := hsmall, marked := Mk, sV := sV,
      sW := sW, sφ := sφ, sΘ := sΘ, sφ' := sφ', sΘ' := sΘ', sides := hsd, hF := H.smooth,
      hdet := hdet, hd := hd, hκ := hκ1, hκ' := le_rfl, hw := hw, h1 := fun i => (h22 i).2,
      h2 := fun i => (h22 i).1, hv := hv, a := a, Mo := Mk.model, φ := φ, hP := hP,
      mh := mh, mkk := mk, hh := hh, kk := kk, Tm := Tm, hmk := hmk, x := x, hx := hx }
  have key :=
    hamp p 1.05 (1 / h 0) (1 / μ) X.B (hCov X)
      (X.align hDC X.injH (hCut X) (X.whole0_of hDC (hLH X)) (hWP X) (hWt X) hO hK)
  rw [e0] at key
  have : c₀ * p * (1 / h₀) = c₀ * (p * (1 / h₀)) := by ring
  rw [this]; exact key

/-! ## With the canonical diagram of `MLC/Canonical.lean` -/

/--
the completeness of `MLC/CanonK.lean`: every wide pair of ideal intervals is exactly one listed
arc (`Complete`), and every listed arc comes
from a pair (`Listed`) -/
def FullC : CanonPred 53 := fun _ _ _ _ _ _ _ E =>
  CanonProof.Complete E ∧ CanonProof.Listed E

lemma essQuads_of (H : CanonProof.CanonicalComplete 53) : EssQuads 53 FullC :=
  fun U p _ K h P h1 h2 h3 h4 h5 h6 h7 h8 h9 =>
  by
  obtain ⟨D, E, -, e2, e3, e4⟩ := H U p K h P h1 h2 h3 h4 h5 h6 h7 h8 h9
  exact ⟨D, e2, E, e4, e3⟩

/--
**[Jas26a, Theorem 3.1]** from the parts, with the canonical diagram of
`CanonProof.canonicalComplete` (`Cerr = 53`). The hypotheses `hRM`,
`hQM`, `hPU`, `hCA`, `hAC` of `canonicalComplete` are ACCEPTED, so no PREPRINT input is left.
`hLH` of `theorem31` is
proved (`Act.leafHom`, from `hDC`, `hRM`, `hPU` and `Listed`, part of `FullC`); the others are as
in `theorem31`.
-/
theorem theorem31_canon {Q : ℝ → ℝ → ℝ → (ℂ → ℂ) → Prop} (hCF : Pseudo.CollapseFact)
    (hDC : Pseudo.DiskChart) (hQ : Funnel.QCFacts Q) (hS : Annul.Schoenflies)
    (hBJ : AlignM.BasinJordan) (hE : Annul.ExtRiemann) (hO : AlignM.OuterArc)
    (hK : AlignM.KahnFact hS hBJ) (hPM : ModelFacts) (hFun : FunnelFacts Q)
    (hRM : Ident.RiemannMapping) (hQM : CanonProof.QuadMap) (hPU : CoverFacts.PlaneUnif)
    (hCA : CanonProof.CoreArea) (hAC : CanonProof.ArcCount) (Tc : ℕ → ℕ → ℕ → ℕ)
    (hCov : ∀ X : Act hS hBJ 53 FullC, Walks.Cover X.B Tc)
    (hCut : ∀ X : Act hS hBJ 53 FullC, X.CutH) (hWP : ∀ X : Act hS hBJ 53 FullC, X.WholePos)
    (hWt : ∀ X : Act hS hBJ 53 FullC, X.WeightH) : Height.Theorem31 :=
  theorem31 hCF hDC hQ hS hBJ hE hO hK hPM hFun (by norm_num)
    (essQuads_of (CanonProof.canonicalComplete hRM hQM hPU hCA hAC)) Tc hCov hCut
    (fun X => X.leafHom hDC hRM hPU X.full.2) hWP hWt

end MLC.AlignActual
