/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Geometry.NominalSupportGeometry
public import LeanPool.Hilbert16.Proof.Geometry.SupportedRegularLegs
public import LeanPool.Hilbert16.Proof.Geometry.SupportedRectanglePassage
public import LeanPool.Hilbert16.Proof.Analysis.FiniteIntervalGluing
public import Mathlib.Analysis.ODE.Transform

/-! # An actual supported passage through one corner

Source: corrected §2.4 Dulac passage and the host proof, lines 253–280.
Only one corner and a local parameter/input strip are treated here. Finite intersection,
common input bounds and selection of TransitionMaps are proved in the parent.
-/

@[expose] public section

noncomputable section
open Set
open scoped ContDiff
namespace Hilbert16.HostCyclicPassage
open HostSourceFamily
open Hilbert16Target (Plane)

/-- One actual corner passage, with finite regular legs inside the prepared supports.

Source: §2.4, lines 253–280; PROOF_ROUTE Section 2 items 4–5.
DAG: G11B_SupportedCornerTransition. The hypotheses contain geometric charts and tubes,
not an assumed transition. The output need not be positive or lie in the input strip.

Proof:
1. Work at the incoming edge previous k and outgoing edge k. The chart face centers at
parameter zero are precisely the two cuts. The given regular arcs have compact images
inside the interiors of K.incoming k and K.outgoing k. Enlarge their reference time
intervals slightly while remaining in these interiors and away from the saddles.
2. Apply localPassage to the incoming fixed section and the moving face H_p(u,a), and
to the moving face H_p(b,v) and outgoing fixed section. Transversality on the faces
follows from the strictly positive factors A,B and the smooth inverse chart. Smooth
finite-time dependence and compact-product restriction keep every point of the regular
paths in the corresponding compact support, also for nearby moving hitting times.
The reference flight times are strictly positive since the cuts are strictly between
the vertices and the fixed sections; continuity preserves strict positivity.
3. Identify the zero of the incoming transport with the supplied stable section hit,
and the zero of the outgoing transport with the supplied unstable section hit. Use
saddleHalfOrbitComparison on the same normalized rays of the source LocalData to
identify the continued chart branches, then ODE uniqueness on the selected finite
corridors identifies their selected section crossings. No global crossing is chosen.
The nominal positive side enters the interior quadrant by hinward; transversality
makes the incoming coordinate derivative strictly positive there. Shrink the parameter
neighborhood to preserve this sign. Centering at the retained stableCoordinate gives
incoming face coordinate a>0 for all sufficiently small positive section inputs.
4. On a compact parameter ball inside the chart domain the positive factors have a
common positive lower bound. The corrected forward Dulac theorem sends (u,a), 0<a<v,
to (b,v), 0<b<u, by an actual forward solution inside (0,u]×(0,v]. Its output tends
uniformly to zero as a tends to zero: bound it by a constant times a^nu_min, with
nu_min>0. Thus the outgoing regular passage applies for a common positive input bound.
There is no bound on the corner flight time as the input approaches zero.
5. The moving stable and unstable hits tend to zero with p. Reserve a strict margin
inside each retained physical section, shrink parameters and the input radius, and
use continuity of the regular maps to keep the initial and final physical coordinates
inside those sections. All these restrictions are finite and retain an open neighborhood
of zero. Intersect it with G.D.parameters and retain a positive input bound.
6. Concatenate the incoming regular path, corrected corner path and outgoing regular
path. Values match at both faces, and their derivatives equal the same autonomous
field there, so the joined path is an integral curve on the entire closed flight
interval, including the seams. The sums of the strictly positive component durations
give 0<entry<exit<duration. Subtract the outgoing stable center from the physical output
to obtain y. The support clauses follow from steps 2 and 4; the smaller positive
rectangle is contained in G.N.sector by its chart identity. These facts give
IsTransition together with the stronger face and compact-support witnesses below.
-/
theorem supportedCornerTransition {s : ℕ} {d : HostSourceFamily.Data s} {T : ℝ}
    (hT : 0 < T) {D₀ : HostSectionGaps.Data d T} (G : NominalSupportGeometry D₀)
    (hhits : ∀ k : Edge s,
      ContDiffOn ℝ ∞ (D₀.localData k).stableCoordinate D₀.parameters ∧
      ContDiffOn ℝ ∞ (D₀.localData k).unstableCoordinate D₀.parameters)
    (hinward : ∃ a : ℝ, 0 < a ∧ ∀ k : Edge s, ∀ x ∈ Ioo 0 a,
      (finTwoArrowEquiv ℝ) ((D₀.localData k).crossSection.parametrization x) ∈
        ChebyshevData.domain s)
    (k : Edge s) :
    ∃ (W : Set (Parameters s)) (ε : ℝ), IsOpen W ∧ (0 : Parameters s) ∈ W ∧
      W ⊆ G.D.parameters ∧ 0 < ε ∧
      ∀ p ∈ W, ∀ x ∈ Ioo (0 : ℝ) ε, ∃ (y duration : ℝ) (path : ℝ → Plane),
        IsTransition G.D G.N p k x y duration path ∧
        ∃ entry exit a b : ℝ,
          0 < entry ∧ entry < exit ∧ exit < duration ∧
          a ∈ Ioo (0 : ℝ) (G.v k) ∧ b ∈ Ioo (0 : ℝ) (G.u k) ∧
          path entry = G.H k p (G.u k, a) ∧
          path exit = G.H k p (b, G.v k) ∧
          (∀ t ∈ Icc 0 entry, path t ∈ G.K.incoming k) ∧
          (∀ t ∈ Icc entry exit,
            path t ∈ G.H k p '' (Ioc (0 : ℝ) (G.u k) ×ˢ Ioc (0 : ℝ) (G.v k))) ∧
          (∀ t ∈ Icc exit duration, path t ∈ G.K.outgoing k) := by
  obtain ⟨W₁, r, δ, M, hW₁, h01, hsub₁, hr, hδ, hM, hin, hout⟩ :=
    supportedRegularLegs hT G hhits hinward k
  obtain ⟨W₂, η, hW₂, h02, hsub₂, hη, hηv, hcorner⟩ :=
    supportedRectanglePassage G k δ hδ
  refine ⟨W₁ ∩ W₂, min r (η / M), hW₁.inter hW₂, ⟨h01, h02⟩,
    fun p hp ↦ hsub₁ hp.1, lt_min hr (div_pos hη hM), ?_⟩
  intro p hp x hx
  obtain ⟨hxmem, a, t₁, α, ha, haM, ht₁, hα, hα0, hαend, hαK⟩ :=
    hin p hp.1 x ⟨hx.1, hx.2.trans_le (min_le_left _ _)⟩
  have haη : a < η := by
    have hxm := (lt_div_iff₀ hM).mp (hx.2.trans_le (min_le_right _ _))
    nlinarith
  obtain ⟨b, t₂, β, hb, hbδ, ht₂, hβ, hβ0, hβend, hβK⟩ :=
    hcorner p hp.2 a ⟨ha, haη⟩
  obtain ⟨y, t₃, χ, hymem, ht₃, hχ, hχ0, hχend, hχK⟩ :=
    hout p hp.1 b ⟨hb.1, hbδ⟩
  let β' : ℝ → Plane := fun t ↦ β (t - t₁)
  let χ' : ℝ → Plane := fun t ↦ χ (t - (t₁ + t₂))
  have hβ' : IsIntegralCurveOn β' (fun _ ↦ parameterField d T p)
      (Icc t₁ (t₁ + t₂)) := by
    apply (hβ.comp_sub t₁).mono
    intro t ht
    rw [mem_vadd_set_iff_neg_vadd_mem]
    change 0 ≤ -t₁ + t ∧ -t₁ + t ≤ t₂
    constructor <;> linarith [ht.1, ht.2]
  have hχ' : IsIntegralCurveOn χ' (fun _ ↦ parameterField d T p)
      (Icc (t₁ + t₂) (t₁ + t₂ + t₃)) := by
    apply (hχ.comp_sub (t₁ + t₂)).mono
    intro t ht
    rw [mem_vadd_set_iff_neg_vadd_mem]
    change 0 ≤ -(t₁ + t₂) + t ∧ -(t₁ + t₂) + t ≤ t₃
    constructor <;> linarith [ht.1, ht.2]
  obtain ⟨γ, hγ, hγα, hγβ⟩ := finiteIntervalGluing
    (fun _ ↦ parameterField d T p) 0 t₁ (t₁ + t₂) ht₁.le (by linarith)
    α β' hα hβ' (by simpa [β'] using hαend.trans hβ0.symm)
  have hjoin : γ (t₁ + t₂) = χ' (t₁ + t₂) := by
    rw [hγβ ⟨by linarith, le_rfl⟩]
    simpa [β', χ'] using hβend.trans hχ0.symm
  obtain ⟨path, hpath, hpathγ, hpathχ⟩ := finiteIntervalGluing
    (fun _ ↦ parameterField d T p) 0 (t₁ + t₂) (t₁ + t₂ + t₃)
    (by linarith) (by linarith) γ χ' hγ hχ' hjoin
  have hleft : EqOn path α (Icc 0 t₁) := by
    intro t ht
    exact (hpathγ ⟨ht.1, by linarith [ht.2]⟩).trans (hγα ht)
  have hmiddle : EqOn path β' (Icc t₁ (t₁ + t₂)) := by
    intro t ht
    exact (hpathγ ⟨by linarith [ht.1], ht.2⟩).trans (hγβ ht)
  have hinK : ∀ t ∈ Icc 0 t₁, path t ∈ G.K.incoming k := by
    intro t ht
    rw [hleft ht]
    exact hαK t ht
  have hcornerK : ∀ t ∈ Icc t₁ (t₁ + t₂),
      path t ∈ G.H k p '' (Ioc (0 : ℝ) (G.u k) ×ˢ Ioc (0 : ℝ) (G.v k)) := by
    intro t ht
    rw [hmiddle ht]
    exact hβK (t - t₁) ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have houtK : ∀ t ∈ Icc (t₁ + t₂) (t₁ + t₂ + t₃), path t ∈ G.K.outgoing k := by
    intro t ht
    rw [hpathχ ht]
    exact hχK (t - (t₁ + t₂)) ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hsector : ∀ t ∈ Icc t₁ (t₁ + t₂), path t ∈ G.N.sector p k := by
    obtain ⟨hu, hv, _, hbox, _⟩ := G.charts k
    intro t ht
    rw [(hbox p (hsub₂ hp.2)).2.2.2]
    rcases hcornerK t ht with ⟨z, hz, hzpath⟩
    refine ⟨z, ⟨⟨hz.1.1, ?_⟩, ⟨hz.2.1, ?_⟩⟩, hzpath⟩
    · linarith [hz.1.2]
    · linarith [hz.2.2]
  refine ⟨y, t₁ + t₂ + t₃, path, ?_, t₁, t₁ + t₂, a, b,
    ht₁, by linarith, by linarith, ⟨ha, haη.trans hηv⟩, hb, ?_, ?_,
    hinK, hcornerK, houtK⟩
  · refine ⟨hsub₁ hp.1, hx.1, hxmem, hymem, by linarith, hpath, ?_, ?_,
      t₁, t₁ + t₂, ht₁, by linarith, by linarith,
      fun t ht ↦ (G.support_sub k).1 (hinK t ht), hsector,
      fun t ht ↦ (G.support_sub k).2.2 (houtK t ht)⟩
    · exact (hleft ⟨le_rfl, ht₁.le⟩).trans hα0
    · rw [hpathχ ⟨by linarith, le_rfl⟩]
      simpa [χ'] using hχend
  · exact (hleft ⟨ht₁.le, le_rfl⟩).trans hαend
  · rw [hmiddle ⟨by linarith, le_rfl⟩]
    simpa [β'] using hβend

end Hilbert16.HostCyclicPassage
