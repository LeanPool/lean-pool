/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.C19Gauge.BondLimit
public import LeanPool.C19Gauge.Continuity
public import LeanPool.C19Gauge.NativeOverlap
public import LeanPool.C19Gauge.Nontrivial
public import LeanPool.C19Gauge.SmoothLimit
public import LeanPool.C19Gauge.Source
public import LeanPool.C19Gauge.Split
public import LeanPool.C19Gauge.SquareEnergy
public import LeanPool.C19Gauge.TimeCharge
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_no_section :
    ∀ s : LeanGauge.Base → LeanGauge.Total, Continuous s →
      (∀ j, LeanGauge.project (s j) = j) → False :=
  _root_.LeanGauge.no_section

public theorem problem_curved_square :
    (LeanGauge.projected 1 LeanGauge.pFrame *
      LeanGauge.projected LeanGauge.pFrame LeanGauge.qFrame *
      LeanGauge.projected LeanGauge.qFrame 1 * LeanGauge.projected 1 1).im > 0 :=
  _root_.LeanGauge.curved_square

public theorem problem_native_overlap :
    ∀ {S : Type} (p : S → LeanGauge.Q) (u : S → ℂ) (e : LeanDirac.Bond S),
      (∀ x, LeanGauge.UnitQ (p x)) →
      LeanDirac.exteriorAreaBond 19 (LeanGauge.polarized p u) e = e.weight / 2 *
        (Complex.normSq (u e.source) + Complex.normSq (u e.target) -
          2 * (star (u e.source) * LeanGauge.overlap (p e.source) (p e.target) *
            u e.target).re) :=
  _root_.LeanGauge.native_overlap

public theorem problem_cut_gap :
    ∀ {S : Type} [Fintype S] (b : S → Bool) (G : LeanDirac.C19Lattice S),
      LeanDirac.substrateC19Potential 19 (LeanGauge.cutState b) G -
        LeanDirac.substrateC19Potential 19 (LeanGauge.cutState (fun _ => false)) G =
          ∑ e, LeanGauge.cutCost b (LeanDirac.c19Bond G e) :=
  _root_.LeanGauge.cut_gap

public theorem problem_identity_variation :
    ∀ {S : Type} [Fintype S] (r : ℝ) (s v : LeanDirac.State S) (G : LeanDirac.C19Lattice S),
      LeanDirac.AnalyticHasDerivAt
        (fun t => LeanGauge.linkedPotential r (LeanDirac.stateLine s v t) G (fun _ _ => 1))
        (LeanDirac.substratePotentialFirstVariation r s v (LeanDirac.c19Bond G)) 0 :=
  _root_.LeanGauge.identity_variation

public theorem problem_local_symmetry :
    ∀ {S : Type} [Fintype S] (r : ℝ) (s : LeanDirac.State S) (G : LeanDirac.C19Lattice S)
      (L : S → S → ℂ) (g : S → ℂ), (∀ x, Complex.normSq (g x) = 1) →
        LeanGauge.linkedPotential r (LeanGauge.twist s g) G (LeanGauge.shift g L) =
          LeanGauge.linkedPotential r s G L :=
  _root_.LeanGauge.local_symmetry

public theorem problem_discrete_continuity :
    ∀ (h : ℝ) (a current : LeanGauge.Potential),
      (∀ j x, HasDerivAt (LeanGauge.localAction h a j x (current j x)) 0 0) →
      ∀ x : LeanGauge.Site4, ∑ j, LeanGauge.backward h j (current j) x = 0 :=
  _root_.LeanGauge.discrete_continuity

public theorem problem_smooth_maxwell :
    ∀ (h : ℕ → ℝ), (∀ n, 0 < h n) → Filter.Tendsto h Filter.atTop (nhds 0) →
      ∀ (a : ℕ → LeanGauge.Potential) (x : ℕ → LeanGauge.Site4) (j : LeanGauge.Axis)
        (p q : LeanGauge.Axis → LeanGauge.Slice),
        (∀ i n, LeanGauge.Samples (p i) (a n j) (x n) (h n) i i) →
        (∀ i n, LeanGauge.Samples (q i) (a n i) (x n) (h n) i j) →
        ∀ (source : ℕ → ℝ) (current : ℝ), Filter.Tendsto source Filter.atTop (nhds current) →
          (∀ n, HasDerivAt (LeanGauge.localAction (h n) (a n) j (x n) (source n)) 0 0) →
          ∑ i, LeanGauge.eta i * LeanGauge.eta j *
            ((p i).dst 0 0 - (q i).dst 0 0) = current :=
  _root_.LeanGauge.smooth_maxwell

public theorem problem_plane_preserved :
    ∀ {S E : Type} [Fintype S] [Fintype E] (h : ℝ) (b : E → LeanDirac.Bond S)
      (s : ℕ → LeanDirac.State S), LeanGauge.InPlane (s 0) → LeanGauge.InPlane (s 1) →
      (∀ n, s (n + 2) = LeanGauge.advance h b (s n) (s (n + 1))) →
      ∀ n, LeanGauge.InPlane (s n) :=
  _root_.LeanGauge.plane_preserved

public theorem problem_rank_bound :
    ∀ p : LeanGauge.Q, LeanGauge.UnitQ p → ∀ a b : Fin 4 → ℂ,
      (∀ i, (LeanGauge.frameTangent p (a i) (b i)).re = 0) →
      let K := fun i j => LeanGauge.bend (a i) (b i) (a j) (b j)
      K 0 1 * K 2 3 - K 0 2 * K 1 3 + K 0 3 * K 1 2 = 0 :=
  _root_.LeanGauge.rank_bound

public theorem problem_Axial_native_density_limit :
    ∀ (T Z : ℝ → ℝ) (dt dz h : ℝ), h ≠ 0 → HasDerivAt T dt 0 → HasDerivAt Z dz 0 →
      Filter.Tendsto (LeanGauge.Axial.densityAt (fun t => T (h * t) / h) Z)
        (nhdsWithin 0 {0}ᶜ) (nhds ((dt^2 - 12 * dz^2) / 2)) :=
  _root_.LeanGauge.Axial.native_density_limit

public theorem problem_Face_ampere :
    ∀ {S : Type} [AddCommGroup S] [Fintype S] (e : LeanGauge.Face.Steps S)
      (G : LeanDirac.C19Lattice S) (h : ℝ), h ≠ 0 →
      ∀ p s t : LeanDirac.State S, t = LeanGauge.advance h (LeanDirac.c19Bond G) p s →
      ∀ (j : Fin 3) (x : S),
        (LeanGauge.Face.electric h s t j x - LeanGauge.Face.electric h p s j x) / h =
          12 * LeanGauge.Face.magneticCurl e s j x - LeanGauge.Face.current e G s j x :=
  _root_.LeanGauge.Face.ampere

public theorem problem_Face_source_without_matter :
    LeanGauge.Face.current LeanGauge.Face.axes (LeanDirac.periodicC19Geometry 2)
      LeanGauge.Face.longitudinal 2 0 = -912 :=
  _root_.LeanGauge.Face.source_without_matter

public theorem problem_Matter_continuity :
    ∀ {S E : Type} [Fintype S] [Fintype E] (h : ℝ), h ≠ 0 →
      ∀ (p s t : LeanDirac.State S) (b : E → LeanDirac.Bond S),
        t = LeanGauge.advance h b p s → ∀ x : S,
        (LeanGauge.Matter.charge h s t x - LeanGauge.Matter.charge h p s x) / h +
          LeanGauge.Matter.outward s b x = 0 :=
  _root_.LeanGauge.Matter.continuity

public theorem problem_Matter_neutral_mismatch :
    ∀ {S : Type} [AddCommGroup S] [Fintype S] (e : LeanGauge.Face.Steps S)
      (G : LeanDirac.C19Lattice S) (h q : ℝ) (x : S),
      let s := LeanGauge.uniformPair S 19 1
      LeanGauge.Face.charge e h s s x = 0 ∧ LeanGauge.Matter.charge h s s x = 0 ∧
        LeanGauge.Face.current e G s 0 x ≠ q * LeanGauge.Matter.routed e G s 0 x :=
  _root_.LeanGauge.Matter.neutral_mismatch

public theorem problem_Matter_mismatch_exists :
    ∀ {S : Type} [AddCommGroup S] [Fintype S] [Nonempty S]
      (e : LeanGauge.Face.Steps S) (G : LeanDirac.C19Lattice S) (h : ℝ), h ≠ 0 →
      ∃ s : ℕ → LeanDirac.State S,
        (∀ n, s (n + 2) = LeanGauge.advance h (LeanDirac.c19Bond G) (s n) (s (n + 1))) ∧
        ∀ (n : ℕ) (q : ℝ), q ≠ 0 →
          ¬ ∀ x, LeanGauge.Face.charge e h (s n) (s (n + 1)) x =
            q * LeanGauge.Matter.charge h (s n) (s (n + 1)) x :=
  _root_.LeanGauge.Matter.mismatch_exists

public theorem problem_Matter_paired_obstruction :
    ∀ {S : Type} [Fintype S] [AddCommGroup S] (e : LeanGauge.Face.Steps S)
      (G : LeanDirac.C19Lattice S) (s : LeanDirac.State S) (j : Fin 3) (x : S) (q : ℝ),
      q ≠ 0 → LeanGauge.Face.current e G s j x = q * LeanGauge.Matter.routed e G s j x →
      LeanGauge.Face.current e G (LeanGauge.Matter.mirror s) j x =
        q * LeanGauge.Matter.routed e G (LeanGauge.Matter.mirror s) j x →
      LeanGauge.Face.current e G s j x = 0 ∧ LeanGauge.Matter.routed e G s j x = 0 :=
  _root_.LeanGauge.Matter.paired_obstruction
