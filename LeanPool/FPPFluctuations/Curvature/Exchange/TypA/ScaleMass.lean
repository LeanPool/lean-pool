/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Exchange.XDefs.Basic
import LeanPool.FPPFluctuations.Curvature.Exchange.TypA.Confinement
import LeanPool.FPPFluctuations.Curvature.Exchange.TypA.Input
import LeanPool.FPPFluctuations.Curvature.Exchange.TypA.Mass
import LeanPool.FPPFluctuations.Curvature.Exchange.TypA.MassEvents
import LeanPool.FPPFluctuations.Curvature.Exchange.TypA.MatchCount
import LeanPool.FPPFluctuations.Curvature.Exchange.TypA.OptionEnds
import LeanPool.FPPFluctuations.Curvature.Exchange.TypA.Shell
import LeanPool.FPPFluctuations.Curvature.Exchange.TypA.Typical
import LeanPool.FPPFluctuations.Curvature.Marks.Good.Scales

/-! Pairing the good events and evaluating their discarded mass at a fixed problem scale. -/

public section

open MeasureTheory Set
open scoped NNReal ENNReal

namespace FPPCurvature

open CurvatureVariance FPPLattice

private theorem typA_product_le_square {n : ℝ} (hn : 0 < n) {a b : ℝ≥0∞}
    (ha : a ≤ ENNReal.ofReal (n ^ (1 : ℝ))) (hb : b ≤ ENNReal.ofReal (n ^ (1 : ℝ))) :
    a * b ≤ ENNReal.ofReal (n ^ (2 : ℝ)) := by
  refine (mul_le_mul' ha hb).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add hn]
  norm_num

private theorem typA_compl_inter_three {α : Type*} (A B C : Set α) :
    ((A ∩ B) ∩ C)ᶜ = Aᶜ ∪ Bᶜ ∪ Cᶜ := by
  rw [compl_inter, compl_inter]

open Classical in
/-- A good site `o` of the marks estimates for the problem `q`: it is an encounter, most radii pass
and every short option moves little. -/
private abbrev TypAMarksGood (μ : PtNorm 1) (t : ℝ) (k L d : ℕ) (h₀ A₀ D₀ δ σ height n β : ℝ)
    (q : LayerProblem) (o : Site) (ω : RSample) : Prop :=
    ((o.1 : ℤ), o.2) ∈ encounterSet μ t (k ^ 20) L 0 q.m (problemInitPrice μ t q)
      (problemFinalPrice μ t q) (Real.log ((k ^ 20 : ℕ) : ℝ) ^ A₀)
      (2 * ((k ^ 20 : ℕ) : ℝ) ^ (1 - h₀ / 8 + h₀ / 32)) (primaryField ω) ∧
    (1 - δ / 4) * ((radiiExps (k ^ 20) L (h₀ / 8) (h₀ / 4)).card : ℝ) ≤
      (((radiiExps (k ^ 20) L (h₀ / 8) (h₀ / 4)).filter fun j =>
        RadiusPasses μ t L 0 q.m (problemInitPrice μ t q) (problemFinalPrice μ t q)
        σ D₀ height 4
          (2 ^ j) (siteVertex L d o) (primaryField ω)).card : ℝ) ∧
    (∀ (J : Cls) (κ : OptionKind), κ.IsAdmissible (siteCell d o.2) →
      ∀ W : OptionWalk L d q.m o.1 κ,
        IsShortOption μ t L d q β J
          (primaryField ω) (auxField ω) W →
        ∀ j ∈ radiiExps (k ^ 20) L (h₀ / 8) (h₀ / 4),
          |((W.y₁ - o.2 * (respShift μ k t : ℤ) : ℤ) : ℝ)| ≤
              n ^ (-(h₀ / 2)) * scaleW μ ((2 : ℝ) ^ j * (k ^ 19 : ℕ)) t ∧
          |((W.y₁ - boolShift d κ.dispCut - o.2 * (respShift μ k t : ℤ) : ℤ) : ℝ)| ≤
              n ^ (-(h₀ / 2)) * scaleW μ ((2 : ℝ) ^ j * (k ^ 19 : ℕ)) t)

/-- The conclusion of the marks estimates for one problem `q`: events, one for each site, on which
the site is good and whose complements carry little mass. -/
private abbrev TypAMarksEvents (F : Measure ℝ≥0) (μ : PtNorm 1) (t : ℝ) (k L d : ℕ)
    (h₀ A₀ D₀ δ σ height n β C c : ℝ) (q : LayerProblem) : Prop :=
  ∃ G : Site → Set RSample, (∀ o, MeasurableSet (G o)) ∧
    (∀ o ∈ siteSet h₀ (k ^ 20) L d q.m, ∀ ω ∈ G o,
      TypAMarksGood μ t k L d h₀ A₀ D₀ δ σ height n β q o ω) ∧
    ∑ o ∈ siteSet h₀ (k ^ 20) L d q.m, ∫⁻ ω in (G o)ᶜ,
        ENNReal.ofReal (siteLambda μ t L d (k ^ 20) q β ω o) ∂sampleLaw F ≤
      ENNReal.ofReal (C * n ^ (-c))

/-- A good site `o` of the window estimates for the problem `q`: if it is an encounter whose short
options move little, then a small shell functional gives the lag, height and margin bounds. -/
private abbrev TypAWindowGood (μ : PtNorm 1) (t : ℝ) (k L d : ℕ)
    (h₀ A₀ c₁ uStar ε Cε lam Z η CZ B' n β : ℝ) (q : LayerProblem) (o : Site) (ω : RSample) :
    Prop :=
    ((o.1 : ℤ), o.2) ∈ encounterSet μ t (k ^ 20) L 0 q.m (problemInitPrice μ t q)
      (problemFinalPrice μ t q) (Real.log ((k ^ 20 : ℕ) : ℝ) ^ A₀)
      (2 * ((k ^ 20 : ℕ) : ℝ) ^ (1 - h₀ / 8 + h₀ / 32)) (primaryField ω) →
    (∀ (J : Cls) (κ : OptionKind), κ.IsAdmissible (siteCell d o.2) →
      ∀ W : OptionWalk L d q.m o.1 κ,
        IsShortOption μ t L d q β J
          (primaryField ω) (auxField ω) W →
        ∀ j ∈ radiiExps (k ^ 20) L (h₀ / 8) (h₀ / 4),
          |((W.y₁ - o.2 * (respShift μ k t : ℤ) : ℤ) : ℝ)| ≤
              n ^ (-(h₀ / 2)) * scaleW μ ((2 : ℝ) ^ j * (k ^ 19 : ℕ)) t ∧
          |((W.y₁ - boolShift d κ.dispCut - o.2 * (respShift μ k t : ℤ) : ℤ) : ℝ)| ≤
              n ^ (-(h₀ / 2)) * scaleW μ ((2 : ℝ) ^ j * (k ^ 19 : ℕ)) t) →
    ∀ j ∈ radiiExps (k ^ 20) L (h₀ / 8) (h₀ / 4),
    shellZ μ t ((((o.2 * (d : ℤ)) : ℤ) : ℝ) - t * ((o.1 : ℤ) * L)) L
        (4 * n ^ (101 / 100 : ℝ)) c₁ uStar ε Cε lam (o.1 : ℤ)
        ((2 : ℝ) ^ j * L) (primaryField ω) ≤ ENNReal.ofReal Z →
    4 * β ≤ η * scaleR μ ((2 : ℝ) ^ j * L) t ∧
    3 * ((2 : ℝ) ^ j * L) * n ^ (h₀ / 32) ≤ ((o.1 * k ^ 19 : ℕ) : ℝ) ∧
    3 * ((2 : ℝ) ^ j * L) * n ^ (h₀ / 32) ≤ (((q.m - o.1) * k ^ 19 : ℕ) : ℝ) ∧
    ∀ h : ℝ, 0 < h → h ≤ 1 / 16 →
    (∀ (J : Cls) (W : FullWalk L q.m) (v M : ℝ),
      fullValue μ t L q J (primaryField ω) W = (v : EReal) →
      levelMin μ t L q J (primaryField ω) = (M : EReal) → v ≤ M + 4 * β →
      ∀ z ∈ W.walk.support,
        |scaledU (siteVertex L d o) ((2 : ℝ) ^ j * L) z| ≤ h →
        |scaledY μ t (siteVertex L d o) ((2 : ℝ) ^ j * L) z| ≤
          n ^ (-(h₀ / 2)) + CZ * (2 * h + (k ^ 19 : ℝ) / ((2 : ℝ) ^ j * L)) ^ (1 / 20 : ℝ)) ∧
    (∀ (J : Cls) (κ : OptionKind), κ.IsAdmissible (siteCell d o.2) →
      ∀ W : OptionWalk L d q.m o.1 κ,
      IsShortOption μ t L d q β J (primaryField ω) (auxField ω) W →
      (∀ z ∈ W.pre.support ++ W.post.support,
        |scaledU (siteVertex L d o) ((2 : ℝ) ^ j * L) z| ≤ h →
        |scaledY μ t (siteVertex L d o) ((2 : ℝ) ^ j * L) z| ≤
          n ^ (-(h₀ / 2)) + CZ * (2 * h + (k ^ 19 : ℝ) / ((2 : ℝ) ^ j * L)) ^ (1 / 20 : ℝ)) ∧
      ∀ z ∈ W.mid.support,
        |scaledU (siteVertex L d o) ((2 : ℝ) ^ j * L) z| ≤ h →
        |scaledY μ t (siteVertex L d o) ((2 : ℝ) ^ j * L) z| ≤
          n ^ (-(h₀ / 2)) + CZ * (2 * h + (k ^ 19 : ℝ) / ((2 : ℝ) ^ j * L)) ^ (1 / 20 : ℝ) +
            Real.log n ^ B' * scaleW μ ((k : ℝ) ^ 19) t / scaleW μ ((2 : ℝ) ^ j * L) t)

/-- The conclusion of the window estimates for one problem `q`: an event of large probability on
which every site is good. -/
private abbrev TypAWindowEvent (F : Measure ℝ≥0) (μ : PtNorm 1) (t : ℝ) (k L d : ℕ)
    (h₀ A₀ c₁ uStar ε Cε lam Z η CZ B' n β Cw : ℝ) (q : LayerProblem) : Prop :=
  ∃ G : Set RSample, MeasurableSet G ∧
    sampleLaw F Gᶜ ≤ ENNReal.ofReal (Cw * n ^ (-100 : ℝ)) ∧ ∀ ω ∈ G,
    ∀ o ∈ siteSet h₀ (k ^ 20) L d q.m,
      TypAWindowGood μ t k L d h₀ A₀ c₁ uStar ε Cε lam Z η CZ B' n β q o ω

open Classical in
/-- At a pair of good sites the pair sample is typical: the short options are confined to the small
windows and few radii fail to match. -/
private theorem typA_mem_typicalSet_of_good (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (μ : PtNorm 1) (t : ℝ) (k : ℕ) (h₀ B₀ : ℝ) (pr : LayerProblem)
    (c₁ uStar ε Cε lam Z Cpl Bpl D₁ D₀ D σ σ' b h CZ B' g A₀ Cct η pstar : ℝ)
    (B : ℕ) {CT : ℝ≥0∞} (Test : Site → Site → ℕ → Set PairSample)
    (T : (o ō : Site) → (r : ℕ) → LocalChange (fun c : Bool × RCoord => coordLaw F c.2.1)
      (pairRegion (changeRegion t r (scaleW μ r t) D (siteVertex (k ^ 19) (respShift μ k t) o))
        (siteShift (k ^ 19) (respShift μ k t) o ō)) CT)
    (hkpos : 0 < k) (hh₀ : 0 ≤ h₀) (hZ : 0 ≤ Z) (hh : 0 < h) (hh' : h < 1 / 16)
    (hbD : b < D / 2) (hg : 0 ≤ g) (hCct : Cct ≤ D₁) (hCpl : 1 ≤ Cpl) (hBpl : A₀ ≤ Bpl)
    (o ō : Site) (z : PairSample) :
    let L := k ^ 19
    let d := respShift μ k t
    let n : ℝ := (k : ℝ) ^ 20
    let N := 4 * n ^ (101 / 100 : ℝ)
    let β := lagWindow μ t B₀ (k ^ 20) L
    let ρ := Cpl * Real.log n ^ Bpl
    let p (e : Bool) := pairProblem pr (refProblem μ t (h₀ / 100) k) e
    let I := radiiExps (k ^ 20) L (h₀ / 8) (h₀ / 4)
    let R := markRadii h₀ k
    let δ : ℝ := 1 / 200
    let s (e : Bool) := pairSite o ō e
    let ω (e : Bool) := sampleOf e z
    1 ≤ Real.log n →
    (∀ r : ℝ, (L : ℝ) ≤ r → g * (r / L) ^ (1 / 10 : ℝ) * scaleR μ L t ≤ scaleR μ r t) →
    (∀ r V W : ℝ, n ^ (1 / 20 - h₀ / 4) ≤ r / (k : ℝ) ^ 19 → 0 ≤ V →
      g ^ 2 * (r / (k : ℝ) ^ 19) ^ (1 / 5 : ℝ) * V ≤ W → 0 < W →
      1 ≤ ⌊h * r / (k : ℝ) ^ 19⌋₊ ∧
        n ^ (-(h₀ / 2)) + CZ * (2 * h + (k : ℝ) ^ 19 / r) ^ (1 / 20 : ℝ) +
          Real.log n ^ B' * V / W ≤ b) →
    (∀ e : Bool, s e ∈ siteSet h₀ (k ^ 20) L d (p e).m) →
    (∀ e : Bool, TypAMarksGood μ t k L d h₀ A₀ D₀ δ σ (1 / 16) n β (p e) (s e) (ω e)) →
    (∀ e : Bool, TypAMarksGood μ t k L d h₀ A₀ D₀ δ σ' (b / 10) n β (p e) (s e) (ω e)) →
    (∀ e : Bool, TypAWindowGood μ t k L d h₀ A₀ c₁ uStar ε Cε lam Z η CZ B' n β (p e) (s e)
      (ω e)) →
    (∀ e : Bool, OptionFloor μ t L d (p e) (s e) (ρ * scaleR μ L t) (ω e) ∧
      LayerEndsAt μ t L (n ^ 4) (ρ * scaleR μ L t) (ρ * scaleW μ L t) (primaryField (ω e)) ∧
      ∀ κ : OptionKind, κ.IsAdmissible (siteCell d (s e).2) →
        LayerEndsAt μ t L (n ^ 4) (ρ * scaleR μ L t) (ρ * scaleW μ L t)
          (κ.field L t d (s e).1 (primaryField (ω e)) (auxField (ω e)))) →
    (∀ e : Bool, ∀ j ∈ I, (∀ J, levelMin μ t L (p e) J (primaryField (ω e)) ≠ ⊤) →
      ShellTestOn μ t L d N c₁ uStar ε Cε lam Z ((2 : ℝ) ^ j * L) (fun _ => True) (s e) (ω e) →
      CenterBound μ t L d (p e) (s e) ((2 : ℝ) ^ j * L) Cct (ω e)) →
    (∀ e : Bool,
      (∀ J : Cls, (∃! W : FullWalk L (p e).m, IsLexOptimal μ t L (p e) J (ω e) W) ∧
        levelMin μ t L (p e) J (primaryField (ω e)) ≠ ⊥ ∧
        levelMin μ t L (p e) J (primaryField (ω e)) ≠ ⊤) ∧
      ArraysAttained μ t L (p e) (ω e)) →
    ((R.filter fun r => z ∉ shellTest μ t k h₀ c₁ uStar ε Cε lam Z D o ō r).card : ℝ) ≤
      δ * R.card →
    ((R.filter fun r => z ∉ Test o ō r).card : ℝ) ≤ δ * R.card →
    ((R.filter fun r => z ∉ guardSafe μ t k h₀ c₁ uStar ε Cε lam Z D B pstar o ō r
      (T o ō r)).card : ℝ) ≤ δ * R.card →
    z ∈ TypicalSet F μ t k h₀ B₀ pr c₁ uStar ε Cε lam Z Cpl Bpl D₁ D₀ D (min 1 σ) (min 1 σ') b h B
      pstar o ō (Test o ō) (T o ō) := by
  dsimp only
  intro hlog hGrowth hWindowError hsO hGA hGB hGW hGO hGC hA' hS hT hG
  let L := k ^ 19
  let d := respShift μ k t
  let n : ℝ := (k : ℝ) ^ 20
  let N := 4 * n ^ (101 / 100 : ℝ)
  let β := lagWindow μ t B₀ (k ^ 20) L
  let p (e : Bool) := pairProblem pr (refProblem μ t (h₀ / 100) k) e
  let I := radiiExps (k ^ 20) L (h₀ / 8) (h₀ / 4)
  let R := markRadii h₀ k
  let rj (j : ℕ) : ℝ := (2 : ℝ) ^ j * L
  let Shell (o ō : Site) (r : ℕ) := shellTest μ t k h₀ c₁ uStar ε Cε lam Z D o ō r
  let s (e : Bool) := pairSite o ō e
  let ω (e : Bool) := sampleOf e z
  have hId : I.image (fun j => 2 ^ j * L) = R := typA_markRadii_image h₀ hh₀ hkpos
  have hrad {j : ℕ} (hj : j ∈ I) : 2 ^ j * L ∈ R :=
    hId ▸ Finset.mem_image_of_mem _ hj
  have hsz {j : ℕ} (hj : j ∈ I) (hS : z ∈ Shell o ō (2 ^ j * L)) (e : Bool) :
      ShellTestOn μ t L d N c₁ uStar ε Cε lam Z (rj j) (fun _ => True) (s e) (ω e) := by
    have H := typA_shellTestOn_of_mem_shellTest μ t k h₀ c₁ uStar ε Cε lam Z D
      o ō (2 ^ j * L) (hrad hj) z hS e e
    rw [assignment_self] at H
    simpa only [s, ω, L, d, N, n, rj, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using H
  have hconf : ∀ r ∈ R, z ∈ Shell o ō r → ∀ e : Bool,
      ShortConfined μ t L d (p e) β (s e) ((s e).1 - ⌊h * r / L⌋₊) ((s e).1 + ⌊h * r / L⌋₊)
        (windowHeights t L d (s e) r h b (scaleW μ r t) (-1))
        (windowHeights t L d (s e) r h b (scaleW μ r t) 1)
        {x | |relHeight t (siteVertex L d (s e)) (edgeMidpoint x)| < D / 2 * scaleW μ r t}
        (ω e) := by
    intro r hr hrS e
    rw [← hId] at hr
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hr
    have hgood := hGA e
    have har : ((2 ^ j * L : ℕ) : ℝ) = rj j := by simp only [rj, Nat.cast_mul, Nat.cast_pow,
    Nat.cast_ofNat]
    have hR : (L : ℝ) ≤ rj j := by
      dsimp [rj]
      exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))
    apply typA_confined_on_shell μ t k h₀ B₀ c₁ uStar ε Cε lam Z h b D CZ B' g
      (p e) (s e) (ω e) (2 ^ j * L) hkpos hh₀ hZ hh
      (by linarith only [hh']) hbD hg (good_site_bounds (hsO e)).1.le (hrad hj)
      (by simpa only [har] using hsz hj hrS e)
      (by simpa only [har] using (hGrowth (rj j) hR))
      (by simpa only [har, Nat.cast_pow, L] using
        hWindowError (rj j) (scaleW μ L t) (scaleW μ (rj j) t))
    intro hZ'
    have H := hGW e hgood.1 hgood.2.2 j hj
      (by simpa only [har, rj, L, Int.cast_natCast, Nat.cast_pow] using hZ')
    exact ⟨by simpa only [har, rj, L, Nat.cast_pow] using H.2.1,
      by simpa only [har, rj, L, Nat.cast_pow] using H.2.2.1,
      by simpa only [har, rj, L, Nat.cast_pow] using (H.2.2.2 h hh hh'.le).2⟩
  have hIbad' := typA_match_failures_le μ t k h₀ pr c₁ uStar ε Cε lam Z Cpl Bpl D₁ D₀ D σ σ' b
    o ō z hkpos hh₀
    (fun e => (hGA e).2.1)
    (fun e => (hGB e).2.1) hA'
    (fun e => hGO e) (by
      intro e
      have hslack := typA_log_slack_le hlog hCpl hBpl (zero_le_one.trans hCpl)
      have H := typA_encounter_of_mem_encounterSet μ t _ L _ _ _ _ _
        (Cpl * Real.log n ^ Bpl) _ _ _
        (by simpa only [one_mul, n, Nat.cast_pow] using hslack) (pow_pos hkpos _)
        (hGA e).1
      simpa only [L, Nat.cast_pow, respShift] using H) (by
      intro r hr hrS e
      change r ∈ R at hr
      rw [← hId] at hr
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hr
      have hcentS := hGC e j hj
        (fun J => ((hA' e).1 J).2.2) (hsz hj hrS e)
      have hrpos : 0 < rj j := by dsimp [rj, L]; positivity
      simpa only [rj, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using
        typA_centerBound_mono hrpos hCct hcentS)
  exact typA_mem_typicalSet F μ t k h₀ B₀ pr c₁ uStar ε Cε lam Z Cpl Bpl D₁ D₀ D
    (min 1 σ) (min 1 σ') b h B pstar o ō (Test o ō) (T o ō) z
    (fun e => (hA' e).1) hconf hS hIbad' hT hG

open Classical in
private theorem typA_mass_of_events_core_part1 (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (μ : PtNorm (1 : ℕ)) (t : ℝ) (k : ℕ) (h₀ B₀ : ℝ) (pr : LayerProblem)
    (c₁ uStar ε Cε lam Z Cpl Bpl D₁ D₀ D σ σ' b h CZ B' g A₀ Cct η pstar : ℝ) (B : ℕ) {CT : ℝ≥0∞}
    (Test : Site → Site → ℕ → Set PairSample)
    (T : (o ō : Site) → (r : ℕ) → LocalChange (fun (c : Bool × RCoord) ↦ coordLaw F c.2.1)
        (pairRegion (changeRegion t (↑r : ℝ) (scaleW μ (↑r : ℝ) t) D (siteVertex (k ^ (19 : ℕ))
        (respShift μ k t) o)) (siteShift (k ^ (19 : ℕ)) (respShift μ k t) o ō)) CT)
    (c₅ c₆ C₅ C₆ Co Cw Cc : ℝ) (hkpos : (0 : ℕ) < k) (hh₀ : (0 : ℝ) ≤ h₀) (hZ : (0 : ℝ) ≤ Z)
    (hh : (0 : ℝ) < h) (hh' : h < (1 / 16 : ℝ)) (hbD : b < D / (2 : ℝ)) (hg : (0 : ℝ) ≤ g)
    (hCct : Cct ≤ D₁) (hCpl : (1 : ℝ) ≤ Cpl) (hBpl : A₀ ≤ Bpl)
    (hlog : (1 : ℝ) ≤ Real.log ((↑k : ℝ) ^ (20 : ℕ)))
    (hGrowth : ∀ (r : ℝ), (↑(k ^ (19 : ℕ)) : ℝ) ≤ r → g * (r / (↑(k ^ (19 : ℕ)) : ℝ)) ^ (1 / 10 :
        ℝ) * scaleR μ (↑(k ^ (19 : ℕ)) : ℝ) t ≤ scaleR μ r t)
    (hWindowError : ∀ (r V W : ℝ), ((↑k : ℝ) ^ (20 : ℕ)) ^ ((1 / 20 : ℝ) - h₀ / (4 : ℝ)) ≤ r / (↑k
        : ℝ) ^ (19 : ℕ) → (0 : ℝ) ≤ V → g ^ (2 : ℕ) * (r / (↑k : ℝ) ^ (19 : ℕ)) ^ (1 / 5 : ℝ) * V
        ≤ W → (0 : ℝ) < W → (1 : ℕ) ≤ ⌊h * r / (↑k : ℝ) ^ (19 : ℕ)⌋₊ ∧ ((↑k : ℝ) ^ (20 : ℕ)) ^
        (-(h₀ / (2 : ℝ))) + CZ * ((2 : ℝ) * h + (↑k : ℝ) ^ (19 : ℕ) / r) ^ (1 / 20 : ℝ) + Real.log
        ((↑k : ℝ) ^ (20 : ℕ)) ^ B' * V / W ≤ b)
    (htestA : ∀ (e : Bool), TypAMarksEvents F μ t k (k ^ (19 : ℕ)) (respShift μ k t) h₀ A₀ D₀ (1 /
        200 : ℝ) σ (1 / 16 : ℝ) ((↑k : ℝ) ^ (20 : ℕ)) (lagWindow μ t B₀ (k ^ (20 : ℕ)) (k ^ (19 :
        ℕ))) C₅ c₅ (pairProblem pr (refProblem μ t (h₀ / (100 : ℝ)) k) e))
    (htestB : ∀ (e : Bool), TypAMarksEvents F μ t k (k ^ (19 : ℕ)) (respShift μ k t) h₀ A₀ D₀ (1 /
        200 : ℝ) σ' (b / (10 : ℝ)) ((↑k : ℝ) ^ (20 : ℕ)) (lagWindow μ t B₀ (k ^ (20 : ℕ)) (k ^ (19
        : ℕ))) C₆ c₆ (pairProblem pr (refProblem μ t (h₀ / (100 : ℝ)) k) e))
    (hwindow : ∀ (e : Bool), TypAWindowEvent F μ t k (k ^ (19 : ℕ)) (respShift μ k t) h₀ A₀ c₁
        uStar ε Cε lam Z η CZ B' ((↑k : ℝ) ^ (20 : ℕ)) (lagWindow μ t B₀ (k ^ (20 : ℕ)) (k ^ (19 :
        ℕ))) Cw (pairProblem pr (refProblem μ t (h₀ / (100 : ℝ)) k) e))
    (hoptions : ∀ (e : Bool), ∃ (G : Set RSample), MeasurableSet G ∧ (sampleLaw F : Set RSample →
        ℝ≥0∞) Gᶜ ≤ ENNReal.ofReal (Co * ((↑k : ℝ) ^ (20 : ℕ)) ^ (-100 : ℝ)) ∧ ∀ ω ∈ G, ∀ o ∈
        siteSet h₀ (k ^ (20 : ℕ)) (k ^ (19 : ℕ)) (respShift μ k t) (pairProblem pr (refProblem μ t
        (h₀ / (100 : ℝ)) k) e).m, OptionFloor μ t (k ^ (19 : ℕ)) (respShift μ k t) (pairProblem pr
        (refProblem μ t (h₀ / (100 : ℝ)) k) e) o (Cpl * Real.log ((↑k : ℝ) ^ (20 : ℕ)) ^ Bpl *
        scaleR μ (↑(k ^ (19 : ℕ)) : ℝ) t) ω ∧ LayerEndsAt μ t (k ^ (19 : ℕ)) (((↑k : ℝ) ^ (20 :
        ℕ)) ^ (4 : ℕ)) (Cpl * Real.log ((↑k : ℝ) ^ (20 : ℕ)) ^ Bpl * scaleR μ (↑(k ^ (19 : ℕ)) :
        ℝ) t) (Cpl * Real.log ((↑k : ℝ) ^ (20 : ℕ)) ^ Bpl * scaleW μ (↑(k ^ (19 : ℕ)) : ℝ) t)
        (primaryField ω) ∧ ∀ (κ : OptionKind), OptionKind.IsAdmissible (siteCell (respShift μ k t)
        o.2) κ → LayerEndsAt μ t (k ^ (19 : ℕ)) (((↑k : ℝ) ^ (20 : ℕ)) ^ (4 : ℕ)) (Cpl * Real.log
        ((↑k : ℝ) ^ (20 : ℕ)) ^ Bpl * scaleR μ (↑(k ^ (19 : ℕ)) : ℝ) t) (Cpl * Real.log ((↑k : ℝ)
        ^ (20 : ℕ)) ^ Bpl * scaleW μ (↑(k ^ (19 : ℕ)) : ℝ) t) (OptionKind.field (k ^ (19 : ℕ)) t
        (respShift μ k t) (↑o.1 : ℤ) κ (primaryField ω) (auxField ω)))
    (hcenter : ∀ (e : Bool), ∃ (G : Set RSample), MeasurableSet G ∧ (sampleLaw F : Set RSample →
        ℝ≥0∞) Gᶜ ≤ ENNReal.ofReal (Cc * ((↑k : ℝ) ^ (20 : ℕ)) ^ (-100 : ℝ)) ∧ ∀ ω ∈ G, ∀ o ∈
        siteSet h₀ (k ^ (20 : ℕ)) (k ^ (19 : ℕ)) (respShift μ k t) (pairProblem pr (refProblem μ t
        (h₀ / (100 : ℝ)) k) e).m, ∀ j ∈ radiiExps (k ^ (20 : ℕ)) (k ^ (19 : ℕ)) (h₀ / (8 : ℝ)) (h₀
        / (4 : ℝ)), (∀ (J : Cls), levelMin μ t (k ^ (19 : ℕ)) (pairProblem pr (refProblem μ t (h₀
        / (100 : ℝ)) k) e) J (primaryField ω) ≠ ⊤) → ShellTestOn μ t (k ^ (19 : ℕ)) (respShift μ k
        t) ((4 : ℝ) * ((↑k : ℝ) ^ (20 : ℕ)) ^ (101 / 100 : ℝ)) c₁ uStar ε Cε lam Z ((2 : ℝ) ^ j *
        (↑(k ^ (19 : ℕ)) : ℝ)) (fun (_x : ℤ × ℤ) ↦ True) o ω → CenterBound μ t (k ^ (19 : ℕ))
        (respShift μ k t) (pairProblem pr (refProblem μ t (h₀ / (100 : ℝ)) k) e) o ((2 : ℝ) ^ j *
        (↑(k ^ (19 : ℕ)) : ℝ)) Cct ω) :
    let L : ℕ := k ^ (19 : ℕ)
    let d : ℕ := respShift μ k t
    let p : Bool → LayerProblem := fun (e : Bool) ↦ pairProblem pr (refProblem μ t (h₀ / (100 :
        ℝ)) k) e
    let O : Bool → Finset Site := fun (e : Bool) ↦ siteSet h₀ (k ^ (20 : ℕ)) L d (p e).m
    let δ : ℝ := (1 / 200 : ℝ)
    let GA : Bool → Site → Set RSample := fun (e : Bool) ↦ Exists.choose (htestA e)
    ∀
      (_hGAdata : ∀ (e : Bool), ∀ o ∈ siteSet h₀ (k ^ (20 : ℕ)) (k ^ (19 : ℕ)) (respShift μ k t)
          (pairProblem pr (refProblem μ t (h₀ / (100 : ℝ)) k) e).m, ∀ ω ∈ Exists.choose (htestA e)
          o, TypAMarksGood μ t k (k ^ (19 : ℕ)) (respShift μ k t) h₀ A₀ D₀ (1 / 200 : ℝ) σ (1 / 16
          : ℝ) ((↑k : ℝ) ^ (20 : ℕ)) (lagWindow μ t B₀ (k ^ (20 : ℕ)) (k ^ (19 : ℕ))) (pairProblem
          pr (refProblem μ t (h₀ / (100 : ℝ)) k) e) o ω),
    let GB : Bool → Site → Set RSample := fun (e : Bool) ↦ Exists.choose (htestB e)
    ∀
      (_hGBdata : ∀ (e : Bool), ∀ o ∈ siteSet h₀ (k ^ (20 : ℕ)) (k ^ (19 : ℕ)) (respShift μ k t)
          (pairProblem pr (refProblem μ t (h₀ / (100 : ℝ)) k) e).m, ∀ ω ∈ Exists.choose (htestB e)
          o, TypAMarksGood μ t k (k ^ (19 : ℕ)) (respShift μ k t) h₀ A₀ D₀ (1 / 200 : ℝ) σ' (b /
          (10 : ℝ)) ((↑k : ℝ) ^ (20 : ℕ)) (lagWindow μ t B₀ (k ^ (20 : ℕ)) (k ^ (19 : ℕ)))
          (pairProblem pr (refProblem μ t (h₀ / (100 : ℝ)) k) e) o ω),
    let GO : Bool → Set RSample := fun (e : Bool) ↦ (hoptions e).choose
    ∀
      (_hGOdata : ∀ (e : Bool), ∀ ω ∈ (hoptions e).choose, ∀ o ∈ siteSet h₀ (k ^ (20 : ℕ)) (k ^
          (19 : ℕ)) (respShift μ k t) (pairProblem pr (refProblem μ t (h₀ / (100 : ℝ)) k) e).m,
          OptionFloor μ t (k ^ (19 : ℕ)) (respShift μ k t) (pairProblem pr (refProblem μ t (h₀ /
          (100 : ℝ)) k) e) o (Cpl * Real.log ((↑k : ℝ) ^ (20 : ℕ)) ^ Bpl * scaleR μ (↑(k ^ (19 :
          ℕ)) : ℝ) t) ω ∧ LayerEndsAt μ t (k ^ (19 : ℕ)) (((↑k : ℝ) ^ (20 : ℕ)) ^ (4 : ℕ)) (Cpl *
          Real.log ((↑k : ℝ) ^ (20 : ℕ)) ^ Bpl * scaleR μ (↑(k ^ (19 : ℕ)) : ℝ) t) (Cpl * Real.log
          ((↑k : ℝ) ^ (20 : ℕ)) ^ Bpl * scaleW μ (↑(k ^ (19 : ℕ)) : ℝ) t) (primaryField ω) ∧ ∀ (κ
          : OptionKind), OptionKind.IsAdmissible (siteCell (respShift μ k t) o.2) κ → LayerEndsAt
          μ t (k ^ (19 : ℕ)) (((↑k : ℝ) ^ (20 : ℕ)) ^ (4 : ℕ)) (Cpl * Real.log ((↑k : ℝ) ^ (20 :
          ℕ)) ^ Bpl * scaleR μ (↑(k ^ (19 : ℕ)) : ℝ) t) (Cpl * Real.log ((↑k : ℝ) ^ (20 : ℕ)) ^
          Bpl * scaleW μ (↑(k ^ (19 : ℕ)) : ℝ) t) (OptionKind.field (k ^ (19 : ℕ)) t (respShift μ
          k t) (↑o.1 : ℤ) κ (primaryField ω) (auxField ω))),
    let GC : Bool → Set RSample := fun (e : Bool) ↦ (hcenter e).choose
    ∀
      (_hGCdata : ∀ (e : Bool), ∀ ω ∈ (hcenter e).choose, ∀ o ∈ siteSet h₀ (k ^ (20 : ℕ)) (k ^ (19
          : ℕ)) (respShift μ k t) (pairProblem pr (refProblem μ t (h₀ / (100 : ℝ)) k) e).m, ∀ j ∈
          radiiExps (k ^ (20 : ℕ)) (k ^ (19 : ℕ)) (h₀ / (8 : ℝ)) (h₀ / (4 : ℝ)), (∀ (J : Cls),
          levelMin μ t (k ^ (19 : ℕ)) (pairProblem pr (refProblem μ t (h₀ / (100 : ℝ)) k) e) J
          (primaryField ω) ≠ ⊤) → ShellTestOn μ t (k ^ (19 : ℕ)) (respShift μ k t) ((4 : ℝ) * ((↑k
          : ℝ) ^ (20 : ℕ)) ^ (101 / 100 : ℝ)) c₁ uStar ε Cε lam Z ((2 : ℝ) ^ j * (↑(k ^ (19 : ℕ))
          : ℝ)) (fun (_x : ℤ × ℤ) ↦ True) o ω → CenterBound μ t (k ^ (19 : ℕ)) (respShift μ k t)
          (pairProblem pr (refProblem μ t (h₀ / (100 : ℝ)) k) e) o ((2 : ℝ) ^ j * (↑(k ^ (19 : ℕ))
          : ℝ)) Cct ω),
    let GW : Bool → Set RSample := fun (e : Bool) ↦ Exists.choose (hwindow e)
    ∀
      (_hGWdata : ∀ (e : Bool), ∀ ω ∈ Exists.choose (hwindow e), ∀ o ∈ siteSet h₀ (k ^ (20 : ℕ))
          (k ^ (19 : ℕ)) (respShift μ k t) (pairProblem pr (refProblem μ t (h₀ / (100 : ℝ)) k)
          e).m, TypAWindowGood μ t k (k ^ (19 : ℕ)) (respShift μ k t) h₀ A₀ c₁ uStar ε Cε lam Z η
          CZ B' ((↑k : ℝ) ^ (20 : ℕ)) (lagWindow μ t B₀ (k ^ (20 : ℕ)) (k ^ (19 : ℕ)))
          (pairProblem pr (refProblem μ t (h₀ / (100 : ℝ)) k) e) o ω),
    let G : Bool → Site → Set RSample := fun (e : Bool) (o : Site) ↦ GA e o ∩ GB e o
    let R : Finset ℕ := markRadii h₀ k
    let Shell : Site → Site → ℕ → Set PairSample := fun (o ō : Site) (r : ℕ) ↦ shellTest μ t k h₀
        c₁ uStar ε Cε lam Z D o ō r
    let Guard : Site → Site → ℕ → Set PairSample := fun (o ō : Site) (r : ℕ) ↦ guardSafe μ t k h₀
        c₁ uStar ε Cε lam Z D B pstar o ō r (T o ō r)
    let Over : (ℕ → Set PairSample) → Set PairSample := fun (A : ℕ → Set PairSample) ↦ {z :
        PairSample | δ * (↑R.card : ℝ) < (↑{r ∈ R | z ∉ A r}.card : ℝ)}
    let Bad₀ : Site → Site → Set PairSample := fun (o ō : Site) ↦ Over (Shell o ō) ∪ Over (Test o
        ō) ∪ Over (Guard o ō)
    let J : Bool → Set RSample := fun (e : Bool) ↦ GO e ∩ GW e ∩ GC e
    let H : Bool → Set PairSample := fun (e : Bool) ↦ sampleOf e ⁻¹' (J e)ᶜ
    let Bad : Site → Site → Set PairSample := fun (o ō : Site) ↦ Bad₀ o ō ∪ (H false ∪ H true)
    let UH : Site → Site → Set PairSample := fun (o ō : Site) ↦ (TypicalSet F μ t k h₀ B₀ pr c₁
        uStar ε Cε lam Z Cpl Bpl D₁ D₀ D (min (1 : ℝ) σ) (min (1 : ℝ) σ') b h B pstar o ō (Test o
        ō) (T o ō))ᶜ
    ∀ (o : Site) (_ho : o ∈ O false) (ō : Site) (_hō : ō ∈ O true) (z : PairSample)
      (_hA' : ∀ (e : Bool), (∀ (J : Cls), (∃! W : FullWalk (k ^ (19 : ℕ)) (pairProblem pr
          (refProblem μ t (h₀ / (100 : ℝ)) k) e).m, IsLexOptimal μ t (k ^ (19 : ℕ)) (pairProblem
          pr (refProblem μ t (h₀ / (100 : ℝ)) k) e) J (sampleOf e z) W) ∧ levelMin μ t (k ^ (19 :
          ℕ)) (pairProblem pr (refProblem μ t (h₀ / (100 : ℝ)) k) e) J (primaryField (sampleOf e
          z)) ≠ ⊥ ∧ levelMin μ t (k ^ (19 : ℕ)) (pairProblem pr (refProblem μ t (h₀ / (100 : ℝ))
          k) e) J (primaryField (sampleOf e z)) ≠ ⊤) ∧ ArraysAttained μ t (k ^ (19 : ℕ))
          (pairProblem pr (refProblem μ t (h₀ / (100 : ℝ)) k) e) (sampleOf e z))
      (_hz : z ∈ UH o ō),
    sampleOf false z ∈ (G false o)ᶜ ∨ sampleOf true z ∈ (G true ō)ᶜ ∨ z ∈ Bad o ō := by
  intro L d p O δ GA hGAdata GB hGBdata GO hGOdata GC hGCdata GW hGWdata G R Shell Guard Over Bad₀
    J H Bad UH o ho ō hō z hA' hz
  by_contra hn
  push Not at hn
  obtain ⟨hGoodF, hGoodT, hrest⟩ := hn
  have hS : ((R.filter fun r => z ∉ Shell o ō r).card : ℝ) ≤ δ * R.card :=
    le_of_not_gt fun h => hrest (Or.inl (Or.inl (Or.inl h)))
  have hT : ((R.filter fun r => z ∉ Test o ō r).card : ℝ) ≤ δ * R.card :=
    le_of_not_gt fun h => hrest (Or.inl (Or.inl (Or.inr h)))
  have hG : ((R.filter fun r => z ∉ Guard o ō r).card : ℝ) ≤ δ * R.card :=
    le_of_not_gt fun h => hrest (Or.inl (Or.inr h))
  let s (e : Bool) := pairSite o ō e
  let ω (e : Bool) := sampleOf e z
  have hsO (e : Bool) : s e ∈ O e := by
    cases e
    · exact ho
    · exact hō
  have hsG (e : Bool) : ω e ∈ G e (s e) := by
    cases e
    · exact not_not.mp hGoodF
    · exact not_not.mp hGoodT
  have hsJ (e : Bool) : ω e ∈ J e := by
    cases e
    · exact not_not.mp fun H' => hrest (Or.inr (Or.inl H'))
    · exact not_not.mp fun H' => hrest (Or.inr (Or.inr H'))
  exact hz (typA_mem_typicalSet_of_good F μ t k h₀ B₀ pr c₁ uStar ε Cε lam Z Cpl Bpl D₁ D₀ D σ σ'
    b h CZ B' g A₀ Cct η pstar B Test T hkpos hh₀ hZ hh hh' hbD hg hCct hCpl hBpl o ō z hlog
    hGrowth hWindowError hsO (fun e => hGAdata e (s e) (hsO e) (ω e) (hsG e).1)
    (fun e => hGBdata e (s e) (hsO e) (ω e) (hsG e).2)
    (fun e => hGWdata e (ω e) (hsJ e).1.2 (s e) (hsO e))
    (fun e => hGOdata e (ω e) (hsJ e).1.1 (s e) (hsO e))
    (fun e => hGCdata e (ω e) (hsJ e).2 (s e) (hsO e)) hA' hS hT hG)

open Classical in
/-- The proof of `typA_mass_of_events`, stated with names for the conclusions of the marks and
window estimates: the good events of the two marks estimates and the simultaneous estimates bound
the mass of the complement of the typical set. -/
private theorem typA_mass_of_events_core (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (μ : PtNorm 1) (t : ℝ) (k : ℕ) (h₀ B₀ : ℝ) (pr : LayerProblem)
    (c₁ uStar ε Cε lam Z Cpl Bpl D₁ D₀ D σ σ' b h CZ B' g A₀ Cct η pstar : ℝ)
    (B : ℕ) {CT : ℝ≥0∞}
    (Test : Site → Site → ℕ → Set PairSample)
    (T : (o ō : Site) → (r : ℕ) → LocalChange (fun c : Bool × RCoord => coordLaw F c.2.1)
      (pairRegion (changeRegion t r (scaleW μ r t) D (siteVertex (k ^ 19) (respShift μ k t) o))
        (siteShift (k ^ 19) (respShift μ k t) o ō)) CT)
    (c₅ c₆ C₅ C₆ Cm Cs Co Cw Cc eMass : ℝ)
    (hkpos : 0 < k) (hh₀ : 0 ≤ h₀) (hZ : 0 ≤ Z) (hh : 0 < h) (hh' : h < 1 / 16)
    (hbD : b < D / 2) (hg : 0 ≤ g) (hCct : Cct ≤ D₁) (hCpl : 1 ≤ Cpl) (hBpl : A₀ ≤ Bpl)
    (hC₅ : 0 ≤ C₅) (hC₆ : 0 ≤ C₆) (hCm : 0 ≤ Cm) (hCs : 0 ≤ Cs)
    (hCo : 0 ≤ Co) (hCw : 0 ≤ Cw) (hCc : 0 ≤ Cc) :
    let L := k ^ 19
    let d := respShift μ k t
    let n : ℝ := (k : ℝ) ^ 20
    let N := 4 * n ^ (101 / 100 : ℝ)
    let β := lagWindow μ t B₀ (k ^ 20) L
    let ρ := Cpl * Real.log n ^ Bpl
    let p (e : Bool) := pairProblem pr (refProblem μ t (h₀ / 100) k) e
    let O (e : Bool) := siteSet h₀ (k ^ 20) L d (p e).m
    let I := radiiExps (k ^ 20) L (h₀ / 8) (h₀ / 4)
    let R := markRadii h₀ k
    let δ : ℝ := 1 / 200
    let Shell (o ō : Site) := shellTest μ t k h₀ c₁ uStar ε Cε lam Z D o ō
    let Guard (o ō : Site) (r : ℕ) := guardSafe μ t k h₀ c₁ uStar ε Cε lam Z D B pstar o ō r (T o ō
    r)
    let Over (A : ℕ → Set PairSample) : Set PairSample :=
      {z | δ * R.card < ((R.filter fun r => z ∉ A r).card : ℝ)}
    (∀ e : Bool, (p e).m ≤ 2 * k ^ 20) →
    1 ≤ Real.log n →
    (∀ r : ℝ, (L : ℝ) ≤ r → g * (r / L) ^ (1 / 10 : ℝ) * scaleR μ L t ≤ scaleR μ r t) →
    (∀ r V W : ℝ, n ^ (1 / 20 - h₀ / 4) ≤ r / (k : ℝ) ^ 19 → 0 ≤ V →
      g ^ 2 * (r / (k : ℝ) ^ 19) ^ (1 / 5 : ℝ) * V ≤ W → 0 < W →
      1 ≤ ⌊h * r / (k : ℝ) ^ 19⌋₊ ∧
        n ^ (-(h₀ / 2)) + CZ * (2 * h + (k : ℝ) ^ 19 / r) ^ (1 / 20 : ℝ) +
          Real.log n ^ B' * V / W ≤ b) →
    (∀ e : Bool, TypAMarksEvents F μ t k L d h₀ A₀ D₀ δ σ (1 / 16) n β C₅ c₅ (p e)) →
    (∀ e : Bool, TypAMarksEvents F μ t k L d h₀ A₀ D₀ δ σ' (b / 10) n β C₆ c₆ (p e)) →
    (∀ e : Bool, (∀ o ∈ O e,
        Integrable (fun ω => siteLambda μ t L d (k ^ 20) (p e) β ω o) (sampleLaw F)) ∧
      ∑ o ∈ O e,
          ∫ ω, siteLambda μ t L d (k ^ 20) (p e) β ω o ∂sampleLaw F ≤
        Cm * n ^ eMass) →
    (∀ e : Bool,
      TypAWindowEvent F μ t k L d h₀ A₀ c₁ uStar ε Cε lam Z η CZ B' n β Cw (p e)) →
    (∀ e : Bool, ∃ G : Set RSample, MeasurableSet G ∧
      sampleLaw F Gᶜ ≤ ENNReal.ofReal (Co * n ^ (-100 : ℝ)) ∧ ∀ ω ∈ G, ∀ o ∈ O e,
      OptionFloor μ t L d (p e) o (ρ * scaleR μ L t) ω ∧
      LayerEndsAt μ t L (n ^ 4) (ρ * scaleR μ L t) (ρ * scaleW μ L t) (primaryField ω) ∧
      ∀ κ : OptionKind, κ.IsAdmissible (siteCell d o.2) →
        LayerEndsAt μ t L (n ^ 4) (ρ * scaleR μ L t) (ρ * scaleW μ L t)
          (κ.field L t d o.1 (primaryField ω) (auxField ω))) →
    (∀ e : Bool, ∃ G : Set RSample, MeasurableSet G ∧
      sampleLaw F Gᶜ ≤ ENNReal.ofReal (Cc * n ^ (-100 : ℝ)) ∧ ∀ ω ∈ G, ∀ o ∈ O e, ∀ j ∈ I,
      (∀ J, levelMin μ t L (p e) J (primaryField ω) ≠ ⊤) →
      ShellTestOn μ t L d N c₁ uStar ε Cε lam Z ((2 : ℝ) ^ j * L) (fun _ => True) o ω →
      CenterBound μ t L d (p e) o ((2 : ℝ) ^ j * L) Cct ω) →
    (∀ᵐ z ∂pairLaw F, ∀ e : Bool,
      (∀ J : Cls, (∃! W : FullWalk L (p e).m, IsLexOptimal μ t L (p e) J (sampleOf e z) W) ∧
        levelMin μ t L (p e) J (primaryField (sampleOf e z)) ≠ ⊥ ∧
        levelMin μ t L (p e) J (primaryField (sampleOf e z)) ≠ ⊤) ∧
      ArraysAttained μ t L (p e) (sampleOf e z)) →
    (∀ e : Bool, ∀ (o : Site) (ω : RSample),
      (∃! W : FullWalk L (p e).m, IsLexOptimal μ t L (p e) .A ω W) →
      pairWeight μ t k h₀ B₀ pr e o ω ≤ ENNReal.ofReal (n ^ (1 : ℝ))) →
    (∀ o ∈ O false, ∀ ō ∈ O true, pairLaw F (Over (Shell o ō)) ≤ ENNReal.ofReal (Cs * n ^ (-100 :
    ℝ))) →
    (∀ o ∈ O false, ∀ ō ∈ O true, pairLaw F (Over (Test o ō)) ≤ ENNReal.ofReal (3 * n ^ (-100 : ℝ)))
    →
    (∀ o ∈ O false, ∀ ō ∈ O true, pairLaw F (Over (Guard o ō)) ≤ ENNReal.ofReal (3 * n ^ (-100 :
    ℝ))) →
    exchangeMass F μ t k h₀ B₀ pr (fun o ō => (TypicalSet F μ t k h₀ B₀ pr c₁ uStar ε Cε lam Z Cpl
    Bpl D₁ D₀ D
      (min 1 σ) (min 1 σ') b h B pstar o ō (Test o ō) (T o ō))ᶜ.indicator 1) ≤
      ENNReal.ofReal ((Cm * (2 * (C₅ + C₆)) + 36 * (Cs + 6 + 2 * (Cw + Co + Cc))) *
        n ^ (-min (min c₅ c₆ - eMass) 90)) := by
  dsimp only
  intro hm hlog hGrowth hWindowError htestA htestB hmass hwindow hoptions hcenter hA hWeight
    hShellProb hTestProb hGuardProb
  let L := k ^ 19
  let d := respShift μ k t
  let n : ℝ := (k : ℝ) ^ 20
  let β := lagWindow μ t B₀ (k ^ 20) L
  let p (e : Bool) := pairProblem pr (refProblem μ t (h₀ / 100) k) e
  let O (e : Bool) := siteSet h₀ (k ^ 20) L d (p e).m
  let δ : ℝ := 1 / 200
  have hk₁ : 1 ≤ k := hkpos
  let GA (e : Bool) := (htestA e).choose
  have hGA (e : Bool) := (htestA e).choose_spec.1
  have hGAdata (e : Bool) := (htestA e).choose_spec.2.1
  have hGAmass (e : Bool) := (htestA e).choose_spec.2.2
  let GB (e : Bool) := (htestB e).choose
  have hGB (e : Bool) := (htestB e).choose_spec.1
  have hGBdata (e : Bool) := (htestB e).choose_spec.2.1
  have hGBmass (e : Bool) := (htestB e).choose_spec.2.2
  let GO (e : Bool) := (hoptions e).choose
  have hGO (e : Bool) := (hoptions e).choose_spec.1
  have hGOprob (e : Bool) := (hoptions e).choose_spec.2.1
  have hGOdata (e : Bool) := (hoptions e).choose_spec.2.2
  let GC (e : Bool) := (hcenter e).choose
  have hGC (e : Bool) := (hcenter e).choose_spec.1
  have hGCprob (e : Bool) := (hcenter e).choose_spec.2.1
  have hGCdata (e : Bool) := (hcenter e).choose_spec.2.2
  let GW (e : Bool) := (hwindow e).choose
  have hGW (e : Bool) := (hwindow e).choose_spec.1
  have hGWprob (e : Bool) := (hwindow e).choose_spec.2.1
  have hGWdata (e : Bool) := (hwindow e).choose_spec.2.2
  let w (e : Bool) := pairWeight μ t k h₀ B₀ pr e
  let G (e : Bool) (o : Site) := GA e o ∩ GB e o
  have hn : 1 ≤ n := one_le_pow₀ (by exact_mod_cast hk₁)
  have hnpos := zero_lt_one.trans_le hn
  have hL : 1 ≤ L := one_le_pow₀ hk₁
  have hLR : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hw (e : Bool) (o : Site) : Measurable (w e o) :=
    typA_marginal_weight_measurable μ t k h₀ B₀ pr e o
  have hmw (e : Bool) : ∑ o ∈ O e, ∫⁻ ω, w e o ω ∂sampleLaw F ≤ ENNReal.ofReal (Cm * n ^ eMass) :=
    typA_marginal_weight_le F μ t k h₀ B₀ pr e _ hk₁ (hmass e).1 (hmass e).2
  have hGmeas (e : Bool) (o : Site) : MeasurableSet (G e o) := (hGA e o).inter (hGB e o)
  have hGmass (e : Bool) :
      ∑ o ∈ O e, ∫⁻ ω in (G e o)ᶜ, w e o ω ∂sampleLaw F ≤
        ENNReal.ofReal ((C₅ + C₆) * n ^ (-min c₅ c₆)) :=
    typA_weighted_marks_inter (sampleLaw F) (O e) (w e) (GA e) (GB e) hn hC₅ hC₆
      (hGAmass e) (hGBmass e)
  have hWeightPair (o ō : Site) : ∀ᵐ z ∂pairLaw F,
      w false o (sampleOf false z) * w true ō (sampleOf true z) ≤ ENNReal.ofReal (n ^ (2 : ℝ)) := by
    filter_upwards [hA] with z hz
    have hWfalse := hWeight false o (sampleOf false z) ((hz false).1 .A).1
    have hWtrue := hWeight true ō (sampleOf true z) ((hz true).1 .A).1
    exact typA_product_le_square hnpos hWfalse hWtrue
  let R := markRadii h₀ k
  let Shell (o ō : Site) (r : ℕ) := shellTest μ t k h₀ c₁ uStar ε Cε lam Z D o ō r
  let Guard (o ō : Site) (r : ℕ) := guardSafe μ t k h₀ c₁ uStar ε Cε lam Z D B pstar o ō r (T o ō r)
  let Over (A : ℕ → Set PairSample) : Set PairSample :=
    {z | δ * R.card < ((R.filter fun r => z ∉ A r).card : ℝ)}
  let Bad₀ (o ō : Site) := Over (Shell o ō) ∪ Over (Test o ō) ∪ Over (Guard o ō)
  have hBad₀ (o : Site) (ho : o ∈ O false) (ō : Site) (hō : ō ∈ O true) :
      pairLaw F (Bad₀ o ō) ≤ ENNReal.ofReal ((Cs + 6) * n ^ (-100 : ℝ)) := by
    have H := typA_union_three_le hCs (by norm_num : (0 : ℝ) ≤ 3) (by norm_num : (0 : ℝ) ≤ 3)
      (by positivity) (hShellProb o ho ō hō) (hTestProb o ho ō hō) (hGuardProb o ho ō hō)
    exact H.trans_eq (by congr 2; ring)
  let I := radiiExps (k ^ 20) L (h₀ / 8) (h₀ / 4)
  have hcard (e : Bool) : ((O e).card : ℝ) ≤ 6 * n ^ 4 := by
    simpa only [n, Nat.cast_pow] using typA_siteSet_card_le (n := k ^ 20) (one_le_pow₀ hk₁) (hm e)
  let N := 4 * n ^ (101 / 100 : ℝ)
  let rj (j : ℕ) : ℝ := (2 : ℝ) ^ j * L
  let J (e : Bool) := (GO e ∩ GW e) ∩ GC e
  let H (e : Bool) := sampleOf e ⁻¹' (J e)ᶜ
  let Bad (o ō : Site) := Bad₀ o ō ∪ (H false ∪ H true)
  let Cbad := Cs + 6 + 2 * (Cw + Co + Cc)
  have hJ (e : Bool) : MeasurableSet (J e) := ((hGO e).inter (hGW e)).inter (hGC e)
  have hJprob (e : Bool) : pairLaw F (H e) ≤
      ENNReal.ofReal ((Cw + Co + Cc) * n ^ (-100 : ℝ)) := by
    change pairLaw F (sampleOf e ⁻¹' (J e)ᶜ) ≤ _
    rw [typA_measure_sample_preimage F e _ (hJ e).compl]
    have hUnion := typA_union_three_le hCo hCw hCc (by positivity)
      (hGOprob e) (hGWprob e) (hGCprob e)
    rw [typA_compl_inter_three]
    exact hUnion.trans_eq (by congr 2; ring)
  have hBad (o : Site) (ho : o ∈ O false) (ō : Site) (hō : ō ∈ O true) :
      pairLaw F (Bad o ō) ≤ ENNReal.ofReal (Cbad * n ^ (-100 : ℝ)) := by
    have hCb : 0 ≤ Cs + 6 := by positivity
    have hCj : 0 ≤ Cw + Co + Cc := by positivity
    have hbound := typA_union_three_le hCb hCj hCj (by positivity)
      (hBad₀ o ho ō hō) (hJprob false) (hJprob true)
    have hAssoc : Bad o ō = (Bad₀ o ō ∪ H false) ∪ H true := (union_assoc ..).symm
    rw [hAssoc]
    exact hbound.trans_eq (by dsimp only [Cbad]; congr 2; ring)
  let UH (o ō : Site) := (TypicalSet F μ t k h₀ B₀ pr c₁ uStar ε Cε lam Z Cpl Bpl D₁ D₀ D
    (min 1 σ) (min 1 σ') b h B pstar o ō (Test o ō) (T o ō))ᶜ
  change pairMass F (O false) (O true) (w false) (w true) (fun o ō => (UH o ō).indicator 1) ≤ _
  refine (typA_pairMass_power_le F (O false) (O true) (w false) (w true)
    (fun o => (G false o)ᶜ) (fun ō => (G true ō)ᶜ) Bad UH n hn 6 4 eMass 100
    (min c₅ c₆) (min c₅ c₆) (C₅+C₆) (C₅+C₆) Cbad Cm
    (by norm_num) (by positivity) (by positivity) (by dsimp [Cbad]; positivity) hCm
    (by simpa only [Real.rpow_ofNat] using hcard false)
    (by simpa only [Real.rpow_ofNat] using hcard true) (fun o _ => hw false o) (fun ō _ => hw true
    ō)
    (fun o _ => (hGmeas false o).compl) (fun ō _ => (hGmeas true ō).compl) hBad
    (hmw false) (hmw true) (hGmass false) (hGmass true)
    (fun o _ ō _ => hWeightPair o ō) ?_).trans ?_
  · intro o ho ō hō
    filter_upwards [hA] with z hA'
    intro _ _ hz
    exact typA_mass_of_events_core_part1 F μ t k h₀ B₀ pr c₁ uStar ε Cε lam Z Cpl Bpl D₁ D₀ D σ σ'
      b h CZ B' g A₀ Cct η pstar B Test T c₅ c₆ C₅ C₆ Co Cw Cc hkpos hh₀ hZ hh hh' hbD hg hCct
      hCpl hBpl hlog hGrowth hWindowError htestA htestB hwindow hoptions hcenter hGAdata hGBdata
      hGOdata hGCdata hGWdata o ho ō hō z hA' hz
  · apply ENNReal.ofReal_le_ofReal
    dsimp [Cbad]
    have hh : min (min (min c₅ c₆) (min c₅ c₆) - eMass) (100 - (2 * 4 + 2)) =
        min (min c₅ c₆ - eMass) 90 := by norm_num
    rw [hh]
    ring_nf
    exact le_rfl

open Classical in
/-- At fixed problem data, the good events of the two marks estimates and the simultaneous
estimates bound the mass of the complement of the typical set. -/
theorem typA_mass_of_events (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (μ : PtNorm 1) (t : ℝ) (k : ℕ) (h₀ B₀ : ℝ) (pr : LayerProblem)
    (c₁ uStar ε Cε lam Z Cpl Bpl D₁ D₀ D σ σ' b h CZ B' g A₀ Cct η pstar : ℝ)
    (B : ℕ) {CT : ℝ≥0∞}
    (Test : Site → Site → ℕ → Set PairSample)
    (T : (o ō : Site) → (r : ℕ) → LocalChange (fun c : Bool × RCoord => coordLaw F c.2.1)
      (pairRegion (changeRegion t r (scaleW μ r t) D (siteVertex (k ^ 19) (respShift μ k t) o))
        (siteShift (k ^ 19) (respShift μ k t) o ō)) CT)
    (c₅ c₆ C₅ C₆ Cm Cs Co Cw Cc eMass : ℝ)
    (hkpos : 0 < k) (hh₀ : 0 ≤ h₀) (hZ : 0 ≤ Z) (hh : 0 < h) (hh' : h < 1 / 16)
    (hbD : b < D / 2) (hg : 0 ≤ g) (hCct : Cct ≤ D₁) (hCpl : 1 ≤ Cpl) (hBpl : A₀ ≤ Bpl)
    (hC₅ : 0 ≤ C₅) (hC₆ : 0 ≤ C₆) (hCm : 0 ≤ Cm) (hCs : 0 ≤ Cs)
    (hCo : 0 ≤ Co) (hCw : 0 ≤ Cw) (hCc : 0 ≤ Cc) :
    let L := k ^ 19
    let d := respShift μ k t
    let n : ℝ := (k : ℝ) ^ 20
    let N := 4 * n ^ (101 / 100 : ℝ)
    let β := lagWindow μ t B₀ (k ^ 20) L
    let ρ := Cpl * Real.log n ^ Bpl
    let p (e : Bool) := pairProblem pr (refProblem μ t (h₀ / 100) k) e
    let O (e : Bool) := siteSet h₀ (k ^ 20) L d (p e).m
    let I := radiiExps (k ^ 20) L (h₀ / 8) (h₀ / 4)
    let R := markRadii h₀ k
    let δ : ℝ := 1 / 200
    let Shell (o ō : Site) := shellTest μ t k h₀ c₁ uStar ε Cε lam Z D o ō
    let Guard (o ō : Site) (r : ℕ) := guardSafe μ t k h₀ c₁ uStar ε Cε lam Z D B pstar o ō r (T o ō
    r)
    let Over (A : ℕ → Set PairSample) : Set PairSample :=
      {z | δ * R.card < ((R.filter fun r => z ∉ A r).card : ℝ)}
    (∀ e : Bool, (p e).m ≤ 2 * k ^ 20) →
    1 ≤ Real.log n →
    (∀ r : ℝ, (L : ℝ) ≤ r → g * (r / L) ^ (1 / 10 : ℝ) * scaleR μ L t ≤ scaleR μ r t) →
    (∀ r V W : ℝ, n ^ (1 / 20 - h₀ / 4) ≤ r / (k : ℝ) ^ 19 → 0 ≤ V →
      g ^ 2 * (r / (k : ℝ) ^ 19) ^ (1 / 5 : ℝ) * V ≤ W → 0 < W →
      1 ≤ ⌊h * r / (k : ℝ) ^ 19⌋₊ ∧
        n ^ (-(h₀ / 2)) + CZ * (2 * h + (k : ℝ) ^ 19 / r) ^ (1 / 20 : ℝ) +
          Real.log n ^ B' * V / W ≤ b) →
    (∀ e : Bool, ∃ G : Site → Set RSample, (∀ o, MeasurableSet (G o)) ∧
      (∀ o ∈ O e, ∀ ω ∈ G o,
        ((o.1 : ℤ), o.2) ∈ encounterSet μ t (k ^ 20) L 0 (p e).m (problemInitPrice μ t (p e))
          (problemFinalPrice μ t (p e)) (Real.log ((k ^ 20 : ℕ) : ℝ) ^ A₀)
          (2 * ((k ^ 20 : ℕ) : ℝ) ^ (1 - h₀ / 8 + h₀ / 32)) (primaryField ω) ∧
        (1 - δ / 4) * ((radiiExps (k ^ 20) L (h₀ / 8) (h₀ / 4)).card : ℝ) ≤
          (((radiiExps (k ^ 20) L (h₀ / 8) (h₀ / 4)).filter fun j =>
            RadiusPasses μ t L 0 (p e).m (problemInitPrice μ t (p e)) (problemFinalPrice μ t (p e))
            σ D₀ (1 / 16) 4
              (2 ^ j) (siteVertex L d o) (primaryField ω)).card : ℝ) ∧
        (∀ (J : Cls) (κ : OptionKind), κ.IsAdmissible (siteCell d o.2) →
          ∀ W : OptionWalk L d (p e).m o.1 κ,
            IsShortOption μ t L d (p e) β J
              (primaryField ω) (auxField ω) W →
            ∀ j ∈ radiiExps (k ^ 20) L (h₀ / 8) (h₀ / 4),
              |((W.y₁ - o.2 * (respShift μ k t : ℤ) : ℤ) : ℝ)| ≤
                  n ^ (-(h₀ / 2)) * scaleW μ ((2 : ℝ) ^ j * (k ^ 19 : ℕ)) t ∧
              |((W.y₁ - boolShift d κ.dispCut - o.2 * (respShift μ k t : ℤ) : ℤ) : ℝ)| ≤
                  n ^ (-(h₀ / 2)) * scaleW μ ((2 : ℝ) ^ j * (k ^ 19 : ℕ)) t)) ∧
      ∑ o ∈ O e, ∫⁻ ω in (G o)ᶜ,
          ENNReal.ofReal (siteLambda μ t L d (k ^ 20) (p e) β ω o) ∂sampleLaw F ≤
        ENNReal.ofReal (C₅ * n ^ (-c₅))) →
    (∀ e : Bool, ∃ G : Site → Set RSample, (∀ o, MeasurableSet (G o)) ∧
      (∀ o ∈ O e, ∀ ω ∈ G o,
        ((o.1 : ℤ), o.2) ∈ encounterSet μ t (k ^ 20) L 0 (p e).m (problemInitPrice μ t (p e))
          (problemFinalPrice μ t (p e)) (Real.log ((k ^ 20 : ℕ) : ℝ) ^ A₀)
          (2 * ((k ^ 20 : ℕ) : ℝ) ^ (1 - h₀ / 8 + h₀ / 32)) (primaryField ω) ∧
        (1 - δ / 4) * ((radiiExps (k ^ 20) L (h₀ / 8) (h₀ / 4)).card : ℝ) ≤
          (((radiiExps (k ^ 20) L (h₀ / 8) (h₀ / 4)).filter fun j =>
            RadiusPasses μ t L 0 (p e).m (problemInitPrice μ t (p e)) (problemFinalPrice μ t (p e))
            σ' D₀ (b / 10) 4
              (2 ^ j) (siteVertex L d o) (primaryField ω)).card : ℝ) ∧
        (∀ (J : Cls) (κ : OptionKind), κ.IsAdmissible (siteCell d o.2) →
          ∀ W : OptionWalk L d (p e).m o.1 κ,
            IsShortOption μ t L d (p e) β J
              (primaryField ω) (auxField ω) W →
            ∀ j ∈ radiiExps (k ^ 20) L (h₀ / 8) (h₀ / 4),
              |((W.y₁ - o.2 * (respShift μ k t : ℤ) : ℤ) : ℝ)| ≤
                  n ^ (-(h₀ / 2)) * scaleW μ ((2 : ℝ) ^ j * (k ^ 19 : ℕ)) t ∧
              |((W.y₁ - boolShift d κ.dispCut - o.2 * (respShift μ k t : ℤ) : ℤ) : ℝ)| ≤
                  n ^ (-(h₀ / 2)) * scaleW μ ((2 : ℝ) ^ j * (k ^ 19 : ℕ)) t)) ∧
      ∑ o ∈ O e, ∫⁻ ω in (G o)ᶜ,
          ENNReal.ofReal (siteLambda μ t L d (k ^ 20) (p e) β ω o) ∂sampleLaw F ≤
        ENNReal.ofReal (C₆ * n ^ (-c₆))) →
    (∀ e : Bool, (∀ o ∈ O e,
        Integrable (fun ω => siteLambda μ t L d (k ^ 20) (p e) β ω o) (sampleLaw F)) ∧
      ∑ o ∈ O e,
          ∫ ω, siteLambda μ t L d (k ^ 20) (p e) β ω o ∂sampleLaw F ≤
        Cm * n ^ eMass) →
    (∀ e : Bool, ∃ G : Set RSample, MeasurableSet G ∧
        sampleLaw F Gᶜ ≤ ENNReal.ofReal (Cw * n ^ (-100 : ℝ)) ∧ ∀ ω ∈ G,
        ∀ o ∈ O e,
        ((o.1 : ℤ), o.2) ∈ encounterSet μ t (k ^ 20) L 0 (p e).m (problemInitPrice μ t (p e))
          (problemFinalPrice μ t (p e)) (Real.log ((k ^ 20 : ℕ) : ℝ) ^ A₀)
          (2 * ((k ^ 20 : ℕ) : ℝ) ^ (1 - h₀ / 8 + h₀ / 32)) (primaryField ω) →
        (∀ (J : Cls) (κ : OptionKind), κ.IsAdmissible (siteCell d o.2) →
          ∀ W : OptionWalk L d (p e).m o.1 κ,
            IsShortOption μ t L d (p e) β J
              (primaryField ω) (auxField ω) W →
            ∀ j ∈ radiiExps (k ^ 20) L (h₀ / 8) (h₀ / 4),
              |((W.y₁ - o.2 * (respShift μ k t : ℤ) : ℤ) : ℝ)| ≤
                  n ^ (-(h₀ / 2)) * scaleW μ ((2 : ℝ) ^ j * (k ^ 19 : ℕ)) t ∧
              |((W.y₁ - boolShift d κ.dispCut - o.2 * (respShift μ k t : ℤ) : ℤ) : ℝ)| ≤
                  n ^ (-(h₀ / 2)) * scaleW μ ((2 : ℝ) ^ j * (k ^ 19 : ℕ)) t) →
        ∀ j ∈ radiiExps (k ^ 20) L (h₀ / 8) (h₀ / 4),
        shellZ μ t ((((o.2 * (d : ℤ)) : ℤ) : ℝ) - t * ((o.1 : ℤ) * L)) L
            (4 * n ^ (101 / 100 : ℝ)) c₁ uStar ε Cε lam (o.1 : ℤ)
            ((2 : ℝ) ^ j * L) (primaryField ω) ≤ ENNReal.ofReal Z →
        4 * β ≤ η * scaleR μ ((2 : ℝ) ^ j * L) t ∧
        3 * ((2 : ℝ) ^ j * L) * n ^ (h₀ / 32) ≤ ((o.1 * k ^ 19 : ℕ) : ℝ) ∧
        3 * ((2 : ℝ) ^ j * L) * n ^ (h₀ / 32) ≤ ((((p e).m - o.1) * k ^ 19 : ℕ) : ℝ) ∧
        ∀ h : ℝ, 0 < h → h ≤ 1 / 16 →
        (∀ (J : Cls) (W : FullWalk L (p e).m) (v M : ℝ),
          fullValue μ t L (p e) J (primaryField ω) W = (v : EReal) →
          levelMin μ t L (p e) J (primaryField ω) = (M : EReal) → v ≤ M + 4 * β →
          ∀ z ∈ W.walk.support,
            |scaledU (siteVertex L d o) ((2 : ℝ) ^ j * L) z| ≤ h →
            |scaledY μ t (siteVertex L d o) ((2 : ℝ) ^ j * L) z| ≤
              n ^ (-(h₀ / 2)) + CZ * (2 * h + (k ^ 19 : ℝ) / ((2 : ℝ) ^ j * L)) ^ (1 / 20 : ℝ)) ∧
        (∀ (J : Cls) (κ : OptionKind), κ.IsAdmissible (siteCell d o.2) →
          ∀ W : OptionWalk L d (p e).m o.1 κ,
          IsShortOption μ t L d (p e) β J (primaryField ω) (auxField ω) W →
          (∀ z ∈ W.pre.support ++ W.post.support,
            |scaledU (siteVertex L d o) ((2 : ℝ) ^ j * L) z| ≤ h →
            |scaledY μ t (siteVertex L d o) ((2 : ℝ) ^ j * L) z| ≤
              n ^ (-(h₀ / 2)) + CZ * (2 * h + (k ^ 19 : ℝ) / ((2 : ℝ) ^ j * L)) ^ (1 / 20 : ℝ)) ∧
          ∀ z ∈ W.mid.support,
            |scaledU (siteVertex L d o) ((2 : ℝ) ^ j * L) z| ≤ h →
            |scaledY μ t (siteVertex L d o) ((2 : ℝ) ^ j * L) z| ≤
              n ^ (-(h₀ / 2)) + CZ * (2 * h + (k ^ 19 : ℝ) / ((2 : ℝ) ^ j * L)) ^ (1 / 20 : ℝ) +
                Real.log n ^ B' * scaleW μ ((k : ℝ) ^ 19) t / scaleW μ ((2 : ℝ) ^ j * L) t)) →
    (∀ e : Bool, ∃ G : Set RSample, MeasurableSet G ∧
      sampleLaw F Gᶜ ≤ ENNReal.ofReal (Co * n ^ (-100 : ℝ)) ∧ ∀ ω ∈ G, ∀ o ∈ O e,
      OptionFloor μ t L d (p e) o (ρ * scaleR μ L t) ω ∧
      LayerEndsAt μ t L (n ^ 4) (ρ * scaleR μ L t) (ρ * scaleW μ L t) (primaryField ω) ∧
      ∀ κ : OptionKind, κ.IsAdmissible (siteCell d o.2) →
        LayerEndsAt μ t L (n ^ 4) (ρ * scaleR μ L t) (ρ * scaleW μ L t)
          (κ.field L t d o.1 (primaryField ω) (auxField ω))) →
    (∀ e : Bool, ∃ G : Set RSample, MeasurableSet G ∧
      sampleLaw F Gᶜ ≤ ENNReal.ofReal (Cc * n ^ (-100 : ℝ)) ∧ ∀ ω ∈ G, ∀ o ∈ O e, ∀ j ∈ I,
      (∀ J, levelMin μ t L (p e) J (primaryField ω) ≠ ⊤) →
      ShellTestOn μ t L d N c₁ uStar ε Cε lam Z ((2 : ℝ) ^ j * L) (fun _ => True) o ω →
      CenterBound μ t L d (p e) o ((2 : ℝ) ^ j * L) Cct ω) →
    (∀ᵐ z ∂pairLaw F, ∀ e : Bool,
      (∀ J : Cls, (∃! W : FullWalk L (p e).m, IsLexOptimal μ t L (p e) J (sampleOf e z) W) ∧
        levelMin μ t L (p e) J (primaryField (sampleOf e z)) ≠ ⊥ ∧
        levelMin μ t L (p e) J (primaryField (sampleOf e z)) ≠ ⊤) ∧
      ArraysAttained μ t L (p e) (sampleOf e z)) →
    (∀ e : Bool, ∀ (o : Site) (ω : RSample),
      (∃! W : FullWalk L (p e).m, IsLexOptimal μ t L (p e) .A ω W) →
      pairWeight μ t k h₀ B₀ pr e o ω ≤ ENNReal.ofReal (n ^ (1 : ℝ))) →
    (∀ o ∈ O false, ∀ ō ∈ O true, pairLaw F (Over (Shell o ō)) ≤ ENNReal.ofReal (Cs * n ^ (-100 :
    ℝ))) →
    (∀ o ∈ O false, ∀ ō ∈ O true, pairLaw F (Over (Test o ō)) ≤ ENNReal.ofReal (3 * n ^ (-100 : ℝ)))
    →
    (∀ o ∈ O false, ∀ ō ∈ O true, pairLaw F (Over (Guard o ō)) ≤ ENNReal.ofReal (3 * n ^ (-100 :
    ℝ))) →
    exchangeMass F μ t k h₀ B₀ pr (fun o ō => (TypicalSet F μ t k h₀ B₀ pr c₁ uStar ε Cε lam Z Cpl
    Bpl D₁ D₀ D
      (min 1 σ) (min 1 σ') b h B pstar o ō (Test o ō) (T o ō))ᶜ.indicator 1) ≤
      ENNReal.ofReal ((Cm * (2 * (C₅ + C₆)) + 36 * (Cs + 6 + 2 * (Cw + Co + Cc))) *
        n ^ (-min (min c₅ c₆ - eMass) 90)) :=
  typA_mass_of_events_core F μ t k h₀ B₀ pr c₁ uStar ε Cε lam Z Cpl Bpl D₁ D₀ D σ σ' b h CZ B' g A₀
    Cct η pstar B Test T c₅ c₆ C₅ C₆ Cm Cs Co Cw Cc eMass hkpos hh₀ hZ hh hh' hbD hg hCct hCpl hBpl
    hC₅ hC₆ hCm hCs hCo hCw hCc

end FPPCurvature
