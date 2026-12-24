/-
Adapted from gpartin/C19Core at commit 08d4e14fc0b26857a08f631224cb58794a5abeae.
The upstream source is MIT-licensed; this downstream copy preserves the source attribution.
-/

/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: G. D. Partin
-/
module

public import LeanPool.C19Core.Extensions.CoarseGraining.AreaConvergence

/-! LeanPool C19Core coarse-graining module. -/

set_option linter.style.whitespace false
set_option linter.style.longLine false

@[expose] public section
namespace C19Core.CoarseGraining
open BigOperators LeanDirac
noncomputable section

variable {Site : Type}

/-- Exported C19Core declaration: channelPart. -/
def channelPart (second : Bool) : SiteVector →L[ℝ] C3 :=
  if second then ContinuousLinearMap.snd ℝ C3 C3 else ContinuousLinearMap.fst ℝ C3 C3

/-- Exported C19Core declaration: vectorCoord. -/
def vectorCoord (second : Bool) (j : Fin 3) (imaginary : Bool) : SiteVector →L[ℝ] ℝ :=
  (if imaginary then Complex.imCLM else Complex.reCLM).comp
    ((ContinuousLinearMap.proj j).comp (channelPart second))

/-- Exported C19Core declaration: fromVectorCoords. -/
def fromVectorCoords (f : Bool → Fin 3 → Bool → ℝ) : SiteVector :=
  (fun j => ⟨f false j false, f false j true⟩, fun j => ⟨f true j false, f true j true⟩)

@[simp] theorem vectorCoord_fromCoords (f : Bool → Fin 3 → Bool → ℝ)
    (b : Bool) (j : Fin 3) (z : Bool) :
    vectorCoord b j z (fromVectorCoords f) = f b j z := by
  cases b <;> cases z <;> rfl

/-- Exported C19Core declaration: norm_from_coord_bounds. -/
private theorem norm_from_coord_bounds (v : SiteVector) (K : ℝ) (hK : 0 ≤ K)
    (hv : ∀ b j z, |vectorCoord b j z v| ≤ K) : ‖v‖ ≤ 2*K := by
  have h (b : Bool) (j : Fin 3) : ‖channelPart b v j‖ ≤ 2*K := by
    have hr : |(channelPart b v j).re| ≤ K := hv b j false
    have hi : |(channelPart b v j).im| ≤ K := hv b j true
    exact (Complex.norm_le_abs_re_add_abs_im _).trans (by linarith)
  have hn (b : Bool) : ‖channelPart b v‖ ≤ 2*K :=
    (pi_norm_le_iff_of_nonneg (by positivity)).mpr (h b)
  exact max_le_iff.mpr ⟨hn false, hn true⟩

/-- Exported C19Core declaration: channelHessianOfProfile. -/
def channelHessianOfProfile (f : MacroPoint → SiteVector) (x : MacroPoint) : ChannelHessian :=
  fun a b => fromVectorCoords fun c j z => macroHessian (fun x => vectorCoord c j z (f x)) x a b

/-- A single smooth vector profile fixes all twelve Hessian components. Its values
at wrapped neighbors must agree with the translated coordinate samples. -/
theorem channelTaylor_of_profile (g : C19Lattice Site) (ε Mx : ℝ)
    (f : MacroPoint → SiteVector) (point : Site → MacroPoint) (hf : ContDiff ℝ 4 f)
    (hMx : 0 ≤ Mx)
    (hplus : ∀ i n,
      f (point i + ε • (fun a => (c19Coord a n : ℝ))) = f (point (g.neighbor i n)))
    (hminus : ∀ i n,
      f (point i + (-ε) • (fun a => (c19Coord a n : ℝ))) =
        f (point (g.neighbor i (c19Reverse n))))
    (h₄ : ∀ i n b j z s,
      |iteratedDeriv 4 (spatialLine (fun x => vectorCoord b j z (f x)) (point i) n) s| ≤ 12*Mx) :
    ChannelTaylor g ε (2*Mx) (f ∘ point) (fun i => channelHessianOfProfile f (point i)) := by
  intro i n
  have hk : 0 ≤ Mx*ε^4 := by positivity
  rw [mul_assoc]
  apply norm_from_coord_bounds _ (Mx*ε^4) hk
  intro b j z
  let P := vectorCoord b j z
  let scalar := fun x => P (f x)
  have hsd : ContDiff ℝ 4 scalar := P.contDiff.comp hf
  have hsp := spatialTaylor_of_profile g ε Mx scalar point hsd
    (fun i n => congrArg P (hplus i n)) (fun i n => congrArg P (hminus i n))
    (fun i n s => h₄ i n b j z s) i n
  simpa [P, scalar, vectorSymmetric, channelCurvature, channelHessianOfProfile, directionalCurvature,
    symmetricDifference, sub_eq_add_neg, add_assoc, add_left_comm, add_comm, two_mul, smul_eq_mul]
    using hsp

/-- Exported C19Core declaration: timeSecond. -/
def timeSecond (f : ℝ → SiteVector) (t : ℝ) : SiteVector :=
  fromVectorCoords fun b j z => iteratedDeriv 2 (fun x => vectorCoord b j z (f x)) t

/-- Temporal consistency comes from the smooth position curves, before comparing their force. -/
theorem vector_time_consistency [Fintype Site] (f : Site → ℝ → SiteVector) (t h Mt : ℝ)
    (hh : h ≠ 0) (hMt : 0 ≤ Mt) (hf : ∀ i, ContDiff ℝ 4 (f i))
    (h₄ : ∀ i b j z s, |iteratedDeriv 4 (fun x => vectorCoord b j z (f i x)) s| ≤ 12*Mt) :
    ‖centeredDefect (fun _ => fun i => timeSecond (f i) t) h
      (fun i => f i (t-h)) (fun i => f i t) (fun i => f i (t+h))‖ ≤ (2*Mt)*h^2 := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  rw [mul_assoc]
  apply norm_from_coord_bounds _ (Mt*h^2) (by positivity)
  intro b j z
  let P := vectorCoord b j z
  let scalar := fun x => P (f i x)
  have hh₂ : 0 < h^2 := sq_pos_of_ne_zero hh
  have hs := centered_second_error scalar t h (12*Mt) (P.contDiff.comp (hf i))
    (fun s => h₄ i b j z s)
  have he : |(h^2)⁻¹*(scalar (t+h)-2*scalar t+scalar (t-h))-iteratedDeriv 2 scalar t| ≤
      Mt*h^2 := by
    rw [show (h^2)⁻¹*(scalar (t+h)-2*scalar t+scalar (t-h))-iteratedDeriv 2 scalar t =
      (scalar (t+h)-2*scalar t+scalar (t-h)-h^2*iteratedDeriv 2 scalar t)/h^2 by field_simp,
      abs_div, abs_of_pos hh₂, div_le_iff₀ hh₂]
    convert hs using 1
    ring
  simpa [P, scalar, centeredDefect, timeSecond, smul_eq_mul, two_nsmul, two_mul, mul_add] using he

/-- The smooth-field handoff: both continuum accelerations enter the time certificate,
and the spatial certificate follows from the actual transported channels of that field. -/
theorem smooth_reference_consistency [Fintype Site] (g : C19Lattice Site)
    (f : ℝ → MacroPoint → SiteVector) (point : Site → MacroPoint)
    (ε h t M Mx Mt : ℝ) (hh : h ≠ 0) (hM : 0 ≤ M) (hx0 : 0 ≤ Mx) (ht0 : 0 ≤ Mt)
    (hpos : ‖fun i => f t (point i)‖ ≤ M)
    (hspace : ContDiff ℝ 4 (f t))
    (htime : ∀ i, ContDiff ℝ 4 (fun s => f s (point i)))
    (hplus : ∀ i n, f t (point i + ε • (fun a => (c19Coord a n : ℝ))) =
      f t (point (g.neighbor i n)))
    (hminus : ∀ i n, f t (point i + (-ε) • (fun a => (c19Coord a n : ℝ))) =
      f t (point (g.neighbor i (c19Reverse n))))
    (hx₄ : ∀ i n b j z s,
      |iteratedDeriv 4 (spatialLine (fun x => vectorCoord b j z (channels (f t x)))
        (point i) n) s| ≤ 12*Mx)
    (ht₄ : ∀ i b j z s, |iteratedDeriv 4 (fun x => vectorCoord b j z (f x (point i))) s| ≤ 12*Mt)
    (hpde : (fun i => timeSecond (fun s => f s (point i)) t) =
      effectiveVectorForce ε (fun i => f t (point i))
        (fun i => channelHessianOfProfile (channels ∘ f t) (point i))) :
    ‖centeredDefect (vectorForce g) h (fun i => f (t-h) (point i)) (fun i => f t (point i))
      (fun i => f (t+h) (point i))‖ ≤ vectorResidualBound ε h M (2*Mx) (2*Mt) := by
  have hsp := channelTaylor_of_profile g ε Mx (channels ∘ f t) point
    (smooth_channels hspace) hx0 (fun i n => congrArg channels (hplus i n))
    (fun i n => congrArg channels (hminus i n)) hx₄
  have ht := vector_time_consistency (fun i s => f s (point i)) t h Mt hh ht0 htime ht₄
  rw [hpde] at ht
  exact full_consistency g ε h M (2*Mx) (2*Mt) _ _ _ _ hM (by positivity) hpos hsp ht

/-- At a site with transverse fields χ = c e₀ and Ψ = p e₁,
the 01 area curvature acts nontrivially on both rows. -/
theorem transverse_area_response (p c a : ℝ) (hp : p ≠ 0) (hc : c ≠ 0) (ha : a ≠ 0) :
    let state : SiteVector := (c3ScaleReal p (basis 1), c3ScaleReal c (basis 0))
    let curvature : SiteVector := (c3ScaleReal a (basis 0), 0)
    (transportResponse state curvature).1 1 ≠ 0 ∧
      (transportResponse state curvature).2 0 ≠ 0 := by
  have hp' : (p:ℂ) ≠ 0 := by exact_mod_cast hp
  have hc' : (c:ℂ) ≠ 0 := by exact_mod_cast hc
  have ha' : (a:ℂ) ≠ 0 := by exact_mod_cast ha
  norm_num [transportResponse, c3ScaleReal, wedgeAdjoint, basis, hp', hc', ha']

/-- Exported C19Core declaration: areaOrigin. -/
private def areaOrigin : PeriodicCubicSite 2 := fun _ => 0

/-- Exported C19Core declaration: areaWitness. -/
private def areaWitness (i : PeriodicCubicSite 2) : SiteVector :=
  (c3ScaleReal (if i 0 = 0 then 1 else 2) (basis 1), c3ScaleReal 18 (basis 0))

/-- An occupied periodic cube array whose exact native area force has both rows live. -/
theorem periodic_area_active :
    ∃ (q : State (PeriodicCubicSite 2)) (i : PeriodicCubicSite 2),
      let d := vectorStencil (periodicC19Geometry 2) (channels ∘ vectorLayer q) i
      d.2 = 0 ∧ (transportResponse (atSite q i) d).1 1 ≠ 0 ∧
        (transportResponse (atSite q i) d).2 0 ≠ 0 := by
  refine ⟨stateOfLayer areaWitness, areaOrigin, ?_⟩
  simp only [vectorLayer_stateOfLayer]
  have hz (n : C19Neighbor) :
      (periodicC19Neighbor 2 areaOrigin n) 0 = 0 ↔ c19Coord 0 n = 0 := by
    fin_cases n <;> decide
  have hw : (∑ n : C19Neighbor, if c19Coord 0 n = 0 then (0:ℝ) else
      36*c19Weight n) = 432 := by
    simp_rw [c19_weight_is_integer_weight]
    exact_mod_cast (show (∑ n : C19Neighbor, if c19Coord 0 n = 0 then (0:ℤ) else
      36*c19IntegerWeight n) = 432 by decide)
  have hs : vectorStencil (periodicC19Geometry 2) (channels ∘ areaWitness) areaOrigin =
      (432:ℝ) • ((basis 0, 0) : SiteVector) := by
    unfold vectorStencil
    rw [← hw, Finset.sum_smul]
    apply Finset.sum_congr rfl
    intro n _
    have hr : (periodicC19Geometry 2).neighbor areaOrigin n = periodicC19Neighbor 2 areaOrigin n := rfl
    rw [hr]
    by_cases hn : c19Coord 0 n = 0
    · have h := (hz n).mpr hn
      have hq : areaWitness (periodicC19Neighbor 2 areaOrigin n) = areaWitness areaOrigin := by
        simp [areaWitness, areaOrigin, h]
      simp [hq, hn]
    · have h : (periodicC19Neighbor 2 areaOrigin n) 0 ≠ 0 := fun hc => hn ((hz n).mp hc)
      apply Prod.ext <;> funext j <;> fin_cases j <;>
        simp [areaWitness, areaOrigin, channels, wedge, c3ScaleReal, basis, hn, h,
          Complex.real_smul]
      ring
  change (vectorStencil (periodicC19Geometry 2) (channels ∘ areaWitness) areaOrigin).2 = 0 ∧ _
  have hb : (432:ℝ) • ((basis 0, 0) : SiteVector) = (c3ScaleReal 432 (basis 0), 0) := by
    apply Prod.ext
    · funext j
      rfl
    · simp
  rw [hs, hb]
  constructor
  · simp
  · have h := transverse_area_response 1 18 432 (by norm_num) (by norm_num) (by norm_num)
    simpa [atSite, stateOfLayer, areaWitness, areaOrigin] using h

/-- The old alignment sign uses a real inner product. It can annotate a block
but does not determine its exterior-area content. -/
def positiveAlignment (p : SiteVector) : Prop := 0 < c3RealPair p.2 p.1

/-- Exported C19Core declaration: bitExample. -/
private def bitExample (flip i : Bool) : SiteVector :=
  (fun j => if j = 0 then 2 else if j = 2 then if i = flip then 1 else -1 else 0,
    fun j => if j = 0 then 2 else if j = 1 then if i then 1 else -1 else 0)

/-- Exported C19Core declaration: same_bits_same_means_different_area. -/
theorem same_bits_same_means_different_area :
    ∃ q r : VectorLayer Bool,
      (∀ i, positiveAlignment (q i) ↔ positiveAlignment (r i)) ∧
      (∑ i, q i) = (∑ i, r i) ∧
      (∑ i, (channels (q i)).1 2) ≠ (∑ i, (channels (r i)).1 2) := by
  classical
  refine ⟨bitExample false, bitExample true, ?_, ?_, ?_⟩
  · intro i
    cases i <;> norm_num [positiveAlignment, bitExample, c3RealPair, Fin.sum_univ_three,
      Complex.mul_re, Complex.mul_im]
  · apply Prod.ext <;> funext j <;> fin_cases j <;>
      norm_num [Fintype.sum_bool, bitExample]
  · norm_num [Fintype.sum_bool, channels, bitExample, wedge]

end
end C19Core.CoarseGraining
