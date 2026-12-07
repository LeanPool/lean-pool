/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C182DirectionalRank.C182Joint.Configuration
public import LeanPool.C182DirectionalRank.C182Law.FourierLaw

/-! Spatial Slater mixture of the actual Fourier restriction eigenmodes. Neither an input
probability law on configurations nor a detector coupling is used. -/

@[expose] public section
noncomputable section
open MeasureTheory C182Rank U22P C182Full C182Fredholm C182Law
open scoped InnerProductSpace ComplexConjugate
namespace C182Joint
/-- The mode rescaling factor `1 / √(1 - x)` for occupation `x < 1`. -/
def scale (x : ℝ) := Real.sqrt ((1-x)⁻¹)
/-- Frame coefficients for the selected modes, each rescaled by its occupation-dependent factor. -/
def weightedModes {H I X} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (b : HilbertBasis I ℂ H) (U : Set I) (x : I → ℝ) (e : X → H) (i : U) (p : X) : ℂ :=
  (scale (x i.val):ℂ) * frameCoefficient b e i.val p
theorem scaled_diagonal {X I : Type*} [MeasurableSpace X] [DecidableEq I] (μ : Measure X)
    (f : I → X → ℂ) (x : I → ℝ) (hx : ∀ i, x i < 1)
    (hi : ∀ i j, Integrable (fun y => f i y * conj (f j y)) μ) (ho : Ort μ f x) :
    let g := fun i y => (scale (x i):ℂ) * f i y
    (∀ i j, Integrable (fun y => g i y * conj (g j y)) μ) ∧ Ort μ g (odds x) := by
  dsimp only
  have eq (i j : I) (y : X) :
      (scale (x i):ℂ) * f i y * conj ((scale (x j):ℂ) * f j y) =
      ((scale (x i):ℂ)*(scale (x j):ℂ)) * (f i y * conj (f j
          y)) := by simp only [map_mul,Complex.conj_ofReal];ring
  refine ⟨fun i j => ?_,fun i j => ?_⟩
  · simp_rw [eq];exact (hi i j).const_mul _
  · simp_rw [eq];rw [integral_const_mul,ho]
    split_ifs with h
    · subst j
      rw [←Complex.ofReal_mul,←Complex.ofReal_mul]
      apply congrArg Complex.ofReal
      rw [←sq,scale,Real.sq_sqrt (inv_nonneg.mpr (sub_nonneg.mpr (hx _).le))];unfold odds;ring
    · ring

theorem physical_spatial_law {d : ℕ} {Ω A : Set (Site d)}
    (ho : MeasurableSet Ω) (fo : capMeasure d Ω < ⊤) (fa : capMeasure d A < ⊤)
    (gap : ‖exteriorRestriction d Ω A‖ < 1) :
    ∃ (I : Type) (b : HilbertBasis I ℂ (pocketSector d Ω)) (x : I → ℝ) (U : Set I),
    U.Countable ∧ (∀ i, gram (exteriorRestriction d Ω A) (b i) = (x i:ℂ) • b i) ∧
    (∀ i, 0 ≤ x i ∧ x i < 1) ∧ Summable x ∧ (∀ i ∉ U, x i = 0) ∧
    let μ := (capMeasure d).restrict A
    let f := weightedModes b U x (scalarE ho fo)
    let q := odds (fun i : U => x i.val)
    let P := configLaw μ f q
    (∀ i, 0≤q i) ∧ Summable q ∧ (∀ i j, Integrable (fun y => f i y * conj (f j y)) μ) ∧
    (@Ort _ _ _ μ f q (Classical.decEq _)) ∧
    IsProbabilityMeasure P ∧ P.map Sigma.fst = countLaw q ∧
    FactorialLaw μ (scalarK Ω) (P.map Sigma.fst) := by
  classical
  obtain ⟨I,b,x,U,hu,eig,band,sm,hout,_,law,_⟩ := physical_count_construction ho fo fa gap
  let _ := hu.to_subtype
  let _ : DecidableEq U := Classical.decEq _
  let V := exteriorRestriction d Ω A
  let μ := (capMeasure d).restrict A
  let _ : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr fa.ne
  let φ (i : U) := frameCoefficient b (scalarE ho fo) i.val
  let x' := fun i : U => x i.val
  let q := odds x'
  have di : 0 < 1-‖V‖^2 := by
    have h := mul_pos (sub_pos.mpr gap) (show 0 < 1+‖V‖ by positivity)
    dsimp only [V] at *;nlinarith
  have hf (i : U) : 1-‖V‖^2 ≤ 1-x' i := sub_le_sub_left (band _).2 _
  have qn (i : U) : 0≤q i := div_nonneg (band _).1 (di.le.trans (hf _))
  have qs := odds_summable x' di (fun i => (band _).1) hf (sm.subtype (fun i => i ∈ U))
  have hh : Ort μ φ x' := by
    intro i j
    change (∫ y, ⟪b i.val,scalarE ho fo y⟫_ℂ * conj ⟪b j.val,
        scalarE ho fo y⟫_ℂ ∂(capMeasure d).restrict A) = _
    rw [scalar_gram_entry]
    change ⟪b i.val, gram V (b j.val)⟫_ℂ = _
    rw [eig,inner_smul_right (b i.val) (b j.val) (x j.val:ℂ),orthonormal_iff_ite.mp b.orthonormal]
    by_cases e : i=j
    · subst j;simp [x']
    · simp [e,show i.val ≠ j.val from fun v => e (Subtype.ext v)]
  have ce (i : U) : Continuous (φ i) := continuous_const.inner (scalarE_cont ho fo)
  have nb (i : U) (p : Site d) : ‖φ i p‖^2 ≤ (capMeasure d).real Ω := by
    have h := (frameCoefficient_bessel b (scalarE ho fo) {i.val}
        p).trans (sectorEvaluation_norm_sq ho fo _).le
    simpa only [Finset.sum_singleton] using h
  have hi (i j : U) : Integrable (fun y => φ i y * conj (φ j y)) μ := by
    apply Integrable.of_bound ((ce i).mul (Complex.continuous_conj.comp (ce
        j))).aestronglyMeasurable ((capMeasure d).real Ω)
    apply Filter.Eventually.of_forall; intro p
    change ‖φ i p * conj (φ j p)‖ ≤ _
    rw [norm_mul,Complex.norm_conj];nlinarith [nb i p,nb j p,sq_nonneg (‖φ i p‖-‖φ j p‖)]
  obtain ⟨inte,diag⟩ := scaled_diagonal μ φ x' (fun i => by linarith [(di.trans_le (hf i))]) hi hh
  let f := weightedModes b U x (scalarE ho fo)
  have card := config_card μ f q qn qs inte diag
  exact ⟨I,b,x,U,hu,eig,fun i => ⟨(band i).1, (band i).2.trans_lt (by linarith : ‖V‖^2 < 1)⟩,sm,
      hout,qn,qs,inte,diag,config_probability μ f q qn qs inte diag,card,card ▸ law⟩
end C182Joint
