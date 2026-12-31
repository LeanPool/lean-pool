/-
Copyright (c) 2026 Dawid Trela and OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dawid Trela, OpenAI
-/
module

public import LeanPool.MovingSofa.Development.Geometry.Foundations.AreaCertificateInputs
public import LeanPool.MovingSofa.GerverSofa.KernelOnly.PartE.ClosedGrid
public import LeanPool.MovingSofa.GerverSofa.KernelOnly.PartE.FastIntervals

/-!
# Fixed-point arithmetic for Gerver cell rejection

Use the existing scaled integer intervals to evaluate the degree-ten
trigonometric bounds and the two residual formulas. Every rounded product
is enclosed at the same grid scale. A strict sign for one of these wider
residuals certifies the original rational test. An inconclusive sign is
checked with the sparse exact evaluator.
-/

@[expose] public section

namespace GerverSofa.PartE.FixedPointResiduals

open LeanCert.Core IntervalRat GerverSofa.PartALeanCert MovingSofa.GerverAreaCert

private structure Covers (outer inner : IntervalRat) : Prop where
  lower : outer.lo ≤ inner.lo
  upper : inner.hi ≤ outer.hi

private theorem Covers.refl (interval : IntervalRat) : Covers interval interval :=
  ⟨le_rfl, le_rfl⟩

private theorem Covers.endpoints {outer inner : IntervalRat} (covered : Covers outer inner) :
    (inner.lo : ℝ) ∈ outer ∧ (inner.hi : ℝ) ∈ outer := by
  rw [IntervalRat.mem_def, IntervalRat.mem_def]
  exact ⟨⟨by exact_mod_cast covered.lower, by exact_mod_cast inner.le.trans covered.upper⟩,
    ⟨by exact_mod_cast covered.lower.trans inner.le, by exact_mod_cast covered.upper⟩⟩

private theorem Covers.mul {outerLeft outerRight innerLeft innerRight : IntervalRat}
    (left : Covers outerLeft innerLeft) (right : Covers outerRight innerRight) :
    Covers (outerLeft.mul outerRight) (innerLeft.mul innerRight) := by
  have ⟨leftLo, leftHi⟩ := left.endpoints
  have ⟨rightLo, rightHi⟩ := right.endpoints
  have ll := IntervalRat.mem_mul leftLo rightLo
  have lh := IntervalRat.mem_mul leftLo rightHi
  have hl := IntervalRat.mem_mul leftHi rightLo
  have hh := IntervalRat.mem_mul leftHi rightHi
  simp only [IntervalRat.mem_def, ← Rat.cast_mul] at ll lh hl hh
  constructor
  · change (outerLeft.mul outerRight).lo ≤ IntervalRat.min4 (innerLeft.lo * innerRight.lo)
      (innerLeft.lo * innerRight.hi) (innerLeft.hi * innerRight.lo) (innerLeft.hi * innerRight.hi)
    simp only [IntervalRat.min4, le_min_iff]
    exact ⟨⟨by exact_mod_cast ll.1, by exact_mod_cast lh.1⟩,
      ⟨by exact_mod_cast hl.1, by exact_mod_cast hh.1⟩⟩
  · change IntervalRat.max4 (innerLeft.lo * innerRight.lo) (innerLeft.lo * innerRight.hi)
      (innerLeft.hi * innerRight.lo) (innerLeft.hi * innerRight.hi) ≤ (outerLeft.mul outerRight).hi
    simp only [IntervalRat.max4, max_le_iff]
    exact ⟨⟨by exact_mod_cast ll.2, by exact_mod_cast lh.2⟩,
      ⟨by exact_mod_cast hl.2, by exact_mod_cast hh.2⟩⟩

private theorem scale_pos : (0 : ℚ) < (M : ℚ) := by norm_num [M]

/-- Round a rational down in grid units by dividing its scaled numerator. -/
def gridFloor (value : ℚ) : ℤ := (M * value.num) / (value.den : ℤ)

private theorem floor_scaled_fraction (scale : ℤ) (value : ℚ) :
    (scale * value.num) / (value.den : ℤ) = ⌊(scale : ℚ) * value⌋ := by
  have fraction : (value.num : ℚ) / (value.den : ℚ) = value := by
    rw [← Int.cast_natCast, Rat.intCast_div_eq_divInt, Rat.num_divInt_den]
  rw [← Rat.floor_intCast_div_natCast, Int.cast_mul, mul_div_assoc, fraction]

private theorem gridFloor_eq (value : ℚ) : gridFloor value = ⌊(M : ℚ) * value⌋ :=
  floor_scaled_fraction M value

/-- Convert to the grid with outward rounding. -/
def fromRat (interval : IntervalRat) : SI :=
  ⟨gridFloor interval.lo, gridFloor interval.hi + 1⟩

private structure Encloses (outer : SI) (inner : IntervalRat) : Prop where
  lower : (outer.lo : ℚ) / (M : ℚ) ≤ inner.lo
  upper : inner.hi ≤ (outer.hi : ℚ) / (M : ℚ)

private theorem fromRat_encloses (interval : IntervalRat) :
    Encloses (fromRat interval) interval := by
  constructor
  · change (gridFloor interval.lo : ℚ) / (M : ℚ) ≤ interval.lo
    rw [gridFloor_eq]
    exact (div_le_iff₀' scale_pos).2 (Int.floor_le _)
  · change interval.hi ≤ ((gridFloor interval.hi + 1 : ℤ) : ℚ) / (M : ℚ)
    apply (le_div_iff₀' scale_pos).2
    rw [gridFloor_eq]
    push_cast
    exact (Int.lt_floor_add_one _).le

private theorem Encloses.add {outerLeft outerRight : SI} {innerLeft innerRight : IntervalRat}
    (left : Encloses outerLeft innerLeft) (right : Encloses outerRight innerRight) :
    Encloses (SI.add outerLeft outerRight) (innerLeft.add innerRight) := by
  constructor
  · change ((outerLeft.lo + outerRight.lo : ℤ) : ℚ) / (M : ℚ) ≤ innerLeft.lo + innerRight.lo
    simpa only [Int.cast_add, add_div] using add_le_add left.lower right.lower
  · change innerLeft.hi + innerRight.hi ≤ ((outerLeft.hi + outerRight.hi : ℤ) : ℚ) / (M : ℚ)
    simpa only [Int.cast_add, add_div] using add_le_add left.upper right.upper

private theorem Encloses.neg {outer : SI} {inner : IntervalRat} (covered : Encloses outer inner) :
    Encloses (SI.neg outer) inner.neg := by
  constructor
  · change ((-outer.hi : ℤ) : ℚ) / (M : ℚ) ≤ -inner.hi
    simpa only [Int.cast_neg, neg_div] using neg_le_neg covered.upper
  · change -inner.lo ≤ ((-outer.lo : ℤ) : ℚ) / (M : ℚ)
    simpa only [Int.cast_neg, neg_div] using neg_le_neg covered.lower

private theorem floor_grid_le (scaled : ℤ) :
    ((scaled / M : ℤ) : ℚ) / (M : ℚ) ≤ (scaled : ℚ) / (M : ℚ) ^ 2 := by
  rw [pow_two, ← div_div]
  apply div_le_div_of_nonneg_right _ scale_pos.le
  apply (le_div_iff₀ scale_pos).2
  exact_mod_cast Int.ediv_mul_le scaled (by norm_num [M])

private theorem le_ceil_grid (scaled : ℤ) :
    (scaled : ℚ) / (M : ℚ) ^ 2 ≤ ((-((-scaled) / M) : ℤ) : ℚ) / (M : ℚ) := by
  rw [Int.cast_neg, neg_div, ← neg_le_neg_iff]
  simp only [neg_neg, ← neg_div, ← Int.cast_neg]
  exact floor_grid_le (-scaled)

private theorem imin_eq_min (a b : ℤ) : SI.imin a b = min a b := by
  unfold SI.imin
  split_ifs with h
  · exact (min_eq_left h).symm
  · exact (min_eq_right (le_of_not_ge h)).symm

private theorem imax_eq_max (a b : ℤ) : SI.imax a b = max a b := by
  unfold SI.imax
  split_ifs with h
  · exact (max_eq_right h).symm
  · exact (max_eq_left (le_of_not_ge h)).symm

private def toInterval (outer : SI) (ordered : (outer.lo : ℚ) / M ≤ (outer.hi : ℚ) / M) :
    IntervalRat :=
  ⟨(outer.lo : ℚ) / M, (outer.hi : ℚ) / M, ordered⟩

private theorem Encloses.ordered {outer : SI} {inner : IntervalRat}
    (enclosed : Encloses outer inner) : (outer.lo : ℚ) / M ≤ (outer.hi : ℚ) / M :=
  enclosed.lower.trans (inner.le.trans enclosed.upper)

private theorem Encloses.mul {outerLeft outerRight : SI} {innerLeft innerRight : IntervalRat}
    (left : Encloses outerLeft innerLeft) (right : Encloses outerRight innerRight) :
    Encloses (SI.mul outerLeft outerRight) (innerLeft.mul innerRight) := by
  let leftInterval := toInterval outerLeft left.ordered
  let rightInterval := toInterval outerRight right.ordered
  have leftCovered : Covers leftInterval innerLeft := ⟨left.lower, left.upper⟩
  have rightCovered : Covers rightInterval innerRight := ⟨right.lower, right.upper⟩
  have multiplied := leftCovered.mul rightCovered
  constructor
  · apply le_trans _ multiplied.lower
    rw [show (leftInterval.mul rightInterval).lo = IntervalRat.min4
        (leftInterval.lo * rightInterval.lo) (leftInterval.lo * rightInterval.hi)
        (leftInterval.hi * rightInterval.lo) (leftInterval.hi * rightInterval.hi) from rfl]
    simp only [SI.mul, imin_eq_min, leftInterval, rightInterval, toInterval,
      IntervalRat.min4, div_mul_div_comm, ← pow_two, ← Int.cast_mul, min_div_div_right
      (sq_nonneg (M : ℚ)), ← Int.cast_min]
    exact floor_grid_le _
  · apply le_trans multiplied.upper
    rw [show (leftInterval.mul rightInterval).hi = IntervalRat.max4
        (leftInterval.lo * rightInterval.lo) (leftInterval.lo * rightInterval.hi)
        (leftInterval.hi * rightInterval.lo) (leftInterval.hi * rightInterval.hi) from rfl]
    simp only [SI.mul, imax_eq_max, leftInterval, rightInterval, toInterval,
      IntervalRat.max4, div_mul_div_comm, ← pow_two, ← Int.cast_mul, max_div_div_right
      (sq_nonneg (M : ℚ)), ← Int.cast_max]
    exact le_ceil_grid _

/-- Test whether the grid interval has strictly positive or strictly negative sign. -/
def excludesZero (interval : SI) : Bool := decide (interval.hi < 0 ∨ 0 < interval.lo)

private theorem Encloses.excludesZero {outer : SI} {inner : IntervalRat}
    (enclosed : Encloses outer inner) (excluded : excludesZero outer = true) :
    intervalExcludesZero inner = true := by
  have hrat : outer.hi < 0 ∨ 0 < outer.lo := of_decide_eq_true excluded
  change decide (inner.hi < 0 ∨ 0 < inner.lo) = true
  rw [decide_eq_true_eq]
  rcases hrat with negative | positive
  · exact Or.inl (enclosed.upper.trans_lt (div_neg_of_neg_of_pos (by exact_mod_cast negative)
      scale_pos))
  · exact Or.inr ((div_pos (by exact_mod_cast positive) scale_pos).trans_le enclosed.lower)

private theorem Encloses.trans {outer : SI} {middle inner : IntervalRat}
    (first : Encloses outer middle) (second : Covers middle inner) :
    Encloses outer inner :=
  ⟨first.lower.trans second.lower, second.upper.trans first.upper⟩

private theorem covers_clip (interval : IntervalRat) :
    Covers interval (FastIntervals.clip interval) := by
  unfold FastIntervals.clip
  split
  · rename_i result equation
    exact ⟨(intersect_subset_left equation).1, (intersect_subset_left equation).2⟩
  · exact Covers.refl interval

/-- Evaluate a Taylor polynomial by Horner iteration on the grid. -/
def horner (coefficients : List ℚ) (interval : SI) : SI :=
  coefficients.foldr (fun coefficient value =>
    SI.add (fromRat (singleton coefficient)) (SI.mul value interval))
    (fromRat (singleton 0))

private theorem horner_encloses (coefficients : List ℚ) {outer : SI}
    {inner : IntervalRat} (covered : Encloses outer inner) :
    Encloses (horner coefficients outer) (evalTaylorSeries coefficients inner) := by
  induction coefficients with
  | nil => exact fromRat_encloses _
  | cons coefficient rest ih =>
    exact (fromRat_encloses (singleton coefficient)).add (ih.mul covered)

/-- Outward enclosure of the degree-ten sine approximation and its remainder. -/
def sine (interval : IntervalRat) : SI :=
  let input := fromRat interval
  let remainder := fromRat (sinRemainderBoundComputable interval 10)
  if 0 < interval.lo then
    SI.add (SI.mul (horner FastIntervals.sineEvenCoefficients (SI.mul input input)) input)
      remainder
  else
    SI.add (horner FastIntervals.sineCoefficients input) remainder

/-- Outward enclosure of the degree-ten cosine approximation and its remainder. -/
def cosine (interval : IntervalRat) : SI :=
  let input := fromRat interval
  let remainder := fromRat (cosRemainderBoundComputable interval 10)
  if 0 < interval.lo then
    SI.add (horner FastIntervals.cosineEvenCoefficients (SI.mul input input)) remainder
  else
    SI.add (horner FastIntervals.cosineCoefficients input) remainder

private theorem sine_encloses (interval : IntervalRat) :
    Encloses (sine interval) (sinComputable interval 10) := by
  rw [← FastIntervals.sineSparse_eq]
  simp only [sine, FastIntervals.sineSparse]
  have input := fromRat_encloses interval
  have remainder := fromRat_encloses (sinRemainderBoundComputable interval 10)
  split_ifs with positive
  · simp only [FastIntervals.multiplyForTaylor_eq_mul,
      FastIntervals.evalTaylor_eq_evalTaylorSeries]
    exact (((horner_encloses _ (input.mul input)).mul input).add remainder).trans
      (covers_clip _)
  · simp only [FastIntervals.sine, FastIntervals.evalTaylor_eq_evalTaylorSeries]
    exact ((horner_encloses _ input).add remainder).trans (covers_clip _)

private theorem cosine_encloses (interval : IntervalRat) :
    Encloses (cosine interval) (cosComputable interval 10) := by
  rw [← FastIntervals.cosineSparse_eq]
  simp only [cosine, FastIntervals.cosineSparse]
  have input := fromRat_encloses interval
  have remainder := fromRat_encloses (cosRemainderBoundComputable interval 10)
  split_ifs with positive
  · simp only [FastIntervals.multiplyForTaylor_eq_mul,
      FastIntervals.evalTaylor_eq_evalTaylorSeries]
    exact ((horner_encloses _ (input.mul input)).add remainder).trans (covers_clip _)
  · simp only [FastIntervals.cosine, FastIntervals.evalTaylor_eq_evalTaylorSeries]
    exact ((horner_encloses _ input).add remainder).trans (covers_clip _)

/-- Compute the two scaled residuals using pre-evaluated trigonometric bounds. -/
def residuals
    (phi theta cosinePhi sinePhi cosineTheta sineTheta : SI) :
    SI × SI :=
  let multiply := SI.mul
  let subtract := fun a b => SI.add a (SI.neg b)
  let scalar := fun q => fromRat (IntervalRat.singleton q)
  let scale := fun q a => multiply (scalar q) a
  let one := scalar 1
  let half := scalar (1 / 2)
  let pi := fromRat kernelPiInterval
  let delta := subtract theta phi
  let base := SI.add
    (SI.add (subtract (subtract (scale (1 / 2) pi) phi) theta)
      (scale (1 / 2) delta)) (scale (1 / 4) (multiply delta delta))
  let denominator := subtract cosinePhi
    (multiply (SI.add one (scale (1 / 2) delta)) sinePhi)
  let numerator := SI.add
    (SI.add (SI.add sinePhi half) (SI.neg (scale (1 / 2) cosinePhi)))
    (multiply base sinePhi)
  let numeratorB := SI.add
    (multiply numerator (SI.add one (scale (1 / 2) delta)))
    (multiply base denominator)
  let first := SI.add
    (SI.add (SI.add (SI.add
      (subtract (multiply numerator (subtract cosineTheta cosinePhi))
        (multiply (scale 2 numeratorB) sinePhi))
      (multiply (multiply (subtract delta one) cosineTheta) denominator))
      (SI.neg (multiply sineTheta denominator)))
      (multiply cosinePhi denominator)) (multiply sinePhi denominator)
  let second := SI.add
    (SI.add (SI.add (SI.add
      (subtract (multiply numerator (SI.add (scale 3 sineTheta) sinePhi))
        (multiply (scale 2 numeratorB) cosinePhi))
      (multiply (multiply (scale 3 (subtract delta one)) sineTheta) denominator))
      (multiply (scale 3 cosineTheta) denominator))
      (SI.neg (multiply sinePhi denominator)))
    (multiply cosinePhi denominator)
  (first, second)

/-- Replay `residuals` with a supplied grid product. -/
def residualsWithProduct
    (multiply : SI → SI → SI) (phi theta cosinePhi sinePhi cosineTheta sineTheta : SI) :
    SI × SI :=
  let subtract := fun a b => SI.add a (SI.neg b)
  let scalar := fun q => fromRat (IntervalRat.singleton q)
  let scale := fun q a => multiply (scalar q) a
  let one := scalar 1
  let half := scalar (1 / 2)
  let pi := fromRat kernelPiInterval
  let delta := subtract theta phi
  let base := SI.add
    (SI.add (subtract (subtract (scale (1 / 2) pi) phi) theta)
      (scale (1 / 2) delta)) (scale (1 / 4) (multiply delta delta))
  let denominator := subtract cosinePhi
    (multiply (SI.add one (scale (1 / 2) delta)) sinePhi)
  let numerator := SI.add
    (SI.add (SI.add sinePhi half) (SI.neg (scale (1 / 2) cosinePhi)))
    (multiply base sinePhi)
  let numeratorB := SI.add
    (multiply numerator (SI.add one (scale (1 / 2) delta)))
    (multiply base denominator)
  let cosinePhiProduct := multiply cosinePhi denominator
  let sinePhiProduct := multiply sinePhi denominator
  let first := SI.add
    (SI.add (SI.add (SI.add
      (subtract (multiply numerator (subtract cosineTheta cosinePhi))
        (multiply (scale 2 numeratorB) sinePhi))
      (multiply (multiply (subtract delta one) cosineTheta) denominator))
      (SI.neg (multiply sineTheta denominator)))
      cosinePhiProduct) sinePhiProduct
  let second := SI.add
    (SI.add (SI.add (SI.add
      (subtract (multiply numerator (SI.add (scale 3 sineTheta) sinePhi))
        (multiply (scale 2 numeratorB) cosinePhi))
      (multiply (multiply (scale 3 (subtract delta one)) sineTheta) denominator))
      (multiply (scale 3 cosineTheta) denominator))
      (SI.neg sinePhiProduct)) cosinePhiProduct
  (first, second)

/-- Evaluate the two residuals using the supplied grid operations. -/
def residualsFromGrid (scalar : ℚ → SI) (pi : SI) (scale : ℚ → SI → SI)
    (multiply : SI → SI → SI) (phi theta cosinePhi sinePhi cosineTheta sineTheta : SI) :
    SI × SI :=
  let subtract := fun a b => SI.add a (SI.neg b)
  let one := scalar 1
  let half := scalar (1 / 2)
  let delta := subtract theta phi
  let halfDelta := scale (1 / 2) delta
  let base := SI.add
    (SI.add (subtract (subtract (scale (1 / 2) pi) phi) theta)
      halfDelta) (scale (1 / 4) (multiply delta delta))
  let onePlusHalfDelta := SI.add one halfDelta
  let denominator := subtract cosinePhi
    (multiply onePlusHalfDelta sinePhi)
  let numerator := SI.add
    (SI.add (SI.add sinePhi half) (SI.neg (scale (1 / 2) cosinePhi)))
    (multiply base sinePhi)
  let numeratorB := SI.add
    (multiply numerator onePlusHalfDelta)
    (multiply base denominator)
  let cosinePhiProduct := multiply cosinePhi denominator
  let sinePhiProduct := multiply sinePhi denominator
  let first := SI.add
    (SI.add (SI.add (SI.add
      (subtract (multiply numerator (subtract cosineTheta cosinePhi))
        (multiply (scale 2 numeratorB) sinePhi))
      (multiply (multiply (subtract delta one) cosineTheta) denominator))
      (SI.neg (multiply sineTheta denominator)))
      cosinePhiProduct) sinePhiProduct
  let second := SI.add
    (SI.add (SI.add (SI.add
      (subtract (multiply numerator (SI.add (scale 3 sineTheta) sinePhi))
        (multiply (scale 2 numeratorB) cosinePhi))
      (multiply (multiply (scale 3 (subtract delta one)) sineTheta) denominator))
      (multiply (scale 3 cosineTheta) denominator))
      (SI.neg sinePhiProduct)) cosinePhiProduct
  (first, second)

private theorem residualsFromGrid_encloses {Covered : SI → IntervalRat → Prop}
    (scalar : ℚ → SI) (pi : SI) (scale : ℚ → SI → SI) (multiply : SI → SI → SI)
    (scalarEncloses : ∀ value, Covered (scalar value) (singleton value))
    (piEncloses : Covered pi kernelPiInterval)
    (scaleEncloses : ∀ {value : ℚ} {outer : SI} {inner : IntervalRat}, 0 ≤ value →
      Covered outer inner → Covered (scale value outer) ((singleton value).mul inner))
    (addEncloses : ∀ {a b : SI} {x y : IntervalRat}, Covered a x → Covered b y →
      Covered (SI.add a b) (x.add y))
    (negEncloses : ∀ {a : SI} {x : IntervalRat}, Covered a x → Covered (SI.neg a) x.neg)
    (multiplyEncloses : ∀ {a b : SI} {x y : IntervalRat}, Covered a x → Covered b y →
      Covered (multiply a b) (x.mul y))
    {phi theta cosinePhi sinePhi cosineTheta sineTheta : IntervalRat}
    {gridPhi gridTheta gridCosinePhi gridSinePhi gridCosineTheta gridSineTheta : SI}
    (phiEnclosed : Covered gridPhi phi) (thetaEnclosed : Covered gridTheta theta)
    (cosinePhiEnclosed : Covered gridCosinePhi cosinePhi)
    (sinePhiEnclosed : Covered gridSinePhi sinePhi)
    (cosineThetaEnclosed : Covered gridCosineTheta cosineTheta)
    (sineThetaEnclosed : Covered gridSineTheta sineTheta) :
    let outer := residualsFromGrid scalar pi scale multiply gridPhi gridTheta
      gridCosinePhi gridSinePhi gridCosineTheta gridSineTheta
    let inner := FastIntervals.residualIntervals mul phi theta
      cosinePhi sinePhi cosineTheta sineTheta
    Covered outer.1 inner.1 ∧ Covered outer.2 inner.2 := by
  let halfScale {outer : SI} {inner : IntervalRat} (covered : Covered outer inner) :=
    scaleEncloses (value := 1 / 2) (by norm_num) covered
  let quarterScale {outer : SI} {inner : IntervalRat} (covered : Covered outer inner) :=
    scaleEncloses (value := 1 / 4) (by norm_num) covered
  let twice {outer : SI} {inner : IntervalRat} (covered : Covered outer inner) :=
    scaleEncloses (value := 2) (by norm_num) covered
  let thrice {outer : SI} {inner : IntervalRat} (covered : Covered outer inner) :=
    scaleEncloses (value := 3) (by norm_num) covered
  let delta := addEncloses thetaEnclosed (negEncloses phiEnclosed)
  let halfDelta := halfScale delta
  let unit := scalarEncloses 1
  let base := addEncloses
    (addEncloses (addEncloses (halfScale piEncloses) (negEncloses phiEnclosed))
      (negEncloses thetaEnclosed)) halfDelta
  let base := addEncloses base (quarterScale (multiplyEncloses delta delta))
  let onePlusHalfDelta := addEncloses unit halfDelta
  let denominator := addEncloses cosinePhiEnclosed
    (negEncloses (multiplyEncloses onePlusHalfDelta sinePhiEnclosed))
  let numerator := addEncloses
    (addEncloses (addEncloses sinePhiEnclosed (scalarEncloses (1 / 2)))
      (negEncloses (halfScale cosinePhiEnclosed))) (multiplyEncloses base sinePhiEnclosed)
  let numeratorB := addEncloses (multiplyEncloses numerator onePlusHalfDelta)
    (multiplyEncloses base denominator)
  let centered := addEncloses delta (negEncloses unit)
  let firstDifference := addEncloses cosineThetaEnclosed (negEncloses cosinePhiEnclosed)
  let first := addEncloses (multiplyEncloses numerator firstDifference)
    (negEncloses (multiplyEncloses (twice numeratorB) sinePhiEnclosed))
  let centeredCosine := multiplyEncloses (multiplyEncloses centered cosineThetaEnclosed) denominator
  let sineThetaProduct := multiplyEncloses sineThetaEnclosed denominator
  let cosinePhiProduct := multiplyEncloses cosinePhiEnclosed denominator
  let sinePhiProduct := multiplyEncloses sinePhiEnclosed denominator
  let first := addEncloses (addEncloses (addEncloses (addEncloses first centeredCosine)
    (negEncloses sineThetaProduct)) cosinePhiProduct) sinePhiProduct
  let secondSum := addEncloses (thrice sineThetaEnclosed) sinePhiEnclosed
  let second := addEncloses (multiplyEncloses numerator secondSum)
    (negEncloses (multiplyEncloses (twice numeratorB) cosinePhiEnclosed))
  let centeredSine := multiplyEncloses
    (multiplyEncloses (thrice centered) sineThetaEnclosed) denominator
  let scaledCosineTheta := multiplyEncloses (thrice cosineThetaEnclosed) denominator
  let second := addEncloses (addEncloses (addEncloses (addEncloses second centeredSine)
    scaledCosineTheta) (negEncloses sinePhiProduct)) cosinePhiProduct
  exact ⟨first, second⟩

private theorem residualsWithProduct_encloses
    (multiply : SI → SI → SI)
    (multiplyEncloses : ∀ {a b : SI} {x y : IntervalRat}, Encloses a x → Encloses b y →
      Encloses (multiply a b) (x.mul y))
    {phi theta cosinePhi sinePhi cosineTheta sineTheta : IntervalRat}
    {gridPhi gridTheta gridCosinePhi gridSinePhi gridCosineTheta gridSineTheta : SI}
    (phiEnclosed : Encloses gridPhi phi) (thetaEnclosed : Encloses gridTheta theta)
    (cosinePhiEnclosed : Encloses gridCosinePhi cosinePhi)
    (sinePhiEnclosed : Encloses gridSinePhi sinePhi)
    (cosineThetaEnclosed : Encloses gridCosineTheta cosineTheta)
    (sineThetaEnclosed : Encloses gridSineTheta sineTheta) :
    let outer := residualsWithProduct multiply gridPhi gridTheta gridCosinePhi gridSinePhi
      gridCosineTheta gridSineTheta
    let inner := FastIntervals.residualIntervals mul phi theta
      cosinePhi sinePhi cosineTheta sineTheta
    Encloses outer.1 inner.1 ∧ Encloses outer.2 inner.2 :=
  residualsFromGrid_encloses (fun value => fromRat (singleton value)) (fromRat kernelPiInterval)
    (fun value outer => multiply (fromRat (singleton value)) outer) multiply
    (fun value => fromRat_encloses (singleton value)) (fromRat_encloses kernelPiInterval)
    (fun {_ _ _} _ covered => multiplyEncloses (fromRat_encloses (singleton _)) covered)
    Encloses.add Encloses.neg multiplyEncloses phiEnclosed thetaEnclosed
    cosinePhiEnclosed sinePhiEnclosed cosineThetaEnclosed sineThetaEnclosed

private theorem residuals_enclose
    {phi theta cosinePhi sinePhi cosineTheta sineTheta : IntervalRat}
    {gridPhi gridTheta gridCosinePhi gridSinePhi gridCosineTheta gridSineTheta : SI}
    (phiEnclosed : Encloses gridPhi phi) (thetaEnclosed : Encloses gridTheta theta)
    (cosinePhiEnclosed : Encloses gridCosinePhi cosinePhi)
    (sinePhiEnclosed : Encloses gridSinePhi sinePhi)
    (cosineThetaEnclosed : Encloses gridCosineTheta cosineTheta)
    (sineThetaEnclosed : Encloses gridSineTheta sineTheta) :
    let outer := residuals gridPhi gridTheta gridCosinePhi gridSinePhi
      gridCosineTheta gridSineTheta
    let inner := FastIntervals.residualIntervals mul phi theta
      cosinePhi sinePhi cosineTheta sineTheta
    Encloses outer.1 inner.1 ∧ Encloses outer.2 inner.2 :=
  residualsWithProduct_encloses SI.mul Encloses.mul phiEnclosed thetaEnclosed
    cosinePhiEnclosed sinePhiEnclosed cosineThetaEnclosed sineThetaEnclosed

/-- Check whether the rounded residuals exclude zero. -/
def rejects (cell : AngleCell) : Bool :=
  let phi := cell.phiI
  let theta := cell.thetaI
  let bounds := residuals (fromRat phi) (fromRat theta)
    (cosine phi) (sine phi)
    (cosine theta) (sine theta)
  excludesZero bounds.1 || excludesZero bounds.2

private theorem rejected_of_enclosures (cell : AngleCell) {bounds : SI × SI}
    (covered :
      let inner := FastIntervals.residualIntervals mul cell.phiI cell.thetaI
        (cosComputable cell.phiI 10) (sinComputable cell.phiI 10)
        (cosComputable cell.thetaI 10) (sinComputable cell.thetaI 10)
      Encloses bounds.1 inner.1 ∧ Encloses bounds.2 inner.2)
    (checked : (excludesZero bounds.1 || excludesZero bounds.2) = true) :
    cell.rejected = true := by
  have original : FastIntervals.rejectWith mul cell
      (cosComputable cell.phiI 10) (sinComputable cell.phiI 10)
      (cosComputable cell.thetaI 10) (sinComputable cell.thetaI 10) =
      cell.rejected := rfl
  rw [← original]
  simp only [Bool.or_eq_true] at checked
  simp only [FastIntervals.rejectWith, Bool.or_eq_true]
  exact checked.imp covered.1.excludesZero covered.2.excludesZero

private theorem rejected_of_rounded (cell : AngleCell) (checked : rejects cell = true) :
    cell.rejected = true := by
  have covered := residuals_enclose
    (fromRat_encloses cell.phiI) (fromRat_encloses cell.thetaI)
    (cosine_encloses cell.phiI)
    (sine_encloses cell.phiI)
    (cosine_encloses cell.thetaI)
    (sine_encloses cell.thetaI)
  simp only [rejects] at checked
  exact rejected_of_enclosures cell covered checked

/-- Check the grid first and use exact evaluation when the sign is inconclusive. -/
@[instance_reducible] def decidableRejected (cell : AngleCell) :
    Decidable (cell.rejected = true) :=
  if checked : rejects cell = true then
    isTrue (by exact rejected_of_rounded cell checked)
  else
    FastIntervals.decidableRejectedSparse cell

/-! ## Sign-based grid replay -/

/-- Round a product outwards using two endpoints when the right interval is nonnegative. -/
def multiplyNonnegativeRight (left right : SI) : SI :=
  let lower := left.lo * (if 0 ≤ left.lo then right.lo else right.hi)
  let upper := left.hi * (if 0 ≤ left.hi then right.hi else right.lo)
  ⟨lower / M, -((-upper) / M)⟩

private theorem lowerProduct_eq (value : ℤ) (lower upper : ℤ) (ordered : lower ≤ upper) :
    value * (if 0 ≤ value then lower else upper) = min (value * lower) (value * upper) := by
  split_ifs with nonnegative
  · exact (min_eq_left (mul_le_mul_of_nonneg_left ordered nonnegative)).symm
  · exact (min_eq_right (mul_le_mul_of_nonpos_left ordered (le_of_not_ge nonnegative))).symm

private theorem upperProduct_eq (value : ℤ) (lower upper : ℤ) (ordered : lower ≤ upper) :
    value * (if 0 ≤ value then upper else lower) = max (value * lower) (value * upper) := by
  split_ifs with nonnegative
  · exact (max_eq_right (mul_le_mul_of_nonneg_left ordered nonnegative)).symm
  · exact (max_eq_left (mul_le_mul_of_nonpos_left ordered (le_of_not_ge nonnegative))).symm

private theorem multiplyNonnegativeRight_eq (left right : SI)
    (leftOrdered : left.lo ≤ left.hi) (rightOrdered : right.lo ≤ right.hi)
    (nonnegative : 0 ≤ right.lo) :
    multiplyNonnegativeRight left right = SI.mul left right := by
  have lower := mul_le_mul_of_nonneg_right leftOrdered nonnegative
  have upper := mul_le_mul_of_nonneg_right leftOrdered (nonnegative.trans rightOrdered)
  simp only [multiplyNonnegativeRight, SI.mul, imin_eq_min, imax_eq_max,
    lowerProduct_eq _ _ _ rightOrdered, upperProduct_eq _ _ _ rightOrdered,
    min_eq_left (min_le_min lower upper), max_eq_right (max_le_max lower upper)]

/-- Round the Taylor error radius for a nonnegative endpoint upwards in grid units,
without normalizing the rational error term. -/
def remainderRadius (value : ℚ) : ℤ :=
  (M * value.num ^ 11) / ((value.den ^ 11 * 39916800 : ℕ) : ℤ) + 1

private theorem remainderRadius_bound (value : ℚ) :
    value ^ 11 / 39916800 ≤ (remainderRadius value : ℚ) / M := by
  have fraction : (value.num : ℚ) / (value.den : ℚ) = value := by
    rw [← Int.cast_natCast, Rat.intCast_div_eq_divInt, Rat.num_divInt_den]
  apply (le_div_iff₀' scale_pos).2
  have floorBound := Int.lt_floor_add_one
    ((M : ℚ) * (value ^ 11 / 39916800))
  have scaledFloor : ⌊(M : ℚ) * (value ^ 11 / 39916800)⌋ =
      (M * value.num ^ 11) / ((value.den ^ 11 * 39916800 : ℕ) : ℤ) := by
    rw [← Rat.floor_intCast_div_natCast]
    push_cast
    have powerFraction : (value.num : ℚ) ^ 11 / (value.den : ℚ) ^ 11 = value ^ 11 := by
      rw [← div_pow, fraction]
    congr 1
    calc
      _ = (M : ℚ) * (((value.num : ℚ) ^ 11 / (value.den : ℚ) ^ 11) / 39916800) := by
        rw [powerFraction]
      _ = _ := by rw [div_div, ← mul_div_assoc]
  rw [scaledFloor] at floorBound
  simpa only [remainderRadius, Int.cast_add, Int.cast_one] using floorBound.le

private theorem Encloses.orderedGrid {outer : SI} {inner : IntervalRat}
    (enclosed : Encloses outer inner) : outer.lo ≤ outer.hi := by
  exact_mod_cast (div_le_div_iff_of_pos_right scale_pos).1 enclosed.ordered

private theorem Encloses.mulNonnegativeRight
    {outerLeft outerRight : SI} {innerLeft innerRight : IntervalRat}
    (left : Encloses outerLeft innerLeft) (right : Encloses outerRight innerRight)
    (nonnegative : 0 ≤ outerRight.lo) :
    Encloses (multiplyNonnegativeRight outerLeft outerRight) (innerLeft.mul innerRight) := by
  rw [multiplyNonnegativeRight_eq _ _ left.orderedGrid right.orderedGrid nonnegative]
  exact left.mul right

/-- Evaluate a Taylor polynomial by Horner iteration on a nonnegative grid interval. -/
def hornerNonnegative (coefficients : List ℚ) (input : SI) : SI :=
  coefficients.foldr (fun coefficient partialSum =>
    SI.add (fromRat (singleton coefficient)) (multiplyNonnegativeRight partialSum input))
    (fromRat (singleton 0))

private theorem hornerNonnegative_encloses (coefficients : List ℚ) {outer : SI}
    {inner : IntervalRat} (covered : Encloses outer inner) (nonnegative : 0 ≤ outer.lo) :
    Encloses (hornerNonnegative coefficients outer) (evalTaylorSeries coefficients inner) := by
  induction coefficients with
  | nil => exact fromRat_encloses _
  | cons coefficient rest ih =>
    exact (fromRat_encloses (singleton coefficient)).add
      (ih.mulNonnegativeRight covered nonnegative)

private theorem fromRat_lower_nonnegative (interval : IntervalRat) (nonnegative : 0 ≤ interval.lo) :
    0 ≤ (fromRat interval).lo := by
  change 0 ≤ gridFloor interval.lo
  rw [gridFloor_eq]
  exact Int.floor_nonneg.mpr (mul_nonneg scale_pos.le nonnegative)

private theorem multiplyNonnegativeRight_lower_nonnegative (left right : SI)
    (leftNonnegative : 0 ≤ left.lo) (rightNonnegative : 0 ≤ right.lo) :
    0 ≤ (multiplyNonnegativeRight left right).lo := by
  simp only [multiplyNonnegativeRight, ite_eq_left leftNonnegative]
  exact Int.ediv_nonneg (mul_nonneg leftNonnegative rightNonnegative) (by norm_num [M])

/-- Enclose the Taylor remainder symmetrically about zero. -/
def taylorRemainder (value : ℚ) : SI :=
  let radius := remainderRadius value
  ⟨-radius, radius⟩

private theorem taylorRemainder_encloses (interval : IntervalRat) (nonnegative : 0 ≤ interval.lo) :
    Encloses (taylorRemainder interval.hi) (sinRemainderBoundComputable interval 10) := by
  have hiNonnegative := nonnegative.trans interval.le
  have maxAbs_eq : maxAbs interval = interval.hi := by
    rw [maxAbs, abs_of_nonneg nonnegative, abs_of_nonneg hiNonnegative, max_eq_right interval.le]
  have factorial : ratFactorial 11 = 39916800 := by decide +kernel
  have upper : (sinRemainderBoundComputable interval 10).hi ≤
      (remainderRadius interval.hi : ℚ) / M := by
    change maxAbs interval ^ 11 / ratFactorial 11 ≤ _
    rw [maxAbs_eq, factorial]
    exact remainderRadius_bound _
  refine ⟨?_, upper⟩
  change ((-(remainderRadius interval.hi) : ℤ) : ℚ) / M ≤
    -(sinRemainderBoundComputable interval 10).hi
  simpa only [Int.cast_neg, neg_div] using neg_le_neg upper

/-- Enclose cosine and sine together for a positive input, using the same square and radius. -/
def positiveTrig (interval : IntervalRat) : SI × SI :=
  let input := fromRat interval
  let square := multiplyNonnegativeRight input input
  let remainder := taylorRemainder interval.hi
  (SI.add (hornerNonnegative FastIntervals.cosineEvenCoefficients square) remainder,
    SI.add (multiplyNonnegativeRight (hornerNonnegative FastIntervals.sineEvenCoefficients square)
      input) remainder)

private theorem positiveTrig_encloses (interval : IntervalRat) (positive : 0 < interval.lo) :
    Encloses (positiveTrig interval).1 (cosComputable interval 10) ∧
    Encloses (positiveTrig interval).2 (sinComputable interval 10) := by
  let input := fromRat_encloses interval
  let nonnegative := fromRat_lower_nonnegative interval positive.le
  let square := input.mulNonnegativeRight input nonnegative
  let squareNonnegative := multiplyNonnegativeRight_lower_nonnegative _ _ nonnegative nonnegative
  let remainder := taylorRemainder_encloses interval positive.le
  have cosineTaylor := hornerNonnegative_encloses FastIntervals.cosineEvenCoefficients
    square squareNonnegative
  have sineTaylor := hornerNonnegative_encloses FastIntervals.sineEvenCoefficients
    square squareNonnegative
  rw [← FastIntervals.cosineSparse_eq, ← FastIntervals.sineSparse_eq]
  simp only [FastIntervals.cosineSparse, FastIntervals.sineSparse, ite_eq_left positive,
    FastIntervals.multiplyForTaylor_eq_mul, FastIntervals.evalTaylor_eq_evalTaylorSeries]
  exact ⟨(cosineTaylor.add remainder).trans (covers_clip _),
    ((sineTaylor.mulNonnegativeRight input nonnegative).add remainder).trans (covers_clip _)⟩

/-- Select the specialized trigonometric evaluation on positive inputs. -/
def trigBounds (interval : IntervalRat) : SI × SI :=
  if 0 < interval.lo then positiveTrig interval else (cosine interval, sine interval)

private theorem trigBounds_encloses (interval : IntervalRat) :
    Encloses (trigBounds interval).1 (cosComputable interval 10) ∧
    Encloses (trigBounds interval).2 (sinComputable interval 10) := by
  unfold trigBounds
  split_ifs with positive
  · exact positiveTrig_encloses interval positive
  · exact ⟨cosine_encloses interval, sine_encloses interval⟩

/-- Use two endpoint products whenever one interval is nonnegative. -/
def multiplyGrid (left right : SI) : SI :=
  if 0 ≤ right.lo then multiplyNonnegativeRight left right
  else if 0 ≤ left.lo then multiplyNonnegativeRight right left
  else SI.mul left right

private theorem gridMul_comm (left right : SI) : SI.mul left right = SI.mul right left := by
  simp only [SI.mul, imin_eq_min, imax_eq_max]
  congr 2 <;> ac_rfl

private theorem Encloses.mulViaGrid
    {outerLeft outerRight : SI} {innerLeft innerRight : IntervalRat}
    (left : Encloses outerLeft innerLeft) (right : Encloses outerRight innerRight) :
    Encloses (multiplyGrid outerLeft outerRight) (innerLeft.mul innerRight) := by
  unfold multiplyGrid
  split_ifs with rightNonnegative leftNonnegative
  · exact left.mulNonnegativeRight right rightNonnegative
  · rw [multiplyNonnegativeRight_eq _ _ right.orderedGrid left.orderedGrid leftNonnegative,
      gridMul_comm]
    exact left.mul right
  · exact left.mul right

/-- Test for a strict residual sign using the specialized grid operations. -/
def rejectsFast (cell : AngleCell) : Bool :=
  let phi := cell.phiI
  let theta := cell.thetaI
  let phiTrig := trigBounds phi
  let thetaTrig := trigBounds theta
  let bounds := residualsWithProduct multiplyGrid (fromRat phi) (fromRat theta)
    phiTrig.1 phiTrig.2 thetaTrig.1 thetaTrig.2
  excludesZero bounds.1 || excludesZero bounds.2

private theorem rejected_of_fast (cell : AngleCell) (checked : rejectsFast cell = true) :
    cell.rejected = true := by
  have phi := trigBounds_encloses cell.phiI
  have theta := trigBounds_encloses cell.thetaI
  have covered := residualsWithProduct_encloses multiplyGrid Encloses.mulViaGrid
    (fromRat_encloses cell.phiI) (fromRat_encloses cell.thetaI) phi.1 phi.2 theta.1 theta.2
  exact rejected_of_enclosures cell covered checked

/-- Decide rejection with the specialized grid evaluator, falling back to exact arithmetic. -/
@[instance_reducible] def decidableRejectedFast (cell : AngleCell) :
    Decidable (cell.rejected = true) :=
  if checked : rejectsFast cell = true then
    isTrue (by exact rejected_of_fast cell checked)
  else
    FastIntervals.decidableRejectedSparse cell

/-! ## Binary-grid replay

The binary grid uses smaller integers for a first pass. The enclosure proofs
use the same depth-ten Taylor polynomials and residual formulas as the finer
grid. If rounding makes the sign inconclusive, replay continues on the finer
grid.
-/

namespace BinaryGrid

private theorem denominator_pos : (0 : ℚ) < (denominator : ℚ) := by
  norm_num [denominator]

/-- Round a rational down to an integer number of binary grid units. -/
def floor (value : ℚ) : ℤ :=
  (denominator * value.num) / (value.den : ℤ)

/-- Enclose a rational interval by rounding its endpoints outwards. -/
def ofRat (interval : IntervalRat) : SI :=
  ⟨floor interval.lo, floor interval.hi + 1⟩

private def Encloses (outer : SI) (inner : IntervalRat) : Prop :=
  (outer.lo : ℚ) / denominator ≤ inner.lo ∧ inner.hi ≤ (outer.hi : ℚ) / denominator

private theorem ofRat_encloses (interval : IntervalRat) :
    Encloses (ofRat interval) interval := by
  constructor
  · change (floor interval.lo : ℚ) / denominator ≤ interval.lo
    rw [floor, floor_scaled_fraction]
    exact (div_le_iff₀' denominator_pos).2 (Int.floor_le _)
  · change interval.hi ≤ ((floor interval.hi + 1 : ℤ) : ℚ) / denominator
    apply (le_div_iff₀' denominator_pos).2
    rw [floor, floor_scaled_fraction, Int.cast_add, Int.cast_one]
    exact (Int.lt_floor_add_one _).le

private theorem Encloses.add {a b : SI} {x y : IntervalRat}
    (left : Encloses a x) (right : Encloses b y) :
    Encloses (SI.add a b) (x.add y) := by
  constructor
  · change ((a.lo + b.lo : ℤ) : ℚ) / denominator ≤ x.lo + y.lo
    simpa only [Int.cast_add, add_div] using add_le_add left.1 right.1
  · change x.hi + y.hi ≤ ((a.hi + b.hi : ℤ) : ℚ) / denominator
    simpa only [Int.cast_add, add_div] using add_le_add left.2 right.2

private theorem Encloses.neg {a : SI} {x : IntervalRat} (h : Encloses a x) :
    Encloses (SI.neg a) x.neg := by
  constructor
  · change ((-a.hi : ℤ) : ℚ) / denominator ≤ -x.hi
    simpa only [Int.cast_neg, neg_div] using neg_le_neg h.2
  · change -x.lo ≤ ((-a.lo : ℤ) : ℚ) / denominator
    simpa only [Int.cast_neg, neg_div] using neg_le_neg h.1

private theorem Encloses.trans {outer : SI} {middle inner : IntervalRat}
    (first : Encloses outer middle) (second : Covers middle inner) :
    Encloses outer inner :=
  ⟨first.1.trans second.lower, second.upper.trans first.2⟩

/-- Enclose a product using all four pairs of endpoints. -/
def mulFull (left right : SI) : SI :=
  let ll := left.lo * right.lo
  let lh := left.lo * right.hi
  let hl := left.hi * right.lo
  let hh := left.hi * right.hi
  ⟨SI.imin (SI.imin ll lh) (SI.imin hl hh) / denominator,
    -((-SI.imax (SI.imax ll lh) (SI.imax hl hh)) / denominator)⟩

private theorem round_product_down (product : ℤ) :
    ((product / denominator : ℤ) : ℚ) / denominator ≤
      (product : ℚ) / (denominator : ℚ) ^ 2 := by
  rw [pow_two, ← div_div]
  apply div_le_div_of_nonneg_right _ denominator_pos.le
  apply (le_div_iff₀ denominator_pos).2
  exact_mod_cast Int.ediv_mul_le product (by norm_num [denominator])

private theorem round_product_up (product : ℤ) :
    (product : ℚ) / (denominator : ℚ) ^ 2 ≤
      ((-((-product) / denominator) : ℤ) : ℚ) / denominator := by
  rw [Int.cast_neg, neg_div, ← neg_le_neg_iff]
  simp only [neg_neg, ← neg_div, ← Int.cast_neg]
  exact round_product_down (-product)

private def decode (outer : SI) (h : (outer.lo : ℚ) / denominator ≤
    (outer.hi : ℚ) / denominator) : IntervalRat :=
  ⟨(outer.lo : ℚ) / denominator, (outer.hi : ℚ) / denominator, h⟩

private theorem Encloses.mulFull {a b : SI} {x y : IntervalRat}
    (left : Encloses a x) (right : Encloses b y) :
    Encloses (mulFull a b) (x.mul y) := by
  let leftInterval := decode a (left.1.trans (x.le.trans left.2))
  let rightInterval := decode b (right.1.trans (y.le.trans right.2))
  have leftCovered : Covers leftInterval x := ⟨left.1, left.2⟩
  have rightCovered : Covers rightInterval y := ⟨right.1, right.2⟩
  have multiplied := leftCovered.mul rightCovered
  constructor
  · apply le_trans _ multiplied.lower
    rw [show (leftInterval.mul rightInterval).lo = IntervalRat.min4
        (leftInterval.lo * rightInterval.lo) (leftInterval.lo * rightInterval.hi)
        (leftInterval.hi * rightInterval.lo) (leftInterval.hi * rightInterval.hi) from rfl]
    simp only [BinaryGrid.mulFull, imin_eq_min, leftInterval, rightInterval,
      decode, IntervalRat.min4, div_mul_div_comm, ← pow_two, ← Int.cast_mul,
      min_div_div_right (sq_nonneg (denominator : ℚ)), ← Int.cast_min]
    exact round_product_down _
  · apply le_trans multiplied.upper
    rw [show (leftInterval.mul rightInterval).hi = IntervalRat.max4
        (leftInterval.lo * rightInterval.lo) (leftInterval.lo * rightInterval.hi)
        (leftInterval.hi * rightInterval.lo) (leftInterval.hi * rightInterval.hi) from rfl]
    simp only [BinaryGrid.mulFull, imax_eq_max, leftInterval, rightInterval,
      decode, IntervalRat.max4, div_mul_div_comm, ← pow_two, ← Int.cast_mul,
      max_div_div_right (sq_nonneg (denominator : ℚ)), ← Int.cast_max]
    exact round_product_up _

/-- Enclose a product with a nonnegative right operand using two endpoint products. -/
def mulNonnegativeRight (left right : SI) : SI :=
  let lower := left.lo * (if 0 ≤ left.lo then right.lo else right.hi)
  let upper := left.hi * (if 0 ≤ left.hi then right.hi else right.lo)
  ⟨lower / denominator, -((-upper) / denominator)⟩

private theorem mulNonnegativeRight_eq (left right : SI)
    (leftOrdered : left.lo ≤ left.hi) (rightOrdered : right.lo ≤ right.hi)
    (nonnegative : 0 ≤ right.lo) :
    mulNonnegativeRight left right = mulFull left right := by
  have lower := mul_le_mul_of_nonneg_right leftOrdered nonnegative
  have upper := mul_le_mul_of_nonneg_right leftOrdered (nonnegative.trans rightOrdered)
  simp only [mulNonnegativeRight, mulFull, imin_eq_min, imax_eq_max,
    lowerProduct_eq _ _ _ rightOrdered, upperProduct_eq _ _ _ rightOrdered,
    min_eq_left (min_le_min lower upper), max_eq_right (max_le_max lower upper)]

private theorem Encloses.ordered {a : SI} {x : IntervalRat}
    (enclosed : Encloses a x) : a.lo ≤ a.hi := by
  exact_mod_cast (div_le_div_iff_of_pos_right denominator_pos).1
    (enclosed.1.trans (x.le.trans enclosed.2))

/-- Enclose a product, using the two-product formula when either operand is nonnegative. -/
def mul (left right : SI) : SI :=
  if 0 ≤ right.lo then mulNonnegativeRight left right
  else if 0 ≤ left.lo then mulNonnegativeRight right left
  else mulFull left right

private theorem mulFull_comm (left right : SI) :
    mulFull left right = mulFull right left := by
  simp only [mulFull, imin_eq_min, imax_eq_max]
  congr 2 <;> ac_rfl

private theorem Encloses.mul {a b : SI} {x y : IntervalRat}
    (left : Encloses a x) (right : Encloses b y) :
    Encloses (mul a b) (x.mul y) := by
  unfold BinaryGrid.mul
  split_ifs with rightNonnegative leftNonnegative
  · rw [mulNonnegativeRight_eq _ _ left.ordered right.ordered rightNonnegative]
    exact left.mulFull right
  · rw [mulNonnegativeRight_eq _ _ right.ordered left.ordered leftNonnegative,
      mulFull_comm]
    exact left.mulFull right
  · exact left.mulFull right

/-- Scale by a nonnegative rational, rounding both endpoints outwards. -/
def scaleNonnegative (value : ℚ) (interval : SI) : SI :=
  SI.divn ⟨value.num * interval.lo, value.num * interval.hi⟩ (value.den : ℤ)

private theorem Encloses.scaleNonnegative {value : ℚ} {outer : SI} {inner : IntervalRat}
    (nonnegative : 0 ≤ value) (covered : Encloses outer inner) :
    Encloses (scaleNonnegative value outer) ((singleton value).mul inner) := by
  have fraction : (value.num : ℚ) / (value.den : ℚ) = value := by
    rw [← Int.cast_natCast, Rat.intCast_div_eq_divInt, Rat.num_divInt_den]
  have floor_bound (endpoint : ℤ) :
      ((value.num * endpoint / (value.den : ℤ) : ℤ) : ℚ) ≤ value * (endpoint : ℚ) := by
    rw [← Rat.floor_intCast_div_natCast, Int.cast_mul, mul_div_right_comm, fraction]
    exact Int.floor_le _
  have ceil_bound (endpoint : ℤ) :
      value * (endpoint : ℚ) ≤ ((-((-(value.num * endpoint)) / (value.den : ℤ)) : ℤ) : ℚ) := by
    simpa only [Int.cast_neg, Int.mul_neg, mul_neg, neg_neg] using
      neg_le_neg (floor_bound (-endpoint))
  have ordered := mul_le_mul_of_nonneg_left inner.le nonnegative
  constructor
  · rw [show ((IntervalRat.singleton value).mul inner).lo = IntervalRat.min4
        (value * inner.lo) (value * inner.hi) (value * inner.lo) (value * inner.hi) from rfl]
    simp only [BinaryGrid.scaleNonnegative, SI.divn, IntervalRat.min4, min_eq_left ordered,
      min_self]
    exact (div_le_div_of_nonneg_right (floor_bound _) denominator_pos.le).trans
      (by rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left covered.1 nonnegative)
  · rw [show ((IntervalRat.singleton value).mul inner).hi = IntervalRat.max4
        (value * inner.lo) (value * inner.hi) (value * inner.lo) (value * inner.hi) from rfl]
    simp only [BinaryGrid.scaleNonnegative, SI.divn, IntervalRat.max4, max_eq_right ordered,
      max_self]
    refine le_trans (mul_le_mul_of_nonneg_left covered.2 nonnegative) ?_
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (ceil_bound _) denominator_pos.le

/-- Enclose a rational point on the binary grid. -/
def point (value : ℚ) : SI := ofRat (singleton value)

private theorem point_encloses (value : ℚ) :
    Encloses (point value) (singleton value) :=
  ofRat_encloses _

/-- Evaluate an interval polynomial by Horner iteration in ascending coefficient order. -/
def horner (coefficients : List SI) (input : SI) : SI :=
  coefficients.foldr (fun coefficient value => SI.add coefficient (mul value input))
    (point 0)

private theorem horner_encloses (coefficients : List ℚ) {outer : SI}
    {inner : IntervalRat} (covered : Encloses outer inner) :
    Encloses (horner (coefficients.map point) outer)
      (evalTaylorSeries coefficients inner) := by
  induction coefficients with
  | nil => exact point_encloses _
  | cons coefficient rest ih =>
    exact (point_encloses coefficient).add (ih.mul covered)

/-- Outward-rounded even cosine coefficients, in ascending degree. -/
def cosineCoefficients : List SI :=
  [⟨1073741824, 1073741825⟩, ⟨-536870912, -536870911⟩, ⟨44739242, 44739243⟩,
    ⟨-1491309, -1491308⟩, ⟨26630, 26631⟩, ⟨-296, -295⟩]

/-- Outward-rounded coefficients of the sine polynomial after factoring out the input. -/
def sineCoefficients : List SI :=
  [⟨1073741824, 1073741825⟩, ⟨-178956971, -178956970⟩, ⟨8947848, 8947849⟩,
    ⟨-213045, -213044⟩, ⟨2958, 2959⟩]

private theorem cosineCoefficients_eq : cosineCoefficients =
    FastIntervals.cosineEvenCoefficients.map point := by
  decide +kernel

private theorem sineCoefficients_eq : sineCoefficients =
    FastIntervals.sineEvenCoefficients.map point := by
  decide +kernel

/-- Divisor for converting the eleventh power of a grid endpoint to a grid error radius. -/
def remainderDenominator : ℤ := denominator ^ 10 * 39916800

/-- Bound the Taylor remainder symmetrically using the upper grid endpoint. -/
def remainder (upper : ℤ) : SI :=
  let radius := upper ^ 11 / remainderDenominator + 1
  ⟨-radius, radius⟩

private theorem remainder_bound (upper : ℤ) :
    ((upper : ℚ) / denominator) ^ 11 / 39916800 ≤
      ((remainder upper).hi : ℚ) / denominator := by
  have positive : 0 < remainderDenominator := by
    norm_num [remainderDenominator, denominator]
  have divided : (upper : ℚ) ^ 11 / (remainderDenominator : ℚ) ≤
      ((remainder upper).hi : ℚ) := by
    apply (div_le_iff₀ (by exact_mod_cast positive)).2
    simp only [remainder]
    exact_mod_cast (Int.lt_ediv_add_one_mul_self (upper ^ (11 : ℕ)) positive).le
  calc
    _ = ((upper : ℚ) ^ 11 / (remainderDenominator : ℚ)) / denominator := by
      rw [div_pow, div_div, div_div]
      simp only [remainderDenominator, Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
      rw [show (denominator : ℚ) ^ 11 = (denominator : ℚ) ^ 10 * denominator from pow_succ _ _]
      rw [mul_right_comm ((denominator : ℚ) ^ 10) (denominator : ℚ) 39916800]
    _ ≤ _ := div_le_div_of_nonneg_right divided denominator_pos.le

private theorem remainder_encloses {input : SI} {interval : IntervalRat}
    (enclosed : Encloses input interval) (nonnegative : 0 ≤ interval.lo) :
    Encloses (remainder input.hi) (sinRemainderBoundComputable interval 10) := by
  have upperNonnegative := nonnegative.trans interval.le
  have maxAbs_eq : maxAbs interval = interval.hi := by
    rw [maxAbs, abs_of_nonneg nonnegative, abs_of_nonneg upperNonnegative,
      max_eq_right interval.le]
  have factorial : ratFactorial 11 = 39916800 := by decide +kernel
  have upper : (sinRemainderBoundComputable interval 10).hi ≤
      ((remainder input.hi).hi : ℚ) / denominator := by
    change maxAbs interval ^ 11 / ratFactorial 11 ≤ _
    rw [maxAbs_eq, factorial]
    exact (div_le_div_of_nonneg_right (pow_le_pow_left₀ upperNonnegative enclosed.2 11)
      (by norm_num)).trans (remainder_bound _)
  refine ⟨?_, upper⟩
  change ((-(remainder input.hi).hi : ℤ) : ℚ) / denominator ≤
    -(sinRemainderBoundComputable interval 10).hi
  simpa only [Int.cast_neg, neg_div] using neg_le_neg upper

/-- Enclose the depth-ten cosine and sine approximations on a positive interval. -/
def trig (input : SI) : SI × SI :=
  let square := mul input input
  let remainder := remainder input.hi
  (SI.add (horner cosineCoefficients square) remainder,
    SI.add (mul (horner sineCoefficients square) input) remainder)

private theorem trig_encloses {input : SI} {interval : IntervalRat}
    (enclosed : Encloses input interval) (positive : 0 < interval.lo) :
    Encloses (trig input).1 (cosComputable interval 10) ∧
    Encloses (trig input).2 (sinComputable interval 10) := by
  let square := enclosed.mul enclosed
  let remainder := remainder_encloses enclosed positive.le
  have cosineTaylor := horner_encloses FastIntervals.cosineEvenCoefficients square
  have sineTaylor := horner_encloses FastIntervals.sineEvenCoefficients square
  rw [← FastIntervals.cosineSparse_eq, ← FastIntervals.sineSparse_eq]
  simp only [FastIntervals.cosineSparse, FastIntervals.sineSparse, ite_eq_left positive,
    FastIntervals.multiplyForTaylor_eq_mul, FastIntervals.evalTaylor_eq_evalTaylorSeries,
    trig, cosineCoefficients_eq, sineCoefficients_eq]
  exact ⟨(cosineTaylor.add remainder).trans (covers_clip _),
    ((sineTaylor.mul enclosed).add remainder).trans (covers_clip _)⟩

private theorem Encloses.excludesZero {outer : SI} {inner : IntervalRat}
    (enclosed : Encloses outer inner) (excluded : excludesZero outer = true) :
    intervalExcludesZero inner = true := by
  simp only [FixedPointResiduals.excludesZero, intervalExcludesZero,
    decide_eq_true_eq] at excluded ⊢
  rcases excluded with negative | positive
  · exact Or.inl (enclosed.2.trans_lt (div_neg_of_neg_of_pos (by exact_mod_cast negative)
      denominator_pos))
  · exact Or.inr ((div_pos (by exact_mod_cast positive) denominator_pos).trans_le enclosed.1)

/-- Check both residuals on the coarse grid when both angles are positive. -/
def rejects (cell : AngleCell) : Bool :=
  let phi := ofRat cell.phiI
  let theta := ofRat cell.thetaI
  if 0 < phi.lo ∧ 0 < theta.lo then
    let phiTrig := trig phi
    let thetaTrig := trig theta
    let bounds := residualsFromGrid point (ofRat kernelPiInterval) scaleNonnegative
      mul phi theta
      phiTrig.1 phiTrig.2 thetaTrig.1 thetaTrig.2
    excludesZero bounds.1 || excludesZero bounds.2
  else false

private theorem rejected_of_check (cell : AngleCell) (checked : rejects cell = true) :
    cell.rejected = true := by
  simp only [rejects] at checked
  split at checked
  next positive =>
    let phi := ofRat_encloses cell.phiI
    let theta := ofRat_encloses cell.thetaI
    have positiveAngle {outer : SI} {inner : IntervalRat} (covered : Encloses outer inner)
        (positiveGrid : 0 < outer.lo) : 0 < inner.lo :=
      (div_pos (by exact_mod_cast positiveGrid) denominator_pos).trans_le covered.1
    have phiTrig := trig_encloses phi (positiveAngle phi positive.1)
    have thetaTrig := trig_encloses theta (positiveAngle theta positive.2)
    have covered := residualsFromGrid_encloses point (ofRat kernelPiInterval)
      scaleNonnegative mul point_encloses (ofRat_encloses _) Encloses.scaleNonnegative
      Encloses.add Encloses.neg
      Encloses.mul phi theta phiTrig.1 phiTrig.2 thetaTrig.1 thetaTrig.2
    have original : FastIntervals.rejectWith IntervalRat.mul cell
        (cosComputable cell.phiI 10) (sinComputable cell.phiI 10)
        (cosComputable cell.thetaI 10) (sinComputable cell.thetaI 10) =
        cell.rejected := rfl
    rw [← original]
    simp only [Bool.or_eq_true] at checked
    simp only [FastIntervals.rejectWith, Bool.or_eq_true]
    exact checked.imp covered.1.excludesZero covered.2.excludesZero
  next => cases checked

/-- Decide rejection on a binary grid first, using the finer evaluator when the sign is
inconclusive. -/
@[instance_reducible] def decidableRejected (cell : AngleCell) :
    Decidable (cell.rejected = true) :=
  if checked : rejects cell = true then
    isTrue (by exact rejected_of_check cell checked)
  else decidableRejectedFast cell

/-! ## Binary grid arithmetic for kernel replay -/

namespace ShiftedGrid

private theorem nonnegative_spec (value : Int) : nonnegative value = true ↔ 0 ≤ value := by
  cases value <;> simp [nonnegative]

private theorem positive_spec (value : Int) : positive value = true ↔ 0 < value := by
  cases value <;> simp [positive, Nat.pos_iff_ne_zero]

-- Comparing the magnitudes directly avoids constructing an integer difference in the kernel.
private theorem endpointLE_spec (a b : Int) : endpointLE a b = true ↔ a ≤ b := by
  cases a <;> cases b <;> simp [endpointLE] <;> omega

private theorem lowerEndpoint_eq (a b : ℤ) : lowerEndpoint a b = SI.imin a b := by
  simp only [lowerEndpoint, SI.imin, Bool.cond_eq_ite, endpointLE_spec]

private theorem upperEndpoint_eq (a b : ℤ) : upperEndpoint a b = SI.imax a b := by
  simp only [upperEndpoint, SI.imax, Bool.cond_eq_ite, endpointLE_spec]

private theorem shift_eq (value : ℤ) : value >>> (30 : Nat) = value / denominator := by
  rw [Int.shiftRight_eq_div_pow]
  rfl

private theorem mulRight_eq (left right : SI) :
    mulRight left right = mulNonnegativeRight left right := by
  simp only [mulRight, round, shift_eq, mulNonnegativeRight, Bool.cond_eq_ite, nonnegative_spec]

private theorem mulRight_lower_nonnegative {left right : SI}
    (leftNonneg : 0 ≤ left.lo) (rightNonneg : 0 ≤ right.lo) : 0 ≤ (mulRight left right).lo := by
  rw [mulRight_eq]
  change 0 ≤ left.lo * (if 0 ≤ left.lo then right.lo else right.hi) / denominator
  rw [ite_eq_left leftNonneg]
  exact Int.ediv_nonneg (mul_nonneg leftNonneg rightNonneg) (by decide)

private theorem mul_eq (left right : SI) : mul left right = BinaryGrid.mul left right := by
  simp only [mul, BinaryGrid.mul, Bool.cond_eq_ite, nonnegative_spec, mulRight_eq,
    round, lowerEndpoint_eq, upperEndpoint_eq, shift_eq, mulFull]

/-- Evaluate a polynomial using the two-product rule for a nonnegative input. -/
def horner (coefficients : List SI) (input : SI) : SI :=
  coefficients.foldr (fun coefficient value => SI.add coefficient (mulRight value input))
    (point 0)

private theorem mulRight_eq_mul (left right : SI) (nonnegative : 0 ≤ right.lo) :
    mulRight left right = BinaryGrid.mul left right := by
  rw [mulRight_eq, BinaryGrid.mul, ite_eq_left nonnegative]

private theorem horner_eq (coefficients : List SI) (input : SI) (nonnegative : 0 ≤ input.lo) :
    horner coefficients input = BinaryGrid.horner coefficients input := by
  induction coefficients with
  | nil => rfl
  | cons coefficient tail ih =>
    change SI.add coefficient (mulRight (horner tail input) input) =
      SI.add coefficient (BinaryGrid.mul (BinaryGrid.horner tail input) input)
    rw [ih, mulRight_eq_mul _ _ nonnegative]

/-- The upper endpoint of the Taylor error enclosure.
For nonnegative upper endpoints through `796018440` (about 0.74135 radians),
the scaled eleventh-power term rounds down to zero. -/
def radius (upper : ℤ) : ℤ :=
  bif endpointLE upper 796018440 then 1 else (remainder upper).hi

private theorem radius_eq (upper : ℤ) (nonnegative : 0 ≤ upper) :
    radius upper = (remainder upper).hi := by
  simp only [radius, Bool.cond_eq_ite, endpointLE_spec]
  split
  next bounded =>
    have positive : 0 < remainderDenominator := by decide
    have upperBound : upper ^ 11 / remainderDenominator ≤ 0 :=
      (Int.ediv_le_ediv positive (pow_le_pow_left₀ nonnegative bounded 11)).trans
        (by decide +kernel)
    have lowerBound : 0 ≤ upper ^ 11 / remainderDenominator :=
      Int.ediv_nonneg (pow_nonneg nonnegative _) positive.le
    change 1 = upper ^ 11 / remainderDenominator + 1
    rw [le_antisymm upperBound lowerBound, zero_add]
  next => rfl

/-- Replay the binary-grid Taylor enclosure for an ordered nonnegative argument. -/
def trig (input : SI) : SI × SI :=
  let square := mulRight input input
  let radius := radius input.hi
  let error : SI := ⟨-radius, radius⟩
  (SI.add (horner cosineCoefficients square) error,
    SI.add (mulRight (horner sineCoefficients square) input) error)

private theorem trig_eq (input : SI) (nonnegative : 0 ≤ input.lo)
    (ordered : input.lo ≤ input.hi) : trig input = BinaryGrid.trig input := by
  have squareNonnegative := mulRight_lower_nonnegative nonnegative nonnegative
  unfold trig BinaryGrid.trig
  dsimp only
  rw [horner_eq _ _ squareNonnegative, horner_eq _ _ squareNonnegative,
    mulRight_eq_mul _ _ nonnegative, mulRight_eq_mul _ _ nonnegative,
    radius_eq _ (nonnegative.trans ordered)]
  rfl

/-- Scale the interval on the binary grid, using shifts for the two dyadic fractions
in the residual formulas. -/
def scale (value : ℚ) (interval : SI) : SI :=
  let lo := value.num * interval.lo
  let hi := value.num * interval.hi
  match value.den with
  | 1 => ⟨lo, hi⟩
  | 2 => ⟨lo >>> (1 : Nat), -((-hi) >>> (1 : Nat))⟩
  | 4 => ⟨lo >>> (2 : Nat), -((-hi) >>> (2 : Nat))⟩
  | _ => scaleNonnegative value interval

private theorem scale_eq (value : ℚ) (interval : SI) :
    scale value interval = scaleNonnegative value interval := by
  unfold scale
  dsimp only
  split
  next eq =>
    simp [scaleNonnegative, SI.divn, eq]
  next eq =>
    simp [Int.shiftRight_eq_div_pow, scaleNonnegative, SI.divn, eq]
  next eq =>
    simp [Int.shiftRight_eq_div_pow, scaleNonnegative, SI.divn, eq]
  next => rfl

private theorem separated_eq (interval : SI) : separated interval = excludesZero interval := by
  apply Bool.eq_iff_iff.mpr
  simp only [separated, excludesZero, Bool.or_eq_true, Bool.not_eq_true',
    ← Bool.not_eq_true, nonnegative_spec, not_le, positive_spec, decide_eq_true_eq]

/-- Compute the binary-grid rejection check using the specialized operations. -/
def rejects (cell : AngleCell) : Bool :=
  let phi := ofRat cell.phiI
  let theta := ofRat cell.thetaI
  bif positive phi.lo && positive theta.lo then
    let phiTrig := trig phi
    let thetaTrig := trig theta
    let bounds := residualsFromGrid point (ofRat kernelPiInterval) scale
      mul phi theta phiTrig.1 phiTrig.2 thetaTrig.1 thetaTrig.2
    separated bounds.1 || separated bounds.2
  else false

private theorem rejects_eq (cell : AngleCell) : rejects cell = BinaryGrid.rejects cell := by
  unfold rejects BinaryGrid.rejects
  simp only [Bool.cond_eq_ite, Bool.and_eq_true, positive_spec]
  split
  next positive =>
    have mulFunction : mul = BinaryGrid.mul := funext fun a => funext (mul_eq a)
    have scaleFunction : scale = scaleNonnegative := funext fun a => funext (scale_eq a)
    simp only [trig_eq _ positive.1.le (ofRat_encloses _).ordered,
      trig_eq _ positive.2.le (ofRat_encloses _).ordered, scaleFunction, mulFunction,
      separated_eq]
  next => rfl

/-- Decide closed rejections with the exact binary-grid check and its existing finer fallback. -/
@[instance_reducible] def decidableRejected (cell : AngleCell) :
    Decidable (cell.rejected = true) :=
  if checked : rejects cell = true then
    isTrue (by exact BinaryGrid.rejected_of_check cell (rejects_eq cell ▸ checked))
  else decidableRejectedFast cell

end ShiftedGrid


namespace ShortTaylor

/-!
For angles in `[0, 1]`, the squared argument also lies in `[0, 1]`. Evaluate the
last three cosine coefficients and the last two sine coefficients on that whole
interval once. The resulting bounds serve as the initial accumulators for the
three Horner steps that still depend on the cell. The outward rounding of the
Taylor remainder at one radian is also a valid bound for every smaller angle.
-/

private theorem covers_add {outerLeft outerRight innerLeft innerRight : IntervalRat}
    (left : Covers outerLeft innerLeft) (right : Covers outerRight innerRight) :
    Covers (outerLeft.add outerRight) (innerLeft.add innerRight) :=
  ⟨add_le_add left.lower right.lower, add_le_add left.upper right.upper⟩

private theorem covers_taylor (coefficients : List ℚ) {outer inner : IntervalRat}
    (covered : Covers outer inner) :
    Covers (evalTaylorSeries coefficients outer) (evalTaylorSeries coefficients inner) := by
  induction coefficients with
  | nil => exact Covers.refl _
  | cons coefficient rest ih =>
    exact covers_add (Covers.refl _) (ih.mul covered)

private def unitInterval : IntervalRat := ⟨0, 1, by decide⟩

private theorem unitInterval_covers_square {input : IntervalRat} (nonnegative : 0 ≤ input.lo)
    (atMostOne : input.hi ≤ 1) : Covers unitInterval (input.mul input) := by
  have upperNonnegative := nonnegative.trans input.le
  have lowerAtMostOne := input.le.trans atMostOne
  have product_le_one {a b : ℚ} (ha : a ≤ 1) (hb : b ≤ 1) (hb0 : 0 ≤ b) :
      a * b ≤ 1 := (mul_le_mul_of_nonneg_right ha hb0).trans (by simpa only [one_mul] using hb)
  constructor
  · change 0 ≤ IntervalRat.min4 (input.lo * input.lo) (input.lo * input.hi)
      (input.hi * input.lo) (input.hi * input.hi)
    simp only [IntervalRat.min4, le_min_iff]
    exact ⟨⟨mul_nonneg nonnegative nonnegative, mul_nonneg nonnegative upperNonnegative⟩,
      ⟨mul_nonneg upperNonnegative nonnegative, mul_nonneg upperNonnegative upperNonnegative⟩⟩
  · change IntervalRat.max4 (input.lo * input.lo) (input.lo * input.hi)
      (input.hi * input.lo) (input.hi * input.hi) ≤ 1
    simp only [IntervalRat.max4, max_le_iff]
    exact ⟨⟨product_le_one lowerAtMostOne lowerAtMostOne nonnegative,
      product_le_one lowerAtMostOne atMostOne upperNonnegative⟩,
      ⟨product_le_one atMostOne lowerAtMostOne nonnegative,
      product_le_one atMostOne atMostOne upperNonnegative⟩⟩

/-- Horner iteration starting from an enclosure of the higher-degree terms. -/
def horner (leading : List SI) (tailBounds square : SI) : SI :=
  leading.foldr (fun coefficient accumulator =>
    SI.add coefficient (ShiftedGrid.mulRight accumulator square))
    tailBounds

private theorem horner_encloses (leading tail : List ℚ) {square tailBounds : SI}
    {inner : IntervalRat} (squareEnclosed : Encloses square inner)
    (nonnegative : 0 ≤ square.lo)
    (tailEnclosed : Encloses tailBounds (evalTaylorSeries tail inner)) :
    Encloses (horner (leading.map point) tailBounds square)
      (evalTaylorSeries (leading ++ tail) inner) := by
  induction leading with
  | nil => exact tailEnclosed
  | cons coefficient rest ih =>
    change Encloses (SI.add (point coefficient) (ShiftedGrid.mulRight _ _)) _
    rw [ShiftedGrid.mulRight_eq_mul _ _ nonnegative]
    exact (point_encloses coefficient).add (ih.mul squareEnclosed)

private theorem mulNonpositive_eq (left right : SI) (lo : left.lo < 0) (hi : left.hi < 0) :
    mulNonpositive left right = ShiftedGrid.mulRight left right := by
  simp only [mulNonpositive, ShiftedGrid.mulRight, Bool.cond_eq_ite, ShiftedGrid.nonnegative_spec,
    ite_eq_right (not_le.mpr lo), ite_eq_right (not_le.mpr hi)]

private theorem mulNonnegative_eq (left right : SI) (lo : 0 ≤ left.lo) (hi : 0 ≤ left.hi) :
    mulNonnegative left right = ShiftedGrid.mulRight left right := by
  simp only [mulNonnegative, ShiftedGrid.mulRight, Bool.cond_eq_ite, ShiftedGrid.nonnegative_spec,
    ite_eq_left lo, ite_eq_left hi]

private theorem lower_round (bound lo hi : ℤ) (h : bound * denominator ≤ lo) :
    bound ≤ (ShiftedGrid.round lo hi).lo := by
  change bound ≤ lo >>> (30 : Nat)
  rw [ShiftedGrid.shift_eq]
  have positive : 0 < denominator := by decide
  simpa only [Int.mul_ediv_cancel _ positive.ne'] using Int.ediv_le_ediv positive h

private theorem upper_round (bound lo hi : ℤ) (h : hi ≤ bound * denominator) :
    (ShiftedGrid.round lo hi).hi ≤ bound := by
  change -((-hi) >>> (30 : Nat)) ≤ bound
  rw [ShiftedGrid.shift_eq, neg_le]
  have positive : 0 < denominator := by decide
  simpa only [← neg_mul, Int.mul_ediv_cancel _ positive.ne'] using
    Int.ediv_le_ediv positive (neg_le_neg h)

private theorem hornerThree_eq (constantTerm linear quadratic tailBounds square : SI)
    (squareNonnegative : 0 ≤ square.lo) (squareOrdered : square.lo ≤ square.hi)
    (squareAtMostOne : square.hi ≤ denominator)
    (tailLo : tailBounds.lo < 0) (tailHi : tailBounds.hi < 0)
    (positiveLo : 0 ≤ quadratic.lo + tailBounds.lo)
    (positiveHi : 0 ≤ quadratic.hi + tailBounds.hi)
    (quadraticOrdered : quadratic.lo ≤ quadratic.hi) (quadraticHi : 0 ≤ quadratic.hi)
    (negativeLo : linear.lo + quadratic.hi < 0)
    (negativeHi : linear.hi + quadratic.hi < 0) :
    hornerThree constantTerm linear quadratic tailBounds square =
      horner [constantTerm, linear, quadratic] tailBounds square := by
  let high := SI.add quadratic (mulNonpositive tailBounds square)
  let middle := SI.add linear (mulNonnegative high square)
  have highLo : 0 ≤ high.lo := positiveLo.trans (add_le_add_right (lower_round _ _ _
    (mul_le_mul_of_nonpos_left squareAtMostOne tailLo.le)) _)
  have highHi : 0 ≤ high.hi := by
    apply positiveHi.trans
    apply add_le_add_right
    change tailBounds.hi ≤ -((- (tailBounds.hi * square.lo)) >>> (30 : Nat))
    rw [ShiftedGrid.shift_eq, le_neg]
    have positive : 0 < denominator := by decide
    have product : -(tailBounds.hi * square.lo) ≤ (-tailBounds.hi) * denominator := by
      rw [neg_mul]
      exact neg_le_neg (mul_le_mul_of_nonpos_left (squareOrdered.trans squareAtMostOne) tailHi.le)
    have h := Int.ediv_le_ediv positive product
    rwa [Int.mul_ediv_cancel _ positive.ne'] at h
  have highBound : high.hi ≤ quadratic.hi := by
    change quadratic.hi + (ShiftedGrid.round _ _).hi ≤ quadratic.hi
    exact add_le_of_nonpos_right (upper_round 0 _ _ (by
      rw [zero_mul]
      exact mul_nonpos_of_nonpos_of_nonneg tailHi.le squareNonnegative))
  have squareHiNonnegative := squareNonnegative.trans squareOrdered
  have middleHi : middle.hi < 0 := by
    apply lt_of_le_of_lt _ negativeHi
    apply add_le_add_right
    exact upper_round _ _ _ (mul_le_mul highBound squareAtMostOne squareHiNonnegative quadraticHi)
  have highLoBound : high.lo ≤ quadratic.hi := by
    change quadratic.lo + (ShiftedGrid.round _ _).lo ≤ quadratic.hi
    have h : (ShiftedGrid.round (tailBounds.lo * square.hi) 0).lo ≤ 0 := by
      change (tailBounds.lo * square.hi) >>> (30 : Nat) ≤ 0
      rw [ShiftedGrid.shift_eq]
      have positive : 0 < denominator := by decide
      simpa only [Int.zero_ediv] using Int.ediv_le_ediv positive
        (mul_nonpos_of_nonpos_of_nonneg tailLo.le squareHiNonnegative)
    exact (add_le_of_nonpos_right h).trans quadraticOrdered
  have middleLo : middle.lo < 0 := by
    apply lt_of_le_of_lt _ negativeLo
    apply add_le_add_right
    change (ShiftedGrid.round _ _).lo ≤ quadratic.hi
    have positive : 0 < denominator := by decide
    change (high.lo * square.lo) >>> (30 : Nat) ≤ quadratic.hi
    rw [ShiftedGrid.shift_eq]
    have h := Int.ediv_le_ediv positive
      (mul_le_mul highLoBound (squareOrdered.trans squareAtMostOne)
        squareNonnegative quadraticHi)
    rwa [Int.mul_ediv_cancel _ positive.ne'] at h
  change SI.add constantTerm (mulNonpositive middle square) = _
  rw [mulNonpositive_eq _ _ middleLo middleHi]
  change constantTerm.add
    (ShiftedGrid.mulRight (linear.add (mulNonnegative high square)) square) = _
  rw [mulNonnegative_eq _ _ highLo highHi]
  change constantTerm.add (ShiftedGrid.mulRight (linear.add (ShiftedGrid.mulRight
    (quadratic.add (mulNonpositive tailBounds square)) square)) square) = _
  rw [mulNonpositive_eq _ _ tailLo tailHi]
  rfl

private theorem cosineTail :
    Encloses ⟨-1491309, -1464677⟩ (evalTaylorSeries [-1 / 720, 1 / 40320, -1 / 3628800]
      unitInterval) := by
  unfold Encloses
  decide +kernel

private theorem sineTail :
    Encloses ⟨-213045, -210084⟩ (evalTaylorSeries [-1 / 5040, 1 / 362880] unitInterval) := by
  unfold Encloses
  decide +kernel

private theorem trig_encloses {input : SI} {interval : IntervalRat}
    (enclosed : Encloses input interval) (positive : 0 < input.lo)
    (atMostOne : input.hi ≤ denominator) :
    Encloses (trig input).1 (cosComputable interval 10) ∧
      Encloses (trig input).2 (sinComputable interval 10) := by
  have rationalPositive : 0 < interval.lo :=
    (div_pos (by exact_mod_cast positive) denominator_pos).trans_le enclosed.1
  have rationalAtMostOne : interval.hi ≤ 1 := enclosed.2.trans
    ((div_le_one denominator_pos).2 (by exact_mod_cast atMostOne))
  have squareEnclosed : Encloses (ShiftedGrid.mulRight input input) (interval.mul interval) := by
    rw [ShiftedGrid.mulRight_eq_mul _ _ positive.le]
    exact enclosed.mul enclosed
  have squareNonnegative := ShiftedGrid.mulRight_lower_nonnegative positive.le positive.le
  have squareCovered := unitInterval_covers_square rationalPositive.le rationalAtMostOne
  have cosine := horner_encloses [1, -1 / 2, 1 / 24] [-1 / 720, 1 / 40320, -1 / 3628800]
    squareEnclosed squareNonnegative (cosineTail.trans (covers_taylor _ squareCovered))
  have sine := horner_encloses [1, -1 / 6, 1 / 120] [-1 / 5040, 1 / 362880]
    squareEnclosed squareNonnegative (sineTail.trans (covers_taylor _ squareCovered))
  have cosineLeading : ([1, -1 / 2, 1 / 24] : List ℚ).map point =
      [⟨1073741824, 1073741825⟩, ⟨-536870912, -536870911⟩, ⟨44739242, 44739243⟩] := by
    decide +kernel
  have sineLeading : ([1, -1 / 6, 1 / 120] : List ℚ).map point =
      [⟨1073741824, 1073741825⟩, ⟨-178956971, -178956970⟩, ⟨8947848, 8947849⟩] := by
    decide +kernel
  rw [cosineLeading] at cosine
  rw [sineLeading] at sine
  have unitEnclosed : Encloses ⟨0, denominator⟩ interval := by
    constructor
    · simpa only [Int.cast_zero, zero_div] using rationalPositive.le
    · simpa only [div_self denominator_pos.ne'] using rationalAtMostOne
  have errorBounds : remainder denominator = ⟨-27, 27⟩ := by decide +kernel
  have remainder := remainder_encloses unitEnclosed rationalPositive.le
  rw [errorBounds] at remainder
  rw [← FastIntervals.cosineSparse_eq, ← FastIntervals.sineSparse_eq]
  simp only [FastIntervals.cosineSparse, FastIntervals.sineSparse, ite_eq_left rationalPositive,
    FastIntervals.multiplyForTaylor_eq_mul, FastIntervals.evalTaylor_eq_evalTaylorSeries]
  change Encloses _ (FastIntervals.clip _) ∧ Encloses _ (FastIntervals.clip _)
  have squareAtMostOne : (ShiftedGrid.mulRight input input).hi ≤ denominator := by
    have hiNonnegative := positive.le.trans enclosed.ordered
    simp only [ShiftedGrid.mulRight, Bool.cond_eq_ite, ShiftedGrid.nonnegative_spec,
      ite_eq_left hiNonnegative]
    exact upper_round _ _ _ (mul_le_mul atMostOne atMostOne hiNonnegative (by decide))
  have cosineHorner := hornerThree_eq ⟨1073741824, 1073741825⟩ ⟨-536870912, -536870911⟩
    ⟨44739242, 44739243⟩ ⟨-1491309, -1464677⟩ _ squareNonnegative squareEnclosed.ordered
    squareAtMostOne (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  have sineHorner := hornerThree_eq ⟨1073741824, 1073741825⟩ ⟨-178956971, -178956970⟩
    ⟨8947848, 8947849⟩ ⟨-213045, -210084⟩ _ squareNonnegative squareEnclosed.ordered
    squareAtMostOne (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  simp only [trig]
  rw [cosineHorner, sineHorner]
  simp only [ShiftedGrid.mulRight_eq_mul _ _ positive.le]
  simp only [ShiftedGrid.mulRight_eq_mul _ _ positive.le] at cosine sine
  exact ⟨(cosine.add remainder).trans (covers_clip _),
    ((sine.mul enclosed).add remainder).trans (covers_clip _)⟩

private theorem half_eq (x : SI) : half x = ShiftedGrid.scale (1 / 2) x := by
  have numerator : ((1 / 2 : ℚ)).num = 1 := by decide +kernel
  have divisor : ((1 / 2 : ℚ)).den = 2 := by decide +kernel
  simp only [half, ShiftedGrid.scale, numerator, divisor, one_mul]

private theorem quarter_eq (x : SI) : quarter x = ShiftedGrid.scale (1 / 4) x := by
  have numerator : ((1 / 4 : ℚ)).num = 1 := by decide +kernel
  have divisor : ((1 / 4 : ℚ)).den = 4 := by decide +kernel
  simp only [quarter, ShiftedGrid.scale, numerator, divisor, one_mul]

private theorem scaleInteger_eq (n : ℕ) (x : SI) :
    ShiftedGrid.scale (n : ℚ) x = ⟨n * x.lo, n * x.hi⟩ := rfl

private theorem residuals_eq (phi theta cosinePhi sinePhi cosineTheta sineTheta : SI) :
    residuals phi theta cosinePhi sinePhi cosineTheta sineTheta =
      residualsFromGrid point (ofRat kernelPiInterval) ShiftedGrid.scale ShiftedGrid.mul
        phi theta cosinePhi sinePhi cosineTheta sineTheta := by
  have onePoint : point 1 = ⟨1073741824, 1073741825⟩ := by decide +kernel
  have halfPoint : point (1 / 2) = ⟨536870912, 536870913⟩ := by decide +kernel
  have halfPi : ShiftedGrid.scale (1 / 2) (ofRat kernelPiInterval) =
      ⟨1686629713, 1686629714⟩ := by decide +kernel
  have double (x : SI) : ShiftedGrid.scale 2 x = ⟨2 * x.lo, 2 * x.hi⟩ :=
    scaleInteger_eq 2 x
  have triple (x : SI) : ShiftedGrid.scale 3 x = ⟨3 * x.lo, 3 * x.hi⟩ :=
    scaleInteger_eq 3 x
  simp only [residuals, residualsFromGrid, half_eq, quarter_eq, onePoint, halfPoint, halfPi,
    double, triple]

/-- Try bounded Taylor replay before falling back to full-degree evaluation. -/
def rejects (cell : AngleCell) : Bool :=
  let phi := ofRat cell.phiI
  let theta := ofRat cell.thetaI
  bif ShiftedGrid.positive phi.lo && ShiftedGrid.positive theta.lo &&
      ShiftedGrid.endpointLE phi.hi denominator && ShiftedGrid.endpointLE theta.hi denominator then
    let phiTrig := trig phi
    let thetaTrig := trig theta
    let bounds := residuals phi theta phiTrig.1 phiTrig.2 thetaTrig.1 thetaTrig.2
    ShiftedGrid.separated bounds.1 || ShiftedGrid.separated bounds.2
  else false

private theorem rejected_of_grid_bounds (cell : AngleCell) {phiGrid thetaGrid : SI}
    (phi : Encloses phiGrid cell.phiI) (theta : Encloses thetaGrid cell.thetaI)
    (phiPositive : 0 < phiGrid.lo) (thetaPositive : 0 < thetaGrid.lo)
    (phiSmall : phiGrid.hi ≤ denominator) (thetaSmall : thetaGrid.hi ≤ denominator)
    (checked :
      let phiTrig := trig phiGrid
      let thetaTrig := trig thetaGrid
      let bounds := residuals phiGrid thetaGrid phiTrig.1 phiTrig.2 thetaTrig.1 thetaTrig.2
      (ShiftedGrid.separated bounds.1 || ShiftedGrid.separated bounds.2) = true) :
    cell.rejected = true := by
  have phiTrig := trig_encloses phi phiPositive phiSmall
  have thetaTrig := trig_encloses theta thetaPositive thetaSmall
  have scaleFunction : ShiftedGrid.scale = scaleNonnegative :=
    funext fun value => funext (ShiftedGrid.scale_eq value)
  have mulFunction : ShiftedGrid.mul = BinaryGrid.mul :=
    funext fun left => funext (ShiftedGrid.mul_eq left)
  dsimp only at checked
  simp only [residuals_eq, scaleFunction, mulFunction, ShiftedGrid.separated_eq,
    Bool.or_eq_true] at checked
  have covered := residualsFromGrid_encloses point (ofRat kernelPiInterval)
    scaleNonnegative mul point_encloses (ofRat_encloses _) Encloses.scaleNonnegative
    Encloses.add Encloses.neg
    Encloses.mul phi theta phiTrig.1 phiTrig.2 thetaTrig.1 thetaTrig.2
  have original : FastIntervals.rejectWith IntervalRat.mul cell
      (cosComputable cell.phiI 10) (sinComputable cell.phiI 10)
      (cosComputable cell.thetaI 10) (sinComputable cell.thetaI 10) =
      cell.rejected := rfl
  rw [← original]
  simp only [FastIntervals.rejectWith, Bool.or_eq_true]
  exact checked.imp covered.1.excludesZero covered.2.excludesZero

private theorem rejected_of_grid_check (cell : AngleCell) {phiGrid thetaGrid : SI}
    (phi : Encloses phiGrid cell.phiI) (theta : Encloses thetaGrid cell.thetaI)
    (checked : DyadicReplay.checkGrid phiGrid thetaGrid = true) : cell.rejected = true := by
  unfold DyadicReplay.checkGrid at checked
  simp only [Bool.cond_eq_ite, Bool.and_eq_true, ShiftedGrid.positive_spec,
    ShiftedGrid.endpointLE_spec] at checked
  split at checked
  next angles =>
    exact rejected_of_grid_bounds cell phi theta angles.1.1.1 angles.1.1.2
      angles.1.2 angles.2 checked
  next => cases checked

private theorem rejected_of_check (cell : AngleCell) (checked : rejects cell = true) :
    cell.rejected = true := by
  unfold rejects at checked
  simp only [Bool.cond_eq_ite, Bool.and_eq_true, ShiftedGrid.positive_spec,
    ShiftedGrid.endpointLE_spec] at checked
  split at checked
  next angles =>
    exact rejected_of_grid_bounds cell (ofRat_encloses cell.phiI) (ofRat_encloses cell.thetaI)
      angles.1.1.1 angles.1.1.2 angles.1.2 angles.2 checked
  next => cases checked

/-- Decide a rejection first with the bounded Taylor intervals and then with the full evaluator. -/
@[instance_reducible] def decidableRejected (cell : AngleCell) :
    Decidable (cell.rejected = true) :=
  if checked : rejects cell = true then
    isTrue (by exact rejected_of_check cell checked)
  else ShiftedGrid.decidableRejected cell

namespace DyadicReplay

/-- Expose the endpoints' integer constructors before reusing them in the kernel. -/
def withInteger (value : ℤ) (use : ℤ → α) : α :=
  Int.casesOn value (fun n => use (.ofNat n)) (fun n => use (.negSucc n))

private theorem withInteger_eq (value : ℤ) (use : ℤ → α) :
    withInteger value use = use value := by
  cases value <;> rfl

/-- Expose both grid endpoint integers before passing the interval to the continuation. -/
def withEndpoints (interval : SI) (use : SI → α) : α :=
  withInteger interval.lo fun lower =>
    withInteger interval.hi fun upper => use ⟨lower, upper⟩

private theorem withEndpoints_eq (interval : SI) (use : SI → α) :
    withEndpoints interval use = use interval := by
  cases interval
  simp only [withEndpoints, withInteger_eq]

/-- The exact rational endpoints expressed with the same denominator. -/
structure EndpointsMatch (scale : ℕ) (encoded : SI) (interval : IntervalRat) : Prop where
  /-- Decoding the lower integer endpoint gives the original lower endpoint. -/
  lower : (encoded.lo : ℚ) / (scale : ℚ) = interval.lo
  /-- Decoding the upper integer endpoint gives the original upper endpoint. -/
  upper : (encoded.hi : ℚ) / (scale : ℚ) = interval.hi

/-- A numerator interval in lower-endpoint and width form. -/
structure Segment where
  /-- The lower endpoint numerator. -/
  lower : ℤ
  /-- Difference between the upper and lower numerators. -/
  width : ℤ

/-- Recover the two endpoint numerators. -/
def Segment.endpoints (segment : Segment) : SI :=
  ⟨segment.lower, segment.lower + segment.width⟩

/-- Bisect a segment while doubling its denominator. The numerator width stays fixed. -/
def Segment.bisect (segment : Segment) (high : Bool) : Segment :=
  ⟨2 * segment.lower + (bif high then segment.width else 0), segment.width⟩

/-- An exact integer representation of a cell obtained by dyadic subdivision. -/
class DyadicCell (cell : AngleCell) where
  /-- Common denominator for both angle intervals. -/
  scale : ℕ
  /-- The denominator is positive. -/
  scale_pos : 0 < scale
  /-- The numerator bounds of the first angle. -/
  phi : Segment
  /-- The numerator bounds of the second angle. -/
  theta : Segment
  /-- The first numerator interval represents the original rational interval. -/
  phi_agrees : EndpointsMatch scale phi.endpoints cell.phiI
  /-- The second numerator interval represents the original rational interval. -/
  theta_agrees : EndpointsMatch scale theta.endpoints cell.thetaI

/-- Bisect a numerator interval while doubling the denominator. -/
def bisect (high : Bool) (encoded : SI) : SI :=
  bif high then ⟨encoded.lo + encoded.hi, 2 * encoded.hi⟩
  else ⟨2 * encoded.lo, encoded.lo + encoded.hi⟩

private theorem double_div (scale : ℕ) (positive : 0 < scale) (num : ℤ) :
    ((2 * num : ℤ) : ℚ) / ((2 * scale : ℕ) : ℚ) = (num : ℚ) / (scale : ℚ) := by
  have ne : (scale : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr positive.ne'
  push_cast
  field_simp

private theorem midpoint_div (scale : ℕ) (positive : 0 < scale) (lo hi : ℤ) :
    ((lo + hi : ℤ) : ℚ) / ((2 * scale : ℕ) : ℚ) =
      ((lo : ℚ) / (scale : ℚ) + (hi : ℚ) / (scale : ℚ)) / 2 := by
  have ne : (scale : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr positive.ne'
  push_cast
  field_simp

private theorem bisect_matches {scale : ℕ} (positive : 0 < scale)
    {encoded : SI} {interval : IntervalRat} (agrees : EndpointsMatch scale encoded interval)
    (high : Bool) :
    EndpointsMatch (2 * scale) (bisect high encoded)
      (bif high then intervalHigh interval else intervalLow interval) := by
  cases high
  · exact ⟨(double_div _ positive _).trans agrees.lower, by
      rw [show (bisect false encoded).hi = encoded.lo + encoded.hi from rfl,
        midpoint_div _ positive, agrees.lower, agrees.upper]
      rfl⟩
  · exact ⟨by
      rw [show (bisect true encoded).lo = encoded.lo + encoded.hi from rfl,
        midpoint_div _ positive, agrees.lower, agrees.upper]
      rfl, (double_div _ positive _).trans agrees.upper⟩

private theorem Segment.endpoints_bisect (segment : Segment) (high : Bool) :
    (segment.bisect high).endpoints = DyadicReplay.bisect high segment.endpoints := by
  cases high <;> simp only [Segment.bisect, Segment.endpoints, DyadicReplay.bisect, Bool.cond_false,
    Bool.cond_true, add_zero] <;> congr 1 <;> ring

/-- Carry the exact integer representation through one subdivision of each angle. -/
@[instance_reducible] def DyadicCell.child {cell : AngleCell} (data : DyadicCell cell)
    (highPhi highTheta : Bool) :
    DyadicCell ⟨bif highPhi then intervalHigh cell.phiI else intervalLow cell.phiI,
      bif highTheta then intervalHigh cell.thetaI else intervalLow cell.thetaI⟩ :=
  ⟨2 * data.scale, Nat.mul_pos (by decide) data.scale_pos, data.phi.bisect highPhi,
    data.theta.bisect highTheta,
    (by rw [Segment.endpoints_bisect]; exact bisect_matches data.scale_pos data.phi_agrees _),
    (by rw [Segment.endpoints_bisect]; exact bisect_matches data.scale_pos data.theta_agrees _)⟩

instance : DyadicCell e24PhiBelowRoot :=
  ⟨100000, by decide, ⟨0, 3910⟩, ⟨0, 80000⟩,
    ⟨by change ((0 : ℤ) : ℚ) / 100000 = 0; norm_num,
      by change ((0 + 3910 : ℤ) : ℚ) / 100000 = 391 / 10000; norm_num⟩,
    ⟨by change ((0 : ℤ) : ℚ) / 100000 = 0; norm_num,
      by change ((0 + 80000 : ℤ) : ℚ) / 100000 = 4 / 5; norm_num⟩⟩

instance : DyadicCell e24PhiAboveRoot :=
  ⟨100000, by decide, ⟨3925, 76075⟩, ⟨0, 80000⟩,
    ⟨by change ((3925 : ℤ) : ℚ) / 100000 = 157 / 4000; norm_num,
      by change ((3925 + 76075 : ℤ) : ℚ) / 100000 = 4 / 5; norm_num⟩,
    ⟨by change ((0 : ℤ) : ℚ) / 100000 = 0; norm_num,
      by change ((0 + 80000 : ℤ) : ℚ) / 100000 = 4 / 5; norm_num⟩⟩

instance : DyadicCell e24ThetaBelowRoot :=
  ⟨100000, by decide, ⟨0, 80000⟩, ⟨0, 68113⟩,
    ⟨by change ((0 : ℤ) : ℚ) / 100000 = 0; norm_num,
      by change ((0 + 80000 : ℤ) : ℚ) / 100000 = 4 / 5; norm_num⟩,
    ⟨by change ((0 : ℤ) : ℚ) / 100000 = 0; norm_num,
      by change ((0 + 68113 : ℤ) : ℚ) / 100000 = 68113 / 100000; norm_num⟩⟩

instance : DyadicCell e24ThetaAboveRoot :=
  ⟨100000, by decide, ⟨0, 80000⟩, ⟨68138, 11862⟩,
    ⟨by change ((0 : ℤ) : ℚ) / 100000 = 0; norm_num,
      by change ((0 + 80000 : ℤ) : ℚ) / 100000 = 4 / 5; norm_num⟩,
    ⟨by change ((68138 : ℤ) : ℚ) / 100000 = 34069 / 50000; norm_num,
      by change ((68138 + 11862 : ℤ) : ℚ) / 100000 = 4 / 5; norm_num⟩⟩

instance {cell : AngleCell} [data : DyadicCell cell] : DyadicCell (childLL cell) :=
  data.child false false

instance {cell : AngleCell} [data : DyadicCell cell] : DyadicCell (childLH cell) :=
  data.child false true

instance {cell : AngleCell} [data : DyadicCell cell] : DyadicCell (childHL cell) :=
  data.child true false

instance {cell : AngleCell} [data : DyadicCell cell] : DyadicCell (childHH cell) :=
  data.child true true

/-- Round numerator intervals to the binary grid without normalizing intermediate rationals. -/
def ofNumerators (scale : ℕ) (encoded : SI) : SI :=
  ⟨(denominator * encoded.lo) / (scale : ℤ), (denominator * encoded.hi) / (scale : ℤ) + 1⟩

private theorem floor_of_ratio (scale : ℕ) (num : ℤ) :
    (denominator * num) / (scale : ℤ) = ⌊(denominator : ℚ) * ((num : ℚ) / (scale : ℚ))⌋ := by
  rw [← Rat.floor_intCast_div_natCast, Int.cast_mul, mul_div_assoc]

private theorem ofNumerators_eq {scale : ℕ} {encoded : SI} {interval : IntervalRat}
    (agrees : EndpointsMatch scale encoded interval) :
    ofNumerators scale encoded = ofRat interval := by
  unfold ofNumerators ofRat
  rw [floor_of_ratio, floor_of_ratio, agrees.lower, agrees.upper, floor, floor,
    floor_scaled_fraction, floor_scaled_fraction]

/-- Reduce the two angle intervals using their exact common denominator before replay. -/
def checkDyadic (cell : AngleCell) [data : DyadicCell cell] : Bool :=
  withEndpoints (ofNumerators data.scale data.phi.endpoints) fun phi =>
  withEndpoints (ofNumerators data.scale data.theta.endpoints) fun theta =>
    checkGrid phi theta

private theorem checkDyadic_eq (cell : AngleCell) [data : DyadicCell cell] :
    checkDyadic cell = rejects cell := by
  simp only [checkDyadic, withEndpoints_eq, ofNumerators_eq data.phi_agrees,
    ofNumerators_eq data.theta_agrees]
  rfl

/-- Decide a dyadic certificate with direct integer rounding and the existing fallback. -/
@[instance_reducible] def decidableDyadicRejected (cell : AngleCell) [DyadicCell cell] :
    Decidable (cell.rejected = true) :=
  if checked : checkDyadic cell = true then
    isTrue (by exact rejected_of_check cell (checkDyadic_eq cell ▸ checked))
  else ShiftedGrid.decidableRejected cell

private theorem encloses_of_covers {outer inner : SI} {interval : IntervalRat}
    (included : coversGrid outer inner = true) (encloses : Encloses inner interval) :
    Encloses outer interval := by
  simp only [coversGrid, Bool.and_eq_true, ShiftedGrid.endpointLE_spec] at included
  have lower : (outer.lo : ℚ) ≤ (inner.lo : ℚ) := by exact_mod_cast included.1
  have upper : (inner.hi : ℚ) ≤ (outer.hi : ℚ) := by exact_mod_cast included.2
  exact ⟨(div_le_div_of_nonneg_right lower denominator_pos.le).trans encloses.1,
    encloses.2.trans (div_le_div_of_nonneg_right upper denominator_pos.le)⟩

/-- Compare a certified rectangle with the exact grid rounding of a dyadic cell. -/
def CheckedRectangle.contains (rectangle : CheckedRectangle) (cell : AngleCell)
    [data : DyadicCell cell] : Bool :=
  coversGrid rectangle.phi (ofNumerators data.scale data.phi.endpoints) &&
    coversGrid rectangle.theta (ofNumerators data.scale data.theta.endpoints)

/-- Transfer the residual sign from the containing rectangle to a dyadic cell. -/
theorem CheckedRectangle.rejects (rectangle : CheckedRectangle) {cell : AngleCell}
    [data : DyadicCell cell] (included : rectangle.contains cell = true) :
    cell.rejected = true := by
  simp only [CheckedRectangle.contains, Bool.and_eq_true, ofNumerators_eq data.phi_agrees,
    ofNumerators_eq data.theta_agrees] at included
  exact rejected_of_grid_check cell
    (encloses_of_covers included.1 (ofRat_encloses cell.phiI))
    (encloses_of_covers included.2 (ofRat_encloses cell.thetaI)) rectangle.checked

/-- Reuse a verified sign after checking containment of the query cell. -/
def decideWithRectangleCover (cover : RectangleCover) (valid : cover.check = true)
    (cell : AngleCell) [data : DyadicCell cell] : Decidable (cell.rejected = true) :=
  let phi := ofNumerators data.scale data.phi.endpoints
  let theta := ofNumerators data.scale data.theta.endpoints
  match cover.find valid phi.lo theta.lo with
  | none => decidableDyadicRejected cell
  | some rectangle =>
    if contained : rectangle.contains cell = true then isTrue (by exact rectangle.rejects contained)
    else decidableDyadicRejected cell

/-- Force the signed numeral before using it in a certificate while retaining its equality. -/
def withCheckedInteger {α : Type*} (value : ℤ) (use : (literal : ℤ) → literal = value → α) : α :=
  match value with
  | .ofNat magnitude => use (.ofNat magnitude) rfl
  | .negSucc magnitude => use (.negSucc magnitude) rfl

/-- Pass the two evaluated grid endpoints to the remainder of a certificate. -/
def withCheckedInterval {α : Type*} (value : SI) (use : (literal : SI) → literal = value → α) : α :=
  withCheckedInteger value.lo fun lower lower_eq =>
  withCheckedInteger value.hi fun upper upper_eq =>
    use ⟨lower, upper⟩ (by cases value; cases lower_eq; cases upper_eq; rfl)

/-- Share the grid conversion between rectangle lookup and containment. -/
def decideWithSharedCover (cover : RectangleCover) (valid : cover.check = true)
    (cell : AngleCell) [data : DyadicCell cell] : Decidable (cell.rejected = true) :=
  withCheckedInterval (ofNumerators data.scale data.phi.endpoints) fun phi phi_eq =>
  withCheckedInterval (ofNumerators data.scale data.theta.endpoints) fun theta theta_eq =>
    match cover.find valid phi.lo theta.lo with
    | none => decidableDyadicRejected cell
    | some rectangle =>
      if contained : (coversGrid rectangle.phi phi && coversGrid rectangle.theta theta) = true then
        isTrue (rectangle.rejects (by simpa only [CheckedRectangle.contains, phi_eq, theta_eq]
          using contained))
      else decidableDyadicRejected cell

/-- Find the candidate's integer bounds without carrying a proof down the search tree. -/
def RectangleCover.lookupBounds : RectangleCover → ℤ → ℤ → Option (SI × SI)
  | .empty, _, _ => none
  | .covered _ phi theta, _, _ => some (phi, theta)
  | .splitPhi cut lower upper, phi, theta =>
    bif ShiftedGrid.endpointLE phi cut then lower.lookupBounds phi theta
    else upper.lookupBounds phi theta
  | .splitTheta cut lower upper, phi, theta =>
    bif ShiftedGrid.endpointLE theta cut then lower.lookupBounds phi theta
    else upper.lookupBounds phi theta

/-- The bounds returned by a validated cover enclose a rectangle with a checked residual sign. -/
theorem RectangleCover.lookupBounds_checked (cover : RectangleCover)
    (valid : cover.check = true) {x y : ℤ} {phi theta : SI}
    (found : cover.lookupBounds x y = some (phi, theta)) : checkGrid phi theta = true := by
  induction cover with
  | empty => cases found
  | covered side lower upper =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj found)
    exact checkGrid_of_checkSide side lower upper valid
  | splitPhi cut lower upper lowerChecked upperChecked =>
    obtain ⟨lowerValid, upperValid⟩ := Bool.and_eq_true_iff.mp valid
    simp only [lookupBounds, Bool.cond_eq_ite] at found
    split at found
    · exact lowerChecked lowerValid found
    · exact upperChecked upperValid found
  | splitTheta cut lower upper lowerChecked upperChecked =>
    obtain ⟨lowerValid, upperValid⟩ := Bool.and_eq_true_iff.mp valid
    simp only [lookupBounds, Bool.cond_eq_ite] at found
    split at found
    · exact lowerChecked lowerValid found
    · exact upperChecked upperValid found

/-- Replay containment using an integer lookup and recover the sign proof at its result. -/
def decideWithCoverLookup (cover : RectangleCover) (valid : cover.check = true)
    (cell : AngleCell) [data : DyadicCell cell] : Decidable (cell.rejected = true) :=
  withCheckedInterval (ofNumerators data.scale data.phi.endpoints) fun phi phi_eq =>
  withCheckedInterval (ofNumerators data.scale data.theta.endpoints) fun theta theta_eq =>
    match found : cover.lookupBounds phi.lo theta.lo with
    | none => decidableDyadicRejected cell
    | some (outerPhi, outerTheta) =>
      if contained : (coversGrid outerPhi phi && coversGrid outerTheta theta) = true then
        let rectangle : CheckedRectangle :=
          ⟨outerPhi, outerTheta, RectangleCover.lookupBounds_checked cover valid found⟩
        isTrue (rectangle.rejects (by
          change (coversGrid outerPhi _ && coversGrid outerTheta _) = true
          rwa [← phi_eq, ← theta_eq]))
      else decidableDyadicRejected cell

/-- Follow the cover index and verify containment at its selected rectangle. -/
def coverContainsBounds (phi theta : SI) : RectangleCover → Bool
  | .empty => false
  | .covered _ outerPhi outerTheta => coversGrid outerPhi phi && coversGrid outerTheta theta
  | .splitPhi cut lower upper =>
    bif ShiftedGrid.endpointLE phi.lo cut then coverContainsBounds phi theta lower
    else coverContainsBounds phi theta upper
  | .splitTheta cut lower upper =>
    bif ShiftedGrid.endpointLE theta.lo cut then coverContainsBounds phi theta lower
    else coverContainsBounds phi theta upper

private theorem coverContainsBounds_sound (cover : RectangleCover)
    (valid : cover.check = true) (phi theta : SI)
    (contained : coverContainsBounds phi theta cover = true) :
    ∃ outerPhi outerTheta, coversGrid outerPhi phi = true ∧
      coversGrid outerTheta theta = true ∧ checkGrid outerPhi outerTheta = true := by
  induction cover with
  | empty => cases contained
  | covered side outerPhi outerTheta =>
    have included := Bool.and_eq_true_iff.mp contained
    exact ⟨outerPhi, outerTheta, included.1, included.2,
      checkGrid_of_checkSide side outerPhi outerTheta valid⟩
  | splitPhi cut lower upper lowerSound upperSound =>
    have checked := Bool.and_eq_true_iff.mp valid
    simp only [coverContainsBounds, Bool.cond_eq_ite] at contained
    split at contained
    · exact lowerSound checked.1 contained
    · exact upperSound checked.2 contained
  | splitTheta cut lower upper lowerSound upperSound =>
    have checked := Bool.and_eq_true_iff.mp valid
    simp only [coverContainsBounds, Bool.cond_eq_ite] at contained
    split at contained
    · exact lowerSound checked.1 contained
    · exact upperSound checked.2 contained

private theorem rejected_of_boundsCheck (cover : RectangleCover)
    (valid : cover.check = true) (cell : AngleCell) (phi theta : SI)
    (enclosesPhi : Encloses phi cell.phiI) (enclosesTheta : Encloses theta cell.thetaI)
    (checked : (coverContainsBounds phi theta cover || checkGrid phi theta) = true) :
    cell.rejected = true := by
  rcases Bool.or_eq_true_iff.mp checked with contained | exactCheck
  · obtain ⟨outerPhi, outerTheta, lowerPhi, lowerTheta, separated⟩ :=
      coverContainsBounds_sound cover valid phi theta contained
    exact rejected_of_grid_check cell (encloses_of_covers lowerPhi enclosesPhi)
      (encloses_of_covers lowerTheta enclosesTheta) separated
  · exact rejected_of_grid_check cell enclosesPhi enclosesTheta exactCheck

private theorem dyadicEncloses {scale : ℕ} {bounds : SI} {interval : LeanCert.Core.IntervalRat}
    (agrees : EndpointsMatch scale bounds interval) {literal : SI}
    (literal_eq : literal = ofNumerators scale bounds) : Encloses literal interval := by
  rw [literal_eq, ofNumerators_eq agrees]
  exact ofRat_encloses interval

/-- A checked containing rectangle or a direct grid check certifies rejection. -/
theorem rejected_of_dyadic_boundsCheck (cover : RectangleCover)
    (valid : cover.check = true) (cell : AngleCell) [data : DyadicCell cell] (phi theta : SI)
    (phi_eq : phi = ofNumerators data.scale data.phi.endpoints)
    (theta_eq : theta = ofNumerators data.scale data.theta.endpoints)
    (checked : (coverContainsBounds phi theta cover || checkGrid phi theta) = true) :
    cell.rejected = true :=
  rejected_of_boundsCheck cover valid cell phi theta
    (dyadicEncloses data.phi_agrees phi_eq) (dyadicEncloses data.theta_agrees theta_eq) checked

/-- Check containment and retry on the same integer endpoints if the index misses. -/
def decideWithBoundsCheck (cover : RectangleCover) (valid : cover.check = true)
    (cell : AngleCell) [data : DyadicCell cell] : Decidable (cell.rejected = true) :=
  withCheckedInterval (ofNumerators data.scale data.phi.endpoints) fun phi phi_eq =>
  withCheckedInterval (ofNumerators data.scale data.theta.endpoints) fun theta theta_eq =>
    if checked : (coverContainsBounds phi theta cover || checkGrid phi theta) = true then
      isTrue (rejected_of_dyadic_boundsCheck cover valid cell phi theta phi_eq theta_eq checked)
    else ShiftedGrid.decidableRejected cell

end DyadicReplay

end ShortTaylor

end BinaryGrid

end GerverSofa.PartE.FixedPointResiduals
