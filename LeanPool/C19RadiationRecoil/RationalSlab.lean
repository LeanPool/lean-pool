/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanRadiationPressureDerivation. -/
module

public import LeanPool.C19RadiationRecoil.SlabImpulse

/-! # Exact rational evaluation of the first live-slab updates -/

@[expose] public section
namespace RadiationPressure.Impulse.RationalSlab

open LeanDirac C19Core.CoarseGraining StressEnergy.Momentum

/-- Real and imaginary quadratures kept in rational arithmetic. -/
abbrev Gaussian := ℚ × ℚ

/-- The three oriented components of one field or area channel. -/
abbrev Vector := Fin 3 → Gaussian

/-- The matter and regulator vectors at one plane of the axial quotient. -/
abbrev Site := Vector × Vector

/-- Complex multiplication represented on rational quadratures. -/
def mul (a b : Gaussian) : Gaussian :=
  (a.1 * b.1 - a.2 * b.2, a.1 * b.2 + a.2 * b.1)

/-- The conjugation used in both reciprocal field forces and the kinetic pairing. -/
def conjugate (a : Gaussian) : Gaussian := (a.1, -a.2)

/-- Multiply both quadratures of every component by the same rational scalar. -/
def scale (k : ℚ) (v : Vector) : Vector := fun j => (k * (v j).1, k * (v j).2)

/-- Represent the native exterior area in the ordered coordinate-pair basis. -/
def wedgeQ (a b : Vector) : Vector
  | 0 => mul (a 0) (b 1) - mul (a 1) (b 0)
  | 1 => mul (a 0) (b 2) - mul (a 2) (b 0)
  | _ => mul (a 1) (b 2) - mul (a 2) (b 1)

/-- The rational adjoint of wedging on the left, in the same orientation as the native force. -/
def adjointQ (a b : Vector) : Vector
  | 0 => -mul (conjugate (a 1)) (b 0) - mul (conjugate (a 2)) (b 1)
  | 1 => mul (conjugate (a 0)) (b 0) - mul (conjugate (a 2)) (b 2)
  | _ => mul (conjugate (a 0)) (b 1) + mul (conjugate (a 1)) (b 2)

/-- Squared complex modulus, with no square root in the arithmetic. -/
def normQ (a : Gaussian) : ℚ := a.1 ^ 2 + a.2 ^ 2

/-- Native squared norm summed over all three components of one field. -/
def densityQ (a : Vector) : ℚ := normQ (a 0) + normQ (a 1) + normQ (a 2)

/-- Both native forces on one plane, with separate area and direct regulator springs. -/
def force (q right left : Site) : Site :=
  let W := fun s : Site => wedgeQ s.2 s.1
  let lap := fun right center left => scale 12 (right - center) + scale 12 (left - center)
  let area := lap (W right) (W q) (W left)
  let spring := lap right.2 q.2 left.2
  let a := densityQ q.2
  let d := densityQ q.1
  (-scale (a + d) q.1 + scale (1 / 19 ^ 2) (adjointQ q.2 area),
    -scale (d + 3 * (a - 19 ^ 2) ^ 5 / 19 ^ 8) q.2 +
      (scale (1 / 19 ^ 2) (-adjointQ q.1 area) + spring))

/-- Evaluate the synchronous two-layer update at the original launch's squared time step. -/
def step (p q : ℤ → Site) : ℤ → Site := fun i =>
  (scale 2 (q i).1, scale 2 (q i).2) - p i +
    let f := force (q i) (q (i + 1)) (q (i - 1))
    (scale (1 / 390) f.1, scale (1 / 390) f.2)

/-- Component constructor matching the complex launch's coordinate order. -/
def vecQ (a b c : Gaussian) (j : Fin 3) : Gaussian :=
  if j = 0 then a else if j = 1 then b else c

/-- The original rational launch samples, with independent light and material switches. -/
def seed (lit matter old : Bool) (i : ℤ) : Site :=
  let ψ := if matter && i == 0 then vecQ (if old then (1, -1) else (1, 0)) 0 0 else 0
  let u : ℚ := (76 / 5) * (5 / 13)
  let v : ℚ := -(76 / 5) * (12 / 13)
  let xy := if lit then (if i = -1 then (u, v) else if i = -2 then (v, -u) else (0, 0))
    else (0, 0)
  let χ := if old then vecQ (xy.1 * (63 / 65) - xy.2 * (16 / 65), 0)
    (xy.2 * (63 / 65) + xy.1 * (16 / 65), 0) (57 / 5, 0)
    else vecQ (xy.1, 0) (xy.2, 0) (57 / 5, 0)
  (ψ, χ)

/-- Embed each rational quadrature into the reals of a native complex coefficient. -/
def asComplex (a : Gaussian) : ℂ := ⟨a.1, a.2⟩

/-- Embed the rational field components without changing their orientation. -/
def asVector (v : Vector) : C3 := asComplex ∘ v

/-- Embed both fields before comparing with the native site recurrence. -/
def asSite (s : Site) : SiteVector := (asVector s.1, asVector s.2)

@[simp] private theorem as_zero : asComplex 0 = 0 := by
  apply Complex.ext <;> norm_num [asComplex]

@[simp] private theorem as_add (a b : Gaussian) :
    asComplex (a + b) = asComplex a + asComplex b := by
  apply Complex.ext <;> simp [asComplex]

@[simp] private theorem as_sub (a b : Gaussian) :
    asComplex (a - b) = asComplex a - asComplex b := by
  apply Complex.ext <;> simp [asComplex]

@[simp] private theorem as_neg (a : Gaussian) :
    asComplex (-a) = -asComplex a := by
  apply Complex.ext <;> simp [asComplex]

@[simp] private theorem as_mul (a b : Gaussian) :
    asComplex (mul a b) = asComplex a * asComplex b := by
  apply Complex.ext <;> simp [asComplex, mul, Complex.mul_re, Complex.mul_im]

@[simp] private theorem as_conjugate (a : Gaussian) :
    asComplex (conjugate a) = star (asComplex a) := by
  apply Complex.ext <;> simp [asComplex, conjugate]

@[simp] private theorem as_scale (k : ℚ) (a : Vector) :
    asVector (scale k a) = (k : ℝ) • asVector a := by
  funext j
  apply Complex.ext <;> simp [asVector, scale, asComplex]

@[simp] private theorem as_vector_add (a b : Vector) :
    asVector (a + b) = asVector a + asVector b := by funext j; simp [asVector]

@[simp] private theorem as_vector_sub (a b : Vector) :
    asVector (a - b) = asVector a - asVector b := by funext j; simp [asVector]

@[simp] private theorem as_vector_neg (a : Vector) :
    asVector (-a) = -asVector a := by funext j; simp [asVector]

@[simp] private theorem as_wedge (a b : Vector) :
    asVector (wedgeQ a b) = wedge (asVector a) (asVector b) := by
  funext j
  fin_cases j <;> simp [asVector, wedgeQ, wedge]

@[simp] private theorem as_adjoint (a b : Vector) :
    asVector (adjointQ a b) = wedgeAdjoint (asVector a) (asVector b) := by
  funext j
  fin_cases j <;> simp [asVector, adjointQ, wedgeAdjoint]

@[simp] private theorem as_density (a : Vector) :
    ((densityQ a : ℚ) : ℝ) = density (asVector a) := by
  simp [densityQ, density, Fin.sum_univ_three, normQ, asVector, asComplex,
    Complex.normSq_apply, pow_two]

private theorem as_force (q right left : Site) :
    asSite (force q right left) = Wide.siteForce (asSite q) (asSite right) (asSite left) := by
  have hs (k : ℝ) (u : C3) : c3ScaleReal k u = k • u := by
    funext j
    simp only [c3ScaleReal, Pi.smul_apply, Complex.real_smul]
  simp [force, asSite, Wide.siteForce, localForce, onsiteGradient, stateOfLayer,
    transportResponse, hs, channels, Rat.cast_div, Rat.cast_pow, Prod.smul_mk]

private theorem as_step (p q : ℤ → Site) :
    asSite ∘ step p q = Wide.lineStep dt (asSite ∘ p) (asSite ∘ q) := by
  funext i
  have h := as_force (q i) (q (i + 1)) (q (i - 1))
  unfold Wide.lineStep Wide.siteStep
  simp only [dt_sq, Function.comp_apply, step]
  change asSite ((scale 2 (q i).1, scale 2 (q i).2) - p i +
    (scale (1 / 390) (force (q i) (q (i + 1)) (q (i - 1))).1,
      scale (1 / 390) (force (q i) (q (i + 1)) (q (i - 1))).2)) = _
  rw [← h]
  simp [asSite, Prod.smul_mk, tau]

@[simp] private theorem as_real (a : ℚ) : asComplex (a, 0) = ((a : ℝ) : ℂ) := by
  apply Complex.ext <;> simp [asComplex]

@[simp] private theorem as_vec (a b c : Gaussian) :
    asVector (vecQ a b c) = vec (asComplex a) (asComplex b) (asComplex c) := by
  funext j
  by_cases h0 : j = 0
  · simp [asVector, vecQ, vec, h0]
  · by_cases h1 : j = 1 <;> simp [asVector, vecQ, vec, h0, h1]

@[simp] private theorem as_vector_zero : asVector 0 = 0 := by
  funext j
  simp [asVector]

private theorem seed_material_active : asComplex (1, -1) = 1 - Complex.I := by
  apply Complex.ext <;> norm_num [asComplex, Complex.sub_re, Complex.sub_im]

private theorem as_seed (lit matter old : Bool) (i : ℤ) :
    asSite (seed lit matter old i) =
      (if matter then Wide.lineLaunch lit old 1
       else withoutMatter (Wide.lineLaunch lit old 1)) i := by
  apply Prod.ext
  · cases matter <;> cases old <;> by_cases a : i = 0 <;>
      norm_num [asSite, seed, Wide.lineLaunch, Wide.sampleAt, withoutMatter, a,
        seed_material_active]
  · cases lit <;> cases matter <;> cases old <;> by_cases b : i = -1 <;>
      by_cases c : i = -2 <;>
      norm_num [asSite, seed, Wide.lineLaunch, Wide.sampleAt, withoutMatter, b, c]

/-- The two committed layers after iterating the rational recurrence from one launch. -/
def layers (lit matter : Bool) (n : ℕ) : (ℤ → Site) × (ℤ → Site) :=
  Wide.layers step (seed lit matter true) (seed lit matter false) n

theorem as_layers (lit matter : Bool) (n : ℕ) :
    (asSite ∘ (layers lit matter n).1, asSite ∘ (layers lit matter n).2) =
      lineHistory lit matter 1 n := by
  induction n with
  | zero =>
      apply Prod.ext <;> funext i <;>
        simpa [layers, lineHistory, Wide.layers] using as_seed lit matter _ i
  | succ n ih =>
      unfold layers lineHistory at ih ⊢
      simp only [Wide.layers, as_step]
      exact congrArg (fun s => (s.2, Wide.lineStep dt s.1 s.2)) ih

/-- The three disjoint contributions to the axial kinetic pairing. -/
inductive Channel where
  | matter
  | light
  | wake

/-- Dispatch to the native complex-valued fields' prescribed real momentum readings. -/
noncomputable def read : Channel → VectorLayer ℤ → VectorLayer ℤ → ℤ → ℤ → ℤ → ℝ
  | .matter => matterReading
  | .light => lightReading
  | .wake => wakeReading

/-- Project the observed site after evolution, keeping the original component positions. -/
def select : Channel → Site → Vector
  | .matter => Prod.fst
  | .light => fun q j => if j = 2 then 0 else q.2 j
  | .wake => fun q j => if j = 2 then q.2 j else 0

/-- Evaluate the centered kinetic pairing for one channel at one plane. -/
def readQ (channel : Channel) (p q : ℤ → Site) (i : ℤ) : ℚ :=
  let a := fun j => select channel (p j)
  let b := fun j => select channel (q j)
  let pair := fun j => (mul (b i j - a i j)
    (conjugate (a (i + 1) j - a (i - 1) j + (b (i + 1) j - b (i - 1) j)))).1;
  -(pair 0 + pair 1 + pair 2) / 4

private theorem as_read (channel : Channel) (p q : ℤ → Site) (i : ℤ) :
    (readQ channel p q i : ℝ) = read channel (asSite ∘ p) (asSite ∘ q) (i - 1) i (i + 1) := by
  cases channel
  case matter =>
    simp only [readQ, mul, select, Fin.isValue, Prod.fst_sub, conjugate, Prod.fst_add,
      Prod.snd_add, Prod.snd_sub, neg_add_rev, neg_sub, Rat.cast_div, Rat.cast_add, Rat.cast_sub,
      Rat.cast_mul, Rat.cast_ofNat, read, matterReading, layerMomentum, Function.comp_apply,
      asSite, asVector, Prod.mk_sub_mk, span, Prod.mk_add_mk, sitePair_apply, c3RealPair,
      Pi.sub_apply, asComplex, Pi.add_apply, star_add, star_sub, RCLike.star_def, Complex.mul_re,
      Complex.sub_re, Complex.add_re, Complex.conj_re, Complex.sub_im, Complex.add_im,
      Complex.conj_im, sub_neg_eq_add, Finset.sum_sub_distrib, Fin.sum_univ_three, one_mul,
      zero_mul, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, div_left_inj₀]
    ring
  case light =>
    simp only [readQ, mul, select, Fin.isValue, Fin.reduceEq, ↓reduceIte, Prod.fst_sub, conjugate,
      Prod.fst_add, Prod.snd_add, Prod.snd_sub, neg_add_rev, neg_sub, sub_self, Prod.fst_zero,
      add_zero, Prod.snd_zero, neg_zero, mul_zero, Rat.cast_div, Rat.cast_add, Rat.cast_sub,
      Rat.cast_mul, Rat.cast_ofNat, read, lightReading, layerMomentum, transverse,
      Function.comp_apply, asSite, asVector, asComplex, Prod.mk_sub_mk, span, Prod.mk_add_mk,
      sitePair_apply, c3RealPair, Pi.zero_apply, star_zero, Complex.zero_re, Finset.sum_const_zero,
      Pi.sub_apply, Pi.add_apply, star_add, star_sub, RCLike.star_def, Complex.mul_re,
      Complex.sub_re, Complex.add_re, Complex.conj_re, Complex.sub_im, Complex.add_im,
      Complex.conj_im, sub_neg_eq_add, Finset.sum_sub_distrib, Fin.sum_univ_three, Complex.zero_im,
      one_mul, zero_add, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, div_left_inj₀]
    ring
  case wake =>
    simp only [readQ, mul, select, Fin.isValue, Fin.reduceEq, ↓reduceIte, sub_self, Prod.fst_zero,
      conjugate, add_zero, Prod.snd_zero, neg_zero, mul_zero, Prod.fst_sub, Prod.fst_add,
      Prod.snd_add, Prod.snd_sub, neg_add_rev, neg_sub, zero_add, Rat.cast_div, Rat.cast_sub,
      Rat.cast_mul, Rat.cast_add, Rat.cast_ofNat, read, wakeReading, layerMomentum, longitudinal,
      Function.comp_apply, asSite, asVector, asComplex, Prod.mk_sub_mk, span, Prod.mk_add_mk,
      sitePair_apply, c3RealPair, Pi.zero_apply, star_zero, Complex.zero_re, Finset.sum_const_zero,
      Pi.sub_apply, Pi.add_apply, star_add, star_sub, RCLike.star_def, Complex.mul_re,
      Complex.sub_re, Complex.add_re, Complex.conj_re, Complex.sub_im, Complex.add_im,
      Complex.conj_im, sub_neg_eq_add, Finset.sum_sub_distrib, Fin.sum_univ_three, Complex.zero_im,
      one_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, div_left_inj₀, sub_left_inj,
      mul_eq_mul_left_iff]
    ring_nf
    simp

/-- Subtract the two control readings from the illuminated slab's reading at one plane. -/
def plane (channel : Channel) (n : ℕ) (i : ℤ) : ℚ :=
  let sample := fun lit matter =>
    let pair := layers lit matter n
    readQ channel pair.1 pair.2 i
  sample true true - sample false true - sample true false

theorem as_plane (channel : Channel) (n : ℕ) (i : ℤ) :
    (plane channel n i : ℝ) =
      let sample := fun lit matter =>
        let pair := lineHistory lit matter 1 n
        read channel pair.1 pair.2 (i - 1) i (i + 1)
      sample true true - sample false true - sample true false := by
  have measure (lit matter : Bool) :
      (readQ channel (layers lit matter n).1 (layers lit matter n).2 i : ℝ) =
        read channel (lineHistory lit matter 1 n).1 (lineHistory lit matter 1 n).2
          (i - 1) i (i + 1) := by
    rw [as_read]
    exact congrArg (fun pair => read channel pair.1 pair.2 (i - 1) i (i + 1))
      (as_layers lit matter n)
  simp only [plane, Rat.cast_sub, measure]

/-- Sum the control-subtracted reading across the five planes centered on the slab. -/
def front (channel : Channel) (n : ℕ) : ℚ :=
  plane channel n (-2) + plane channel n (-1) + plane channel n 0 +
    plane channel n 1 + plane channel n 2

end RadiationPressure.Impulse.RationalSlab
