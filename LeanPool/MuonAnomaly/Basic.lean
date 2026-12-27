/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

/-!
# Muon anomaly model: declared inputs and the linear shift

Candidate model only. Claims only what is proved here.

The declared model is the linear density-coupling readout
`shift kappa eps = kappa * hvp * eps`, in units of `10^-11`,
where `hvp = 6931` (source paper Sec. 2.3) is the declared
lattice-QCD hadronic vacuum
polarization contribution, `kappa` is a dimensionless coupling,
and `eps` is a fractional substrate-density amplitude.  In the
source paper `kappa ~ 1` is an order-of-magnitude estimate tagged
[OPEN] and the local amplitude `eps` is assumed comparable to the
cosmological 2-5% amplitude; neither is derived there or here.
The C19 lattice foundation is Greg D. Partin's construction (the
19-point cubic lattice whose two sectors carry the Dirac
operator); the density selection between sectors and any value
of `kappa` extracted from it remain open.  Every theorem below
states what the declared linear form forces, and several state
what it cannot force: the shift sees only the product
`kappa * eps`, so no shift measurement alone identifies either
factor.

Provenance and licenses, kept separate.  The Lean proofs in
this project are original work written by Joe Bolle and Kai
(AI assistant), directed by Joe Bolle, and are licensed
Apache-2.0.  They are not copied from, and do not import, the
`DensitySectors.lean` Lean attachment associated with the
cited muon paper: that attachment concerns density-dependent
sector masses on Greg D. Partin's C19 lattice, and none of its
declarations are used here.  Partin's C19 construction is
background context only, credited above; no Partin code is in
this package, and sector selection and any `kappa` extracted
from it remain open.

Declared model and inputs versus reproduced analysis.  The
background paper, Joe Bolle, Muon g-2 as a Local Probe of
Universal Oscillation in the Superfluid Bubble Universe,
https://doi.org/10.5281/zenodo.24525372 (CC BY 4.0), declares
the model and the rounded inputs used here; the muon test
protocol, https://doi.org/10.5281/zenodo.24614179 (CC BY), is
background for the time-binned test.  Neither paper is
formalized as a whole, and neither paper's license is the
license of this Lean code.  What this project reproduces and
sharpens is only the arithmetic analysis of the declared
linear form: the paper's order-of-magnitude estimate
(Sec. 5.5, roughly 140 to 350 at `kappa ~ 1`) becomes exact
interval, forced-coupling, disjointness, and threshold
statements, with every amplitude hypothesis stated in the
theorem that uses it.
-/

namespace LeanPool.MuonAnomaly

public section

/-! ## Rational helpers -/

/-- Absolute value on `Rat` (Lean core has no `Rat` abs lemmas
in the form needed here). -/
@[expose] def absRat (x : Rat) : Rat := if 0 ≤ x then x else -x

theorem absRat_of_nonneg {x : Rat} (h : 0 ≤ x) : absRat x = x := by
  simp [absRat, h]

theorem absRat_of_neg {x : Rat} (h : ¬ 0 ≤ x) : absRat x = -x := by
  simp [absRat, h]

theorem absRat_nonneg (x : Rat) : 0 ≤ absRat x := by
  unfold absRat; split <;> grind

theorem le_absRat (x : Rat) : x ≤ absRat x := by
  unfold absRat; split <;> grind

theorem neg_le_absRat (x : Rat) : -x ≤ absRat x := by
  unfold absRat; split <;> grind

theorem absRat_neg (x : Rat) : absRat (-x) = absRat x := by
  unfold absRat; split <;> split <;> grind

theorem absRat_eq_zero_iff {x : Rat} : absRat x = 0 ↔ x = 0 := by
  unfold absRat; split <;> grind

theorem absRat_pos_of_ne {x : Rat} (h : x ≠ 0) : 0 < absRat x := by
  have h1 := absRat_nonneg x
  have h2 : absRat x ≠ 0 := by
    intro hz; exact h (absRat_eq_zero_iff.mp hz)
  grind

/-- Triangle inequality for `absRat`; used for every error and
fluctuation bound in this project. -/
theorem absRat_add_le (x y : Rat) :
    absRat (x + y) ≤ absRat x + absRat y := by
  unfold absRat
  split <;> split <;> split <;> grind

theorem absRat_sub_le (x y : Rat) :
    absRat (x - y) ≤ absRat x + absRat y := by
  have h := absRat_add_le x (-y)
  rw [absRat_neg] at h
  grind

/-- Reverse triangle inequality, in the form used to lower-bound
a difference of two shifts from below. -/
theorem absRat_sub_absRat_le (x y : Rat) :
    absRat x - absRat y ≤ absRat (x - y) := by
  have h := absRat_add_le (x - y) y
  grind

theorem absRat_mul (x y : Rat) :
    absRat (x * y) = absRat x * absRat y := by
  by_cases hx0 : x = 0
  · subst hx0; simp [absRat]
  by_cases hy0 : y = 0
  · subst hy0; simp [absRat]
  by_cases hx : 0 ≤ x <;> by_cases hy : 0 ≤ y
  · rw [absRat_of_nonneg hx, absRat_of_nonneg hy,
      absRat_of_nonneg (Rat.mul_nonneg hx hy)]
  · have hxy : ¬ 0 ≤ x * y := by
      intro h
      have hpos := Rat.mul_pos (show 0 < x by grind)
        (show 0 < -y by grind)
      grind
    rw [absRat_of_nonneg hx, absRat_of_neg hy, absRat_of_neg hxy]
    grind
  · have hxy : ¬ 0 ≤ x * y := by
      intro h
      have hpos := Rat.mul_pos (show 0 < -x by grind)
        (show 0 < y by grind)
      grind
    rw [absRat_of_neg hx, absRat_of_nonneg hy, absRat_of_neg hxy]
    grind
  · have hxy : 0 ≤ x * y := by
      have h := Rat.mul_nonneg (show (0 : Rat) ≤ -x by grind)
        (show (0 : Rat) ≤ -y by grind)
      grind
    rw [absRat_of_neg hx, absRat_of_neg hy, absRat_of_nonneg hxy]
    grind

/-- Product of two nonnegative-box quantities is monotone in
both factors.  This is the workhorse behind every interval
bound in the project. -/
theorem mul_le_mul_nonneg {a b c d : Rat}
    (hab : a ≤ b) (hcd : c ≤ d) (ha : 0 ≤ a) (hc : 0 ≤ c) :
    a * c ≤ b * d := by
  have h1 : a * c ≤ b * c :=
    Rat.mul_le_mul_of_nonneg_right hab hc
  have h2 : b * c ≤ b * d :=
    Rat.mul_le_mul_of_nonneg_left hcd (by grind)
  grind

theorem mul_lt_mul_nonneg {a b c d : Rat}
    (hab : a < b) (hcd : c ≤ d) (ha : 0 ≤ a) (hc : 0 < c) :
    a * c < b * d := by
  have h1 : a * c < b * c :=
    Rat.mul_lt_mul_of_pos_right hab hc
  have h2 : b * c ≤ b * d :=
    Rat.mul_le_mul_of_nonneg_left hcd (by grind)
  grind

/-- Cancelling a positive factor from an inequality. -/
theorem le_of_mul_le_mul_pos {a b c : Rat} (hc : 0 < c)
    (h : a * c ≤ b * c) : a ≤ b := by
  by_cases hab : a ≤ b
  · exact hab
  · exfalso
    have hlt : b * c < a * c :=
      Rat.mul_lt_mul_of_pos_right (by grind) hc
    grind

theorem lt_of_mul_lt_mul_pos {a b c : Rat} (hc : 0 < c)
    (h : a * c < b * c) : a < b := by
  by_cases hab : a < b
  · exact hab
  · exfalso
    have hle : b * c ≤ a * c :=
      Rat.mul_le_mul_of_nonneg_right (by grind) (by grind)
    grind

/-! ## Declared inputs (not derived) -/

/-- Declared lattice-QCD HVP contribution, `6931 × 10^-11`
(source paper Sec. 2.3).  Input, not derived here. -/
@[expose] def hvp : Rat := 6931

/-- Declared dispersive HVP contribution, `6845 × 10^-11`
(source paper Sec. 2.3).  Input, not derived here. -/
@[expose] def hvpDispersive : Rat := 6845

/-- Declared shift of the total Standard Model prediction when
the lattice HVP value was adopted, `223 × 10^-11` (source paper
Abstract and Sec. 2.5).  This is a total-prediction shift; the
two rounded HVP values above differ by only 86, an arithmetic
gap audited in `Overshoot.lean`. -/
@[expose] def methodGap : Rat := 223

/-- Declared residual, experiment minus lattice prediction,
`38 × 10^-11` (source paper Sec. 2.4). -/
@[expose] def residual : Rat := 38

/-- Declared residual uncertainty, `63 × 10^-11`, so the
declared residual is `38(63) × 10^-11` (source paper
Abstract and Sec. 2.4).  Input, not derived here. -/
@[expose] def residualErr : Rat := 63

/-- Declared Fermilab measurement `116592070.5 × 10^-11`
(source paper Abstract). -/
@[expose] def expValue : Rat := 1165920705 / 10

/-- Declared lattice-QCD prediction `116592033(62) × 10^-11`
(source paper Abstract and Sec. 2.4).  Input, not derived
here; the rounded difference from `expValue` is 37.5, half a
unit below the declared rounded residual 38. -/
@[expose] def latticePred : Rat := 116592033

/-- Lower end of the declared amplitude box, 2%: the
cosmological oscillation amplitude range declared in the
source paper (Secs. 3.4 and 5.5), assumed comparable locally
there and here.  The local amplitude is not predicted. -/
@[expose] def epsLo : Rat := 1 / 50

/-- Upper end of the declared amplitude box, 5% (source
paper Secs. 3.4 and 5.5).  Assumed, not predicted. -/
@[expose] def epsHi : Rat := 1 / 20

/-- Declared muon-to-electron mass ratio, 206.77 (source
paper Secs. 4.2 and 5.4).  Input, not derived here. -/
@[expose] def massRatio : Rat := 20677 / 100

/-- Declared rounded mass-squared scaling factor, 42754,
the paper's rounding of `206.77^2` (source paper Sec. 5.4).
The scaling law itself is a declared model assumption, not
derived here; electron results are conditional on it. -/
@[expose] def massFactor : Rat := 42754

theorem hvp_pos : 0 < hvp := by decide

theorem epsLo_pos : 0 < epsLo := by unfold epsLo; grind

theorem epsLo_lt_epsHi : epsLo < epsHi := by unfold epsLo epsHi; grind

theorem residual_pos : 0 < residual := by unfold residual; grind

theorem residual_lt_residualErr : residual < residualErr := by
  unfold residual residualErr; grind

/-! ## The linear shift model -/

/-- Declared linear shift `delta_a = kappa * HVP * eps`, in
`10^-11`.  `kappa` is the underived coupling and `eps` the
fractional density amplitude; both are inputs. -/
@[expose] def shift (kappa eps : Rat) : Rat := kappa * hvp * eps

/-- The product the shift actually sees.  Every identifiability
obstruction in this project is the statement that the model
depends on `kappa` and `eps` only through this product. -/
@[expose] def couplingProduct (kappa eps : Rat) : Rat :=
  kappa * eps

theorem shift_eq_hvp_mul_product (kappa eps : Rat) :
    shift kappa eps = hvp * couplingProduct kappa eps := by
  simp [shift, couplingProduct, hvp]; grind

theorem shift_zero_kappa (eps : Rat) : shift 0 eps = 0 := by
  simp [shift]

theorem shift_zero_eps (kappa : Rat) : shift kappa 0 = 0 := by
  simp [shift]

/-- The shift vanishes exactly when a factor vanishes: a nonzero
offset in this model needs both a derived nonzero `kappa` and a
nonzero local amplitude.  Neither is supplied yet. -/
theorem shift_eq_zero_iff {kappa eps : Rat} :
    shift kappa eps = 0 ↔ kappa = 0 ∨ eps = 0 := by
  constructor
  · intro h
    by_cases hk : kappa = 0
    · exact Or.inl hk
    · right
      by_cases he : eps = 0
      · exact he
      · exfalso
        simp [shift, hvp] at h
        grind
  · rintro (rfl | rfl)
    · exact shift_zero_kappa eps
    · exact shift_zero_eps kappa

theorem shift_pos {kappa eps : Rat}
    (hk : 0 < kappa) (he : 0 < eps) : 0 < shift kappa eps := by
  unfold shift hvp
  exact Rat.mul_pos (Rat.mul_pos hk (by decide)) he

theorem shift_neg_of_eps_neg {kappa eps : Rat}
    (hk : 0 < kappa) (he : eps < 0) : shift kappa eps < 0 := by
  have h := shift_pos hk (show 0 < -eps by grind)
  simp [shift] at h ⊢; grind

theorem shift_neg_of_kappa_neg {kappa eps : Rat}
    (hk : kappa < 0) (he : 0 < eps) : shift kappa eps < 0 := by
  have h := shift_pos (show 0 < -kappa by grind) he
  simp [shift] at h ⊢; grind

/-- Sign of the shift is the sign of the product: a negative
residual with a positive amplitude would force `kappa < 0`,
against the order-unity positive estimate. -/
theorem shift_sign_iff {kappa eps : Rat} (he : 0 < eps) :
    (0 < shift kappa eps ↔ 0 < kappa)
      ∧ (shift kappa eps < 0 ↔ kappa < 0)
      ∧ (shift kappa eps = 0 ↔ kappa = 0) := by
  refine ⟨⟨fun h => ?_, fun hk => shift_pos hk he⟩,
    ⟨fun h => ?_, fun hk => shift_neg_of_kappa_neg hk he⟩,
    ⟨fun h => ?_, fun hk => by rw [hk]; exact shift_zero_kappa eps⟩⟩
  · by_cases hk : 0 < kappa
    · exact hk
    · exfalso
      by_cases hk0 : kappa = 0
      · rw [hk0] at h; simp [shift] at h
      · have hneg : kappa < 0 := by grind [Rat.le_total]
        have := shift_neg_of_kappa_neg hneg he
        grind
  · by_cases hk : kappa < 0
    · exact hk
    · exfalso
      by_cases hk0 : kappa = 0
      · rw [hk0] at h; simp [shift] at h
      · have hpos : 0 < kappa := by grind [Rat.le_total]
        have := shift_pos hpos he
        grind
  · rcases shift_eq_zero_iff.mp h with hk | he0
    · exact hk
    · grind

theorem shift_mono_eps {kappa e1 e2 : Rat}
    (hk : 0 ≤ kappa) (h : e1 ≤ e2) :
    shift kappa e1 ≤ shift kappa e2 := by
  unfold shift hvp
  have hc : 0 ≤ kappa * 6931 := Rat.mul_nonneg hk (by decide)
  exact Rat.mul_le_mul_of_nonneg_left h hc

theorem shift_strictMono_eps {kappa e1 e2 : Rat}
    (hk : 0 < kappa) (h : e1 < e2) :
    shift kappa e1 < shift kappa e2 := by
  unfold shift hvp
  have hc : 0 < kappa * 6931 := Rat.mul_pos hk (by decide)
  exact Rat.mul_lt_mul_of_pos_left h hc

theorem shift_mono_kappa {k1 k2 eps : Rat}
    (he : 0 ≤ eps) (h : k1 ≤ k2) :
    shift k1 eps ≤ shift k2 eps := by
  unfold shift hvp
  have h1 : k1 * 6931 ≤ k2 * 6931 :=
    Rat.mul_le_mul_of_nonneg_right h (by decide)
  exact Rat.mul_le_mul_of_nonneg_right h1 he

theorem shift_strictMono_kappa {k1 k2 eps : Rat}
    (he : 0 < eps) (h : k1 < k2) :
    shift k1 eps < shift k2 eps := by
  unfold shift hvp
  have h1 : k1 * 6931 < k2 * 6931 :=
    Rat.mul_lt_mul_of_pos_right h (by decide)
  exact Rat.mul_lt_mul_of_pos_right h1 he

/-- Exact sensitivity to `kappa`: changing `kappa` by `d` at
fixed amplitude moves the shift by `d * HVP * eps`.  At the
declared amplitude box this slope is 138.62 to 346.55 per unit
`kappa`, which is why the residual pins `kappa` so tightly. -/
theorem shift_kappa_sensitivity (kappa d eps : Rat) :
    shift (kappa + d) eps - shift kappa eps
      = d * hvp * eps := by
  simp [shift]; grind

/-- Exact sensitivity to `eps`: changing the amplitude by `d`
at fixed coupling moves the shift by `kappa * HVP * d`; at
`kappa = 1` a one-percentage-point amplitude error is a
69.31 × 10^-11 shift error, larger than the residual itself. -/
theorem shift_eps_sensitivity (kappa eps d : Rat) :
    shift kappa (eps + d) - shift kappa eps
      = kappa * hvp * d := by
  simp [shift]; grind

theorem shift_add_eps (kappa e1 e2 : Rat) :
    shift kappa (e1 + e2) = shift kappa e1 + shift kappa e2 := by
  simp [shift]; grind

theorem shift_add_kappa (k1 k2 eps : Rat) :
    shift (k1 + k2) eps = shift k1 eps + shift k2 eps := by
  simp [shift]; grind

theorem shift_neg_eps (kappa eps : Rat) :
    shift kappa (-eps) = -shift kappa eps := by
  simp [shift]; grind

theorem shift_neg_kappa (kappa eps : Rat) :
    shift (-kappa) eps = -shift kappa eps := by
  simp [shift]; grind

theorem shift_scale_kappa (c kappa eps : Rat) :
    shift (c * kappa) eps = c * shift kappa eps := by
  simp [shift]; grind

theorem shift_scale_eps (c kappa eps : Rat) :
    shift kappa (c * eps) = c * shift kappa eps := by
  simp [shift]; grind

/-- Rescaling invariance: trading `kappa` against `eps` at
fixed product changes nothing observable in this model.  A
derivation of `kappa` and a prediction of `eps` are therefore
separate obligations; the residual constrains only the pair. -/
theorem shift_rescale_invariant {c kappa eps : Rat} (hc : c ≠ 0) :
    shift (c * kappa) (eps / c) = shift kappa eps := by
  simp [shift, hvp]; grind

/-- Equal shifts at a common nonzero amplitude force equal
couplings: with `eps` independently pinned, `kappa` is
identified exactly, with no interval slack. -/
theorem kappa_eq_of_shift_eq {k1 k2 eps : Rat} (he : eps ≠ 0)
    (h : shift k1 eps = shift k2 eps) : k1 = k2 := by
  simp [shift, hvp] at h; grind

theorem eps_eq_of_shift_eq {kappa e1 e2 : Rat} (hk : kappa ≠ 0)
    (h : shift kappa e1 = shift kappa e2) : e1 = e2 := by
  simp [shift, hvp] at h; grind

/-- Anti-fitting fence: for any target shift and any nonzero
amplitude there is a `kappa` hitting the target exactly, and
for any target and any nonzero coupling there is an amplitude
hitting it.  Matching the residual by choosing `kappa` (or
`eps`) after the fact therefore carries no evidence; only an
independently derived value landing in the forced interval
would. -/
theorem any_target_reachable (target eps kappa : Rat)
    (he : eps ≠ 0) (hk : kappa ≠ 0) :
    shift (target / (hvp * eps)) eps = target
      ∧ shift kappa (target / (hvp * kappa)) = target := by
  constructor <;> simp [shift, hvp] <;> grind


/-- A quotient of a nonnegative by a positive is nonnegative. -/
theorem div_nonneg_of_nonneg {a b : Rat}
    (ha : 0 ≤ a) (hb : 0 < b) : 0 ≤ a / b := by
  by_cases hn : 0 ≤ a / b
  · exact hn
  · exfalso
    have hneg : a / b < 0 := by grind [Rat.le_total]
    have hpos : (0 : Rat) < -(a / b) := by grind
    have hm := Rat.mul_pos hpos hb
    have hb0 : b ≠ 0 := by
      intro h; rw [h] at hb; exact Rat.lt_irrefl hb
    have he : a / b * b = a := by grind
    have he2 : -(a / b) * b = -a := by
      have h1 : -(a / b) * b = -(a / b * b) := by grind
      rw [h1, he]
    rw [he2] at hm
    grind

theorem div_pos_of_pos {a b : Rat}
    (ha : 0 < a) (hb : 0 < b) : 0 < a / b := by
  have h1 := div_nonneg_of_nonneg (Rat.le_of_lt ha) hb
  by_cases h0 : a / b = 0
  · exfalso
    have hb0 : b ≠ 0 := by
      intro h; rw [h] at hb; exact Rat.lt_irrefl hb
    have he : a / b * b = a := by grind
    have ha0 : a = 0 := by rw [← he, h0]; simp
    rw [ha0] at ha
    exact Rat.lt_irrefl ha
  · exact Rat.lt_of_le_of_ne h1 (fun h => h0 h.symm)

/-- The coupling forced by a target at a given amplitude, as a
function.  `Overshoot.lean` evaluates it on the declared box. -/
@[expose] def kappaFor (target eps : Rat) : Rat :=
  target / (hvp * eps)

/-- The amplitude forced by a target at a given coupling. -/
@[expose] def epsFor (target kappa : Rat) : Rat :=
  target / (hvp * kappa)

theorem shift_kappaFor {target eps : Rat} (he : eps ≠ 0) :
    shift (kappaFor target eps) eps = target := by
  simp [shift, kappaFor, hvp]; grind

theorem shift_epsFor {target kappa : Rat} (hk : kappa ≠ 0) :
    shift kappa (epsFor target kappa) = target := by
  simp [shift, epsFor, hvp]; grind

theorem kappaFor_eq_of_shift_eq {kappa target eps : Rat}
    (he : eps ≠ 0) (h : shift kappa eps = target) :
    kappa = kappaFor target eps := by
  have h2 := shift_kappaFor (target := target) he
  exact kappa_eq_of_shift_eq he (by rw [h, h2])

theorem epsFor_eq_of_shift_eq {kappa target eps : Rat}
    (hk : kappa ≠ 0) (h : shift kappa eps = target) :
    eps = epsFor target kappa := by
  have h2 := shift_epsFor (target := target) hk
  exact eps_eq_of_shift_eq hk (by rw [h, h2])

/-- `kappaFor` is antitone in the amplitude for a positive
target: the larger the assumed local amplitude, the smaller
the coupling the residual allows.  This tradeoff is the whole
content of the forced interval. -/
theorem kappaFor_antitone {target e1 e2 : Rat}
    (ht : 0 < target) (h1 : 0 < e1) (h : e1 ≤ e2) :
    kappaFor target e2 ≤ kappaFor target e1 := by
  unfold kappaFor hvp
  have he2 : (0 : Rat) < e2 := by grind
  by_cases hlt : target / (6931 * e2) < target / (6931 * e1)
  · grind
  · by_cases heq : target / (6931 * e2) = target / (6931 * e1)
    · grind
    · exfalso
      have hgt : target / (6931 * e1) < target / (6931 * e2) := by
        grind [Rat.le_total]
      have m1 : target / (6931 * e1) * (6931 * e1)
          < target / (6931 * e2) * (6931 * e1) :=
        Rat.mul_lt_mul_of_pos_right hgt
          (Rat.mul_pos (by decide) h1)
      have hnn : 0 ≤ target / (6931 * e2) :=
        div_nonneg_of_nonneg (by grind)
          (Rat.mul_pos (by decide) he2)
      have m2 : target / (6931 * e2) * (6931 * e1)
          ≤ target / (6931 * e2) * (6931 * e2) :=
        Rat.mul_le_mul_of_nonneg_left
          (Rat.mul_le_mul_of_nonneg_left h (by decide)) hnn
      have id1 : target / (6931 * e1) * (6931 * e1) = target := by
        grind
      have id2 : target / (6931 * e2) * (6931 * e2) = target := by
        grind
      rw [id1] at m1
      rw [id2] at m2
      grind

theorem kappaFor_mono_target {t1 t2 eps : Rat}
    (he : 0 < eps) (h : t1 ≤ t2) :
    kappaFor t1 eps ≤ kappaFor t2 eps := by
  unfold kappaFor hvp
  apply le_of_mul_le_mul_pos (c := 6931 * eps)
    (Rat.mul_pos (by decide) he)
  have e1 : t1 / (6931 * eps) * (6931 * eps) = t1 := by grind
  have e2 : t2 / (6931 * eps) * (6931 * eps) = t2 := by grind
  rw [e1, e2]; exact h

end

end LeanPool.MuonAnomaly
