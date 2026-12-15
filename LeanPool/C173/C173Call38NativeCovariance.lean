/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173NativeHarmonicModeLaw
public import LeanPool.C173.C173Call38Projectors
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Native projected time covariance for the actual two-graph pair
The deterministic cast/eigen and literal transformed-state identities are
listed as premises of the time-law adapter, not silently assumed for arbitrary graphs.
-/
@[expose] public section

noncomputable section
open Matrix MeasureTheory ProbabilityTheory Set
open scoped BigOperators NNReal

namespace C173.Call38

/-- The real stiffness of the literal 16-site graph table. -/
def pairStiffness (G : PairGraph) (α κ : ℝ) : Matrix Site Site ℝ :=
  fun i j ↦ (α+6*κ)*(diag i j : ℝ)-κ*(A G i j : ℝ)

/-- Column of the actual dark projector: true selects the +2 adjacency
space (rate α+4κ), false the -2 space (rate α+8κ). -/
def darkColumn (G : PairGraph) (b : Bool) (i j : Site) : ℝ :=
  (if b then (Pplus G j i : ℝ) else (Pminus G j i : ℝ))/16

/-- The two physical rates of the dark eigenmodes. -/
def darkRate (α κ : ℝ) (b : Bool) : ℝ := if b then α+4*κ else α+8*κ

/-- The scaled dot products supplied by the explicit checked table products
after embedding the integer sums into ℝ. -/
def darkGram (G : PairGraph) (b c : Bool) (i j : Site) : ℝ :=
  if b=c then darkColumn G b j i else 0

/-- Literal full-state dark projection before applying either power of K. -/
def darkState (x : Site → ℝ) (i : Site) : ℝ := x i - (∑ j, x j)/16

/-- A transformed dark leg: a=0 denotes the identity and a=1 the actual
stiffness application. -/
def literalDarkLeg (G : PairGraph) (α κ : ℝ) (a : Fin 2)
    (x : Site → ℝ) (i : Site) : ℝ :=
  ((pairStiffness G α κ)^a.val *ᵥ darkState x) i

/-- Eq.24's scalar spectral weight T λ^(a+b−1) exp(−λ|s−t|), written
with division by the positive physical rate, not an inverse matrix. -/
def temporal (T rate s t : ℝ) (a b : Fin 2) : ℝ :=
  (T/rate)*rate^a.val*rate^b.val*Real.exp (-rate*|t-s|)

/-- The physical joint covariance entry from the checked integer projectors. -/
def darkCovEntry (G : PairGraph) (α κ T s t : ℝ) (a b : Fin 2) (i j : Site) : ℝ :=
  temporal T (darkRate α κ true) s t a b * darkColumn G true j i +
  temporal T (darkRate α κ false) s t a b * darkColumn G false j i

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Narrow native adapter: attach the checked eigenmode readback to two
actual dark columns (including at coincident times). No Gaussian
reconstruction, interpolation or artificial state model. -/
theorem native_dark_column_covariance (G : PairGraph) {α κ T : ℝ}
    (hK : (pairStiffness G α κ).PosDef) (hα : 0 < α) (hκ : 0 ≤ κ) (hT : 0 < T)
    (path : GibbsQuarticPath P (pairStiffness G α κ) 0 0 T)
    (hind : path.InitialNoiseIndependent) {H : ℝ≥0} (hH : 0 < H)
    (hEig : ∀ b i, pairStiffness G α κ *ᵥ darkColumn G b i =
       darkRate α κ b • darkColumn G b i)
    (hGram : ∀ b c i j, darkColumn G b i ⬝ᵥ darkColumn G c j = darkGram G b c i j)
    (b c : Bool) (i j : Site) {s t : ℝ}
    (hs : s ∈ Icc 0 (H : ℝ)) (ht : t ∈ Icc 0 (H : ℝ)) :
    cov[fun w ↦ Call27.linearMode (darkColumn G b i) (path.state s w),
        fun w ↦ Call27.linearMode (darkColumn G c j) (path.state t w); P] =
      (T/darkRate α κ c)*darkGram G b c i j*Real.exp (-(darkRate α κ c)*|t-s|) := by
  let v : Bool → Site → ℝ := fun z ↦ if z then darkColumn G b i else darkColumn G c j
  let rate : Bool → ℝ := fun z ↦ if z then darkRate α κ b else darkRate α κ c
  let time : Bool → ℝ := fun z ↦ if z then s else t
  have hv (z : Bool) : pairStiffness G α κ *ᵥ v z = rate z • v z := by
    cases z with
    | false => simpa [v, rate] using hEig c j
    | true => simpa [v, rate] using hEig b i
  have hr₀ (z : Bool) : 0 < darkRate α κ z := by
    cases z
    · change 0 < α + 8 * κ
      positivity
    · change 0 < α + 4 * κ
      positivity
  have hr (z : Bool) : 0 < rate z := by cases z <;> simp [rate, hr₀]
  have htime (z : Bool) : time z ∈ Icc 0 (H : ℝ) := by
    cases z <;> simp [time,hs,ht]
  have he := native_harmonic_mode_covariance_eval (pairStiffness G α κ) hK hT path hind
    hH v rate time hv hr htime true false
  simpa [harmonicModeCovariance,v,rate,time,hGram] using he

/-- The transformed readout and covariance can be glued without extra
moments beyond the native Gaussian modes. This lemma is bilinearity only;
in the physical caller f±, g± are dark-column evaluations and coefficients
are the two corresponding positive rates raised to a,b. -/
theorem two_dark_modes_covariance
    (fPlus fMinus gPlus gMinus : Ω → ℝ) (lPlus lMinus rPlus rMinus : ℝ)
    (hfPlus : MemLp fPlus 2 P) (hfMinus : MemLp fMinus 2 P)
    (hgPlus : MemLp gPlus 2 P) (hgMinus : MemLp gMinus 2 P)
    (hz₁ : cov[fPlus, gMinus; P] = 0) (hz₂ : cov[fMinus, gPlus; P] = 0) :
    cov[(fun w ↦ lPlus * fPlus w) + (fun w ↦ lMinus * fMinus w),
      (fun w ↦ rPlus * gPlus w) + (fun w ↦ rMinus * gMinus w);P] =
      lPlus*rPlus*cov[fPlus,gPlus;P] + lMinus*rMinus*cov[fMinus,gMinus;P] := by
  have hLfPlus := hfPlus.const_mul lPlus
  have hLfMinus := hfMinus.const_mul lMinus
  have hRgPlus := hgPlus.const_mul rPlus
  have hRgMinus := hgMinus.const_mul rMinus
  rw [covariance_add_left hLfPlus hLfMinus (hRgPlus.add hRgMinus),
    covariance_add_right hLfPlus hRgPlus hRgMinus, covariance_add_right hLfMinus hRgPlus hRgMinus]
  simp only [covariance_const_mul_left,covariance_const_mul_right,hz₁,hz₂,mul_zero]
  ring

/-- The literal transformed legs have the printed dark covariance once the
real-cast table identities and the deterministic transformed-state readback
are attached. The four MemLp facts are available from the very same
native modal Gaussian block, not assumptions of a modified Gaussian model. -/
theorem native_transformed_dark_covariance (G : PairGraph) {α κ T : ℝ}
    (hK : (pairStiffness G α κ).PosDef) (hα : 0 < α) (hκ : 0 ≤ κ) (hT : 0 < T)
    (path : GibbsQuarticPath P (pairStiffness G α κ) 0 0 T)
    (hind : path.InitialNoiseIndependent) {H : ℝ≥0} (hH : 0 < H)
    (hEig : ∀ q i, pairStiffness G α κ *ᵥ darkColumn G q i =
       darkRate α κ q • darkColumn G q i)
    (hGram : ∀ q r i j, darkColumn G q i ⬝ᵥ darkColumn G r j = darkGram G q r i j)
    (hBind : ∀ a i x, literalDarkLeg G α κ a x i =
       darkRate α κ true ^ a.val * Call27.linearMode (darkColumn G true i) x +
       darkRate α κ false ^ a.val * Call27.linearMode (darkColumn G false i) x)
    (hMom : ∀ q i s, s ∈ Icc 0 (H : ℝ) →
       MemLp (fun w ↦ Call27.linearMode (darkColumn G q i) (path.state s w)) 2 P)
    (a b : Fin 2) (i j : Site) {s t : ℝ}
    (hs : s ∈ Icc 0 (H : ℝ)) (ht : t ∈ Icc 0 (H : ℝ)) :
    cov[fun w ↦ literalDarkLeg G α κ a (path.state s w) i,
        fun w ↦ literalDarkLeg G α κ b (path.state t w) j;P] =
      darkCovEntry G α κ T s t a b i j := by
  let X (q : Bool) : Ω → ℝ := fun w ↦ Call27.linearMode (darkColumn G q i) (path.state s w)
  let Y (q : Bool) : Ω → ℝ := fun w ↦ Call27.linearMode (darkColumn G q j) (path.state t w)
  have hC (q r : Bool) : cov[X q,Y r;P] =
       (T/darkRate α κ r)*darkGram G q r i j*Real.exp (-(darkRate α κ r)*|t-s|) :=
    native_dark_column_covariance G hK hα hκ hT path hind hH hEig hGram q r i j hs ht
  have hz₁ : cov[X true,Y false;P] = 0 := by rw [hC]; simp [darkGram]
  have hz₂ : cov[X false,Y true;P] = 0 := by rw [hC]; simp [darkGram]
  have h₁ : (fun w ↦ literalDarkLeg G α κ a (path.state s w) i) =
      (fun w ↦ darkRate α κ true ^ a.val * X true w) +
      (fun w ↦ darkRate α κ false ^ a.val * X false w) := by
    funext w
    exact hBind a i (path.state s w)
  have h₂ : (fun w ↦ literalDarkLeg G α κ b (path.state t w) j) =
      (fun w ↦ darkRate α κ true ^ b.val * Y true w) +
      (fun w ↦ darkRate α κ false ^ b.val * Y false w) := by
    funext w
    exact hBind b j (path.state t w)
  rw [h₁,h₂,two_dark_modes_covariance _ _ _ _ _ _ _ _
    (hMom true i s hs) (hMom false i s hs)
    (hMom true j t ht) (hMom false j t ht) hz₁ hz₂,
    hC,hC]
  simp only [darkCovEntry,darkGram,temporal,ite_true]
  ring


end C173.Call38
