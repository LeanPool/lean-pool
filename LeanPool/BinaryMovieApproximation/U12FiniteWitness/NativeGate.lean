/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
import Mathlib.Combinatorics.Enumerative.Composition
public import LeanPool.BinaryMovieApproximation.A62U12.ZZZZzzzzznWordRival
public import LeanPool.BinaryMovieApproximation.A62U12.ZZZZzzzzzeNativeWords

/-! The generic measured first-color exit kernel uses the killed matrix of a
finite rival. For the original S2 word machine this matrix is the appropriate
restriction of its very same native silent clock. This identifies the
chronological measured, rather than ideal or surrogate, complete-visit law. -/

@[expose] public section
noncomputable section


namespace U12FiniteWitness
open A62U12.Ideal A62U12.Flow A62U12.Path A62U12.Physical A62U12.Palm
  A62U12.Family A62U12.Bridge A62U12.Accuracy A62U12.Mark
open Matrix NormedSpace MeasureTheory Set
open scoped Matrix.Norms.Operator ENNReal

section Restriction
variable {Y : Type*} [Fintype Y] [DecidableEq Y] (d : Y → Bool)
  (M : Mat Y) (N : Mat (Inside d))
  (entries : ∀ i j : Inside d, N i j = M i j)
  (outside : ∀ (i : Inside d) (j : Y), d j = false → M i j = 0)

include entries outside in
private theorem restriction_pow (n : ℕ) (i j : Inside d) :
    (N ^ n) i j = (M ^ n) i j := by
  induction n generalizing i j with
  | zero =>
    simp [Matrix.one_apply, Subtype.ext_iff]
  | succ n ih =>
    simp only [pow_succ', Matrix.mul_apply, entries, ih]
    rw [← palette_sum d (fun z => M i z * (M ^ n) z j)]
    have hz : (∑ z : Y, if d z then 0 else M i z * (M ^ n) z j) = 0 := by
      apply Finset.sum_eq_zero
      intro z _
      cases h : d z <;> simp [h, outside i z]
    rw [hz, add_zero]

include entries outside in
private theorem restriction_exp (i j : Inside d) : exp N i j = exp M i j := by
  have hn := Pi.hasSum.mp (Pi.hasSum.mp (exp_series_hasSum_exp' (𝕂 := ℝ) N) i) j
  have hm := Pi.hasSum.mp (Pi.hasSum.mp (exp_series_hasSum_exp' (𝕂 := ℝ) M) (i : Y)) (j : Y)
  refine hn.tsum_eq.symm.trans (Eq.trans (tsum_congr ?_) hm.tsum_eq)
  intro n
  exact congrArg (fun z : ℝ => (n.factorial : ℝ)⁻¹ * z)
    (restriction_pow d M N entries outside n i j)
end Restriction

section Machine
variable {W M L : Type*} [Fintype W] [DecidableEq W] [Fintype M] [DecidableEq M]
  [Fintype L] [DecidableEq L] {X : M → L → Type*}
  [∀ m l, Fintype (X m l)] [∀ m l, DecidableEq (X m l)]
  (A : Machine W M L X) (C : Rival (Site A)) (c : W → Bool)
  (rate : C.rate = physical A)
  (alt : ∀ w w', c w = c w' → A.reg w w' = 0)

local notation "d" => fun z : Site A => c (Prod.fst (Sigma.fst z))

private theorem silent_off (t : ℝ) (x y : Site A) (h : x.1 ≠ y.1) :
    exp (t • Sblock A) x y = 0 := by
  rw [silent_semigroup]
  exact blockDiagonal'_apply_ne _ _ _ h

include rate alt in
private theorem native_density (s : ℝ) (x : Inside d) (y : Site A) :
    escapeK C d s x y =
      silent A s (hazardVec A) x * A.reg x.val.1.1 y.1.1 * A.entry y.1.1 y.1.2 y.2 := by
  classical
  by_cases hc : d y = true
  · rw [escape_same C d s x y hc, alt x.val.1.1 y.1.1 (x.property.trans hc.symm),
      mul_zero, zero_mul]
  · have hy : d y = false := by cases he : d y <;> simp_all
    have sector (i j : Inside d) : killedQ (priorPass C d) i j = Sblock A i j := by
      change (priorPass C d).q i j - (if i = j then loss (priorPass C d) i else 0) = _
      rw [show loss (priorPass C d) i = exits C i from color_loss ..]
      change C.rate i j - (if i = j then exits C i else 0) = _
      rw [show (if i = j then exits C i else 0) =
          (if (i : Site A) = (j : Site A) then exits C i else 0) by simp [Subtype.ext_iff]]
      rw [← generator_entry C]
      have hfull : generatorQ C = full A := by
        apply Matrix.ext
        intro p q
        rw [generator_entry]
        simp only [full, exits, rate]
      rw [hfull, full_split, Matrix.add_apply]
      simp [Eblock, cross, alt i.val.1.1 j.val.1.1 (i.property.trans j.property.symm)]
    have out (i : Inside d) (j : Site A) (hj : d j = false) :
        (s • Sblock A) i j = 0 := by
      have neq : (i : Site A).1 ≠ j.1 := by
        intro h
        have v : d (i : Site A) = d j := congrArg (fun w : W × L => c w.1) h
        rw [i.property, hj] at v
        contradiction
      change s * Sblock A i j = 0
      rw [Sblock, blockDiagonal'_apply_ne _ _ _ neq, mul_zero]
    have semigroup (i j : Inside d) :
        liveK C d s i j = exp (s • Sblock A) i j := by
      unfold liveK propM
      exact restriction_exp d (s • Sblock A) (s • killedQ (priorPass C d))
        (fun a b => congrArg (fun z : ℝ => s * z) (sector a b)) out i j
    have cross_rate (j : Inside d) : C.rate j y = cross A j y := by
      rw [rate, physical]
      have neq : y.1 ≠ (j : Site A).1 := by
        intro h
        have v : d y = d (j : Site A) := congrArg (fun w : W × L => c w.1) h
        rw [hy, j.property] at v
        contradiction
      simp [A62U12.Physical.inner, baseInner, neq]
    have hterm (j : Inside d) :
        liveK C d s x j * (if d y then 0 else C.rate j y) =
        exp (s • Sblock A) x j * hazardVec A j * A.reg x.val.1.1 y.1.1 *
          A.entry y.1.1 y.1.2 y.2 := by
      simp only [ite_eq_right hc, semigroup, cross_rate]
      by_cases h : (x : Site A).1 = (j : Site A).1
      · rw [show x.val.1.1 = j.val.1.1 from congrArg Prod.fst h]
        simp only [cross, hazardVec]
        ring
      · rw [silent_off A s x j h]
        simp
    have sum_eq :
        (∑ j : Inside d, exp (s • Sblock A) x j * hazardVec A j) =
          ∑ z : Site A, exp (s • Sblock A) x z * hazardVec A z := by
      rw [← palette_sum d (fun z => exp (s • Sblock A) x z * hazardVec A z)]
      have term (z : Site A) :
          (if d z then 0 else exp (s • Sblock A) x z * hazardVec A z) = 0 := by
        cases hz : d z with
        | true => simp
        | false =>
          have h : (x : Site A).1 ≠ z.1 := by
            intro h
            have v : d (x : Site A) = d z := congrArg (fun w : W × L => c w.1) h
            rw [x.property, hz] at v
            contradiction
          simp [silent_off A s x z h]
      simp [term]
    unfold escapeK silent testM
    simp_rw [hterm]
    rw [← Finset.sum_mul, ← Finset.sum_mul, sum_eq]
end Machine

section Word
variable (k : ℕ) {a : ℝ} (u : (b : Bool) → Design (alphabet k b) a)
  (J B : ℕ) (ha : 0 < a) (G : ∀ i, Guarantees B J (u i).D (u i).g a)
  (cal : ∀ c j, target (u c).g j = unif (alphabet k c))
local notation "Wm" => wordMachine k u J B ha G cal
local notation "Col" => fun z : Site Wm => Prod.fst (Prod.fst (Sigma.fst z))

/-- For the actual S2 finite word rival, the complete visit from the pinned
microstate uses exactly the native silent clock, register transition and new
entry kernel, jointly in its duration and revealed microstate. -/
theorem word_escape_density (hB : 0 < B) (nm : (∑ x, rho Wm x) = 1) (s : ℝ)
    (x : Inside Col) (y : Site Wm) :
    escapeK (wordRival k u J B ha G cal hB nm) Col s x y =
      silent Wm s (hazardVec Wm) x * (Wm).reg x.val.1.1 y.1.1 *
        (Wm).entry y.1.1 y.1.2 y.2 := by
  apply native_density Wm (wordRival k u J B ha G cal hB nm) Prod.fst rfl
  intro w w' eq
  apply le_antisymm _ ((Wm).reg0 w w')
  exact le_of_not_gt fun p => (opposite_support (appendPerm (2*k+1) (Word k)) J w w').mp p eq.symm

open scoped Classical in
/-- Native measured complete-duration and successor law, including arbitrary
measurable continuation on the restarted movie of the same physical rival. -/
theorem word_stopped_gate (hB : 0 < B) (nm : (∑ x, rho Wm x) = 1)
    [MeasurableSpace (Site Wm)] [MeasurableSingletonClass (Site Wm)]
    (P : Measure (RegularPath (Site Wm))) [IsProbabilityMeasure P]
    (law : hiddenLaw (rivalSkeleton (wordRival k u J B ha G cal hB nm)) (P.map Subtype.val))
    (T : ℝ) (hT : 0 ≤ T) (x : Inside Col) (y : Site Wm)
    {E : Set ℝ} (mE : MeasurableSet E)
    {F : Set (Icc 0 T → Bool × Site Wm)} (mF : MeasurableSet F) :
    (pinned (wordRival k u J B ha G cal hB nm) P 0 (x : Site Wm)).map (emitted Col T x)
      (caught T x y E ∩ F) =
    ∫⁻ s in Ioo 0 T, if s ∈ E then
      ENNReal.ofReal (silent Wm s (hazardVec Wm) x * (Wm).reg x.val.1.1 y.1.1 *
        (Wm).entry y.1.1 y.1.2 y.2) * pinned (wordRival k u J B ha G cal hB nm) P s y
          (restarted Col T x s ⁻¹' F)
      else 0 := by
  classical
  simpa only [word_escape_density k u J B ha G cal hB nm]
    using stopped_regeneration (wordRival k u J B ha G cal hB nm) Col P law T hT x y mE mF

private theorem same_colour_register (w v : Reg k) (e : w.1 = v.1) :
    (Wm).reg w v = 0 :=
  le_antisymm (le_of_not_gt fun p =>
    (opposite_support (appendPerm (2*k+1) (Word k)) J w v).mp p e.symm)
    ((Wm).reg0 w v)

private theorem escape_in_colour (hB : 0 < B) (nm : (∑ x, rho Wm x) = 1)
    (b : Bool) (s : ℝ) (x : Inside (region Col b)) (y : Site Wm) :
    escapeK (wordRival k u J B ha G cal hB nm) (region Col b) s x y =
      silent Wm s (hazardVec Wm) x * (Wm).reg x.val.1.1 y.1.1 *
        (Wm).entry y.1.1 y.1.2 y.2 := by
  apply native_density Wm (wordRival k u J B ha G cal hB nm)
    (fun w => decide (w.1 = b)) rfl
  intro w v eq
  apply same_colour_register k u J B ha G cal
  have hd : (w.1 = b) ↔ (v.1 = b) := decide_eq_decide.mp eq
  cases b <;> cases hw : w.1 <;> cases hv : v.1 <;> simp_all

open scoped Classical in
private def bandIntegral (q : Band) (f : ℝ → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ r in Ioc 0 q.1, if r ∈ q.2 then f r else 0

open scoped Classical in
private theorem bandMeas (q : Band) (hq : MeasurableSet q.2)
    {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    Measurable (fun r => if r ∈ q.2 then f r else 0) :=
  hf.ite hq measurable_const

private theorem band_mul (q : Band) (hq : MeasurableSet q.2)
    {f : ℝ → ℝ≥0∞} (mf : Measurable f) (c : ℝ≥0∞) :
    bandIntegral q (fun t => f t * c) = bandIntegral q f * c := by
  unfold bandIntegral
  simp only [ite_mul, zero_mul, ← lintegral_mul_const c (bandMeas q hq mf)]

open scoped Classical in
/-- A bounded test on the true finite phase-type complete-duration row. -/
def nativeBand (q : Band) (w : Reg k) : ℝ≥0∞ :=
  ∫⁻ r in Ioc 0 q.1, if r ∈ q.2 then timedRow k u J B ha G cal (w, r.toNNReal) else 0

/-- Exact same-register recurrence for complete visits. The two transition
terms are the no-cut and uniform boundary-cut moves of this finite machine,
not an independent approximation to its observed process. -/
def nativeVisitWord : List Band → Reg k → ℝ≥0∞
  | [], _ => 1
  | q :: qs, w =>
    nativeBand k u J B ha G cal q w *
      ∑ v : Reg k, (ENNReal.ofReal (1 - d J) *
          ENNReal.ofReal (old (appendPerm (2*k+1) (Word k)) w v) +
        ENNReal.ofReal (d J) * ENNReal.ofReal (cutRow (Buffer k) w v)) * nativeVisitWord qs v

private theorem actual_move (w v : Reg k) :
    ENNReal.ofReal ((Wm).reg w v) =
      ENNReal.ofReal (1 - d J) *
        ENNReal.ofReal (old (appendPerm (2*k+1) (Word k)) w v) +
      ENNReal.ofReal (d J) * ENNReal.ofReal (cutRow (Buffer k) w v) := by
  change ENNReal.ofReal (move (appendPerm (2*k+1) (Word k)) J w v) = _
  have h0 : 0 ≤ 1 - d J := sub_nonneg.mpr (d_one _)
  have hc : 0 ≤ cutRow (Buffer k) w v := by
    unfold cutRow
    split_ifs <;> first | exact le_rfl | exact (unif_pos (Buffer k)).le
  rw [move, ENNReal.ofReal_add (mul_nonneg h0 (old_nonneg ..)) (mul_nonneg (d_pos _).le hc),
    ENNReal.ofReal_mul h0, ENNReal.ofReal_mul (d_pos _).le]

private theorem entry_nonneg (x : Site Wm) : 0 ≤ (Wm).entry x.1.1 x.1.2 x.2 :=
  div_nonneg (mul_nonneg (((Wm).D ((Wm).mark x.1.1) x.1.2).startNonneg x.2)
    (((Wm).D ((Wm).mark x.1.1) x.1.2).pos x.2).le) ((Wm).ppos _).le

private theorem silent_hazard_nonneg (r : ℝ) (hr : 0 ≤ r) (x : Site Wm) :
    0 ≤ silent Wm r (hazardVec Wm) x := by
  apply Finset.sum_nonneg
  intro z _
  exact mul_nonneg (silent_positive Wm r hr x z)
    (div_nonneg (((Wm).D _ _).exitNonneg z.2) (((Wm).D _ _).pos z.2).le)

private theorem measured_silent (x : Site Wm) :
    Measurable (fun r => ENNReal.ofReal (silent Wm r (hazardVec Wm) x)) := by
  apply ENNReal.measurable_ofReal.comp
  apply Continuous.measurable
  unfold silent testM
  exact continuous_finsetSum _ fun j _ =>
    (((continuous_apply j).comp ((continuous_apply x).comp (continuous_prop (Sblock Wm)))).mul
      continuous_const)

private def phaseMean (w : Reg k) (f : Site Wm → ℝ≥0∞) : ℝ≥0∞ :=
  ∑ l, ∑ i, ENNReal.ofReal ((Wm).entry w l i) * f ⟨(w,l),i⟩

private theorem phaseMean_band (q : Band) (hq : MeasurableSet q.2) (w : Reg k) :
    phaseMean k u J B ha G cal w (fun x =>
      bandIntegral q (fun r => ENNReal.ofReal (silent Wm r (hazardVec Wm) x))) =
        nativeBand k u J B ha G cal q w := by
  classical
  let f (l) (i) (r : ℝ) := ENNReal.ofReal ((Wm).entry w l i) *
    (if r ∈ q.2 then ENNReal.ofReal (silent Wm r (hazardVec Wm) ⟨(w,l),i⟩) else 0)
  have mf l i : Measurable (f l i) :=
    measurable_const.mul (bandMeas q hq (measured_silent k u J B ha G cal _))
  unfold phaseMean
  simp only [bandIntegral,
    ← lintegral_const_mul _ (bandMeas q hq (measured_silent k u J B ha G cal _))]
  change (∑ l, ∑ i, ∫⁻ r in Ioc 0 q.1, f l i r) = _
  simp_rw [← lintegral_finsetSum _ (fun i _ => mf _ i)]
  rw [← lintegral_finsetSum _ (fun l _ => Finset.measurable_sum _ fun i _ => mf l i)]
  unfold nativeBand
  apply setLIntegral_congr_fun measurableSet_Ioc
  intro r hr
  dsimp only
  by_cases e : r ∈ q.2
  · have eqr : (r.toNNReal : ℝ) = r := Real.coe_toNNReal _ hr.1.le
    rw [ite_eq_left e, ← s2_timed_row, eqr]
    unfold A62U12.Path.density enter
    have nn l i : 0 ≤ (Wm).entry w l i * silent Wm r (hazardVec Wm) ⟨(w,l),i⟩ :=
      mul_nonneg (entry_nonneg k u J B ha G cal ⟨(w,l),i⟩)
        (silent_hazard_nonneg k u J B ha G cal r hr.1.le ⟨(w,l),i⟩)
    rw [ENNReal.ofReal_sum_of_nonneg (fun l _ => Finset.sum_nonneg fun i _ => nn l i)]
    apply Finset.sum_congr rfl; intro l _
    rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => nn l i)]
    apply Finset.sum_congr rfl; intro i _
    simp only [f, ite_eq_left e, ENNReal.ofReal_mul (entry_nonneg k u J B ha G cal ⟨(w,l),i⟩)]
  · simp [f, e]

private theorem entered_native_word (hB : 0 < B) (nm : (∑ x, rho Wm x) = 1)
    (ls : List Band) (vl : validWord ls) (w : Reg k) :
    phaseMean k u J B ha G cal w
      (wordMass (wordRival k u J B ha G cal hB nm) Col w.1 ls) =
        nativeVisitWord k u J B ha G cal ls w := by
  classical
  let C := wordRival k u J B ha G cal hB nm
  induction ls generalizing w with
  | nil =>
    simp only [nativeVisitWord, phaseMean, wordMass, mul_one]
    simp_rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => entry_nonneg k u J B ha G cal ⟨(_, _),i⟩)]
    rw [← ENNReal.ofReal_sum_of_nonneg (f := fun l => ∑ i, (Wm).entry w l i)
      (fun l _ => Finset.sum_nonneg fun i _ => entry_nonneg k u J B ha G cal ⟨(w,l),i⟩),
      (Wm).entry_law, ENNReal.ofReal_one]
  | cons q qs ih =>
    have mq : MeasurableSet q.2 := (vl q List.mem_cons_self).2
    have vt : validWord qs := fun p hp => vl p (List.mem_cons_of_mem _ hp)
    let rest := ∑ v : Reg k, ENNReal.ofReal ((Wm).reg w v) * nativeVisitWord k u J B ha G cal qs v
    have step (x : Site Wm) (hx : x.1.1 = w) :
        wordMass C Col w.1 (q :: qs) x =
          bandIntegral q (fun t => ENNReal.ofReal (silent Wm t (hazardVec Wm) x)) * rest := by
      have h : region Col w.1 x = true := by simp [A62U12.Ideal.region, congrArg Prod.fst hx]
      rw [wordMass, dite_eq_left h, ← band_mul q mq (measured_silent k u J B ha G cal x) rest]
      unfold bandIntegral
      apply setLIntegral_congr_fun measurableSet_Ioc
      intro t _
      dsimp only
      by_cases ht : t ∈ q.2
      · simp only [ite_eq_left ht]
        dsimp only [C]
        have point (z : Site Wm) := escape_in_colour k u J B ha G cal hB nm w.1 t ⟨x,h⟩ z
        simp_rw [point]
        have factored (z : Site Wm) :
            ENNReal.ofReal (silent Wm t (hazardVec Wm) x * (Wm).reg x.1.1 z.1.1 *
              (Wm).entry z.1.1 z.1.2 z.2) =
            ENNReal.ofReal (silent Wm t (hazardVec Wm) x) *
              ENNReal.ofReal ((Wm).reg w z.1.1) * ENNReal.ofReal ((Wm).entry z.1.1 z.1.2 z.2) := by
          rw [ENNReal.ofReal_mul' (entry_nonneg k u J B ha G cal z),
            ENNReal.ofReal_mul' ((Wm).reg0 x.1.1 z.1.1), hx]
        simp only [factored]
        simp only [mul_assoc]
        rw [← Finset.mul_sum]
        congr 1
        rw [Fintype.sum_sigma, Fintype.sum_prod_type]
        unfold rest
        apply Finset.sum_congr rfl
        intro v _
        by_cases e : v.1 = !w.1
        · simp only [← Finset.mul_sum, ← e]
          rw [← ih vt v]
          rfl
        · have eq : w.1 = v.1 := by cases hw : w.1 <;> cases hv : v.1 <;> simp_all
          simp [same_colour_register k u J B ha G cal w v eq]
      · simp [ht]
    unfold phaseMean
    have stepw l i := step ⟨(w,l),i⟩ rfl
    dsimp only [C] at stepw
    simp_rw [stepw, ← mul_assoc, ← Finset.sum_mul]
    change phaseMean k u J B ha G cal w (fun x =>
      bandIntegral q (fun t => ENNReal.ofReal (silent Wm t (hazardVec Wm) x))) * rest = _
    rw [phaseMean_band k u J B ha G cal q mq w]
    simp only [rest, nativeVisitWord, actual_move k u J B ha G cal]

/-- At a genuine entrance of the finite witness with given register, the
joint law of arbitrary bounded complete-visit bands is the native phase-type
row followed by the actual no-cut/cut register mixture at each boundary.
Use the full permitted band at coordinates not individually selected.
The horizon must contain the sum of the band caps. No independence or
ideal-row equality is asserted. -/
theorem entered_word_readback (hB : 0 < B) (nm : (∑ x, rho Wm x) = 1)
    [MeasurableSpace (Site Wm)] [MeasurableSingletonClass (Site Wm)]
    (P : Measure (RegularPath (Site Wm))) [IsProbabilityMeasure P]
    (law : hiddenLaw (rivalSkeleton (wordRival k u J B ha G cal hB nm)) (P.map Subtype.val))
    (ls : List Band) (vl : validWord ls) (a₀ T : ℝ) (ha₀ : 0 ≤ a₀)
    (room : a₀ + budget ls ≤ T) (w : Reg k) :
    (∑ l, ∑ i, ENNReal.ofReal ((Wm).entry w l i) *
      readMass (wordRival k u J B ha G cal hB nm) Col P a₀ T w.1 ls ⟨(w,l),i⟩) =
        nativeVisitWord k u J B ha G cal ls w := by
  classical
  rw [← entered_native_word k u J B ha G cal hB nm ls vl w]
  unfold phaseMean
  apply Finset.sum_congr rfl; intro l _
  apply Finset.sum_congr rfl; intro i _
  rw [actual_words (wordRival k u J B ha G cal hB nm) Col P law ls vl a₀ T w.1
      ⟨⟨(w,l),i⟩, by simp [A62U12.Ideal.region]⟩ ha₀ room]

/-- The same complete-visit band law at stationary crossings, weighted by
the literal stationary incoming boundary flux. Its total entrance intensity
is one by Machine.cross_intensity, so no artificial renormalization is
required. -/
theorem stationary_crossing_word_readback (hB : 0 < B) (nm : (∑ x, rho Wm x) = 1)
    [MeasurableSpace (Site Wm)] [MeasurableSingletonClass (Site Wm)]
    (P : Measure (RegularPath (Site Wm))) [IsProbabilityMeasure P]
    (law : hiddenLaw (rivalSkeleton (wordRival k u J B ha G cal hB nm)) (P.map Subtype.val))
    (ls : List Band) (vl : validWord ls) (a₀ T : ℝ) (ha₀ : 0 ≤ a₀)
    (room : a₀ + budget ls ≤ T) :
    (∑ w : Reg k, ∑ l, ∑ i, ENNReal.ofReal
      (∑ z : Site Wm, rho Wm z * cross Wm z ⟨(w,l),i⟩) *
      readMass (wordRival k u J B ha G cal hB nm) Col P a₀ T w.1 ls ⟨(w,l),i⟩) =
        ∑ w : Reg k, ENNReal.ofReal ((Wm).ν w) * nativeVisitWord k u J B ha G cal ls w := by
  classical
  apply Finset.sum_congr rfl
  intro w _
  have arr l i :
      (∑ z : Site Wm, rho Wm z * cross Wm z ⟨(w,l),i⟩) =
      (Wm).ν w * (Wm).entry w l i := by
    rw [sum_site Wm]
    exact (Wm).arrival_flux w l i
  simp_rw [arr, ENNReal.ofReal_mul ((Wm).nu0 w), mul_assoc, ← Finset.mul_sum]
  rw [entered_word_readback k u J B ha G cal hB nm P law ls vl a₀ T ha₀ room w]

end Word

section Exhaustion
open A62U12.Window

/-- Uniform truncations are used only to exhaust measured complete records. -/
def cappedBands (E : List (Set ℝ)) (n : ℕ) : List Band :=
  E.map (fun e => ((n : ℝ), e))

private theorem cap_budget (E : List (Set ℝ)) (n : ℕ) :
    budget (cappedBands E n) = (E.length : ℝ) * n := by
  induction E with
  | nil => simp [budget, cappedBands]
  | cons e es ih =>
    change (n : ℝ) + budget (cappedBands es n) = ((es.length + 1 : ℕ) : ℝ) * n
    rw [ih, Nat.cast_add, Nat.cast_one]
    ring

/-- A deterministic observing horizon that grows beyond every finite capped
prefix, with room for all of its complete bands. -/
def capHorizon (a₀ : ℝ) (E : List (Set ℝ)) (n : ℕ) : ℝ :=
  a₀ + budget (cappedBands E n) + n + 1

/-- Finite uncapped band event on the actual observed film. Existence of a
finite completed prefix is required, rather than treating a censored read
as an exit. Both auxiliary cap and observation horizon are exhausted. -/
def completeBandEvent (a₀ : ℝ) (y : Bool) (E : List (Set ℝ)) : Set Film :=
  ⋃ n : ℕ, {m | hits (capHorizon a₀ E n) m a₀ y (cappedBands E n)}

private theorem probe_lb {T a₀ : ℝ} (hT : a₀ ≤ T) (m : Film) (b : Bool) :
    BddBelow (Set.range (probe T a₀ m b)) := by
  refine ⟨a₀, ?_⟩
  rintro _ ⟨q,rfl⟩
  unfold probe
  split
  · rename_i h
    exact h.2.2.1.le
  · exact hT

private theorem seek_stable {T U a₀ : ℝ} (ha₀ : a₀ ≤ T) (hTU : T ≤ U)
    (m : Film) (b : Bool) (found : seek T a₀ m b < T) :
    seek U a₀ m b = seek T a₀ m b := by
  have qT (q : ℚ) : seek T a₀ m b ≤ probe T a₀ m b q := ciInf_le (probe_lb ha₀ m b) q
  have qU (q : ℚ) : seek U a₀ m b ≤ probe U a₀ m b q := ciInf_le (probe_lb (ha₀.trans hTU) m b) q
  apply le_antisymm
  · apply le_of_forall_gt
    intro r hr
    have exists_probe : ∃ q : ℚ, probe T a₀ m b q < min r T := by
      by_contra! h
      exact (not_lt_of_ge (le_ciInf h)) (lt_min hr found)
    obtain ⟨q, hq⟩ := exists_probe
    unfold probe at hq
    split at hq
    · rename_i h
      have eq : probe U a₀ m b q = (q : ℝ) := by
        unfold probe
        exact ite_eq_left ⟨h.1, h.2.1.trans_le hTU, h.2.2⟩
      exact (qU q).trans_lt (eq.trans_lt (hq.trans_le (min_le_left ..)))
    · exact False.elim ((not_lt_of_ge (min_le_right r T)) hq)
  · apply le_ciInf
    intro q
    unfold probe
    split
    · rename_i h
      by_cases qsmall : (q : ℝ) < T
      · have eq : probe T a₀ m b q = (q : ℝ) := by
          unfold probe
          exact ite_eq_left ⟨h.1,qsmall,h.2.2⟩
        exact (qT q).trans_eq eq
      · exact found.le.trans (le_of_not_gt qsmall)
    · exact found.le.trans hTU

private theorem capped_mono {T U a₀ : ℝ} {n N : ℕ} (t : a₀ ≤ T) (tu : T ≤ U)
    (nn : n ≤ N) (m : Film) (y : Bool) (E : List (Set ℝ)) :
    hits T m a₀ y (cappedBands E n) → hits U m a₀ y (cappedBands E N) := by
  induction E generalizing a₀ y with
  | nil => exact id
  | cons e es ih =>
    intro h
    change seek T a₀ m (!y) < T ∧ seek T a₀ m (!y) - a₀ ∈ e ∧
      seek T a₀ m (!y) - a₀ ≤ (n : ℝ) ∧
      hits T m (seek T a₀ m (!y)) (!y) (cappedBands es n) at h
    change seek U a₀ m (!y) < U ∧ seek U a₀ m (!y) - a₀ ∈ e ∧
      seek U a₀ m (!y) - a₀ ≤ (N : ℝ) ∧
      hits U m (seek U a₀ m (!y)) (!y) (cappedBands es N)
    rw [seek_stable t tu m _ h.1]
    exact ⟨h.1.trans_le tu, h.2.1, h.2.2.1.trans (by exact_mod_cast nn),
      ih h.1.le (!y) h.2.2.2⟩

private theorem capHorizon_ge (a₀ : ℝ) (E : List (Set ℝ)) (n : ℕ) :
    a₀ ≤ capHorizon a₀ E n := by
  rw [capHorizon, cap_budget]
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  linarith only [hn, mul_nonneg (Nat.cast_nonneg E.length : (0 : ℝ) ≤ E.length) hn]

private theorem capHorizon_mono (a₀ : ℝ) (E : List (Set ℝ)) :
    Monotone (capHorizon a₀ E) := by
  intro n N hh
  simp only [capHorizon, cap_budget]
  gcongr

private theorem capEvent_mono (a₀ : ℝ) (E : List (Set ℝ)) (y : Bool) :
    Monotone (fun n : ℕ => {m : Film | hits (capHorizon a₀ E n) m a₀ y (cappedBands E n)}) := by
  intro n N nn m
  exact capped_mono (capHorizon_ge ..) (capHorizon_mono a₀ E nn) nn m y E

/-- A finite observing window with no individual duration caps. -/
def hitsUncapped (T : ℝ) (m : Film) (a₀ : ℝ) (y : Bool) :
    List (Set ℝ) → Prop
  | [] => True
  | e :: es =>
    let s := seek T a₀ m (!y)
    s < T ∧ s - a₀ ∈ e ∧ hitsUncapped T m s (!y) es

private theorem forget_caps {T a₀ : ℝ} (n : ℕ) (m : Film) (y : Bool) (E : List (Set ℝ)) :
    hits T m a₀ y (cappedBands E n) → hitsUncapped T m a₀ y E := by
  induction E generalizing a₀ y with
  | nil => exact id
  | cons e es ih =>
    intro h
    exact ⟨h.1, h.2.1, ih (!y) h.2.2.2⟩

private theorem choose_caps {a₀ T : ℝ} (t : a₀ ≤ T) {n : ℕ} (cap : T - a₀ ≤ (n : ℝ))
    (m : Film) (y : Bool) (E : List (Set ℝ)) :
    hitsUncapped T m a₀ y E → hits T m a₀ y (cappedBands E n) := by
  induction E generalizing a₀ y with
  | nil => exact id
  | cons e es ih =>
    intro h
    have hs := seek_floor T a₀ t m (!y)
    exact ⟨h.1, h.2.1, (sub_le_sub_right h.1.le _).trans cap,
      ih h.1.le ((sub_le_sub_left hs _).trans cap) _ h.2.2⟩

/-- The measurable exhaustion is exactly completion in some finite real
observing window, with no finite bound on any individual duration. -/
theorem completeBandEvent_iff (m : Film) (a₀ : ℝ) (y : Bool) (E : List (Set ℝ)) :
    m ∈ completeBandEvent a₀ y E ↔ ∃ T, a₀ ≤ T ∧ hitsUncapped T m a₀ y E := by
  constructor
  · intro h
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp h
    exact ⟨_, capHorizon_ge .., forget_caps n m y E hn⟩
  · rintro ⟨T, ht, h⟩
    obtain ⟨n, hn⟩ := exists_nat_ge (T - a₀)
    have inc : T ≤ capHorizon a₀ E n := by
      rw [capHorizon, cap_budget]
      have pr := mul_nonneg (Nat.cast_nonneg E.length : (0 : ℝ) ≤ E.length)
        (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
      linarith
    apply Set.mem_iUnion.mpr
    exact ⟨n, capped_mono ht inc le_rfl m y E (choose_caps ht hn m y E h)⟩

end Exhaustion

private theorem sup_mul_nat {f g : ℕ → ℝ≥0∞} (hf : Monotone f) (hg : Monotone g) :
    (⨆ n, f n) * (⨆ n, g n) = ⨆ n, f n * g n := by
  rw [ENNReal.iSup_mul]
  simp only [ENNReal.mul_iSup]
  apply le_antisymm
  · refine iSup_le fun i => iSup_le fun j => ?_
    exact le_iSup_of_le (max i j) (mul_le_mul' (hf (le_max_left _ _)) (hg (le_max_right _ _)))
  · exact iSup_le fun i => le_iSup_of_le i (le_iSup_of_le i le_rfl)

private theorem sum_mono_nat {Z : Type*} (s : Finset Z) (f : Z → ℕ → ℝ≥0∞)
    (h : ∀ z ∈ s, Monotone (f z)) :
    Monotone (fun n => ∑ z ∈ s, f z n) :=
  fun _ _ hn => Finset.sum_le_sum (fun z hz => h z hz hn)

private theorem sum_sup_nat {Z : Type*} (s : Finset Z) (f : Z → ℕ → ℝ≥0∞)
    (h : ∀ z ∈ s, Monotone (f z)) :
    (∑ z ∈ s, ⨆ n, f z n) = ⨆ n, ∑ z ∈ s, f z n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert z s hz ih =>
    have ht : ∀ y ∈ s, Monotone (f y) := fun y hy => h y (Finset.mem_insert_of_mem hy)
    simp only [Finset.sum_insert hz, ih ht]
    exact ENNReal.iSup_add_iSup_of_monotone (h z (Finset.mem_insert_self ..)) (sum_mono_nat s f ht)

section UnboundedWord
variable (k : ℕ) {a : ℝ} (u : (b : Bool) → Design (alphabet k b) a)
  (J B : ℕ) (ha : 0 < a) (G : ∀ i, Guarantees B J (u i).D (u i).g a)
  (cal : ∀ c j, target (u c).g j = unif (alphabet k c))
local notation "Wm" => wordMachine k u J B ha G cal
local notation "Col" => fun z : Site Wm => Prod.fst (Prod.fst (Sigma.fst z))

open scoped Classical in
/-- Unbounded positive complete-duration test of the true finite phase rows. -/
def wholeBand (E : Set ℝ) (w : Reg k) : ℝ≥0∞ :=
  ∫⁻ r in Ioi (0:ℝ), if r ∈ E then timedRow k u J B ha G cal (w, r.toNNReal) else 0

/-- Recurrence for unbounded finite words, using exactly the register kernel
of wordMachine. The literal no-cut / cut decomposition is actual_move. -/
def wholeWord : List (Set ℝ) → Reg k → ℝ≥0∞
  | [], _ => 1
  | E :: Es, w =>
    wholeBand k u J B ha G cal E w *
      ∑ v : Reg k, ENNReal.ofReal ((Wm).reg w v) * wholeWord Es v

private theorem band_rise (E : Set ℝ) (w : Reg k) :
    Monotone (fun n : ℕ => nativeBand k u J B ha G cal ((n : ℝ), E) w) := by
  intro n m hm
  unfold nativeBand
  apply lintegral_mono_set
  intro t ht
  have hn : (n : ℝ) ≤ m := by exact_mod_cast hm
  exact ⟨ht.1, ht.2.trans hn⟩

private theorem wholeBand_exhaust (E : Set ℝ) (w : Reg k) :
    wholeBand k u J B ha G cal E w =
      ⨆ n : ℕ, nativeBand k u J B ha G cal ((n : ℝ), E) w := by
  classical
  have covers : (⋃ n : ℕ, Ioc (0 : ℝ) (n : ℝ)) = Ioi (0 : ℝ) := by
    ext r
    constructor
    · intro h
      obtain ⟨n,hn⟩ := Set.mem_iUnion.mp h
      exact hn.1
    · intro h
      obtain ⟨n,hn⟩ := exists_nat_ge r
      exact Set.mem_iUnion.mpr ⟨n,h,hn⟩
  have inc : Monotone (fun n : ℕ => Ioc (0 : ℝ) (n : ℝ)) := by
    intro n m nm r hr
    exact ⟨hr.1, hr.2.trans (by exact_mod_cast nm)⟩
  unfold wholeBand nativeBand
  rw [← covers, setLIntegral_iUnion_of_directed _ inc.directed_le]

private theorem cappedWord_rise (Es : List (Set ℝ)) (w : Reg k) :
    Monotone (fun n : ℕ => nativeVisitWord k u J B ha G cal (cappedBands Es n) w) := by
  induction Es generalizing w with
  | nil => exact monotone_const
  | cons E Es ih =>
    intro n m nm
    simp only [cappedBands, List.map_cons, nativeVisitWord]
    apply mul_le_mul' (band_rise k u J B ha G cal E w nm)
    apply Finset.sum_le_sum
    intro v _
    exact mul_le_mul' le_rfl (ih v nm)

private theorem wholeWord_exhaust (Es : List (Set ℝ)) (w : Reg k) :
    wholeWord k u J B ha G cal Es w =
      ⨆ n : ℕ, nativeVisitWord k u J B ha G cal (cappedBands Es n) w := by
  induction Es generalizing w with
  | nil => simp [wholeWord, cappedBands, nativeVisitWord]
  | cons E Es ih =>
    have sumeq : (∑ v : Reg k, ENNReal.ofReal ((Wm).reg w v) * wholeWord k u J B ha G cal Es v) =
        ⨆ n : ℕ, ∑ v : Reg k, ENNReal.ofReal ((Wm).reg w v) *
          nativeVisitWord k u J B ha G cal (cappedBands Es n) v := by
      simp_rw [ih, ENNReal.mul_iSup]
      exact sum_sup_nat _ _ (fun v _ n m hm =>
        mul_le_mul' le_rfl (cappedWord_rise k u J B ha G cal Es v hm))
    let tail (n : ℕ) := ∑ v : Reg k, ENNReal.ofReal ((Wm).reg w v) *
      nativeVisitWord k u J B ha G cal (cappedBands Es n) v
    have ht : Monotone tail := sum_mono_nat Finset.univ
      (fun (v : Reg k) n => ENNReal.ofReal ((Wm).reg w v) *
        nativeVisitWord k u J B ha G cal (cappedBands Es n) v)
      (fun v _ n m hm => mul_le_mul' le_rfl (cappedWord_rise k u J B ha G cal Es v hm))
    rw [wholeWord, wholeBand_exhaust, sumeq]
    change (⨆ n : ℕ, nativeBand k u J B ha G cal ((n : ℝ), E) w) * (⨆ n, tail n) = _
    rw [sup_mul_nat (band_rise k u J B ha G cal E w) ht]
    congr 1
    funext n
    simp only [cappedBands, List.map_cons, nativeVisitWord, ← actual_move k u J B ha G cal, tail]

/-- Exactly the actual stationary crossing law for an uncapped finite
cylinder of complete visits, in the native phase-type rows and native
boundary register kernel. This treats late transitions by continuity from
below, not by truncating and renormalizing their distribution. -/
theorem stationary_uncapped_word_readback (hB : 0 < B) (nm : (∑ x, rho Wm x) = 1)
    [MeasurableSpace (Site Wm)] [MeasurableSingletonClass (Site Wm)]
    (P : Measure (RegularPath (Site Wm))) [IsProbabilityMeasure P]
    (law : hiddenLaw (rivalSkeleton (wordRival k u J B ha G cal hB nm)) (P.map Subtype.val))
    (Es : List (Set ℝ)) (me : ∀ e ∈ Es, MeasurableSet e) (a₀ : ℝ) (ha₀ : 0 ≤ a₀) :
    (∑ x : Site Wm, ENNReal.ofReal (∑ z : Site Wm, rho Wm z * cross Wm z x) *
      pinned (wordRival k u J B ha G cal hB nm) P a₀ x
        (observeReg Col ⁻¹' completeBandEvent a₀ x.1.1.1 Es)) =
      ∑ w : Reg k, ENNReal.ofReal ((Wm).ν w) * wholeWord k u J B ha G cal Es w := by
  classical
  let C := wordRival k u J B ha G cal hB nm
  let read (x : Site Wm) (n : ℕ) :=
    readMass C Col P a₀ (capHorizon a₀ Es n) x.1.1.1 (cappedBands Es n) x
  have inc (x : Site Wm) :
      Monotone (fun n : ℕ => observeReg Col ⁻¹'
        {m : Film | hits (capHorizon a₀ Es n) m a₀ x.1.1.1 (cappedBands Es n)}) :=
    fun _ _ hn => Set.preimage_mono (capEvent_mono a₀ Es x.1.1.1 hn)
  have pin (x : Site Wm) : pinned C P a₀ x
        (observeReg Col ⁻¹' completeBandEvent a₀ x.1.1.1 Es) = ⨆ n : ℕ, read x n := by
    rw [completeBandEvent, Set.preimage_iUnion]
    exact (inc x).measure_iUnion
  have step (n : ℕ) : (∑ x : Site Wm, ENNReal.ofReal (∑ z : Site Wm, rho Wm z * cross Wm z x) *
        read x n) =
      ∑ w : Reg k, ENNReal.ofReal ((Wm).ν w) *
        nativeVisitWord k u J B ha G cal (cappedBands Es n) w := by
    have valid : validWord (cappedBands Es n) := by
      intro q hq
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hq
      exact ⟨Nat.cast_nonneg n, me e he⟩
    have room : a₀ + budget (cappedBands Es n) ≤ capHorizon a₀ Es n := by
      unfold capHorizon
      linarith only [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    rw [Fintype.sum_sigma, Fintype.sum_prod_type]
    exact stationary_crossing_word_readback k u J B ha G cal hB nm P law
      (cappedBands Es n) valid a₀ (capHorizon a₀ Es n) ha₀ room
  change (∑ x : Site Wm, ENNReal.ofReal (∑ z : Site Wm, rho Wm z * cross Wm z x) *
      pinned C P a₀ x (observeReg Col ⁻¹' completeBandEvent a₀ x.1.1.1 Es)) = _
  simp_rw [pin, wholeWord_exhaust, ENNReal.mul_iSup]
  have read_mono (x : Site Wm) : Monotone (read x) :=
    fun _ _ hn => measure_mono (inc x hn)
  rw [sum_sup_nat Finset.univ
    (fun (x : Site Wm) n => ENNReal.ofReal (∑ z : Site Wm, rho Wm z * cross Wm z x) * read x n)
    (fun x _ n m hn => mul_le_mul' le_rfl (read_mono x hn))]
  rw [sum_sup_nat Finset.univ
    (fun (w : Reg k) n => ENNReal.ofReal ((Wm).ν w) *
      nativeVisitWord k u J B ha G cal (cappedBands Es n) w)
    (fun w _ n m hn => mul_le_mul' le_rfl (cappedWord_rise k u J B ha G cal Es w hn))]
  exact iSup_congr step


private theorem wholeBand_normalized (w : Reg k) :
    wholeBand k u J B ha G cal univ w = 1 := by
  classical
  have hd : (∫⁻ r in Ioi (0 : ℝ), timedRow k u J B ha G cal (w, r.toNNReal)) =
      ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (A62U12.Path.density Wm w r) := by
    apply setLIntegral_congr_fun measurableSet_Ioi
    intro r hr
    have rr : 0 ≤ r := hr.le
    dsimp only
    rw [← s2_timed_row, Real.coe_toNNReal _ rr]
  have hz (x : Site Wm) : 0 ≤ hazardVec Wm x :=
    div_nonneg (((Wm).D _ _).exitNonneg x.2) (((Wm).D _ _).pos x.2).le
  have it : IntegrableOn (A62U12.Path.density Wm w) (Ioi 0) :=
    entrance_integrable Wm (hazardVec Wm) hz w 0 le_rfl
  have nn : ∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)), 0 ≤ A62U12.Path.density Wm w r := by
    filter_upwards [ae_restrict_mem (μ := volume) (s := Ioi (0 : ℝ)) measurableSet_Ioi] with r hr
    exact entrance_nonneg Wm (hazardVec Wm) hz w r hr.le
  have sv0 : A62U12.Path.survive Wm w 0 = 1 := by
    have h (x : Site Wm) : silent Wm 0 (fun _ => 1) x = 1 := by
      simp [silent, testM, Matrix.one_apply]
    unfold A62U12.Path.survive enter
    simp only [h, mul_one]
    exact (Wm).entry_law w
  simp only [wholeBand, mem_univ, ite_true, hd,
    ← ofReal_integral_eq_lintegral_ofReal it nn, ← right_censor Wm w 0 le_rfl,
    sv0, ENNReal.ofReal_one]

private theorem ennreal_reg_mass (w : Reg k) :
    (∑ v, ENNReal.ofReal ((Wm).reg w v)) = 1 := by
  rw [← ENNReal.ofReal_sum_of_nonneg (fun v _ => (Wm).reg0 w v),
    (Wm).row1, ENNReal.ofReal_one]

private theorem wholeWord_unrestricted (n : ℕ) (w : Reg k) :
    wholeWord k u J B ha G cal (List.replicate n (univ : Set ℝ)) w = 1 := by
  induction n generalizing w with
  | zero => rfl
  | succ n ih =>
    simp only [List.replicate_succ, wholeWord, wholeBand_normalized k u J B ha G cal,
      ih, mul_one, ennreal_reg_mass k u J B ha G cal]

/-- Under the unit stationary crossing clock, every requested finite number
of complete visits occurs in finite time with probability one. This closes
the possible lost mass at the uncapped boundary without inference from a
censored finite experiment. -/
theorem stationary_completes_every_finite_prefix (hB : 0 < B) (nm : (∑ x, rho Wm x) = 1)
    [MeasurableSpace (Site Wm)] [MeasurableSingletonClass (Site Wm)]
    (P : Measure (RegularPath (Site Wm))) [IsProbabilityMeasure P]
    (law : hiddenLaw (rivalSkeleton (wordRival k u J B ha G cal hB nm)) (P.map Subtype.val))
    (n : ℕ) (a₀ : ℝ) (ha₀ : 0 ≤ a₀) :
    (∑ x : Site Wm, ENNReal.ofReal (∑ z : Site Wm, rho Wm z * cross Wm z x) *
      pinned (wordRival k u J B ha G cal hB nm) P a₀ x
        (observeReg Col ⁻¹' completeBandEvent a₀ x.1.1.1 (List.replicate n univ))) = 1 := by
  have he : ∀ e ∈ List.replicate n (univ : Set ℝ), MeasurableSet e := by
    intro e hh
    obtain rfl := List.eq_of_mem_replicate hh
    exact MeasurableSet.univ
  rw [stationary_uncapped_word_readback k u J B ha G cal hB nm P law
    (List.replicate n univ) he a₀ ha₀]
  simp only [wholeWord_unrestricted k u J B ha G cal, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun w _ => (Wm).nu0 w), (Wm).nu1, ENNReal.ofReal_one]

end UnboundedWord

section NativeMarks
open scoped NNReal
variable (k : ℕ) {a : ℝ} (u : (b : Bool) → Design (alphabet k b) a)
  (J B : ℕ) (ha : 0 < a) (G : ∀ i, Guarantees B J (u i).D (u i).g a)
  (cal : ∀ c j, target (u c).g j = unif (alphabet k c))
local notation "Wm" => wordMachine k u J B ha G cal

/-- Give the finite mark alphabet the discrete measurable structure. -/
local instance (b : Bool) : MeasurableSpace (alphabet k b) := ⊤
local instance (b : Bool) : MeasurableSingletonClass (alphabet k b) := ⟨fun _ => trivial⟩

private theorem actual_mark_density (w : Reg k) (r : ℝ≥0) :
    A62U12.Path.density Wm w r =
      A62U12.Mark.density (target (u w.1).g) (finalRow B J (u w.1).D (u w.1).g)
        (readMark k w.1 w.2) r := by
  let wi := fun _ : Bool => (1/2 : ℝ)
  let hw : ∀ b, 0 < wi b := by intro b; norm_num [wi]
  let R := wordRegister k J (fun i => (u i).g) cal
  have d := combined_density B J (fun i => (u i).D) (fun i => (u i).g)
    ha G (fun i => (u i).low) wi hw R w (r : ℝ)
  unfold A62U12.Path.density enter
  simp only [silent_on, testM, hazardVec, Finset.mul_sum]
  have dc := d.trans (physical_conditional B J _ _ ha (G w.1) (readMark k w.1 w.2) r)
  convert dc using 1
  simp only [wi, R, wordMachine, mul_assoc]

private theorem mark_pdf_meas (b : Bool) (m : alphabet k b) :
    Measurable (fun r => A62U12.Mark.density (target (u b).g)
      (finalRow B J (u b).D (u b).g) m r) := by
  have rm : Measurable (fun r => finalRow B J (u b).D (u b).g r m) := by
    unfold finalRow recolor sampler
    exact Finset.measurable_fun_sum _ fun j _ =>
      (raw_meas B J (u b).D (target (u b).g j) (fun r => (u b).g r j)).mul measurable_const
  have am : Measurable age := by unfold age; fun_prop
  exact (am.mul rm).div_const _

open scoped Classical in
private def markBand (b : Bool) (E : Set ℝ) (m : alphabet k b) : ℝ≥0∞ :=
  ∫⁻ r in Ioi (0 : ℝ), if r ∈ E then
    ENNReal.ofReal (A62U12.Mark.density (target (u b).g) (finalRow B J (u b).D (u b).g) m r)
    else 0

open scoped Classical in
/-- The positive mean-one exponential test on a real duration set. -/
def expBand (E : Set ℝ) : ℝ≥0∞ :=
  ∫⁻ r in Ioi (0 : ℝ), if r ∈ E then ENNReal.ofReal (age r) else 0

private theorem wholeBand_mark (w : Reg k) (E : Set ℝ) :
    wholeBand k u J B ha G cal E w =
      markBand k u J B w.1 E (readMark k w.1 w.2) := by
  classical
  unfold wholeBand markBand
  apply setLIntegral_congr_fun measurableSet_Ioi
  intro r hr
  have co : (r.toNNReal : ℝ) = r := Real.coe_toNNReal _ hr.le
  dsimp only
  rw [← s2_timed_row, actual_mark_density k u J B ha G cal, co]

include ha G cal in
private theorem pooled_native_mark (b : Bool) (E : Set ℝ) (mE : MeasurableSet E) :
    (∑ m : alphabet k b, ENNReal.ofReal (unif (alphabet k b)) * markBand k u J B b E m) =
      expBand E := by
  classical
  let p := target (u b).g
  let f := A62U12.Mark.density p (finalRow B J (u b).D (u b).g)
  have mf (m : alphabet k b) : Measurable (fun r => if r ∈ E then ENNReal.ofReal (f m r) else 0) :=
    (ENNReal.measurable_ofReal.comp (mark_pdf_meas k u J B b m)).ite mE measurable_const
  have ppos (m : alphabet k b) : 0 < p m := ha.trans_le ((u b).low m)
  have fn (m : alphabet k b) (r : ℝ) : 0 ≤ f m r :=
    div_nonneg (mul_nonneg (Real.exp_pos _).le (((G b).normalized r).1 m)) (ppos m).le
  have term (m : alphabet k b) :
      ENNReal.ofReal (unif (alphabet k b)) * markBand k u J B b E m =
      ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (unif (alphabet k b)) *
        (if r ∈ E then ENNReal.ofReal (f m r) else 0) := (lintegral_const_mul _ (mf m)).symm
  unfold expBand
  simp_rw [term]
  rw [← lintegral_finsetSum (μ := volume.restrict (Ioi (0 : ℝ))) Finset.univ
    (f := fun m r => ENNReal.ofReal (unif (alphabet k b)) *
      (if r ∈ E then ENNReal.ofReal (f m r) else 0))
    (fun m _ => measurable_const.mul (mf m))]
  apply setLIntegral_congr_fun measurableSet_Ioi
  intro r _
  dsimp only
  by_cases h : r ∈ E
  · simp only [ite_eq_left h]
    have eq (m : alphabet k b) : ENNReal.ofReal (unif (alphabet k b)) * ENNReal.ofReal (f m r) =
        ENNReal.ofReal (p m * f m r) := by
      rw [← cal b m, ENNReal.ofReal_mul (ppos m).le]
    simp_rw [eq]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun m _ => mul_nonneg (ppos m).le (fn m r)),
      conditional_pool (G b) ppos]
  · simp [h]

end NativeMarks

section ExactBoundaryCuts
variable {S D : Type*} [Fintype S]

private def after (b : Bool) : List D → Bool
  | [] => b
  | _ :: L => after (!b) L

private theorem after_append (b : Bool) (L M : List D) :
    after b (L ++ M) = after (after b L) M := by
  induction L generalizing b with
  | nil => rfl
  | cons e L ih => exact ih (!b)

private def registerFold (K : Bool → S → S → ℝ≥0∞) (F : Bool → D → S → ℝ≥0∞)
    (terminal : Bool → S → ℝ≥0∞) : List D → Bool → S → ℝ≥0∞
  | [], b, x => terminal b x
  | e :: L, b, x => F b e x * ∑ y, K b x y * registerFold K F terminal L (!b) y

private theorem fold_append (K : Bool → S → S → ℝ≥0∞) (F : Bool → D → S → ℝ≥0∞)
    (term : Bool → S → ℝ≥0∞) (P L : List D) (b : Bool) (x : S) :
    registerFold K F term (P ++ L) b x = registerFold K F (registerFold K F term L) P b x := by
  induction P generalizing b x with
  | nil => rfl
  | cons e P ih => simp only [List.cons_append, registerFold, ih]

private theorem fold_plus (K : Bool → S → S → ℝ≥0∞) (F : Bool → D → S → ℝ≥0∞)
    (g h : Bool → S → ℝ≥0∞) (L : List D) (b : Bool) (x : S) :
    registerFold K F (fun c y => g c y + h c y) L b x =
      registerFold K F g L b x + registerFold K F h L b x := by
  induction L generalizing b x with
  | nil => rfl
  | cons e L ih => simp only [registerFold, ih, mul_add, Finset.sum_add_distrib]

private theorem fold_scale (K : Bool → S → S → ℝ≥0∞) (F : Bool → D → S → ℝ≥0∞)
    (g : Bool → S → ℝ≥0∞) (f : Bool → ℝ≥0∞) (L : List D) (b : Bool) (x : S) :
    registerFold K F (fun c y => f c * g c y) L b x =
      f (after b L) * registerFold K F g L b x := by
  induction L generalizing b x with
  | nil => rfl
  | cons e L ih =>
    simp only [registerFold, ih, after]
    have sum_eq :
        (∑ y, K b x y * (f (after (!b) L) * registerFold K F g L (!b) y)) =
          f (after (!b) L) * ∑ y, K b x y * registerFold K F g L (!b) y := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro y _
      ac_rfl
    rw [sum_eq]
    ac_rfl

private def bufferAverage (v : S → ℝ≥0∞) (f : S → ℝ≥0∞) : ℝ≥0∞ := ∑ x, v x * f x

private theorem avg_scale (v : S → ℝ≥0∞) (c : ℝ≥0∞) (f : S → ℝ≥0∞) :
    bufferAverage v (fun x => c * f x) = c * bufferAverage v f := by
  unfold bufferAverage
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  dsimp only
  ac_rfl

private theorem avg_plus (v : S → ℝ≥0∞) (f g : S → ℝ≥0∞) :
    bufferAverage v (fun x => f x + g x) = bufferAverage v f + bufferAverage v g := by
  simp only [bufferAverage, mul_add, Finset.sum_add_distrib]

private theorem literal_cut_average (K : Bool → S → S → ℝ≥0∞) (v : S → ℝ≥0∞)
    (F : Bool → D → S → ℝ≥0∞) (p : D → ℝ≥0∞)
    (α β : ℝ≥0∞) (hab : α + β = 1) (hK : ∀ b x, ∑ y, K b x y = 1)
    (start : Bool) (E : List D)
    (old_segments : ∀ (L Q R : List D), E = L ++ Q ++ R →
      bufferAverage v (registerFold K F (fun _ _ => 1) Q (after start L)) = (Q.map p).prod) :
    bufferAverage v (registerFold (fun b x y => α * K b x y + β * v y)
      F (fun _ _ => 1) E start) = (E.map p).prod := by
  let K' : Bool → S → S → ℝ≥0∞ := fun b x y => α * K b x y + β * v y
  let one : Bool → S → ℝ≥0∞ := fun _ _ => 1
  have expand (x : D) (N : List D) :
      registerFold K' F one (x :: N) = fun b w =>
        α * registerFold K F (registerFold K' F one N) [x] b w +
        (β * bufferAverage v (registerFold K' F one N (!b))) * registerFold K F one [x] b w := by
    funext b w
    simp only [registerFold, K', add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum,
      one, mul_one, hK, bufferAverage, mul_add]
    congr 1 <;> ac_rfl
  have go (N : List D) : ∀ L P R : List D, E = L ++ (P ++ N) ++ R →
      bufferAverage v
        (registerFold K F (registerFold K' F one N) P (after start L)) = ((P ++ N).map p).prod := by
    induction N with
    | nil =>
      intro L P R h
      simpa only [List.append_nil, registerFold] using old_segments L P R
        (by simpa only [List.append_nil] using h)
    | cons x N ih =>
      intro L P R h
      let Q := P ++ [x]
      have eq : P ++ x :: N = Q ++ N := by simp [Q]
      have hQ : E = L ++ (Q ++ N) ++ R := by rwa [← eq]
      have htail : E = (L ++ Q) ++ ([] ++ N) ++ R := by
        simpa only [List.nil_append,List.append_assoc] using hQ
      have hhead : E = L ++ Q ++ (N ++ R) := by simpa only [List.append_assoc] using hQ
      have fQ := ih L Q R hQ
      have ft := ih (L ++ Q) [] R htail
      have fh := old_segments L Q (N ++ R) hhead
      rw [expand]
      let A := registerFold K F (registerFold K' F one N) [x]
      let B := registerFold K F one [x]
      let c (b : Bool) := β * bufferAverage v (registerFold K' F one N (!b))
      have row (w : S) :
          registerFold K F (fun b w' => α * A b w' + c b * B b w') P (after start L) w =
            α * registerFold K F (registerFold K' F one N) Q (after start L) w +
              c (after (after start L) P) * registerFold K F one Q (after start L) w := by
        rw [fold_plus K F (fun b w' => α * A b w') (fun b w' => c b * B b w')]
        rw [fold_scale K F A (fun _ => α), fold_scale K F B c]
        simp only [A, B, Q, fold_append]
      change bufferAverage v (registerFold K F (fun b w => α * A b w + c b * B b w)
        P (after start L)) = _
      rw [funext row]
      rw [avg_plus]
      rw [avg_scale, avg_scale]
      unfold c
      have qc : after start (L ++ Q) = !(after (after start L) P) := by
        simp only [Q, after_append]
        rfl
      rw [← qc]
      change α * bufferAverage v (registerFold K F (registerFold K' F one N) Q (after start L)) +
        β * bufferAverage v (registerFold K' F one N (after start (L ++ Q))) *
          bufferAverage v (registerFold K F one Q (after start L)) = _
      change bufferAverage v (registerFold K' F one N (after start (L ++ Q))) = _ at ft
      rw [fQ, ft, fh, eq]
      simp only [List.nil_append, List.map_append, List.prod_append]
      calc
        _ = (α + β) * ((Q.map p).prod * (N.map p).prod) := by rw [add_mul]; ac_rfl
        _ = _ := by rw [hab, one_mul]
  simpa only [List.nil_append, registerFold, after] using go E [] [] [] (by simp)

end ExactBoundaryCuts

section UncutSegment
variable {S D : Type*} [Fintype S]

private theorem color_zero (b : Bool) : on b 0 = b := by cases b <;> decide

private theorem color_shift (b : Bool) (n : ℤ) :
    on b (n+1) = on (!b) n := by
  cases b with
  | false => simp [on,slot]
  | true => simp [on,slot]; omega

private theorem shift_castSucc {n : ℕ} (i : Fin n) :
    i.succ.castSucc = i.castSucc.succ := rfl

private theorem path_fold (K : Bool → S → S → ℝ≥0∞) (F : Bool → D → S → ℝ≥0∞)
    (hK : ∀ b x, ∑ y, K b x y = 1) (n : ℕ) (f : Fin (n + 1) → D) (b : Bool)
    (W : S → ℝ≥0∞) :
    bufferAverage W (registerFold K F (fun _ _ => 1) (List.ofFn f) b) =
      ∑ x : Fin (n+1) → S, W (x 0) * (∏ i : Fin n, K (on b i.val) (x i.castSucc) (x i.succ)) *
        ∏ j : Fin (n+1), F (on b j.val) (f j) (x j) := by
  induction n generalizing b W with
  | zero =>
    let eq := Equiv.funUnique (Fin 1) S
    rw [← eq.symm.sum_comp]
    simp only [List.ofFn_succ, List.ofFn_zero, registerFold, mul_one, hK, bufferAverage,
      Finset.univ_eq_empty, Finset.prod_empty]
    apply Finset.sum_congr rfl
    intro x _
    rw [show ∀ g : Fin (0+1) → ℝ≥0∞, (∏ j, g j) = g 0 from Fin.prod_univ_one]
    simp [eq, color_zero]
  | succ n ih =>
    rw [List.ofFn_succ, bufferAverage]
    simp only [registerFold]
    let P : (Fin (n+1+1) → S) → ℝ≥0∞ := fun x =>
      W (x 0) * (∏ i : Fin (n+1), K (on b i.val) (x i.castSucc) (x i.succ)) *
        ∏ j : Fin (n+1+1), F (on b j.val) (f j) (x j)
    change _ = ∑ x, P x
    rw [← (Fin.consEquiv (fun _ : Fin (n+1+1) => S)).sum_comp P, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro x _
    let w : S → ℝ≥0∞ := fun y => W x * F b (f 0) x * K b x y
    have eq :
        W x * (F b (f 0) x * ∑ y, K b x y *
          registerFold K F (fun _ _ => 1) (List.ofFn (fun i => f i.succ)) (!b) y) =
        bufferAverage w
          (registerFold K F (fun _ _ => 1) (List.ofFn (fun i => f i.succ)) (!b)) := by
      unfold bufferAverage w
      simp only [Finset.mul_sum, mul_assoc]
    rw [eq, ih (fun i => f i.succ) (!b) w]
    apply Finset.sum_congr rfl
    intro y _
    simp only [P, w, Fin.consEquiv, Equiv.coe_fn_mk, Fin.prod_univ_succ,
      Fin.cons_zero, Fin.cons_succ, Fin.val_zero, Nat.cast_zero, color_zero,
      shift_castSucc, Fin.val_succ, Nat.cast_succ]
    rw [show on b ((0 : ℤ) + 1) = !b by simpa only [zero_add, color_zero] using on_next b 0]
    have ch (i : ℤ) : on b (i + 1) = on (!b) i := color_shift b i
    simp [ch]
    ac_rfl

end UncutSegment

section OriginalRawRegister
private def oldRow (k : ℕ) (b : Bool) (x y : Buffer k) : ℝ≥0∞ :=
  ENNReal.ofReal (old (appendPerm (2*k+1) (Word k)) (b,x) (!b,y))

private def uniformBuffer (k : ℕ) (_ : Buffer k) : ℝ≥0∞ :=
  ENNReal.ofReal (unif (Buffer k))

private theorem oldRow_unit (k : ℕ) (b : Bool) (x : Buffer k) :
    (∑ y, oldRow k b x y) = 1 := by
  unfold oldRow
  rw [← ENNReal.ofReal_sum_of_nonneg (fun y _ => old_nonneg _ _ (!b,y))]
  have eq : (∑ y, old (appendPerm (2*k+1) (Word k)) (b,x) (!b,y)) = 1 := by
    cases b <;> simp [old, forget_row]
  rw [eq, ENNReal.ofReal_one]

private theorem old_path_weights (k n : ℕ) (b : Bool) (x : Fin (n + 1) → Buffer k) :
    uniformBuffer k (x 0) *
      (∏ i : Fin n, oldRow k (on b i.val) (x i.castSucc) (x i.succ)) =
        blockMass k b (pad x) n := by
  unfold blockMass uniformBuffer
  congr 1
  rw [← Fin.prod_univ_eq_prod_range]
  apply Finset.prod_congr rfl
  intro i _
  have hj : (i : ℕ) < n+1 := Nat.lt_succ_of_lt i.isLt
  have hj' : (i : ℕ)+1 < n+1 := Nat.succ_lt_succ i.isLt
  simp only [oldRow, regAt, pad, dite_eq_left hj, dite_eq_left hj']
  have c : (slot b ((i : ℤ)+1)).1 = !(on b i.val) := on_next b i.val
  rw [Nat.cast_succ, c]
  rfl

private theorem segment_expectation {D : Type*} (k n : ℕ)
    (F : Bool → D → Buffer k → ℝ≥0∞) (f : Fin (n + 1) → D) (b : Bool) :
    bufferAverage (uniformBuffer k)
        (registerFold (oldRow k) F (fun _ _ => 1) (List.ofFn f) b) =
      ∫⁻ w, ∏ i : Fin (n+1), F (on b i.val) (f i) (visitWords k b n w i) ∂iid k := by
  let H (x : Fin (n+1) → Buffer k) := ∏ i : Fin (n+1), F (on b i.val) (f i) (x i)
  rw [path_fold (oldRow k) F (oldRow_unit k)]
  change _ = ∫⁻ w, H (visitWords k b n w) ∂iid k
  rw [← lintegral_map (measurable_of_countable H) (visitWords_meas k b n), lintegral_fintype]
  apply Finset.sum_congr rfl
  intro x _
  rw [visitWords_atom k b n x, ← old_path_weights k n b x]
  exact mul_comm _ _

private theorem unif_mass (k : ℕ) (b : Bool) :
    ENNReal.ofReal (unif (alphabet k b)) = (Fintype.card (alphabet k b) : ℝ≥0∞)⁻¹ := by
  have hp : (0 : ℝ) < Fintype.card (alphabet k b) := by
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨readMark k b 0⟩
  simp [unif, ENNReal.ofReal_inv_of_pos hp]

private theorem selected_mark_reward (k : ℕ) (I : Finset Ix)
    (small : colorSites true I = ∅ ∨ (colorSites false I).card < 2 * (k + 1))
    (F : (i : Ix) → alphabet k i.1 → ℝ≥0∞) :
    (∫⁻ w, ∏ i ∈ I, F i (mark k w i) ∂iid k) =
      ∏ i ∈ I, ∑ m, ENNReal.ofReal (unif (alphabet k i.1)) * F i m := by
  let A := colorSites false I
  let S := colorSites true I
  have idx : selected A S = I := selected_colors I
  have raw : (iid k).map (observe k S A) = fair ((A → Word k) × (S → F₂)) := by
    rcases small with hs | hs
    · rw [show S = ∅ from hs]
      exact only_a_marks k A
    · exact uniform_marks k S A hs
  let f (i : A) (m : Word k) := F (false,i) m
  let g (j : S) (m : F₂) := F (true,j) m
  let H (x : (A → Word k) × (S → F₂)) := (∏ i, f i (x.1 i)) * (∏ j, g j (x.2 j))
  have eq (w : Env k) : (∏ i ∈ I, F i (mark k w i)) = H (observe k S A w) := by
    rw [← idx, selected_prod]
    dsimp only [mark, readMark, observe, AddMonoidHom.coe_mk, ZeroHom.coe_mk, H, f, g]
    simp only [buffer_center]
    rfl
  simp_rw [eq]
  rw [← lintegral_map (measurable_of_countable H) (observe_meas k S A), raw]
  change (∫⁻ v : (A → Word k) × (S → F₂), (∏ i, f i (v.1 i)) * (∏ j, g j (v.2 j)) ∂fair _) = _
  rw [finite_fair_product f g, ← idx, selected_prod]
  simp only [f, g, unif_mass]
  rfl

end OriginalRawRegister

/-- Colors of inspected visits; none means the actual completed visit is
unconstrained, not removed from time or from the register evolution. -/
def inspectedColors (b : Bool) : List (Option (Set ℝ)) → List Bool
  | [] => []
  | none :: es => inspectedColors (!b) es
  | some _ :: es => b :: inspectedColors (!b) es

/-- Original marking bound. A-only and B-only arbitrary finite selections
are included, as are all selections of size at most 2(k+1). -/
def admissibleInspection (k : ℕ) (b : Bool) (E : List (Option (Set ℝ))) : Prop :=
  (inspectedColors b E).count true = 0 ∨ (inspectedColors b E).count false < 2*(k+1)

private theorem colors_append (b : Bool) (L R : List (Option (Set ℝ))) :
    inspectedColors b (L ++ R) = inspectedColors b L ++ inspectedColors (after b L) R := by
  induction L generalizing b with
  | nil => rfl
  | cons e L ih =>
    cases e <;> simp only [List.cons_append, inspectedColors, after, ih]

private theorem segment_admissible (k : ℕ) (b : Bool) (L Q R : List (Option (Set ℝ)))
    (h : admissibleInspection k b (L ++ Q ++ R)) : admissibleInspection k (after b L) Q := by
  unfold admissibleInspection at *
  simp only [colors_append, List.count_append, after_append] at h
  rcases h with h|h
  · exact Or.inl (by omega)
  · exact Or.inr (by omega)

private theorem color_count (n : ℕ) (e : Fin n → Option (Set ℝ)) (b c : Bool) :
    (inspectedColors b (List.ofFn e)).count c =
      ∑ i : Fin n, if (e i).isSome ∧ on b i.val = c then (1:ℕ) else 0 := by
  induction n generalizing b with
  | zero => simp [inspectedColors]
  | succ n ih =>
    rw [List.ofFn_succ, Fin.sum_univ_succ]
    cases e 0 <;> simp [inspectedColors, color_zero, ih, Fin.val_succ, Nat.cast_succ,
      color_shift, List.count_cons, add_comm]

private theorem slot_color_count (n : ℕ) (e : Fin (n + 1) → Option (Set ℝ)) (b c : Bool) :
    (colorSites c ((Finset.univ.filter fun i => (e i).isSome).map (slotEmb b n))).card =
      (inspectedColors b (List.ofFn e)).count c := by
  let I := (Finset.univ.filter fun i => (e i).isSome).map (slotEmb b n)
  have sm :
      I.filter (fun i : Ix => i.1 = c) =
        (Finset.univ.filter fun i : Fin (n+1) => (e i).isSome ∧ on b i.val = c).map
          (slotEmb b n) := by
    ext i
    simp only [I, Finset.mem_filter, Finset.mem_map, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨j, hj, rfl⟩, h⟩
      exact ⟨j, ⟨hj,h⟩, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨⟨j, hj.1, rfl⟩, hj.2⟩
  have inj : Set.InjOn (Prod.snd : Ix → ℤ) ↑(I.filter (fun i : Ix => i.1 = c)) := by
    intro i hi j hj eq
    exact Prod.ext ((Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hj).2.symm) eq
  change (colorSites c I).card = _
  rw [colorSites, Finset.card_image_of_injOn inj, sm, Finset.card_map,
    Finset.card_eq_sum_ones, Finset.sum_filter, color_count]

section PhysicalCutWord
variable (k : ℕ) {a : ℝ} (u : (b : Bool) → Design (alphabet k b) a)
  (J B : ℕ) (ha : 0 < a) (G : ∀ i, Guarantees B J (u i).D (u i).g a)
  (cal : ∀ c j, target (u c).g j = unif (alphabet k c))
local notation "Wm" => wordMachine k u J B ha G cal
local notation "Col" => fun z : Site Wm => Prod.fst (Prod.fst (Sigma.fst z))

private def exponentialPay : Option (Set ℝ) → ℝ≥0∞
  | none => 1
  | some E => expBand E

private def physicalPay (b : Bool) (E : Option (Set ℝ)) (z : Buffer k) : ℝ≥0∞ :=
  match E with
  | none => 1
  | some e => wholeBand k u J B ha G cal e (b,z)

private def markPay (b : Bool) (E : Option (Set ℝ)) (m : alphabet k b) : ℝ≥0∞ :=
  match E with
  | none => 1
  | some e => markBand k u J B b e m

private theorem uncut_exact (L : List (Option (Set ℝ))) (b : Bool)
    (h : admissibleInspection k b L) (m : ∀ e, some e ∈ L → MeasurableSet e) :
    bufferAverage (uniformBuffer k)
        (registerFold (oldRow k) (physicalPay k u J B ha G cal) (fun _ _ => 1) L b) =
      (L.map exponentialPay).prod := by
  classical
  cases L with
  | nil =>
    simp only [registerFold, List.map_nil, List.prod_nil, bufferAverage, mul_one, uniformBuffer]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => (unif_pos (Buffer k)).le),
      unif_sum, ENNReal.ofReal_one]
  | cons E L =>
    let f : Fin (L.length+1) → Option (Set ℝ) := (E::L).get
    let emb := slotEmb b L.length
    let used := Finset.univ.filter fun j : Fin (L.length+1) => (f j).isSome
    let I := used.map emb
    have rE : List.ofFn f = E :: L := List.ofFn_get _
    have size : colorSites true I = ∅ ∨ (colorSites false I).card < 2*(k+1) := by
      have counts c : (colorSites c I).card = (inspectedColors b (E::L)).count c := by
        rw [← rE]; exact slot_color_count L.length f b c
      rcases h with h|h
      · exact Or.inl (Finset.card_eq_zero.mp ((counts true).trans h))
      · exact Or.inr ((counts false).trans_lt h)
    let label (i : Ix) := if hi : i ∈ Set.range emb then f hi.choose else none
    have lab (j : Fin (L.length+1)) : label (emb j) = f j := by
      unfold label
      rw [dite_eq_left (Set.mem_range_self j)]
      congr 1
      exact emb.injective (Set.mem_range_self j).choose_spec
    let pay (i : Ix) (t : alphabet k i.1) := markPay k u J B i.1 (label i) t
    rw [← rE, segment_expectation]
    have env_eq (w : Env k) :
        (∏ j : Fin (L.length+1),
          physicalPay k u J B ha G cal (on b j.val) (f j) (visitWords k b L.length w j)) =
          ∏ i ∈ I, pay i (mark k w i) := by
      unfold I used
      rw [Finset.prod_map, Finset.prod_filter]
      apply Finset.prod_congr rfl
      intro j _
      dsimp only [pay]
      rw [lab]
      cases f j with
      | none => simp [physicalPay]
      | some e =>
        simp only [Option.isSome_some, ↓reduceIte, physicalPay, markPay]
        change wholeBand k u J B ha G cal e (on b j.val, visitWords k b L.length w j) =
          markBand k u J B (on b j.val) e
            (readMark k (on b j.val) (visitWords k b L.length w j))
        exact wholeBand_mark k u J B ha G cal _ e
    simp_rw [env_eq]
    rw [selected_mark_reward k I size pay]
    unfold I used
    rw [Finset.prod_map, Finset.prod_filter, List.map_ofFn, List.prod_ofFn]
    apply Finset.prod_congr rfl
    intro j _
    dsimp only [pay]
    rw [lab]
    cases hj : f j with
    | none => simp [hj, exponentialPay]
    | some e =>
      have hh : some e ∈ E :: L := by rw [← rE, List.mem_ofFn]; exact ⟨j,hj⟩
      simp only [Function.comp_apply, hj, Option.isSome_some, ↓reduceIte, markPay, exponentialPay]
      exact pooled_native_mark k u J B ha G cal (emb j).1 e (m e hh)


private def mixedRow (J : ℕ) (b : Bool) (x y : Buffer k) : ℝ≥0∞ :=
  ENNReal.ofReal (1-d J) * oldRow k b x y + ENNReal.ofReal (d J) * uniformBuffer k y

private theorem reg_literal_cut (b : Bool) (x y : Buffer k) :
    ENNReal.ofReal ((Wm).reg (b,x) (!b,y)) = mixedRow k J b x y := by
  rw [actual_move k u J B ha G cal]
  simp [mixedRow, oldRow, uniformBuffer, cutRow]

private theorem real_word_fold (E : List (Option (Set ℝ))) (b : Bool) (x : Buffer k) :
    wholeWord k u J B ha G cal (E.map (fun e => e.getD univ)) (b,x) =
      registerFold (mixedRow k J) (physicalPay k u J B ha G cal) (fun _ _ => 1) E b x := by
  induction E generalizing b x with
  | nil => rfl
  | cons E es ih =>
    have head :
        wholeBand k u J B ha G cal (E.getD univ) (b,x) =
          physicalPay k u J B ha G cal b E x := by
      cases E <;> simp [physicalPay, wholeBand_normalized k u J B ha G cal]
    simp only [List.map_cons, wholeWord, registerFold, head]
    congr 1
    rw [Fintype.sum_prod_type, Fintype.sum_bool]
    have same (y : Buffer k) : (Wm).reg (b,x) (b,y) = 0 :=
      same_colour_register k u J B ha G cal (b,x) (b,y) rfl
    simp_rw [← reg_literal_cut k u J B ha G cal]
    cases b <;> simp [same, ih]

private theorem native_fold_exact (E : List (Option (Set ℝ))) (b : Bool)
    (h : admissibleInspection k b E) (me : ∀ e, some e ∈ E → MeasurableSet e) :
    bufferAverage (uniformBuffer k)
        (registerFold (mixedRow k J) (physicalPay k u J B ha G cal) (fun _ _ => 1) E b) =
      (E.map exponentialPay).prod := by
  unfold mixedRow
  apply literal_cut_average
  · rw [← ENNReal.ofReal_add (sub_nonneg.mpr (d_one J)) (d_pos J).le,
        sub_add_cancel, ENNReal.ofReal_one]
  · exact oldRow_unit k
  · intro L Q R eq
    have small : admissibleInspection k (after b L) Q := segment_admissible k b L Q R (eq ▸ h)
    exact uncut_exact k u J B ha G cal Q (after b L) small
      (fun e he => me e (by rw [eq]; simp [he]))

private theorem entered_uncapped_word (hB : 0 < B) (nm : (∑ x, rho Wm x) = 1)
    [MeasurableSpace (Site Wm)] [MeasurableSingletonClass (Site Wm)]
    (P : Measure (RegularPath (Site Wm))) [IsProbabilityMeasure P]
    (law : hiddenLaw (rivalSkeleton (wordRival k u J B ha G cal hB nm)) (P.map Subtype.val))
    (Es : List (Set ℝ)) (me : ∀ e ∈ Es, MeasurableSet e) (a₀ : ℝ) (ha₀ : 0 ≤ a₀)
    (w : Reg k) :
    (∑ l, ∑ i, ENNReal.ofReal ((Wm).entry w l i) *
      pinned (wordRival k u J B ha G cal hB nm) P a₀ ⟨(w,l),i⟩
        (observeReg Col ⁻¹' completeBandEvent a₀ w.1 Es)) =
      wholeWord k u J B ha G cal Es w := by
  classical
  let C := wordRival k u J B ha G cal hB nm
  let E (n : ℕ) := observeReg Col ⁻¹'
    {m : Film | hits (capHorizon a₀ Es n) m a₀ w.1 (cappedBands Es n)}
  have emono : Monotone E := fun _ _ hn => Set.preimage_mono (capEvent_mono a₀ Es w.1 hn)
  have pinned_sup (x : Site Wm) :
      pinned C P a₀ x (observeReg Col ⁻¹' completeBandEvent a₀ w.1 Es) =
        ⨆ n, pinned C P a₀ x (E n) := by
    rw [completeBandEvent, Set.preimage_iUnion]; exact emono.measure_iUnion
  change (∑ l, ∑ i, ENNReal.ofReal ((Wm).entry w l i) * pinned C P a₀ ⟨(w,l),i⟩
    (observeReg Col ⁻¹' completeBandEvent a₀ w.1 Es)) = _
  let q l i n := ENNReal.ofReal ((Wm).entry w l i) * pinned C P a₀ ⟨(w,l),i⟩ (E n)
  have qm l i : Monotone (q l i) := fun _ _ hn => mul_le_mul' le_rfl (measure_mono (emono hn))
  simp_rw [pinned_sup, ENNReal.mul_iSup]
  change (∑ l, ∑ i, ⨆ n, q l i n) = _
  have h1 l : (∑ i, ⨆ n, q l i n) = ⨆ n, ∑ i, q l i n :=
    sum_sup_nat Finset.univ (q l) (fun i _ => qm l i)
  simp_rw [h1]
  rw [sum_sup_nat Finset.univ (fun l n => ∑ i, q l i n)
    (fun l _ => sum_mono_nat Finset.univ (q l) (fun i _ => qm l i)),
    wholeWord_exhaust]
  apply iSup_congr
  intro n
  have valid : validWord (cappedBands Es n) := by
    intro a ha'
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp ha'
    exact ⟨Nat.cast_nonneg n, me e he⟩
  have room : a₀ + budget (cappedBands Es n) ≤ capHorizon a₀ Es n := by
    unfold capHorizon
    linarith only [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
  exact entered_word_readback k u J B ha G cal hB nm P law (cappedBands Es n) valid
    a₀ (capHorizon a₀ Es n) ha₀ room w

/-- In the same actual finite word machine, conditional on a stationary
entry of the given color, any admissible selected finite word of complete
visits is exactly the product of mean-one exponential tests. Unselected
durations are integrated out on the actual, uncapped path. In particular
there is no reset of the observed clock. -/
theorem native_palm_selected_exp (hB : 0 < B) (nm : (∑ x, rho Wm x) = 1)
    [MeasurableSpace (Site Wm)] [MeasurableSingletonClass (Site Wm)]
    (P : Measure (RegularPath (Site Wm))) [IsProbabilityMeasure P]
    (law : hiddenLaw (rivalSkeleton (wordRival k u J B ha G cal hB nm)) (P.map Subtype.val))
    (E : List (Option (Set ℝ))) (b : Bool) (a₀ : ℝ) (ha₀ : 0 ≤ a₀)
    (h : admissibleInspection k b E) (me : ∀ e, some e ∈ E → MeasurableSet e) :
    (∑ w : Buffer k, ∑ l, ∑ i, ENNReal.ofReal
      (2 * ∑ z : Site Wm, rho Wm z * cross Wm z ⟨((b,w),l),i⟩) *
        pinned (wordRival k u J B ha G cal hB nm) P a₀ ⟨((b,w),l),i⟩
          (observeReg Col ⁻¹' completeBandEvent a₀ b (E.map (fun e => e.getD univ)))) =
      (E.map (fun e => e.elim 1 expBand)).prod := by
  classical
  let Es := E.map (fun e => e.getD univ)
  have mEs : ∀ e ∈ Es, MeasurableSet e := by
    intro e he
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp he
    cases x
    · exact MeasurableSet.univ
    · exact me _ hx
  have val (w : Buffer k) (l) (i) :
      2 * (∑ z : Site Wm, rho Wm z * cross Wm z ⟨((b,w),l),i⟩) =
        unif (Buffer k) * (Wm).entry (b,w) l i := by
    have arr : (∑ z : Site Wm, rho Wm z * cross Wm z ⟨((b,w),l),i⟩) =
        (Wm).ν (b,w) * (Wm).entry (b,w) l i := by
      rw [sum_site Wm]
      exact (Wm).arrival_flux (b,w) l i
    rw [arr]
    change 2 * (palmRow (Buffer k) (b,w) * (Wm).entry (b,w) l i) = _
    unfold palmRow
    ring
  simp_rw [val, ENNReal.ofReal_mul (unif_pos (Buffer k)).le, mul_assoc, ← Finset.mul_sum]
  rw [Finset.mul_sum]
  have row (w : Buffer k) :
      (∑ l, ∑ i, ENNReal.ofReal ((Wm).entry (b,w) l i) *
        pinned (wordRival k u J B ha G cal hB nm) P a₀ ⟨((b,w),l),i⟩
          (observeReg Col ⁻¹' completeBandEvent a₀ b Es)) =
        registerFold (mixedRow k J) (physicalPay k u J B ha G cal) (fun _ _ => 1) E b w :=
    (entered_uncapped_word k u J B ha G cal hB nm P law Es mEs a₀ ha₀ (b,w)).trans
      (real_word_fold k u J B ha G cal E b w)
  have ae :
      (∑ w : Buffer k, ENNReal.ofReal (unif (Buffer k)) *
        (∑ l, ∑ i, ENNReal.ofReal ((Wm).entry (b,w) l i) *
          pinned (wordRival k u J B ha G cal hB nm) P a₀ ⟨((b,w),l),i⟩
            (observeReg Col ⁻¹' completeBandEvent a₀ b Es))) =
        bufferAverage (uniformBuffer k)
          (registerFold (mixedRow k J) (physicalPay k u J B ha G cal) (fun _ _ => 1) E b) := by
    unfold bufferAverage uniformBuffer
    exact Finset.sum_congr rfl (fun w _ => congrArg (ENNReal.ofReal (unif (Buffer k)) * ·) (row w))
  rw [ae]
  rw [native_fold_exact k u J B ha G cal E b h me]
  congr 1
  apply List.map_congr_left
  intro e _
  cases e <;> rfl

end PhysicalCutWord

/-- The admissible markings include all selections through the original
low-order threshold, and arbitrarily many visits of either single color. -/
theorem standard_inspections_admissible (k : ℕ) (b : Bool) (E : List (Option (Set ℝ)))
    (h : (inspectedColors b E).length ≤ 2 * (k + 1) ∨
      ∃ c, ∀ q ∈ inspectedColors b E, q = c) :
    admissibleInspection k b E := by
  let L := inspectedColors b E
  change L.length ≤ 2*(k+1) ∨ (∃ c, ∀ q ∈ L, q = c) at h
  change L.count true = 0 ∨ L.count false < 2*(k+1)
  rcases h with small | ⟨c,hc⟩
  · have counts (U : List Bool) : U.count false + U.count true = U.length := by
      induction U with
      | nil => rfl
      | cons s U ih =>
        cases s <;> simp <;> omega
    by_cases z : L.count true = 0
    · exact Or.inl z
    · exact Or.inr (by have p := counts L; omega)
  · cases c
    · exact Or.inl (List.count_eq_zero_of_not_mem (fun e => Bool.noConfusion (hc true e)))
    · have z : L.count false = 0 :=
        List.count_eq_zero_of_not_mem (fun e => Bool.noConfusion (hc false e))
      exact Or.inr (by omega)


section UncutReflection
open scoped NNReal

private theorem reflect_mark_pay (k : ℕ) (z : ℤ) (w : Env k) (i : Ix)
    (F : (b : Bool) → alphabet k b → ℝ≥0∞) :
    F i.1 (mark k (relabel (reflect z) w) i) =
      F (refIx z i).1 (mark k w (refIx z i)) := by
  rcases i with ⟨b,i⟩
  cases b
  · change F false (centerWord k (buffer k (relabel (reflect z) w) i)) =
      F false (centerWord k (buffer k w (z-i)))
    simp only [buffer_center, relabel, reflect, Equiv.coe_fn_mk]
  · exact congrArg (F true) (reflected_digit k z i w)

private def shiftBit (b : Bool) : ℤ := if b then 1 else 0

private theorem refl_slot (b : Bool) (n i : ℤ) :
    let c := on b n
    let z := (n + shiftBit b + shiftBit c) / 2
    refIx z (slot b i) = slot c (n-i) := by
  dsimp only
  unfold on slot
  cases b <;> simp [shiftBit, refIx] <;> split_ifs <;> constructor <;> omega

private theorem fin_rev_cast (n : ℕ) (i : Fin (n + 1)) :
    ((Fin.rev i).val : ℤ) = (n : ℤ) - (i.val : ℤ) := by
  have hi : i.val ≤ n := Nat.lt_succ_iff.mp i.isLt
  have eq : (Fin.rev i).val = n - i.val := by simp [Fin.val_rev]
  rw [eq, Nat.cast_sub hi]

private theorem old_vector_reverse {D : Type*} (k n : ℕ) (b : Bool)
    (F : Bool → D → Buffer k → ℝ≥0∞)
    (R : (c : Bool) → D → alphabet k c → ℝ≥0∞)
    (ρ : ∀ c e x, F c e x = R c e (readMark k c x))
    (f : Fin (n + 1) → D) :
    bufferAverage (uniformBuffer k) (registerFold (oldRow k) F (fun _ _ => 1) (List.ofFn f) b) =
      bufferAverage (uniformBuffer k)
        (registerFold (oldRow k) F (fun _ _ => 1) (List.ofFn (fun i => f (Fin.rev i)))
          (on b n)) := by
  let c := on b (n : ℤ)
  let z := ((n : ℤ) + shiftBit b + shiftBit c)/2
  let V (w : Env k) :=
    ∏ i : Fin (n+1), R (slot b i.val).1 (f i) (mark k w (slot b i.val))
  let M (w : Env k) :=
    ∏ i : Fin (n+1), R (slot c i.val).1 (f (Fin.rev i)) (mark k w (slot c i.val))
  have measV : Measurable V := by
    unfold V
    exact Finset.measurable_fun_prod _ fun i _ =>
      (measurable_of_countable (R (slot b i.val).1 (f i) ∘ readMark k (slot b i.val).1)).comp
        (mark_meas k (slot b i.val))
  rw [segment_expectation, segment_expectation]
  simp_rw [ρ]
  change (∫⁻ w, V w ∂iid k) = ∫⁻ w, M w ∂iid k
  rw [← (iid_permute k (reflect z)).lintegral_comp measV]
  apply lintegral_congr
  intro w
  unfold V M
  let e : Equiv.Perm (Fin (n+1)) := Fin.revPerm
  rw [← Equiv.prod_comp e
      (fun j => R (slot b j.val).1 (f j) (mark k (relabel (reflect z) w) (slot b j.val)))]
  apply Finset.prod_congr rfl
  intro i _
  change R (slot b (Fin.rev i).val).1 (f (Fin.rev i))
    (mark k (relabel (reflect z) w) (slot b (Fin.rev i).val)) = _
  rw [reflect_mark_pay k z w (slot b (Fin.rev i).val) (fun c => R c (f (Fin.rev i)))]
  have h : refIx z (slot b (Fin.rev i).val) = slot c i.val := by
    rw [fin_rev_cast]
    have hh := refl_slot b (n : ℤ) ((n : ℤ) - (i.val : ℤ))
    dsimp only at hh
    rw [show (n : ℤ) - ((n : ℤ) - (i.val : ℤ)) = (i.val : ℤ) by ring] at hh
    exact hh
  rw [h]

end UncutReflection

section CutPartitions
variable {S D : Type*} [Fintype S]

private def liftBlocks (cut : Bool) (xs : List ℕ) : List ℕ :=
  if cut then 1 :: xs else
    match xs with
    | [] => [1]
    | x :: xs => (x+1) :: xs

private def headCut : List ℕ → Bool
  | [] => false
  | x :: _ => decide (x = 1)

private def dropBoundary : List ℕ → List ℕ
  | [] => []
  | x :: xs => if x = 1 then xs else (x-1) :: xs

private def liftPartition (n : ℕ) (q : Bool) (c : Composition (n + 1)) : Composition (n+1+1) where
  blocks := liftBlocks q c.blocks
  blocks_pos := by
    cases q with
    | true =>
      intro i hi
      change i ∈ 1 :: c.blocks at hi
      rcases List.mem_cons.mp hi with rfl | h
      · exact Nat.zero_lt_one
      · exact c.blocks_pos h
    | false =>
      cases h : c.blocks with
      | nil => simp [liftBlocks]
      | cons x xs =>
        intro i hi
        change i ∈ (x+1)::xs at hi
        rcases List.mem_cons.mp hi with rfl | hh
        · omega
        · exact c.blocks_pos (by rw [h]; exact List.mem_cons_of_mem _ hh)
  blocks_sum := by
    have h := c.blocks_sum
    cases q <;> cases e : c.blocks <;> simp [liftBlocks,e] at h ⊢ <;> omega

private def priorPartition (n : ℕ) (c : Composition (n + 1 + 1)) : Composition (n+1) where
  blocks := dropBoundary c.blocks
  blocks_pos := by
    intro i hi
    cases h : c.blocks with
    | nil => simp [h, dropBoundary] at hi
    | cons x xs =>
      have pos : 0 < x := c.blocks_pos (by rw [h]; exact List.mem_cons_self)
      rw [h] at hi
      change i ∈ (if x = 1 then xs else (x-1)::xs) at hi
      by_cases e : x = 1
      · rw [ite_eq_left e] at hi
        exact c.blocks_pos (by rw [h]; exact List.mem_cons_of_mem _ hi)
      · rw [ite_eq_right e] at hi
        rcases List.mem_cons.mp hi with rfl | hi
        · omega
        · exact c.blocks_pos (by rw [h]; exact List.mem_cons_of_mem _ hi)
  blocks_sum := by
    have e := c.blocks_sum
    cases h : c.blocks with
    | nil => simp [h] at e
    | cons x xs =>
      have pos : 0 < x := c.blocks_pos (by rw [h]; exact List.mem_cons_self)
      rw [h] at e
      simp [dropBoundary]
      split_ifs <;> simp_all <;> omega

private def extendPartition (n : ℕ) : Bool × Composition (n+1) ≃ Composition (n+1+1) where
  toFun p := liftPartition n p.1 p.2
  invFun c := (headCut c.blocks, priorPartition n c)
  left_inv := by
    rintro ⟨b,c⟩
    have ne : c.blocks ≠ [] := by simp
    obtain ⟨x,xs,h⟩ := List.exists_cons_of_ne_nil ne
    have pos : 0 < x := c.blocks_pos (by rw [h]; exact List.mem_cons_self)
    apply Prod.ext
    · cases b <;> simp [liftPartition, liftBlocks, headCut, h]; omega
    · apply Composition.ext
      cases b <;> simp [liftPartition, priorPartition, dropBoundary, liftBlocks, h]
      omega
  right_inv := by
    intro c
    have ne : c.blocks ≠ [] := by simp
    obtain ⟨x,xs,h⟩ := List.exists_cons_of_ne_nil ne
    have pos : 0 < x := c.blocks_pos (by rw [h]; exact List.mem_cons_self)
    apply Composition.ext
    by_cases one : x = 1
    · simp [liftPartition, priorPartition, dropBoundary, liftBlocks, headCut, h, one]
    · simp [liftPartition, priorPartition, dropBoundary, liftBlocks, headCut, h, one]
      omega

private def partitionPay (K : Bool → S → S → ℝ≥0∞) (F : Bool → D → S → ℝ≥0∞)
    (v : S → ℝ≥0∞) : List (List D) → Bool → S → ℝ≥0∞
  | [], _, _ => 1
  | E::Es, b, w =>
    registerFold K F (fun _ _ => 1) E b w *
      bufferAverage v (partitionPay K F v Es (after b E))

end CutPartitions

private theorem after_flip {D : Type*} (b : Bool) (L : List D) :
    after (!b) L = !(after b L) := by
  induction L generalizing b with
  | nil => rfl
  | cons e L ih =>
    simp only [after, Bool.not_not]
    rw [ih b, Bool.not_not]

private theorem after_on {D : Type*} (b : Bool) (L : List D) :
    after b L = on b (L.length : ℤ) := by
  induction L generalizing b with
  | nil => exact (color_zero b).symm
  | cons e L ih =>
    rw [after, ih, List.length_cons, Nat.cast_succ, color_shift]

private theorem after_undo {D : Type*} (b : Bool) (L : List D) :
    after (after b L) L = b := by
  induction L generalizing b with
  | nil => rfl
  | cons e L ih => simp only [after, after_flip b L, Bool.not_not, ih]

private theorem after_rev {D : Type*} (b : Bool) (L : List D) :
    after b L.reverse = after b L := by rw [after_on, after_on, List.length_reverse]

private theorem reverse_ofFn {D : Type*} {n : ℕ} (f : Fin n → D) :
    (List.ofFn f).reverse = List.ofFn (fun i => f (Fin.rev i)) := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp only [List.getElem_reverse, List.getElem_ofFn, List.length_ofFn]
    apply congrArg f
    apply Fin.ext
    simp [Fin.val_rev]
    omega

private theorem old_block_reverse {D : Type*} (k : ℕ) (b : Bool) (L : List D) (hL : L ≠ [])
    (F : Bool → D → Buffer k → ℝ≥0∞)
    (R : (c : Bool) → D → alphabet k c → ℝ≥0∞)
    (ρ : ∀ c e x, F c e x = R c e (readMark k c x)) :
    bufferAverage (uniformBuffer k) (registerFold (oldRow k) F (fun _ _ => 1) L b) =
      bufferAverage (uniformBuffer k)
        (registerFold (oldRow k) F (fun _ _ => 1) L.reverse (!(after b L))) := by
  cases L with
  | nil => exact False.elim (hL rfl)
  | cons e L =>
    let f : Fin (L.length+1) → D := (e::L).get
    have h : List.ofFn f = e::L := List.ofFn_get _
    have color : Bool.not (after b (e::L)) = on b (L.length : ℤ) := by
      rw [after_on, List.length_cons, Nat.cast_succ, on_next, Bool.not_not]
    rw [color, ← h, reverse_ofFn]
    exact old_vector_reverse k L.length b F R ρ f


section CompositionSeries
variable {S D : Type*} [Fintype S]
private def renewalWeight (α β : ℝ≥0∞) {n : ℕ} (c : Composition n) : ℝ≥0∞ :=
  α^(n - c.length) * β^(c.length - 1)

private theorem split_fresh (n : ℕ) (e : D) (E : List D) (c : Composition (n + 1)) :
    (e::E).splitWrtComposition (liftPartition n true c) =
      [e] :: E.splitWrtComposition c := by
  simp [List.splitWrtComposition, liftPartition, liftBlocks, List.splitWrtCompositionAux_cons]

private theorem split_keep (n : ℕ) (e : D) (E : List D) (c : Composition (n + 1)) :
    (e::E).splitWrtComposition (liftPartition n false c) =
      match E.splitWrtComposition c with
      | [] => [[e]]
      | Q :: Qs => (e::Q) :: Qs := by
  cases h : c.blocks <;>
    simp [List.splitWrtComposition, liftPartition, liftBlocks, h,
      List.splitWrtCompositionAux_cons, List.splitWrtCompositionAux]

private theorem not_empty_partition (n : ℕ) (E : List D) (c : Composition (n + 1)) :
    E.splitWrtComposition c ≠ [] := by
  intro e
  have h : c.length = 0 := by simpa only [e, List.length_nil] using
    (List.length_splitWrtComposition E c).symm
  exact Nat.succ_ne_zero _ (c.length_eq_zero.mp h)

private theorem weight_fresh (α β : ℝ≥0∞) (n : ℕ) (c : Composition (n + 1)) :
    renewalWeight α β (liftPartition n true c) = β * renewalWeight α β c := by
  unfold renewalWeight
  have lc : (liftPartition n true c).length = c.length + 1 := rfl
  rw [lc]
  have pp : 0 < c.length := c.length_pos_iff.mpr (Nat.succ_pos _)
  have e : n+1+1-(c.length+1) = n+1-c.length := by omega
  have h : c.length+1-1 = (c.length-1)+1 := by omega
  rw [e, h, pow_succ]
  ac_rfl

private theorem weight_keep (α β : ℝ≥0∞) (n : ℕ) (c : Composition (n + 1)) :
    renewalWeight α β (liftPartition n false c) = α * renewalWeight α β c := by
  obtain ⟨x,xs,h⟩ := List.exists_cons_of_ne_nil (show c.blocks ≠ [] by simp)
  unfold renewalWeight
  have lc : (liftPartition n false c).length = c.length := by
    change (liftBlocks false c.blocks).length = c.blocks.length
    simp [liftBlocks, h]
  rw [lc]
  have lim := c.length_le
  have e : n+1+1-c.length = (n+1-c.length)+1 := by omega
  rw [e,pow_succ]
  ac_rfl

private theorem blocks_fresh_pay (K : Bool → S → S → ℝ≥0∞)
    (F : Bool → D → S → ℝ≥0∞) (v : S → ℝ≥0∞) (hK : ∀ b x, ∑ y, K b x y = 1)
    (e : D) (Qs : List (List D)) (b : Bool) (w : S) :
    partitionPay K F v ([e] :: Qs) b w =
      F b e w * bufferAverage v (partitionPay K F v Qs (!b)) := by
  simp only [partitionPay, registerFold, after, hK, mul_one]

private theorem blocks_keep_pay (K : Bool → S → S → ℝ≥0∞)
    (F : Bool → D → S → ℝ≥0∞) (v : S → ℝ≥0∞)
    (e : D) (Q : List D) (Qs : List (List D)) (b : Bool) (w : S) :
    partitionPay K F v ((e::Q) :: Qs) b w =
      F b e w * ∑ y, K b w y * partitionPay K F v (Q::Qs) (!b) y := by
  simp only [partitionPay, registerFold, after, mul_assoc, Finset.sum_mul]

private theorem composed_renewal (K : Bool → S → S → ℝ≥0∞)
    (F : Bool → D → S → ℝ≥0∞) (v : S → ℝ≥0∞) (hK : ∀ b x, ∑ y, K b x y = 1)
    (hv : ∑ x, v x = 1) (α β : ℝ≥0∞) (hab : α + β = 1)
    (E : List D) (b : Bool) (w : S) :
    registerFold (fun b x y => α * K b x y + β * v y) F (fun _ _ => 1) E b w =
      ∑ c : Composition E.length, renewalWeight α β c *
        partitionPay K F v (E.splitWrtComposition c) b w := by
  let M : Bool → S → S → ℝ≥0∞ := fun c x y => α * K c x y + β * v y
  have mdeg (c : Bool) (x : S) : (∑ y, M c x y) = 1 := by
    unfold M
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hK, hv, mul_one, mul_one, hab]
  induction E generalizing b w with
  | nil =>
    change _ = ∑ c : Composition 0, _
    let : Subsingleton (Composition 0) := ⟨fun x y =>
      ((Composition.eq_ones_iff_le_length).mpr (Nat.zero_le _)).trans
      ((Composition.eq_ones_iff_le_length).mpr (Nat.zero_le _)).symm⟩
    rw [Fintype.sum_subsingleton _ (Composition.ones 0)]
    simp [registerFold,renewalWeight,partitionPay,List.splitWrtComposition,
      List.splitWrtCompositionAux]
  | cons e E ih =>
    cases E with
    | nil =>
      change registerFold M F (fun _ _ => 1) [e] b w = ∑ c : Composition 1, _
      let : Subsingleton (Composition 1) := ⟨fun x y =>
        ((Composition.eq_ones_iff_le_length).mpr (x.length_pos_iff.mpr Nat.zero_lt_one)).trans
        ((Composition.eq_ones_iff_le_length).mpr (y.length_pos_iff.mpr Nat.zero_lt_one)).symm⟩
      rw [Fintype.sum_subsingleton _ (Composition.ones 1)]
      simp [registerFold, mdeg, renewalWeight, partitionPay, List.splitWrtComposition,
        List.splitWrtCompositionAux, bufferAverage, hK, hv]
    | cons e' Es =>
      let E := e'::Es
      let n := Es.length
      let g (c : Composition (n+1)) (y : S) :=
        renewalWeight α β c * partitionPay K F v (E.splitWrtComposition c) (!b) y
      have hi (y : S) : registerFold M F (fun _ _ => 1) E (!b) y =
          ∑ c : Composition (n+1), g c y := ih (!b) y
      let R (c : Composition (n+1+1)) : ℝ≥0∞ :=
        renewalWeight α β c * partitionPay K F v ((e::E).splitWrtComposition c) b w
      change F b e w * (∑ y, M b w y * registerFold M F (fun _ _ => 1) E (!b) y) = ∑ c, R c
      rw [← Equiv.sum_comp (extendPartition n) R, Fintype.sum_prod_type, Fintype.sum_bool]
      have fresh (c : Composition (n+1)) :
          R (liftPartition n true c) =
            F b e w * ∑ y, (β * v y) * g c y := by
        dsimp only [R]
        rw [weight_fresh, split_fresh, blocks_fresh_pay K F v hK]
        unfold bufferAverage g
        simp only [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro y _
        ac_rfl
      have keep (c : Composition (n+1)) :
          R (liftPartition n false c) =
            F b e w * ∑ y, (α * K b w y) * g c y := by
        dsimp only [R]
        rw [weight_keep, split_keep]
        obtain ⟨Q,Qs,eq⟩ := List.exists_cons_of_ne_nil (not_empty_partition n E c)
        rw [eq]
        simp only [blocks_keep_pay, g, eq, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro y _
        ac_rfl
      change _ = (∑ c, R (liftPartition n true c)) + ∑ c, R (liftPartition n false c)
      rw [add_comm (∑ c, R (liftPartition n true c)) (∑ c, R (liftPartition n false c))]
      simp_rw [hi]
      simp only [M, add_mul, Finset.sum_add_distrib, mul_add]
      rw [Finset.mul_sum,Finset.mul_sum]
      congr 1
      · simp_rw [keep, Finset.mul_sum]
        rw [Finset.sum_comm]
      · simp_rw [fresh, Finset.mul_sum]
        rw [Finset.sum_comm]

end CompositionSeries

section PartitionReflection
variable {S D : Type*} [Fintype S]

private def mirrorCompositions (E : List D) :
    Composition E.length ≃ Composition E.reverse.length where
  toFun c := c.reverse.cast (by simp)
  invFun c := (c.cast (by simp)).reverse
  left_inv c := by apply Composition.ext; simp
  right_inv c := by apply Composition.ext; simp

private theorem reverse_split (E : List D) (c : Composition E.length) :
    E.reverse.splitWrtComposition (mirrorCompositions E c) =
      (E.splitWrtComposition c).reverse.map List.reverse := by
  rw [List.eq_iff_flatten_eq]
  constructor
  · rw [List.flatten_splitWrtComposition, List.map_reverse, ← List.reverse_flatten,
      List.flatten_splitWrtComposition]
  · rw [List.map_length_splitWrtComposition]
    simp [mirrorCompositions, List.map_map, Function.comp_def, List.map_reverse,
      List.map_length_splitWrtComposition]

private theorem reverse_weight (E : List D) (c : Composition E.length) (α β : ℝ≥0∞) :
    renewalWeight α β (mirrorCompositions E c) = renewalWeight α β c := by
  change α^(E.reverse.length - (mirrorCompositions E c).blocks.length) *
    β^((mirrorCompositions E c).blocks.length - 1) =
      α^(E.length - c.blocks.length) * β^(c.blocks.length-1)
  simp [mirrorCompositions]

private def segmentProduct (U : Bool → List D → ℝ≥0∞) : List (List D) → Bool → ℝ≥0∞
  | [], _ => 1
  | Q::Qs, b => U b Q * segmentProduct U Qs (after b Q)

private theorem segment_prod_append (U : Bool → List D → ℝ≥0∞)
    (P Q : List (List D)) (b : Bool) :
    segmentProduct U (P++Q) b =
      segmentProduct U P b * segmentProduct U Q (after b P.flatten) := by
  induction P generalizing b with
  | nil => simp [segmentProduct, after]
  | cons x P ih => simp [segmentProduct, ih, List.flatten_cons, after_append, mul_assoc]

private theorem segment_prod_reverse (U : Bool → List D → ℝ≥0∞)
    (hU : ∀ b L, L ≠ [] → U b L = U (!(after b L)) L.reverse)
    (P : List (List D)) (nonempty : ∀ e ∈ P, e ≠ []) (b : Bool) :
    segmentProduct U P b =
      segmentProduct U (P.reverse.map List.reverse) (!(after b P.flatten)) := by
  induction P generalizing b with
  | nil => rfl
  | cons Q Qs ih =>
    have ne := nonempty Q List.mem_cons_self
    have ih0 := ih (fun e he => nonempty e (List.mem_cons_of_mem _ he)) (after b Q)
    simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
      segment_prod_append, List.flatten_cons, after_append]
    rw [← ih0]
    have color :
        after (!(after (after b Q) Qs.flatten)) (Qs.reverse.map List.reverse).flatten =
          !(after b Q) := by
      rw [List.map_reverse, ← List.reverse_flatten, after_rev, after_flip, after_undo]
    rw [color]
    simp only [segmentProduct,mul_one]
    rw [← hU b Q ne, mul_comm]

private theorem partition_avg_eq (K : Bool → S → S → ℝ≥0∞)
    (F : Bool → D → S → ℝ≥0∞) (v : S → ℝ≥0∞) (hv : ∑ x, v x = 1)
    (P : List (List D)) (b : Bool) :
    bufferAverage v (partitionPay K F v P b) =
      segmentProduct (fun c E => bufferAverage v (registerFold K F (fun _ _ => 1) E c)) P b := by
  induction P generalizing b with
  | nil => simpa only [bufferAverage, partitionPay, segmentProduct, mul_one] using hv
  | cons Q Qs ih =>
    rw [segmentProduct]
    change bufferAverage v (fun w => registerFold K F (fun _ _ => 1) Q b w *
      bufferAverage v (partitionPay K F v Qs (after b Q))) = _
    have e : (fun w => registerFold K F (fun _ _ => 1) Q b w *
        bufferAverage v (partitionPay K F v Qs (after b Q))) =
      (fun w => bufferAverage v (partitionPay K F v Qs (after b Q)) *
        registerFold K F (fun _ _ => 1) Q b w) := by funext w; apply mul_comm
    rw [e, avg_scale, ih]
    apply mul_comm

private theorem average_renewal (K : Bool → S → S → ℝ≥0∞)
    (F : Bool → D → S → ℝ≥0∞) (v : S → ℝ≥0∞) (hK : ∀ b x, ∑ y, K b x y = 1)
    (hv : ∑ x, v x = 1) (α β : ℝ≥0∞) (hab : α + β = 1)
    (E : List D) (b : Bool) :
    bufferAverage v (registerFold (fun b x y => α * K b x y + β * v y) F (fun _ _ => 1) E b) =
      ∑ c : Composition E.length, renewalWeight α β c *
        segmentProduct (fun t L => bufferAverage v (registerFold K F (fun _ _ => 1) L t))
          (E.splitWrtComposition c) b := by
  unfold bufferAverage
  simp_rw [composed_renewal K F v hK hv α β hab E b, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro c _
  calc
    _ = ∑ x, renewalWeight α β c * (v x * partitionPay K F v (E.splitWrtComposition c) b x) := by
      apply Finset.sum_congr rfl
      intro x _
      ac_rfl
    _ = _ := by
      rw [← Finset.mul_sum]
      exact congrArg (renewalWeight α β c * ·)
        (partition_avg_eq K F v hv (E.splitWrtComposition c) b)

end PartitionReflection

section NativeCutReflection
variable {D : Type*}

private theorem refresh_exact_reverse (k : ℕ) (b : Bool) (E : List D)
    (F : Bool → D → Buffer k → ℝ≥0∞)
    (R : (c : Bool) → D → alphabet k c → ℝ≥0∞)
    (ρ : ∀ c e x, F c e x = R c e (readMark k c x))
    (J : ℕ) :
    bufferAverage (uniformBuffer k) (registerFold (mixedRow k J) F (fun _ _ => 1) E b) =
      bufferAverage (uniformBuffer k)
        (registerFold (mixedRow k J) F (fun _ _ => 1) E.reverse (!(after b E))) := by
  let α := ENNReal.ofReal (1-d J)
  let β := ENNReal.ofReal (d J)
  let U (c : Bool) (L : List D) :=
    bufferAverage (uniformBuffer k) (registerFold (oldRow k) F (fun _ _ => 1) L c)
  have hU (c : Bool) (L : List D) (h : L ≠ []) :
      U c L = U (!(after c L)) L.reverse := old_block_reverse k c L h F R ρ
  have hv : ∑ x, uniformBuffer k x = 1 := by
    unfold uniformBuffer
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => (unif_pos (Buffer k)).le),
      unif_sum, ENNReal.ofReal_one]
  have hab : α + β = 1 := by
    unfold α β
    rw [← ENNReal.ofReal_add (sub_nonneg.mpr (d_one J)) (d_pos J).le,
      sub_add_cancel, ENNReal.ofReal_one]
  have e (L : List D) (c : Bool) :
      bufferAverage (uniformBuffer k) (registerFold (mixedRow k J) F (fun _ _ => 1) L c) =
        ∑ t : Composition L.length, renewalWeight α β t *
          segmentProduct U (L.splitWrtComposition t) c :=
    average_renewal (oldRow k) F (uniformBuffer k) (oldRow_unit k) hv α β hab L c
  rw [e, e]
  calc
    _ = ∑ c : Composition E.length, renewalWeight α β (mirrorCompositions E c) *
        segmentProduct U (E.reverse.splitWrtComposition (mirrorCompositions E c))
          (!(after b E)) := by
      apply Finset.sum_congr rfl
      intro c _
      rw [reverse_weight, reverse_split]
      have nonempty (x) (hx : x ∈ E.splitWrtComposition c) : x ≠ [] := by
        have p := List.length_pos_of_mem_splitWrtComposition hx
        intro h
        subst x
        exact Nat.lt_irrefl _ p
      have sym := segment_prod_reverse U hU (E.splitWrtComposition c) nonempty b
      rw [List.flatten_splitWrtComposition] at sym
      exact congrArg (renewalWeight α β c * ·) sym
    _ = _ := Equiv.sum_comp (mirrorCompositions E)
      (fun t : Composition E.reverse.length =>
        renewalWeight α β t * segmentProduct U (E.reverse.splitWrtComposition t) (!(after b E)))

end NativeCutReflection

section NativeDurationTape
variable (k : ℕ) {a : ℝ} (u : (b : Bool) → Design (alphabet k b) a)
  (J B : ℕ) (ha : 0 < a) (G : ∀ i, Guarantees B J (u i).D (u i).g a)
  (cal : ∀ c j, target (u c).g j = unif (alphabet k c))
local notation "Wm" => wordMachine k u J B ha G cal
local notation "Col" => fun z : Site Wm => Prod.fst (Prod.fst (Sigma.fst z))

/-- A fresh complete dwell of the actual physical phase clock at one register. -/
def actualDuration (w : Reg k) : Measure ℝ :=
  (volume.restrict (Ioi 0)).withDensity (realRow Wm w)

private theorem actualDuration_band (w : Reg k) (E : Set ℝ) (hE : MeasurableSet E) :
    actualDuration k u J B ha G cal w E = wholeBand k u J B ha G cal E w := by
  classical
  rw [actualDuration, withDensity_apply _ hE, ← lintegral_indicator hE]
  unfold wholeBand
  apply setLIntegral_congr_fun measurableSet_Ioi
  intro r hr
  dsimp only
  rw [← s2_timed_row, Real.coe_toNNReal _ hr.le]
  rfl

instance actualDuration_prob (w : Reg k) :
    IsProbabilityMeasure (actualDuration k u J B ha G cal w) where
  measure_univ := by rw [actualDuration_band k u J B ha G cal w univ MeasurableSet.univ,
    wholeBand_normalized k u J B ha G cal]

/-- Uncapped complete finite dwell tape, conditional on the first stationary
crossing color. All weights use the real finite register and phase law. -/
def actualDwellTape (n : ℕ) (b : Bool) : Measure (Fin (n+1) → ℝ) :=
  ∑ x : Fin (n+1) → Buffer k,
    (ENNReal.ofReal (unif (Buffer k)) * ∏ i : Fin n,
      ENNReal.ofReal ((Wm).reg (on b i.val,x i.castSucc) (on b i.succ.val,x i.succ))) •
    Measure.pi (fun i => actualDuration k u J B ha G cal (on b i.val,x i))

private theorem mixed_unit (b : Bool) (x : Buffer k) : (∑ y, mixedRow k J b x y) = 1 := by
  have hu : ∑ y, uniformBuffer k y = 1 := by
    unfold uniformBuffer
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => (unif_pos (Buffer k)).le),
      unif_sum, ENNReal.ofReal_one]
  unfold mixedRow
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, oldRow_unit, hu, mul_one, mul_one,
    ← ENNReal.ofReal_add (sub_nonneg.mpr (d_one J)) (d_pos J).le,
      sub_add_cancel, ENNReal.ofReal_one]

private theorem tape_rect (n : ℕ) (b : Bool) (E : Fin (n + 1) → Set ℝ)
    (he : ∀ i, MeasurableSet (E i)) :
    actualDwellTape k u J B ha G cal n b (Set.univ.pi E) =
      bufferAverage (uniformBuffer k)
        (registerFold (mixedRow k J) (physicalPay k u J B ha G cal) (fun _ _ => 1)
          (List.ofFn (fun i => some (E i))) b) := by
  have me : MeasurableSet (Set.univ.pi E) :=
    MeasurableSet.pi (Set.to_countable _) (fun i _ => he i)
  rw [path_fold (mixedRow k J) (physicalPay k u J B ha G cal) (mixed_unit k J)]
  unfold actualDwellTape
  simp only [sum_apply, smul_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro x _
  rw [Measure.pi_pi]
  have r (i : Fin n) : on b i.succ.val = !(on b i.val) := by
    simpa only [Fin.val_succ, Nat.cast_succ] using on_next b i.val
  simp_rw [actualDuration_band k u J B ha G cal _ _ (he _)]
  simp only [physicalPay, uniformBuffer, r, reg_literal_cut k u J B ha G cal]

instance actualTape_prob (n : ℕ) (b : Bool) :
    IsProbabilityMeasure (actualDwellTape k u J B ha G cal n b) where
  measure_univ := by
    have h : (Set.univ : Set (Fin (n+1))).pi (fun _ => (univ : Set ℝ)) = univ := Set.pi_univ _
    rw [← h, tape_rect k u J B ha G cal n b _ (fun _ => MeasurableSet.univ)]
    have norm (E : List (Option (Set ℝ)))
        (e : ∀ q ∈ E, q = some (univ : Set ℝ)) (c : Bool) (x : Buffer k) :
        registerFold (mixedRow k J) (physicalPay k u J B ha G cal) (fun _ _ => 1) E c x = 1 := by
      induction E generalizing c x with
      | nil => rfl
      | cons p L ih =>
        rw [e p List.mem_cons_self]
        have hL : ∀ q ∈ L, q = some (univ : Set ℝ) := fun q hq => e q (List.mem_cons_of_mem _ hq)
        simp only [registerFold, physicalPay, wholeBand_normalized k u J B ha G cal,
          ih hL, mul_one, mixed_unit k J]
    have em : ∀ q ∈ List.ofFn (fun _ : Fin (n+1) => some (univ : Set ℝ)), q = some univ := by
      intro q hq
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hq
      rfl
    simp only [bufferAverage, norm _ em, mul_one, uniformBuffer]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => (unif_pos (Buffer k)).le),
      unif_sum, ENNReal.ofReal_one]


/-- The tape's full rectangles are exactly the measured uncapped
complete-visit rectangles under the same actual stationary entering flux.
No low-order or single-color assumption is imposed. -/
theorem actual_tape_from_crossings (hB : 0 < B) (nm : (∑ x, rho Wm x) = 1)
    [MeasurableSpace (Site Wm)] [MeasurableSingletonClass (Site Wm)]
    (P : Measure (RegularPath (Site Wm))) [IsProbabilityMeasure P]
    (law : hiddenLaw (rivalSkeleton (wordRival k u J B ha G cal hB nm)) (P.map Subtype.val))
    (n : ℕ) (E : Fin (n + 1) → Set ℝ) (b : Bool) (a₀ : ℝ) (ha₀ : 0 ≤ a₀)
    (me : ∀ i, MeasurableSet (E i)) :
    actualDwellTape k u J B ha G cal n b (Set.univ.pi E) =
      ∑ w : Buffer k, ∑ l, ∑ i, ENNReal.ofReal
        (2 * ∑ z : Site Wm, rho Wm z * cross Wm z ⟨((b,w),l),i⟩) *
          pinned (wordRival k u J B ha G cal hB nm) P a₀ ⟨((b,w),l),i⟩
            (observeReg Col ⁻¹' completeBandEvent a₀ b (List.ofFn E)) := by
  classical
  let Es := List.ofFn E
  have mEs : ∀ e ∈ Es, MeasurableSet e := by
    intro e he
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp he
    exact me j
  have val (w : Buffer k) (l) (i) :
      2 * (∑ z : Site Wm, rho Wm z * cross Wm z ⟨((b,w),l),i⟩) =
        unif (Buffer k) * (Wm).entry (b,w) l i := by
    have arr : (∑ z : Site Wm, rho Wm z * cross Wm z ⟨((b,w),l),i⟩) =
        (Wm).ν (b,w) * (Wm).entry (b,w) l i := by
      rw [sum_site Wm]
      exact (Wm).arrival_flux (b,w) l i
    rw [arr]
    change 2 * (palmRow (Buffer k) (b,w) * (Wm).entry (b,w) l i) = _
    unfold palmRow
    ring
  simp_rw [val, ENNReal.ofReal_mul (unif_pos (Buffer k)).le, mul_assoc, ← Finset.mul_sum]
  rw [Finset.mul_sum, tape_rect k u J B ha G cal n b E me]
  unfold bufferAverage uniformBuffer
  apply Finset.sum_congr rfl
  intro w _
  congr 1
  have eq : (List.ofFn (fun i => some (E i))).map (fun e => e.getD univ) = Es := by
    rw [List.map_ofFn]
    rfl
  rw [← real_word_fold k u J B ha G cal, eq]
  exact (entered_uncapped_word k u J B ha G cal hB nm P law Es mEs a₀ ha₀ (b,w)).symm

private theorem tape_rect_reverse (n : ℕ) (b : Bool) (E : Fin (n + 1) → Set ℝ)
    (me : ∀ i, MeasurableSet (E i)) :
    actualDwellTape k u J B ha G cal n b (Set.univ.pi (fun i => E (Fin.rev i))) =
      actualDwellTape k u J B ha G cal n (on b n) (Set.univ.pi E) := by
  rw [tape_rect k u J B ha G cal n b _ (fun i => me (Fin.rev i)),
    tape_rect k u J B ha G cal n (on b n) E me]
  let D := List.ofFn (fun i => some (E (Fin.rev i)))
  have rev : D.reverse = List.ofFn (fun i => some (E i)) := by
    unfold D
    rw [reverse_ofFn]
    simp only [Fin.rev_rev]
  have color : Bool.not (after b D) = on b (n : ℤ) := by
    rw [after_on]
    simp only [D, List.length_ofFn, Nat.cast_succ, on_next, Bool.not_not]
  have h := refresh_exact_reverse k b D (physicalPay k u J B ha G cal) (markPay k u J B)
    (by intro c e x; cases e <;> simp [physicalPay, markPay, wholeBand_mark]) J
  rwa [rev, color] at h

private theorem full_rect_ext {I : Type*} [Finite I] (μ ν : Measure (I → ℝ)) [IsFiniteMeasure μ]
    (h : ∀ E : I → Set ℝ, (∀ i, MeasurableSet (E i)) → μ (Set.univ.pi E) = ν (Set.univ.pi E)) :
    μ = ν := by
  classical
  let := Fintype.ofFinite I
  refine Measure.ext_of_generateFrom_of_iUnion
    (squareCylinders (fun _ : I => {E : Set ℝ | MeasurableSet E})) (fun _ => univ)
    generateFrom_squareCylinders.symm
    (isPiSystem_squareCylinders (fun _ => MeasurableSpace.isPiSystem_measurableSet) (by simp))
    (Set.iUnion_const _) ?_ (fun _ => measure_ne_top _ _) ?_
  · intro _
    refine ⟨(Finset.univ : Finset I), (fun _ => (univ : Set ℝ)), ?_, ?_⟩
    · simp
    · simp [Set.pi_univ]
  · rintro _ ⟨s, E, he, rfl⟩
    let E' (i : I) := if i ∈ s then E i else univ
    have p : (s : Set I).pi E = Set.univ.pi E' := by
      ext v
      constructor
      · intro hv i _
        by_cases hi : i ∈ s
        · change v i ∈ E' i
          rw [show E' i = E i by simp [E', hi]]
          exact hv i hi
        · simp [E', hi]
      · intro hv i hi
        have mem : i ∈ s := hi
        have hvi := hv i (Set.mem_univ i)
        change v i ∈ E' i at hvi
        rw [show E' i = E i by simp [E', mem]] at hvi
        exact hvi
    rw [p]
    apply h
    intro i
    by_cases hi : i ∈ s
    · simpa [E', hi] using he i (Set.mem_univ i)
    · simp [E', hi]

/-- Exact reversal of the entire finite complete-visit tape of the actual
word machine. The starting color on the reflected tape is the original
ending color, with the exact alternating stencil phase. -/
theorem native_complete_tape_reversal (n : ℕ) (b : Bool) :
    MeasurePreserving (fun (v : Fin (n+1) → ℝ) i => v (Fin.rev i))
      (actualDwellTape k u J B ha G cal n b)
      (actualDwellTape k u J B ha G cal n (on b n)) := by
  let R (v : Fin (n+1) → ℝ) (i : Fin (n+1)) := v (Fin.rev i)
  have mR : Measurable R := Measurable.of_eval fun i => measurable_pi_apply (Fin.rev i)
  refine ⟨mR, ?_⟩
  let μ := actualDwellTape k u J B ha G cal n b
  let V := actualDwellTape k u J B ha G cal n (on b n)
  change μ.map R = V
  have : IsProbabilityMeasure μ :=
    inferInstanceAs (IsProbabilityMeasure (actualDwellTape k u J B ha G cal n b))
  have : IsProbabilityMeasure (μ.map R) :=
    (Measure.isProbabilityMeasure_map_iff mR.aemeasurable).mpr inferInstance
  apply full_rect_ext
  intro E me
  rw [Measure.map_apply mR (MeasurableSet.pi (Set.to_countable _) (fun i _ => me i))]
  have pre : R ⁻¹' Set.univ.pi E = Set.univ.pi (fun i => E (Fin.rev i)) := by
    ext v
    constructor <;> intro h i _ <;> have hv := h (Fin.rev i) (Set.mem_univ _) <;>
      simpa [R, Fin.rev_rev] using hv
  rw [pre]
  exact tape_rect_reverse k u J B ha G cal n b E me


/-- Ordinary Palm inversion for this actual finite dwell tape at a chosen
visit. The within-visit offset is Lebesgue measure across the containing
dwell. Thus the tape is length biased by the actual containing length. -/
def ordinaryDwellTape (n : ℕ) (b : Bool) (j : Fin (n + 1)) :
    Measure ((Fin (n+1) → ℝ) × ℝ) :=
  ((actualDwellTape k u J B ha G cal n b).prod volume).restrict
    {p | 0 < p.2 ∧ p.2 < p.1 j}

/-- The within-dwell reflection reverses visit order and sends age to
remaining time, under the true length-biased finite ordinary origin. -/
theorem native_ordinary_tape_reversal (n : ℕ) (b : Bool) (j : Fin (n + 1)) :
    MeasurePreserving
      (fun (p : (Fin (n+1) → ℝ) × ℝ) => ((fun i => p.1 (Fin.rev i)), p.1 j - p.2))
      (ordinaryDwellTape k u J B ha G cal n b j)
      (ordinaryDwellTape k u J B ha G cal n (on b n) (Fin.rev j)) := by
  let R (p : (Fin (n+1) → ℝ) × ℝ) := ((fun i => p.1 (Fin.rev i)), p.1 j - p.2)
  let U (j' : Fin (n+1)) : Set ((Fin (n+1) → ℝ) × ℝ) :=
    {p | 0 < p.2 ∧ p.2 < p.1 j'}
  have mU (j' : Fin (n+1)) : MeasurableSet (U j') :=
    (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_lt measurable_snd ((measurable_pi_apply j').comp measurable_fst))
  have prod := (native_complete_tape_reversal k u J B ha G cal n b).skew_product
    (g := fun (v : Fin (n+1) → ℝ) (s : ℝ) => v j - s)
    (((measurable_pi_apply j).comp measurable_fst).sub measurable_snd)
    (ae_of_all _ (fun v =>
      (Measure.measurePreserving_sub_left (volume : Measure ℝ) (v j)).map_eq))
  have pre : R ⁻¹' U (Fin.rev j) = U j := by
    ext p
    change (0 < p.1 j - p.2 ∧ p.1 j - p.2 < p.1 (Fin.rev (Fin.rev j))) ↔
      0 < p.2 ∧ p.2 < p.1 j
    rw [Fin.rev_rev]
    constructor <;> intro h <;> constructor <;> linarith [h.1,h.2]
  change MeasurePreserving R _ _ at prod
  simpa only [ordinaryDwellTape, pre] using prod.restrict_preimage (mU (Fin.rev j))

/-- Index of the containing dwell in an odd centered tape. -/
def centerIndex (m : ℕ) : Fin (2*m+1) := ⟨m, by omega⟩

private theorem center_index_reverse (m : ℕ) : (centerIndex m).rev = centerIndex m := by
  apply Fin.ext
  simp [centerIndex, Fin.val_rev]
  omega

private theorem color_even (b : Bool) (m : ℕ) : on b (2*m:ℕ) = b := by
  cases b <;> simp [on,slot,Nat.cast_mul]

/-- Stationary center-dwell reflection i ↦ −i in relative visit
coordinates. At the central interval the reflected offset is L₀ − u.
This does not merely reverse a bounded prefix at an entrance. -/
theorem native_centered_ordinary_tape_reversal (m : ℕ) (b : Bool) :
    MeasurePreserving
      (fun (p : (Fin (2*m+1) → ℝ) × ℝ) => ((fun i => p.1 (Fin.rev i)), p.1 (centerIndex m) - p.2))
      (ordinaryDwellTape k u J B ha G cal (2*m) b (centerIndex m))
      (ordinaryDwellTape k u J B ha G cal (2*m) b (centerIndex m)) := by
  simpa only [color_even, center_index_reverse] using
    native_ordinary_tape_reversal k u J B ha G cal (2*m) b (centerIndex m)


open scoped NNReal
/-- Embed a centered finite tape without fabricating any dwell outside it. -/
def centeredTapeLengths (m : ℕ) (v : Fin (2 * m + 1) → ℝ) (i : ℤ) : ℝ≥0 :=
  if h : 0 ≤ i + (m:ℤ) ∧ i + (m:ℤ) ≤ 2*(m:ℤ) then
    (v ⟨(i+(m:ℤ)).toNat, by omega⟩).toNNReal
  else 0

private theorem lengths_meas (m : ℕ) : Measurable (centeredTapeLengths m) := by
  apply Measurable.of_eval
  intro i
  unfold centeredTapeLengths
  split
  · exact measurable_real_toNNReal.comp (measurable_pi_apply _)
  · exact measurable_const

private theorem centered_lengths_zero (m : ℕ) (v : Fin (2 * m + 1) → ℝ) :
    centeredTapeLengths m v 0 = (v (centerIndex m)).toNNReal := by
  unfold centeredTapeLengths
  rw [dite_eq_left (by omega)]
  simp [centerIndex]

private theorem centered_lengths_reverse (m : ℕ) (v : Fin (2 * m + 1) → ℝ) :
    centeredTapeLengths m (fun i => v (Fin.rev i)) = turn (centeredTapeLengths m v) := by
  funext i
  unfold centeredTapeLengths turn
  dsimp only
  by_cases h : 0 ≤ i + (m:ℤ) ∧ i + (m:ℤ) ≤ 2*(m:ℤ)
  · have h' : 0 ≤ -i + (m:ℤ) ∧ -i + (m:ℤ) ≤ 2*(m:ℤ) := by omega
    rw [dite_eq_left h, dite_eq_left h']
    apply congrArg (fun j : Fin (2*m+1) => (v j).toNNReal)
    apply Fin.ext
    simp only [Fin.val_rev]
    omega
  · have h' : ¬(0 ≤ -i + (m:ℤ) ∧ -i + (m:ℤ) ≤ 2*(m:ℤ)) := by omega
    rw [dite_eq_right h, dite_eq_right h']

/-- The ordinary-time Boolean film rendered on a finite actual dwell tape
around its chosen central visit, with no extra dwell outside the tape. -/
def renderCenteredTape (closed : Bool) (m : ℕ) (b : Bool)
    (p : (Fin (2 * m + 1) → ℝ) × ℝ) : Film :=
  paintAt closed (on b m) (centeredTapeLengths m p.1, p.2)

private theorem render_meas (closed : Bool) (m : ℕ) (b : Bool) :
    Measurable (renderCenteredTape closed m b) :=
  (paint_meas ..).comp (((lengths_meas m).comp measurable_fst).prodMk measurable_snd)

private theorem actual_offset_inside (m : ℕ) (b : Bool) :
    ∀ᵐ p ∂ordinaryDwellTape k u J B ha G cal (2*m) b (centerIndex m),
      0 < p.2 ∧ p.2 < p.1 (centerIndex m) := by
  apply ae_restrict_mem
  exact (measurableSet_lt measurable_const measurable_snd).inter
    (measurableSet_lt measurable_snd ((measurable_pi_apply (centerIndex m)).comp measurable_fst))

private theorem source_endpoints_null (m : ℕ) (b : Bool) (t : ℝ) (n : ℤ) :
    ∀ᵐ p ∂ordinaryDwellTape k u J B ha G cal (2*m) b (centerIndex m),
      p.2+t ≠ edge (centeredTapeLengths m p.1) n := by
  apply ae_restrict_of_ae
  apply (Measure.ae_prod_iff_ae_ae ?_).mpr
  · apply ae_of_all
    intro v
    have h : ∀ᵐ s : ℝ ∂volume, s ≠ edge (centeredTapeLengths m v) n - t := by rw [ae_iff]; simp
    exact h.mono (fun a ha e => ha (by linarith only [e]))
  · exact (measurableSet_eq_fun (measurable_snd.add_const t)
      ((edge_meas n).comp ((lengths_meas m).comp measurable_fst))).compl

private theorem render_open_ae (m : ℕ) (b : Bool) (t : ℝ) :
    ∀ᵐ p ∂ordinaryDwellTape k u J B ha G cal (2*m) b (centerIndex m),
      renderCenteredTape true m b p t = renderCenteredTape false m b p t := by
  have h := ae_all_iff.mpr (source_endpoints_null k u J B ha G cal m b t)
  filter_upwards [h] with p hp
  simp only [renderCenteredTape,paintAt,decide_eq_decide,ite_true,Bool.false_eq_true,ite_false]
  constructor
  · rintro ⟨n,cl,lo,hi⟩
    exact ⟨n,cl,lt_of_le_of_ne lo (hp n).symm,hi⟩
  · rintro ⟨n,cl,lo,hi⟩
    exact ⟨n,cl,lo.le,hi⟩

private theorem expBand_measure (E : Set ℝ) (hE : MeasurableSet E) :
    expBand E = A62U12.Stopped.waitLaw 1 E := by
  rw [A62U12.Stopped.waitLaw, withDensity_apply _ hE, ← lintegral_indicator hE]
  simp [expBand, age, Set.indicator]

private theorem tape_coordinate_exp (n : ℕ) (b : Bool) (j : Fin (n + 1)) :
    (actualDwellTape k u J B ha G cal n b).map (fun v => v j) = A62U12.Stopped.waitLaw 1 := by
  classical
  ext E hE
  let T (i : Fin (n+1)) := if i=j then E else univ
  let q (i : Fin (n+1)) : Option (Set ℝ) := if i=j then some E else none
  have pre : (fun (v : Fin (n+1) → ℝ) => v j) ⁻¹' E = Set.univ.pi T := by
    ext v
    constructor
    · intro h i _
      change v j ∈ E at h
      by_cases h' : i=j
      · simpa [T,h'] using h
      · simp [T,h']
    · intro h
      simpa [T] using h j (Set.mem_univ j)
  have hT (i : Fin (n+1)) : MeasurableSet (T i) := by by_cases e : i=j <;> simp [T,e,hE]
  rw [Measure.map_apply (measurable_pi_apply j) hE, pre, tape_rect k u J B ha G cal n b T hT,
    ← expBand_measure E hE]
  have h1 :
      (List.ofFn (fun i => some (T i))).map (fun e => e.getD univ) = List.ofFn T := by
    rw [List.map_ofFn]; rfl
  have h2 : (List.ofFn q).map (fun e => e.getD univ) = List.ofFn T := by
    rw [List.map_ofFn]
    congr 1
    funext i
    by_cases e : i=j <;> simp [q,T,e]
  have fw (w : Buffer k) :
      registerFold (mixedRow k J) (physicalPay k u J B ha G cal) (fun _ _ => 1)
        (List.ofFn (fun i => some (T i))) b w =
      registerFold (mixedRow k J) (physicalPay k u J B ha G cal) (fun _ _ => 1)
        (List.ofFn q) b w := by
    rw [← real_word_fold k u J B ha G cal (List.ofFn (fun i => some (T i))) b w,
      h1, ← h2, real_word_fold k u J B ha G cal]
  rw [funext fw]
  have adm : admissibleInspection k b (List.ofFn q) := by
    apply Or.inr
    rw [color_count]
    have count : (∑ i : Fin (n+1), if (q i).isSome ∧ on b i.val = false then (1:ℕ) else 0) ≤ 1 := by
      calc
        _ ≤ ∑ i : Fin (n+1), if i=j then (1:ℕ) else 0 := by
          apply Finset.sum_le_sum
          intro i _
          by_cases h : i=j
          · simp [q,h]
            split <;> omega
          · simp [q,h]
        _ = 1 := by simp
    omega
  have mE (s : Set ℝ) (hs : some s ∈ List.ofFn q) : MeasurableSet s := by
    obtain ⟨i,hi⟩ := List.mem_ofFn.mp hs
    by_cases h : i=j
    · have eq : E = s := Option.some.inj (by simpa [q,h] using hi)
      exact eq ▸ hE
    · simp [q,h] at hi
  rw [native_fold_exact k u J B ha G cal (List.ofFn q) b adm mE, List.map_ofFn, List.prod_ofFn]
  have hi (i : Fin (n+1)) : exponentialPay (q i) = if i=j then expBand E else 1 := by
    by_cases hh : i=j <;> simp [q,hh,exponentialPay]
  simp only [Function.comp_apply, hi, Finset.prod_ite_eq', Finset.mem_univ, ite_true]

private theorem exp_real_mean : (∫⁻ t : ℝ, ENNReal.ofReal t ∂A62U12.Stopped.waitLaw 1) = 1 := by
  let f (r : ℝ) := ENNReal.ofReal (age r)
  have mf : Measurable f := by unfold f age; fun_prop
  have cast : A62U12.Stopped.waitLaw 1 = (volume.restrict (Ioi (0 : ℝ))).withDensity f := by
    unfold A62U12.Stopped.waitLaw
    congr 1
    funext t
    simp [f,age]
  rw [cast, lintegral_withDensity_eq_lintegral_mul _ mf ENNReal.measurable_ofReal]
  have total : (∫⁻ r in Ioi (0 : ℝ), f r * ENNReal.ofReal r) =
      ∫⁻ r, f r * ENNReal.ofReal r := by
    rw [← lintegral_indicator measurableSet_Ioi]
    apply lintegral_congr
    intro r
    by_cases h : r ∈ Ioi (0 : ℝ)
    · simp [h]
    · have hh : r ≤ 0 := le_of_not_gt h
      simp [h, ENNReal.ofReal_of_nonpos hh]
  change (∫⁻ r in Ioi (0 : ℝ), f r * ENNReal.ofReal r) = _
  rw [total, ← (show (∫⁻ x in Ioi (0 : ℝ), ∫⁻ y in Ioi x, f y) =
        ∫⁻ r, f r * ENNReal.ofReal r by simpa only [sub_zero] using tail_tonelli f mf 0)]
  have tail (x : ℝ) (hx : x ∈ Ioi (0 : ℝ)) : (∫⁻ y in Ioi x, f y) = f x := by
    have t := A62U12.Stopped.wait_tail (a:=1) (by norm_num : (0:ℝ)<1) hx.le
    rw [cast, withDensity_apply _ measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
      inter_eq_left.mpr (Ioi_subset_Ioi hx.le)] at t
    simpa [f,age] using t
  rw [setLIntegral_congr_fun measurableSet_Ioi tail]
  unfold f
  rw [← ofReal_integral_eq_lintegral_ofReal age_int, age_areas.1, ENNReal.ofReal_one]
  exact ae_of_all _ (fun _ => (Real.exp_pos _).le)

/-- This finite ordinary origin is normalized: it has the actual
unit-mean central dwell distribution, not an arbitrary Palm reweight. -/
instance native_ordinaryTape_prob (n : ℕ) (b : Bool) (j : Fin (n + 1)) :
    IsProbabilityMeasure (ordinaryDwellTape k u J B ha G cal n b j) where
  measure_univ := by
    let μ := actualDwellTape k u J B ha G cal n b
    let S : Set ((Fin (n+1) → ℝ) × ℝ) := {p | 0 < p.2 ∧ p.2 < p.1 j}
    have mS : MeasurableSet S := (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_lt measurable_snd ((measurable_pi_apply j).comp measurable_fst))
    change ((μ.prod volume).restrict S) univ = 1
    rw [Measure.restrict_apply_univ, Measure.prod_apply mS]
    have eq (v : Fin (n+1) → ℝ) : volume (Prod.mk v ⁻¹' S) = ENNReal.ofReal (v j) := by
      change volume (Ioo 0 (v j)) = _
      rw [Real.volume_Ioo, sub_zero]
    simp_rw [eq]
    rw [← lintegral_map ENNReal.measurable_ofReal (measurable_pi_apply j),
      tape_coordinate_exp k u J B ha G cal n b j, exp_real_mean]

private theorem render_open_law (m : ℕ) (b : Bool) :
    (ordinaryDwellTape k u J B ha G cal (2*m) b (centerIndex m)).map (renderCenteredTape true m b) =
      (ordinaryDwellTape k u J B ha G cal (2*m) b (centerIndex m)).map
        (renderCenteredTape false m b) := by
  let μ := ordinaryDwellTape k u J B ha G cal (2*m) b (centerIndex m)
  let ν := μ.map (renderCenteredTape false m b)
  let fam (I : Finset ℝ) := ν.map (I.restrict (π:=fun _ => Bool))
  have lim : IsProjectiveLimit (α:=fun _ : ℝ => Bool) ν fam := fun _ => rfl
  apply IsProjectiveLimit.unique _ lim
  intro I
  change (μ.map (renderCenteredTape true m b)).map I.restrict =
    (μ.map (renderCenteredTape false m b)).map I.restrict
  rw [Measure.map_map (Finset.measurable_restrict I) (render_meas ..),
    Measure.map_map (Finset.measurable_restrict I) (render_meas ..)]
  apply Measure.map_congr
  have h : ∀ᵐ p ∂μ,∀ i:I,
    renderCenteredTape true m b p i=renderCenteredTape false m b p i :=
    ae_all_iff.mpr (fun i => render_open_ae k u J B ha G cal m b i)
  exact h.mono (fun p hp => funext hp)

/-- Phase-correct observable time reversal of the centered finite
complete-dwell movie, including the ordinary length-biased origin. Closed
endpoints agree in law with open endpoints by fixed-time nullity. This
is the movie of the supplied finite actual tape, not a claim about
the untruncated two-sided ordinary-time path. -/
theorem native_centered_finite_film_reversal (m : ℕ) (b : Bool) :
    ((ordinaryDwellTape k u J B ha G cal (2*m) b (centerIndex m)).map
      (renderCenteredTape true m b)).map
      backwards =
    (ordinaryDwellTape k u J B ha G cal (2*m) b (centerIndex m)).map
      (renderCenteredTape true m b) := by
  rw [render_open_law k u J B ha G cal, Measure.map_map backwards_meas (render_meas ..)]
  let μ := ordinaryDwellTape k u J B ha G cal (2*m) b (centerIndex m)
  let R (p : (Fin (2*m+1) → ℝ) × ℝ) := ((fun i => p.1 (Fin.rev i)), p.1 (centerIndex m) - p.2)
  have rev : MeasurePreserving R μ μ :=
    native_centered_ordinary_tape_reversal k u J B ha G cal m b
  change μ.map (backwards ∘ renderCenteredTape false m b) = μ.map (renderCenteredTape false m b)
  have eq : (backwards ∘ renderCenteredTape false m b) =ᵐ[μ]
      (renderCenteredTape false m b ∘ R) := by
    filter_upwards [actual_offset_inside k u J B ha G cal m b] with p hp
    funext t
    have hp' : 0 ≤ p.1 (centerIndex m) := hp.1.le.trans hp.2.le
    have z : (centeredTapeLengths m p.1 0 : ℝ) = p.1 (centerIndex m) := by
      rw [centered_lengths_zero, Real.coe_toNNReal _ hp']
    change paintAt false (on b m) (centeredTapeLengths m p.1,p.2) (-t) =
      paintAt false (on b m)
        (centeredTapeLengths m (fun i => p.1 (Fin.rev i)),p.1 (centerIndex m)-p.2) t
    rw [centered_lengths_reverse, ← z]
    exact (paint_turn (on b m) (centeredTapeLengths m p.1,p.2) t).symm
  rw [Measure.map_congr eq, ← Measure.map_map (render_meas ..) rev.measurable, rev.map_eq]

end NativeDurationTape

section PhysicalMovie
open A62U12.Ideal A62U12.Flow A62U12.Path A62U12.Physical A62U12.Palm
  A62U12.Family A62U12.Bridge A62U12.Accuracy A62U12.Mark A62U12.Window
open Matrix NormedSpace MeasureTheory Set
open scoped Matrix.Norms.Operator ENNReal NNReal

variable (k : ℕ) {a : ℝ} (u : (b : Bool) → Design (alphabet k b) a)
  (J B : ℕ) (ha : 0 < a) (G : ∀ i, Guarantees B J (u i).D (u i).g a)
  (cal : ∀ c j, target (u c).g j = unif (alphabet k c))
local notation "Wm" => wordMachine k u J B ha G cal
local notation "D" => actualDuration k u J B ha G cal
local notation "K" => (fun x y => ENNReal.ofReal (Machine.reg Wm x y))
local notation "Q" => timedRow k u J B ha G cal
local notation "L" => (fun (t : ℝ) => (Real.toNNReal t : ℝ≥0∞))

/-- Give the finite register the discrete measurable structure. -/
local instance : MeasurableSpace (Reg k) := ⊤
local instance : MeasurableSingletonClass (Reg k) := ⟨fun _ => trivial⟩

private theorem real_duration_read (w : Reg k) (F : ℝ≥0 → ℝ≥0∞) (mF : Measurable F) :
    (∫⁻ t, Q (w,t) * F t ∂clockVol) = ∫⁻ t, F t.toNNReal ∂D w := by
  have mr : Measurable (realRow Wm w) :=
    (A62U12.Path.density_meas Wm w).ennreal_ofReal
  have mq : Measurable (fun t : ℝ≥0 => Q (w,t)) := by
    rw [show (fun t : ℝ≥0 => Q (w,t)) = realRow Wm w ∘ NNReal.toReal from
      funext fun t => (s2_timed_row k u J B ha G cal w t).symm]
    exact mr.comp measurable_coe_nnreal_real
  rw [clockVol, lintegral_map (show Measurable (fun t => Q (w,t) * F t) from mq.mul mF)
      measurable_real_toNNReal, actualDuration,
    lintegral_withDensity_eq_lintegral_mul _ mr
      (show Measurable (fun t : ℝ => F t.toNNReal) from mF.comp measurable_real_toNNReal)]
  apply setLIntegral_congr_fun measurableSet_Ioi
  intro t ht
  simp only [←s2_timed_row, Real.coe_toNNReal _ ht.le]
  rfl

private theorem native_timed_meas : Measurable Q :=
  measurable_from_prod_countable_right fun w => by
    rw [show (fun t : ℝ≥0 => Q (w,t)) = realRow Wm w ∘ NNReal.toReal from
      funext fun t => (s2_timed_row k u J B ha G cal w t).symm]
    exact ((A62U12.Path.density_meas Wm w).ennreal_ofReal).comp measurable_coe_nnreal_real

private theorem marked_sum (F : Marked (Reg k) → ℝ≥0∞) (mF : Measurable F)
    (p : Reg k → ℝ≥0∞) :
    (∫⁻ z, (p z.1 * Q z)*F z ∂clockBase (Reg k)) =
      ∑ w, p w * ∫⁻ t, F (w,t.toNNReal) ∂D w := by
  rw [lintegral_prod (fun z => (p z.1 * Q z)*F z)
      ((((measurable_of_countable p).comp measurable_fst).mul
        (native_timed_meas k u J B ha G cal)).mul mF).aemeasurable,
    lintegral_count, tsum_fintype]
  apply Finset.sum_congr rfl
  intro w _
  rw [←real_duration_read k u J B ha G cal w (fun t => F (w,t))
    (mF.comp measurable_prodMk_left), ←lintegral_const_mul _
    (show Measurable (fun t => Q (w,t) * F (w,t)) from
      ((native_timed_meas k u J B ha G cal).comp measurable_prodMk_left).mul
      (mF.comp measurable_prodMk_left))]
  exact lintegral_congr (fun t => mul_assoc (p w) (Q (w,t)) (F (w,t)))

private def runNext (P : Tape (Reg k) → ℝ≥0∞) :=
  row (clockBase (Reg k)) (regDraw K Q) (advance Prod.fst) P

private theorem runNext_meas {P : Tape (Reg k) → ℝ≥0∞} (mP : Measurable P) :
    Measurable (runNext k u J B ha G cal P) :=
  row_meas _ (regDraw_meas K Q (native_timed_meas k u J B ha G cal))
    (advance_meas _ (measurable_of_countable _)) mP

private theorem runNext_explicit (P : Tape (Reg k) → ℝ≥0∞) (mP : Measurable P)
    (h : Tape (Reg k)) :
    runNext k u J B ha G cal P h =
      ∑ y, K h.2.1 (!h.2.1.1,y) *
        ∫⁻ t,P (advance Prod.fst (h,((!h.2.1.1,y),t.toNNReal))) ∂D (!h.2.1.1,y) := by
  rw [show runNext k u J B ha G cal P h =
    ∑ w, K h.2.1 w * ∫⁻ t, P (advance Prod.fst (h,(w,t.toNNReal))) ∂D w from
    marked_sum k u J B ha G cal (fun z => P (advance Prod.fst (h,z)))
      (mP.comp ((advance_meas _ (measurable_of_countable _)).comp measurable_prodMk_left))
        (K h.2.1)]
  have z (y : Buffer k) : K h.2.1 (h.2.1.1,y) = 0 := by
    have hz : (Wm).reg h.2.1 (h.2.1.1,y) = 0 := by
      apply le_antisymm _ ((Wm).reg0 ..)
      apply le_of_not_gt
      intro p
      exact (opposite_support (appendPerm (2*k+1) (Word k)) J h.2.1 (h.2.1.1,y)).mp p rfl
    simp [hz]
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  cases e : h.2.1.1
  · simp only [e, Bool.not_false] at *
    simp [z]
  · simp only [e, Bool.not_true] at *
    simp [z]

private theorem runNext_unit :
    ∀ h, ∫⁻ z, regDraw K Q (h,z) ∂clockBase (Reg k) = 1 := by
  intro h
  have e := marked_sum k u J B ha G cal (fun _ => 1) measurable_const (K h.2.1)
  simpa only [regDraw, draw, mul_one, lintegral_const, measure_univ, ←ENNReal.ofReal_sum_of_nonneg
    (fun w _ => (Wm).reg0 h.2.1 w), (Wm).row1 h.2.1, ENNReal.ofReal_one] using e

private def seqWeight (b : Bool) (n : ℕ) (x : Buffers k n) : ℝ≥0∞ :=
  ENNReal.ofReal (unif (Buffer k)) * ∏ i : Fin n,
    K (on b i.val,x i.castSucc) (on b i.succ.val,x i.succ)

private def seqDens (b : Bool) (n : ℕ) (x : Buffers k n) : Measure (Fin (n+1) → ℝ) :=
  Measure.pi (fun i => D (on b i.val,x i))

private instance seqDens_prob (b : Bool) (n : ℕ) (x : Buffers k n) :
    IsProbabilityMeasure (seqDens k u J B ha G cal b n x) := by
  unfold seqDens
  infer_instance

private def seqMean (b : Bool) (n : ℕ) (F : Buffers k n → (Fin (n + 1) → ℝ) → ℝ≥0∞) :=
  ∑ x, seqWeight k u J B ha G cal b n x * ∫⁻ v, F x v ∂seqDens k u J B ha G cal b n x

private theorem seqWeight_snoc (b : Bool) (n : ℕ) (x : Buffers k n) (y : Buffer k) :
    seqWeight k u J B ha G cal b (n+1) (Fin.snoc x y) =
      seqWeight k u J B ha G cal b n x * K (A62U12.Ideal.lastReg b x) (on b (n+1:ℕ),y) := by
  unfold seqWeight A62U12.Ideal.lastReg
  rw [Fin.prod_univ_castSucc, mul_assoc]
  congr 1
  have a (i : Fin n) : i.castSucc.succ = i.succ.castSucc := by ext; rfl
  have e : (Fin.last n).succ = Fin.last (n+1) := by ext; rfl
  simp only [a, e, Fin.snoc_castSucc, Fin.val_castSucc, Fin.val_last, Fin.val_succ, Fin.snoc_last]

private theorem seqMean_succ (b : Bool) (n : ℕ)
    (F : Buffers k (n + 1) → (Fin (n + 1 + 1) → ℝ) → ℝ≥0∞) (mF : ∀ x, Measurable (F x)) :
    seqMean k u J B ha G cal b (n+1) F =
      seqMean k u J B ha G cal b n (fun x v => ∑ y, K (A62U12.Ideal.lastReg b x) (on b (n+1:ℕ),y) *
        ∫⁻ t,F (Fin.snoc x y) (Fin.snoc v t) ∂D (on b (n+1:ℕ),y)) := by
  classical
  let M := fun x : Buffers k (n+1) => seqWeight k u J B ha G cal b (n+1) x *
    ∫⁻ v,F x v ∂seqDens k u J B ha G cal b (n+1) x
  change (∑ x, M x) = _
  rw [←(Fin.snocEquiv (fun _ : Fin (n+1+1) => Buffer k)).sum_comp M,
    Fintype.sum_prod_type, Finset.sum_comm]
  unfold seqMean
  apply Finset.sum_congr rfl
  intro x _
  change (∑ y,M (Fin.snoc x y)) = _
  have integral (y : Buffer k) :
      (∫⁻ v,F (Fin.snoc x y) v ∂seqDens k u J B ha G cal b (n+1) (Fin.snoc x y)) =
    ∫⁻ v,∫⁻ t,F (Fin.snoc x y) (Fin.snoc v t) ∂D (on b (n+1:ℕ),y)
        ∂seqDens k u J B ha G cal b n x := by
    unfold seqDens
    rw [snoc_lintegral _ _ (mF _)]
    simp only [Fin.snoc_castSucc,Fin.snoc_last,Fin.val_last,Fin.val_castSucc]
  simp only [M,seqWeight_snoc,integral,mul_assoc,←Finset.mul_sum]
  congr 1
  have me (y : Buffer k) : Measurable (fun v : Fin (n+1) → ℝ =>
      ∫⁻ t,F (Fin.snoc x y) (Fin.snoc v t) ∂D (on b (n+1:ℕ),y)) :=
    ((mF _).comp measurable_snoc).lintegral_prod_right'
  rw [lintegral_finsetSum Finset.univ (f:=fun y (v : Fin (n+1) → ℝ) =>
    K (A62U12.Ideal.lastReg b x) (on b (n+1:ℕ),y) *
      ∫⁻ t,F (Fin.snoc x y) (Fin.snoc v t) ∂D (on b (n+1:ℕ),y))
    (fun y _ => measurable_const.mul (me y))]
  simp only [lintegral_const_mul _ (me _)]

private theorem seqMean_zero (b : Bool) (F : Buffers k 0 → (Fin 1 → ℝ) → ℝ≥0∞)
    (mF : ∀ x, Measurable (F x)) :
    seqMean k u J B ha G cal b 0 F =
      ∑ x,ENNReal.ofReal (unif (Buffer k)) * ∫⁻ t,F (fun _ => x) (fun _ => t) ∂D (b,x) := by
  classical
  let e := Equiv.funUnique (Fin 1) (Buffer k)
  unfold seqMean
  rw [←e.symm.sum_comp]
  apply Finset.sum_congr rfl
  intro x _
  simp only [seqWeight, Finset.univ_eq_empty, Finset.prod_empty, mul_one]
  congr 1
  let μ (i : Fin 1) := D (on b i.val,x)
  have h := (measurePreserving_piUnique μ).symm.lintegral_comp (mF (fun _ => x))
  change (∫⁻ v,F (fun _ => x) v ∂Measure.pi μ) = _
  rw [←h]
  have he : μ default = D (b,x) := by cases b <;> rfl
  rw [he]
  rfl


private def fracRead (n : ℕ) (v : Fin (n + 1) → ℝ) (θ : Fraction) : ℝ :=
  (1 - (θ : ℝ)) * (v 0).toNNReal

private theorem fracRead_meas (n : ℕ) :
    Measurable (fun p : (Fin (n+1) → ℝ) × Fraction => fracRead n p.1 p.2) := by
  unfold fracRead
  exact (measurable_const.sub (measurable_subtypeVal.comp measurable_snd)).mul
    (measurable_coe_nnreal_real.comp
      (measurable_real_toNNReal.comp ((measurable_pi_apply (0 : Fin (n+1))).comp measurable_fst)))

private def tapeRead {k n : ℕ} (b : Bool) (x : Buffers k n) (v : Fin (n + 1) → ℝ)
    (θ : Fraction) : Tape (Reg k) :=
  attachReg b x (fun i => (v i).toNNReal) (fracRead n v θ)

private theorem tapeRead_meas {k n : ℕ} (b : Bool) (x : Buffers k n) :
    Measurable (fun p : (Fin (n+1) → ℝ) × Fraction => tapeRead b x p.1 p.2) := by
  have m : Measurable (fun p : (Fin (n+1) → ℝ) × Fraction =>
      ((fun i => (p.1 i).toNNReal),fracRead n p.1 p.2)) :=
    (Measurable.of_eval fun i =>
      measurable_real_toNNReal.comp ((measurable_pi_apply i).comp measurable_fst)).prodMk
      (fracRead_meas n)
  exact (attach_meas b x).comp m

private theorem state_snoc {k n : ℕ} (b : Bool) (x : Buffers k n) (v : Fin (n + 1) → ℝ)
    (θ : Fraction) (y : Buffer k) (t : ℝ) :
    tapeRead b (Fin.snoc x y) (Fin.snoc v t) θ =
      advance Prod.fst (tapeRead b x v θ,((on b (n+1:ℕ),y),t.toNNReal)) := by
  have eq : (fun i => (Fin.snoc (α:=fun _ => ℝ) v t i).toNNReal) =
      Fin.snoc (α:=fun _ => ℝ≥0) (fun i => (v i).toNNReal) t.toNNReal := by
    funext j
    refine Fin.lastCases ?_ (fun i => ?_) j <;> simp
  unfold tapeRead fracRead
  rw [eq, Fin.snoc_apply_zero, attach_snoc]

private def stateExpect (b : Bool) (n : ℕ) (θ : Fraction)
    (P : Tape (Reg k) → ℝ≥0∞) :=
  seqMean k u J B ha G cal b n (fun x v => L (v 0) * P (tapeRead b x v θ))

private theorem propagate_exact (b : Bool) (n : ℕ) (θ : Fraction)
    (P : Tape (Reg k) → ℝ≥0∞) (mP : Measurable P) :
    stateExpect k u J B ha G cal b (n+1) θ P =
      stateExpect k u J B ha G cal b n θ (runNext k u J B ha G cal P) := by
  have m (x : Buffers k (n+1)) :
      Measurable (fun v : Fin (n+1+1) → ℝ => L (v 0) * P (tapeRead b x v θ)) :=
    ((measurable_real_toNNReal.comp (measurable_pi_apply (0 : Fin (n+1+1)))).coe_nnreal_ennreal).mul
      (mP.comp ((tapeRead_meas b x).comp measurable_prodMk_right))
  unfold stateExpect
  rw [seqMean_succ k u J B ha G cal b n _ m]
  congr 1
  funext x v
  rw [runNext_explicit _ _ _ _ _ _ _ _ mP]
  have e : (!(tapeRead b x v θ).2.1.1) = on b (n+1:ℕ) := by
    change (!(on b (n:ℤ))) = _
    simpa only [Nat.cast_succ] using (on_next b (n:ℤ)).symm
  rw [e, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  simp only [Fin.snoc_apply_zero,state_snoc,lintegral_const_mul' _ _ ENNReal.coe_ne_top]
  exact mul_left_comm _ _ _

private def fgate (W : ℝ) (E : Set (Icc 0 W → Bool)) (h : Tape (Reg k)) : ℝ≥0∞ :=
  (clip W ⁻¹' E).indicator 1 h

private def ftrunc (W : ℝ) (E : Set (Icc 0 W → Bool)) :=
  A62U12.Window.value (clockBase (Reg k)) (regDraw K Q) (advance Prod.fst) Prod.fst W (fgate k W E)

private theorem ftrunc_meas (W : ℝ) {E : Set (Icc 0 W → Bool)} (mE : MeasurableSet E) (n : ℕ) :
    Measurable (ftrunc k u J B ha G cal W E n) :=
  value_meas _ _ (regDraw_meas _ _ (native_timed_meas k u J B ha G cal))
    (advance_meas _ (measurable_of_countable _)) measurable_fst
    (measurable_const.indicator ((clip_meas W) mE)) n

private theorem ftrunc_late {W : ℝ} (E : Set (Icc 0 W → Bool)) (n : ℕ)
    {h : Tape (Reg k)} (late : W < h.1) :
    ftrunc k u J B ha G cal W E n h = fgate k W E h := by
  cases n <;> simp [ftrunc,A62U12.Window.value,not_le.mpr late]

private theorem ftrunc_through (W : ℝ) (E : Set (Icc 0 W → Bool)) (n : ℕ)
    (h : Tape (Reg k)) :
    ftrunc k u J B ha G cal W E (n+1) h =
      runNext k u J B ha G cal (ftrunc k u J B ha G cal W E n) h := by
  by_cases early : h.1 ≤ W
  · simp [ftrunc,A62U12.Window.value,early,runNext]
  · classical
    have late := lt_of_not_ge early
    have eq (z : Marked (Reg k)) : clip W (advance Prod.fst (h,z))=clip W h := by
      funext t
      exact ite_eq_right (not_le.mpr (t.property.2.trans_lt late))
    have same (z : Marked (Reg k)) :
        ftrunc k u J B ha G cal W E n (advance Prod.fst (h,z)) = fgate k W E h := by
      have remains : W < (advance Prod.fst (h,z)).1 :=
        lt_of_lt_of_le late (le_add_of_nonneg_right z.2.val_nonneg)
      rw [ftrunc_late k u J B ha G cal E n remains]
      by_cases e : clip W h ∈ E <;> simp [fgate,Set.indicator,eq z,e]
    rw [ftrunc_late k u J B ha G cal E (n+1) late,runNext,A62U12.Window.row]
    simp only [same]
    rw [lintegral_mul_const' _ _ (by by_cases e : clip W h∈E <;> simp [fgate,e]),
      runNext_unit k u J B ha G cal h,one_mul]

private theorem capped_start (b : Bool) (n : ℕ) (W : ℝ) (E : Set (Icc 0 W → Bool))
    (mE : MeasurableSet E) (θ : Fraction) :
    stateExpect k u J B ha G cal b n θ (ftrunc k u J B ha G cal W E 0) =
      stateExpect k u J B ha G cal b 0 θ (ftrunc k u J B ha G cal W E n) := by
  have loop (j m : ℕ) :
      stateExpect k u J B ha G cal b j θ (ftrunc k u J B ha G cal W E m) =
      stateExpect k u J B ha G cal b 0 θ (ftrunc k u J B ha G cal W E (m+j)) := by
    induction j generalizing m with
    | zero => rw [Nat.add_zero]
    | succ j ih =>
      rw [propagate_exact k u J B ha G cal b j θ _ (ftrunc_meas _ _ _ _ _ _ _ W mE m),
        ←funext (ftrunc_through k u J B ha G cal W E m),ih,
        show m+1+j=m+(j+1) by omega]
  simpa only [Nat.zero_add] using loop n 0


private theorem initial_phase (θ : Fraction) (F : Tape (Reg k) → ℝ≥0∞) (mF : Measurable F) :
    (∫⁻ z, ((z.2 : ℝ≥0∞) * draw (pRow k) Q z) * F (origin Prod.fst (z,θ)) ∂clockBase (Reg k)) =
      ∑ b : Bool, (2:ℝ≥0∞)⁻¹ * stateExpect k u J B ha G cal b 0 θ F := by
  let H (z : Marked (Reg k)) := (z.2 : ℝ≥0∞) * F (origin Prod.fst (z,θ))
  have mH : Measurable H := (by fun_prop : Measurable (fun z : Marked (Reg k) => (z.2 : ℝ≥0∞))).mul
    (mF.comp ((origin_meas _ (measurable_of_countable _)).comp measurable_prodMk_right))
  have eq (z : Marked (Reg k)) : ((z.2 : ℝ≥0∞) * draw (pRow k) Q z) * F (origin Prod.fst (z,θ)) =
      (pRow k z.1*Q z)*H z := by unfold draw H; ring
  simp_rw [eq]
  rw [marked_sum k u J B ha G cal H mH (pRow k), Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro b _
  unfold stateExpect
  have m (x : Buffers k 0) : Measurable (fun v : Fin 1 → ℝ => L (v 0) * F (tapeRead b x v θ)) :=
    (measurable_real_toNNReal.comp (measurable_pi_apply (0:Fin 1))).coe_nnreal_ennreal.mul
      (mF.comp ((tapeRead_meas b x).comp measurable_prodMk_right))
  rw [seqMean_zero k u J B ha G cal b _ m, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  have pr : pRow k (b,x) = (2:ℝ≥0∞)⁻¹ * ENNReal.ofReal (unif (Buffer k)) := by
    unfold pRow palmRow
    rw [ENNReal.ofReal_mul (by norm_num : 0≤(1/2:ℝ)),one_div,
      ENNReal.ofReal_inv_of_pos (by norm_num : 0<(2:ℝ)),ENNReal.ofReal_ofNat]
  rw [pr, mul_assoc]
  congr 2
  apply lintegral_congr
  intro t
  have on0 : on b 0 = b := by cases b <;> decide
  simp only [H,tapeRead,attachReg,story,A62U12.Ideal.lastReg,Nat.cast_zero,on0]
  rfl

private theorem expect_meas (b : Bool) (n : ℕ)
    (F : Tape (Reg k) → ℝ≥0∞) (mF : Measurable F) :
    Measurable (fun θ : Fraction => stateExpect k u J B ha G cal b n θ F) := by
  unfold stateExpect seqMean
  apply Finset.measurable_fun_sum
  intro x _
  apply measurable_const.mul
  have l : Measurable (fun p : (Fin (n+1) → ℝ) × Fraction => L (p.1 0)) :=
    (measurable_real_toNNReal.comp ((measurable_pi_apply (0 : Fin (n+1))).comp
      measurable_fst)).coe_nnreal_ennreal
  have mh : Measurable (fun p : (Fin (n+1) → ℝ) × Fraction =>
      L (p.1 0) * F (tapeRead b x p.1 p.2)) := l.mul (mF.comp (tapeRead_meas b x))
  exact (mh.comp measurable_swap).lintegral_prod_right'


private theorem ordinary_initial (F : Tape (Reg k) → ℝ≥0∞) (mF : Measurable F) :
    initial ((clockBase (Reg k)).prod uniformFraction)
      (fun z : Marked (Reg k) × Fraction => (z.1.2:ℝ≥0∞))
      (fun z => draw (pRow k) Q z.1) (origin Prod.fst) F =
      ∑ b : Bool, (2:ℝ≥0∞)⁻¹ * ∫⁻ θ, stateExpect k u J B ha G cal b 0 θ F ∂uniformFraction := by
  let H (z : Marked (Reg k) × Fraction) :=
    ((z.1.2:ℝ≥0∞) * draw (pRow k) Q z.1) * F (origin Prod.fst z)
  have mH : Measurable H := ((by fun_prop : Measurable
      (fun z : Marked (Reg k) × Fraction => (z.1.2:ℝ≥0∞))).mul
    ((draw_meas _ _ (native_timed_meas k u J B ha G cal)).comp measurable_fst)).mul
    (mF.comp (origin_meas _ (measurable_of_countable _)))
  change (∫⁻ z,H z ∂(clockBase (Reg k)).prod uniformFraction)=_
  rw [lintegral_prod_symm H mH.aemeasurable]
  simp only [H,initial_phase k u J B ha G cal _ _ mF]
  have ms (b : Bool) : Measurable (fun θ : Fraction => stateExpect k u J B ha G cal b 0 θ F) :=
    expect_meas k u J B ha G cal b 0 F mF
  rw [lintegral_finsetSum Finset.univ
    (f:=fun b θ => (2:ℝ≥0∞)⁻¹ * stateExpect k u J B ha G cal b 0 θ F)
    (fun b _ => measurable_const.mul (ms b))]
  simp only [lintegral_const_mul _ (ms _)]

/-- Record the portion of the fixed physical window actually covered by a
complete forward tape. The initial visit is entered at a uniform fraction
of its length; if the tape ends within the closed window the reward is zero.
Later visits are read at their actual cumulative physical times. -/
def nativeForwardPay (b : Bool) (n : ℕ) (W : ℝ) (E : Set (Icc 0 W → Bool))
    (v : Fin (n + 1) → ℝ) (remaining : ℝ) : ℝ≥0∞ :=
  let f := story b n (fun i => (v i).toNNReal) remaining
  if f.1 ≤ W then 0 else (clip W ⁻¹' E).indicator 1 f

private theorem forward_pay_meas (b : Bool) (n : ℕ) (W : ℝ) {E : Set (Icc 0 W → Bool)}
    (mE : MeasurableSet E) :
    Measurable (fun p : (Fin (n+1) → ℝ) × ℝ => nativeForwardPay b n W E p.1 p.2) := by
  let h (p : (Fin (n+1) → ℝ) × ℝ) :=
    story b n (fun i => (p.1 i).toNNReal) p.2
  have mh : Measurable h := (story_meas b n).comp
    ((Measurable.of_eval fun i =>
        measurable_real_toNNReal.comp ((measurable_pi_apply i).comp measurable_fst)).prodMk
      measurable_snd)
  exact Measurable.ite (measurableSet_le (measurable_fst.comp mh) measurable_const)
    measurable_const ((measurable_const.indicator ((clip_meas W) mE)).comp mh)

private theorem cap_zero_pay (b : Bool) (n : ℕ) (x : Buffers k n) (v : Fin (n + 1) → ℝ)
    (W : ℝ) (E : Set (Icc 0 W → Bool)) (θ : Fraction) :
    ftrunc k u J B ha G cal W E 0 (tapeRead b x v θ) =
      nativeForwardPay b n W E v (fracRead n v θ) := by
  classical
  have h :
      clip W (tapeRead b x v θ) =
        clip W (story b n (fun i => (v i).toNNReal) (fracRead n v θ)) := rfl
  rw [ftrunc, A62U12.Window.value]
  change (if (tapeRead b x v θ).1 ≤ W then 0 else fgate k W E (tapeRead b x v θ)) = _
  have e : (tapeRead b x v θ).1 =
      (story b n (fun i => (v i).toNNReal) (fracRead n v θ)).1 := rfl
  unfold nativeForwardPay
  rw [e]
  by_cases hf : (story b n (fun i => (v i).toNNReal) (fracRead n v θ)).1 ≤ W
  · rw [ite_eq_left hf, ite_eq_left hf]
  · rw [ite_eq_right hf, ite_eq_right hf]
    by_cases he : clip W (tapeRead b x v θ) ∈ E
    · simp [fgate, he, ← h]
    · simp [fgate, he, ← h]

private theorem ordinary_from_tape (b : Bool) (n : ℕ) (W : ℝ) (E : Set (Icc 0 W → Bool))
    (mE : MeasurableSet E) :
    (∫⁻ θ, stateExpect k u J B ha G cal b n θ (ftrunc k u J B ha G cal W E 0) ∂uniformFraction) =
      ∫⁻ v, L (v 0) * (∫⁻ θ, nativeForwardPay b n W E v (fracRead n v θ) ∂uniformFraction)
        ∂actualDwellTape k u J B ha G cal n b := by
  unfold stateExpect seqMean
  simp only [cap_zero_pay]
  have mw : Measurable (fun v : Fin (n+1) → ℝ => L (v 0)) :=
    (measurable_real_toNNReal.comp (measurable_pi_apply (0:Fin (n+1)))).coe_nnreal_ennreal
  have mp : Measurable (fun p : (Fin (n+1) → ℝ) × Fraction =>
      nativeForwardPay b n W E p.1 (fracRead n p.1 p.2)) :=
    (forward_pay_meas b n W mE).comp (measurable_fst.prodMk (fracRead_meas n))
  have mi (x : Buffers k n) : Measurable (fun θ : Fraction =>
      ∫⁻ v, L (v 0) * nativeForwardPay b n W E v (fracRead n v θ)
        ∂seqDens k u J B ha G cal b n x) :=
    (((mw.comp measurable_fst).mul mp).comp measurable_swap).lintegral_prod_right'
  rw [lintegral_finsetSum Finset.univ (f:=fun x θ => seqWeight k u J B ha G cal b n x *
    ∫⁻ v, L (v 0) * nativeForwardPay b n W E v (fracRead n v θ) ∂seqDens k u J B ha G cal b n x)
    (fun x _ => measurable_const.mul (mi x))]
  unfold actualDwellTape
  rw [lintegral_finsetSum_measure]
  apply Finset.sum_congr rfl
  intro x _
  rw [lintegral_const_mul _ (mi x), density_fraction _ _ mw _ mp, lintegral_smul_measure]
  rfl

private theorem age_integral (b : Bool) (n : ℕ) (W : ℝ) (E : Set (Icc 0 W → Bool))
    (mE : MeasurableSet E) :
    (∫⁻ p, nativeForwardPay b n W E p.1 (p.1 0 - p.2)
      ∂ordinaryDwellTape k u J B ha G cal n b 0) =
      ∫⁻ v, L (v 0) * (∫⁻ θ, nativeForwardPay b n W E v (fracRead n v θ) ∂uniformFraction)
        ∂actualDwellTape k u J B ha G cal n b := by
  let U : Set ((Fin (n+1) → ℝ) × ℝ) := {p | 0 < p.2 ∧ p.2 < p.1 0}
  have ev : Measurable (fun p : (Fin (n+1) → ℝ) × ℝ => p.1 0) :=
    (measurable_pi_apply (0 : Fin (n+1))).comp measurable_fst
  have mU : MeasurableSet U := (measurableSet_lt (measurable_const (a:=0)) measurable_snd).inter
    (measurableSet_lt measurable_snd ev)
  let F (p : (Fin (n+1) → ℝ) × ℝ) := nativeForwardPay b n W E p.1 (p.1 0 - p.2)
  have mF : Measurable F := (forward_pay_meas b n W mE).comp
    (measurable_fst.prodMk (((measurable_pi_apply 0).comp measurable_fst).sub measurable_snd))
  change (∫⁻ p,F p ∂((actualDwellTape k u J B ha G cal n b).prod volume).restrict U) = _
  rw [←lintegral_indicator mU,lintegral_prod _ (mF.indicator mU).aemeasurable]
  apply lintegral_congr
  intro v
  change (∫⁻ s,(Ioo 0 (v 0)).indicator (fun s => nativeForwardPay b n W E v (v 0 - s)) s) = _
  rw [lintegral_indicator measurableSet_Ioo]
  let x : Block n := fun i => (v i).toNNReal
  let H (p : Block n × ℝ) := nativeForwardPay b n W E v p.2
  have mH : Measurable H :=
    ((forward_pay_meas b n W mE).comp measurable_prodMk_left).comp measurable_snd
  have form := integral_residual_form H mH x
  change (∫⁻ s in Ioo 0 (x 0:ℝ),nativeForwardPay b n W E v ((x 0:ℝ)-s)) =
    (x 0:ℝ≥0∞)*∫⁻ θ,nativeForwardPay b n W E v (fracRead n v θ) ∂uniformFraction at form
  by_cases h : 0 ≤ v 0
  · simpa only [x,Real.coe_toNNReal _ h] using form
  · have hz : (v 0).toNNReal = 0 := Real.toNNReal_eq_zero.mpr (le_of_not_ge h)
    simp [hz, Ioo_eq_empty (not_lt_of_ge (le_of_not_ge h))]

/-- Every measurable observed window of the original native generator is the
exhaustion of the actual complete-forward-tape law after the exact ordinary
length bias, with no max-visit cutoff and no ideal/surrogate tape. -/
theorem native_physical_window_from_complete_tapes (hB : 0 < B)
    (nm : (∑ x, rho Wm x) = 1)
    [MeasurableSpace (Site Wm)] [MeasurableSingletonClass (Site Wm)]
    {μ : Measure (ℝ → Site Wm)} (law : hiddenLaw (physicalSkeleton Wm nm) μ)
    (d W : ℝ) (hW : 0 ≤ W) (E : Set (Icc 0 W → Bool)) (mE : MeasurableSet E) :
    μ.map (readWindow (fun z : Site Wm => z.1.1.1) d W) E =
      ⨆ n, ∑ b : Bool, (2:ℝ≥0∞)⁻¹ *
        ∫⁻ p, nativeForwardPay b n W E p.1 (p.1 0 - p.2)
          ∂ordinaryDwellTape k u J B ha G cal n b 0 := by
  obtain ⟨ν,_,_,val,unique⟩ := word_stationary_observation k u J B ha G cal hB W hW
  have stationary : μ.map (translatePath d) = μ := by
    obtain ⟨P,_,_,stat,uq⟩ := physical_global_stationary Wm nm
    rw [uq _ law,stat]
  let color : Site Wm → Bool := fun z => z.1.1.1
  have eq : readWindow color 0 W ∘ translatePath d = readWindow color d W := by
    funext f t
    simp [readWindow,translatePath]
  change μ.map (readWindow color d W) E = _
  rw [←eq,←Measure.map_map (readWindow_meas ..) (translate_meas ..),stationary,
    unique _ (projected_generator Wm nm law Prod.fst W),val E mE]
  unfold movieEvent
  apply iSup_congr
  intro n
  change initial ((clockBase (Reg k)).prod uniformFraction)
    (fun z : Marked (Reg k) × Fraction => (z.1.2:ℝ≥0∞))
    (fun z => draw (pRow k) Q z.1) (origin Prod.fst)
    (ftrunc k u J B ha G cal W E n) = _
  rw [ordinary_initial _ _ _ _ _ _ _ _ (ftrunc_meas _ _ _ _ _ _ _ W mE n)]
  apply Finset.sum_congr rfl
  intro b _
  congr 1
  simp_rw [←capped_start k u J B ha G cal b n W E mE]
  rw [age_integral k u J B ha G cal b n W E mE]
  exact ordinary_from_tape k u J B ha G cal b n W E mE

end PhysicalMovie

section ExactReversal
open A62U12.Ideal A62U12.Flow A62U12.Path A62U12.Physical A62U12.Palm
  A62U12.Family A62U12.Bridge A62U12.Accuracy A62U12.Mark A62U12.Window
open MeasureTheory Set
open scoped ENNReal NNReal

private def len {n : ℕ} (v : Fin (n + 1) → ℝ) (i : Fin (n + 1)) : ℝ := (v i).toNNReal

private def cut {n : ℕ} (v : Fin (n + 1) → ℝ) (j : ℕ) : ℝ :=
  ∑ i : Fin (n+1), if i.val < j then len v i else 0

private theorem cut_mono {n : ℕ} (v : Fin (n + 1) → ℝ) : Monotone (cut v) := by
  intro i j h
  apply Finset.sum_le_sum
  intro z _
  by_cases q : z.val < i
  · simp [q,q.trans_le h]
  · by_cases r : z.val < j <;> simp [q,r,len]

private theorem cut_zero {n : ℕ} (v : Fin (n + 1) → ℝ) : cut v 0 = 0 := by simp [cut]

private theorem cut_next {n : ℕ} (v : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    cut v (i.val+1) = cut v i.val + len v i := by
  classical
  unfold cut
  have eq (j : Fin (n+1)) :
      (if j.val < i.val+1 then len v j else 0) =
        (if j.val < i.val then len v j else 0)+(if j=i then len v j else 0) := by
    by_cases h : j=i
    · subst j
      simp
    · have nv : j.val ≠ i.val := fun e => h (Fin.ext e)
      by_cases l : j.val < i.val
      · simp [h,l,show j.val < i.val+1 by omega]
      · simp [h,l,show ¬ j.val < i.val+1 by omega]
  simp_rw [eq, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

private theorem cut_init {n : ℕ} (v : Fin (n + 2) → ℝ) {j : ℕ} (h : j ≤ n + 1) :
    cut (Fin.init v) j = cut v j := by
  unfold cut
  rw [Fin.sum_univ_castSucc (f:=fun i : Fin (n+2) => if i.val < j then len v i else 0)]
  have z : ¬ n+1 < j := by omega
  simp [z,Fin.init,len]

private theorem cut_rev {n : ℕ} (v : Fin (n + 1) → ℝ) (j : ℕ) (hj : j ≤ n + 1) :
    cut (fun i => v (Fin.rev i)) j = cut v (n+1) - cut v (n+1-j) := by
  classical
  have sym := Equiv.sum_comp (Fin.revPerm : Equiv.Perm (Fin (n+1)))
    (fun i => if i.val < j then len (fun l => v (Fin.rev l)) i else 0)
  unfold cut
  rw [←sym]
  simp only [Fin.revPerm_apply,len,Fin.rev_rev]
  rw [←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Fin.val_rev, ite_eq_left i.isLt]
  by_cases h : i.val < n+1-j
  · have ge : ¬ n-i.val < j := by omega
    simp [h,ge]
  · have lt : n-i.val < j := by omega
    simp [h,lt]

private theorem cut_meas {n : ℕ} (j : ℕ) : Measurable (fun v : Fin (n+1) → ℝ => cut v j) := by
  unfold cut
  apply Finset.measurable_fun_sum
  intro i _
  by_cases h : i.val < j
  · simp only [h,ite_true]
    exact measurable_coe_nnreal_real.comp (measurable_real_toNNReal.comp (measurable_pi_apply i))
  · simp [h]

private theorem phase_add (b : Bool) (m i : ℤ) :
    on (on b m) i = on b (m+i) := by
  refine Int.inductionOn' (motive:=fun z => on (on b m) z = on b (m+z)) i 0 ?_ ?_ ?_
  · have e (c : Bool) : on c 0=c := by cases c <;> decide
    simp [e]
  · intro i _ ih
    rw [←add_assoc,on_next,on_next,ih]
  · intro i _ ih
    have h₁ := on_next (on b m) (i-1)
    have h₂ := on_next b (m+i-1)
    rw [sub_add_cancel] at h₁ h₂
    rw [h₁,h₂] at ih
    simpa only [Bool.not_not,add_sub_assoc] using congrArg Bool.not ih

private theorem phase_rev {n : ℕ} (b : Bool) (i : Fin (n + 1)) :
    on (on b n) (Fin.rev i).val = on b i.val := by
  rw [←on_neg (on b n) ((Fin.rev i).val:ℤ), phase_add]
  congr 1
  rw [Fin.val_rev]
  omega

private theorem phase_invol {n : ℕ} (b : Bool) : on (on b n) n=b := by
  have q := phase_rev b (0:Fin (n+1))
  simpa [Fin.val_rev,show on b 0=b by cases b <;> decide] using q

open Classical in
private def finiteFilm {n : ℕ} (closed : Bool) (b : Bool) (p : (Fin (n + 1) → ℝ) × ℝ)
    (t : ℝ) : Bool :=
  decide (∃ i : Fin (n+1), on b i.val = true ∧
    (if closed then cut p.1 i.val ≤ p.2+t else cut p.1 i.val < p.2+t) ∧
      p.2+t < cut p.1 (i.val+1))

private theorem finiteFilm_meas {n : ℕ} (closed b : Bool) (t : ℝ) :
    Measurable (fun p : (Fin (n+1) → ℝ) × ℝ => finiteFilm closed b p t) := by
  classical
  let P (p : (Fin (n+1) → ℝ) × ℝ) := ∃ i : Fin (n+1), on b i.val = true ∧
    (if closed then cut p.1 i.val ≤ p.2+t else cut p.1 i.val < p.2+t) ∧
      p.2+t < cut p.1 (i.val+1)
  have eq : (fun p : (Fin (n+1) → ℝ) × ℝ => finiteFilm closed b p t) =
      fun p => if P p then true else false := by
    funext p
    by_cases h : P p <;> simp [finiteFilm,P] at h ⊢
  rw [eq]
  apply Measurable.ite _ measurable_const measurable_const
  unfold P
  rw [Set.ofPred_exists]
  apply MeasurableSet.iUnion
  intro i
  rw [Set.ofPred_and,Set.ofPred_and]
  apply (MeasurableSet.const _).inter
  apply MeasurableSet.inter _ (measurableSet_lt (measurable_snd.add_const t)
    ((cut_meas _).comp measurable_fst))
  cases closed
  · exact measurableSet_lt ((cut_meas _).comp measurable_fst) (measurable_snd.add_const t)
  · exact measurableSet_le ((cut_meas _).comp measurable_fst) (measurable_snd.add_const t)

private def reflTape {n : ℕ} (W : ℝ) (p : (Fin (n + 1) → ℝ) × ℝ) :=
  ((fun i => p.1 (Fin.rev i)),cut p.1 (n+1)-W-p.2)

private theorem film_reflect {n : ℕ} (W : ℝ) (b : Bool)
    (p : (Fin (n + 1) → ℝ) × ℝ) (t : ℝ) :
    finiteFilm false (on b n) (reflTape W p) t = finiteFilm false b p (W-t) := by
  classical
  simp only [finiteFilm,decide_eq_decide,Bool.false_eq_true,ite_false]
  constructor
  · rintro ⟨i,cl,lo,hi⟩
    refine ⟨Fin.rev i, ?_, ?_, ?_⟩
    · have e := (phase_rev b (Fin.rev i)).symm
      rw [Fin.rev_rev] at e
      exact e.trans cl
    · simp only [reflTape,cut_rev _ _ (by omega : i.val+1≤n+1)] at hi
      rw [show (Fin.rev i).val = n+1-(i.val+1) by rfl]
      linarith
    · simp only [reflTape,cut_rev _ _ (by omega : i.val≤n+1)] at lo
      rw [show (Fin.rev i).val+1 = n+1-i.val by simp only [Fin.val_rev]; omega]
      linarith
  · rintro ⟨i,cl,lo,hi⟩
    refine ⟨Fin.rev i, (phase_rev b i).trans cl, ?_, ?_⟩
    · simp only [reflTape,cut_rev _ _ (by omega : (Fin.rev i).val≤n+1)]
      rw [show n+1-(Fin.rev i).val=i.val+1 by simp only [Fin.val_rev]; omega]
      linarith
    · simp only [reflTape,cut_rev _ _ (by omega : (Fin.rev i).val+1≤n+1)]
      rw [show n+1-((Fin.rev i).val+1)=i.val by simp only [Fin.val_rev]; omega]
      linarith


private theorem story_end (b : Bool) (n : ℕ) (v : Fin (n + 1) → ℝ) (a : ℝ) :
    (story b n (fun i => (v i).toNNReal) (len v 0-a)).1 = cut v (n+1)-a := by
  induction n with
  | zero =>
    have e : cut v 1 = len v 0 := by simpa [cut_zero] using cut_next v (0:Fin 1)
    rw [e]
    rfl
  | succ n ih =>
    have e : len (Fin.init v) 0=len v 0 := rfl
    change (story b n (fun i => ((Fin.init v) i).toNNReal) (len v 0-a)).1 +
      len v (Fin.last (n+1)) = cut v (n+1+1)-a
    rw [←e,ih,cut_init v le_rfl,
        show cut v (n+1+1)=cut v (n+1)+len v (Fin.last (n+1)) from cut_next v (Fin.last (n+1))]
    ring

private theorem finiteFilm_here {n : ℕ} (b : Bool)
    (p : (Fin (n + 1) → ℝ) × ℝ) (t : ℝ) (i : Fin (n + 1))
    (lo : cut p.1 i.val ≤ p.2 + t) (hi : p.2 + t < cut p.1 (i.val + 1)) :
    finiteFilm true b p t = on b i.val := by
  classical
  have unique (j : Fin (n+1)) (l : cut p.1 j.val ≤ p.2+t)
      (h : p.2+t < cut p.1 (j.val+1)) : j=i := by
    by_contra neq
    rcases lt_or_gt_of_ne (fun e : j.val=i.val => neq (Fin.ext e)) with lt|gt
    · have js : j.val + 1 ≤ i.val := Nat.succ_le_of_lt lt
      exact (not_lt_of_ge (le_trans (cut_mono p.1 js) lo)) h
    · have is : i.val + 1 ≤ j.val := Nat.succ_le_of_lt gt
      exact (not_lt_of_ge (le_trans (cut_mono p.1 is) l)) hi
  cases e : on b i.val
  · simp only [finiteFilm,ite_true,decide_eq_false_iff_not]
    rintro ⟨j,cl,l,h⟩
    rw [unique j l h,e] at cl
    cases cl
  · simp only [finiteFilm,ite_true,decide_eq_true_eq]
    exact ⟨i,e,lo,hi⟩

private theorem film_prefix {n : ℕ} (b : Bool)
    (p : (Fin (n + 2) → ℝ) × ℝ) (t : ℝ) (h : p.2 + t < cut p.1 (n + 1)) :
    finiteFilm true b p t = finiteFilm true b (Fin.init p.1,p.2) t := by
  classical
  simp only [finiteFilm,ite_true,decide_eq_decide]
  constructor
  · rintro ⟨i,cl,lo,hi⟩
    have i' : i.val < n+1 := by
      by_contra! le
      exact (not_lt_of_ge ((cut_mono p.1 le).trans lo)) h
    exact ⟨⟨i.val,i'⟩,cl,by simpa only [cut_init p.1 (by omega : i.val≤n+1)] using lo,
      by simpa only [cut_init p.1 (by omega : i.val+1≤n+1)] using hi⟩
  · rintro ⟨i,cl,lo,hi⟩
    exact ⟨i.castSucc,cl,
      by simpa only [Fin.val_castSucc,cut_init p.1 (by omega : i.val≤n+1)] using lo,
      by simpa only [Fin.val_castSucc,cut_init p.1 (by omega : i.val+1≤n+1)] using hi⟩

private theorem story_film (b : Bool) (n : ℕ) (v : Fin (n + 1) → ℝ) (a t : ℝ)
    (lo : 0 ≤ a + t) (hi : a + t < cut v (n + 1)) :
    (story b n (fun i => (v i).toNNReal) (len v 0-a)).2.2 t = finiteFilm true b (v,a) t := by
  induction n with
  | zero =>
    rw [finiteFilm_here b (v,a) t (0:Fin 1) (by simpa [cut_zero] using lo) hi]
    cases b <;> rfl
  | succ n ih =>
    have e : len (Fin.init v) 0=len v 0 := rfl
    change (if (story b n (fun i => ((Fin.init v) i).toNNReal) (len v 0-a)).1≤t
      then on b (n+1:ℕ) else
        (story b n (fun i => ((Fin.init v) i).toNNReal) (len v 0-a)).2.2 t) = _
    rw [←e,story_end,cut_init v le_rfl]
    by_cases h : cut v (n+1) ≤ a+t
    · rw [ite_eq_left (by linarith : cut v (n+1)-a≤t)]
      exact (finiteFilm_here b (v,a) t (Fin.last (n+1)) h hi).symm
    · rw [ite_eq_right (by linarith [lt_of_not_ge h] : ¬cut v (n+1)-a≤t)]
      rw [film_prefix b (v,a) t (lt_of_not_ge h)]
      exact ih (Fin.init v) (by rw [cut_init v le_rfl]; exact lt_of_not_ge h)


private abbrev RealTape (n : ℕ) := (Fin (n+1) → ℝ) × ℝ

private def windowTape (closed : Bool) (b : Bool) (n : ℕ) (W : ℝ)
    (p : RealTape n) (t : Icc 0 W) : Bool := finiteFilm closed b p t

private theorem windowTape_meas (closed : Bool) (b : Bool) (n : ℕ) (W : ℝ) :
    Measurable (windowTape closed b n W) :=
  Measurable.of_eval (fun t => finiteFilm_meas closed b t)

/-- Reverse time inside the observation window by evaluating at `W-t`. -/
def rewindWindow (W : ℝ) (f : Icc 0 W → Bool) (t : Icc 0 W) : Bool :=
  f ⟨W-(t:ℝ),sub_nonneg.mpr t.property.2,by linarith [t.property.1]⟩

private theorem rewindWindow_meas (W : ℝ) : Measurable (rewindWindow W) :=
  Measurable.of_eval (fun t => measurable_pi_apply
    (⟨W-(t:ℝ),sub_nonneg.mpr t.property.2,by linarith [t.property.1]⟩ : Icc 0 W))

private def exactBand (n : ℕ) (W : ℝ) : Set (RealTape n) :=
  {p | (0 < p.2 ∧ p.2 < len p.1 0) ∧
    (cut p.1 n < p.2+W ∧ p.2+W < cut p.1 (n+1))}

private theorem len_meas {n : ℕ} (i : Fin (n + 1)) : Measurable (fun v => len v i) :=
  measurable_coe_nnreal_real.comp (measurable_real_toNNReal.comp (measurable_pi_apply i))

private theorem exactBand_meas (n : ℕ) (W : ℝ) : MeasurableSet (exactBand n W) := by
  exact (measurableSet_lt (measurable_const (a:=0)) measurable_snd).inter
    (measurableSet_lt measurable_snd ((len_meas 0).comp measurable_fst)) |>.inter
    ((measurableSet_lt ((cut_meas n).comp measurable_fst) (measurable_snd.add_const W)).inter
      (measurableSet_lt (measurable_snd.add_const W) ((cut_meas (n+1)).comp measurable_fst)))

private theorem len_eq {n : ℕ} (v : Fin (n + 1) → ℝ) (i : Fin (n + 1)) (h : 0 ≤ v i) :
    len v i = v i := Real.coe_toNNReal _ h

private theorem member_initial {n : ℕ} (p : RealTape n) :
    (0 < p.2 ∧ p.2 < len p.1 0) ↔ (0 < p.2 ∧ p.2 < p.1 0) := by
  by_cases h : 0≤p.1 0
  · simp [len_eq _ _ h]
  · have hz : len p.1 0 = 0 := by
      simp [len,Real.toNNReal_eq_zero.mpr (le_of_not_ge h)]
    rw [hz]
    constructor
    · intro e
      exact False.elim (lt_asymm e.1 e.2)
    · intro e
      exact False.elim (h (e.1.le.trans e.2.le))

private theorem exactBand_refl (n : ℕ) (W : ℝ) :
    reflTape (n:=n) W ⁻¹' exactBand n W = exactBand n W := by
  ext p
  have one : cut p.1 1 = len p.1 0 := by
    rw [show cut p.1 1 = cut p.1 0+len p.1 0 from cut_next p.1 (0:Fin (n+1)),cut_zero,zero_add]
  have last : cut p.1 (n+1) = cut p.1 n+len p.1 (Fin.last n) := cut_next p.1 (Fin.last n)
  have v0 : len (fun i => p.1 (Fin.rev i)) 0 = len p.1 (Fin.last n) := by
    have e : (0 : Fin (n+1)).rev = Fin.last n := by
      apply Fin.ext
      simp
    exact congrArg (fun i => len p.1 i) e
  change ((0 < cut p.1 (n+1)-W-p.2 ∧
      cut p.1 (n+1)-W-p.2 < len (fun i => p.1 (Fin.rev i)) 0) ∧
      (cut (fun i => p.1 (Fin.rev i)) n < (cut p.1 (n+1)-W-p.2)+W ∧
      (cut p.1 (n+1)-W-p.2)+W < cut (fun i => p.1 (Fin.rev i)) (n+1))) ↔ _
  rw [v0,cut_rev _ _ (by omega : n≤n+1),cut_rev _ _ le_rfl,
    show n+1-n=1 by omega,Nat.sub_self,cut_zero,one]
  change _ ↔ (0 < p.2 ∧ p.2 < len p.1 0) ∧
    (cut p.1 n < p.2+W ∧ p.2+W < cut p.1 (n+1))
  constructor <;> rintro ⟨⟨l,r⟩,⟨L,R⟩⟩ <;>
    exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩

variable (k : ℕ) {a : ℝ} (u : (b : Bool) → Design (alphabet k b) a)
  (J B : ℕ) (ha : 0 < a) (G : ∀ i, Guarantees B J (u i).D (u i).g a)
  (cal : ∀ c j, target (u c).g j = unif (alphabet k c))
local notation "A" => actualDwellTape k u J B ha G cal
local notation "O" => ordinaryDwellTape k u J B ha G cal
local notation "Wm" => wordMachine k u J B ha G cal

/-- The actual ordinary window stratum where exactly n visible crossings
are reached and the right endpoint lies in the last complete dwell. -/
private def nthVisitMeasure (n : ℕ) (b : Bool) (W : ℝ) : Measure (RealTape n) :=
  ((A n b).prod volume).restrict (exactBand n W)

local notation "τ" => nthVisitMeasure k u J B ha G cal

private theorem nth_as_ordinary (n : ℕ) (b : Bool) (W : ℝ) :
    τ n b W = (O n b 0).restrict (exactBand n W) := by
  unfold nthVisitMeasure ordinaryDwellTape
  rw [Measure.restrict_restrict (exactBand_meas n W)]
  congr 1
  symm
  exact inter_eq_left.mpr (fun p hp => (member_initial p).mp hp.1)

private instance nthFinite (n : ℕ) (b : Bool) (W : ℝ) : IsFiniteMeasure (τ n b W) := by
  rw [nth_as_ordinary]
  infer_instance

private theorem nth_refl (n : ℕ) (b : Bool) (W : ℝ) :
    MeasurePreserving (reflTape W) (τ n b W) (τ n (on b n) W) := by
  have H := (native_complete_tape_reversal k u J B ha G cal n b).skew_product
    (g:=fun (v : Fin (n+1) → ℝ) (s : ℝ) => cut v (n+1)-W-s)
    ((((cut_meas (n+1)).comp measurable_fst).sub_const W).sub measurable_snd)
    (ae_of_all _ (fun v =>
      (Measure.measurePreserving_sub_left (volume : Measure ℝ) (cut v (n+1)-W)).map_eq))
  change MeasurePreserving (reflTape W) _ _ at H
  simpa only [nthVisitMeasure, exactBand_refl] using H.restrict_preimage (exactBand_meas n W)

private theorem tape_tie_null (n : ℕ) (b : Bool) (t : ℝ) (j : ℕ) :
    ∀ᵐ p ∂(A n b).prod volume, p.2+t ≠ cut p.1 j := by
  apply (Measure.ae_prod_iff_ae_ae ?_).mpr
  · apply ae_of_all
    intro v
    have e : ∀ᵐ s : ℝ ∂volume, s ≠ cut v j-t := by rw [ae_iff]; simp
    exact e.mono (fun s hs h => hs (by linarith only [h]))
  · exact (measurableSet_eq_fun (measurable_snd.add_const t)
      ((cut_meas j).comp measurable_fst)).compl

private theorem film_open_ae (n : ℕ) (b : Bool) (W t : ℝ) :
    ∀ᵐ p ∂τ n b W, finiteFilm true b p t = finiteFilm false b p t := by
  have q (j : ℕ) : ∀ᵐ p ∂τ n b W, p.2+t ≠ cut p.1 j :=
    ae_restrict_of_ae (tape_tie_null k u J B ha G cal n b t j)
  filter_upwards [ae_all_iff.mpr q] with p hp
  simp only [finiteFilm,decide_eq_decide,ite_true,ite_false,Bool.false_eq_true]
  constructor
  · rintro ⟨i,c,l,r⟩
    exact ⟨i,c,lt_of_le_of_ne l (hp i.val).symm,r⟩
  · rintro ⟨i,c,l,r⟩
    exact ⟨i,c,l.le,r⟩

private theorem nth_window_open (n : ℕ) (b : Bool) (W : ℝ) :
    (τ n b W).map (windowTape true b n W) = (τ n b W).map (windowTape false b n W) := by
  let ν := (τ n b W).map (windowTape false b n W)
  let fam (i : Finset (Icc 0 W)) := ν.map (i.restrict (π:=fun _ => Bool))
  have lim : IsProjectiveLimit (α:=fun _ : Icc 0 W => Bool) ν fam := fun _ => rfl
  apply IsProjectiveLimit.unique _ lim
  intro I
  change ((τ n b W).map (windowTape true b n W)).map I.restrict =
    ((τ n b W).map (windowTape false b n W)).map I.restrict
  rw [Measure.map_map (Finset.measurable_restrict I) (windowTape_meas ..),
    Measure.map_map (Finset.measurable_restrict I) (windowTape_meas ..)]
  apply Measure.map_congr
  have h : ∀ᵐ p ∂τ n b W,∀ i:I, finiteFilm true b p i = finiteFilm false b p i :=
    ae_all_iff.mpr (fun i => film_open_ae k u J B ha G cal n b W i)
  exact h.mono (fun p hp => funext hp)

/-- Exact phase-correct time reversal of the true finite-window strata:
it transports the offset to the overshoot in the final dwell, using
the native incoming flux and literal Lebesgue within-dwell measure. -/
private theorem exact_window_stratum_reversal (n : ℕ) (b : Bool) (W : ℝ) :
    ((τ n b W).map (windowTape true b n W)).map (rewindWindow W) =
      (τ n (on b n) W).map (windowTape true (on b n) n W) := by
  rw [nth_window_open k u J B ha G cal n b W,
    nth_window_open k u J B ha G cal n (on b n) W,
    Measure.map_map (rewindWindow_meas W) (windowTape_meas ..)]
  have E : rewindWindow W ∘ windowTape false b n W =
      windowTape false (on b n) n W ∘ reflTape W := by
    funext p t
    exact (film_reflect W b p t).symm
  rw [E, ← Measure.map_map (windowTape_meas ..) (nth_refl k u J B ha G cal n b W).measurable,
    (nth_refl k u J B ha G cal n b W).map_eq]


private theorem duration_prefix_meas (n : ℕ) :
    Measurable (Fin.init : (Fin (n+2) → ℝ) → (Fin (n+1) → ℝ)) :=
  Measurable.of_eval (fun i => measurable_pi_apply i.castSucc)

private theorem tape_integral (n : ℕ) (b : Bool) (F : (Fin (n + 1) → ℝ) → ℝ≥0∞) :
    (∫⁻ v,F v ∂A n b) = seqMean k u J B ha G cal b n (fun _ => F) := by
  unfold actualDwellTape seqMean seqWeight seqDens
  rw [lintegral_finsetSum_measure]
  simp only [lintegral_smul_measure,smul_eq_mul]

private theorem tape_drop (n : ℕ) (b : Bool) :
    MeasurePreserving Fin.init (A (n+1) b) (A n b) := by
  classical
  refine ⟨duration_prefix_meas n,?_⟩
  ext E mE
  rw [Measure.map_apply (duration_prefix_meas n) mE]
  rw [←lintegral_indicator_one₀ (mE.preimage (duration_prefix_meas n)).nullMeasurableSet,
    ←lintegral_indicator_one₀ mE.nullMeasurableSet,
    tape_integral k u J B ha G cal,
    tape_integral k u J B ha G cal]
  have m (x : Buffers k (n+1)) : Measurable
      ((Fin.init ⁻¹' E).indicator (1 : (Fin (n+2) → ℝ) → ℝ≥0∞)) :=
    measurable_const.indicator (mE.preimage (duration_prefix_meas n))
  rw [seqMean_succ k u J B ha G cal b n _ m]
  congr 1
  funext x v
  have equ (s : ℝ) :
      (Fin.init ⁻¹' E).indicator (1 : (Fin (n+2) → ℝ) → ℝ≥0∞) (Fin.snoc v s) =
      E.indicator (1 : (Fin (n+1) → ℝ) → ℝ≥0∞) v := by
    classical
    by_cases h : v ∈ E <;> simp [Set.indicator,h]
  simp_rw [equ,lintegral_const,measure_univ,mul_one]
  rw [←Finset.sum_mul]
  have ph : on b (n+1:ℕ) = !(on b n) := by simpa only [Nat.cast_succ] using on_next b n
  have e : (∑ y : Buffer k, ENNReal.ofReal
        ((Wm).reg (A62U12.Ideal.lastReg b x) (on b (n+1:ℕ),y))) = 1 := by
    change (∑ y, ENNReal.ofReal ((Wm).reg (on b n, x (Fin.last n)) (on b (n+1:ℕ),y)))=1
    simp_rw [ph,reg_literal_cut k u J B ha G cal]
    exact mixed_unit k J (on b n) (x (Fin.last n))
  rw [e,one_mul]

private def dropOrd {n : ℕ} (p : RealTape (n + 1)) : RealTape n := (Fin.init p.1,p.2)

private theorem ordinary_drop (n : ℕ) (b : Bool) :
    MeasurePreserving dropOrd (O (n+1) b 0) (O n b 0) := by
  have mp := (tape_drop k u J B ha G cal n b).prod (MeasurePreserving.id (volume : Measure ℝ))
  let S : Set (RealTape n) := {p | 0 < p.2 ∧ p.2 < p.1 0}
  have me : Measurable (fun p : RealTape n => p.1 0) :=
    (measurable_pi_apply (0:Fin (n+1))).comp measurable_fst
  have ms : MeasurableSet S := (measurableSet_lt (measurable_const (a:=0)) measurable_snd).inter
    (measurableSet_lt measurable_snd me)
  exact mp.restrict_preimage ms

private def coverBand (n : ℕ) (W : ℝ) : Set (RealTape n) :=
  {p | p.2+W < cut p.1 (n+1)}

private theorem cover_meas (n : ℕ) (W : ℝ) : MeasurableSet (coverBand n W) :=
  measurableSet_lt (measurable_snd.add_const W) ((cut_meas (n+1)).comp measurable_fst)

private def capLaw (n : ℕ) (b : Bool) (W : ℝ) : Measure (Icc 0 W → Bool) :=
  ((O n b 0).restrict (coverBand n W)).map (windowTape true b n W)

local notation "κ" => capLaw k u J B ha G cal

private theorem ordinary_inside (n : ℕ) (b : Bool) :
    ∀ᵐ p ∂O n b 0, 0 < p.2 ∧ p.2 < p.1 0 := by
  have me : Measurable (fun p : RealTape n => p.1 0) :=
    (measurable_pi_apply (0:Fin (n+1))).comp measurable_fst
  exact ae_restrict_mem ((measurableSet_lt (measurable_const (a:=0)) measurable_snd).inter
    (measurableSet_lt measurable_snd me))

private theorem cap_integral (n : ℕ) (b : Bool) (W : ℝ) (E : Set (Icc 0 W → Bool))
    (hE : MeasurableSet E) :
    (∫⁻ p, nativeForwardPay b n W E p.1 (p.1 0 - p.2) ∂O n b 0) = κ n b W E := by
  rw [capLaw,Measure.map_apply (windowTape_meas ..) hE,
    Measure.restrict_apply (hE.preimage (windowTape_meas ..)),
    ←lintegral_indicator_one₀
      ((hE.preimage (windowTape_meas ..)).inter (cover_meas n W)).nullMeasurableSet]
  apply lintegral_congr_ae
  filter_upwards [ordinary_inside k u J B ha G cal n b] with p h
  have l : len p.1 0=p.1 0 := len_eq _ _ (h.1.le.trans h.2.le)
  unfold nativeForwardPay
  dsimp only
  rw [←l,story_end]
  by_cases fin : p ∈ coverBand n W
  · have long : p.2+W < cut p.1 (n+1) := fin
    have notlate : ¬cut p.1 (n+1) - p.2 ≤ W := by linarith
    rw [ite_eq_right notlate]
    have e : clip W (story b n (fun i => (p.1 i).toNNReal) (len p.1 0-p.2)) =
        windowTape true b n W p := by
      funext t
      exact story_film b n p.1 p.2 t (by linarith [t.property.1]) (by linarith [t.property.2])
    classical
    by_cases ok : windowTape true b n W p ∈ E <;> simp [Set.indicator,e,fin,ok]
  · have notlong : ¬p.2+W < cut p.1 (n+1) := fin
    have late : cut p.1 (n+1)-p.2 ≤ W := by linarith [le_of_not_gt notlong]
    rw [ite_eq_left late]
    simp [Set.indicator,fin]

private theorem cap_base (b : Bool) (W : ℝ) (hW : 0 ≤ W) :
    κ 0 b W = (τ 0 b W).map (windowTape true b 0 W) := by
  rw [capLaw,nth_as_ordinary]
  congr 1
  apply Measure.restrict_congr_set
  filter_upwards [ordinary_inside k u J B ha G cal 0 b] with p hp
  change _ ↔ (0 < p.2 ∧ p.2 < len p.1 0) ∧ (cut p.1 0 < p.2+W ∧ _)
  have h := (member_initial p).mpr hp
  rw [cut_zero]
  simp [coverBand,h,show 0 < p.2+W by linarith [hp.1]]

private theorem cap_step (n : ℕ) (b : Bool) (W : ℝ) :
    κ (n+1) b W = κ n b W + (τ (n+1) b W).map (windowTape true b (n+1) W) := by
  let X := O (n+1) b 0
  let U := dropOrd ⁻¹' coverBand n W
  let V := exactBand (n+1) W
  have mU : MeasurableSet U := (cover_meas n W).preimage
    (ordinary_drop k u J B ha G cal n b).measurable
  have mV : MeasurableSet V := exactBand_meas (n+1) W
  have Udef (p : RealTape (n+1)) : p ∈ U ↔ p.2+W < cut p.1 (n+1) := by
    change p.2+W < cut (Fin.init p.1) (n+1) ↔ _
    rw [cut_init p.1 le_rfl]
  have dis : Disjoint U V := by
    rw [Set.disjoint_left]
    intro p x y
    exact (lt_asymm ((Udef p).mp x) y.2.1)
  have union : coverBand (n+1) W =ᵐ[X] U∪V := by
    have notie : ∀ᵐ p ∂X, p.2+W ≠ cut p.1 (n+1) :=
      ae_restrict_of_ae (tape_tie_null k u J B ha G cal (n+1) b W (n+1))
    filter_upwards [ordinary_inside k u J B ha G cal (n+1) b,notie] with p hp ne
    change (p.2+W < cut p.1 (n+2)) ↔ (p ∈ U ∨ p ∈ V)
    rw [Udef]
    change (p.2+W < cut p.1 (n+2)) ↔ (p.2+W < cut p.1 (n+1) ∨
      ((0 < p.2 ∧ p.2 < len p.1 0) ∧ cut p.1 (n+1) < p.2+W ∧ p.2+W < cut p.1 (n+2)))
    have h := (member_initial p).mpr hp
    constructor
    · intro r
      rcases lt_or_gt_of_ne ne with less|more
      · exact Or.inl less
      · exact Or.inr ⟨h,more,r⟩
    · rintro (less|⟨_,_,r⟩)
      · exact less.trans_le (cut_mono p.1 (Nat.le_succ _))
      · exact r
  have first : (X.restrict U).map (windowTape true b (n+1) W) = κ n b W := by
    let dp := ordinary_drop k u J B ha G cal n b
    have map := (dp.restrict_preimage (cover_meas n W)).map_eq
    have eq : windowTape true b (n+1) W =ᵐ[X.restrict U]
        windowTape true b n W ∘ dropOrd := by
      filter_upwards [ae_restrict_mem (μ:=X) mU] with p hp
      funext t
      exact film_prefix b p t (by linarith [(Udef p).mp hp,t.property.2])
    rw [Measure.map_congr eq,←Measure.map_map (windowTape_meas ..) dp.measurable]
    change ((X.restrict U).map dropOrd).map (windowTape true b n W) = _
    rw [map]
    rfl
  rw [capLaw, Measure.restrict_congr_set union, Measure.restrict_union dis mV,
    Measure.map_add _ _ (windowTape_meas ..), first, nth_as_ordinary]

private theorem stratum_sum_rewind (n : ℕ) (W : ℝ) (E : Set (Icc 0 W → Bool))
    (hE : MeasurableSet E) :
    (∑ b : Bool, (2:ℝ≥0∞)⁻¹ *
      ((τ n b W).map (windowTape true b n W)) (rewindWindow W ⁻¹' E)) =
    ∑ b : Bool, (2:ℝ≥0∞)⁻¹ * ((τ n b W).map (windowTape true b n W)) E := by
  have eq (b : Bool) :
      ((τ n b W).map (windowTape true b n W)) (rewindWindow W ⁻¹' E) =
        ((τ n (on b n) W).map (windowTape true (on b n) n W)) E := by
    rw [←Measure.map_apply (rewindWindow_meas W) hE,exact_window_stratum_reversal]
  simp_rw [eq]
  let perm : Equiv.Perm Bool := ⟨fun b => on b n,fun b => on b n,
    fun b => phase_invol (n:=n) b,fun b => phase_invol (n:=n) b⟩
  exact Equiv.sum_comp perm (fun b => (2:ℝ≥0∞)⁻¹ * ((τ n b W).map (windowTape true b n W)) E)

private theorem cap_sum_rewind (n : ℕ) (W : ℝ) (hW : 0 ≤ W) (E : Set (Icc 0 W → Bool))
    (hE : MeasurableSet E) :
    (∑ b : Bool, (2:ℝ≥0∞)⁻¹ * κ n b W (rewindWindow W ⁻¹' E)) =
      ∑ b : Bool, (2:ℝ≥0∞)⁻¹ * κ n b W E := by
  induction n with
  | zero =>
    simp_rw [cap_base k u J B ha G cal _ W hW]
    exact stratum_sum_rewind k u J B ha G cal 0 W E hE
  | succ n ih =>
    simp_rw [cap_step k u J B ha G cal n _ W, add_apply, mul_add, Finset.sum_add_distrib]
    rw [ih, stratum_sum_rewind k u J B ha G cal (n+1) W E hE]

/-- The physical observable movie on any closed window of the native
boundary-refresh CTMC is invariant under reflection of that window.
The hidden finite generator need not itself be reversible. The proof
sums the exact crossing strata, conditioned on actual physical durations. -/
theorem native_physical_window_reversal (hB : 0 < B)
    (nm : (∑ x, rho Wm x) = 1)
    [MeasurableSpace (Site Wm)] [MeasurableSingletonClass (Site Wm)]
    {μ : Measure (ℝ → Site Wm)} (law : hiddenLaw (physicalSkeleton Wm nm) μ)
    (d W : ℝ) (hW : 0 ≤ W) :
    (μ.map (readWindow (fun z : Site Wm => z.1.1.1) d W)).map (rewindWindow W) =
      μ.map (readWindow (fun z : Site Wm => z.1.1.1) d W) := by
  ext E hE
  rw [Measure.map_apply (rewindWindow_meas W) hE,
    native_physical_window_from_complete_tapes k u J B ha G cal hB nm law d W hW _
      (hE.preimage (rewindWindow_meas W)),
    native_physical_window_from_complete_tapes k u J B ha G cal hB nm law d W hW _ hE]
  simp_rw [cap_integral k u J B ha G cal _ _ W _ (hE.preimage (rewindWindow_meas W)),
    cap_integral k u J B ha G cal _ _ W _ hE]
  exact iSup_congr fun n => cap_sum_rewind k u J B ha G cal n W hW E hE

/-- Ordinary-time reversal of the full signed observable film of the
original finite wordMachine. No deterministic maximum on visits or
on the observation interval is imposed. This does not claim microscopic
detailed balance or a lower bound on hidden dissipation. -/
theorem native_untruncated_observed_reversal (hB : 0 < B)
    (nm : (∑ x, rho Wm x) = 1)
    [MeasurableSpace (Site Wm)] [MeasurableSingletonClass (Site Wm)]
    {μ : Measure (ℝ → Site Wm)} [IsProbabilityMeasure μ]
    (law : hiddenLaw (physicalSkeleton Wm nm) μ) :
    let project (f : ℝ → Site Wm) (t : ℝ) : Bool := (f t).1.1.1
    (μ.map project).map backwards = μ.map project := by
  let color (z : Site Wm) : Bool := z.1.1.1
  let project (f : ℝ → Site Wm) : Film := color ∘ f
  have mp : Measurable project :=
    Measurable.of_eval (fun t => (measurable_of_countable color).comp (measurable_pi_apply t))
  change (μ.map project).map backwards = μ.map project
  let ν := μ.map project
  let fam (I : Finset ℝ) := ν.map (I.restrict (π:=fun _ => Bool))
  have lim : IsProjectiveLimit (α:=fun _ : ℝ => Bool) ν fam := fun _ => rfl
  let hν : IsProbabilityMeasure ν := inferInstance
  apply IsProjectiveLimit.unique _ lim
  intro I
  let R : ℝ := ∑ t ∈ I, |t|
  have hR : 0≤R := Finset.sum_nonneg (fun t _ => abs_nonneg t)
  let time (i : I) : Icc 0 (R+R) := by
    have h : |(i:ℝ)|≤R := Finset.single_le_sum (fun t _ => abs_nonneg t) i.property
    exact ⟨(i:ℝ)+R, by linarith [neg_abs_le (i:ℝ)], by linarith [le_abs_self (i:ℝ)]⟩
  let slice (f : Icc 0 (R+R) → Bool) : I → Bool := fun i => f (time i)
  have ms : Measurable slice := Measurable.of_eval (fun t => measurable_pi_apply (time t))
  have obs : I.restrict (π:=fun _ : ℝ => Bool) ∘ project =
      slice ∘ readWindow color (-R) (R+R) := by
    funext f i
    change color (f i) = color (f (((i:ℝ)+R)+ -R))
    rw [show ((i:ℝ)+R)+ -R=(i:ℝ) by ring]
  have rev : (I.restrict (π:=fun _ : ℝ => Bool)) ∘ (backwards ∘ project) =
      slice ∘ (rewindWindow (R+R) ∘ readWindow color (-R) (R+R)) := by
    funext f i
    change color (f (-i)) = color (f ((R+R-((i:ℝ)+R))+ -R))
    rw [show (R+R-((i:ℝ)+R))+ -R=(-(i:ℝ)) by ring]
  change ((μ.map project).map backwards).map I.restrict = (μ.map project).map I.restrict
  rw [Measure.map_map backwards_meas mp,
    Measure.map_map (Finset.measurable_restrict I) (backwards_meas.comp mp),
    Measure.map_map (Finset.measurable_restrict I) mp, rev, obs,
    ←Measure.map_map ms ((rewindWindow_meas (R+R)).comp (readWindow_meas ..)),
    ←Measure.map_map (rewindWindow_meas (R+R)) (readWindow_meas ..),
    ←Measure.map_map ms (readWindow_meas ..)]
  congr 1
  exact native_physical_window_reversal k u J B ha G cal hB nm law (-R) (R+R) (add_nonneg hR hR)

end ExactReversal

section SameWitnessLimit
open A62U12.Ideal A62U12.Flow A62U12.Path A62U12.Physical A62U12.Palm
  A62U12.Family A62U12.Bridge A62U12.Accuracy A62U12.Mark A62U12.Window
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

/-- One physical calibrated finite tier of the original marked-clock
boundary-refresh construction. The tier cannot be replaced by a grid
generator or an independently chosen film law. -/
structure NativeWordTier (k : ℕ) (c : ℝ) (hc : Real.log (3 / 2) ≤ c) where
  /-- Number of refinement levels in the certified native word construction. -/
  depth : ℕ
  guarantees : ∀ i, Guarantees (2^(4*depth)) depth
    ((s2 k c hc) i).D ((s2 k c hc) i).g (minMass k)
  mass_one : (∑ x, rho
      (wordMachine k (s2 k c hc) depth (2^(4*depth)) (minMass_pos k)
        guarantees (s2_cal k c hc)) x)=1

/-- Finite register-and-clock machine built from this tier’s depth and row guarantees. -/
def NativeWordTier.machine {k : ℕ} {c : ℝ} {hc : Real.log (3 / 2) ≤ c}
    (T : NativeWordTier k c hc) :=
  wordMachine k (s2 k c hc) T.depth (2^(4*T.depth)) (minMass_pos k)
    T.guarantees (s2_cal k c hc)

instance {k : ℕ} {c : ℝ} {hc : Real.log (3 / 2) ≤ c}
    (T : NativeWordTier k c hc) : MeasurableSpace (Site T.machine) := ⊤

instance {k : ℕ} {c : ℝ} {hc : Real.log (3 / 2) ≤ c}
    (T : NativeWordTier k c hc) : MeasurableSingletonClass (Site T.machine) :=
  ⟨fun _ => trivial⟩

/-- Read the observable Boolean from the register component of a physical site. -/
def NativeWordTier.color {k : ℕ} {c : ℝ} {hc : Real.log (3 / 2) ≤ c}
    (T : NativeWordTier k c hc) (z : Site T.machine) : Bool := z.1.1.1

private def planWindow (j : ℕ) : ℝ := (j:ℝ)+1
private def planError (j : ℕ) : ℝ := (planWindow j)⁻¹

private theorem error_pos (j : ℕ) : 0 < planError j := by unfold planError planWindow; positivity
private theorem error_le_one (j : ℕ) : planError j ≤ 1 := by
  unfold planError planWindow
  exact inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α:=ℝ) j])

private theorem error_to_zero :
    Tendsto (fun j => ENNReal.ofReal (planError j)) atTop (𝓝 0) := by
  have growth : Tendsto (fun j : ℕ => (j:ℝ)+1) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have e : Tendsto (fun j => planError j) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp growth
  change Tendsto (ENNReal.ofReal ∘ fun j => planError j) atTop (𝓝 0)
  simpa only [ENNReal.ofReal_zero] using (ENNReal.continuous_ofReal.tendsto (0:ℝ)).comp e

private theorem tier_choice (k : ℕ) (c : ℝ) (hc : Real.log (3 / 2) ≤ c) (j : ℕ) :
    ∃ T : NativeWordTier k c hc,
      ∃ H : Measure (RegularPath (Site T.machine)),
        IsProbabilityMeasure H ∧
        hiddenLaw (physicalSkeleton T.machine T.mass_one) (H.map Subtype.val) ∧
        (∀ d,H.map (timeShift d)=H) ∧
        ∀ d : ℝ, eventTV ((idealFilm k c hc).map (readWindow id d (planWindow j)))
          (H.map (readWindow T.color d (planWindow j) ∘ Subtype.val)) ≤
            ENNReal.ofReal (planError j) := by
  obtain ⟨F,K,_,upper⟩ := physical_to_physical k c (planWindow j) hc
    (by unfold planWindow; positivity)
  obtain ⟨D,_,G,nm,_,_,_,H,p,law,stat,tv⟩ := upper (planError j) (error_pos j) (error_le_one j)
  let T : NativeWordTier k c hc := ⟨D,G,nm⟩
  exact ⟨T,H,p,law nm,stat,tv⟩

private def shrinkWindow (V W : ℝ) (le : W ≤ V)
    (f : Icc 0 V → Bool) (t : Icc 0 W) : Bool :=
  f ⟨t,t.property.1,t.property.2.trans le⟩

private theorem shrinkWindow_meas (V W : ℝ) (le : W ≤ V) :
    Measurable (shrinkWindow V W le) :=
  Measurable.of_eval fun t => measurable_pi_apply (⟨t,t.property.1,t.property.2.trans le⟩ : Icc 0 V)

private theorem shorterWindow_tv {X : Type*} [Finite X] [MeasurableSpace X]
    [MeasurableSingletonClass X]
    (P : Measure (RegularPath X)) (Q : Measure A62U12.Ideal.Film) (b : X → Bool)
    (d V W : ℝ) (le : W ≤ V) (ε : ℝ≥0∞)
    (h : eventTV (Q.map (readWindow id d V)) (P.map (readWindow b d V ∘ Subtype.val)) ≤ ε) :
    eventTV (Q.map (readWindow id d W)) (P.map (readWindow b d W ∘ Subtype.val)) ≤ ε := by
  let := Fintype.ofFinite X
  let r := shrinkWindow V W le
  have m : Measurable r := shrinkWindow_meas V W le
  have eq : readWindow id d W = r ∘ readWindow id d V := rfl
  have eq' : readWindow b d W ∘ (Subtype.val : RegularPath X→ℝ→X) =
      r ∘ (readWindow b d V ∘ Subtype.val) := rfl
  rw [eq,eq',← Measure.map_map m (readWindow_meas ..),
    ← Measure.map_map m ((readWindow_meas ..).comp measurable_subtypeVal),eventTV_le]
  intro E me
  rw [Measure.map_apply m me,Measure.map_apply m me]
  exact (eventTV_le ..).mp h (r ⁻¹' E) (m me)

/-- One sequence of the actual calibrated wordMachine tiers has vanishing
total variation on each fixed translated physical window against the
original ideal suspension. Each tier already carries the genuine
stationary hidden generator and has exact full observed time reversal.
The machines are chosen just once, for expanding windows and shrinking
errors, not re-chosen when a fixed comparison window is requested. -/
theorem native_same_witness_window_sequence (k : ℕ) (c : ℝ) (hc : Real.log (3 / 2) ≤ c) :
    ∃ T : ℕ → NativeWordTier k c hc,
      ∃ H : ∀ j, Measure (RegularPath (Site (T j).machine)),
        (∀ j, IsProbabilityMeasure (H j)) ∧
        (∀ j,hiddenLaw (physicalSkeleton (T j).machine (T j).mass_one) ((H j).map Subtype.val)) ∧
        (∀ j d,(H j).map (timeShift d)=H j) ∧
        (∀ j,
          (((H j).map Subtype.val).map (fun f t => (T j).color (f t))).map backwards =
          ((H j).map Subtype.val).map (fun f t => (T j).color (f t))) ∧
        ∀ d W : ℝ, 0≤W → Tendsto (fun j =>
          eventTV ((idealFilm k c hc).map (readWindow id d W))
            ((H j).map (readWindow (T j).color d W ∘ Subtype.val))) atTop (𝓝 0) := by
  choose T H prob law stat tv using fun j => tier_choice k c hc j
  refine ⟨T,H,prob,law,stat,?_,?_⟩
  · intro j
    let P := (H j).map Subtype.val
    have pi : IsProbabilityMeasure (H j) := prob j
    have pj : IsProbabilityMeasure P := inferInstance
    let K := T j
    change (P.map (fun f t => K.color (f t))).map backwards = P.map (fun f t => K.color (f t))
    exact native_untruncated_observed_reversal k (s2 k c hc) K.depth (2^(4*K.depth)) (minMass_pos k)
      K.guarantees (s2_cal k c hc) (by positivity) K.mass_one (law j)
  · intro d W _
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds error_to_zero
    · exact Eventually.of_forall (fun _ => bot_le)
    · obtain ⟨M,hM⟩ := exists_nat_ge W
      filter_upwards [eventually_ge_atTop M] with j hj
      have h : W≤planWindow j :=
        (hM.trans (Nat.cast_le.mpr hj)).trans (le_add_of_nonneg_right zero_le_one)
      exact shorterWindow_tv (H j) (idealFilm k c hc) (T j).color d _ W h _ (tv j d)

end SameWitnessLimit
end U12FiniteWitness
