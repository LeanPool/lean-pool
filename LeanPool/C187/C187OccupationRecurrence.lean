/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187BrownianFiniteMarkov
public import LeanPool.C187.C187OccupationSimplex
public import LeanPool.C187.C187OrderedSimplexShift
public import LeanPool.C187.C187Khasminskii

/-!
# Native configuration occupation moments

The expected path product is evaluated by the native configuration
transition at the first time and the same process restarted at its
realized endpoint. Time-simplex slicing and translation then produce
the ordered occupation recurrence.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal BigOperators

namespace C187.PassB

/-- Expected product of the potential sampled at the supplied times. -/
noncomputable def expectedConfigProduct {L n : ℕ} (V : KatoConfiguration L → ℝ≥0∞)
    (a : KatoConfiguration L) (t : Fin n → ℝ) : ℝ≥0∞ :=
  ∫⁻ ω, ∏ j, V (configBrownian a (t j).toNNReal ω) ∂configBrownianMeasure L

private theorem configBrownian_start_add {L : ℕ} (a : KatoConfiguration L)
    (t : ℝ≥0) (ω : BrownianConfigurationPaths L) :
    a + configBrownian 0 t ω = configBrownian a t ω := by
  funext i
  apply Prod.ext <;> simp [configBrownian]

private theorem measurable_expectedConfigProduct {L n : ℕ} (V : KatoConfiguration L → ℝ≥0∞)
    (hV : Measurable V) :
    Measurable (fun z : KatoConfiguration L × (Fin n → ℝ) =>
      expectedConfigProduct V z.1 z.2) := by
  let E := (KatoConfiguration L × (Fin n → ℝ)) × BrownianConfigurationPaths L
  let mass (p : E) := ∏ j, V (configBrownian p.1.1 (p.1.2 j).toNNReal p.2)
  have hm : Measurable mass := by
    apply Finset.measurable_prod
    intro j _
    let pull (p : E) : ℝ≥0 × BrownianConfigurationPaths L := ((p.1.2 j).toNNReal, p.2)
    have hp : Measurable pull :=
      ((measurable_pi_apply j).comp measurable_fst.snd).real_toNNReal.prodMk measurable_snd
    have hb : Measurable (Function.uncurry (configBrownian (0 : KatoConfiguration L)) ∘ pull) :=
      (measurable_configBrownian 0).comp hp
    have hc : Measurable (fun p : E => p.1.1 + configBrownian 0 (p.1.2 j).toNNReal p.2) :=
      measurable_fst.fst.add hb
    have hd : Measurable (fun p : E => configBrownian p.1.1 (p.1.2 j).toNNReal p.2) := by
      simpa only [configBrownian_start_add] using hc
    exact hV.comp hd
  exact hm.lintegral_prod_right' (ν := configBrownianMeasure L)

private theorem measurable_expectedConfigProduct_fixed {L n : ℕ}
    (V : KatoConfiguration L → ℝ≥0∞) (hV : Measurable V) (a : KatoConfiguration L) :
    Measurable (expectedConfigProduct (n := n) V a) := by
  let embed (time : Fin n → ℝ) : KatoConfiguration L × (Fin n → ℝ) := (a, time)
  have he : Measurable embed := measurable_const.prodMk measurable_id
  have h := (measurable_expectedConfigProduct (n := n) V hV).comp he
  exact h

private def nativeClock {n : ℕ} (t : Fin n → ℝ) : Fin (n + 1) → ℝ≥0 :=
  Fin.cons 0 (fun j => (t j).toNNReal)

private theorem nativeClock_mono {n : ℕ} {t : Fin n → ℝ} (ht : Monotone t) :
    Monotone (nativeClock t) := by
  apply monotone_iff_forall_lt.2
  exact (Fin.liftFun_cons (fun x y : ℝ≥0 => x ≤ y)
    (f := fun j => (t j).toNNReal) (a := 0)).2
    ⟨fun _ => zero_le, fun _ _ hij => Real.toNNReal_mono (ht hij.le)⟩

private theorem expectedConfigProduct_eq_prefix {L n : ℕ} (V : KatoConfiguration L → ℝ≥0∞)
    (hV : Measurable V) (a : KatoConfiguration L) (t : Fin n → ℝ) (ht : Monotone t) :
    expectedConfigProduct V a t =
      ∫⁻ x, ∏ j, V (x j) ∂brownianPrefixPositionLaw a (brownianClockGap (nativeClock t)) := by
  have hprod : Measurable (fun x : Fin n → KatoConfiguration L => ∏ j, V (x j)) :=
    Finset.measurable_prod _ (fun j _ => hV.comp (measurable_pi_apply j))
  exact ((brownianClockPositions_hasLaw a (nativeClock t) (nativeClock_mono ht)
    rfl).lintegral_comp hprod.aemeasurable)

private theorem shiftedTimes_mono {n : ℕ} (s : ℝ) (u : Fin n → ℝ)
    (hu : Monotone u) (hu0 : ∀ j, 0 ≤ u j) :
    Monotone (Fin.cons s (fun j => s + u j) : Fin (n + 1) → ℝ) := by
  apply monotone_iff_forall_lt.2
  exact (Fin.liftFun_cons (fun x y : ℝ => x ≤ y)
    (f := fun j => s + u j) (a := s)).2
    ⟨fun j => le_add_of_nonneg_right (hu0 j), fun _ _ hij => add_le_add le_rfl (hu hij.le)⟩

private theorem shiftedClock_apply_succ {n : ℕ} (s : ℝ) (hs : 0 ≤ s) (u : Fin n → ℝ)
    (hu0 : ∀ j, 0 ≤ u j) (i : Fin (n + 1)) :
    nativeClock (Fin.cons s (fun j => s + u j)) i.succ = s.toNNReal + nativeClock u i := by
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [nativeClock]
  · simpa only [nativeClock, Fin.cons_succ] using Real.toNNReal_add hs (hu0 j)

private theorem shiftedClock_head_gap {n : ℕ} (s : ℝ) (u : Fin n → ℝ) :
    brownianClockGap (nativeClock (Fin.cons s (fun j => s + u j))) 0 = s.toNNReal := by
  apply Subtype.ext
  simp [brownianClockGap, nativeClock]

private theorem shiftedClock_tail_gap {n : ℕ} (s : ℝ) (hs : 0 ≤ s) (u : Fin n → ℝ)
    (hu0 : ∀ j, 0 ≤ u j) :
    Fin.tail (brownianClockGap (nativeClock (Fin.cons s (fun j => s + u j)))) =
      brownianClockGap (nativeClock u) := by
  let c := nativeClock (Fin.cons s (fun j => s + u j))
  funext j
  change nndist (c (j.succ.succ) : ℝ) (c (j.succ.castSucc) : ℝ) =
    nndist (nativeClock u j.succ : ℝ) (nativeClock u j.castSucc : ℝ)
  rw [← Fin.succ_castSucc]
  have hl : c (j.succ.succ) = s.toNNReal + nativeClock u j.succ :=
    shiftedClock_apply_succ s hs u hu0 j.succ
  have hr : c (j.castSucc.succ) = s.toNNReal + nativeClock u j.castSucc :=
    shiftedClock_apply_succ s hs u hu0 j.castSucc
  rw [hl, hr]
  apply Subtype.ext
  change dist (↑(s.toNNReal + nativeClock u j.succ) : ℝ)
      (↑(s.toNNReal + nativeClock u j.castSucc) : ℝ) =
    dist (nativeClock u j.succ : ℝ) (nativeClock u j.castSucc : ℝ)
  simp only [NNReal.coe_add, Real.dist_eq]
  congr 1
  ring

/-- The finite expected product at a first absolute time and shifted tail
is the native first-step transition of the elapsed-time expected product. -/
theorem expectedConfigProduct_first_time {L n : ℕ} (V : KatoConfiguration L → ℝ≥0∞)
    (hV : Measurable V) (a : KatoConfiguration L) (s : ℝ) (hs : 0 ≤ s)
    (u : Fin n → ℝ) (hu : Monotone u) (hu0 : ∀ j, 0 ≤ u j) :
    expectedConfigProduct V a (Fin.cons s (fun j => s + u j)) =
      ∫⁻ y, V y * expectedConfigProduct V y u ∂configFreeLaw a s.toNNReal := by
  let time : Fin (n + 1) → ℝ := Fin.cons s (fun j => s + u j)
  let duration := brownianClockGap (nativeClock time)
  have hhead : duration 0 = s.toNNReal := shiftedClock_head_gap s u
  have htail : Fin.tail duration = brownianClockGap (nativeClock u) :=
    shiftedClock_tail_gap s hs u hu0
  calc
    _ = ∫⁻ x, ∏ j, V (x j) ∂brownianPrefixPositionLaw a duration :=
      expectedConfigProduct_eq_prefix V hV a time (shiftedTimes_mono s u hu hu0)
    _ = ∫⁻ y, V y * (∫⁻ z, ∏ j, V (z j) ∂brownianPrefixPositionLaw y (Fin.tail duration))
        ∂configFreeLaw a (duration 0) :=
      lintegral_brownianPrefixOccupationProduct_succ a duration V hV
    _ = _ := by
      rw [hhead, htail]
      apply lintegral_congr
      intro y
      rw [expectedConfigProduct_eq_prefix V hV y u hu]

/-- Expected potential products integrated over the strict time simplex. -/
noncomputable def simplexConfigOccupation {L : ℕ} (V : KatoConfiguration L → ℝ≥0∞)
    (n : ℕ) (T : ℝ) (a : KatoConfiguration L) : ℝ≥0∞ :=
  ∫⁻ u in strictTimeSimplex n, expectedConfigProduct V a u
    ∂Measure.pi (fun _ : Fin n => volume.restrict (Icc 0 T))

/-- The ordered simplex expectation is the native elapsed-time occupation recursion. -/
theorem simplexConfigOccupation_eq_ordered {L : ℕ} (V : KatoConfiguration L → ℝ≥0∞)
    (hV : Measurable V) (n : ℕ) (T : ℝ) (a : KatoConfiguration L) :
    simplexConfigOccupation V n T a =
      C187.orderedOccupationMoment (fun s x => configFreeLaw x s.toNNReal) V n T a := by
  induction n generalizing T a with
  | zero =>
    have hS : strictTimeSimplex 0 = (univ : Set (Fin 0 → ℝ)) := by
      apply eq_univ_of_forall
      intro u
      change StrictMono u
      intro i
      exact i.elim0
    have hp (u : Fin 0 → ℝ) : expectedConfigProduct V a u = 1 := by
      unfold expectedConfigProduct
      simp
    unfold simplexConfigOccupation
    simp only [hS, Measure.restrict_univ, hp, lintegral_const,
      Measure.pi_empty_univ, mul_one, C187.orderedOccupationMoment]
  | succ n ih =>
    have hF : Measurable (expectedConfigProduct (n := n + 1) V a) :=
      measurable_expectedConfigProduct_fixed V hV a
    unfold simplexConfigOccupation
    rw [lintegral_strictTimeSimplex_slice_shift T _ hF, C187.orderedOccupationMoment]
    refine setLIntegral_congr_fun measurableSet_Icc fun s hs => ?_
    let ν : Measure (Fin n → ℝ) :=
      (Measure.pi (fun _ : Fin n => volume.restrict (Icc 0 (T - s)))).restrict
        (strictTimeSimplex n)
    let μ : Measure (KatoConfiguration L) := configFreeLaw a s.toNNReal
    have ha (j : Fin n) : ∀ᵐ u : Fin n → ℝ ∂ν, 0 ≤ u j := by
      apply ae_restrict_of_ae
      apply (Measure.quasiMeasurePreserving_eval
        (fun _ : Fin n => volume.restrict (Icc 0 (T - s))) j).ae
      exact (ae_restrict_mem measurableSet_Icc).mono fun _ h => h.1
    have hsort : ∀ᵐ u ∂ν, StrictMono u :=
      ae_restrict_mem (measurableSet_strictTimeSimplex n)
    let D := (Fin n → ℝ) × KatoConfiguration L
    let swap (p : D) : KatoConfiguration L × (Fin n → ℝ) := (p.2, p.1)
    have hswap : Measurable swap := measurable_swap
    have hm := (measurable_expectedConfigProduct (n := n) V hV).comp hswap
    have hv : Measurable (fun p : D => V p.2) := hV.comp measurable_snd
    have ht : Measurable (fun p : D => expectedConfigProduct V p.2 p.1) := hm
    have hprod : Measurable (fun p : D => V p.2 * expectedConfigProduct V p.2 p.1) := hv.mul ht
    calc
      _ = ∫⁻ u, ∫⁻ y, V y * expectedConfigProduct V y u ∂μ ∂ν := by
        apply lintegral_congr_ae
        filter_upwards [ae_all_iff.2 ha, hsort] with u hu hmono
        exact expectedConfigProduct_first_time V hV a s hs.1 u hmono.monotone hu
      _ = ∫⁻ y, ∫⁻ u, V y * expectedConfigProduct V y u ∂ν ∂μ :=
        lintegral_lintegral_swap hprod.aemeasurable
      _ = _ := by
        apply lintegral_congr
        intro y
        have hy : Measurable (expectedConfigProduct (n := n) V y) :=
          measurable_expectedConfigProduct_fixed V hV y
        rw [lintegral_const_mul _ hy]
        exact congrArg (fun q => V y * q) (ih (T - s) y)

/-- Exact normalized moments of the actual nonnegative path occupation. -/
theorem lintegral_configBrownianOccupation_normalized {L : ℕ} (V : KatoConfiguration L → ℝ≥0∞)
    (hV : Measurable V) (n : ℕ) (T : ℝ) (a : KatoConfiguration L) :
    (∫⁻ ω, (∫⁻ s in Icc 0 T, V (configBrownian a s.toNNReal ω)) ^ n /
      (n.factorial : ℝ≥0∞) ∂configBrownianMeasure L) =
      C187.orderedOccupationMoment (fun s x => configFreeLaw x s.toNNReal) V n T a := by
  have h0 : (n.factorial : ℝ≥0∞) ≠ 0 := by positivity
  have htop := ENNReal.natCast_ne_top n.factorial
  simp_rw [div_eq_mul_inv]
  rw [lintegral_mul_const' _ _ (ENNReal.inv_ne_top.2 h0),
    lintegral_configBrownianOccupation_pow_eq_factorial_simplex a T n V hV]
  change ((n.factorial : ℝ≥0∞) * simplexConfigOccupation V n T a) *
    (n.factorial : ℝ≥0∞)⁻¹ = _
  rw [simplexConfigOccupation_eq_ordered V hV n T a, mul_comm (n.factorial : ℝ≥0∞),
    ENNReal.mul_inv_cancel_right h0 htop]


/-- Expected product of the sampled potential and a separate observable at time `T`. -/
noncomputable def expectedConfigTerminalProduct {L n : ℕ}
    (V F : KatoConfiguration L → ℝ≥0∞) (a : KatoConfiguration L) (T : ℝ)
    (u : Fin n → ℝ) : ℝ≥0∞ :=
  ∫⁻ ω, (∏ j, V (configBrownian a (u j).toNNReal ω)) *
    F (configBrownian a T.toNNReal ω) ∂configBrownianMeasure L

attribute [local irreducible] configBrownian

private theorem measurable_native_position (L : ℕ) :
    Measurable (fun p : (KatoConfiguration L × ℝ) × BrownianConfigurationPaths L =>
      configBrownian p.1.1 p.1.2.toNNReal p.2) := by
  let pull (p : (KatoConfiguration L × ℝ) × BrownianConfigurationPaths L) :
      ℝ≥0 × BrownianConfigurationPaths L := (p.1.2.toNNReal, p.2)
  have hp : Measurable pull := measurable_fst.snd.real_toNNReal.prodMk measurable_snd
  let E := (KatoConfiguration L × ℝ) × BrownianConfigurationPaths L
  let centered : E → KatoConfiguration L :=
    Function.uncurry (configBrownian (0 : KatoConfiguration L)) ∘ pull
  have hb : Measurable centered := (measurable_configBrownian (0 : KatoConfiguration L)).comp hp
  have hc : Measurable (fun p : E => p.1.1 + centered p) := measurable_fst.fst.add hb
  have he : (fun p : E => p.1.1 + centered p) =
      fun p : E => configBrownian p.1.1 p.1.2.toNNReal p.2 := by
    funext p
    exact configBrownian_start_add p.1.1 p.1.2.toNNReal p.2
  rw [← he]
  exact hc

private theorem measurable_expectedConfigTerminalProduct {L n : ℕ}
    (V F : KatoConfiguration L → ℝ≥0∞) (hV : Measurable V) (hF : Measurable F)
    (T : ℝ) :
    Measurable (fun z : KatoConfiguration L × (Fin n → ℝ) =>
      expectedConfigTerminalProduct (L := L) (n := n) V F z.1 T z.2) := by
  let E := (KatoConfiguration L × (Fin n → ℝ)) × BrownianConfigurationPaths L
  have hpos (j : Fin n) : Measurable (fun p : E =>
      configBrownian p.1.1 (p.1.2 j).toNNReal p.2) := by
    let pull (p : E) : (KatoConfiguration L × ℝ) × BrownianConfigurationPaths L :=
      ((p.1.1, p.1.2 j), p.2)
    have hp : Measurable pull :=
      (measurable_fst.fst.prodMk ((measurable_pi_apply j).comp measurable_fst.snd)).prodMk
        measurable_snd
    exact (measurable_native_position L).comp hp
  have hterminal : Measurable (fun p : E => configBrownian p.1.1 T.toNNReal p.2) := by
    let pull (p : E) : (KatoConfiguration L × ℝ) × BrownianConfigurationPaths L :=
      ((p.1.1, T), p.2)
    have hp : Measurable pull :=
      (measurable_fst.fst.prodMk measurable_const).prodMk measurable_snd
    exact (measurable_native_position L).comp hp
  have hprod : Measurable (fun p : E =>
      ∏ j, V (configBrownian p.1.1 (p.1.2 j).toNNReal p.2)) :=
    Finset.measurable_prod _ (fun j _ => hV.comp (hpos j))
  exact (hprod.mul (hF.comp hterminal)).lintegral_prod_right'

attribute [local irreducible] expectedConfigTerminalProduct in
private theorem measurable_expectedConfigTerminalProduct_fixed {L n : ℕ}
    (V F : KatoConfiguration L → ℝ≥0∞) (hV : Measurable V) (hF : Measurable F)
    (a : KatoConfiguration L) (T : ℝ) :
    Measurable (fun u : Fin n → ℝ => expectedConfigTerminalProduct (L := L) (n := n) V F a T
        u) := by
  let embed (u : Fin n → ℝ) : KatoConfiguration L × (Fin n → ℝ) := (a, u)
  have he : Measurable embed := measurable_const.prodMk measurable_id
  let observe (z : KatoConfiguration L × (Fin n → ℝ)) :=
    expectedConfigTerminalProduct (L := L) (n := n) V F z.1 T z.2
  have ho : Measurable observe :=
    measurable_expectedConfigTerminalProduct (n := n) V F hV hF T
  change Measurable (observe ∘ embed)
  exact ho.comp he

private noncomputable def terminalPositionProduct {L n : ℕ}
    (V F : KatoConfiguration L → ℝ≥0∞) (x : Fin (n + 1) → KatoConfiguration L) : ℝ≥0∞ :=
  (∏ j : Fin n, V (x j.castSucc)) * F (x (Fin.last n))

private theorem measurable_terminalPositionProduct {L n : ℕ}
    (V F : KatoConfiguration L → ℝ≥0∞) (hV : Measurable V) (hF : Measurable F) :
    Measurable (terminalPositionProduct (n := n) V F) :=
  (Finset.measurable_prod _ (fun (j : Fin n) _ =>
    hV.comp (measurable_pi_apply j.castSucc))).mul
      (hF.comp (measurable_pi_apply (Fin.last n)))

private theorem monotone_terminalTimes {n : ℕ} (u : Fin n → ℝ) (T : ℝ)
    (hu : Monotone u) (huT : ∀ j, u j ≤ T) : Monotone (Fin.snoc u T) := by
  intro i j
  refine Fin.lastCases ?_ (fun i => ?_) i <;>
    refine Fin.lastCases ?_ (fun j => ?_) j
  · exact fun _ => le_rfl
  · exact fun h => ((Fin.castSucc_lt_last j).not_ge h).elim
  · intro _
    simpa only [Fin.snoc_castSucc, Fin.snoc_last] using huT i
  · intro hij
    simpa only [Fin.snoc_castSucc] using hu (Fin.castSucc_le_castSucc_iff.1 hij)

private theorem expectedConfigTerminalProduct_eq_prefix {L n : ℕ}
    (V F : KatoConfiguration L → ℝ≥0∞) (hV : Measurable V) (hF : Measurable F)
    (a : KatoConfiguration L) (T : ℝ) (u : Fin n → ℝ)
    (hu : Monotone (Fin.snoc u T)) :
    expectedConfigTerminalProduct V F a T u =
      ∫⁻ x, terminalPositionProduct V F x
        ∂brownianPrefixPositionLaw a (brownianClockGap (nativeClock (Fin.snoc u T))) := by
  let clock := nativeClock (Fin.snoc u T)
  have h := (brownianClockPositions_hasLaw a clock (nativeClock_mono hu) rfl).lintegral_comp
    (measurable_terminalPositionProduct (n := n) V F hV hF).aemeasurable
  simpa only [clock, nativeClock, terminalPositionProduct, Fin.cons_succ, Fin.snoc_castSucc,
    Fin.snoc_last, expectedConfigTerminalProduct] using h

/-- Splitting the first potential sample retains the endpoint observable on
the physical Brownian path restarted at the first realized position. -/
theorem expectedConfigTerminalProduct_first_time {L n : ℕ}
    (V F : KatoConfiguration L → ℝ≥0∞) (hV : Measurable V) (hF : Measurable F)
    (a : KatoConfiguration L) (T s : ℝ) (hs : 0 ≤ s) (hsT : s ≤ T)
    (u : Fin n → ℝ) (hu : Monotone u) (hu0 : ∀ j, 0 ≤ u j)
    (huT : ∀ j, u j ≤ T - s) :
    expectedConfigTerminalProduct V F a T (Fin.cons s (fun j => s + u j)) =
      ∫⁻ y, V y * expectedConfigTerminalProduct V F y (T - s) u
        ∂configFreeLaw a s.toNNReal := by
  let elapsed : Fin (n + 1) → ℝ := Fin.snoc u (T - s)
  let times : Fin (n + 2) → ℝ := Fin.cons s (fun j => s + elapsed j)
  let duration := brownianClockGap (nativeClock times)
  have hmono : Monotone elapsed := monotone_terminalTimes u (T - s) hu huT
  have hnonneg (j : Fin (n + 1)) : 0 ≤ elapsed j := by
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simpa only [elapsed, Fin.snoc_last] using sub_nonneg.mpr hsT
    · simpa only [elapsed, Fin.snoc_castSucc] using hu0 i
  have htimes : times = Fin.snoc (Fin.cons s (fun j => s + u j)) T := by
    change Fin.cons (α := fun _ : Fin (n + 2) => ℝ) s (fun j => s + elapsed j) = _
    rw [← Fin.cons_snoc_eq_snoc_cons]
    apply congrArg (fun v : Fin (n + 1) → ℝ =>
      Fin.cons (α := fun _ : Fin (n + 2) => ℝ) s v)
    funext j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simp only [elapsed, Fin.snoc_last]
      ring
    · simp only [elapsed, Fin.snoc_castSucc]
  have hhead : duration 0 = s.toNNReal := shiftedClock_head_gap s elapsed
  have htail : Fin.tail duration = brownianClockGap (nativeClock elapsed) :=
    shiftedClock_tail_gap s hs elapsed hnonneg
  calc
    _ = ∫⁻ x, terminalPositionProduct V F x ∂brownianPrefixPositionLaw a duration := by
      have h := shiftedTimes_mono s elapsed hmono hnonneg
      change Monotone times at h
      rw [htimes] at h
      simpa only [duration, htimes] using
        expectedConfigTerminalProduct_eq_prefix V F hV hF a T
          (Fin.cons s (fun j => s + u j)) h
    _ = ∫⁻ y, ∫⁻ z, terminalPositionProduct V F (Fin.cons y z)
        ∂brownianPrefixPositionLaw y (Fin.tail duration) ∂configFreeLaw a (duration 0) :=
      lintegral_brownianPrefixPositionLaw_succ a duration _
        (measurable_terminalPositionProduct V F hV hF)
    _ = _ := by
      rw [hhead, htail]
      apply lintegral_congr
      intro y
      rw [expectedConfigTerminalProduct_eq_prefix V F hV hF y (T - s) u hmono,
        ← lintegral_const_mul _ (measurable_terminalPositionProduct V F hV hF)]
      apply lintegral_congr
      intro z
      simp only [terminalPositionProduct, Fin.prod_univ_succ, Fin.castSucc_zero, Fin.cons_zero,
        Fin.castSucc_succ, Fin.cons_succ, ← Fin.succ_last, mul_assoc]

/-- The configuration Dyson coefficients using the native heat law and free
terminal propagation at order zero. -/
noncomputable def configDysonMoment {L : ℕ} (V F : KatoConfiguration L → ℝ≥0∞) :
    ℕ → ℝ → KatoConfiguration L → ℝ≥0∞
  | 0, T, a => ∫⁻ y, F y ∂configFreeLaw a T.toNNReal
  | n + 1, T, a => ∫⁻ s in Icc 0 T,
      ∫⁻ y, V y * configDysonMoment V F n (T - s) y ∂configFreeLaw a s.toNNReal

/-- Integrate the weighted finite observations on the physical time simplex. -/
noncomputable def simplexConfigTerminalOccupation {L : ℕ}
    (V F : KatoConfiguration L → ℝ≥0∞) (n : ℕ) (T : ℝ)
    (a : KatoConfiguration L) : ℝ≥0∞ :=
  ∫⁻ u in strictTimeSimplex n, expectedConfigTerminalProduct V F a T u
    ∂Measure.pi (fun _ : Fin n => volume.restrict (Icc 0 T))

attribute [local irreducible] expectedConfigTerminalProduct in
/-- The weighted simplex of the actual Brownian path equals the successive
configuration free transitions with the same terminal observable. -/
theorem simplexConfigTerminalOccupation_eq_dyson {L : ℕ}
    (V F : KatoConfiguration L → ℝ≥0∞) (hV : Measurable V) (hF : Measurable F)
    (n : ℕ) (T : ℝ) (a : KatoConfiguration L) :
    simplexConfigTerminalOccupation V F n T a = configDysonMoment V F n T a := by
  induction n generalizing T a with
  | zero =>
    have hS : strictTimeSimplex 0 = (univ : Set (Fin 0 → ℝ)) := by
      apply eq_univ_of_forall
      intro u
      change StrictMono u
      intro i
      exact i.elim0
    have hp (u : Fin 0 → ℝ) : expectedConfigTerminalProduct V F a T u =
        ∫⁻ y, F y ∂configFreeLaw a T.toNNReal := by
      simpa [expectedConfigTerminalProduct] using
        (configBrownian_hasLaw a T.toNNReal).lintegral_comp hF.aemeasurable
    unfold simplexConfigTerminalOccupation
    simp only [hS, Measure.restrict_univ, hp, lintegral_const,
      Measure.pi_empty_univ, mul_one, configDysonMoment]
  | succ n ih =>
    have hm := measurable_expectedConfigTerminalProduct_fixed (n := n + 1) V F hV hF a T
    unfold simplexConfigTerminalOccupation
    rw [lintegral_strictTimeSimplex_slice_shift T _ hm, configDysonMoment]
    refine setLIntegral_congr_fun measurableSet_Icc fun s hs => ?_
    let ν : Measure (Fin n → ℝ) :=
      (Measure.pi (fun _ : Fin n => volume.restrict (Icc 0 (T - s)))).restrict
        (strictTimeSimplex n)
    let μ : Measure (KatoConfiguration L) := configFreeLaw a s.toNNReal
    have ha (j : Fin n) : ∀ᵐ u : Fin n → ℝ ∂ν, u j ∈ Icc 0 (T - s) := by
      apply ae_restrict_of_ae
      apply (Measure.quasiMeasurePreserving_eval
        (fun _ : Fin n => volume.restrict (Icc 0 (T - s))) j).ae
      exact ae_restrict_mem measurableSet_Icc
    have hsort : ∀ᵐ u ∂ν, StrictMono u :=
      ae_restrict_mem (measurableSet_strictTimeSimplex n)
    have hprod : Measurable (fun p : (Fin n → ℝ) × KatoConfiguration L =>
        V p.2 * expectedConfigTerminalProduct V F p.2 (T - s) p.1) :=
      (hV.comp measurable_snd).mul
        ((measurable_expectedConfigTerminalProduct (L := L) (n := n) V F hV hF
          (T - s)).comp measurable_swap)
    calc
      _ = ∫⁻ u, ∫⁻ y, V y * expectedConfigTerminalProduct V F y (T - s) u ∂μ ∂ν := by
        apply lintegral_congr_ae
        filter_upwards [ae_all_iff.2 ha, hsort] with u hu hmono
        exact expectedConfigTerminalProduct_first_time V F hV hF a T s hs.1 hs.2 u
          hmono.monotone (fun j => (hu j).1) (fun j => (hu j).2)
      _ = ∫⁻ y, ∫⁻ u, V y * expectedConfigTerminalProduct V F y (T - s) u ∂ν ∂μ :=
        lintegral_lintegral_swap hprod.aemeasurable
      _ = _ := by
        apply lintegral_congr
        intro y
        rw [lintegral_const_mul _
          (measurable_expectedConfigTerminalProduct_fixed V F hV hF y (T - s))]
        exact congrArg (fun q => V y * q) (ih (T - s) y)

/-- The normalized power of the physical occupation with its terminal factor
is exactly the corresponding native Dyson coefficient. -/
theorem lintegral_configBrownianOccupation_terminal_normalized {L : ℕ}
    (V F : KatoConfiguration L → ℝ≥0∞) (hV : Measurable V) (hF : Measurable F)
    (n : ℕ) (T : ℝ) (a : KatoConfiguration L) :
    (∫⁻ ω, ((∫⁻ s in Icc 0 T, V (configBrownian a s.toNNReal ω)) ^ n *
        F (configBrownian a T.toNNReal ω)) / (n.factorial : ℝ≥0∞)
          ∂configBrownianMeasure L) =
      configDysonMoment V F n T a := by
  have h0 : (n.factorial : ℝ≥0∞) ≠ 0 := by positivity
  have htop := ENNReal.natCast_ne_top n.factorial
  simp_rw [div_eq_mul_inv]
  have hfactorial := lintegral_configBrownianOccupation_terminal_pow_eq_factorial_simplex
    a T n V F hV hF
  simp only [configBrownianWeightAt] at hfactorial
  rw [lintegral_mul_const' _ _ (ENNReal.inv_ne_top.2 h0), hfactorial]
  change ((n.factorial : ℝ≥0∞) * simplexConfigTerminalOccupation V F n T a) *
    (n.factorial : ℝ≥0∞)⁻¹ = _
  rw [simplexConfigTerminalOccupation_eq_dyson V F hV hF n T a,
    mul_comm (n.factorial : ℝ≥0∞), ENNReal.mul_inv_cancel_right h0 htop]


end C187.PassB
