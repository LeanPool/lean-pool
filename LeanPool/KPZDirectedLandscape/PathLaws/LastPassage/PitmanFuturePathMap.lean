/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Tactic

/-! # Pitman future path map -/

@[expose] public section

open Set Filter
open scoped Topology

namespace PathLaws.DL

/-- The admissible continuous paths for the scalar path map in Biane–Bougerol–O’Connell
(5.5), §5.4: paths tending to positive infinity at positive infinity. -/
def FutureAdmissible (f : C(ℝ, ℝ)) : Prop :=
  Tendsto f atTop atTop

/-- The future minimum in the scalar path map of Biane–Bougerol–O’Connell (5.5), §5.4. -/
noncomputable def futureMin (f : {f : C(ℝ, ℝ) // FutureAdmissible f}) (t : ℝ) : ℝ :=
  sInf (f.val '' Ici t)

private theorem compact_minimizer_global (f : {f : C(ℝ, ℝ) // FutureAdmissible f})
    (a b t : ℝ) (hta : t ≤ a) (hab : a ≤ b)
    (htail : ∀ x ≥ b, f.val a ≤ f.val x) :
    ∃ s ∈ Icc t b, (∀ x ∈ Icc t b, f.val s ≤ f.val x) ∧
      ∀ x ∈ Ici t, f.val s ≤ f.val x := by
  -- Compactness supplies a minimizer on the finite window.
  obtain ⟨s, hs, hmin⟩ := (isCompact_Icc : IsCompact (Icc t b)).exists_isMinOn
    ⟨t, ⟨le_rfl, le_trans hta hab⟩⟩ f.val.continuous.continuousOn
  refine ⟨s, hs, hmin, ?_⟩
  intro x hx
  by_cases hxb : x ≤ b
  · exact hmin ⟨hx, hxb⟩
  · -- The minimum is at most the fixed evaluation at a, which bounds the tail.
    exact le_trans (hmin ⟨hta, hab⟩) (htail x (le_of_lt (lt_of_not_ge hxb)))

/-- For the scalar path map of Biane–Bougerol–O’Connell (5.5), §5.4, a future minimum
is attained in a finite interval, by compactness and the coercive tail. -/
theorem futureMin_eq_compact (f : {f : C(ℝ, ℝ) // FutureAdmissible f}) (a : ℝ) :
    ∃ b > a, ∀ t ∈ Icc (a - 1) a,
      futureMin f t = sInf (f.val '' Icc t b) := by
  -- Choose one cutoff that works for the entire neighborhood of `a`.
  have ht : ∀ᶠ x in atTop, f.val x ≥ f.val a :=
    f.property.eventually (eventually_ge_atTop (f.val a))
  obtain ⟨c, hc⟩ := eventually_atTop.1 ht
  let b := max c (a + 1)
  have hab : a < b := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  refine ⟨b, hab, ?_⟩
  intro t ht
  -- The same compact minimizer controls the entire future ray.
  obtain ⟨s, hs, hmin, hglobal⟩ := compact_minimizer_global f a b t ht.2
    (le_of_lt hab) (fun x hx => hc x (le_trans (le_max_left _ _) hx))
  have hbounded : BddBelow (f.val '' Ici t) :=
    ⟨f.val s, by rintro _ ⟨x, hx, rfl⟩; exact hglobal x hx⟩
  -- Both infima equal the same attained value.
  have hfuture : futureMin f t = f.val s := by
    apply le_antisymm
    · exact csInf_le hbounded ⟨s, hs.1, rfl⟩
    · exact le_csInf ⟨_, ⟨s, hs.1, rfl⟩⟩ (by rintro _ ⟨x, hx, rfl⟩; exact hglobal x hx)
  have hwindow : sInf (f.val '' Icc t b) = f.val s := by
    apply le_antisymm
    · exact csInf_le (isCompact_Icc.bddBelow_image f.val.continuous.continuousOn)
        ⟨s, hs, rfl⟩
    · exact le_csInf ⟨_, ⟨s, hs, rfl⟩⟩ (by rintro _ ⟨x, hx, rfl⟩; exact hmin _ hx)
  exact hfuture.trans hwindow.symm

/-- For the scalar path map of Biane–Bougerol–O’Connell (5.5), §5.4, the future
minimum is continuous in time, using `futureMin_eq_compact`. -/
theorem continuous_futureMin (f : {f : C(ℝ, ℝ) // FutureAdmissible f}) :
    Continuous (futureMin f) := by
  -- Fix a compact window valid on a neighborhood of the time.
  apply continuous_iff_continuousAt.mpr
  intro x
  obtain ⟨b, hb, hwindow⟩ := futureMin_eq_compact f (x + 1 / 2)
  let g : ℝ → ℝ := fun t => sInf ((fun r : ℝ => f.val (t + (b - t) * r)) '' Icc 0 1)
  have hg : Continuous g := by
    apply IsCompact.continuous_sInf isCompact_Icc
    exact f.val.continuous.comp (continuous_fst.add
      ((continuous_const.sub continuous_fst).mul continuous_snd))
  have heq : futureMin f =ᶠ[𝓝 x] g := by
    filter_upwards [Ioo_mem_nhds (show x + 1 / 2 - 1 < x by linarith)
      (show x < x + 1 / 2 by linarith)] with t ht
    rw [hwindow t ⟨le_of_lt ht.1, le_of_lt ht.2⟩]
    have htb : t < b := lt_trans ht.2 hb
    have himage : (fun r : ℝ => t + (b - t) * r) '' Icc 0 1 = Icc t b := by
      ext y
      constructor
      · rintro ⟨r, hr, rfl⟩
        constructor <;> nlinarith [mul_nonneg (sub_nonneg.mpr (le_of_lt htb)) hr.1,
          mul_nonneg (sub_nonneg.mpr (le_of_lt htb)) (sub_nonneg.mpr hr.2)]
      · intro hy
        refine ⟨(y - t) / (b - t), ⟨?_, ?_⟩, ?_⟩
        · exact div_nonneg (sub_nonneg.mpr hy.1) (sub_nonneg.mpr (le_of_lt htb))
        · exact (div_le_one (sub_pos.mpr htb)).2 (sub_le_sub_right hy.2 t)
        · field_simp [ne_of_gt (sub_pos.mpr htb)]; ring
    change sInf (f.val '' Icc t b) = sInf ((fun r : ℝ => f.val (t + (b - t) * r)) '' Icc 0 1)
    rw [← himage, image_image]
  -- Transfer continuity from the parametrized compact infimum.
  exact (continuousAt_congr heq).2 hg.continuousAt

/-- The centered scalar future-minimum transform from Biane–Bougerol–O’Connell (5.5), §5.4. -/
noncomputable def futurePitmanPath (f : {f : C(ℝ, ℝ) // FutureAdmissible f}) : C(ℝ, ℝ) :=
  ⟨fun t => 2 * futureMin f t - f.val t - 2 * futureMin f 0 + f.val 0,
    (((continuous_const.mul (continuous_futureMin f)).sub f.val.continuous).sub
      continuous_const).add continuous_const⟩

/-- The centered scalar transform of Biane–Bougerol–O’Connell (5.5), §5.4 starts at zero. -/
theorem futurePitmanPath_zero (f : {f : C(ℝ, ℝ) // FutureAdmissible f}) :
    futurePitmanPath f 0 = 0 := by
  -- The centering terms cancel at the origin.
  change 2 * futureMin f 0 - f.val 0 - 2 * futureMin f 0 + f.val 0 = 0
  ring

/-- For the scalar path-map task for Biane–Bougerol–O’Connell (5.5), §5.4, a lower
bound at rational times after a cutoff extends to all real times from that cutoff. -/
theorem lower_bound_of_rational_times (f : C(ℝ, ℝ)) (a c : ℝ)
    (h : ∀ q : ℚ, a < (q : ℝ) → c ≤ f q) :
    ∀ x ≥ a, c ≤ f x := by
  intro x hx
  -- Approximate each real time from above by rational times.
  obtain ⟨u, _, hu, hlim⟩ :=
    Rat.denseRange_cast.exists_seq_strictAnti_tendsto Rat.cast_strictMono.monotone x
  have hvalues : ∀ n, c ≤ f (u n) := fun n => h (u n) (lt_of_le_of_lt hx (hu n))
  -- Closedness of the lower bound passes the inequality to the limit.
  exact ge_of_tendsto' (f.continuous.continuousAt.tendsto.comp hlim) hvalues

/-- For the scalar path map of Biane–Bougerol–O’Connell (5.5), §5.4, the admissible
paths form a Borel set. -/
theorem measurableSet_futureAdmissible : MeasurableSet {f : C(ℝ, ℝ) | FutureAdmissible f} := by
  -- Replace real thresholds and cutoffs by natural ones, and use continuity
  -- to extend lower bounds from rational times to all real times.
  have hchar (f : C(ℝ, ℝ)) : FutureAdmissible f ↔
      ∀ n : ℕ, ∃ m : ℕ, ∀ q : ℚ, (m : ℝ) < q → (n : ℝ) ≤ f q := by
    constructor
    · intro hf n
      obtain ⟨a, ha⟩ := eventually_atTop.1 (hf.eventually (eventually_ge_atTop (n : ℝ)))
      obtain ⟨m, hm⟩ := exists_nat_ge a
      exact ⟨m, fun q hq => ha q (le_trans hm (le_of_lt hq))⟩
    · intro hf
      apply tendsto_atTop.2
      intro c
      obtain ⟨n, hn⟩ := exists_nat_ge c
      obtain ⟨m, hm⟩ := hf n
      filter_upwards [eventually_ge_atTop (m : ℝ)] with x hx
      exact le_trans hn (lower_bound_of_rational_times f m n hm x hx)
  have heq : {f : C(ℝ, ℝ) | FutureAdmissible f} =
      ⋂ n : ℕ, ⋃ m : ℕ, ⋂ q : ℚ, ⋂ (_ : (m : ℝ) < q),
        {f : C(ℝ, ℝ) | (n : ℝ) ≤ f q} := by
    ext f
    simp only [mem_ofPred_eq, mem_iInter, mem_iUnion, hchar]
  rw [heq]
  -- Each evaluation inequality is Borel, and all indices are countable.
  exact MeasurableSet.iInter fun n => MeasurableSet.iUnion fun m =>
    MeasurableSet.iInter fun q => MeasurableSet.iInter fun _ =>
      measurableSet_le measurable_const (ContinuousMap.measurable_eval (q : ℝ))

private theorem future_image_bddBelow (f : {f : C(ℝ, ℝ) // FutureAdmissible f})
    (t : ℝ) : BddBelow (f.val '' Ici t) := by
  -- Choose a tail cutoff relative to the fixed evaluation at t.
  obtain ⟨c, hc⟩ := eventually_atTop.1
    (f.property.eventually (eventually_ge_atTop (f.val t)))
  let b := max c t
  obtain ⟨s, _, _, hglobal⟩ := compact_minimizer_global f t b t le_rfl
    (le_max_right _ _) (fun x hx => hc x (le_trans (le_max_left _ _) hx))
  exact ⟨f.val s, by rintro _ ⟨x, hx, rfl⟩; exact hglobal x hx⟩

/-- For the scalar path map of Biane–Bougerol–O’Connell (5.5), §5.4, the future
minimum is the infimum over rational times strictly above the starting time. -/
theorem futureMin_eq_rational_sInf
    (f : {f : C(ℝ, ℝ) // FutureAdmissible f}) (t : ℝ) :
    futureMin f t = sInf ((fun q : {q : ℚ // t < (q : ℝ)} => f.val q.val) '' univ) := by
  let S := (fun q : {q : ℚ // t < (q : ℝ)} => f.val q.val) '' univ
  obtain ⟨q, hq⟩ := exists_rat_gt t
  have hne : S.Nonempty := ⟨f.val q, ⟨⟨q, hq⟩, mem_univ _, rfl⟩⟩
  have hsub : S ⊆ f.val '' Ici t := by
    rintro _ ⟨q, _, rfl⟩
    exact ⟨q.val, le_of_lt q.property, rfl⟩
  have hb := (future_image_bddBelow f t).mono hsub
  change sInf (f.val '' Ici t) = sInf S
  -- The future infimum is a lower bound for every rational evaluation.
  apply le_antisymm
  · apply le_csInf hne
    rintro _ ⟨q, _, rfl⟩
    exact csInf_le (future_image_bddBelow f t) ⟨q.val, le_of_lt q.property, rfl⟩
  · -- Continuity extends the rational lower bound to every future time.
    apply le_csInf (show (f.val '' Ici t).Nonempty from ⟨f.val t, ⟨t, le_rfl, rfl⟩⟩)
    rintro _ ⟨x, hx, rfl⟩
    apply lower_bound_of_rational_times f.val t (sInf S) ?_ x hx
    intro q hq
    exact csInf_le hb ⟨⟨q, hq⟩, mem_univ _, rfl⟩

/-- In the scalar path-map task for Biane–Bougerol–O’Connell (5.5), §5.4,
the future minimum at a fixed time is measurable on admissible paths. -/
theorem measurable_futureMin (t : ℝ) : Measurable (fun f : {f : C(ℝ, ℝ) // FutureAdmissible f} =>
    futureMin f t) := by
  -- The rational infimum is a countable infimum of measurable evaluations.
  have hm : Measurable (fun f : {f : C(ℝ, ℝ) // FutureAdmissible f} =>
      sInf ((fun q : {q : ℚ // t < (q : ℝ)} => f.val q.val) '' univ)) :=
    Measurable.sInf (Set.to_countable univ) (fun q _ =>
      (ContinuousMap.measurable_eval (q.val : ℝ)).comp measurable_subtype_coe)
  simpa only [← futureMin_eq_rational_sInf] using hm

/-- The centered scalar transform of Biane–Bougerol–O’Connell (5.5), §5.4 is
measurable on admissible paths. -/
theorem measurable_futurePitmanPath : Measurable futurePitmanPath := by
  -- Measurability of continuous-path valued maps reduces to evaluations.
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  change Measurable (fun f : {f : C(ℝ, ℝ) // FutureAdmissible f} =>
    2 * futureMin f t - f.val t - 2 * futureMin f 0 + f.val 0)
  exact (((measurable_const.mul (measurable_futureMin t)).sub
    ((ContinuousMap.measurable_eval t).comp measurable_subtype_coe)).sub
    (measurable_const.mul (measurable_futureMin 0))).add
      ((ContinuousMap.measurable_eval 0).comp measurable_subtype_coe)

end PathLaws.DL
