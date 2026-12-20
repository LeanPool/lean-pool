/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.TwoHarmonicPrice.NativeSignedEulerFullPathRate
public import LeanPool.TwoHarmonicPrice.NativeEulerPathLimitCore
public import Mathlib.Topology.UniformSpace.UniformApproximation

/-! # The original signed Euler interpolation has a same-driver limit -/
@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped MeasureTheory Topology

namespace C201.AppendixB.Path

private theorem uniformClock_mono (a b : ℝ) (ab : a ≤ b) (n : ℕ) :
    Monotone (nativeUniformPhysicalDate a b n) := by
  intro k l kl
  unfold nativeUniformPhysicalDate
  exact
    add_le_add (le_refl _)
      (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by exact_mod_cast kl) (sub_nonneg.mpr ab))
        (by positivity))

private theorem uniformClock_start (a b : ℝ) (n : ℕ) :
    nativeUniformPhysicalDate a b n 0 = a := by simp [nativeUniformPhysicalDate]

private theorem strictCrossing_nullMeasurable {Ω S d ι : Type*} [MeasurableSpace Ω]
    [TopologicalSpace S] [Fintype d] [Countable ι] (P : Measure Ω) {date : ι → S}
    (dense : DenseRange date) (U V : S → Ω → d → ℝ) (um : ∀ t, Measurable (U t))
    (vm : ∀ t, Measurable (V t)) (uc : ∀ᵐ ω ∂P, Continuous (U · ω))
    (vc : ∀ᵐ ω ∂P, Continuous (V · ω)) (r : ℝ) :
    NullMeasurableSet {ω | ∃ t, r < dist (U t ω) (V t ω)} P := by
  let H (j : ι) := {ω | r < dist (U (date j) ω) (V (date j) ω)}
  have hm : MeasurableSet (⋃ j, H j) :=
    MeasurableSet.iUnion fun j =>
      measurableSet_lt measurable_const ((um (date j)).dist (vm (date j)))
  apply hm.nullMeasurableSet.congr
  apply eventuallyEqSet_iff.mpr
  filter_upwards [uc, vc] with ω hu hv
  constructor
  · intro hit
    obtain ⟨j, hj⟩ := mem_iUnion.mp hit
    exact ⟨date j, hj⟩
  · intro hit
    obtain ⟨t, ht⟩ := hit
    obtain ⟨j, hj⟩ := dense.exists_mem_open (isOpen_lt continuous_const (hu.dist hv)) ⟨t, ht⟩
    exact mem_iUnion.mpr ⟨j, hj⟩

/-- With the original window driver, filtration, signed coefficients and
initial lift, the actual signed Euler paths admit a continuous adapted
limit. The full sequence converges uniformly in probability and the
fixed refinement subsequence converges uniformly almost surely. -/
theorem native_periodic_signed_euler_continuous_adapted_limit {Ω d m : Type*}
    [M : MeasurableSpace Ω] [Fintype d] [Fintype m] (P : Measure Ω)
    [IsProbabilityMeasure P] {a b : ℝ} (ab : a ≤ b) (F : Icc a b → MeasurableSpace Ω)
    (W : Icc a b → Ω → m → ℝ) (wd : NativeWindowDriverWitness P F W)
    (Wcont : ∀ᵐ ω ∂P, ∀ j, Continuous (fun t => W t ω j)) (sign : NativeCurrentSign)
    (β v : (d → ℝ) → d → ℝ) (σ : (d → ℝ) → d → m → ℝ) (Y : Ω → d → ℝ)
    (Ym : @Measurable Ω (d → ℝ) (F ⟨a, left_mem_Icc.2 ab⟩) _ Y) (period : d → ℝ)
    (pp : ∀ i, 0 < period i) (βc : ∀ i, ContDiff ℝ 1 (fun x => β x i))
    (vc : ∀ i, ContDiff ℝ 1 (fun x => v x i)) (sc : ∀ i j, ContDiff ℝ 1 (fun x => σ x i j))
    (βp : ∀ x z, β (x + nativeRectPeriod period z) = β x)
    (vp : ∀ x z, v (x + nativeRectPeriod period z) = v x)
    (sp : ∀ x z, σ (x + nativeRectPeriod period z) = σ x) :
    let A (n : ℕ) (t : Icc a b) :=
      nativeSignedLiftEulerPath sign β v σ (nativeUniformPhysicalDate a b n)
        (fun s => W (projIcc a b ab s)) Y n t
    ∃ X : Icc a b → Ω → d → ℝ,
      X = nativeEulerPathLimit A ∧
        (∀ t, @Measurable Ω (d → ℝ) (F t) _ (X t)) ∧
          X ⟨a, left_mem_Icc.2 ab⟩ = Y ∧
            (∀ᵐ ω ∂P, Continuous (fun t => X t ω)) ∧
              (∀ᵐ ω ∂P,
                  TendstoUniformly (fun j t => A (nativeEulerLimitGrid j) t ω)
                    (fun t => X t ω) atTop) ∧
                (∀ r : ℝ,
                    0 < r →
                      Tendsto (fun n => P.real {ω | ∃ t, r < dist (A n t ω) (X t ω)}) atTop
                        (𝓝 0)) ∧
                  (∀ (n : ℕ) (r : ℝ),
                      NullMeasurableSet {ω | ∃ t, r < dist (A n t ω) (X t ω)} P) ∧
                    ∃ C : ℝ,
                      0 ≤ C ∧
                        ∀ n : ℕ,
                          0 < n →
                            ∀ (i : d) (e : ℝ),
                              0 < e →
                                e * P.real {ω | ∃ t, e < (A n t ω i - X t ω i) ^ 2} ≤
                                  C / (n : ℝ) := by
  classical
  let F' (s : ℝ) := F (projIcc a b ab s)
  let W' (s : ℝ) := W (projIcc a b ab s)
  let T (n : ℕ) := nativeUniformPhysicalDate a b n
  let A (n : ℕ) (t : Icc a b) := nativeSignedLiftEulerPath sign β v σ (T n) W' Y n t
  let X := nativeEulerPathLimit A
  have fm : Monotone F' := wd.pastMono.comp (monotone_projIcc ab)
  have wm (s : ℝ) (j : m) : @Measurable Ω ℝ (F' s) _ (fun ω => W' s ω j) :=
    wd.eval (projIcc a b ab s) j
  have ym (n : ℕ) : @Measurable Ω (d → ℝ) (F' (T n 0)) _ Y := by
    have eq : F' (T n 0) = F ⟨a, left_mem_Icc.2 ab⟩ := by
      rw [show T n 0 = a from uniformClock_start a b n]
      exact congrArg F (projIcc_left ab)
    exact eq.symm ▸ Ym
  have hm (n : ℕ) (t : Icc a b) : @Measurable Ω (d → ℝ) (F t) _ (A n t) := by
    have h :=
      native_signed_lift_euler_path_adapted sign β v σ (T n) (uniformClock_mono a b ab n) W' Y
        F' fm (ym n) wm (fun j => (βc j).continuous.measurable)
        (fun j => (vc j).continuous.measurable) (fun j k => (sc j k).continuous.measurable) n
        (show T n 0 ≤ (t : ℝ) by
          rw [show T n 0 = a from uniformClock_start a b n]
          exact t.2.1)
    have eq : F' t = F t := by simp only [F', projIcc_val]
    exact eq ▸ h
  have hc : ∀ᵐ ω ∂P, ∀ n, Continuous (fun t => A n t ω) := by
    filter_upwards [Wcont] with ω hω
    intro n
    exact
      (native_signed_lift_euler_path_continuous sign β v σ (T n) (uniformClock_mono a b ab n)
            W' Y ω (fun j => (hω j).comp continuous_projIcc) n).comp
        continuous_subtype_val
  obtain ⟨Cstar, cstar0, cstar⟩ :=
    native_periodic_signed_euler_full_path_probability_rate P ab F W wd Wcont sign β v σ Y Ym
      period pp βc vc sc βp vp sp
  let C := Cstar * (b - a)
  have c0 : 0 ≤ C := mul_nonneg cstar0 (sub_nonneg.mpr ab)
  have rate (n q : ℕ) (hn : 0 < n) (hq : 0 < q) (i : d) (e : ℝ) (he : 0 < e) :
    e * P.real {ω | ∃ t, e < (A n t ω i - A q t ω i) ^ 2} ≤ C * (1 / (n : ℝ) + 1 / (q : ℝ)) := by
    convert cstar n q hn hq i e he using 1
    dsimp [C]
    ring
  have hu := nativeEulerPathLimit_ae_uniform P A hc c0 rate
  have hlimit := nativeEulerPathLimit_coordinate_rate P A hu c0 rate
  have start (n k : ℕ) (ω : Ω) :
    nativeSignedLiftEulerPath sign β v σ (T n) W' Y k a ω = Y ω := by
    induction k with
    | zero => rfl
    | succ k
      ih =>
      have le : a ≤ T n k := by
        calc
          a = T n 0 := (uniformClock_start a b n).symm
          _ ≤ T n k := uniformClock_mono a b ab n (Nat.zero_le k)
      simpa only [nativeSignedLiftEulerPath, ite_eq_left le] using ih
  have hx := nativeEulerPathLimit_measurable A F hm
  have hxc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω) := by
    filter_upwards [hc, hu] with ω hω ho
    exact ho.continuous (Frequently.of_forall fun j => hω (nativeEulerLimitGrid j))
  refine
    ⟨X, rfl, hx, ?_, hxc, hu, nativeEulerPathLimit_uniform_in_probability P A hlimit, ?_, C,
      c0, ?_⟩
  · funext ω i
    apply nativeEulerPathLimit_eq_of_tendsto
    simpa only [A, start, Subtype.coe_mk] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => Y ω i) atTop (𝓝 (Y ω i)))
  · intro n r
    have dense := (native_signed_physical_dyadic_clocks ab Nat.one_pos).2
    exact
      strictCrossing_nullMeasurable P dense (A n) X
        (fun t => (hm n t).mono (wd.pastLe t) le_rfl)
        (fun t => (hx t).mono (wd.pastLe t) le_rfl) (hc.mono fun _ h => h n) hxc r
  · intro n hn i e he
    simpa only [mul_one_div] using hlimit n hn i e he

end C201.AppendixB.Path
