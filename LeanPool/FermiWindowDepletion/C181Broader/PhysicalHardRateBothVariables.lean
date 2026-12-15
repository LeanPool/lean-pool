/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.FermiWindowDepletion.C181Broader.UncenteredFermiWeakBM
public import LeanPool.FermiWindowDepletion.C181Broader.TruePhysicalCoefficientExchange
public import LeanPool.FermiWindowDepletion.C181Broader.ObservedUncenteredFermiHole
import all LeanPool.FermiWindowDepletion.C181Broader.ArbitraryConvexFermiHole
import all LeanPool.FermiWindowDepletion.C181Broader.FixedBodyPlaneHardLimit

/-! # Physical Hard Rate Both Variables -/

public section
noncomputable section
open Set Filter MeasureTheory C182Fredholm
open scoped Topology Pointwise
namespace C181Broader

/-- The deterministic physical rate before any probability space is selected.
On all printed nondegenerate convex bodies the limit exists and is positive. -/
@[expose] def physicalHardRate {d : ℕ} (A F : Set (PhysicalSpace d)) :=
  limUnder atTop (fun R : ℝ => -Real.log (eq10AngularSeries F (R • A) 0) / R^(d + 1))

theorem physicalHardRate_exists_pos {d : ℕ} (hd : 0 < d) (A F : Set (PhysicalSpace d))
    (hA : IsCompact A) (hF : IsCompact F) (ca : Convex ℝ A) (cf : Convex ℝ F)
    (ia : (interior A).Nonempty) (ifreq : (interior F).Nonempty) :
    0 < physicalHardRate A F ∧ IsCanonicalHardHoleRate A F (physicalHardRate A F) := by
  obtain ⟨a, ha⟩ := ia
  obtain ⟨f, hf⟩ := ifreq
  obtain ⟨ac, av, ao⟩ := centered_body hA ca ha
  obtain ⟨fc, fv, fo⟩ := centered_body hF cf hf
  obtain ⟨act, T, S, J, _, jp, ar, _, al, _⟩ := fixedBody_printed_plane_hard_limit hd _ _ ac fc
    av fv ao fo
  have rate : IsCanonicalHardHoleRate A F J := (canonical_rate_translate (-a) (-f) A F J).mp
    (plane_action_rate_canonical hd _ _ ac fc ar al)
  have id : physicalHardRate A F = J := rate.limUnder_eq
  rw [id];exact ⟨jp, rate⟩

/-- The whole fixed-radius physical series is unchanged, including the
hard endpoint and all the soft generating arguments. This exact equality
does not assert a large-radius soft limit. -/
theorem angular_series_window_frequency_swap {d : ℕ} {R : ℝ} (hR : 0 < R)
    (A F : Set (PhysicalSpace d)) (hA : IsCompact A) (hF : IsCompact F) (z : ℝ) :
    eq10AngularSeries F (R • A) z = eq10AngularSeries A (R • F) z :=
  tsum_congr fun n => congrArg ((z-1)^n * ·) (true_physical_coefficient_exchange hR A F hA hF n)

theorem physicalHardRate_symmetric {d : ℕ} (hd : 0 < d) (A F : Set (PhysicalSpace d))
    (hA : IsCompact A) (hF : IsCompact F) (ca : Convex ℝ A) (cf : Convex ℝ F)
    (ia : (interior A).Nonempty) (ifreq : (interior F).Nonempty) :
    physicalHardRate A F = physicalHardRate F A := by
  have rate := (physicalHardRate_exists_pos hd A F hA hF ca cf ia ifreq).2
  have eq : IsCanonicalHardHoleRate F A (physicalHardRate A F) := by
    apply rate.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    rw [angular_series_window_frequency_swap hR A F hA hF 0]
  exact tendsto_nhds_unique eq (physicalHardRate_exists_pos hd F A hF hA cf ca ifreq ia).2

/-- The canonical scalar hard rate obeys the weak Brunn–Minkowski inequality in
EITHER its observed or its occupied convex argument, with no centering condition. -/
theorem physicalHardRate_both_weak_BM {d : ℕ} (hd : 0 < d)
    (A : Set (PhysicalSpace d)) (ha : IsCompact A) (ca : Convex ℝ A) (ia : (interior A).Nonempty)
    (F : Fin 3 → Set (PhysicalSpace d)) (hc : ∀ i, IsCompact (F i)) (cv : ∀ i, Convex ℝ (F i))
    (fi : ∀ i, (interior (F i)).Nonempty) (add : F 2 = F 0 + F 1) :
    let r := ((d : ℝ) + 1)⁻¹
    (physicalHardRate A (F 0))^r + (physicalHardRate A (F 1))^r ≤ (physicalHardRate A (F 2))^r ∧
    (physicalHardRate (F 0) A)^r + (physicalHardRate (F 1) A)^r ≤ (physicalHardRate (F 2) A)^r :=
      by
  obtain ⟨J, ok, weak⟩ := uncentered_Fermi_hard_weak_BM hd A ha ca ia F hc cv fi add
  have id (i : Fin 3) : physicalHardRate A (F i) = J i := (ok i).2.limUnder_eq
  have sym (i : Fin 3) := physicalHardRate_symmetric hd A (F i) ha (hc i) ca (cv i) ia (fi i)
  dsimp only
  constructor
  · rw [id 0, id 1, id 2]
    exact weak
  · rw [← sym 0, ← sym 1, ← sym 2, id 0, id 1, id 2]
    exact weak

end C181Broader
