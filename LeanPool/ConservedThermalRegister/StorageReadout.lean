/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.C200P6StorageType
public import LeanPool.ConservedThermalRegister.C200P6ContractReadback
public import LeanPool.ConservedThermalRegister.C200P6SetupReadback

/-! # Storage Readout -/

public section

noncomputable section
namespace C200.P6.Public
open C200.RegistrySurface C200.Protected.Tape
open C200.Coding C200.Coding.InnerScan C200.Coding.InnerBits C200.Coding.Resource
open C200.Protected.Gates C200.Protected.ArrayCore.FormalBudget
open C200.Entropy.Pulse
open C200.Physical.Patch.Array
open scoped ENNReal NNReal Topology

/-- The common polynomial budget for metered setup, writing and reading, including naming. -/
def nativeMeterCap (U : Name u) (Temp : Name T) (k M prec A num den : ℕ) : Polynomial ℕ :=
  totalWirePolynomial k M prec A 1 num den + routedNativePolynomial M prec k (k + 2) +
      fixedNamePoly (nativeName U) (nativeName Temp) M prec +
    outerBudgetPolynomial M

theorem channelAt_of_native_metered (U : Name u) (Temp : Name T) (tp : 0 < T) (k : ℕ)
    (target c : ℝ) (ri ro : ℚ) (M prec num den A D : ℕ)
    (h : MeteredProtectedStreamAt U Temp tp k target c ri ro M prec num den A 1 D) :
    let L := Setup.blockLength M D
    let n := D / L
    let q := Setup.schedule ro n
    let code := Setup.setupPipeline U Temp k ri M prec num den A D
    MeteredChannelAt (n := n) (q := q) (b := D % L) code.post.table code.post.flags code.fee
      (nativeMeterCap U Temp k M prec A num den) u T target c D :=
  by
  dsimp only
  rw [Setup.setupPipeline_exact]
  unfold MeteredProtectedStreamAt at h
  dsimp only at h ⊢
  obtain ⟨depth, card, rate, _ticks, _pins, hw, bill, risk⟩ := h
  let L := geom M D
  let p := 2 * (prec * L)
  let name := Parameter.Dyadic.box (nativeName U).fn (nativeName Temp).fn
  let dp :=
    paidSource (k := k) L p (A * (p + 1) ^ 1) (fun _ : Fin (k + 2) => name p) 0 Fin.succ
  let post :=
    postWire (scheduleFloor ri L) (jointWidth p L (k + 2)) num den ((D / L) * L + D % L) dp.1
      (weightAt L L) (weightAt L (L - 1))
  apply
    ContractReadback.channelAt_of_native_components (tab := post.table) (keep := post.flags)
      (hw := hw) (tp := tp) (depth := depth) (card := card) (rate := rate)
  · intro msg raw
    have hb := bill msg raw
    dsimp only [nativeMeterCap, post, dp, p, L, name]
    omega
  · intro msg m hm hd η hp h₁ hold
    simpa only [C200.Physical.ee, neg_one_mul] using risk msg m hm hd η hp h₁ hold

/-- The complete generated storage/readout code and the two original ideal
comparisons, with one polynomial witness fixed before the specimen depth. -/
theorem metered_storage_and_three_tasks {u T : ℝ} (U : Name u) (Temp : Name T) :
    meteredStorageAndThreeTasksType U Temp :=
  by
  unfold meteredStorageAndThreeTasksType
  intro tp r rp rc
  have site_eq : thermalSite u T = C200.Physical.thermalSite u T := rfl
  have rn : r < C200.Physical.integerCapacity (C200.Physical.thermalSite u T) := by
    simpa only [C200.P6Ideal.Native.capacity_eq, site_eq] using rc
  rw [C200.P6Ideal.Native.capacity_eq, site_eq]
  let k := logExtra (C200.Physical.integerCapacity (C200.Physical.thermalSite u T)) r
  obtain ⟨A, ri, ro, hip, hop, hiu, hou, M, prec, num, den, hm, hprec, hden, c, hc, ok⟩ :=
    C200.Physical.Patch.Array.metered_protected_three_tasks U Temp tp rp rn
  refine
    ⟨A, ri, ro, hip, hop, hiu, hou, M, prec, num, den, hm, hprec, hden, c, hc,
      nativeMeterCap U Temp k M prec A num den, ?_⟩
  filter_upwards [ok] with D hd
  refine
    ⟨channelAt_of_native_metered U Temp tp k r c ri ro M prec num den A D hd.1,
      ContractReadback.operatingAt_of_native (k + 1) D u T hd.2.1,
      (C200.P6Ideal.Native.printedOriginBounds_iff D u T).mpr hd.2.2.1,
      (C200.P6Ideal.Native.printedCommandBounds_iff D u T).mpr hd.2.2.2⟩

end C200.P6.Public
