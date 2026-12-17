/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.C200P6MergedNativeModel
public import LeanPool.ConservedThermalRegister.C200P6FrontEndReadback
public import LeanPool.ConservedThermalRegister.C200P6LiteralPhysicalReadback
public import LeanPool.ConservedThermalRegister.C200P6IdealFullReadback
public import LeanPool.ConservedThermalRegister.C200MeteredProtectedWiredJoin

/-! # storage and readout Contract Readback -/

@[expose] public section

noncomputable section
namespace C200.P6.ContractReadback
open C200.P6.Public C200.P6.Implementation
open C200.Coding C200.Coding.InnerBits C200.Coding.Resource.Binary
open C200.Coding.InnerScan C200.Coding.InnerBits.Maps C200.Protected.Gates
open C200.Physical.Patch.Array
open scoped ENNReal NNReal

theorem operatingAt_of_native (K D : ℕ) (u T : ℝ)
    (h : C200.Physical.Patch.Array.OperatingAt K D u T) : Public.OperatingAt K D u T :=
  ⟨(C200.P6Physical.NativePhysical.sparseOperatingAt_iff K D u T).mpr h.placement,
    (C200.P6Ideal.Native.fairOriginAt_iff D u T).mpr h.exactOrigin,
    C200.P6Physical.NativePhysical.closedHoldAt_of_operatingAt K D u T h,
    C200.P6Physical.NativePhysical.extraAttemptsAt_of_operatingAt K D u T h⟩

/-- Transfer uses the computed native writer and reader on the actual physical
stream. The enclosing theorem supplies their generated table and setup fee. -/
theorem channelAt_of_native_components {L k w n q b : ℕ} (tab : Tables L k (2 ^ w))
    (keep : Vector Bool (2 * 2 ^ w)) (setupFee : ℕ) (cap : Polynomial ℕ) (u T target c : ℝ)
    (D : ℕ) (hw : 0 < w) (tp : 0 < T) (depth : n * L + b = D)
    (card : Nat.card (Fin q → Public.Word w) = 2 ^ (w * q)) (rate : target * D ≤ (w : ℝ) * q)
    (bill :
      ∀ msg : Fin q → Public.Word w,
        ∀ raw : Fin (k + 1) → List Bool,
          setupFee + (paidMappedWriter (n := n) (b := b) hw tab keep msg).2 +
              (computedMappedReader (n := n) (m := q) (b := b) hw tab keep ((n - q) / 2)
                  raw).2 ≤
            cap.eval D)
    (risk :
      ∀ msg : Fin q → Public.Word w,
        ∀ m : ℕ,
          ∀ hm : 0 < m,
            ∀ hd : m ≤ n * L + b,
              ∀ η : ℝ,
                ∀ hp : 0 < η,
                  ∀ h₁ : η ≤ 1,
                    ∀ hold : ℝ≥0,
                      C200.Physical.Patch.Array.streamExperiment u T hold
                          (fun x y => paperRead hm hd u tp hp h₁ x y) (k + 1)
                          (paidMappedWriter (n := n) (b := b) hw tab keep msg).1
                          (fun os =>
                            if
                                (fun j : Fin q =>
                                    (computedMappedReader (n := n) (m := q) (b := b) hw tab
                                          keep ((n - q) / 2) (readBits os)).1[j]) ≠
                                  msg then
                              1
                            else 0) ≤
                        ENNReal.ofReal (Real.exp (-(D : ℝ))) +
                            ENNReal.ofReal (Real.exp (-c * D)) +
                          2 * ((k : ℝ≥0∞) + 1) *
                            ENNReal.ofReal (Real.exp (-((n * L + b + 2 : ℕ) : ℝ)))) :
    Public.MeteredChannelAt (n := n) (q := q) (b := b) (readTable tab) keep setupFee cap u T
      target c D :=
  by
  refine ⟨depth, card, rate, hw, ?_, ?_⟩
  · intro msg raw
    rw [paid_writer_exact hw, computed_reader_exact hw]
    exact bill msg raw
  · dsimp only
    intro msg m hm hd η hp h₁ hold
    simp only [paid_writer_exact hw, physical_reader_exact hw]
    rw [C200.P6Physical.NativePhysical.paperRead_streamExperiment_eq hm hd u tp hp h₁]
    exact risk msg m hm hd η hp h₁ hold
end C200.P6.ContractReadback
