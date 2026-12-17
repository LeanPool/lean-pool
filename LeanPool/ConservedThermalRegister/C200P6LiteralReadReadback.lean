/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.C200P6NativeProposalReadback
public import LeanPool.ConservedThermalRegister.C200PaperRead

/-! # storage and readout Literal Read Readback -/

@[expose] public section

noncomputable section
namespace C200.P6Physical.NativePhysical

open C200.Physical.Patch
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

theorem readClock_eq (d m : ℕ) {η : ℝ} (hη : 0 < η) :
    readClock d m η = C200.Physical.Patch.Array.paperClock d m η hη :=
  by
  apply Subtype.ext
  have hbase := (C200.Physical.Patch.Array.base_pos hη d m).le
  exact Real.coe_toNNReal _ (mul_nonneg (by norm_num) hbase)

private theorem interval_eq (d m : ℕ) (u T η : ℝ)
    (hγ :
      0 <
        (2 * C200.Physical.Patch.Array.clockBase d m η) *
            (C200.Physical.Patch.Array.paperGap d m T η : ℝ) /
          2) :
    readTime d m u T η =
      C200.Physical.Jump.interval u T 1 (by norm_num)
        ((2 * C200.Physical.Patch.Array.clockBase d m η) *
            (C200.Physical.Patch.Array.paperGap d m T η : ℝ) /
          2)
        hγ (d + 2) :=
  readTime_interval_eq d m u T η hγ


private theorem castBankKernel {n N : ℕ} {u T : ℝ} {g : ℝ≥0} (e : n = N)
    (B : C200.Physical.Patch.Array.BankData n u T g)
    (K : (N : ℕ) → (Fin N → ℤ) → PMF (Fin N → ℤ)) (h : B.K = K n) :
    (e ▸ B : C200.Physical.Patch.Array.BankData N u T g).K = K N :=
  by
  subst N
  exact h

private def sizedMove (d m N : ℕ) :
    C200.Physical.Patch.Array.PhysicalLabels d m → Fin N → ℤ :=
  Sum.elim (fun j => C200.Physical.Patch.Array.triple N j.val)
    (fun c =>
      C200.Physical.Patch.Array.unit N (C200.Physical.Patch.Array.site (design d m) c))

private theorem paperBank_K {d m : ℕ} (hm : 0 < m) (hd : m ≤ d) (u : ℝ) {T η : ℝ} (hT : 0 < T)
    (hη : 0 < η) (hη1 : η ≤ 1) :
    (C200.Physical.Patch.Array.paperBank hm hd u hT hη hη1).K =
      C200.Physical.Jump.nativeK u T (C200.Physical.Patch.Array.attemptLaw hm hd η hη hη1)
        (sizedMove d m (d + 2)) :=
  by
  unfold C200.Physical.Patch.Array.paperBank
  exact
    castBankKernel _ _
      (fun N =>
        C200.Physical.Jump.nativeK u T (C200.Physical.Patch.Array.attemptLaw hm hd η hη hη1)
          (sizedMove d m N))
      rfl

/-- Preserve each physical contact branch through the native recursive label type. -/
def contactEquiv : (ns : List ℕ) → Contact ns ≃ C200.Physical.Patch.Array.Contact ns
  | [] => Equiv.refl (Fin 0)
  | _ :: ns => (Equiv.refl (Fin 3)).sumCongr (contactEquiv ns)

theorem contactSite_eq (ns : List ℕ) (c : Contact ns) :
    contactSite ns c = C200.Physical.Patch.Array.site ns (contactEquiv ns c) := by
  induction ns with
  | nil => exact Fin.elim0 c
  | cons n ns ih =>
    cases c with
    | inl c => rfl
    | inr
      c =>
      change
        n + 3 + contactSite ns c =
          n + 3 + C200.Physical.Patch.Array.site ns (contactEquiv ns c)
      rw [ih]

/-- Identify the registry read labels with the native physical labels. -/
def labelEquiv (d m : ℕ) : ReadLabel d m ≃ C200.Physical.Patch.Array.PhysicalLabels d m :=
  (Equiv.refl (Fin d)).sumCongr (contactEquiv (patches d m))

theorem labelEquiv_inl (d m : ℕ) (j : Fin d) : labelEquiv d m (.inl j) = .inl j :=
  rfl

theorem labelEquiv_inr (d m : ℕ) (c : Contact (patches d m)) :
    labelEquiv d m (.inr c) = .inr (contactEquiv (patches d m) c) :=
  rfl

private theorem readIntensity_eq {d m : ℕ} (η : ℝ) (i : ReadLabel d m) :
    readIntensity η i = C200.Physical.Patch.Array.intensity η (labelEquiv d m i) := by
  cases i with
  | inl j => rfl
  | inr
    c =>
    change
      (if contactSite (patches d m) c < 2 then 1 else η) =
        (if
            C200.Physical.Patch.Array.site (patches d m) (contactEquiv (patches d m) c) <
              2 then
          1
        else η)
    rw [contactSite_eq]

theorem readWeight_eq {d m : ℕ} (hm : 0 < m) (hd : m ≤ d) {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1)
    (i : ReadLabel d m) :
    readWeight η i = C200.Physical.Patch.Array.attemptLaw hm hd η hη hη1 (labelEquiv d m i) :=
  by
  unfold readWeight C200.Physical.Patch.Array.attemptLaw
  rw [PMF.ofFintype_apply, readIntensity_eq]
  rfl

private theorem readMove_eq {d m : ℕ} (i : ReadLabel d m) :
    readMove d m i = sizedMove d m (d + 2) (labelEquiv d m i) := by
  cases i with
  | inl j => rfl
  | inr
    c =>
    change
      unit (d + 2) (contactSite (patches d m) c) =
        C200.Physical.Patch.Array.unit (d + 2)
          (C200.Physical.Patch.Array.site (patches d m) (contactEquiv (patches d m) c))
    rw [contactSite_eq]
    rfl

private theorem signedReadProposal_eq {d m : ℕ} (hm : 0 < m) (hd : m ≤ d) {η : ℝ} (hη : 0 < η)
    (hη1 : η ≤ 1) :
    signedProposal (readWeight η) (readMove d m) =
      signedProposal (fun i => C200.Physical.Patch.Array.attemptLaw hm hd η hη hη1 i)
        (sizedMove d m (d + 2)) :=
  by
  funext z
  unfold signedProposal
  rw [← (labelEquiv d m).tsum_eq]
  apply tsum_congr
  intro i
  rw [readWeight_eq hm hd hη hη1, readMove_eq]

theorem paperRead_eq {d m : ℕ} (hm : 0 < m) (hd : m ≤ d) (u : ℝ) {T η : ℝ} (hT : 0 < T)
    (hη : 0 < η) (hη1 : η ≤ 1) (x y : State d) :
    paperRead d m u T η x y = C200.Physical.Patch.Array.paperRead hm hd u hT hη hη1 x y :=
  by
  let clock := C200.Physical.Patch.Array.paperClock d m η hη
  let γ : ℝ := (clock : ℝ) * (C200.Physical.Patch.Array.paperGap d m T η : ℝ) / 2
  have hγ : 0 < γ :=
    by
    have hg : 0 < (C200.Physical.Patch.Array.paperGap d m T η : ℝ) := by
      exact_mod_cast (C200.Physical.Patch.Array.paperGap_bounds d m T hη).1
    change
      0 <
        (2 * C200.Physical.Patch.Array.clockBase d m η) *
            (C200.Physical.Patch.Array.paperGap d m T η : ℝ) /
          2
    positivity [C200.Physical.Patch.Array.base_pos hη d m]
  let τ := C200.Physical.Jump.interval u T 1 (by norm_num) γ hγ (d + 2)
  change
    paperRead d m u T η x y =
      C200.Physical.Jump.heat (C200.Physical.Patch.Array.paperBank hm hd u hT hη hη1).K clock
        τ x y
  have ht : readTime d m u T η = τ := interval_eq d m u T η hγ
  rw [paperRead, signedReadProposal_eq hm hd hη hη1, readClock_eq d m hη, ht, paperBank_K,
    C200.Physical.Jump.nativeK]
  exact
    metropolisHeat_eq (gibbs u T) (C200.Physical.Patch.Array.attemptLaw hm hd η hη hη1)
      (sizedMove d m (d + 2)) clock τ x y

end C200.P6Physical.NativePhysical
