/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.C200P6CompactPostGreedy

/-! # storage and readout Compact Post Retained -/

@[expose] public section

namespace C200.P6.Public.Post
open Finset U3 C200.Coding.InnerScan
open C200.Coding.InnerBits hiding value
open C200.P6.Denotation

theorem ownRisk_exact {L j H W : ℕ} (t : Fin (2 ^ L) → List Bool)
    (width : ∀ i, (t i).length = H) (c : Vector (Cyclic L) j) (i : Fin j) :
    ownRiskWord H W t c.get i =
      gatedSum W j (fun z => rivalAt t (c.get z - c.get i))
        (fun z => (decide (i ≠ z), riskFee L H)) :=
  by simp [ownRiskWord, gatedSum_exact, riskW_exact t width]

theorem scaleWord_value (W f : ℕ) (x : List Bool) :
    C200.Coding.InnerBits.value (scaleWord W f x).1 = (f % 2 ^ W) * value x := by
  rw [scaleWord, (times_value_width ..).1, ← bits_eq_word, ← value_eq, value_bits, ←
    value_eq x]

theorem scaleWord_profile (W f : ℕ) (x : List Bool) :
    ((scaleWord W f x).1.length, (scaleWord W f x).2) = mulProfile (bits W f) x.length :=
  by
  rw [bits_eq_word, mulProfile_exact]
  rfl

theorem retainOne_exact {L j H W : ℕ} (t : Fin (2 ^ L) → List Bool)
    (width : ∀ i, (t i).length = H) (c : Vector (Cyclic L) j) (i : Fin j) (rhs : List Bool) :
    let row :=
      gatedSum W j (fun z => rivalAt t (c.get z - c.get i))
        (fun z => (decide (i ≠ z), riskFee L H))
    let lhs := mulProfile (bits W (2 ^ L)) W
    retainOne H W t c.get i rhs =
      (decide (((2 ^ L) % 2 ^ W) * value row.1 ≤ value rhs),
        row.2 + lhs.2 + 6 * max lhs.1 rhs.length + W + 1) :=
  by
  intro row lhs
  have same : ownRiskWord H W t c.get i = row := ownRisk_exact t width c i
  have prof : ((scaleWord W (2 ^ L) row.1).1.length, (scaleWord W (2 ^ L) row.1).2) = lhs :=
    by
    rw [scaleWord_profile]
    exact congrArg (mulProfile (bits W (2 ^ L))) (gatedSum_width W _ _ _)
  have len : (scaleWord W (2 ^ L) row.1).1.length = lhs.1 := congrArg Prod.fst prof
  have fee : (scaleWord W (2 ^ L) row.1).2 = lhs.2 := congrArg Prod.snd prof
  simp only [retainOne, same, (leWire_spec ..).1, (leWire_spec ..).2, scaleWord_value,
    ← value_eq rhs, len, fee]

theorem kept_exact {L m H W : ℕ} (t : Fin (2 ^ L) → List Bool) (width : ∀ i, (t i).length = H)
    (centers : Vector (Cyclic L) (2 * m)) :
    kept H W t centers = retainedWire (m := m) H W t centers.get :=
  by
  have total : wideTotal W (2 ^ L) (fun i => (t i, (t i).length)) = alphabetTotal W t :=
    total_exact W _ _
  let row := wideTotal W (2 ^ L) (fun i => (t i, (t i).length))
  let rhs := scaleWord W (2 * (2 * m - 1)) row.1
  have v : C200.Coding.InnerBits.value rhs.1 = (2 * (2 * m - 1) % 2 ^ W) * value row.1 :=
    scaleWord_value W _ _
  have p : (rhs.1.length, rhs.2) = mulProfile (bits W (2 * (2 * m - 1))) W :=
    by
    rw [scaleWord_profile]
    exact congrArg (mulProfile (bits W (2 * (2 * m - 1)))) (gatedSum_width W _ _ _)
  have profLen : rhs.1.length = (mulProfile (bits W (2 * (2 * m - 1))) W).1 :=
    congrArg Prod.fst p
  have profFee : rhs.2 = (mulProfile (bits W (2 * (2 * m - 1))) W).2 := congrArg Prod.snd p
  unfold kept retainedWire
  rw [← total]
  change
    _ =
      ((Vector.ofFn fun i => retainOne H W t centers.get i rhs.1).map Prod.fst,
        row.2 + rhs.2 + W + 1 +
          ∑ i : Fin (2 * m), (Vector.ofFn fun z => retainOne H W t centers.get z rhs.1)[i].2)
  let compactRow := fun i : Fin (2 * m) =>
    let cell :=
      gatedSum W (2 * m) (fun j => rivalAt t (centers.get j - centers.get i))
        (fun j => (decide (i ≠ j), riskFee L H))
    let lhs := mulProfile (bits W (2 ^ L)) W
    (decide (((2 ^ L) % 2 ^ W) * value cell.1 ≤ ((2 * (2 * m - 1)) % 2 ^ W) * value row.1),
      cell.2 + lhs.2 + 6 * max lhs.1 (mulProfile (bits W (2 * (2 * m - 1))) W).1 + W + 1)
  have vv : value rhs.1 = 2 * (2 * m - 1) % 2 ^ W * value row.1 := (value_eq _).trans v
  have each : (fun i : Fin (2 * m) => retainOne H W t centers.get i rhs.1) = compactRow :=
    by
    funext i
    simpa only [vv, profLen, compactRow] using
      retainOne_exact (W := W) t width centers i rhs.1
  rw [each, profFee]
  simp [compactRow, row, Function.comp_def]


end C200.P6.Public.Post
