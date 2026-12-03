/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.SplitPrimeOrdinaryPaired
public import LeanPool.Freely290.Candidate26FullUpgradeCore

/-! # Candidate 26 ordinary d247 pair core

Finite checks and representation data for escalation candidate 26.
-/


@[expose] public section
namespace Freely290

/-- The candidate 26 ordinary d 247 good data used in the quadratic-form certificates. -/
def candidate26OrdinaryD247Good : List ℤ :=
  [5, 6, 7, 11, 20, 24, 28, 44, 45, 47, 54, 58, 63, 73, 80, 83, 85, 93, 96, 99, 102, 106,
    111, 112, 115, 119, 123, 125, 137, 138, 149, 150, 158, 161, 163, 175, 176, 177, 180,
    187, 188, 197, 201, 206, 210, 213, 214, 215, 216, 226, 229, 232, 239, 245]

/-- The candidate 26 ordinary d 247 good 13 data used in the quadratic-form certificates. -/
def candidate26OrdinaryD247Good13 : List ℕ :=
  [2, 5, 6, 7, 8, 11]

theorem candidate26OrdinaryD247Small13 {n : ℕ}
    (hg : (n : ℤ) % 247 ∈ candidate26OrdinaryD247Good) :
    n % 13 ∈ candidate26OrdinaryD247Good13 :=
  by
  let r : Fin 247 := ⟨n % 247, Nat.mod_lt _ (by decide)⟩
  have hc :
    ∀ r : Fin 247,
      (r.val : ℤ) ∈ candidate26OrdinaryD247Good →
        r.val % 13 ∈ candidate26OrdinaryD247Good13 :=
    by decide +kernel
  have hz : (r.val : ℤ) = (n : ℤ) % 247 := by simp [r]
  have h := hc r (hz.symm ▸ hg)
  simpa only [r, Nat.mod_mod_of_dvd _ (by decide : 13 ∣ 247)] using h

/-- The candidate 26 ordinary d 247 good 19 data used in the quadratic-form certificates. -/
def candidate26OrdinaryD247Good19 : List ℕ :=
  [1, 4, 5, 6, 7, 9, 11, 16, 17]

theorem candidate26OrdinaryD247Small19 {n : ℕ}
    (hg : (n : ℤ) % 247 ∈ candidate26OrdinaryD247Good) :
    n % 19 ∈ candidate26OrdinaryD247Good19 :=
  by
  let r : Fin 247 := ⟨n % 247, Nat.mod_lt _ (by decide)⟩
  have hc :
    ∀ r : Fin 247,
      (r.val : ℤ) ∈ candidate26OrdinaryD247Good →
        r.val % 19 ∈ candidate26OrdinaryD247Good19 :=
    by decide +kernel
  have hz : (r.val : ℤ) = (n : ℤ) % 247 := by simp [r]
  have h := hc r (hz.symm ▸ hg)
  simpa only [r, Nat.mod_mod_of_dvd _ (by decide : 19 ∣ 247)] using h

/-- The candidate 26 ordinary d 247 size data used in the quadratic-form certificates. -/
def candidate26OrdinaryD247Size : Fin 4 → ℕ :=
  ![1, 37, 37, 1]

/-- The candidate 26 ordinary d 247 f 0 data used in the quadratic-form certificates. -/
def candidate26OrdinaryD247F0 : GroupedCosetFrames 1 :=
  ![![![-247, 741, -988], ![-247, -494, -741], ![-494, 0, 0]]]

/-- The candidate 26 ordinary d 247 f 1 data used in the quadratic-form certificates. -/
def candidate26OrdinaryD247F1 : GroupedCosetFrames 37 :=
  ![![![-779, 57, 988], ![-551, -38, -741], ![-190, -456, 0]],
    ![![-969, 133, 532], ![-76, 703, -399], ![-285, -19, -570]],
    ![![969, 133, 532], ![342, -171, -931], ![152, 418, -304]],
    ![![-1045, 57, -76], ![-114, -627, 589], ![-133, 133, 646]],
    ![![-152, 684, -1102], ![703, -76, -399], ![-19, -285, -570]],
    ![![-513, 589, -988], ![-418, 361, 741], ![-456, -190, 0]],
    ![![76, 912, 722], ![760, -19, 57], ![133, -133, 646]],
    ![![-285, 817, 836], ![-589, 190, -627], ![-418, -152, 304]],
    ![![-728, 0, 1066], ![-455, 494, -507], ![-377, -247, -286]],
    ![![429, -611, 1040], ![-663, -156, 481], ![-143, -455, -182]],
    ![![247, 975, -416], ![741, -78, 221], ![247, -65, -598]],
    ![![-663, 65, 1144], ![-260, 689, -273], ![208, 338, 416]],
    ![![-247, 351, -1352], ![-741, 78, 221], ![-247, -377, -286]],
    ![![845, -195, 832], ![156, -663, -481], ![377, 65, -442]],
    ![![195, -845, -832], ![663, -156, 481], ![-65, -377, 442]],
    ![![936, -104, -650], ![169, -650, 507], ![-65, -377, -442]],
    ![![65, 663, 1144], ![611, -338, 429], ![-143, -273, 546]],
    ![![-169, -897, -728], ![-520, 299, -663], ![208, 78, -624]],
    ![![-611, 429, 1040], ![-156, -663, 481], ![-455, -143, -182]],
    ![![1040, 0, 182], ![-13, 494, 819], ![65, -247, 598]],
    ![![-936, -208, -598], ![65, -754, 117], ![-273, -143, 546]],
    ![![-273, -871, 728], ![-689, 260, 273], ![-338, -208, -416]],
    ![![104, -936, 650], ![650, -169, -507], ![377, 65, 442]],
    ![![-897, -169, -728], ![299, -520, -663], ![78, 208, -624]],
    ![![617, 705, 664], ![555, -54, -733], ![-22, 392, -424]],
    ![![973, 381, 112], ![49, 188, -1041], ![-62, 488, -64]],
    ![![495, -233, -1264], ![554, -395, 483], ![408, 278, 24]],
    ![![-777, -49, -992], ![-431, 518, 501], ![-362, -232, 344]],
    ![![-867, -275, 736], ![-280, -419, -807], ![72, -478, 144]],
    ![![-72, -664, -1142], ![-681, -270, 293], ![-347, 203, -406]],
    ![![-659, 483, 928], ![-590, -451, -237], ![-307, 243, -426]],
    ![![867, 541, 328], ![406, -617, 261], ![307, -107, -526]],
    ![![-107, 1035, 176], ![-300, 111, -977], ![-488, 62, 64]],
    ![![967, 369, -232], ![-224, 725, -87], ![107, 237, 594]],
    ![![268, 996, 262], ![639, -180, 527], ![-77, 53, 686]],
    ![![707, 381, -952], ![62, 671, 501], ![419, 5, 370]],
    ![![313, 639, 1088], ![-446, 577, -309], ![-392, 22, 424]]]

/-- The candidate 26 ordinary d 247 f 2 data used in the quadratic-form certificates. -/
def candidate26OrdinaryD247F2 : GroupedCosetFrames 37 :=
  ![![![684, 152, -1102], ![-513, -114, -779], ![-133, 437, -266]],
    ![![-855, 133, 836], ![-399, 342, -779], ![-323, -323, -266]],
    ![![684, 152, 1102], ![-513, -114, 779], ![-133, 437, 266]],
    ![![-855, 133, -836], ![-399, 342, 779], ![-323, -323, 266]],
    ![![456, 532, -1102], ![665, 76, 513], ![323, -323, -266]],
    ![![-152, 684, -1102], ![-551, 380, 513], ![-437, -133, -266]],
    ![![456, 532, 1102], ![665, 76, -513], ![323, -323, 266]],
    ![![-152, 684, 1102], ![-551, 380, -513], ![-437, -133, 266]],
    ![![-533, 741, -728], ![-455, -494, -507], ![-442, 0, 312]],
    ![![936, 208, -598], ![351, 78, 949], ![65, 481, 130]],
    ![![-624, -728, 598], ![-221, 442, 819], ![-455, 169, -130]],
    ![![-741, -91, 1040], ![-494, 455, -507], ![0, 442, 312]],
    ![![-741, -91, -1040], ![-494, 455, 507], ![0, 442, -312]],
    ![![-728, 624, 598], ![442, 221, 819], ![169, 455, -130]],
    ![![429, 611, -1040], ![-169, 650, 507], ![-390, 208, -312]],
    ![![429, 611, 1040], ![-169, 650, -507], ![-390, 208, 312]],
    ![![-624, -728, -598], ![-221, 442, -819], ![-455, 169, 130]],
    ![![-611, 429, 1040], ![-650, -169, -507], ![-208, -390, 312]],
    ![![-533, 741, 728], ![-455, -494, 507], ![-442, 0, -312]],
    ![![936, 208, 598], ![351, 78, -949], ![65, 481, -130]],
    ![![-273, -871, -728], ![-403, -286, 819], ![-481, 65, -130]],
    ![![-273, -871, 728], ![-403, -286, -819], ![-481, 65, 130]],
    ![![-728, 624, -598], ![442, 221, -819], ![169, 455, 130]],
    ![![-611, 429, -1040], ![-650, -169, 507], ![-208, -390, -312]],
    ![![-664, -72, 1142], ![329, -622, 411], ![275, 131, 550]],
    ![![-868, 540, 326], ![-25, -236, 1023], ![163, 363, 414]],
    ![![-868, 540, -326], ![-25, -236, -1023], ![163, 363, -414]],
    ![![-664, -72, -1142], ![329, -622, -411], ![275, 131, -550]],
    ![![-432, 856, -598], ![493, 34, -819], ![331, 355, 130]],
    ![![-552, 784, 598], ![-207, 294, -949], ![-469, -125, -130]],
    ![![-552, 784, -598], ![-207, 294, 949], ![-469, -125, 130]],
    ![![993, -329, 88], ![89, 220, 1023], ![-27, -397, 414]],
    ![![733, -621, -592], ![583, 394, 411], ![181, -245, 550]],
    ![![733, -621, 592], ![583, 394, -411], ![181, -245, -550]],
    ![![856, 432, -598], ![321, 162, 949], ![355, -331, 130]],
    ![![-68, 1020, -326], ![-617, 116, 609], ![-397, 27, -414]],
    ![![376, 552, 1142], ![-639, 402, 139], ![-245, -181, 550]]]

/-- The candidate 26 ordinary d 247 f 3 data used in the quadratic-form certificates. -/
def candidate26OrdinaryD247F3 : GroupedCosetFrames 1 :=
  ![![![988, 0, -494], ![247, 494, 741], ![247, -247, 494]]]

/-- The indexed forms or coordinate frames used in candidate 26 ordinary d 247 frames. -/
def candidate26OrdinaryD247Frames :
    (l : Fin 4) → GroupedCosetFrames (candidate26OrdinaryD247Size l) :=
  (Fin.cases candidate26OrdinaryD247F0
    (Fin.cases candidate26OrdinaryD247F1
      (Fin.cases candidate26OrdinaryD247F2
        (Fin.cases candidate26OrdinaryD247F3 (fun impossible ↦ Fin.elim0 impossible)))))

/-- The candidate 26 ordinary d 247 signs data used in the quadratic-form certificates. -/
def candidate26OrdinaryD247Signs : Fin 8 → Matrix (Fin 3) (Fin 3) ℤ :=
  ![![![1, 0, 0], ![0, 1, 0], ![0, 0, 1]], ![![1, 0, 0], ![0, 1, 0], ![0, 0, -1]],
    ![![1, 0, 0], ![0, -1, 0], ![0, 0, 1]], ![![1, 0, 0], ![0, -1, 0], ![0, 0, -1]],
    ![![0, 1, 0], ![1, 0, 0], ![0, 0, 1]], ![![0, 1, 0], ![1, 0, 0], ![0, 0, -1]],
    ![![0, 1, 0], ![-1, 0, 0], ![0, 0, 1]], ![![0, 1, 0], ![-1, 0, 0], ![0, 0, -1]]]

/-- The candidate 26 ordinary d 247 orbit data used in the quadratic-form certificates. -/
def candidate26OrdinaryD247Orbit (r : SplitPrimeChart 17) : Fin 4 × Fin 8 :=
  match r with
  | .inl (y, z) =>
    match y.val with
    | 0 => if z.val = 5 then (0, 4) else if z.val = 12 then (0, 5) else (0, 0)
    | 1 => if z.val = 4 then (1, 0) else if z.val = 13 then (1, 1) else (0, 0)
    | 4 => if z.val = 0 then (2, 0) else (0, 0)
    | 5 => if z.val = 2 then (3, 0) else if z.val = 15 then (3, 1) else (0, 0)
    | 7 => if z.val = 3 then (3, 5) else if z.val = 14 then (3, 4) else (0, 0)
    | 10 => if z.val = 3 then (3, 6) else if z.val = 14 then (3, 7) else (0, 0)
    | 12 => if z.val = 2 then (3, 2) else if z.val = 15 then (3, 3) else (0, 0)
    | 13 => if z.val = 0 then (2, 2) else (0, 0)
    | 16 => if z.val = 4 then (1, 2) else if z.val = 13 then (1, 3) else (0, 0)
    | _ => (0, 0)
  | .inr (.inl z) => if z.val = 5 then (0, 0) else if z.val = 12 then (0, 1) else (0, 0)
  | .inr (.inr _) => (0, 0)

theorem candidate26OrdinaryD247Gram :
    ∀ l j,
      scaledMatrixTransferCheck ((17 : ℤ) • candidate26FullSeedMatrix)
          splitPrimeOrdinaryMatrix (candidate26OrdinaryD247Frames l j) 4199 =
        true :=
  by decide +kernel

theorem candidate26OrdinaryD247Isometry :
    ∀ i,
      matrixSubformCheck splitPrimeOrdinaryMatrix splitPrimeOrdinaryMatrix
          (candidate26OrdinaryD247Signs i) =
        true :=
  by decide +kernel

theorem candidate26OrdinaryD247Isotropic :
    ∀ r,
      (17 : ℤ) ∣ splitPrimeNorm (splitPrimeChartVector r) →
        ∀ j,
          residueDivisibilityCheck
              (candidate26OrdinaryD247Frames (candidate26OrdinaryD247Orbit r).1 j *
                candidate26OrdinaryD247Signs (candidate26OrdinaryD247Orbit r).2)
              17 (splitPrimeChartVector r) =
            true :=
  by decide +kernel

end Freely290
