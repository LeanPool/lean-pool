/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
module

public import LeanPool.Kepler.Nli.Engines.OxCompact.Core
public import LeanPool.Kepler.Nli.Kernels.TextBridges.OxV4Bridge
public import LeanPool.Kepler.Text.Packing.Gamma4.Gamma4Val
public import LeanPool.Kepler.Nli.Banks.Rest.NliBanks5
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Box Base

Kepler.Nli.Engines.OxCompact.BoxBase — lane `kepler2-taylor-extinct-w1-w4-w6-w1`.

Zero-`TaylorSecond` / zero-`TaylorCert` / zero-`OxIsland.Bridge` core foundation for
`OxCompact` and all downstream `Flat56` / `PJet96` engines:
1. Rational semantics `qrVal (q : OxI.QR) : ℚ := (q.n : ℚ) / (q.d + 1)` and order/arithmetic
   bridges (`qrVal_le`, `qrVal_lt`, `qrVal_add`, `qrVal_sub`, `qrVal_mul`, `qrVal_neg`,
   `qrVal_dZero`, `qrVal_dHalf`, `qrVal_max`, `qrMid_val`, `qrRad_val`).
2. `CBox6.mem`, compatibility `abbrev tBox (b : CBox6) : CBox6 := b`, `boxSubB_mem_base`,
   `cBoxPermSubB_sound`, `ox_perm_subbox_pos_cbox`.
3. Standalone `idxGetI`, `FoldI`, `evalOxFunI_base` (directly on `OxI.NNode n`, 0 `tNNode`).
4. Six Ox tag-7 real constant intervals (`pi/2`, `pi/4`, `8*mm1`, `4*mm1/pi`, `gchi0R`, `gchi1R`)
   and direct `2^-96` packed `PQI` containment proofs (`pqiMem_pPi2`..`pqiMem_pGchi1`).
5. Pure-Mathlib alternating-series `arctan` Horner polynomials (`atanCoefQ`, `atanPolyQ`,
   `atanPoly10_le_arctan`, `arctan_le_atanPoly9`).

Trust: no `axiom` / `sorry` / `admit` / `native_decide`; Standard Three only.
-/

@[expose] public section

namespace Kepler.Nli.Engines.OxCompact

open Kepler.Text


/-! ## 1. Standalone rational semantics of `OxI.QR` and `CBox6` -/

/-- Direct rational value of a pure-`Init` `OxI.QR` (zero `TaylorSecond` / `OxIslandBridge`). -/
def qrVal (q : OxI.QR) : ℚ := (q.n : ℚ) / ((q.d : ℚ) + 1)

theorem qrVal_toR (q : OxI.QR) :
    (qrVal q : ℝ) = (q.n : ℝ) / ((q.d : ℝ) + 1) := by
  unfold qrVal; push_cast; rfl

theorem qrVal_dZero : qrVal OxI.dZero = 0 := by
  norm_num [qrVal, OxI.dZero]

theorem qrVal_dOne : qrVal OxI.dOne = 1 := by
  norm_num [qrVal, OxI.dOne]

theorem qrVal_dHalf : qrVal OxI.dHalf = 1 / 2 := by
  norm_num [qrVal, OxI.dHalf]

theorem qrVal_le (a b : OxI.QR) : a.le b = true ↔ qrVal a ≤ qrVal b := by
  unfold OxI.QR.le qrVal
  have hda : (0 : ℚ) < (a.d : ℚ) + 1 := by positivity
  have hdb : (0 : ℚ) < (b.d : ℚ) + 1 := by positivity
  rw [decide_eq_true_eq, div_le_div_iff₀ hda hdb]
  exact_mod_cast Iff.rfl

theorem qrVal_lt (a b : OxI.QR) : a.lt b = true ↔ qrVal a < qrVal b := by
  unfold OxI.QR.lt qrVal
  have hda : (0 : ℚ) < (a.d : ℚ) + 1 := by positivity
  have hdb : (0 : ℚ) < (b.d : ℚ) + 1 := by positivity
  rw [decide_eq_true_eq, div_lt_div_iff₀ hda hdb]
  exact_mod_cast Iff.rfl

theorem qrVal_neg (a : OxI.QR) : qrVal a.neg = -qrVal a := by
  unfold OxI.QR.neg qrVal; simp [neg_div]

theorem qrVal_add (a b : OxI.QR) : qrVal (a.add b) = qrVal a + qrVal b := by
  unfold OxI.QR.add qrVal
  have hda : ((a.d : ℚ) + 1) ≠ 0 := by positivity
  have hdb : ((b.d : ℚ) + 1) ≠ 0 := by positivity
  have hpos : 1 ≤ (a.d + 1) * (b.d + 1) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  have hd : ((((a.d + 1) * (b.d + 1) - 1 : Nat) : ℚ) + 1) = ((a.d : ℚ) + 1) * ((b.d : ℚ) + 1) := by
    rw [Nat.cast_sub hpos]; push_cast; ring
  rw [hd]; push_cast; field_simp [hda, hdb]

theorem qrVal_sub (a b : OxI.QR) : qrVal (a.sub b) = qrVal a - qrVal b := by
  unfold OxI.QR.sub qrVal
  have hda : ((a.d : ℚ) + 1) ≠ 0 := by positivity
  have hdb : ((b.d : ℚ) + 1) ≠ 0 := by positivity
  have hpos : 1 ≤ (a.d + 1) * (b.d + 1) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  have hd : ((((a.d + 1) * (b.d + 1) - 1 : Nat) : ℚ) + 1) = ((a.d : ℚ) + 1) * ((b.d : ℚ) + 1) := by
    rw [Nat.cast_sub hpos]; push_cast; ring
  rw [hd]; push_cast; field_simp [hda, hdb]

theorem qrVal_mul (a b : OxI.QR) : qrVal (a.mul b) = qrVal a * qrVal b := by
  unfold OxI.QR.mul qrVal
  have hda : ((a.d : ℚ) + 1) ≠ 0 := by positivity
  have hdb : ((b.d : ℚ) + 1) ≠ 0 := by positivity
  have hpos : 1 ≤ (a.d + 1) * (b.d + 1) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  have hd : ((((a.d + 1) * (b.d + 1) - 1 : Nat) : ℚ) + 1) = ((a.d : ℚ) + 1) * ((b.d : ℚ) + 1) := by
    rw [Nat.cast_sub hpos]; push_cast; ring
  rw [hd]; push_cast; field_simp [hda, hdb]

theorem qrVal_inv {a : OxI.QR} (ha : a.n ≠ 0) : qrVal a.inv = (qrVal a)⁻¹ := by
  unfold OxI.QR.inv qrVal
  rw [ite_eq_right ha]
  have hna : 1 ≤ a.n.natAbs := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr ha)
  have hd : (((a.n.natAbs - 1 : Nat) : ℚ) + 1) = (a.n.natAbs : ℚ) := by
    rw [Nat.cast_sub hna]; push_cast; ring
  split_ifs with hlt
  · rw [hd]
    have hnat : (a.n.natAbs : ℚ) = -(a.n : ℚ) := by
      have hI : (a.n.natAbs : Int) = -a.n := Int.ofNat_natAbs_of_nonpos (le_of_lt hlt)
      calc (a.n.natAbs : ℚ) = ((a.n.natAbs : Int) : ℚ) := by simp
        _ = ((-a.n : Int) : ℚ) := by rw [hI]
        _ = -(a.n : ℚ) := by push_cast; rfl
    rw [hnat]; push_cast; field_simp
  · rw [hd]
    have hnat : (a.n.natAbs : ℚ) = (a.n : ℚ) := by
      have hI : (a.n.natAbs : Int) = a.n := Int.natAbs_of_nonneg (not_lt.mp hlt)
      calc (a.n.natAbs : ℚ) = ((a.n.natAbs : Int) : ℚ) := by simp
        _ = (a.n : ℚ) := by rw [hI]
    rw [hnat]; push_cast; field_simp

theorem qrVal_min (a b : OxI.QR) : qrVal (OxI.QR.min a b) = min (qrVal a) (qrVal b) := by
  unfold OxI.QR.min
  split_ifs with h
  · exact (min_eq_left ((qrVal_le a b).mp h)).symm
  · have hlt : qrVal b < qrVal a := by
      by_contra hge
      exact h ((qrVal_le a b).mpr (le_of_not_gt hge))
    exact (min_eq_right (le_of_lt hlt)).symm

theorem qrVal_max (a b : OxI.QR) : qrVal (OxI.QR.max a b) = max (qrVal a) (qrVal b) := by
  unfold OxI.QR.max
  split_ifs with h
  · exact (max_eq_right ((qrVal_le a b).mp h)).symm
  · have hlt : qrVal b < qrVal a := by
      by_contra hge
      exact h ((qrVal_le a b).mpr (le_of_not_gt hge))
    exact (max_eq_left (le_of_lt hlt)).symm

theorem qrMid_val (a b : OxI.QR) : qrVal (qrMid a b) = (qrVal a + qrVal b) / 2 := by
  unfold qrMid
  split_ifs with h
  · have hd : a.d = b.d := beq_iff_eq.mp h
    unfold qrVal; rw [hd]; push_cast
    have hne : ((b.d : ℚ) + 1) ≠ 0 := by positivity
    field_simp [hne]; ring
  · rw [qrVal_mul, qrVal_add, qrVal_dHalf]; ring

theorem qrRad_val (a b : OxI.QR) : qrVal (qrRad a b) = (qrVal b - qrVal a) / 2 := by
  unfold qrRad
  split_ifs with h
  · have hd : a.d = b.d := beq_iff_eq.mp h
    unfold qrVal; rw [hd]; push_cast
    have hne : ((b.d : ℚ) + 1) ≠ 0 := by positivity
    field_simp [hne]; ring
  · rw [qrVal_mul, qrVal_sub, qrVal_dHalf]; ring

/-- Direct real box membership on `CBox6` (`rfl`-equal to `NLI6.Box6.mem (tBox b)`). -/
def CBox6.mem (b : CBox6) (x : Fin 6 → ℝ) : Prop :=
  ∀ i : Fin 6, (qrVal (b.lo i) : ℝ) ≤ x i ∧ x i ≤ (qrVal (b.hi i) : ℝ)

theorem CBox6.mem_iff_qrVal (b : CBox6) (x : Fin 6 → ℝ) :
    b.mem x ↔ ∀ i : Fin 6, (qrVal (b.lo i) : ℝ) ≤ x i ∧ x i ≤ (qrVal (b.hi i) : ℝ) := Iff.rfl

theorem boxSubB_mem_cbox {bSub bSup : CBox6} (h : boxSubB bSub bSup = true)
    {x : Fin 6 → ℝ} (hx : bSub.mem x) : bSup.mem x := by
  intro i
  have h' := List.all_eq_true.mp h i (List.mem_finRange i)
  simp only [Bool.and_eq_true] at h'
  have hlo : (qrVal (bSup.lo i) : ℝ) ≤ (qrVal (bSub.lo i) : ℝ) := by
    exact_mod_cast (qrVal_le _ _).mp h'.1
  have hhi : (qrVal (bSub.hi i) : ℝ) ≤ (qrVal (bSup.hi i) : ℝ) := by
    exact_mod_cast (qrVal_le _ _).mp h'.2
  exact ⟨le_trans hlo (hx i).1, le_trans (hx i).2 hhi⟩

theorem cBoxPermSubB_sound {p : Fin 6 → Fin 6} {bSub bSup : CBox6}
    (h : cBoxPermSubB p bSub bSup = true) {i : Fin 6} :
    (qrVal (bSup.lo i) : ℝ) ≤ (qrVal (bSub.lo (p i)) : ℝ) ∧
    (qrVal (bSub.hi (p i)) : ℝ) ≤ (qrVal (bSup.hi i) : ℝ) := by
  have h' := List.all_eq_true.mp h i (List.mem_finRange i)
  simp only [Bool.and_eq_true] at h'
  exact ⟨by exact_mod_cast (qrVal_le _ _).mp h'.1, by exact_mod_cast (qrVal_le _ _).mp h'.2⟩

theorem ox_perm_subbox_pos_cbox {F : (Fin 6 → ℝ) → ℝ} (p : Fin 6 → Fin 6)
    (hF : ∀ x, F (fun i => x (p i)) = F x)
    {bSub bSup : CBox6} (hsub : cBoxPermSubB p bSub bSup = true)
    (hpos : ∀ x, bSup.mem x → 0 < F x) :
    ∀ x, bSub.mem x → 0 < F x := by
  intro x hx
  rw [← hF x]
  refine hpos (fun i => x (p i)) fun i => ?_
  obtain ⟨h1, h2⟩ := cBoxPermSubB_sound hsub (i := i)
  exact ⟨le_trans h1 (hx (p i)).1, le_trans (hx (p i)).2 h2⟩

/-- Real debt LHS for an `OxDebtCfg` (`oxGenF` with rational coefficients; `norm_num`-friendly &
`rfl`-equal to `qrVal`/`qrToQ`). -/
noncomputable def oxGenFCfg (cfg : OxDebtCfg) (y : Fin 6 → ℝ) : ℝ :=
  oxGenF (if cfg.gHalf then (1 / 2 : ℝ) else 1) (if cfg.hasBump then (1 : ℝ) else 0)
    ((((cfg.cB.n : ℚ) / ((cfg.cB.d : ℚ) + 1) : ℚ) : ℝ))
    ((((cfg.cA.n : ℚ) / ((cfg.cA.d : ℚ) + 1) : ℚ) : ℝ))
    ((((cfg.cBb.n : ℚ) / ((cfg.cBb.d : ℚ) + 1) : ℚ) : ℝ))
    ((((cfg.cC.n : ℚ) / ((cfg.cC.d : ℚ) + 1) : ℚ) : ℝ)) y

theorem cOxIdx1_eq : cOxIdx1 = oxIdx1 := by funext i; fin_cases i <;> rfl
theorem cOxIdx2_eq : cOxIdx2 = oxIdx2 := by funext i; fin_cases i <;> rfl
theorem cOxIdx3_eq : cOxIdx3 = oxIdx3 := by funext i; fin_cases i <;> rfl

/-! ## 2. Pure `OxI`-indexed fold & real-function evaluator -/

/-- `OxI.NNode`-indexed fold. -/
def FoldI {α : Type} {n : Nat} (step : List α → OxI.NNode n → Option α) :
    List (OxI.NNode n) → List α → Option (List α)
  | [], acc => some acc
  | nd :: ns, acc =>
    match step acc nd with
    | some x => FoldI step ns (x :: acc)
    | none => none

/-- Real-value of the two linear `gchi` constants. -/
noncomputable def gchi0R : ℝ := 4 * mm1 / Real.pi - 504 * (mm2 / Real.pi) / 13
/-- Linear coefficient of the edge-length cutoff in the real score formula. -/
noncomputable def gchi1R : ℝ := 200 * (mm2 / Real.pi) / 13

/-- Direct `OxI.NNode n`-indexed real-function step for tags `{0..7, 11}` (parameterized by
`lit7R`). -/
noncomputable def evalNodeFunI {n : Nat} (lit7R : Nat → Option ℝ)
    (prev : List ((Fin n → ℝ) → ℝ)) (nd : OxI.NNode n) : Option ((Fin n → ℝ) → ℝ) :=
  match nd.op with
  | 0 => some (fun _ => (qrVal nd.p0 : ℝ))
  | 1 => if h : nd.a < n then some (fun x => x ⟨nd.a, h⟩) else none
  | 2 => match OxI.idxGetG prev nd.a, OxI.idxGetG prev nd.b with
         | some A, some B => some (fun x => A x + B x)
         | _, _ => none
  | 3 => match OxI.idxGetG prev nd.a, OxI.idxGetG prev nd.b with
         | some A, some B => some (fun x => A x - B x)
         | _, _ => none
  | 4 => match OxI.idxGetG prev nd.a, OxI.idxGetG prev nd.b with
         | some A, some B => some (fun x => A x * B x)
         | _, _ => none
  | 5 => match OxI.idxGetG prev nd.a with
         | some A => some (fun x => (A x)⁻¹)
         | none => none
  | 6 => match OxI.idxGetG prev nd.a with
         | some A => some (fun x => Real.sqrt (A x))
         | none => none
  | 7 => match lit7R nd.a with
         | some c => some (fun _ => c)
         | none => none
  | 11 => match OxI.idxGetG prev nd.a with
          | some A => some (fun x => Real.arctan (A x))
          | none => none
  | _ => none

/-- The 6 Ox tag-7 real constants. -/
noncomputable def oxLit7R : Nat → Option ℝ
  | 0 => some (Real.pi / 2)
  | 1 => some (Real.pi / 4)
  | 2 => some (8 * mm1)
  | 3 => some (4 * mm1 / Real.pi)
  | 4 => some gchi0R
  | 5 => some gchi1R
  | _ => none

/-- Direct 6D Ox real-function step (`OxI.NNode 6`, zero `tNNode`). -/
noncomputable def evalOxFun6I (prev : List ((Fin 6 → ℝ) → ℝ)) (nd : OxI.NNode 6) :
    Option ((Fin 6 → ℝ) → ℝ) :=
  evalNodeFunI oxLit7R prev nd

/-! ## 2b. Compositional `FoldI` & `OxI.idxGetG` helpers -/

theorem fold_append {n : Nat} {β : Type} (step : List β → OxI.NNode n → Option β) :
    ∀ (l1 l2 : List (OxI.NNode n)) (acc : List β),
      FoldI step (l1 ++ l2) acc = (FoldI step l1 acc).bind (FoldI step l2)
  | [], _, _ => rfl
  | a :: l1, l2, acc => by
      simp only [List.cons_append, FoldI]
      cases step acc a with
      | none => rfl
      | some b => exact fold_append step l1 l2 (b :: acc)

private theorem nthOptI_append_left {β : Type} :
    ∀ (more acc : List β) (k : Nat), OxI.nthOptG (more ++ acc) (more.length + k) = OxI.nthOptG acc k
  | [], _, _ => by simp
  | _ :: ms, acc, k => by
      simp only [List.cons_append, List.length_cons, Nat.succ_add, OxI.nthOptG]
      exact nthOptI_append_left ms acc k

theorem idxGetI_append {β : Type} (more acc : List β) (a : Nat) (ha : a < acc.length) :
    OxI.idxGetG (more ++ acc) a = OxI.idxGetG acc a := by
  unfold OxI.idxGetG
  have heq : (more ++ acc).length - 1 - a = more.length + (acc.length - 1 - a) := by
    simp only [List.length_append]; omega
  rw [heq]
  exact nthOptI_append_left more acc (acc.length - 1 - a)

theorem idxGetI_cons_old {β : Type} (x : β) (acc : List β) (a : Nat) (ha : a < acc.length) :
    OxI.idxGetG (x :: acc) a = OxI.idxGetG acc a :=
  idxGetI_append [x] acc a ha

theorem idxGetI_cons_top {β : Type} (x : β) (acc : List β) :
    OxI.idxGetG (x :: acc) acc.length = some x := by
  unfold OxI.idxGetG
  have heq : (x :: acc).length - 1 - acc.length = 0 := by simp
  rw [heq]; rfl

theorem idxGetG_step {n : Nat} {β : Type} (step : List β → OxI.NNode n → Option β)
    (a : OxI.NNode n) (rest : List (OxI.NNode n))
    (acc : List β) (x : β) (h : step acc a = some x) :
    FoldI step (a :: rest) acc = FoldI step rest (x :: acc) := by
  simp only [FoldI, h]

theorem fold_cons_eq {n : Nat} {β : Type} {step : List β → OxI.NNode n → Option β}
    {a : OxI.NNode n} {rest : List (OxI.NNode n)} {acc acc' : List β} {x : β}
    (h1 : step acc a = some x) (h2 : FoldI step rest (x :: acc) = some acc') :
    FoldI step (a :: rest) acc = some acc' := by
  simp only [FoldI, h1, h2]

theorem fold_append_chain {n : Nat} {β : Type} {step : List β → OxI.NNode n → Option β}
    {l1 l2 : List (OxI.NNode n)} {a0 a1 a2 : List β}
    (h1 : FoldI step l1 a0 = some a1) (h2 : FoldI step l2 a1 = some a2) :
    FoldI step (l1 ++ l2) a0 = some a2 := by
  rw [fold_append, h1, Option.bind_some, h2]

theorem idxGetI_map {α β : Type} (f : α → β) (l : List α) (k : Nat) :
    OxI.idxGetG (l.map f) k = (OxI.idxGetG l k).map f := by
  unfold OxI.idxGetG
  simp only [List.length_map]
  generalize l.length - 1 - k = m
  induction l generalizing m with
  | nil => cases m <;> rfl
  | cons a rest ih =>
    cases m with
    | zero => rfl
    | succ m' => exact ih m'

/-! ## 3. Six Ox tag-7 constant bounds (pure Mathlib + `Gamma4Val`) -/

theorem pi_bounds_real :
    ((157079632679489661923 / 50000000000000000000 : ℚ) : ℝ) ≤ Real.pi ∧
    Real.pi ≤ ((314159265358979323847 / 100000000000000000000 : ℚ) : ℝ) := by
  have hlo := Real.pi_gt_d20
  have hhi := Real.pi_lt_d20
  constructor <;> (push_cast; linarith)

theorem sol0_bounds_real :
    ((551285596 / 1000000000 : ℚ) : ℝ) ≤ sol0 ∧
    sol0 ≤ ((551285600 / 1000000000 : ℚ) : ℝ) := by
  obtain ⟨h1, h2⟩ := g4v_sol0_bounds
  constructor <;> (push_cast; linarith)

private theorem sqrt8_bounds_real :
    (1414213562373 / 500000000000 : ℝ) ≤ Real.sqrt 8 ∧
    Real.sqrt 8 ≤ (2828427124747 / 1000000000000 : ℝ) := by
  constructor
  · rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  · rw [Real.sqrt_le_left (by norm_num)]; norm_num

private theorem sqrt2_bounds_real :
    (1414213562373 / 1000000000000 : ℝ) ≤ Real.sqrt 2 ∧
    Real.sqrt 2 ≤ (707106781187 / 500000000000 : ℝ) := by
  constructor
  · rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  · rw [Real.sqrt_le_left (by norm_num)]; norm_num

theorem mm1_bounds_real :
    (2024161663 / 2000000000 : ℝ) ≤ mm1 ∧
    mm1 ≤ (5060404461 / 5000000000 : ℝ) := by
  obtain ⟨hp1, hp2⟩ := pi_bounds_real
  obtain ⟨hs1, hs2⟩ := sol0_bounds_real
  obtain ⟨h81, h82⟩ := sqrt8_bounds_real
  push_cast at hp1 hp2 hs1 hs2
  have ht1 : (770329307 / 500000000 : ℝ) ≤ tau0 := by unfold tau0; linarith
  have ht2 : tau0 ≤ (308131739 / 200000000 : ℝ) := by unfold tau0; linarith
  have htpos : (0 : ℝ) < tau0 := by linarith
  unfold mm1
  constructor
  · rw [le_div_iff₀ htpos]; nlinarith
  · rw [div_le_iff₀ htpos]; nlinarith

theorem mm2_bounds_real :
    (127072521 / 5000000000 : ℝ) ≤ mm2 ∧
    mm2 ≤ (254145093 / 10000000000 : ℝ) := by
  obtain ⟨hp1, hp2⟩ := pi_bounds_real
  obtain ⟨hs1, hs2⟩ := sol0_bounds_real
  obtain ⟨h21, h22⟩ := sqrt2_bounds_real
  push_cast at hp1 hp2 hs1 hs2
  have ht1 : (770329307 / 500000000 : ℝ) ≤ tau0 := by unfold tau0; linarith
  have ht2 : tau0 ≤ (308131739 / 200000000 : ℝ) := by unfold tau0; linarith
  have h6tpos : (0 : ℝ) < 6 * tau0 := by linarith
  unfold mm2
  constructor
  · rw [le_div_iff₀ h6tpos]; nlinarith
  · rw [div_le_iff₀ h6tpos]; nlinarith

/-- Real membership in a `2^-96`-scaled `OxI.PQI` interval. -/
def pqiMem (I : OxI.PQI) (v : ℝ) : Prop :=
  (I.lo.n : ℝ) / (OxI.pS : ℝ) ≤ v ∧ v ≤ (I.hi.n : ℝ) / (OxI.pS : ℝ)

private theorem pqiMem_of_rat {I : OxI.PQI} {lo hi : ℚ} {v : ℝ}
    (hlo_v : (lo : ℝ) ≤ v) (hv_hi : v ≤ (hi : ℝ))
    (hlo : (I.lo.n : ℚ) / (OxI.pS : ℚ) ≤ lo)
    (hhi : hi ≤ (I.hi.n : ℚ) / (OxI.pS : ℚ)) : pqiMem I v := by
  have h1 : (I.lo.n : ℝ) / (OxI.pS : ℝ) ≤ (lo : ℝ) := by exact_mod_cast hlo
  have h2 : (hi : ℝ) ≤ (I.hi.n : ℝ) / (OxI.pS : ℝ) := by exact_mod_cast hhi
  exact ⟨le_trans h1 hlo_v, le_trans hv_hi h2⟩

theorem pqiMem_pPi2 : pqiMem pPi2 (Real.pi / 2) := by
  obtain ⟨hp1, hp2⟩ := pi_bounds_real
  refine pqiMem_of_rat (lo := 157079632679489661923 / 100000000000000000000)
    (hi := 314159265358979323847 / 200000000000000000000) ?_ ?_
    (by norm_num [pPi2, OxI.pS]) (by norm_num [pPi2, OxI.pS]) <;> (push_cast at hp1 hp2 ⊢; linarith)

theorem pqiMem_pPi4 : pqiMem pPi4 (Real.pi / 4) := by
  obtain ⟨hp1, hp2⟩ := pi_bounds_real
  refine pqiMem_of_rat (lo := 157079632679489661923 / 200000000000000000000)
    (hi := 314159265358979323847 / 400000000000000000000) ?_ ?_
    (by norm_num [pPi4, OxI.pS]) (by norm_num [pPi4, OxI.pS]) <;> (push_cast at hp1 hp2 ⊢; linarith)

theorem pqiMem_p8Mm1 : pqiMem p8Mm1 (8 * mm1) := by
  obtain ⟨h1, h2⟩ := mm1_bounds_real
  refine pqiMem_of_rat (lo := 2024161663 / 250000000) (hi := 5060404461 / 625000000) ?_ ?_
    (by norm_num [p8Mm1, OxI.pS]) (by norm_num [p8Mm1, OxI.pS]) <;> (push_cast; linarith)

theorem pqiMem_p4Mm1Pi : pqiMem p4Mm1Pi (4 * mm1 / Real.pi) := by
  obtain ⟨h1, h2⟩ := mm1_bounds_real
  obtain ⟨hp1, hp2⟩ := pi_bounds_real
  push_cast at hp1 hp2
  have hpi : (0 : ℝ) < Real.pi := by linarith
  refine pqiMem_of_rat (lo := 12886213371 / 10000000000) (hi := 2577242829 / 2000000000) ?_ ?_
    (by norm_num [p4Mm1Pi, OxI.pS]) (by norm_num [p4Mm1Pi, OxI.pS])
  · push_cast; rw [le_div_iff₀ hpi]; nlinarith
  · push_cast; rw [div_le_iff₀ hpi]; nlinarith

theorem pqiMem_pGchi0 : pqiMem pGchi0 gchi0R := by
  obtain ⟨hm1a, hm1b⟩ := mm1_bounds_real
  obtain ⟨hm2a, hm2b⟩ := mm2_bounds_real
  obtain ⟨hp1, hp2⟩ := pi_bounds_real
  push_cast at hp1 hp2
  have hpi : (0 : ℝ) < Real.pi := by linarith
  have h4a : (12886213371 / 10000000000 : ℝ) ≤ 4 * mm1 / Real.pi := by
    rw [le_div_iff₀ hpi]; nlinarith
  have h4b : 4 * mm1 / Real.pi ≤ (2577242829 / 2000000000 : ℝ) := by
    rw [div_le_iff₀ hpi]; nlinarith
  have hm2pa : (80896879 / 10000000000 : ℝ) ≤ mm2 / Real.pi := by
    rw [le_div_iff₀ hpi]; nlinarith
  have hm2pb : mm2 / Real.pi ≤ (632007 / 78125000 : ℝ) := by
    rw [div_le_iff₀ hpi]; nlinarith
  refine pqiMem_of_rat (lo := 126748738239 / 130000000000) (hi := 126748756869 / 130000000000) ?_ ?_
    (by norm_num [pGchi0, OxI.pS]) (by norm_num [pGchi0, OxI.pS]) <;>
    (push_cast; unfold gchi0R; linarith)

theorem pqiMem_pGchi1 : pqiMem pGchi1 gchi1R := by
  obtain ⟨hm2a, hm2b⟩ := mm2_bounds_real
  obtain ⟨hp1, hp2⟩ := pi_bounds_real
  push_cast at hp1 hp2
  have hpi : (0 : ℝ) < Real.pi := by linarith
  have hm2pa : (80896879 / 10000000000 : ℝ) ≤ mm2 / Real.pi := by
    rw [le_div_iff₀ hpi]; nlinarith
  have hm2pb : mm2 / Real.pi ≤ (632007 / 78125000 : ℝ) := by
    rw [div_le_iff₀ hpi]; nlinarith
  refine pqiMem_of_rat (lo := 80896879 / 650000000) (hi := 632007 / 5078125) ?_ ?_
    (by norm_num [pGchi1, OxI.pS]) (by norm_num [pGchi1, OxI.pS]) <;>
    (push_cast; unfold gchi1R; linarith)

/-! ## 4. Pure-Mathlib alternating-series `arctan` Horner polynomials -/

/-- `1 / (2k + 1)` over `ℚ`. -/
def atanCoefQ (k : Nat) : ℚ := 1 / (2 * k + 1)

/-- Horner form of `Σ_{j<m} (-1)^j u^j / (2(k+j)+1)` over `ℚ`. -/
def atanPolyQ (k : Nat) : Nat → ℚ → ℚ
  | 0, _ => 0
  | (m + 1), u => atanCoefQ k + (-u) * atanPolyQ (k + 1) m u

/-- Horner form of `Σ_{j<m} (-1)^j u^j / (2(k+j)+1)` over `ℝ`. -/
noncomputable def atanPolyR (k : Nat) : Nat → ℝ → ℝ
  | 0, _ => 0
  | (m + 1), u => (1 / (2 * (k : ℝ) + 1)) + (-u) * atanPolyR (k + 1) m u

theorem atanPolyQ_cast (k m : Nat) (u : ℚ) :
    (atanPolyQ k m u : ℝ) = atanPolyR k m (u : ℝ) := by
  induction m generalizing k with
  | zero => simp [atanPolyQ, atanPolyR]
  | succ m ih =>
    simp only [atanPolyQ, atanPolyR, atanCoefQ]
    push_cast
    rw [ih (k + 1)]

theorem atanPolyR_closed :
    ∀ (k m : Nat) (u : ℝ),
      atanPolyR k m u = (Finset.range m).sum (fun j => (-1 : ℝ) ^ j * u ^ j / (2 * ((k + j : Nat) :
        ℝ) + 1)) := by
  intro k m
  induction m generalizing k with
  | zero => intro u; simp [atanPolyR]
  | succ m ih =>
    intro u
    rw [atanPolyR, ih (k + 1) u, Finset.sum_range_succ', Finset.mul_sum]
    have h0 : (-1 : ℝ) ^ 0 * u ^ 0 / (2 * ((k + 0 : Nat) : ℝ) + 1) = 1 / (2 * (k : ℝ) + 1) := by
      simp
    rw [h0, add_comm (1 / (2 * (k : ℝ) + 1)), add_left_inj]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hpow1 : (-1 : ℝ) ^ (j + 1) = (-1 : ℝ) * (-1 : ℝ) ^ j := by rw [pow_succ']
    have hpow2 : u ^ (j + 1) = u * u ^ j := by rw [pow_succ']
    have hkj : k + (j + 1) = (k + 1) + j := by omega
    rw [hpow1, hpow2, hkj]
    ring

private theorem hasDerivAt_atanPolySum (m : Nat) (x : ℝ) :
    HasDerivAt (fun t : ℝ => (Finset.range m).sum (fun j => (-1 : ℝ) ^ j * t ^ (2 * j + 1) / (2 * (j
      : ℝ) + 1)))
      ((Finset.range m).sum (fun j => (-1 : ℝ) ^ j * x ^ (2 * j))) x := by
  have hterm : ∀ j ∈ Finset.range m,
      HasDerivAt (fun t : ℝ => (-1 : ℝ) ^ j * t ^ (2 * j + 1) / (2 * (j : ℝ) + 1))
        ((-1 : ℝ) ^ j * x ^ (2 * j)) x := by
    intro j _
    have hp : HasDerivAt (fun t : ℝ => t ^ (2 * j + 1)) (((2 * j + 1 : Nat) : ℝ) * x ^ (2 * j)) x :=
      by
      simpa [Nat.add_sub_cancel] using hasDerivAt_pow (2 * j + 1) x
    have h1 := (hp.const_mul ((-1 : ℝ) ^ j)).div_const (2 * (j : ℝ) + 1)
    refine h1.congr_deriv ?_
    have hne : (2 * (j : ℝ) + 1) ≠ 0 := by positivity
    push_cast
    field_simp [hne]
  simpa using HasDerivAt.fun_sum hterm

private theorem geom_alt_sum (m : Nat) (x : ℝ) :
    (1 + x ^ 2) * (Finset.range m).sum (fun j => (-1 : ℝ) ^ j * x ^ (2 * j)) =
      1 - (-1 : ℝ) ^ m * x ^ (2 * m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    have h1 : (-1 : ℝ) ^ (m + 1) = -((-1 : ℝ) ^ m) := by rw [pow_succ]; ring
    have h2 : x ^ (2 * (m + 1)) = x ^ 2 * x ^ (2 * m) := by
      rw [show 2 * (m + 1) = 2 + 2 * m by omega, pow_add]
    rw [h1, h2]; ring

/-- For all `0 ≤ x`, the order-19 alternating Taylor polynomial lies below `arctan x`. -/
theorem atanPoly10_le_arctan {x : ℝ} (hx : 0 ≤ x) :
    x * atanPolyR 0 10 (x * x) ≤ Real.arctan x := by
  let S : ℝ → ℝ := fun t => (Finset.range 10).sum (fun j => (-1 : ℝ) ^ j * t ^ (2 * j + 1) / (2 * (j
    : ℝ) + 1))
  have hSeq : ∀ t : ℝ, t * atanPolyR 0 10 (t * t) = S t := by
    intro t
    rw [atanPolyR_closed, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hp : t * (t * t) ^ j = t ^ (2 * j + 1) := by
      rw [← pow_two, ← pow_mul, pow_succ']
    simp only [Nat.zero_add]
    rw [← mul_div_assoc, ← mul_assoc, mul_comm t ((-1 : ℝ) ^ j), mul_assoc, hp]
  rw [hSeq x]
  have hd : ∀ t : ℝ, HasDerivAt (fun s => Real.arctan s - S s)
      (t ^ 20 / (1 + t ^ 2)) t := by
    intro t
    have h1 := (Real.hasDerivAt_arctan t).sub (hasDerivAt_atanPolySum 10 t)
    refine h1.congr_deriv ?_
    have hpos : (1 + t ^ 2 : ℝ) ≠ 0 := by positivity
    have hsum := geom_alt_sum 10 t
    norm_num at hsum
    field_simp [hpos]
    linarith
  have hmono : MonotoneOn (fun s => Real.arctan s - S s) (Set.Icc 0 x) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 x)
    · intro t _; exact (hd t).continuousAt.continuousWithinAt
    · intro t _; exact (hd t).differentiableAt.differentiableWithinAt
    · intro t _
      rw [(hd t).deriv]
      positivity
  have h0 : (fun s => Real.arctan s - S s) 0 = 0 := by
    simp [S]
  have hle := hmono ⟨le_rfl, hx⟩ ⟨hx, le_rfl⟩ hx
  rw [h0] at hle
  linarith

/-- For all `0 ≤ x`, `arctan x` lies below the order-17 alternating Taylor polynomial. -/
theorem arctan_le_atanPoly9 {x : ℝ} (hx : 0 ≤ x) :
    Real.arctan x ≤ x * atanPolyR 0 9 (x * x) := by
  let S : ℝ → ℝ := fun t => (Finset.range 9).sum (fun j => (-1 : ℝ) ^ j * t ^ (2 * j + 1) / (2 * (j
    : ℝ) + 1))
  have hSeq : ∀ t : ℝ, t * atanPolyR 0 9 (t * t) = S t := by
    intro t
    rw [atanPolyR_closed, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hp : t * (t * t) ^ j = t ^ (2 * j + 1) := by
      rw [← pow_two, ← pow_mul, pow_succ']
    simp only [Nat.zero_add]
    rw [← mul_div_assoc, ← mul_assoc, mul_comm t ((-1 : ℝ) ^ j), mul_assoc, hp]
  rw [hSeq x]
  have hd : ∀ t : ℝ, HasDerivAt (fun s => S s - Real.arctan s)
      (t ^ 18 / (1 + t ^ 2)) t := by
    intro t
    have h1 := (hasDerivAt_atanPolySum 9 t).sub (Real.hasDerivAt_arctan t)
    refine h1.congr_deriv ?_
    have hpos : (1 + t ^ 2 : ℝ) ≠ 0 := by positivity
    have hsum := geom_alt_sum 9 t
    norm_num at hsum
    field_simp [hpos]
    linarith [mul_comm (1 + t ^ 2) (∑ x ∈ Finset.range 9, (-1 : ℝ) ^ x * t ^ (2 * x))]
  have hmono : MonotoneOn (fun s => S s - Real.arctan s) (Set.Icc 0 x) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 x)
    · intro t _; exact (hd t).continuousAt.continuousWithinAt
    · intro t _; exact (hd t).differentiableAt.differentiableWithinAt
    · intro t _
      rw [(hd t).deriv]
      positivity
  have h0 : (fun s => S s - Real.arctan s) 0 = 0 := by
    simp [S]
  have hle := hmono ⟨le_rfl, hx⟩ ⟨hx, le_rfl⟩ hx
  rw [h0] at hle
  linarith

end Kepler.Nli.Engines.OxCompact
