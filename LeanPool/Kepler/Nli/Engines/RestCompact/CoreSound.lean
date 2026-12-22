/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
module

public import LeanPool.Kepler.Nli.Engines.RestCompact.Core
public import LeanPool.Kepler.Nli.Engines.RestCompact.CornerGuardSound
public import LeanPool.Kepler.Nli.Engines.LpCompact.BridgesBase

/-!
# Core Sound

Kepler.Nli.Engines.RestCompact.CoreSound — Mathlib-side Soundness for `RestCompact.Core`.

Proves:
1. `InvPosCond`, `SymInvariant`, `SymInvariantOn`, `RestTreeGoal`, `RestTreeActive`,
   `restTreeNoMonoConcave`.
2. Shared DAG block fold soundness (`fold_restDx4Block`, `fold_restDihFromDx4Block`,
   `fold_restUpsBlock`) and `fold_mkCosDihCmpNodes`.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/

@[expose] public section

namespace Kepler.Nli.Engines.RestCompact

open OxI (idxGetG nthOptG)
open Kepler.Text
open Kepler.Nli.Engines.OxCompact (qrToQ qrToQ_def FoldI evalOxFun evalOxFunI fold_append
  idxGetG_append idxGetG_cons_old idxGetG_cons_top fold_cons_eq fold_append_chain deltaXY
  mk2 mkc mks cOxIdx1 cOxIdx2 cOxIdx3)
open Kepler.Nli.Engines.LpCompact (arctan_shift_hi opaque_fn)


/-! ## 1. `InvPosCond` & Symmetry Invariance -/

/-- Unconditional positivity of all `inv` (`op = 5`) node inputs in a folded real trace. -/
def InvPosCond (nodes : List (OxI.NNode 6)) (outF : List ((Fin 6 → ℝ) → ℝ)) (x : Fin 6 → ℝ) : Prop
  :=
  ∀ nd ∈ nodes, nd.op = 5 → ∀ f, idxGetG outF nd.a = some f → 0 < f x

/-- Real-valued action of a permutation `p : Fin 6 → Fin 6` on `x : Fin 6 → ℝ`. -/
def permAct (p : Fin 6 → Fin 6) (x : Fin 6 → ℝ) : Fin 6 → ℝ :=
  fun i => x (p i)

/-- Predicate invariance under `symGrp : SymGroupKind`. -/
def SymInvariant (symGrp : SymGroupKind) (P : (Fin 6 → ℝ) → Prop) : Prop :=
  match symGrp with
  | .id => True
  | .v4 =>
      (∀ x, P (permAct cOxIdx1 x) → P x) ∧
      (∀ x, P (permAct cOxIdx2 x) → P x) ∧
      (∀ x, P (permAct cOxIdx3 x) → P x)
  | .z2_12_45 => ∀ x, P (permAct cOxIdx1 x) → P x
  | .z2_14_25 => ∀ x, P (permAct cOxIdx2 x) → P x
  | .z2_15_24 => ∀ x, P (permAct cOxIdx3 x) → P x

/-- Domain-restricted predicate invariance under `symGrp : SymGroupKind`:
both `x` and `permAct p x` are guaranteed to lie in `Dom`. -/
def SymInvariantOn (symGrp : SymGroupKind) (Dom : (Fin 6 → ℝ) → Prop) (P : (Fin 6 → ℝ) → Prop) :
  Prop :=
  match symGrp with
  | .id => True
  | .v4 =>
      (∀ x, Dom x → Dom (permAct cOxIdx1 x) → P (permAct cOxIdx1 x) → P x) ∧
      (∀ x, Dom x → Dom (permAct cOxIdx2 x) → P (permAct cOxIdx2 x) → P x) ∧
      (∀ x, Dom x → Dom (permAct cOxIdx3 x) → P (permAct cOxIdx3 x) → P x)
  | .z2_12_45 => ∀ x, Dom x → Dom (permAct cOxIdx1 x) → P (permAct cOxIdx1 x) → P x
  | .z2_14_25 => ∀ x, Dom x → Dom (permAct cOxIdx2 x) → P (permAct cOxIdx2 x) → P x
  | .z2_15_24 => ∀ x, Dom x → Dom (permAct cOxIdx3 x) → P (permAct cOxIdx3 x) → P x

theorem SymInvariant.toOn {symGrp : SymGroupKind} {Dom P : (Fin 6 → ℝ) → Prop}
    (h : SymInvariant symGrp P) : SymInvariantOn symGrp Dom P := by
  cases symGrp with
  | id => trivial
  | v4 => exact ⟨fun x _ _ hp => h.1 x hp, fun x _ _ hp => h.2.1 x hp, fun x _ _ hp => h.2.2 x hp⟩
  | z2_12_45 => exact fun x _ _ hp => h x hp
  | z2_14_25 => exact fun x _ _ hp => h x hp
  | z2_15_24 => exact fun x _ _ hp => h x hp


/-- Target disjunction certified by `checkRestTree`:
either some `F ∈ Fs` is positive, or some allowed corner guard holds, or some allowed order guard
holds. -/
def RestTreeGoal (Fs : List ((Fin 6 → ℝ) → ℝ))
    (cgs : List CornerGuardKind) (ords : List (Fin 6 × Fin 6)) (x : Fin 6 → ℝ) : Prop :=
  (∃ F ∈ Fs, 0 < F x) ∨ (∃ cg ∈ cgs, cornerGuardProp cg x) ∨ (∃ p ∈ ords, x p.1 < x p.2)

/-- Active condition: none of the corner or order guards hold at `x`. -/
def RestTreeActive (cgs : List CornerGuardKind) (ords : List (Fin 6 × Fin 6)) (x : Fin 6 → ℝ) : Prop
  :=
  (∀ cg ∈ cgs, ¬ cornerGuardProp cg x) ∧ (∀ p ∈ ords, ¬ (x p.1 < x p.2))

/-- Returns `true` iff `t` contains neither `monoPin` nor `concaveSplit` nodes. -/
def restTreeNoMonoConcave : RestTree → Bool
  | .monoPin _ _ _ _ _ => false
  | .concaveSplit _ _ _ _ _ => false
  | .bisect _ _ l r => restTreeNoMonoConcave l && restTreeNoMonoConcave r
  | .v4Split t0 t1 t2 t3 t4 t5 t6 =>
      restTreeNoMonoConcave t0 && restTreeNoMonoConcave t1 && restTreeNoMonoConcave t2 &&
      restTreeNoMonoConcave t3 && restTreeNoMonoConcave t4 && restTreeNoMonoConcave t5 &&
      restTreeNoMonoConcave t6
  | .z2Split _ a b c => restTreeNoMonoConcave a && restTreeNoMonoConcave b && restTreeNoMonoConcave
    c
  | _ => true


/-! ## 3. Shared DAG Block Fold Helpers (`restDx4Block`, `restDihFromDx4Block`, `restUpsBlock`,
`restPreludeNodes`) -/

/-- `Real.sqrt (4 * (y * y) * D) = 2 * y * Real.sqrt D` for `0 < y`, `0 ≤ D`. -/
theorem sqrt_4_mul_sq_mul {y D : ℝ} (hy : 0 < y) (_hD : 0 ≤ D) :
    Real.sqrt (4 * (y * y) * D) = 2 * y * Real.sqrt D := by
  rw [show 4 * (y * y) * D = (2 * y) ^ 2 * D by ring, Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq (by linarith)]

/-- `shift_lo` identity: `pi/4 + atan((t + 1)/(1 - t)) = pi/2 + atan(t)` for `t < 1`. -/
theorem arctan_shift_lo {t : ℝ} (ht : t < 1) :
    Real.pi / 4 + Real.arctan ((t + 1) * (1 - t)⁻¹) = Real.pi / 2 + Real.arctan t := by
  have h := Real.arctan_add (x := t) (y := 1) (by linarith)
  rw [Real.arctan_one] at h
  have harg : (t + 1) * (1 - t)⁻¹ = (t + 1) / (1 - t * 1) := by
    rw [div_eq_mul_inv]; congr 1; ring
  rw [harg, ← h]; ring

theorem get_head_ox (f : (Fin 6 → ℝ) → ℝ) (q acc : List ((Fin 6 → ℝ) → ℝ))
    {m : List ((Fin 6 → ℝ) → ℝ)} (hm : m = f :: q := by rfl) :
    idxGetG (m ++ acc) (acc.length + q.length) = some f := by
  subst hm
  rw [List.cons_append, show acc.length + q.length = (q ++ acc).length by simp [Nat.add_comm],
      idxGetG_cons_top]

theorem get_in_m_ox (p q acc : List ((Fin 6 → ℝ) → ℝ)) (f : (Fin 6 → ℝ) → ℝ)
    {m : List ((Fin 6 → ℝ) → ℝ)} (hm : m = p ++ f :: q := by rfl) :
    idxGetG (m ++ acc) (acc.length + q.length) = some f := by
  subst hm
  induction p with
  | nil => simp only [List.nil_append]; exact get_head_ox f q acc
  | cons a ps ih =>
    simp only [List.cons_append]
    rw [idxGetG_cons_old _ _ _ (by simp [List.length_append]; omega)]
    exact ih

theorem fold_restDx4Block (acc : List ((Fin 6 → ℝ) → ℝ))
    {x1 x2 x3 x4 x5 x6 sIdx c2Idx c3Idx : Nat}
    {f1 f2 f3 f4 f5 f6 fS : (Fin 6 → ℝ) → ℝ}
    (h1 : idxGetG acc x1 = some f1) (h2 : idxGetG acc x2 = some f2)
    (h3 : idxGetG acc x3 = some f3) (h4 : idxGetG acc x4 = some f4)
    (h5 : idxGetG acc x5 = some f5) (h6 : idxGetG acc x6 = some f6)
    (hS : idxGetG acc sIdx = some fS)
    (hc2 : idxGetG acc c2Idx = some (fun _ => (2 : ℝ)))
    (hc3 : idxGetG acc c3Idx = some (fun _ => (3 : ℝ)))
    (hl1 : x1 < acc.length) (hl2 : x2 < acc.length) (_hl3 : x3 < acc.length)
    (hl4 : x4 < acc.length) (_hl5 : x5 < acc.length) (hl6 : x6 < acc.length)
    (hlS : sIdx < acc.length) (hlc2 : c2Idx < acc.length) (hlc3 : c3Idx < acc.length) :
    ∃ (fdx : (Fin 6 → ℝ) → ℝ) (more : List ((Fin 6 → ℝ) → ℝ)),
      FoldI evalOxFunI (restDx4Block x1 x2 x3 x4 x5 x6 sIdx c2Idx c3Idx acc.length) acc =
        some (fdx :: more ++ acc) ∧
      (fdx :: more).length = 9 ∧
      (∀ x, fS x = f1 x + f2 x + f3 x + f4 x + f5 x + f6 x →
        fdx x = deltaX4 (f1 x) (f2 x) (f3 x) (f4 x) (f5 x) (f6 x)) := by
  set base := acc.length
  obtain ⟨n0, h0⟩ := opaque_fn (fun x => f5 x - f3 x)
  obtain ⟨n1, h1'⟩ := opaque_fn (fun x => f2 x - f6 x)
  obtain ⟨n2, h2'⟩ := opaque_fn (fun x => n0 x * n1 x)
  obtain ⟨n3, h3'⟩ := opaque_fn (fun x => f1 x * (2 : ℝ))
  obtain ⟨n4, h4'⟩ := opaque_fn (fun x => fS x - n3 x)
  obtain ⟨n5, h5'⟩ := opaque_fn (fun x => f4 x * (3 : ℝ))
  obtain ⟨n6, h6'⟩ := opaque_fn (fun x => n4 x - n5 x)
  obtain ⟨n7, h7'⟩ := opaque_fn (fun x => f1 x * n6 x)
  obtain ⟨n8, h8'⟩ := opaque_fn (fun x => n2 x + n7 x)
  have go : ∀ (m : List ((Fin 6 → ℝ) → ℝ)) (idx : Nat), idx < base →
      idxGetG (m ++ acc) idx = idxGetG acc idx := fun m idx hi => idxGetG_append m acc idx hi
  have s0 : evalOxFunI acc (mk2 3 x5 x3) = some n0 := by
    simp only [evalOxFunI, evalOxFun, mk2]; rw [h5, h3, h0]
  have s1 : evalOxFunI ([n0] ++ acc) (mk2 3 x2 x6) = some n1 := by
    simp only [evalOxFunI, evalOxFun, mk2]; rw [go _ x2 hl2, h2, go _ x6 hl6, h6, h1']
  have s2 : evalOxFunI ([n1, n0] ++ acc) (mk2 4 base (base + 1)) = some n2 := by
    simp only [evalOxFunI, evalOxFun, mk2]
    rw [show base + 1 = acc.length + [n0].length from by simp [base], get_head_ox n1 [n0] acc,
        show base = acc.length + [].length from by simp [base], get_in_m_ox [n1] [] acc n0, h2']
  have s3 : evalOxFunI ([n2, n1, n0] ++ acc) (mk2 4 x1 c2Idx) = some n3 := by
    simp only [evalOxFunI, evalOxFun, mk2]; rw [go _ x1 hl1, h1, go _ c2Idx hlc2, hc2, h3']
  have s4 : evalOxFunI ([n3, n2, n1, n0] ++ acc) (mk2 3 sIdx (base + 3)) = some n4 := by
    simp only [evalOxFunI, evalOxFun, mk2]
    rw [go _ sIdx hlS, hS, show base + 3 = acc.length + [n2, n1, n0].length from by simp [base],
        get_head_ox n3 _ acc, h4']
  have s5 : evalOxFunI ([n4, n3, n2, n1, n0] ++ acc) (mk2 4 x4 c3Idx) = some n5 := by
    simp only [evalOxFunI, evalOxFun, mk2]; rw [go _ x4 hl4, h4, go _ c3Idx hlc3, hc3, h5']
  have s6 : evalOxFunI ([n5, n4, n3, n2, n1, n0] ++ acc) (mk2 3 (base + 4) (base + 5)) = some n6 :=
    by
    simp only [evalOxFunI, evalOxFun, mk2]
    rw [show base + 4 = acc.length + [n3, n2, n1, n0].length from by simp [base],
        get_in_m_ox [n5] [n3, n2, n1, n0] acc n4,
        show base + 5 = acc.length + [n4, n3, n2, n1, n0].length from by simp [base],
        get_head_ox n5 _ acc, h6']
  have s7 : evalOxFunI ([n6, n5, n4, n3, n2, n1, n0] ++ acc) (mk2 4 x1 (base + 6)) = some n7 := by
    simp only [evalOxFunI, evalOxFun, mk2]
    rw [go _ x1 hl1, h1, show base + 6 = acc.length + [n5, n4, n3, n2, n1, n0].length from by simp
      [base],
        get_head_ox n6 _ acc, h7']
  have s8 : evalOxFunI ([n7, n6, n5, n4, n3, n2, n1, n0] ++ acc) (mk2 2 (base + 2) (base + 7)) =
    some n8 := by
    simp only [evalOxFunI, evalOxFun, mk2]
    rw [show base + 2 = acc.length + [n1, n0].length from by simp [base],
        get_in_m_ox [n7, n6, n5, n4, n3] [n1, n0] acc n2,
        show base + 7 = acc.length + [n6, n5, n4, n3, n2, n1, n0].length from by simp [base],
        get_head_ox n7 _ acc, h8']
  refine ⟨n8, [n7, n6, n5, n4, n3, n2, n1, n0],
    fold_cons_eq s0 (fold_cons_eq s1 (fold_cons_eq s2 (fold_cons_eq s3 (fold_cons_eq s4
      (fold_cons_eq s5 (fold_cons_eq s6 (fold_cons_eq s7 (fold_cons_eq s8 rfl)))))))), rfl, ?_⟩
  intro x hSx
  simp only [h8', h7', h6', h5', h4', h3', h2', h1', h0, hSx]
  unfold deltaX4; ring

/-- Generic fold soundness of `restDihFromDx4Block` for ALL 3 Möbius modes `sm = 0, 1, 2`,
discharging `t < 1` (`sm = 1`) and `-1 < t` (`sm = 2`) UNCONDITIONALLY from `InvPosCond`! -/
theorem fold_restDihFromDx4Block (acc : List ((Fin 6 → ℝ) → ℝ))
    {yEdge dx4Idx twoSD c0 c1 pPi2 pPi4 sm : Nat}
    {fY fDx f2SD : (Fin 6 → ℝ) → ℝ}
    (hY : idxGetG acc yEdge = some fY) (hDx : idxGetG acc dx4Idx = some fDx)
    (h2SD : idxGetG acc twoSD = some f2SD)
    (hc0 : idxGetG acc c0 = some (fun _ => (0 : ℝ)))
    (hc1 : idxGetG acc c1 = some (fun _ => (1 : ℝ)))
    (hPi2 : idxGetG acc pPi2 = some (fun _ => Real.pi / 2))
    (hPi4 : idxGetG acc pPi4 = some (fun _ => Real.pi / 4))
    (hlY : yEdge < acc.length) (_hlDx : dx4Idx < acc.length) (hl2SD : twoSD < acc.length)
    (_hlc0 : c0 < acc.length) (hlc1 : c1 < acc.length)
    (hlPi2 : pPi2 < acc.length) (hlPi4 : pPi4 < acc.length) :
    ∃ (fdih : (Fin 6 → ℝ) → ℝ) (more : List ((Fin 6 → ℝ) → ℝ)),
      FoldI evalOxFunI (restDihFromDx4Block yEdge dx4Idx twoSD c0 c1 pPi2 pPi4 sm acc.length) acc =
        some (fdih :: more ++ acc) ∧
      (fdih :: more).length = (restDihFromDx4Block yEdge dx4Idx twoSD c0 c1 pPi2 pPi4 sm
        acc.length).length ∧
      (∀ (tail : List ((Fin 6 → ℝ) → ℝ)) (x : Fin 6 → ℝ),
        (∀ nd ∈ restDihFromDx4Block yEdge dx4Idx twoSD c0 c1 pPi2 pPi4 sm acc.length, nd.op = 5 →
          ∀ f, idxGetG (tail ++ (fdih :: more ++ acc)) nd.a = some f → 0 < f x) →
        fdih x = Real.pi / 2 + Real.arctan (-(fDx x) * (fY x * f2SD x)⁻¹)) := by
  set base := acc.length
  obtain ⟨n0, h0⟩ := opaque_fn (fun x => (0 : ℝ) - fDx x)
  obtain ⟨n1, h1⟩ := opaque_fn (fun x => fY x * f2SD x)
  obtain ⟨n2, h2⟩ := opaque_fn (fun x => (n1 x)⁻¹)
  obtain ⟨n3, h3⟩ := opaque_fn (fun x => n0 x * n2 x)
  set coreOut : List ((Fin 6 → ℝ) → ℝ) := [n3, n2, n1, n0]
  have go : ∀ (m : List ((Fin 6 → ℝ) → ℝ)) (idx : Nat), idx < base →
      idxGetG (m ++ acc) idx = idxGetG acc idx := fun m idx hi => idxGetG_append m acc idx hi
  have hcore : FoldI evalOxFunI
      [mk2 3 c0 dx4Idx, mk2 4 yEdge twoSD, mk2 5 (base + 1) 0, mk2 4 base (base + 2)] acc =
      some (coreOut ++ acc) := by
    have s0 : evalOxFunI acc (mk2 3 c0 dx4Idx) = some n0 := by
      simp only [evalOxFunI, evalOxFun, mk2]; rw [hc0, hDx, h0]
    have s1 : evalOxFunI ([n0] ++ acc) (mk2 4 yEdge twoSD) = some n1 := by
      simp only [evalOxFunI, evalOxFun, mk2]; rw [go _ yEdge hlY, hY, go _ twoSD hl2SD, h2SD, h1]
    have s2 : evalOxFunI ([n1, n0] ++ acc) (mk2 5 (base + 1) 0) = some n2 := by
      simp only [evalOxFunI, evalOxFun, mk2]
      rw [show base + 1 = acc.length + [n0].length from by simp [base], get_head_ox n1 _ acc, h2]
    have s3 : evalOxFunI ([n2, n1, n0] ++ acc) (mk2 4 base (base + 2)) = some n3 := by
      simp only [evalOxFunI, evalOxFun, mk2]
      rw [show base + 2 = acc.length + [n1, n0].length from by simp [base], get_head_ox n2 _ acc,
          show base = acc.length + [].length from by simp [base], get_in_m_ox [n2, n1] [] acc n0,
            h3]
    exact fold_cons_eq s0 (fold_cons_eq s1 (fold_cons_eq s2 (fold_cons_eq s3 rfl)))
  have get_n3 : idxGetG (coreOut ++ acc) (base + 3) = some n3 := by
    rw [show base + 3 = acc.length + [n2, n1, n0].length from by simp [base]]
    exact get_head_ox n3 _ acc
  have hn3_eq : ∀ x, n3 x = -(fDx x) * (fY x * f2SD x)⁻¹ := fun x => by
    simp only [h3, h2, h1, h0, zero_sub]
  unfold restDihFromDx4Block
  by_cases hsm0 : (sm == 0) = true
  · simp only [hsm0, ↓reduceIte, fold_append, hcore, Option.bind_some]
    obtain ⟨n4, h4⟩ := opaque_fn (fun x => Real.arctan (n3 x))
    obtain ⟨n5, h5⟩ := opaque_fn (fun x => Real.pi / 2 + n4 x)
    have s4 : evalOxFunI (coreOut ++ acc) (mk2 11 (base + 3) 0) = some n4 := by
      simp only [evalOxFunI, evalOxFun, mk2]; rw [get_n3, h4]
    have s5 : evalOxFunI ((n4 :: coreOut) ++ acc) (mk2 2 pPi2 (base + 4)) = some n5 := by
      simp only [evalOxFunI, evalOxFun, mk2]
      rw [go _ pPi2 hlPi2, hPi2, show base + 4 = acc.length + coreOut.length from by simp [base,
        coreOut],
          get_head_ox n4 coreOut acc, h5]
    refine ⟨n5, n4 :: coreOut, fold_cons_eq s4 (fold_cons_eq s5 rfl), rfl, fun _ x _ => ?_⟩
    simp only [h5, h4, hn3_eq]
  · simp only [hsm0, Bool.false_eq_true, ↓reduceIte]
    by_cases hsm1 : (sm == 1) = true
    · simp only [hsm1, ↓reduceIte, fold_append, hcore, Option.bind_some]
      obtain ⟨n4, h4⟩ := opaque_fn (fun x => n3 x + (1 : ℝ))
      obtain ⟨n5, h5⟩ := opaque_fn (fun x => (1 : ℝ) - n3 x)
      obtain ⟨n6, h6⟩ := opaque_fn (fun x => (n5 x)⁻¹)
      obtain ⟨n7, h7⟩ := opaque_fn (fun x => n4 x * n6 x)
      obtain ⟨n8, h8⟩ := opaque_fn (fun x => Real.arctan (n7 x))
      obtain ⟨n9, h9⟩ := opaque_fn (fun x => Real.pi / 4 + n8 x)
      have s4 : evalOxFunI (coreOut ++ acc) (mk2 2 (base + 3) c1) = some n4 := by
        simp only [evalOxFunI, evalOxFun, mk2]; rw [get_n3, go _ c1 hlc1, hc1, h4]
      have s5 : evalOxFunI ((n4 :: coreOut) ++ acc) (mk2 3 c1 (base + 3)) = some n5 := by
        simp only [evalOxFunI, evalOxFun, mk2]
        rw [go _ c1 hlc1, hc1, List.cons_append, idxGetG_cons_old _ _ _ (by simp [coreOut, base]),
          get_n3, h5]
      have s6 : evalOxFunI (([n5, n4] ++ coreOut) ++ acc) (mk2 5 (base + 5) 0) = some n6 := by
        simp only [evalOxFunI, evalOxFun, mk2]
        rw [show base + 5 = acc.length + (n4 :: coreOut).length from by simp [base, coreOut],
            get_head_ox n5 _ acc, h6]
      have s7 : evalOxFunI (([n6, n5, n4] ++ coreOut) ++ acc) (mk2 4 (base + 4) (base + 6)) = some
        n7 := by
        simp only [evalOxFunI, evalOxFun, mk2]
        rw [show base + 4 = acc.length + coreOut.length from by simp [base, coreOut],
            get_in_m_ox [n6, n5] coreOut acc n4,
            show base + 6 = acc.length + ([n5, n4] ++ coreOut).length from by simp [base, coreOut],
            get_head_ox n6 _ acc, h7]
      have s8 : evalOxFunI (([n7, n6, n5, n4] ++ coreOut) ++ acc) (mk2 11 (base + 7) 0) = some n8 :=
        by
        simp only [evalOxFunI, evalOxFun, mk2]
        rw [show base + 7 = acc.length + ([n6, n5, n4] ++ coreOut).length from by simp [base,
          coreOut],
            get_head_ox n7 _ acc, h8]
      have s9 : evalOxFunI (([n8, n7, n6, n5, n4] ++ coreOut) ++ acc) (mk2 2 pPi4 (base + 8)) = some
        n9 := by
        simp only [evalOxFunI, evalOxFun, mk2]
        rw [go _ pPi4 hlPi4, hPi4,
            show base + 8 = acc.length + ([n7, n6, n5, n4] ++ coreOut).length from by simp [base,
              coreOut],
            get_head_ox n8 _ acc, h9]
      refine ⟨n9, [n8, n7, n6, n5, n4] ++ coreOut,
        fold_cons_eq s4 (fold_cons_eq s5 (fold_cons_eq s6 (fold_cons_eq s7 (fold_cons_eq s8
          (fold_cons_eq s9 rfl))))),
        rfl, fun tail x hinv => ?_⟩
      have hget5 : idxGetG (tail ++ (n9 :: ([n8, n7, n6, n5, n4] ++ coreOut) ++ acc)) (base + 5) =
        some n5 := by
        rw [idxGetG_append tail _ (base + 5) (by simp [coreOut, base])]
        rw [show n9 :: ([n8, n7, n6, n5, n4] ++ coreOut) ++ acc = ([n9, n8, n7, n6, n5, n4] ++
          coreOut) ++ acc from rfl]
        rw [show base + 5 = acc.length + (n4 :: coreOut).length from by simp [base, coreOut]]
        exact get_in_m_ox [n9, n8, n7, n6] (n4 :: coreOut) acc n5
      have hpos5 : 0 < n5 x := hinv (mk2 5 (base + 5) 0) (by simp) rfl n5 hget5
      have htlt : n3 x < 1 := by simp only [h5] at hpos5; linarith
      simp only [h9, h8, h7, h6, h5, h4]
      rw [arctan_shift_lo htlt, hn3_eq]
    · simp only [hsm1, Bool.false_eq_true, ↓reduceIte, fold_append, hcore, Option.bind_some]
      obtain ⟨n4, h4⟩ := opaque_fn (fun x => n3 x - (1 : ℝ))
      obtain ⟨n5, h5⟩ := opaque_fn (fun x => n3 x + (1 : ℝ))
      obtain ⟨n6, h6⟩ := opaque_fn (fun x => (n5 x)⁻¹)
      obtain ⟨n7, h7⟩ := opaque_fn (fun x => n4 x * n6 x)
      obtain ⟨n8, h8⟩ := opaque_fn (fun x => Real.arctan (n7 x))
      obtain ⟨n9, h9⟩ := opaque_fn (fun _ : Fin 6 → ℝ => Real.pi / 2 + Real.pi / 4)
      obtain ⟨n10, h10⟩ := opaque_fn (fun x => n9 x + n8 x)
      have s4 : evalOxFunI (coreOut ++ acc) (mk2 3 (base + 3) c1) = some n4 := by
        simp only [evalOxFunI, evalOxFun, mk2]; rw [get_n3, go _ c1 hlc1, hc1, h4]
      have s5 : evalOxFunI ((n4 :: coreOut) ++ acc) (mk2 2 (base + 3) c1) = some n5 := by
        simp only [evalOxFunI, evalOxFun, mk2]
        rw [List.cons_append, idxGetG_cons_old _ _ _ (by simp [coreOut, base]), get_n3,
            ← List.cons_append, go _ c1 hlc1, hc1, h5]
      have s6 : evalOxFunI (([n5, n4] ++ coreOut) ++ acc) (mk2 5 (base + 5) 0) = some n6 := by
        simp only [evalOxFunI, evalOxFun, mk2]
        rw [show base + 5 = acc.length + (n4 :: coreOut).length from by simp [base, coreOut],
            get_head_ox n5 _ acc, h6]
      have s7 : evalOxFunI (([n6, n5, n4] ++ coreOut) ++ acc) (mk2 4 (base + 4) (base + 6)) = some
        n7 := by
        simp only [evalOxFunI, evalOxFun, mk2]
        rw [show base + 4 = acc.length + coreOut.length from by simp [base, coreOut],
            get_in_m_ox [n6, n5] coreOut acc n4,
            show base + 6 = acc.length + ([n5, n4] ++ coreOut).length from by simp [base, coreOut],
            get_head_ox n6 _ acc, h7]
      have s8 : evalOxFunI (([n7, n6, n5, n4] ++ coreOut) ++ acc) (mk2 11 (base + 7) 0) = some n8 :=
        by
        simp only [evalOxFunI, evalOxFun, mk2]
        rw [show base + 7 = acc.length + ([n6, n5, n4] ++ coreOut).length from by simp [base,
          coreOut],
            get_head_ox n7 _ acc, h8]
      have s9 : evalOxFunI (([n8, n7, n6, n5, n4] ++ coreOut) ++ acc) (mk2 2 pPi2 pPi4) = some n9 :=
        by
        simp only [evalOxFunI, evalOxFun, mk2]
        rw [go _ pPi2 hlPi2, hPi2, go _ pPi4 hlPi4, hPi4, h9]
      have s10 : evalOxFunI (([n9, n8, n7, n6, n5, n4] ++ coreOut) ++ acc) (mk2 2 (base + 9) (base +
        8)) = some n10 := by
        simp only [evalOxFunI, evalOxFun, mk2]
        rw [show base + 9 = acc.length + ([n8, n7, n6, n5, n4] ++ coreOut).length from by simp
          [base, coreOut],
            get_head_ox n9 _ acc,
            show base + 8 = acc.length + ([n7, n6, n5, n4] ++ coreOut).length from by simp [base,
              coreOut],
            get_in_m_ox [n9] ([n7, n6, n5, n4] ++ coreOut) acc n8, h10]
      refine ⟨n10, [n9, n8, n7, n6, n5, n4] ++ coreOut,
        fold_cons_eq s4 (fold_cons_eq s5 (fold_cons_eq s6 (fold_cons_eq s7 (fold_cons_eq s8
          (fold_cons_eq s9 (fold_cons_eq s10 rfl)))))),
        rfl, fun tail x hinv => ?_⟩
      have hget5 : idxGetG (tail ++ (n10 :: ([n9, n8, n7, n6, n5, n4] ++ coreOut) ++ acc)) (base +
        5) = some n5 := by
        rw [idxGetG_append tail _ (base + 5) (by simp [coreOut, base])]
        rw [show n10 :: ([n9, n8, n7, n6, n5, n4] ++ coreOut) ++ acc = ([n10, n9, n8, n7, n6, n5,
          n4] ++ coreOut) ++ acc from rfl]
        rw [show base + 5 = acc.length + (n4 :: coreOut).length from by simp [base, coreOut]]
        exact get_in_m_ox [n10, n9, n8, n7, n6] (n4 :: coreOut) acc n5
      have hpos5 : 0 < n5 x := hinv (mk2 5 (base + 5) 0) (by simp) rfl n5 hget5
      have htgt : -1 < n3 x := by simp only [h5] at hpos5; linarith
      have hsh := arctan_shift_hi htgt
      simp only [h10, h9, h8, h7, h6, h5, h4, hn3_eq] at hsh ⊢
      linarith

theorem fold_restUpsBlock (acc : List ((Fin 6 → ℝ) → ℝ))
    {xa xb xc c4 : Nat} {fa fb fc : (Fin 6 → ℝ) → ℝ}
    (ha : idxGetG acc xa = some fa) (hb : idxGetG acc xb = some fb)
    (hc : idxGetG acc xc = some fc) (hc4 : idxGetG acc c4 = some (fun _ => (4 : ℝ)))
    (hla : xa < acc.length) (hlb : xb < acc.length) (hlc : xc < acc.length) (hl4 : c4 < acc.length)
      :
    ∃ (fups : (Fin 6 → ℝ) → ℝ) (more : List ((Fin 6 → ℝ) → ℝ)),
      FoldI evalOxFunI (restUpsBlock xa xb xc c4 acc.length) acc = some (fups :: more ++ acc) ∧
      (fups :: more).length = 6 ∧
      (∀ x, fups x = upsX (fa x) (fb x) (fc x)) := by
  set base := acc.length
  obtain ⟨n0, h0⟩ := opaque_fn (fun x => fa x + fb x)
  obtain ⟨n1, h1⟩ := opaque_fn (fun x => n0 x - fc x)
  obtain ⟨n2, h2⟩ := opaque_fn (fun x => fa x * fb x)
  obtain ⟨n3, h3⟩ := opaque_fn (fun x => n2 x * (4 : ℝ))
  obtain ⟨n4, h4⟩ := opaque_fn (fun x => n1 x * n1 x)
  obtain ⟨n5, h5⟩ := opaque_fn (fun x => n3 x - n4 x)
  have go : ∀ (m : List ((Fin 6 → ℝ) → ℝ)) (idx : Nat), idx < base →
      idxGetG (m ++ acc) idx = idxGetG acc idx := fun m idx hi => idxGetG_append m acc idx hi
  have s0 : evalOxFunI acc (mk2 2 xa xb) = some n0 := by
    simp only [evalOxFunI, evalOxFun, mk2]; rw [ha, hb, h0]
  have s1 : evalOxFunI ([n0] ++ acc) (mk2 3 base xc) = some n1 := by
    simp only [evalOxFunI, evalOxFun, mk2]
    rw [show base = acc.length + [].length from by simp [base], get_head_ox n0 [] acc, go _ xc hlc,
      hc, h1]
  have s2 : evalOxFunI ([n1, n0] ++ acc) (mk2 4 xa xb) = some n2 := by
    simp only [evalOxFunI, evalOxFun, mk2]; rw [go _ xa hla, ha, go _ xb hlb, hb, h2]
  have s3 : evalOxFunI ([n2, n1, n0] ++ acc) (mk2 4 (base + 2) c4) = some n3 := by
    simp only [evalOxFunI, evalOxFun, mk2]
    rw [show base + 2 = acc.length + [n1, n0].length from by simp [base], get_head_ox n2 _ acc, go _
      c4 hl4, hc4, h3]
  have s4 : evalOxFunI ([n3, n2, n1, n0] ++ acc) (mk2 4 (base + 1) (base + 1)) = some n4 := by
    simp only [evalOxFunI, evalOxFun, mk2]
    rw [show base + 1 = acc.length + [n0].length from by simp [base], get_in_m_ox [n3, n2] [n0] acc
      n1, h4]
  have s5 : evalOxFunI ([n4, n3, n2, n1, n0] ++ acc) (mk2 3 (base + 3) (base + 4)) = some n5 := by
    simp only [evalOxFunI, evalOxFun, mk2]
    rw [show base + 3 = acc.length + [n2, n1, n0].length from by simp [base], get_in_m_ox [n4] [n2,
      n1, n0] acc n3,
        show base + 4 = acc.length + [n3, n2, n1, n0].length from by simp [base], get_head_ox n4 _
          acc, h5]
  refine ⟨n5, [n4, n3, n2, n1, n0],
    fold_cons_eq s0 (fold_cons_eq s1 (fold_cons_eq s2 (fold_cons_eq s3 (fold_cons_eq s4
      (fold_cons_eq s5 rfl))))),
    rfl, fun x => ?_⟩
  simp only [h5, h4, h3, h2, h1, h0]; unfold upsX; ring

/-! ## 4. `mkCosDihCmpNodes` Fold Soundness & `dihY` Comparison Bridge -/

/-- Exact real target of `mkCosDihCmpNodes cCos greater`. -/
noncomputable def cosDihCmpTarget (cCos : ℝ) (greater : Bool) (x : Fin 6 → ℝ) : ℝ :=
  let x0 := x 0 * x 0; let x1 := x 1 * x 1; let x2 := x 2 * x 2
  let x3 := x 3 * x 3; let x4 := x 4 * x 4; let x5 := x 5 * x 5
  let dx4 := deltaX4 x0 x1 x2 x3 x4 x5
  let su := Real.sqrt (upsX x0 x1 x5 * upsX x0 x2 x4)
  if greater then cCos * su - dx4 else dx4 - cCos * su

theorem mkCosDihCmpNodes_vocab (cCos : OxI.QR) (greater : Bool) (sqrts : List OxI.QR) :
    ∀ nd ∈ mkCosDihCmpNodes cCos greater sqrts, nd.op ≤ 7 ∨ nd.op = 11 := by
  intro nd hnd
  unfold mkCosDihCmpNodes restDx4Block restUpsBlock at hnd
  cases greater <;>
    (simp only [↓reduceIte, Bool.false_eq_true, List.mem_append, List.mem_cons, List.not_mem_nil,
      or_false] at hnd;
     rcases hnd with ((((h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h |
       h) |
       (h | h | h | h | h | h | h | h | h)) | (h | h | h | h | h | h)) | (h | h | h | h | h | h)) |
         (h | h | h | h | h) <;>
     (subst h; left; simp [mk2, mkc, mks]))

theorem fold_mkCosDihCmpNodes (cCos : OxI.QR) (greater : Bool) (sqrts : List OxI.QR) :
    ∃ ff fs, FoldI evalOxFunI (mkCosDihCmpNodes cCos greater sqrts) [] = some (ff :: fs) ∧
      (∀ x, ff x = cosDihCmpTarget (qrToQ cCos : ℝ) greater x) := by
  unfold mkCosDihCmpNodes
  set s := unpackSqrt4 sqrts
  -- Prelude 0..19
  let y_f : Fin 6 → (Fin 6 → ℝ) → ℝ := fun i x => x i
  let x_f : Fin 6 → (Fin 6 → ℝ) → ℝ := fun i x => x i * x i
  obtain ⟨n15, h15⟩ := opaque_fn (fun x => x 0 * x 0 + x 1 * x 1)
  obtain ⟨n16, h16⟩ := opaque_fn (fun x => n15 x + x 2 * x 2)
  obtain ⟨n17, h17⟩ := opaque_fn (fun x => x 3 * x 3 + x 4 * x 4)
  obtain ⟨n18, h18⟩ := opaque_fn (fun x => n17 x + x 5 * x 5)
  obtain ⟨n19, h19⟩ := opaque_fn (fun x => n16 x + n18 x)
  set acc0 : List ((Fin 6 → ℝ) → ℝ) :=
    [n19, n18, n17, n16, n15,
     fun _ => (4 : ℝ), fun _ => (3 : ℝ), fun _ => (2 : ℝ),
     x_f 5, x_f 4, x_f 3, x_f 2, x_f 1, x_f 0,
     y_f 5, y_f 4, y_f 3, y_f 2, y_f 1, y_f 0]
  have hfold0 : FoldI evalOxFunI
      [mk2 1 0 0, mk2 1 1 0, mk2 1 2 0, mk2 1 3 0, mk2 1 4 0, mk2 1 5 0,
       mk2 4 0 0, mk2 4 1 1, mk2 4 2 2, mk2 4 3 3, mk2 4 4 4, mk2 4 5 5,
       mkc ⟨2, 0⟩, mkc ⟨3, 0⟩, mkc ⟨4, 0⟩,
       mk2 2 6 7, mk2 2 15 8, mk2 2 9 10, mk2 2 17 11, mk2 2 16 18] [] = some acc0 := by
    have c2 : (qrToQ ⟨2, 0⟩ : ℝ) = 2 := by simp only [qrToQ_def]; norm_num
    have c3 : (qrToQ ⟨3, 0⟩ : ℝ) = 3 := by simp only [qrToQ_def]; norm_num
    have c4 : (qrToQ ⟨4, 0⟩ : ℝ) = 4 := by simp only [qrToQ_def]; norm_num
    simp only [FoldI, evalOxFunI, evalOxFun, mk2, mkc, idxGetG, nthOptG, List.length_cons,
      List.length_nil, c2, c3, c4, x_f, y_f, h15, h16, h17, h18, h19, acc0]
    rfl
  have hlen0 : acc0.length = 20 := rfl
  obtain ⟨fdx, mdx, hfdx, hldx, hfdx_eq⟩ := fold_restDx4Block acc0
    (x1 := 6) (x2 := 7) (x3 := 8) (x4 := 9) (x5 := 10) (x6 := 11) (sIdx := 19) (c2Idx := 12) (c3Idx
      := 13)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by
      omega)
  rw [hlen0] at hfdx
  set acc1 := (fdx :: mdx) ++ acc0
  have hlen1 : acc1.length = 29 := by simp only [acc1, List.length_append, hldx, hlen0]
  have go0 : ∀ (idx : Nat), idx < 20 → idxGetG acc1 idx = idxGetG acc0 idx := fun idx hi =>
    idxGetG_append (fdx :: mdx) acc0 idx hi
  obtain ⟨fu1, mu1, hfu1, hlu1, hfu1_eq⟩ := fold_restUpsBlock acc1
    (xa := 6) (xb := 7) (xc := 11) (c4 := 14)
    (by rw [go0 6 (by decide)]; rfl) (by rw [go0 7 (by decide)]; rfl)
    (by rw [go0 11 (by decide)]; rfl) (by rw [go0 14 (by decide)]; rfl)
    (by omega) (by omega) (by omega) (by omega)
  rw [hlen1] at hfu1
  set acc2 := (fu1 :: mu1) ++ acc1
  have hlen2 : acc2.length = 35 := by simp only [acc2, List.length_append, hlu1, hlen1]
  have go1 : ∀ (idx : Nat), idx < 29 → idxGetG acc2 idx = idxGetG acc1 idx := fun idx hi =>
    idxGetG_append (fu1 :: mu1) acc1 idx (by omega)
  obtain ⟨fu2, mu2, hfu2, hlu2, hfu2_eq⟩ := fold_restUpsBlock acc2
    (xa := 6) (xb := 8) (xc := 10) (c4 := 14)
    (by rw [go1 6 (by omega), go0 6 (by decide)]; rfl)
    (by rw [go1 8 (by omega), go0 8 (by decide)]; rfl)
    (by rw [go1 10 (by omega), go0 10 (by decide)]; rfl)
    (by rw [go1 14 (by omega), go0 14 (by decide)]; rfl)
    (by omega) (by omega) (by omega) (by omega)
  rw [hlen2] at hfu2
  set acc3 := (fu2 :: mu2) ++ acc2
  have hlen3 : acc3.length = 41 := by simp only [acc3, List.length_append, hlu2, hlen2]
  have hget28 : idxGetG acc3 28 = some fdx := by
    rw [show acc3 = ((fu2 :: mu2) ++ (fu1 :: mu1)) ++ acc1 by simp [acc3, acc2, List.append_assoc]]
    rw [idxGetG_append _ acc1 28 (by omega)]
    have hindex : (28 : Nat) = acc0.length + mdx.length := by
      simp only [List.length_cons] at hldx
      omega
    rw [hindex]
    exact get_head_ox fdx mdx acc0
  have hget34 : idxGetG acc3 34 = some fu1 := by
    rw [show acc3 = (fu2 :: mu2) ++ acc2 from rfl, idxGetG_append _ acc2 34 (by omega)]
    have hindex : (34 : Nat) = acc1.length + mu1.length := by
      simp only [List.length_cons] at hlu1
      omega
    rw [hindex]
    exact get_head_ox fu1 mu1 acc1
  have hget40 : idxGetG acc3 40 = some fu2 := by
    have hindex : (40 : Nat) = acc2.length + mu2.length := by
      simp only [List.length_cons] at hlu2
      omega
    rw [hindex]
    exact get_head_ox fu2 mu2 acc2
  obtain ⟨n41, h41⟩ := opaque_fn (fun x => fu1 x * fu2 x)
  obtain ⟨n42, h42⟩ := opaque_fn (fun x => Real.sqrt (n41 x))
  obtain ⟨n43, h43⟩ := opaque_fn (fun _ : Fin 6 → ℝ => (qrToQ cCos : ℝ))
  obtain ⟨n44, h44⟩ := opaque_fn (fun x => n43 x * n42 x)
  obtain ⟨n45, h45⟩ := opaque_fn (fun x => if greater then n44 x - fdx x else fdx x - n44 x)
  have htail : FoldI evalOxFunI
      [mk2 4 34 40, mks 41 s.1 s.2.1 s.2.2.1 s.2.2.2, mkc cCos, mk2 4 43 42,
       if greater then mk2 3 44 28 else mk2 3 28 44] acc3 = some ([n45, n44, n43, n42, n41] ++ acc3)
         := by
    have go3 : ∀ (m : List ((Fin 6 → ℝ) → ℝ)) (idx : Nat), idx < 41 →
        idxGetG (m ++ acc3) idx = idxGetG acc3 idx := fun m idx hi => idxGetG_append m acc3 idx (by
          omega)
    have s41 : evalOxFunI acc3 (mk2 4 34 40) = some n41 := by
      simp only [evalOxFunI, evalOxFun, mk2]; rw [hget34, hget40, h41]
    have s42 : evalOxFunI ([n41] ++ acc3) (mks 41 s.1 s.2.1 s.2.2.1 s.2.2.2) = some n42 := by
      simp only [evalOxFunI, evalOxFun, mks]
      rw [show (41 : Nat) = acc3.length + [].length from by simp [hlen3], get_head_ox n41 [] acc3,
        h42]
    have s43 : evalOxFunI ([n42, n41] ++ acc3) (mkc cCos) = some n43 := by
      simp only [evalOxFunI, evalOxFun, mkc, qrToQ_def, h43]
    have s44 : evalOxFunI ([n43, n42, n41] ++ acc3) (mk2 4 43 42) = some n44 := by
      simp only [evalOxFunI, evalOxFun, mk2]
      rw [show (43 : Nat) = acc3.length + [n42, n41].length from by simp [hlen3], get_head_ox n43 _
        acc3,
          show (42 : Nat) = acc3.length + [n41].length from by simp [hlen3], get_in_m_ox [n43] [n41]
            acc3 n42, h44]
    have s45 : evalOxFunI ([n44, n43, n42, n41] ++ acc3)
        (if greater then mk2 3 44 28 else mk2 3 28 44) = some n45 := by
      cases greater
      · simp only [Bool.false_eq_true, ↓reduceIte, evalOxFunI, evalOxFun, mk2]
        rw [go3 _ 28 (by omega), hget28, show (44 : Nat) = acc3.length + [n43, n42, n41].length from
          by simp [hlen3],
            get_head_ox n44 _ acc3, h45]; simp
      · simp only [↓reduceIte, evalOxFunI, evalOxFun, mk2]
        rw [show (44 : Nat) = acc3.length + [n43, n42, n41].length from by simp [hlen3], get_head_ox
          n44 _ acc3,
            go3 _ 28 (by omega), hget28, h45]; simp
    exact fold_cons_eq s41 (fold_cons_eq s42 (fold_cons_eq s43 (fold_cons_eq s44 (fold_cons_eq s45
      rfl))))
  have hfull : FoldI evalOxFunI _ [] = some (n45 :: ([n44, n43, n42, n41] ++ acc3)) :=
    fold_append_chain (fold_append_chain (fold_append_chain (fold_append_chain hfold0 hfdx) hfu1)
      hfu2) htail
  refine ⟨n45, [n44, n43, n42, n41] ++ acc3, hfull, fun x => ?_⟩
  have hS : n19 x = x_f 0 x + x_f 1 x + x_f 2 x + x_f 3 x + x_f 4 x + x_f 5 x := by
    simp only [h19, h18, h17, h16, h15, x_f]; ring
  simp only [h45, h44, h43, h42, h41, hfdx_eq x hS, hfu1_eq x, hfu2_eq x, x_f, cosDihCmpTarget]

/-- Analytic `cos` elimination: if `dx4 - cCos * sqrt(u1*u2) > 0` with `Real.cos c ≤ cCos`,
`0 ≤ c ≤ π`, `0 < y1`, `0 < deltaXY`, `0 < u1`, `0 < u2`, then `dihY y < c`! -/
theorem dihY_lt_of_cosDihCmp_pos {c cCos : ℝ} {x : Fin 6 → ℝ}
    (hc0 : 0 ≤ c) (hcpi : c ≤ Real.pi) (hcos : Real.cos c ≤ cCos)
    (hy0 : 0 < x 0) (hdel : 0 < deltaXY x)
    (hu1 : 0 < upsX (x 0 * x 0) (x 1 * x 1) (x 5 * x 5))
    (hu2 : 0 < upsX (x 0 * x 0) (x 2 * x 2) (x 4 * x 4))
    (hpos : 0 < cosDihCmpTarget cCos false x) :
    dihY (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) < c := by
  set x0 := x 0 * x 0; set x1 := x 1 * x 1; set x2 := x 2 * x 2
  set x3 := x 3 * x 3; set x4 := x 4 * x 4; set x5 := x 5 * x 5
  set dx4 := deltaX4 x0 x1 x2 x3 x4 x5
  set su := Real.sqrt (upsX x0 x1 x5 * upsX x0 x2 x4)
  have hsu_pos : 0 < su := Real.sqrt_pos.mpr (mul_pos hu1 hu2)
  have hcos_dih : Real.cos (dihY (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)) = dx4 / su := by
    have hdih := Kepler.Nli.Engines.OxCompact.dihY_eq_atn hy0 hdel
    set den := Real.sqrt (4 * x0 * deltaX x0 x1 x2 x3 x4 x5)
    have hden_pos : 0 < den := Real.sqrt_pos.mpr (mul_pos (by positivity) hdel)
    have hid : 4 * x0 * deltaX x0 x1 x2 x3 x4 x5 + dx4 ^ 2 = upsX x0 x1 x5 * upsX x0 x2 x4 := by
      dsimp only [dx4]; unfold deltaX deltaX4 upsX; ring
    have hsq_den : den ^ 2 = 4 * x0 * deltaX x0 x1 x2 x3 x4 x5 :=
      Real.sq_sqrt (le_of_lt (mul_pos (by positivity) hdel))
    have hsq_su : su ^ 2 = upsX x0 x1 x5 * upsX x0 x2 x4 := Real.sq_sqrt (le_of_lt (mul_pos hu1
      hu2))
    rw [hdih, Real.cos_add, Real.cos_pi_div_two, Real.sin_pi_div_two, zero_mul, one_mul, zero_sub,
      Real.sin_arctan]
    have h1 : 1 + (-dx4 * den⁻¹) ^ 2 = (su / den) ^ 2 := by
      field_simp [ne_of_gt hden_pos]; linarith
    rw [h1, Real.sqrt_sq (le_of_lt (div_pos hsu_pos hden_pos))]
    field_simp [ne_of_gt hden_pos, ne_of_gt hsu_pos]
    dsimp only [dx4, x0, x1, x2, x3, x4, x5]; simp only [sq]
  have hdih_rng : 0 ≤ dihY (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) ∧
      dihY (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) ≤ Real.pi := by
    rw [Kepler.Nli.Engines.OxCompact.dihY_eq_atn hy0 hdel]
    have h1 := Real.neg_pi_div_two_lt_arctan (-(dx4) * (Real.sqrt (4 * x0 * deltaX x0 x1 x2 x3 x4
      x5))⁻¹)
    have h2 := Real.arctan_lt_pi_div_two (-(dx4) * (Real.sqrt (4 * x0 * deltaX x0 x1 x2 x3 x4
      x5))⁻¹)
    exact ⟨by linarith, by linarith⟩
  simp only [cosDihCmpTarget, Bool.false_eq_true, ↓reduceIte] at hpos
  have hlt_cos : Real.cos c < Real.cos (dihY (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)) := by
    rw [hcos_dih, lt_div_iff₀ hsu_pos]
    have hmul : Real.cos c * su ≤ cCos * su := mul_le_mul_of_nonneg_right hcos (le_of_lt hsu_pos)
    linarith
  by_contra hge; push Not at hge
  have hmono := Real.strictAntiOn_cos.antitoneOn ⟨hc0, hcpi⟩ hdih_rng hge
  linarith

/-- Analytic `cos` elimination: if `cCos * sqrt(u1*u2) - dx4 > 0` with `cCos ≤ Real.cos c`,
`0 ≤ c ≤ π`, `0 < y1`, `0 < deltaXY`, `0 < u1`, `0 < u2`, then `c < dihY y`! -/
theorem dihY_gt_of_cosDihCmp_pos {c cCos : ℝ} {x : Fin 6 → ℝ}
    (hc0 : 0 ≤ c) (hcpi : c ≤ Real.pi) (hcos : cCos ≤ Real.cos c)
    (hy0 : 0 < x 0) (hdel : 0 < deltaXY x)
    (hu1 : 0 < upsX (x 0 * x 0) (x 1 * x 1) (x 5 * x 5))
    (hu2 : 0 < upsX (x 0 * x 0) (x 2 * x 2) (x 4 * x 4))
    (hpos : 0 < cosDihCmpTarget cCos true x) :
    c < dihY (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) := by
  set x0 := x 0 * x 0; set x1 := x 1 * x 1; set x2 := x 2 * x 2
  set x3 := x 3 * x 3; set x4 := x 4 * x 4; set x5 := x 5 * x 5
  set dx4 := deltaX4 x0 x1 x2 x3 x4 x5
  set su := Real.sqrt (upsX x0 x1 x5 * upsX x0 x2 x4)
  have hsu_pos : 0 < su := Real.sqrt_pos.mpr (mul_pos hu1 hu2)
  have hcos_dih : Real.cos (dihY (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)) = dx4 / su := by
    have hdih := Kepler.Nli.Engines.OxCompact.dihY_eq_atn hy0 hdel
    set den := Real.sqrt (4 * x0 * deltaX x0 x1 x2 x3 x4 x5)
    have hden_pos : 0 < den := Real.sqrt_pos.mpr (mul_pos (by positivity) hdel)
    have hid : 4 * x0 * deltaX x0 x1 x2 x3 x4 x5 + dx4 ^ 2 = upsX x0 x1 x5 * upsX x0 x2 x4 := by
      dsimp only [dx4]; unfold deltaX deltaX4 upsX; ring
    have hsq_den : den ^ 2 = 4 * x0 * deltaX x0 x1 x2 x3 x4 x5 :=
      Real.sq_sqrt (le_of_lt (mul_pos (by positivity) hdel))
    have hsq_su : su ^ 2 = upsX x0 x1 x5 * upsX x0 x2 x4 := Real.sq_sqrt (le_of_lt (mul_pos hu1
      hu2))
    rw [hdih, Real.cos_add, Real.cos_pi_div_two, Real.sin_pi_div_two, zero_mul, one_mul, zero_sub,
      Real.sin_arctan]
    have h1 : 1 + (-dx4 * den⁻¹) ^ 2 = (su / den) ^ 2 := by
      field_simp [ne_of_gt hden_pos]; linarith
    rw [h1, Real.sqrt_sq (le_of_lt (div_pos hsu_pos hden_pos))]
    field_simp [ne_of_gt hden_pos, ne_of_gt hsu_pos]
    dsimp only [dx4, x0, x1, x2, x3, x4, x5]; simp only [sq]
  have hdih_rng : 0 ≤ dihY (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) ∧
      dihY (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) ≤ Real.pi := by
    rw [Kepler.Nli.Engines.OxCompact.dihY_eq_atn hy0 hdel]
    have h1 := Real.neg_pi_div_two_lt_arctan (-(dx4) * (Real.sqrt (4 * x0 * deltaX x0 x1 x2 x3 x4
      x5))⁻¹)
    have h2 := Real.arctan_lt_pi_div_two (-(dx4) * (Real.sqrt (4 * x0 * deltaX x0 x1 x2 x3 x4
      x5))⁻¹)
    exact ⟨by linarith, by linarith⟩
  simp only [cosDihCmpTarget, ↓reduceIte] at hpos
  have hlt_cos : Real.cos (dihY (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)) < Real.cos c := by
    rw [hcos_dih, div_lt_iff₀ hsu_pos]
    have hmul : cCos * su ≤ Real.cos c * su := mul_le_mul_of_nonneg_right hcos (le_of_lt hsu_pos)
    linarith
  by_contra hle; push Not at hle
  have hmono := Real.strictAntiOn_cos.antitoneOn hdih_rng ⟨hc0, hcpi⟩ hle
  linarith

end Kepler.Nli.Engines.RestCompact
