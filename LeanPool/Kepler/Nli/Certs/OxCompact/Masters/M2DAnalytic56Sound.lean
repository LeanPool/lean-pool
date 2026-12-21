/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
module

public import LeanPool.Kepler.Nli.Certs.OxCompact.Masters.M2DAnalytic56Core
public import LeanPool.Kepler.Nli.Certs.OxCompact.Masters.PJet2Sound
public import LeanPool.Kepler.Nli.Engines.AnalyticBase56.GeomSound

/-!
# M2DAnalytic56Sound

Kepler.Nli.OxCompact.Masters.M2DAnalytic56Sound — Soundness Bridge for Analytic 2D `SJet2` + `O(N)`
Stream Tree Checker.

Proves `oxCorner2D_gt_poly_analytic56` for `M2DAnalytic56Core` without modifying `PJet2Flat56Core`
or `PJet2Flat56Sound`.
Trust: no `axiom` / `sorry` / `admit` / `native_decide`; Standard Three only.
-/

@[expose] public section

namespace Kepler.Nli.OxCompact.Masters

open OxI
open Kepler.Text
open Kepler.Nli.Engines.OxCompact
open Kepler.Nli.Engines.OxCompact.Partial2 (coord partial1 partial2)
open Kepler.Nli.Engines
open Kepler.Nli.Engines.LpCompact


/-! ## 1. `S2Encl` Embedding into `FlatCoreV2Sound.SActiveEncl` -/

private def box2To6A (b : CBox2) : CBox6 :=
  ⟨vec6 (b.lo 0) (b.lo 1) dZero dZero dZero dZero, vec6 (b.hi 0) (b.hi 1) dZero dZero dZero dZero⟩

private def embedSBox2A (sb : SBox2) : SBox56 :=
  ⟨⟨sb.c0, sb.c1, .zero, .zero, .zero, .zero⟩, ⟨sb.w0, sb.w1, 0, 0, 0, 0⟩,
   ⟨decide (0 < sb.w0), decide (0 < sb.w1), false, false, false, false⟩⟩

private def embedSJet2A : SJet2 → SJet56
  | .const v => .const v
  | .lin v g0 g1 => .lin v ⟨g0, g1, .zero, .zero, .zero, .zero⟩
  | .full v g0 g1 e00 e10 e11 =>
      .full v ⟨g0, g1, .zero, .zero, .zero, .zero⟩ ⟨⟨e00, e10, e11, .zero, .zero, .zero⟩, none,
        none, none⟩

private def proj6To2A (x : Fin 6 → ℝ) : Fin 2 → ℝ := vec2 (x 0) (x 1)
private def pull2To6A (f : (Fin 2 → ℝ) → ℝ) : (Fin 6 → ℝ) → ℝ := fun x => f (proj6To2A x)

private def S2EnclA (b : CBox2) (f : (Fin 2 → ℝ) → ℝ) (X : SJet2) : Prop :=
  V2Sound.SActiveEncl (embedSBox2A (mkSBox2 b)) (box2To6A b) (pull2To6A f) (embedSJet2A X)

private theorem boxValidB_box2To6A {b : CBox2} (hv : box2ValidB b = true) :
    boxValidB (box2To6A b).lo (box2To6A b).hi = true := by
  unfold box2ValidB at hv; simp only [Bool.and_eq_true] at hv
  unfold boxValidB; rw [List.all_eq_true]; intro i _
  fin_cases i <;> first | exact hv.1 | exact hv.2 | exact (by decide : dZero.le dZero = true)

private theorem embedSBox2A_ok {b : CBox2} (hv : box2ValidB b = true) :
    V2Sound.SBoxOk (embedSBox2A (mkSBox2 b)) (box2To6A b) := by
  rw [← show mkSBox56 (box2To6A b) = embedSBox2A (mkSBox2 b) by rw [mkSBox56_eq]; rfl]
  exact V2Sound.mkSBox56_ok (boxValidB_box2To6A hv)

private theorem box2Mem_to_V2A {b : CBox2} {x : Fin 2 → ℝ} (hx : box2Mem b x) :
    V2Sound.boxMemV2 (box2To6A b) (vec6 (x 0) (x 1) 0 0 0 0) := by
  have hd0 : (V2Sound.qrToQ dZero : ℝ) = 0 := by
    change (qrVal dZero : ℝ) = 0; rw [qrVal_eq_div]; dsimp [dZero]; norm_num
  intro i; fin_cases i <;>
    first
    | exact hx 0
    | exact hx 1
    | exact (by
      change (V2Sound.qrToQ dZero : ℝ) ≤ 0 ∧ (0 : ℝ) ≤ (V2Sound.qrToQ dZero : ℝ)
      rw [hd0]
      exact ⟨le_rfl, le_rfl⟩)

private theorem sActiveEncl_transferA {box : SBox56} {b : CBox6} {f : (Fin 6 → ℝ) → ℝ}
    {X Y : SJet56} (h : V2Sound.SActiveEncl box b f X)
    (hval : Y.val = X.val)
    (hg : ∀ i : Fin 6, box.a.get i = true → Y.getG i = X.getG i)
    (he : ∀ i j : Fin 6, box.a.get i = true → box.a.get j = true → Y.getE i j = X.getE i j)
    (hc : ∀ v, Y = .const v → ∃ v', X = .const v')
    (hl : ∀ v g, Y = .lin v g → ∃ v' g', X = .lin v' g')
    (hr : ∀ v g e, Y = .full v g e →
      (box.a.a3 = true → e.r3.isSome = true) ∧ (box.a.a4 = true → e.r4.isSome = true) ∧ (box.a.a5 =
        true → e.r5.isSome = true)) :
    V2Sound.SActiveEncl box b f Y where
  diff2 := h.diff2
  v_mem := by rw [hval]; exact h.v_mem
  g_mem := fun i hi => by rw [hg i hi]; exact h.g_mem i hi
  e_mem := fun i j hi hj ξ hξ => by rw [he i j hi hj]; exact h.e_mem i j hi hj ξ hξ
  const_ok := fun v hY => let ⟨v', hX⟩ := hc v hY; h.const_ok v' hX
  lin_ok := fun v g hY => let ⟨v', g', hX⟩ := hl v g hY; h.lin_ok v' g' hX
  hess_rows := hr

private theorem row0Sum_embedA (sb : SBox2) (e00 e10 e11 : SI) :
    row0Sum (embedSBox2A sb).w ⟨⟨e00, e10, e11, .zero, .zero, .zero⟩, none, none, none⟩ = s2Row0
      sb.w0 sb.w1 e00 e10 := by
  simp [row0Sum, s2Row0, embedSBox2A, wAbs]

private theorem row1Sum_embedA (sb : SBox2) (e00 e10 e11 : SI) :
    row1Sum (embedSBox2A sb).w ⟨⟨e00, e10, e11, .zero, .zero, .zero⟩, none, none, none⟩ = s2Row1
      sb.w0 sb.w1 e10 e11 := by
  simp [row1Sum, s2Row1, embedSBox2A, wAbs]

private theorem gradSum56_embedA (sb : SBox2) (g0 g1 : SI) :
    gradSum56 (embedSBox2A sb).w ⟨g0, g1, .zero, .zero, .zero, .zero⟩ = natCeilShift56 (wAbs sb.w0
      g0 + wAbs sb.w1 g1) := by
  simp [gradSum56, embedSBox2A, wAbs]

private theorem hessErr56_embedA (sb : SBox2) (e00 e10 e11 : SI) :
    hessErr56 (embedSBox2A sb) ⟨⟨e00, e10, e11, .zero, .zero, .zero⟩, none, none, none⟩ =
      natCeilShift57 (sb.w0 * s2Row0 sb.w0 sb.w1 e00 e10 + sb.w1 * s2Row1 sb.w0 sb.w1 e10 e11) := by
  have hm : ∀ (w r : Nat), (if decide (0 < w) = true then w * r else 0) = w * r := fun w r => by
    by_cases h : 0 < w
    · simp [h]
    · have : w = 0 := by omega
      simp [this]
  dsimp only [hessErr56]; rw [row0Sum_embedA, row1Sum_embedA]
  change natCeilShift57 ((if decide (0 < sb.w0) = true then sb.w0 * s2Row0 sb.w0 sb.w1 e00 e10 else
    0) +
    (if decide (0 < sb.w1) = true then sb.w1 * s2Row1 sb.w0 sb.w1 e10 e11 else 0) + 0) = _
  rw [hm, hm, Nat.add_zero]

private theorem sVB56_embedA (sb : SBox2) (X : SJet2) :
    sVB56Spec (embedSBox2A sb) (embedSJet2A X) =
      match X with
      | .const v => v
      | .lin v g0 g1 => siInflate v (natCeilShift56 (wAbs sb.w0 g0 + wAbs sb.w1 g1))
      | .full v g0 g1 e00 e10 e11 =>
          siInflate v (natCeilShift56 (wAbs sb.w0 g0 + wAbs sb.w1 g1) +
            natCeilShift57 (sb.w0 * s2Row0 sb.w0 sb.w1 e00 e10 + sb.w1 * s2Row1 sb.w0 sb.w1 e10
              e11)) := by
  cases X <;> simp [sVB56Spec, embedSJet2A, gradSum56_embedA, hessErr56_embedA]

private theorem s2SlackOk_posA {b : CBox2} (hv : box2ValidB b = true)
    {f : (Fin 2 → ℝ) → ℝ} {X : SJet2} (h : S2EnclA b f X) (hok : s2SlackOk (mkSBox2 b) X = true) :
    ∀ x, box2Mem b x → 0 < f x := by
  have hok56 : sSlackOk56 (embedSBox2A (mkSBox2 b)) (embedSJet2A X) = true := by
    rw [sSlackOk56_eq]; unfold sSlackOk56Spec; unfold s2SlackOk at hok
    have hval : (embedSJet2A X).val = X.val := by cases X <;> rfl
    have hinfl : sInfl56 (embedSBox2A (mkSBox2 b)) (embedSJet2A X) = s2Infl (mkSBox2 b) X := by
      cases X <;> simp [sInfl56, s2Infl, embedSJet2A, gradSum56_embedA, hessErr56_embedA]
    rw [hval, hinfl]; exact hok
  have hpos := V2Sound.sSlackOk56_pos (embedSBox2A_ok hv) h hok56
  intro x hx
  have hp := hpos (vec6 (x 0) (x 1) 0 0 0 0) (box2Mem_to_V2A hx)
  have hpr : proj6To2A (vec6 (x 0) (x 1) 0 0 0 0) = x := funext fun i => by fin_cases i <;> rfl
  change 0 < f (proj6To2A (vec6 (x 0) (x 1) 0 0 0 0)) at hp; rwa [hpr] at hp

/-! ## 2. Basic `S2EnclA` Operations -/

private theorem s2_congrA {b : CBox2} {f g : (Fin 2 → ℝ) → ℝ} {X : SJet2}
    (h : S2EnclA b f X) (heq : ∀ x, f x = g x) : S2EnclA b g X := by
  have : pull2To6A f = pull2To6A g := funext fun x => heq (proj6To2A x)
  unfold S2EnclA at *; rwa [← this]

private theorem s2_constA {b : CBox2} (k : ℝ) {v : SI} (hv : V2Sound.siMem v k) : S2EnclA b (fun _
  => k) (.const v) :=
  V2Sound.sActiveEncl_const k hv

private theorem s2_addA {b : CBox2} (hv : box2ValidB b = true) {f g : (Fin 2 → ℝ) → ℝ} {A B : SJet2}
    (hA : S2EnclA b f A) (hB : S2EnclA b g B) : S2EnclA b (fun x => f x + g x) (s2Add A B) := by
  unfold S2EnclA; rw [show embedSJet2A (s2Add A B) = sAddJet56 (embedSJet2A A) (embedSJet2A B) by
    cases A <;> cases B <;> rfl]
  exact V2Sound.sActiveEncl_add (embedSBox2A_ok hv) hA hB

private theorem s2_addCA {b : CBox2} (hv : box2ValidB b = true) {f : (Fin 2 → ℝ) → ℝ} {A : SJet2} {k
  : ℝ} {c : SI}
    (hA : S2EnclA b f A) (hc : V2Sound.siMem c k) : S2EnclA b (fun x => f x + k) (s2AddC A c) := by
  rw [show s2AddC A c = s2Add A (.const c) by cases A <;> rfl]; exact s2_addA hv hA (s2_constA k hc)

private theorem s2_subA {b : CBox2} (hv : box2ValidB b = true) {f g : (Fin 2 → ℝ) → ℝ} {A B : SJet2}
    (hA : S2EnclA b f A) (hB : S2EnclA b g B) : S2EnclA b (fun x => f x - g x) (s2Sub A B) := by
  unfold S2EnclA; rw [show embedSJet2A (s2Sub A B) = sSubJet56 (embedSJet2A A) (embedSJet2A B) by
    cases A <;> cases B <;> rfl]
  exact V2Sound.sActiveEncl_sub (embedSBox2A_ok hv) hA hB

private theorem s2_negA {b : CBox2} (hv : box2ValidB b = true) {f : (Fin 2 → ℝ) → ℝ} {A : SJet2}
    (hA : S2EnclA b f A) : S2EnclA b (fun x => -f x) (s2Neg A) := by
  have hneg : ∀ x : SI, siSub .zero x = siNeg x := fun x => by cases x <;> rfl
  rw [show (fun x => -f x) = (fun x => (0 : ℝ) - f x) from funext fun _ => by ring,
      show s2Neg A = s2Sub (.const .zero) A by cases A <;> simp [s2Sub, s2Neg, hneg]]
  exact s2_subA hv (s2_constA 0 V2Sound.siMem_zero) hA

private theorem s2_mulKA {b : CBox2} (hv : box2ValidB b = true) {f : (Fin 2 → ℝ) → ℝ} {A : SJet2} {k
  : ℝ} {c : SI}
    (hA : S2EnclA b f A) (hc : V2Sound.siMem c k) : S2EnclA b (fun x => f x * k) (s2MulK A c) := by
  unfold S2EnclA; rw [show embedSJet2A (s2MulK A c) = sMulJetK56 (embedSJet2A A) c by cases c <;>
    cases A <;> rfl]
  exact V2Sound.sActiveEncl_mulK (embedSBox2A_ok hv) hA (s2_constA (b := b) k hc)

private theorem s2_mul_lin_fullA {b : CBox2} {f : (Fin 6 → ℝ) → ℝ}
    (av ag0 ag1 bv bg0 bg1 b00 b10 b11 : SI)
    (h : V2Sound.SActiveEncl (embedSBox2A (mkSBox2 b)) (box2To6A b) f
      (sMulJetS56 (embedSBox2A (mkSBox2 b)) (embedSJet2A (.lin av ag0 ag1)) (embedSJet2A (.full bv
        bg0 bg1 b00 b10 b11)))) :
    V2Sound.SActiveEncl (embedSBox2A (mkSBox2 b)) (box2To6A b) f
      (embedSJet2A (s2Mul (mkSBox2 b) (.lin av ag0 ag1) (.full bv bg0 bg1 b00 b10 b11))) := by
  set sb := mkSBox2 b with hsb_def
  have hva := sVB56_embedA sb (.lin av ag0 ag1); dsimp only [embedSJet2A] at hva
  have hr0 := row0Sum_embedA sb b00 b10 b11; have hr1 := row1Sum_embedA sb b00 b10 b11
  refine sActiveEncl_transferA h rfl (fun i hi => by fin_cases i <;> simp [embedSBox2A, SBoxA.get]
    at hi <;> rfl) ?_
    (by simp [s2Mul, embedSJet2A]) (by simp [s2Mul, embedSJet2A]) (fun _ _ _ hY => by
      simp only [s2Mul, embedSJet2A, SJet56.full.injEq] at hY
      obtain ⟨_, _, rfl⟩ := hY
      simp [embedSBox2A])
  intro i j hi hj
  fin_cases i <;> fin_cases j <;> simp only [embedSBox2A, SBoxA.get, Bool.false_eq_true] at hi hj
    <;>
    (dsimp only [embedSJet2A, sMulJetS56, s2Mul, sMulFullH, SJet56.getE, SHess6.get, sPB56Spec,
      sMulE56, sHessZero, sRow012Zero]; rw [hva, hr0, hr1]; simp only [sb, embedSBox2A, hi, hj,
      ↓reduceIte]; rfl)

private theorem s2_mul_full_linA {b : CBox2} {f : (Fin 6 → ℝ) → ℝ}
    (av ag0 ag1 a00 a10 a11 bv bg0 bg1 : SI)
    (h : V2Sound.SActiveEncl (embedSBox2A (mkSBox2 b)) (box2To6A b) f
      (sMulJetS56 (embedSBox2A (mkSBox2 b)) (embedSJet2A (.full av ag0 ag1 a00 a10 a11))
        (embedSJet2A (.lin bv bg0 bg1)))) :
    V2Sound.SActiveEncl (embedSBox2A (mkSBox2 b)) (box2To6A b) f
      (embedSJet2A (s2Mul (mkSBox2 b) (.full av ag0 ag1 a00 a10 a11) (.lin bv bg0 bg1))) := by
  set sb := mkSBox2 b with hsb_def
  have hvb := sVB56_embedA sb (.lin bv bg0 bg1); dsimp only [embedSJet2A] at hvb
  have hr0 := row0Sum_embedA sb a00 a10 a11; have hr1 := row1Sum_embedA sb a00 a10 a11
  refine sActiveEncl_transferA h rfl (fun i hi => by fin_cases i <;> simp [embedSBox2A, SBoxA.get]
    at hi <;> rfl) ?_
    (by simp [s2Mul, embedSJet2A]) (by simp [s2Mul, embedSJet2A]) (fun _ _ _ hY => by
      simp only [s2Mul, embedSJet2A, SJet56.full.injEq] at hY
      obtain ⟨_, _, rfl⟩ := hY
      simp [embedSBox2A])
  intro i j hi hj
  fin_cases i <;> fin_cases j <;> simp only [embedSBox2A, SBoxA.get, Bool.false_eq_true] at hi hj
    <;>
    (dsimp only [embedSJet2A, sMulJetS56, s2Mul, sMulFullH, SJet56.getE, SHess6.get, sPB56Spec,
      sMulE56, sHessZero, sRow012Zero]; rw [hvb, hr0, hr1]; simp only [sb, embedSBox2A, hi, hj,
      ↓reduceIte]; rfl)

private theorem s2_mul_full_fullA {b : CBox2} {f : (Fin 6 → ℝ) → ℝ}
    (av ag0 ag1 a00 a10 a11 bv bg0 bg1 b00 b10 b11 : SI)
    (h : V2Sound.SActiveEncl (embedSBox2A (mkSBox2 b)) (box2To6A b) f
      (sMulJetS56 (embedSBox2A (mkSBox2 b)) (embedSJet2A (.full av ag0 ag1 a00 a10 a11))
        (embedSJet2A (.full bv bg0 bg1 b00 b10 b11)))) :
    V2Sound.SActiveEncl (embedSBox2A (mkSBox2 b)) (box2To6A b) f
      (embedSJet2A (s2Mul (mkSBox2 b) (.full av ag0 ag1 a00 a10 a11) (.full bv bg0 bg1 b00 b10
        b11))) := by
  set sb := mkSBox2 b with hsb_def
  have hva := sVB56_embedA sb (.full av ag0 ag1 a00 a10 a11); have hvb := sVB56_embedA sb (.full bv
    bg0 bg1 b00 b10 b11)
  dsimp only [embedSJet2A] at hva hvb
  have ha0 := row0Sum_embedA sb a00 a10 a11; have ha1 := row1Sum_embedA sb a00 a10 a11
  have hb0 := row0Sum_embedA sb b00 b10 b11; have hb1 := row1Sum_embedA sb b00 b10 b11
  refine sActiveEncl_transferA h rfl (fun i hi => by fin_cases i <;> simp [embedSBox2A, SBoxA.get]
    at hi <;> rfl) ?_
    (by simp [s2Mul, embedSJet2A]) (by simp [s2Mul, embedSJet2A]) (fun _ _ _ hY => by
      simp only [s2Mul, embedSJet2A, SJet56.full.injEq] at hY
      obtain ⟨_, _, rfl⟩ := hY
      simp [embedSBox2A])
  intro i j hi hj
  fin_cases i <;> fin_cases j <;> simp only [embedSBox2A, SBoxA.get, Bool.false_eq_true] at hi hj
    <;>
    (dsimp only [embedSJet2A, sMulJetS56, s2Mul, sMulFullH, SJet56.getE, SHess6.get, sPB56Spec,
      sMulE56, s2MulE]; rw [hva, hvb, ha0, ha1, hb0, hb1]; simp only [sb, embedSBox2A, hi, hj,
      ↓reduceIte])

private theorem s2_mulA {b : CBox2} (hv : box2ValidB b = true) {f g : (Fin 2 → ℝ) → ℝ} {A B : SJet2}
    (hA : S2EnclA b f A) (hB : S2EnclA b g B) : S2EnclA b (fun x => f x * g x) (s2Mul (mkSBox2 b) A
      B) := by
  have h := V2Sound.sActiveEncl_mulS (embedSBox2A_ok hv) hA hB; set sb := mkSBox2 b
  cases A with
  | const av =>
    unfold S2EnclA
    rw [show embedSJet2A (s2Mul sb (.const av) B) =
      sMulJetS56 (embedSBox2A sb) (embedSJet2A (.const av)) (embedSJet2A B) by
        cases av <;> cases B <;> rfl]
    exact h
  | lin av ag0 ag1 =>
    cases B with
    | const bv => unfold S2EnclA; rw [show embedSJet2A (s2Mul sb (.lin av ag0 ag1) (.const bv)) =
      sMulJetS56 (embedSBox2A sb) (embedSJet2A (.lin av ag0 ag1)) (embedSJet2A (.const bv)) by cases
      bv <;> rfl]; exact h
    | lin _ _ _ => exact h
    | full bv bg0 bg1 b00 b10 b11 => exact s2_mul_lin_fullA av ag0 ag1 bv bg0 bg1 b00 b10 b11 h
  | full av ag0 ag1 a00 a10 a11 =>
    cases B with
    | const bv => unfold S2EnclA; rw [show embedSJet2A (s2Mul sb (.full av ag0 ag1 a00 a10 a11)
      (.const bv)) = sMulJetS56 (embedSBox2A sb) (embedSJet2A (.full av ag0 ag1 a00 a10 a11))
      (embedSJet2A (.const bv)) by cases bv <;> rfl]; exact h
    | lin bv bg0 bg1 => exact s2_mul_full_linA av ag0 ag1 a00 a10 a11 bv bg0 bg1 h
    | full bv bg0 bg1 b00 b10 b11 =>
      exact s2_mul_full_fullA av ag0 ag1 a00 a10 a11 bv bg0 bg1 b00 b10 b11 h

private theorem s2_unary_transferA {b : CBox2} {f : (Fin 6 → ℝ) → ℝ} (A : SJet2) (uV uFv uFb uSb :
  SI)
    (h56 : V2Sound.SActiveEncl (embedSBox2A (mkSBox2 b)) (box2To6A b) f (sUnaryJet56 (embedSBox2A
      (mkSBox2 b)) (embedSJet2A A) uV uFv uFb uSb)) :
    V2Sound.SActiveEncl (embedSBox2A (mkSBox2 b)) (box2To6A b) f (embedSJet2A
      (match A with
       | .const _ => .const uV
       | .lin _ g0 g1 => s2UnaryLin g0 g1 uV uFv uSb
       | .full _ g0 g1 e00 e10 e11 => s2UnaryFull g0 g1 e00 e10 e11 (s2Row0 (mkSBox2 b).w0 (mkSBox2
         b).w1 e00 e10) (s2Row1 (mkSBox2 b).w0 (mkSBox2 b).w1 e10 e11) uV uFv uFb uSb)) := by
  set sb := mkSBox2 b with hsb_def
  cases A with
  | const _ => exact h56
  | lin _ _ _ =>
    refine sActiveEncl_transferA h56 rfl (fun i hi => by fin_cases i <;> simp [embedSBox2A,
      SBoxA.get] at hi <;> rfl)
      (fun i j hi hj => by fin_cases i <;> fin_cases j <;> simp only [embedSBox2A, SBoxA.get,
        Bool.false_eq_true] at hi hj <;> rfl)
      (by simp [s2UnaryLin, embedSJet2A]) (by simp [s2UnaryLin, embedSJet2A]) (fun _ _ _ hY => by
        simp only [s2UnaryLin, embedSJet2A, SJet56.full.injEq] at hY
        rcases hY with ⟨_, _, rfl⟩
        simp [embedSBox2A])
  | full _ _ _ e00 e10 e11 =>
    have hr0 := row0Sum_embedA sb e00 e10 e11; have hr1 := row1Sum_embedA sb e00 e10 e11
    refine sActiveEncl_transferA h56 rfl (fun i hi => by fin_cases i <;> simp [embedSBox2A,
      SBoxA.get] at hi <;> rfl) ?_
      (by simp [s2UnaryFull, embedSJet2A]) (by simp [s2UnaryFull, embedSJet2A]) (fun _ _ _ hY => by
        simp only [s2UnaryFull, embedSJet2A, SJet56.full.injEq] at hY
        rcases hY with ⟨_, _, rfl⟩
        simp [embedSBox2A])
    intro i j hi hj; fin_cases i <;> fin_cases j <;> simp only [embedSBox2A, SBoxA.get,
      Bool.false_eq_true] at hi hj <;>
      (dsimp only [embedSJet2A, sUnaryJet56, s2UnaryFull, sUnaryFullH, SJet56.getE, SHess6.get,
        sPB56Spec, mulKG, sUEH56]; rw [hr0, hr1]; simp only [sb, embedSBox2A, hi, hj, ↓reduceIte])

private theorem s2_invPosA {b : CBox2} (hv : box2ValidB b = true) {f : (Fin 2 → ℝ) → ℝ} {A R :
  SJet2}
    (hA : S2EnclA b f A) (hok : s2InvPos (mkSBox2 b) A = some R) : S2EnclA b (fun x => (f x)⁻¹) R :=
      by
  set sb := mkSBox2 b with hsb_def; have hvb := sVB56_embedA sb A
  cases A with
  | const v =>
    simp only [s2InvPos] at hok; cases hi : siInvPos56 v with | none => simp [hi] at hok | some r =>
    simp only [hi, Option.some.injEq] at hok; subst hok
    exact (V2Sound.sActiveEncl_inv (embedSBox2A_ok hv) hA (by simp [sInvJet56, embedSJet2A, hi] :
      sInvJet56 true (embedSBox2A sb) (embedSJet2A (.const v)) = some (.const r))).2
  | lin v g0 g1 =>
    simp only [s2InvPos] at hok
    cases h1 : siInvPos56 v with | none => simp [h1] at hok | some invV =>
    cases h2 : siInvPos56 (siInflate v (natCeilShift56 (wAbs sb.w0 g0 + wAbs sb.w1 g1))) with
    | none => simp [h1, h2] at hok
    | some invB =>
    simp only [h1, h2, Option.some.injEq] at hok; subst hok
    have h56 : sInvJet56 true (embedSBox2A sb) (embedSJet2A (.lin v g0 g1)) =
        some (sUnaryJet56 (embedSBox2A sb) (embedSJet2A (.lin v g0 g1)) invV (siNeg (siMul56 invV
          invV)) (siNeg (siMul56 invB invB)) (siDbl (siMul56 (siMul56 invB invB) invB))) := by
      unfold sInvJet56; rw [hvb]; simp [embedSJet2A, SJet56.val, h1, h2]
    exact s2_unary_transferA (.lin v g0 g1) _ _ _ _ (V2Sound.sActiveEncl_inv (embedSBox2A_ok hv) hA
      h56).2
  | full v g0 g1 e00 e10 e11 =>
    simp only [s2InvPos] at hok
    cases h1 : siInvPos56 v with | none => simp [h1] at hok | some invV =>
    cases h2 : siInvPos56 (siInflate v (natCeilShift56 (wAbs sb.w0 g0 + wAbs sb.w1 g1) +
      natCeilShift57 (sb.w0 * s2Row0 sb.w0 sb.w1 e00 e10 + sb.w1 * s2Row1 sb.w0 sb.w1 e10 e11)))
      with
    | none => simp [h1, h2] at hok
    | some invB =>
      simp only [h1, h2, Option.some.injEq] at hok; subst hok
      have h56 : sInvJet56 true (embedSBox2A sb) (embedSJet2A (.full v g0 g1 e00 e10 e11)) =
          some (sUnaryJet56 (embedSBox2A sb) (embedSJet2A (.full v g0 g1 e00 e10 e11)) invV (siNeg
            (siMul56 invV invV)) (siNeg (siMul56 invB invB)) (siDbl (siMul56 (siMul56 invB invB)
            invB))) := by
        unfold sInvJet56; rw [hvb]; simp [embedSJet2A, SJet56.val, h1, h2]
      exact s2_unary_transferA (.full v g0 g1 e00 e10 e11) _ _ _ _ (V2Sound.sActiveEncl_inv
        (embedSBox2A_ok hv) hA h56).2

private theorem s2_sqrtA {b : CBox2} (hv : box2ValidB b = true) {f : (Fin 2 → ℝ) → ℝ} {p0 p1 p2 p3 :
  QR} {A R : SJet2}
    (hA : S2EnclA b f A) (hok : s2Sqrt (mkSBox2 b) p0 p1 p2 p3 A = some R) : S2EnclA b (fun x =>
      Real.sqrt (f x)) R := by
  set sb := mkSBox2 b with hsb_def; have hvb := sVB56_embedA sb A
  cases A with
  | const v =>
    simp only [s2Sqrt] at hok
    cases h1 : siSqrtBr56 v p0 p1 with | none => simp [h1] at hok | some uV =>
    cases h2 : siSqrtBr56 v p2 p3 with | none => simp [h1, h2] at hok | some uB =>
    cases h3 : siInvPos56 (siDbl uV) with | none => simp [h1, h2, h3] at hok | some uFv =>
    cases h4 : siInvPos56 (siDbl uB) with | none => simp [h1, h2, h3, h4] at hok | some uFb =>
    cases h5 : siInvPos56 (siDbl v) with | none => simp [h1, h2, h3, h4, h5] at hok | some inv2VB =>
    simp only [h1, h2, h3, h4, h5, Option.some.injEq] at hok; subst hok
    have h56 : sSqrtJet56 (embedSBox2A sb) p0 p1 p2 p3 (embedSJet2A (.const v)) = some (.const uV)
      := by
      unfold sSqrtJet56; rw [hvb]; simp [embedSJet2A, SJet56.val, h1, h2, h3, h4, h5, sUnaryJet56]
    exact (V2Sound.sActiveEncl_sqrt (embedSBox2A_ok hv) hA h56).2
  | lin v g0 g1 =>
    simp only [s2Sqrt] at hok
    cases h1 : siSqrtBr56 v p0 p1 with | none => simp [h1] at hok | some uV =>
    cases h2 : siSqrtBr56 (siInflate v (natCeilShift56 (wAbs sb.w0 g0 + wAbs sb.w1 g1))) p2 p3 with
      | none => simp [h1, h2] at hok | some uB =>
    cases h3 : siInvPos56 (siDbl uV) with | none => simp [h1, h2, h3] at hok | some uFv =>
    cases h4 : siInvPos56 (siDbl uB) with | none => simp [h1, h2, h3, h4] at hok | some uFb =>
    cases h5 : siInvPos56 (siDbl (siInflate v (natCeilShift56 (wAbs sb.w0 g0 + wAbs sb.w1 g1))))
      with | none => simp [h1, h2, h3, h4, h5] at hok | some inv2VB =>
    simp only [h1, h2, h3, h4, h5, Option.some.injEq] at hok; subst hok
    have h56 : sSqrtJet56 (embedSBox2A sb) p0 p1 p2 p3 (embedSJet2A (.lin v g0 g1)) =
        some (sUnaryJet56 (embedSBox2A sb) (embedSJet2A (.lin v g0 g1)) uV uFv uFb (siNeg (siMul56
          uFb inv2VB))) := by
      unfold sSqrtJet56; rw [hvb]; simp [embedSJet2A, SJet56.val, h1, h2, h3, h4, h5]
    exact s2_unary_transferA (.lin v g0 g1) _ _ _ _ (V2Sound.sActiveEncl_sqrt (embedSBox2A_ok hv) hA
      h56).2
  | full v g0 g1 e00 e10 e11 =>
    simp only [s2Sqrt] at hok
    set vB := siInflate v (natCeilShift56 (wAbs sb.w0 g0 + wAbs sb.w1 g1) + natCeilShift57 (sb.w0 *
      s2Row0 sb.w0 sb.w1 e00 e10 + sb.w1 * s2Row1 sb.w0 sb.w1 e10 e11))
    cases h1 : siSqrtBr56 v p0 p1 with | none => simp [h1] at hok | some uV =>
    cases h2 : siSqrtBr56 vB p2 p3 with | none => simp [h1, h2, vB] at hok | some uB =>
    cases h3 : siInvPos56 (siDbl uV) with | none => simp [h1, h2, h3, vB] at hok | some uFv =>
    cases h4 : siInvPos56 (siDbl uB) with | none => simp [h1, h2, h3, h4, vB] at hok | some uFb =>
    cases h5 : siInvPos56 (siDbl vB) with
    | none => simp [h1, h2, h3, h4, h5, vB] at hok
    | some inv2VB =>
    simp only [h1, h2, h3, h4, h5, vB, Option.some.injEq] at hok; subst hok
    have h56 : sSqrtJet56 (embedSBox2A sb) p0 p1 p2 p3 (embedSJet2A (.full v g0 g1 e00 e10 e11)) =
        some (sUnaryJet56 (embedSBox2A sb) (embedSJet2A (.full v g0 g1 e00 e10 e11)) uV uFv uFb
          (siNeg (siMul56 uFb inv2VB))) := by
      unfold sSqrtJet56; rw [hvb]; simp [embedSJet2A, SJet56.val, h1, h2, h3, h4, h5, vB]
    exact s2_unary_transferA (.full v g0 g1 e00 e10 e11) _ _ _ _ (V2Sound.sActiveEncl_sqrt
      (embedSBox2A_ok hv) hA h56).2

private theorem s2_atanA {b : CBox2} (hv : box2ValidB b = true) {f : (Fin 2 → ℝ) → ℝ} {A : SJet2}
    (hA : S2EnclA b f A) : S2EnclA b (fun x => Real.arctan (f x)) (s2Atan (mkSBox2 b) A) := by
  set sb := mkSBox2 b with hsb_def
  have h56 := V2Sound.sActiveEncl_atan (embedSBox2A_ok hv) hA (rfl : sAtanJet56 (embedSBox2A sb)
    (embedSJet2A A) = some _)
  have hvb := sVB56_embedA sb A
  cases A with
  | const _ => exact h56
  | lin v g0 g1 =>
    have h := s2_unary_transferA (.lin v g0 g1) _ _ _ _ h56
    dsimp only at h
    rwa [hvb] at h
  | full v g0 g1 e00 e10 e11 =>
    have h := s2_unary_transferA (.full v g0 g1 e00 e10 e11) _ _ _ _ h56
    dsimp only at h
    rwa [hvb] at h

/-! ## 3. Exact `SI` Constants & Kernel-Twin Equivalence Lemmas -/

private theorem siMem_siPi2A : V2Sound.siMem siPi2 (Real.pi / 2) := AnalyticBase56.siPi2_mem
private theorem siMem_siPi4A : V2Sound.siMem siPi4 (Real.pi / 4) := AnalyticBase56.siPi4_mem
private theorem siMem_si8Mm1A : V2Sound.siMem si8Mm1 (8 * mm1) := AnalyticBase56.si8Mm1_mem
private theorem siMem_si4Mm1PiA : V2Sound.siMem si4Mm1Pi (4 * mm1 / Real.pi) :=
  AnalyticBase56.si4Mm1Pi_mem
private theorem siMem_siGchi0A : V2Sound.siMem siGchi0 gchi0R := AnalyticBase56.siGchi0_mem
private theorem siMem_siGchi1A : V2Sound.siMem siGchi1 gchi1R := AnalyticBase56.siGchi1_mem
private theorem siMem_siTwoA : V2Sound.siMem siTwo56 (2 : ℝ) := AnalyticBase56.siTwo_mem
private theorem siMem_siThreeA : V2Sound.siMem siThree56 (3 : ℝ) := by
  unfold V2Sound.siMem siThree56 pSNat56
  norm_num
private theorem siMem_siFiveA : V2Sound.siMem siFive56 (5 : ℝ) := by
  unfold V2Sound.siMem siFive56 pSNat56
  norm_num
private theorem siMem_siSixA : V2Sound.siMem siSix56 (6 : ℝ) := by
  unfold V2Sound.siMem siSix56 pSNat56
  norm_num
private theorem siMem_siTwelveA : V2Sound.siMem siTwelve56 (12 : ℝ) := by
  unfold V2Sound.siMem siTwelve56 pSNat56
  norm_num
private theorem siMem_siTwentyA : V2Sound.siMem siTwenty56 (20 : ℝ) := by
  unfold V2Sound.siMem siTwenty56 pSNat56
  norm_num
private theorem siMem_siHalfA : V2Sound.siMem siHalf56 (1 / 2 : ℝ) := by
  unfold V2Sound.siMem siHalf56 pSNat56
  norm_num
private theorem siMem_siNegHalfA : V2Sound.siMem siNegHalf56 (-(1 / 2) : ℝ) := by
  unfold V2Sound.siMem siNegHalf56 pSNat56
  norm_num
private theorem siMem_siNegOneA : V2Sound.siMem siNegOne56 (-1 : ℝ) := by
  unfold V2Sound.siMem siNegOne56 pSNat56
  norm_num
private theorem siMem_siOne12A : V2Sound.siMem siOne12 (1 / 12 : ℝ) := by
  have h := V2Sound.siMem_packQR56 ⟨1, 11⟩
  rwa [show (V2Sound.qrToQ ⟨1, 11⟩ : ℝ) = 1 / 12 by
    change (qrVal ⟨1, 11⟩ : ℝ) = 1 / 12
    rw [qrVal_eq_div]
    norm_num] at h
private theorem siMem_siOne24A : V2Sound.siMem siOne24 (1 / 24 : ℝ) := by
  have h := V2Sound.siMem_packQR56 ⟨1, 23⟩
  rwa [show (V2Sound.qrToQ ⟨1, 23⟩ : ℝ) = 1 / 24 by
    change (qrVal ⟨1, 23⟩ : ℝ) = 1 / 24
    rw [qrVal_eq_div]
    norm_num] at h

private abbrev siMem_dbl' := @AnalyticBase56.siMem_dbl'
private abbrev siMem_quad' := @AnalyticBase56.siMem_quad'
private abbrev siMem_oct' := @AnalyticBase56.siMem_oct'
private theorem siMem_hAddMul {c x acc : SI} {vc vx vacc : ℝ}
    (hc : V2Sound.siMem c vc) (hx : V2Sound.siMem x vx) (ha : V2Sound.siMem acc vacc) :
    V2Sound.siMem (hAddMul c x acc) (vc + vx * vacc) := by
  unfold hAddMul; rw [siAddK_eq, siMul56K_eq]; exact V2Sound.siMem_add hc (V2Sound.siMem_mul56 hx
    ha)
private theorem siMem_zero_of_isZero {I : SI} {v : ℝ} (h : V2Sound.siMem I v) (hz : siIsZeroK I =
  true) : v = 0 := by
  cases I with
  | zero => exact h
  | pos _ _ | neg _ _ | mix _ _ => simp [siIsZeroK] at hz

private abbrev natCeilShift57K_eqA := @AnalyticBase56.natCeilShift57K_eq
private abbrev packQRUpNat56K_eqA := @AnalyticBase56.packQRUpNat56K_eq
private abbrev siAtanValue56K_eqA := @AnalyticBase56.siAtanValue56K_eq
private abbrev siAtanFirst56K_eqA := @AnalyticBase56.siAtanFirst56K_eq
private abbrev siCapTight56K_eqA := @AnalyticBase56.siCapTight56K_eq

private theorem s2Row0K_eqA (w0 w1 : Nat) (e00 e10 : SI) : s2Row0K w0 w1 e00 e10 = s2Row0 w0 w1 e00
  e10 := by
  simp only [s2Row0K, s2Row0, natCeilShift56K_eq, wAbsK_eq]; rfl
private theorem s2Row1K_eqA (w0 w1 : Nat) (e10 e11 : SI) : s2Row1K w0 w1 e10 e11 = s2Row1 w0 w1 e10
  e11 := by
  simp only [s2Row1K, s2Row1, natCeilShift56K_eq, wAbsK_eq]; rfl
private theorem s2InflK_eqA (box : SBox2) (A : SJet2) : s2InflK box A = s2Infl box A := by
  cases A <;> simp only [s2InflK, s2Infl, natCeilShift56K_eq, natCeilShift57K_eqA, wAbsK_eq,
    s2Row0K_eqA, s2Row1K_eqA] <;> rfl
private theorem s2AddCK_eqA (A : SJet2) (c : SI) : s2AddCK A c = s2AddC A c := by cases A <;> simp
  [s2AddCK, s2AddC, siAddK_eq]
private theorem s2NegK_eqA (A : SJet2) : s2NegK A = s2Neg A := by cases A <;> simp [s2NegK, s2Neg,
  siNegK_eq]
private theorem s2AddK_eqA (A B : SJet2) : s2AddK A B = s2Add A B := by cases A <;> cases B <;> simp
  [s2AddK, s2Add, siAddK_eq]
private theorem s2SubK_eqA (A B : SJet2) : s2SubK A B = s2Sub A B := by cases A <;> cases B <;> simp
  [s2SubK, s2Sub, siSubK_eq, siNegK_eq]
private theorem s2MulKK_eqA (A : SJet2) (c : SI) : s2MulKK A c = s2MulK A c := by cases c <;> cases
  A <;> simp [s2MulKK, s2MulK, siMul56K_eq]
private theorem s2MulEK_eqA (VA VB ae be pai paj pbi pbj : SI) : s2MulEK VA VB ae be pai paj pbi pbj
  = s2MulE VA VB ae be pai paj pbi pbj := by
  simp [s2MulEK, s2MulE, siAddK_eq, siMul56K_eq]
private theorem s2MulELinK_eqA (pai paj pbi pbj : SI) : s2MulELinK pai paj pbi pbj = s2MulELin pai
  paj pbi pbj := by
  simp [s2MulELinK, s2MulELin, siAddK_eq, siMul56K_eq]
private theorem s2MulJetK_eqA (box : SBox2) (A B : SJet2) : s2MulJetK box A B = s2Mul box A B := by
  cases A <;> cases B <;>
    simp [s2MulJetK, s2Mul, s2MulKK_eqA, s2MulELinK_eqA, s2MulEK_eqA, s2Row0K_eqA, s2Row1K_eqA,
          siAddK_eq, siMul56K_eq, siInflateK_eq, natCeilShift56K_eq, natCeilShift57K_eqA, wAbsK_eq]
private theorem s2UnaryFullK_eqA (g0 g1 e00 e10 e11 : SI) (r0 r1 : Nat) (uV uFv uFb uSb : SI) :
    s2UnaryFullK g0 g1 e00 e10 e11 r0 r1 uV uFv uFb uSb = s2UnaryFull g0 g1 e00 e10 e11 r0 r1 uV uFv
      uFb uSb := by
  simp [s2UnaryFullK, s2UnaryFull, siInflateK_eq, siMul56K_eq, siAddK_eq]
private theorem s2UnaryLinK_eqA (g0 g1 : SI) (uV uFv uSb : SI) :
    s2UnaryLinK g0 g1 uV uFv uSb = s2UnaryLin g0 g1 uV uFv uSb := by
  simp [s2UnaryLinK, s2UnaryLin, siMul56K_eq]
private theorem s2InvPosK_eqA (box : SBox2) (A : SJet2) : s2InvPosK box A = s2InvPos box A := by
  cases A <;> simp only [s2InvPosK, s2InvPos, s2Row0K_eqA, s2Row1K_eqA, natCeilShift56K_eq,
    natCeilShift57K_eqA, wAbsK_eq, siInflateK_eq, siInvPos56K_eq]
  · cases siInvPos56 _ <;> rfl
  · cases siInvPos56 _ <;> cases siInvPos56 _ <;>
      simp only [s2UnaryLinK_eqA, siNegK_eq, siDblK_eq, siMul56K_eq]
  · cases siInvPos56 _ <;> cases siInvPos56 _ <;>
      simp only [s2UnaryFullK_eqA, siNegK_eq, siDblK_eq, siMul56K_eq]
private theorem optionSqrtBind_eq {α : Type} (a b : Option SI)
    (inv : SI → Option SI) (c : Option SI) (f : SI → SI → SI → SI → α) :
    (Option.casesOn a none fun uV =>
      Option.casesOn b none fun uB =>
        Option.casesOn (inv uV) none fun uFv =>
          Option.casesOn (inv uB) none fun uFb =>
            Option.casesOn c none fun inv2VB => some (f uV uFv uFb inv2VB)) =
      (match a, b with
      | some uV, some uB =>
        match inv uV, inv uB, c with
        | some uFv, some uFb, some inv2VB => some (f uV uFv uFb inv2VB)
        | _, _, _ => none
      | _, _ => none) := by
  cases a with
  | none => rfl
  | some uV =>
    cases b with
    | none => rfl
    | some uB =>
      dsimp only
      cases inv uV <;> cases inv uB <;> cases c <;> rfl

private theorem s2SqrtK_eqA (box : SBox2) (p0 p1 p2 p3 : QR) (A : SJet2) :
    s2SqrtK box p0 p1 p2 p3 A = s2Sqrt box p0 p1 p2 p3 A := by
  cases A <;> simp only [s2SqrtK, s2Sqrt, s2Row0K_eqA, s2Row1K_eqA, natCeilShift56K_eq,
    natCeilShift57K_eqA, wAbsK_eq, siInflateK_eq, siSqrtBr56K_eq, siDblK_eq, siInvPos56K_eq,
    s2UnaryLinK_eqA, s2UnaryFullK_eqA, siNegK_eq, siMul56K_eq] <;>
    apply optionSqrtBind_eq

private theorem s2AtanK_eqA (box : SBox2) (A : SJet2) : s2AtanK box A = s2Atan box A := by
  cases A <;> simp only [s2AtanK, s2Atan, s2Row0K_eqA, s2Row1K_eqA, natCeilShift56K_eq,
    natCeilShift57K_eqA, wAbsK_eq, siInflateK_eq, siAtanValue56K_eqA, siAtanFirst56K_eqA,
    siCapTight56K_eqA, s2UnaryLinK_eqA, s2UnaryFullK_eqA] <;> rfl
private theorem s2SlackOkK_eqA (box : SBox2) (root : SJet2) : s2SlackOkK box root = s2SlackOk box
  root := by
  unfold s2SlackOkK s2SlackOk
  cases root.val with
  | zero | neg _ _ | mix _ _ => rfl
  | pos lo _ =>
    dsimp only; rw [s2InflK_eqA]
    have hble : ∀ a b : Nat, Nat.ble (Nat.add a 1) b = decide (a < b) := fun a b => by
      by_cases h : a < b
      · rw [decide_eq_true h, Nat.ble_eq.mpr (by change a + 1 ≤ b; omega)]
      · rw [decide_eq_false h]
        cases hb : Nat.ble (Nat.add a 1) b with
        | false => rfl
        | true => exact absurd (Nat.ble_eq.mp hb) (by change ¬(a + 1 ≤ b); omega)
    exact hble _ _
private theorem mkSBox2K_eqA (b : CBox2) : mkSBox2K b = mkSBox2 b := by
  simp only [mkSBox2K, mkSBox2, siPackQR56K_eq, packQRUpNat56K_eqA]
private theorem packPoly2DCfgK_eqA (cfg : Poly2DCfg) : packPoly2DCfgK cfg = packPoly2DCfg cfg := by
  simp only [packPoly2DCfgK, packPoly2DCfg, packPoly2DK, packPoly2D, siOne12K, siOne24K,
    siOne12, siOne24, siPackQR56K_eq, siMul56K_eq, siAddK_eq, bool_casesOn_ite]

private theorem s2MulPreFullK_eq {sb : SBox2} {B : SJet2} {bp : SJet2FullPre} (A : SJet2)
    (hpre : preFullK sb B = some bp) :
    s2MulPreFullK sb A bp = s2Mul sb A B := by
  cases B with
  | const _ => simp [preFullK] at hpre
  | lin _ _ _ => simp [preFullK] at hpre
  | full v g0 g1 e00 e10 e11 =>
    simp only [preFullK, Option.some.injEq] at hpre; subst hpre
    cases A <;> simp [s2MulPreFullK, s2Mul, s2MulKK_eqA, s2MulEK_eqA, s2Row0K_eqA, s2Row1K_eqA,
      siAddK_eq, siMul56K_eq, siInflateK_eq, natCeilShift56K_eq, natCeilShift57K_eqA, wAbsK_eq]

private abbrev siAdd_zero_r := @AnalyticBase56.siAdd_zero_r
private abbrev siAdd_zero_l := @AnalyticBase56.siAdd_zero_l
private abbrev siMul56_zero_l := @AnalyticBase56.siMul56_zero_l
private abbrev siMul56_zero_r := @AnalyticBase56.siMul56_zero_r
private abbrev siAdd_commA := @AnalyticBase56.siAdd_comm
private abbrev siMul56_commA := @AnalyticBase56.siMul56_comm

private abbrev siLoI := AnalyticBase56.siLoI
private abbrev siHiI := AnalyticBase56.siHiI
private abbrev siValidI := AnalyticBase56.siValidI
private abbrev siMem_iff_loHi := @AnalyticBase56.siMem_iff_loHi
private abbrev siValid_of_siMem := @AnalyticBase56.siValid_of_siMem
private abbrev siLoHi_add := @AnalyticBase56.siLoHi_add
private abbrev siLoHi_dbl := @AnalyticBase56.siLoHi_dbl
private abbrev siMem_reassoc_dbl := @AnalyticBase56.siMem_reassoc_dbl

private theorem sActiveEncl_transfer_memA {box : SBox56} {b : CBox6} {f : (Fin 6 → ℝ) → ℝ}
    {X Y : SJet56} (h : V2Sound.SActiveEncl box b f X)
    (hval : Y.val = X.val)
    (hg : ∀ i : Fin 6, box.a.get i = true → Y.getG i = X.getG i)
    (he : ∀ i j : Fin 6, box.a.get i = true → box.a.get j = true → ∀ v, V2Sound.siMem (X.getE i j) v
      → V2Sound.siMem (Y.getE i j) v)
    (hc : ∀ v, Y = .const v → ∃ v', X = .const v')
    (hl : ∀ v g, Y = .lin v g → ∃ v' g', X = .lin v' g')
    (hr : ∀ v g e, Y = .full v g e →
      (box.a.a3 = true → e.r3.isSome = true) ∧ (box.a.a4 = true → e.r4.isSome = true) ∧ (box.a.a5 =
        true → e.r5.isSome = true)) :
    V2Sound.SActiveEncl box b f Y where
  diff2 := h.diff2
  v_mem := by rw [hval]; exact h.v_mem
  g_mem := fun i hi => by rw [hg i hi]; exact h.g_mem i hi
  e_mem := fun i j hi hj ξ hξ => he i j hi hj _ (h.e_mem i j hi hj ξ hξ)
  const_ok := fun v hY => let ⟨v', hX⟩ := hc v hY; h.const_ok v' hX
  lin_ok := fun v g hY => let ⟨v', g', hX⟩ := hl v g hY; h.lin_ok v' g' hX
  hess_rows := hr

private theorem boxMidV2_memA {b : CBox2} (hv : box2ValidB b = true) :
    V2Sound.boxMemV2 (box2To6A b) (V2Sound.boxMidV2 (box2To6A b)) := fun i => by
  have hle : (qrVal ((box2To6A b).lo i) : ℝ) ≤ (qrVal ((box2To6A b).hi i) : ℝ) := by
    have hv6 := boxValidB_box2To6A hv
    unfold boxValidB at hv6
    have hi := List.all_eq_true.mp hv6 i (List.mem_finRange i)
    exact_mod_cast (qrVal_le _ _).mp hi
  have hmid : (V2Sound.boxMidV2 (box2To6A b) i : ℝ) = ((qrVal ((box2To6A b).lo i) : ℝ) + (qrVal
    ((box2To6A b).hi i) : ℝ)) / 2 := by
    unfold V2Sound.boxMidV2; change (qrVal (qrMid _ _) : ℝ) = _; rw [qrMid_val]; push_cast; ring
  change (qrVal _ : ℝ) ≤ _ ∧ _ ≤ (qrVal _ : ℝ); rw [hmid]; constructor <;> linarith

private theorem s2_mulLin0K_sound {b : CBox2} (hv : box2ValidB b = true)
    {f g : (Fin 2 → ℝ) → ℝ} {A : SJet2} {bv bg0 : SI}
    (hA : S2EnclA b f A) (hB : S2EnclA b g (.lin bv bg0 .zero)) :
    S2EnclA b (fun x => f x * g x) (s2MulLin0K (mkSBox2 b) A bv bg0) := by
  have hm := s2_mulA hv hA hB
  set sb := mkSBox2 b
  cases A with
  | const av =>
    cases av <;> simpa only [s2MulLin0K, s2Mul, s2MulKK_eqA, s2MulK, siMul56_zero_l, siMul56_zero_r]
      using hm
  | lin av ag0 ag1 =>
    refine sActiveEncl_transfer_memA hm
      (by simp only [embedSJet2A, s2MulLin0K, s2Mul, siMul56K_eq, SJet56.val])
      (fun i hi => by fin_cases i <;> simp [embedSBox2A, SBoxA.get, embedSJet2A, s2MulLin0K, s2Mul,
        SJet56.getG, SVec6.get, siAddK_eq, siMul56K_eq, siMul56_zero_l, siAdd_zero_l] at hi ⊢)
      ?_ (by simp [s2MulLin0K, embedSJet2A]) (by simp [s2MulLin0K, embedSJet2A])
      (fun _ _ _ hY => by
        simp only [s2MulLin0K, embedSJet2A, SJet56.full.injEq] at hY
        rcases hY with ⟨_, _, rfl⟩
        simp [embedSBox2A])
    intro i j hi hj v hv'
    fin_cases i <;> fin_cases j <;> simp only [embedSBox2A, SBoxA.get, Bool.false_eq_true] at hi hj
    · simpa only [embedSJet2A, s2MulLin0K, s2Mul, s2MulELin, SJet56.getE, SHess6.get, siDblK_eq,
      siMul56K_eq, siAdd_commA, siMul56_commA,
        show siDbl (siMul56 bg0 ag0) = siAdd (siMul56 bg0 ag0) (siMul56 bg0 ag0) by
          cases siMul56 bg0 ag0 <;> simp [siDbl, siAdd, siAddP, siAddN, siAddM]] using hv'
    · simpa only [embedSJet2A, s2MulLin0K, s2Mul, s2MulELin, SJet56.getE, SHess6.get, siMul56K_eq,
      siMul56_zero_l, siMul56_zero_r, siAdd_zero_l, siMul56_commA] using hv'
    · simpa only [embedSJet2A, s2MulLin0K, s2Mul, s2MulELin, SJet56.getE, SHess6.get, siMul56K_eq,
      siMul56_zero_l, siMul56_zero_r, siAdd_zero_l, siMul56_commA] using hv'
    · simpa only [embedSJet2A, s2MulLin0K, s2Mul, s2MulELin, SJet56.getE, SHess6.get,
      siMul56_zero_l, siMul56_zero_r, siAdd_zero_l] using hv'
  | full av ag0 ag1 a00 a10 a11 =>
    refine sActiveEncl_transfer_memA hm
      (by simp only [embedSJet2A, s2MulLin0K, s2Mul, siMul56K_eq, SJet56.val])
      (fun i hi => by fin_cases i <;> simp [embedSBox2A, SBoxA.get, embedSJet2A, s2MulLin0K, s2Mul,
        SJet56.getG, SVec6.get, siAddK_eq, siMul56K_eq, siMul56_zero_l, siAdd_zero_l] at hi ⊢)
      ?_ (by simp [s2MulLin0K, embedSJet2A]) (by simp [s2MulLin0K, embedSJet2A])
      (fun _ _ _ hY => by
        simp only [s2MulLin0K, embedSJet2A, SJet56.full.injEq] at hY
        rcases hY with ⟨_, _, rfl⟩
        simp [embedSBox2A])
    intro i j hi hj v hv'
    have hbvB : V2Sound.siMem (siInflate bv (natCeilShift56 (wAbs sb.w0 bg0))) (pull2To6A g
      (V2Sound.boxMidV2 (box2To6A b))) :=
      V2Sound.siMem_inflate hB.v_mem (by rw [sub_self, abs_zero]; positivity)
    fin_cases i <;> fin_cases j <;> simp only [embedSBox2A, SBoxA.get, Bool.false_eq_true] at hi hj
    · dsimp only [embedSJet2A, s2MulLin0K, s2Mul, s2MulE, SJet56.getE, SHess6.get] at hv' ⊢
      simp only [s2Row0K_eqA, siInflateK_eq, siAddK_eq, siMul56K_eq, siDblK_eq, natCeilShift56K_eq,
        wAbsK_eq,
        show wAbs sb.w1 .zero = 0 from rfl, Nat.add_zero, siMul56_commA (siInflate ag0 _)] at hv' ⊢
      have he00 := hA.e_mem 0 0 hi hi (V2Sound.boxMidV2 (box2To6A b)) (boxMidV2_memA hv)
      have hpa0 : V2Sound.siMem (siInflate ag0 (s2Row0 sb.w0 sb.w1 a00 a10)) (partial1 0 (pull2To6A
        f) (V2Sound.boxMidV2 (box2To6A b))) :=
        V2Sound.siMem_inflate (hA.g_mem 0 hi) (by rw [sub_self, abs_zero]; positivity)
      have hbg0 := hB.g_mem 0 hi
      exact siMem_reassoc_dbl (siValid_of_siMem (V2Sound.siMem_mul56 hbg0 hpa0)) (siValid_of_siMem
        (V2Sound.siMem_mul56 he00 hbvB)) hv'
    · simpa only [embedSJet2A, s2MulLin0K, s2Mul, s2MulE, SJet56.getE, SHess6.get, s2Row1K_eqA,
        siInflateK_eq, siAddK_eq, siMul56K_eq, natCeilShift56K_eq, wAbsK_eq,
        show wAbs sb.w1 .zero = 0 from rfl, Nat.add_zero, siMul56_zero_l, siAdd_zero_l,
          siMul56_commA] using hv'
    · simpa only [embedSJet2A, s2MulLin0K, s2Mul, s2MulE, SJet56.getE, SHess6.get, s2Row1K_eqA,
        siInflateK_eq, siAddK_eq, siMul56K_eq, natCeilShift56K_eq, wAbsK_eq,
        show wAbs sb.w1 .zero = 0 from rfl, Nat.add_zero, siMul56_zero_l, siAdd_zero_l,
          siMul56_commA] using hv'
    · simpa only [embedSJet2A, s2MulLin0K, s2Mul, s2MulE, SJet56.getE, SHess6.get,
        siInflateK_eq, siMul56K_eq, natCeilShift56K_eq, wAbsK_eq,
        show wAbs sb.w1 .zero = 0 from rfl, Nat.add_zero, siMul56_zero_l, siMul56_zero_r,
          siAdd_zero_l, siAdd_zero_r] using hv'

private theorem s2_mulLin1K_sound {b : CBox2} (hv : box2ValidB b = true)
    {f g : (Fin 2 → ℝ) → ℝ} {A : SJet2} {bv bg1 : SI}
    (hA : S2EnclA b f A) (hB : S2EnclA b g (.lin bv .zero bg1)) :
    S2EnclA b (fun x => f x * g x) (s2MulLin1K (mkSBox2 b) A bv bg1) := by
  have hm := s2_mulA hv hA hB
  set sb := mkSBox2 b
  cases A with
  | const av =>
    cases av <;> simpa only [s2MulLin1K, s2Mul, s2MulKK_eqA, s2MulK, siMul56_zero_l, siMul56_zero_r]
      using hm
  | lin av ag0 ag1 =>
    refine sActiveEncl_transfer_memA hm
      (by simp only [embedSJet2A, s2MulLin1K, s2Mul, siMul56K_eq, SJet56.val])
      (fun i hi => by fin_cases i <;> simp [embedSBox2A, SBoxA.get, embedSJet2A, s2MulLin1K, s2Mul,
        SJet56.getG, SVec6.get, siAddK_eq, siMul56K_eq, siMul56_zero_l, siAdd_zero_l] at hi ⊢)
      ?_ (by simp [s2MulLin1K, embedSJet2A]) (by simp [s2MulLin1K, embedSJet2A])
      (fun _ _ _ hY => by
        simp only [s2MulLin1K, embedSJet2A, SJet56.full.injEq] at hY
        rcases hY with ⟨_, _, rfl⟩
        simp [embedSBox2A])
    intro i j hi hj v hv'
    fin_cases i <;> fin_cases j <;> simp only [embedSBox2A, SBoxA.get, Bool.false_eq_true] at hi hj
    · simpa only [embedSJet2A, s2MulLin1K, s2Mul, s2MulELin, SJet56.getE, SHess6.get,
      siMul56_zero_l, siMul56_zero_r, siAdd_zero_l] using hv'
    · simpa only [embedSJet2A, s2MulLin1K, s2Mul, s2MulELin, SJet56.getE, SHess6.get, siMul56K_eq,
      siMul56_zero_l, siMul56_zero_r, siAdd_zero_r, siMul56_commA] using hv'
    · simpa only [embedSJet2A, s2MulLin1K, s2Mul, s2MulELin, SJet56.getE, SHess6.get, siMul56K_eq,
      siMul56_zero_l, siMul56_zero_r, siAdd_zero_r, siMul56_commA] using hv'
    · simpa only [embedSJet2A, s2MulLin1K, s2Mul, s2MulELin, SJet56.getE, SHess6.get, siDblK_eq,
      siMul56K_eq, siAdd_commA, siMul56_commA,
        show siDbl (siMul56 bg1 ag1) = siAdd (siMul56 bg1 ag1) (siMul56 bg1 ag1) by
          cases siMul56 bg1 ag1 <;> simp [siDbl, siAdd, siAddP, siAddN, siAddM]] using hv'
  | full av ag0 ag1 a00 a10 a11 =>
    refine sActiveEncl_transfer_memA hm
      (by simp only [embedSJet2A, s2MulLin1K, s2Mul, siMul56K_eq, SJet56.val])
      (fun i hi => by fin_cases i <;> simp [embedSBox2A, SBoxA.get, embedSJet2A, s2MulLin1K, s2Mul,
        SJet56.getG, SVec6.get, siAddK_eq, siMul56K_eq, siMul56_zero_l, siAdd_zero_l] at hi ⊢)
      ?_ (by simp [s2MulLin1K, embedSJet2A]) (by simp [s2MulLin1K, embedSJet2A])
      (fun _ _ _ hY => by
        simp only [s2MulLin1K, embedSJet2A, SJet56.full.injEq] at hY
        rcases hY with ⟨_, _, rfl⟩
        simp [embedSBox2A])
    intro i j hi hj v hv'
    have hbvB : V2Sound.siMem (siInflate bv (natCeilShift56 (wAbs sb.w1 bg1))) (pull2To6A g
      (V2Sound.boxMidV2 (box2To6A b))) :=
      V2Sound.siMem_inflate hB.v_mem (by rw [sub_self, abs_zero]; positivity)
    fin_cases i <;> fin_cases j <;> simp only [embedSBox2A, SBoxA.get, Bool.false_eq_true] at hi hj
    · simpa only [embedSJet2A, s2MulLin1K, s2Mul, s2MulE, SJet56.getE, SHess6.get,
        siInflateK_eq, siMul56K_eq, natCeilShift56K_eq, wAbsK_eq,
        show wAbs sb.w0 .zero = 0 from rfl, Nat.zero_add, siMul56_zero_l, siMul56_zero_r,
          siAdd_zero_l, siAdd_zero_r] using hv'
    · dsimp only [embedSJet2A, s2MulLin1K, s2Mul, s2MulE, SJet56.getE, SHess6.get] at hv' ⊢
      simp only [s2Row0K_eqA, siInflateK_eq, siAddK_eq, siMul56K_eq, natCeilShift56K_eq, wAbsK_eq,
        show wAbs sb.w0 .zero = 0 from rfl, Nat.zero_add, siMul56_zero_r, siAdd_zero_r] at hv' ⊢
      rwa [siAdd_commA]
    · dsimp only [embedSJet2A, s2MulLin1K, s2Mul, s2MulE, SJet56.getE, SHess6.get] at hv' ⊢
      simp only [s2Row0K_eqA, siInflateK_eq, siAddK_eq, siMul56K_eq, natCeilShift56K_eq, wAbsK_eq,
        show wAbs sb.w0 .zero = 0 from rfl, Nat.zero_add, siMul56_zero_r, siAdd_zero_r] at hv' ⊢
      rwa [siAdd_commA]
    · dsimp only [embedSJet2A, s2MulLin1K, s2Mul, s2MulE, SJet56.getE, SHess6.get] at hv' ⊢
      simp only [s2Row1K_eqA, siInflateK_eq, siAddK_eq, siMul56K_eq, siDblK_eq, natCeilShift56K_eq,
        wAbsK_eq,
        show wAbs sb.w0 .zero = 0 from rfl, Nat.zero_add, siMul56_commA (siInflate ag1 _)] at hv' ⊢
      have he11 := hA.e_mem 1 1 hi hi (V2Sound.boxMidV2 (box2To6A b)) (boxMidV2_memA hv)
      have hpa1 : V2Sound.siMem (siInflate ag1 (s2Row1 sb.w0 sb.w1 a10 a11)) (partial1 1 (pull2To6A
        f) (V2Sound.boxMidV2 (box2To6A b))) :=
        V2Sound.siMem_inflate (hA.g_mem 1 hi) (by rw [sub_self, abs_zero]; positivity)
      have hbg1 := hB.g_mem 1 hi
      exact siMem_reassoc_dbl (siValid_of_siMem (V2Sound.siMem_mul56 hbg1 hpa1)) (siValid_of_siMem
        (V2Sound.siMem_mul56 he11 hbvB)) hv'

/-! ## 4. Analytic 2D Polynomial `S2EnclA` Builder -/

private theorem partial1_eq_of_upd2 {i : Fin 6} {f : (Fin 6 → ℝ) → ℝ} {x : Fin 6 → ℝ} {d : ℝ}
    (hf : DifferentiableAt ℝ f x)
    (hd : HasDerivAt (fun t : ℝ => f (Function.update x i t)) d (x i)) :
    partial1 i f x = d := by
  have hupd_eq : (fun t : ℝ => Function.update x i t) = fun t : ℝ => x + (t - x i) • coord i := by
    funext t k; by_cases h : k = i <;> simp [coord, h]
  have hupd : HasDerivAt (fun t : ℝ => Function.update x i t) (coord i) (x i) := by
    rw [hupd_eq]; simpa using (((hasDerivAt_id (x i)).sub_const (x i)).smul_const (coord
      i)).const_add x
  have hfx : HasFDerivAt f (fderiv ℝ f x) (Function.update x i (x i)) := by
    rw [Function.update_eq_self]; exact hf.hasFDerivAt
  exact (hfx.comp_hasDerivAt (x i) hupd).unique hd

private theorem s2Encl_of_poly2 {b : CBox2} (hv : box2ValidB b = true)
    (f f0 f1 f00 f10 f11 : ℝ → ℝ → ℝ) (v g0 g1 e00 e10 e11 : SI)
    (hdiff : ∀ x : Fin 6 → ℝ, ContDiffAt ℝ 2 (fun y : Fin 6 → ℝ => f (y 0) (y 1)) x)
    (hdiff0 : ∀ x : Fin 6 → ℝ, DifferentiableAt ℝ (fun y : Fin 6 → ℝ => f0 (y 0) (y 1)) x)
    (hdiff1 : ∀ x : Fin 6 → ℝ, DifferentiableAt ℝ (fun y : Fin 6 → ℝ => f1 (y 0) (y 1)) x)
    (hd0 : ∀ a c, HasDerivAt (fun t => f t c) (f0 a c) a)
    (hd1 : ∀ a c, HasDerivAt (fun t => f a t) (f1 a c) c)
    (hd00 : ∀ a c, HasDerivAt (fun t => f0 t c) (f00 a c) a)
    (hd01 : ∀ a c, HasDerivAt (fun t => f0 a t) (f10 a c) c)
    (hd10 : ∀ a c, HasDerivAt (fun t => f1 t c) (f10 a c) a)
    (hd11 : ∀ a c, HasDerivAt (fun t => f1 a t) (f11 a c) c)
    (hv_m : V2Sound.siMem v (f (V2Sound.boxMidV2 (box2To6A b) 0) (V2Sound.boxMidV2 (box2To6A b) 1)))
    (hg0_m : V2Sound.siMem g0 (f0 (V2Sound.boxMidV2 (box2To6A b) 0) (V2Sound.boxMidV2 (box2To6A b)
      1)))
    (hg1_m : V2Sound.siMem g1 (f1 (V2Sound.boxMidV2 (box2To6A b) 0) (V2Sound.boxMidV2 (box2To6A b)
      1)))
    (he_m : ∀ ξ0 ξ1 : ℝ,
      |ξ0 - V2Sound.boxMidV2 (box2To6A b) 0| ≤ ((mkSBox2 b).w0 : ℝ) / (pSNat56 : ℝ) →
      |ξ1 - V2Sound.boxMidV2 (box2To6A b) 1| ≤ ((mkSBox2 b).w1 : ℝ) / (pSNat56 : ℝ) →
      V2Sound.siMem e00 (f00 ξ0 ξ1) ∧ V2Sound.siMem e10 (f10 ξ0 ξ1) ∧ V2Sound.siMem e11 (f11 ξ0 ξ1))
        :
    S2EnclA b (fun x => f (x 0) (x 1)) (.full v g0 g1 e00 e10 e11) := by
  have hb := embedSBox2A_ok hv
  have hp0 : ∀ x : Fin 6 → ℝ, partial1 0 (pull2To6A fun y => f (y 0) (y 1)) x = f0 (x 0) (x 1) :=
    fun x =>
    partial1_eq_of_upd2 ((hdiff x).differentiableAt (by decide)) (by
      simpa [pull2To6A, proj6To2A, vec2] using hd0 (x 0) (x 1))
  have hp1 : ∀ x : Fin 6 → ℝ, partial1 1 (pull2To6A fun y => f (y 0) (y 1)) x = f1 (x 0) (x 1) :=
    fun x =>
    partial1_eq_of_upd2 ((hdiff x).differentiableAt (by decide)) (by
      simpa [pull2To6A, proj6To2A, vec2] using hd1 (x 0) (x 1))
  have hp00 : ∀ x : Fin 6 → ℝ, partial2 0 0 (pull2To6A fun y => f (y 0) (y 1)) x = f00 (x 0) (x 1)
    := fun x => by
    unfold partial2; rw [show (fun y => partial1 0 (pull2To6A fun z => f (z 0) (z 1)) y) = fun y =>
      f0 (y 0) (y 1) from funext hp0]
    exact partial1_eq_of_upd2 (hdiff0 x) (by simpa using hd00 (x 0) (x 1))
  have hp10 : ∀ x : Fin 6 → ℝ, partial2 1 0 (pull2To6A fun y => f (y 0) (y 1)) x = f10 (x 0) (x 1)
    := fun x => by
    unfold partial2; rw [show (fun y => partial1 0 (pull2To6A fun z => f (z 0) (z 1)) y) = fun y =>
      f0 (y 0) (y 1) from funext hp0]
    exact partial1_eq_of_upd2 (hdiff0 x) (by simpa using hd01 (x 0) (x 1))
  have hp01 : ∀ x : Fin 6 → ℝ, partial2 0 1 (pull2To6A fun y => f (y 0) (y 1)) x = f10 (x 0) (x 1)
    := fun x => by
    unfold partial2; rw [show (fun y => partial1 1 (pull2To6A fun z => f (z 0) (z 1)) y) = fun y =>
      f1 (y 0) (y 1) from funext hp1]
    exact partial1_eq_of_upd2 (hdiff1 x) (by simpa using hd10 (x 0) (x 1))
  have hp11 : ∀ x : Fin 6 → ℝ, partial2 1 1 (pull2To6A fun y => f (y 0) (y 1)) x = f11 (x 0) (x 1)
    := fun x => by
    unfold partial2; rw [show (fun y => partial1 1 (pull2To6A fun z => f (z 0) (z 1)) y) = fun y =>
      f1 (y 0) (y 1) from funext hp1]
    exact partial1_eq_of_upd2 (hdiff1 x) (by simpa using hd11 (x 0) (x 1))
  refine {
    diff2 := fun x _ => hdiff x
    v_mem := hv_m
    g_mem := fun i hi => by
      fin_cases i <;> dsimp only at hi ⊢
      · rw [show (⟨0, by decide⟩ : Fin 6) = 0 from rfl, hp0]; exact hg0_m
      · rw [show (⟨1, by decide⟩ : Fin 6) = 1 from rfl, hp1]; exact hg1_m
      · simp [embedSBox2A, SBoxA.get] at hi
      · simp [embedSBox2A, SBoxA.get] at hi
      · simp [embedSBox2A, SBoxA.get] at hi
      · simp [embedSBox2A, SBoxA.get] at hi
    e_mem := fun i j hi hj ξ hξ => by
      have hξ0 := V2Sound.sBoxOk_delta_bound hb hξ 0
      have hξ1 := V2Sound.sBoxOk_delta_bound hb hξ 1
      obtain ⟨h00m, h10m, h11m⟩ := he_m (ξ 0) (ξ 1) hξ0 hξ1
      fin_cases i <;> fin_cases j <;> dsimp only at hi hj ⊢ <;>
        first
        | (rw [show (⟨0, by decide⟩ : Fin 6) = 0 from rfl, hp00]; exact h00m)
        | (rw [show (⟨1, by decide⟩ : Fin 6) = 1 from rfl, show (⟨0, by decide⟩ : Fin 6) = 0 from
          rfl, hp10]; exact h10m)
        | (rw [show (⟨0, by decide⟩ : Fin 6) = 0 from rfl, show (⟨1, by decide⟩ : Fin 6) = 1 from
          rfl, hp01]; exact h10m)
        | (rw [show (⟨1, by decide⟩ : Fin 6) = 1 from rfl, hp11]; exact h11m)
        | (simp [embedSBox2A, SBoxA.get] at hi hj)
    const_ok := fun _ hc => by cases hc
    lin_ok := fun _ _ hl => by cases hl
    hess_rows := fun _ _ _ _ => by simp [embedSBox2A] }

private theorem hasDerivAt_poly5 (a0 a1 a2 a3 a4 a5 t : ℝ) :
    HasDerivAt (fun s => a0 + a1 * s + a2 * s ^ 2 + a3 * s ^ 3 + a4 * s ^ 4 + a5 * s ^ 5)
      (a1 + 2 * a2 * t + 3 * a3 * t ^ 2 + 4 * a4 * t ^ 3 + 5 * a5 * t ^ 4) t := by
  have h0 : HasDerivAt (fun _ : ℝ => a0) 0 t := hasDerivAt_const t a0
  have h1 : HasDerivAt (fun s : ℝ => a1 * s) a1 t := by simpa using (hasDerivAt_id t).const_mul a1
  have h2 : HasDerivAt (fun s : ℝ => a2 * s ^ 2) (2 * a2 * t) t := by
    convert ((hasDerivAt_pow 2 t).const_mul a2) using 1; ring
  have h3 : HasDerivAt (fun s : ℝ => a3 * s ^ 3) (3 * a3 * t ^ 2) t := by
    convert ((hasDerivAt_pow 3 t).const_mul a3) using 1; ring
  have h4 : HasDerivAt (fun s : ℝ => a4 * s ^ 4) (4 * a4 * t ^ 3) t := by
    convert ((hasDerivAt_pow 4 t).const_mul a4) using 1; ring
  have h5 : HasDerivAt (fun s : ℝ => a5 * s ^ 5) (5 * a5 * t ^ 4) t := by
    convert ((hasDerivAt_pow 5 t).const_mul a5) using 1; ring
  convert ((((h0.add h1).add h2).add h3).add h4).add h5 using 1; ring

private theorem contDiffAt_coord2 (k : Fin 6) (x : Fin 6 → ℝ) :
    ContDiffAt ℝ 2 (fun y : Fin 6 → ℝ => y k) x :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 => ℝ) k).contDiff.contDiffAt

private theorem evalDelta_sound {b : CBox2} (hv : box2ValidB b = true)
    {K0 K1 K2 K3 : SI} {k0 k1 k2 k3 : ℝ}
    (hK0 : V2Sound.siMem K0 k0) (hK1 : V2Sound.siMem K1 k1)
    (hK2 : V2Sound.siMem K2 k2) (hK3 : V2Sound.siMem K3 k3) :
    let sb := mkSBox2 b
    let y0 := sb.c0; let y3 := sb.c1
    let Y0 := siInflateK y0 sb.w0; let Y3 := siInflateK y3 sb.w1
    let x0 := siMul56K y0 y0; let x3 := siMul56K y3 y3
    let X0 := siMul56K Y0 Y0; let X3 := siMul56K Y3 Y3
    let twoY0 := siDblK y0; let twoY3 := siDblK y3
    let twoX0 := siDblK x0; let twoX3 := siDblK x3
    let twoX0B := siDblK X0; let twoX3B := siDblK X3
    let x0x3 := siMul56K x0 x3; let X0X3 := siMul56K X0 X3
    let fourY0Y3 := siDblK (siDblK (siMul56K Y0 Y3))
    let k1Sub22B := siSubK (siSubK K1 twoX0B) twoX3B
    let dx0 := siAddK (siMul56K x3 (siSubK (siSubK K1 twoX0) x3)) K2
    let dx3 := siAddK (siMul56K x0 (siSubK (siSubK K1 x0) twoX3)) K3
    let deltaV := siAddK (siAddK (siMul56K x0x3 (siSubK (siSubK K1 x0) x3)) (siMul56K K2 x0))
                         (siAddK (siMul56K K3 x3) K0)
    let dx0B := siAddK (siMul56K X3 (siSubK (siSubK K1 twoX0B) X3)) K2
    let dx3B := siAddK (siMul56K X0 (siSubK (siSubK K1 X0) twoX3B)) K3
    let eightX0X3B := siDblK (siDblK (siDblK X0X3))
    S2EnclA b (fun x =>
      -(x 0 * x 0) * (x 0 * x 0) * (x 1 * x 1) - (x 0 * x 0) * (x 1 * x 1) * (x 1 * x 1) +
      k1 * (x 0 * x 0) * (x 1 * x 1) + k2 * (x 0 * x 0) + k3 * (x 1 * x 1) + k0)
      (.full deltaV (siMul56K twoY0 dx0) (siMul56K twoY3 dx3)
        (siSubK (siDblK dx0B) eightX0X3B) (siMul56K fourY0Y3 k1Sub22B) (siSubK (siDblK dx3B)
          eightX0X3B)) := by
  have hb := embedSBox2A_ok hv
  have hy0 := hb.c_mem 0; have hy3 := hb.c_mem 1
  dsimp only
  simp only [siInflateK_eq, siMul56K_eq, siDblK_eq, siAddK_eq, siSubK_eq]
  let f : ℝ → ℝ → ℝ := fun a c =>
    -(a * a) * (a * a) * (c * c) - (a * a) * (c * c) * (c * c) + k1 * (a * a) * (c * c) + k2 * (a *
      a) + k3 * (c * c) + k0
  let f0 : ℝ → ℝ → ℝ := fun a c => 2 * a * (c * c * (k1 - 2 * (a * a) - c * c) + k2)
  let f1 : ℝ → ℝ → ℝ := fun a c => 2 * c * (a * a * (k1 - a * a - 2 * (c * c)) + k3)
  let f00 : ℝ → ℝ → ℝ := fun a c => 2 * (c * c * (k1 - 2 * (a * a) - c * c) + k2) - 8 * (a * a * (c
    * c))
  let f10 : ℝ → ℝ → ℝ := fun a c => 4 * (a * c) * (k1 - 2 * (a * a) - 2 * (c * c))
  let f11 : ℝ → ℝ → ℝ := fun a c => 2 * (a * a * (k1 - a * a - 2 * (c * c)) + k3) - 8 * (a * a * (c
    * c))
  refine s2Encl_of_poly2 hv f f0 f1 f00 f10 f11 _ _ _ _ _ _
    (fun x => by dsimp [f]; fun_prop (disch := simp [contDiffAt_coord2]))
    (fun x => by dsimp [f0]; fun_prop (disch := simp [contDiffAt_coord2]))
    (fun x => by dsimp [f1]; fun_prop (disch := simp [contDiffAt_coord2]))
    (fun a c => by
      have h := hasDerivAt_poly5 (k3 * (c * c) + k0) 0 (-(c * c * (c * c)) + k1 * (c * c) + k2) 0
        (-(c * c)) 0 a
      convert h using 1 <;> [funext s; skip] <;> dsimp [f, f0] <;> ring)
    (fun a c => by
      have h := hasDerivAt_poly5 (k2 * (a * a) + k0) 0 (-(a * a * (a * a)) + k1 * (a * a) + k3) 0
        (-(a * a)) 0 c
      convert h using 1 <;> [funext s; skip] <;> dsimp [f, f1] <;> ring)
    (fun a c => by
      have h := hasDerivAt_poly5 0 (2 * (c * c * (k1 - c * c) + k2)) 0 (-4 * (c * c)) 0 0 a
      convert h using 1 <;> [funext s; skip] <;> dsimp [f0, f00] <;> ring)
    (fun a c => by
      have h := hasDerivAt_poly5 (2 * a * k2) 0 (2 * a * (k1 - 2 * (a * a))) 0 (-2 * a) 0 c
      convert h using 1 <;> [funext s; skip] <;> dsimp [f0, f10] <;> ring)
    (fun a c => by
      have h := hasDerivAt_poly5 (2 * c * k3) 0 (2 * c * (k1 - 2 * (c * c))) 0 (-2 * c) 0 a
      convert h using 1 <;> [funext s; skip] <;> dsimp [f1, f10] <;> ring)
    (fun a c => by
      have h := hasDerivAt_poly5 0 (2 * (a * a * (k1 - a * a) + k3)) 0 (-4 * (a * a)) 0 0 c
      convert h using 1 <;> [funext s; skip] <;> dsimp [f1, f11] <;> ring)
    ?_ ?_ ?_ ?_
  · have hx0 := V2Sound.siMem_mul56 hy0 hy0; have hx3 := V2Sound.siMem_mul56 hy3 hy3
    have h1 := V2Sound.siMem_add
      (V2Sound.siMem_add (V2Sound.siMem_mul56 (V2Sound.siMem_mul56 hx0 hx3) (V2Sound.siMem_sub
        (V2Sound.siMem_sub hK1 hx0) hx3)) (V2Sound.siMem_mul56 hK2 hx0))
      (V2Sound.siMem_add (V2Sound.siMem_mul56 hK3 hx3) hK0)
    have heq : f (V2Sound.boxMidV2 (box2To6A b) 0) (V2Sound.boxMidV2 (box2To6A b) 1) =
        ((V2Sound.boxMidV2 (box2To6A b) 0 * V2Sound.boxMidV2 (box2To6A b) 0) * (V2Sound.boxMidV2
          (box2To6A b) 1 * V2Sound.boxMidV2 (box2To6A b) 1) *
          (k1 - V2Sound.boxMidV2 (box2To6A b) 0 * V2Sound.boxMidV2 (box2To6A b) 0 - V2Sound.boxMidV2
            (box2To6A b) 1 * V2Sound.boxMidV2 (box2To6A b) 1) +
          k2 * (V2Sound.boxMidV2 (box2To6A b) 0 * V2Sound.boxMidV2 (box2To6A b) 0)) +
        (k3 * (V2Sound.boxMidV2 (box2To6A b) 1 * V2Sound.boxMidV2 (box2To6A b) 1) + k0) := by
      dsimp [f]
      ring
    rw [heq]; exact h1
  · have hx0 := V2Sound.siMem_mul56 hy0 hy0; have hx3 := V2Sound.siMem_mul56 hy3 hy3
    exact V2Sound.siMem_mul56 (siMem_dbl' hy0) (V2Sound.siMem_add (V2Sound.siMem_mul56 hx3
      (V2Sound.siMem_sub (V2Sound.siMem_sub hK1 (siMem_dbl' hx0)) hx3)) hK2)
  · have hx0 := V2Sound.siMem_mul56 hy0 hy0; have hx3 := V2Sound.siMem_mul56 hy3 hy3
    exact V2Sound.siMem_mul56 (siMem_dbl' hy3) (V2Sound.siMem_add (V2Sound.siMem_mul56 hx0
      (V2Sound.siMem_sub (V2Sound.siMem_sub hK1 hx0) (siMem_dbl' hx3))) hK3)
  · intro ξ0 ξ1 hdξ0 hdξ1
    have hY0 := V2Sound.siMem_inflate hy0 hdξ0; have hY3 := V2Sound.siMem_inflate hy3 hdξ1
    have hX0 := V2Sound.siMem_mul56 hY0 hY0; have hX3 := V2Sound.siMem_mul56 hY3 hY3
    refine ⟨?_, ?_, ?_⟩
    · exact V2Sound.siMem_sub (siMem_dbl' (V2Sound.siMem_add (V2Sound.siMem_mul56 hX3
      (V2Sound.siMem_sub (V2Sound.siMem_sub hK1 (siMem_dbl' hX0)) hX3)) hK2)) (siMem_oct'
      (V2Sound.siMem_mul56 hX0 hX3))
    · exact V2Sound.siMem_mul56 (siMem_quad' (V2Sound.siMem_mul56 hY0 hY3)) (V2Sound.siMem_sub
      (V2Sound.siMem_sub hK1 (siMem_dbl' hX0)) (siMem_dbl' hX3))
    · exact V2Sound.siMem_sub (siMem_dbl' (V2Sound.siMem_add (V2Sound.siMem_mul56 hX0
      (V2Sound.siMem_sub (V2Sound.siMem_sub hK1 hX0) (siMem_dbl' hX3))) hK3)) (siMem_oct'
      (V2Sound.siMem_mul56 hX0 hX3))

private theorem evalD4_0_sound {b : CBox2} (hv : box2ValidB b = true)
    {K1 K3 : SI} {k1 k3 : ℝ} (hK1 : V2Sound.siMem K1 k1) (hK3 : V2Sound.siMem K3 k3) :
    let sb := mkSBox2 b
    let y0 := sb.c0; let y3 := sb.c1
    let Y0 := siInflateK y0 sb.w0; let Y3 := siInflateK y3 sb.w1
    let x0 := siMul56K y0 y0; let x3 := siMul56K y3 y3
    let X0 := siMul56K Y0 Y0; let X3 := siMul56K Y3 Y3
    let twoY0 := siDblK y0; let twoY3 := siDblK y3
    let twoX0 := siDblK x0; let twoX3 := siDblK x3
    let twoX0B := siDblK X0; let twoX3B := siDblK X3
    let fourY0Y3 := siDblK (siDblK (siMul56K Y0 Y3))
    let k1Sub22 := siSubK (siSubK K1 twoX0) twoX3
    let k1Sub22B := siSubK (siSubK K1 twoX0B) twoX3B
    let dx3 := siAddK (siMul56K x0 (siSubK (siSubK K1 x0) twoX3)) K3
    S2EnclA b (fun x => -(x 0 * x 0) * (x 0 * x 0) - 2 * (x 0 * x 0) * (x 1 * x 1) + k1 * (x 0 * x
      0) + k3)
      (.full dx3 (siMul56K twoY0 k1Sub22) (siNegK (siDblK (siMul56K twoY3 x0)))
        (siDblK (siSubK k1Sub22B (siDblK twoX0B))) (siNegK (siDblK fourY0Y3)) (siNegK (siDblK
          twoX0B))) := by
  have hb := embedSBox2A_ok hv; have hy0 := hb.c_mem 0; have hy3 := hb.c_mem 1
  dsimp only; simp only [siInflateK_eq, siMul56K_eq, siDblK_eq, siAddK_eq, siSubK_eq, siNegK_eq]
  let f : ℝ → ℝ → ℝ := fun a c => -(a * a) * (a * a) - 2 * (a * a) * (c * c) + k1 * (a * a) + k3
  let f0 : ℝ → ℝ → ℝ := fun a c => 2 * a * (k1 - 2 * (a * a) - 2 * (c * c))
  let f1 : ℝ → ℝ → ℝ := fun a c => -(2 * (2 * c * (a * a)))
  let f00 : ℝ → ℝ → ℝ := fun a c => 2 * (k1 - 2 * (a * a) - 2 * (c * c) - 2 * (2 * (a * a)))
  let f10 : ℝ → ℝ → ℝ := fun a c => -(2 * (4 * (a * c)))
  let f11 : ℝ → ℝ → ℝ := fun a _ => -(2 * (2 * (a * a)))
  refine s2Encl_of_poly2 hv f f0 f1 f00 f10 f11 _ _ _ _ _ _
    (fun x => by dsimp [f]; fun_prop (disch := simp [contDiffAt_coord2]))
    (fun x => by dsimp [f0]; fun_prop (disch := simp [contDiffAt_coord2]))
    (fun x => by dsimp [f1]; fun_prop (disch := simp [contDiffAt_coord2]))
    (fun a c => by
      have h := hasDerivAt_poly5 k3 0 (k1 - 2 * (c * c)) 0 (-1) 0 a
      convert h using 1 <;> [funext s; skip] <;> dsimp [f, f0] <;> ring)
    (fun a c => by
      have h := hasDerivAt_poly5 (-(a * a * (a * a)) + k1 * (a * a) + k3) 0 (-2 * (a * a)) 0 0 0 c
      convert h using 1 <;> [funext s; skip] <;> dsimp [f, f1] <;> ring)
    (fun a c => by
      have h := hasDerivAt_poly5 0 (2 * (k1 - 2 * (c * c))) 0 (-4) 0 0 a
      convert h using 1 <;> [funext s; skip] <;> dsimp [f0, f00] <;> ring)
    (fun a c => by
      have h := hasDerivAt_poly5 (2 * a * (k1 - 2 * (a * a))) 0 (-4 * a) 0 0 0 c
      convert h using 1 <;> [funext s; skip] <;> dsimp [f0, f10] <;> ring)
    (fun a c => by
      have h := hasDerivAt_poly5 0 0 (-4 * c) 0 0 0 a
      convert h using 1 <;> [funext s; skip] <;> dsimp [f1, f10] <;> ring)
    (fun a c => by
      have h := hasDerivAt_poly5 0 (-4 * (a * a)) 0 0 0 0 c
      convert h using 1 <;> [funext s; skip] <;> dsimp [f1, f11] <;> ring)
    ?_ ?_ ?_ ?_
  · have hx0 := V2Sound.siMem_mul56 hy0 hy0; have hx3 := V2Sound.siMem_mul56 hy3 hy3
    have h1 := V2Sound.siMem_add (V2Sound.siMem_mul56 hx0 (V2Sound.siMem_sub (V2Sound.siMem_sub hK1
      hx0) (siMem_dbl' hx3))) hK3
    have heq : f (V2Sound.boxMidV2 (box2To6A b) 0) (V2Sound.boxMidV2 (box2To6A b) 1) =
        (V2Sound.boxMidV2 (box2To6A b) 0 * V2Sound.boxMidV2 (box2To6A b) 0) *
          (k1 - V2Sound.boxMidV2 (box2To6A b) 0 * V2Sound.boxMidV2 (box2To6A b) 0 - 2 *
            (V2Sound.boxMidV2 (box2To6A b) 1 * V2Sound.boxMidV2 (box2To6A b) 1)) + k3 := by
      dsimp [f]
      ring
    rw [heq]; exact h1
  · have hx0 := V2Sound.siMem_mul56 hy0 hy0; have hx3 := V2Sound.siMem_mul56 hy3 hy3
    exact V2Sound.siMem_mul56 (siMem_dbl' hy0) (V2Sound.siMem_sub (V2Sound.siMem_sub hK1 (siMem_dbl'
      hx0)) (siMem_dbl' hx3))
  · have hx0 := V2Sound.siMem_mul56 hy0 hy0
    exact V2Sound.siMem_neg (siMem_dbl' (V2Sound.siMem_mul56 (siMem_dbl' hy3) hx0))
  · intro ξ0 ξ1 hdξ0 hdξ1
    have hY0 := V2Sound.siMem_inflate hy0 hdξ0; have hY3 := V2Sound.siMem_inflate hy3 hdξ1
    have hX0 := V2Sound.siMem_mul56 hY0 hY0; have hX3 := V2Sound.siMem_mul56 hY3 hY3
    exact ⟨siMem_dbl' (V2Sound.siMem_sub (V2Sound.siMem_sub (V2Sound.siMem_sub hK1 (siMem_dbl' hX0))
      (siMem_dbl' hX3)) (siMem_dbl' (siMem_dbl' hX0))),
           V2Sound.siMem_neg (siMem_dbl' (siMem_quad' (V2Sound.siMem_mul56 hY0 hY3))),
           V2Sound.siMem_neg (siMem_dbl' (siMem_dbl' hX0))⟩

private theorem evalD4_3_sound {b : CBox2} (hv : box2ValidB b = true)
    {K1 K2 : SI} {k1 k2 : ℝ} (hK1 : V2Sound.siMem K1 k1) (hK2 : V2Sound.siMem K2 k2) :
    let sb := mkSBox2 b
    let y0 := sb.c0; let y3 := sb.c1
    let Y0 := siInflateK y0 sb.w0; let Y3 := siInflateK y3 sb.w1
    let x0 := siMul56K y0 y0; let x3 := siMul56K y3 y3
    let X0 := siMul56K Y0 Y0; let X3 := siMul56K Y3 Y3
    let twoY0 := siDblK y0; let twoY3 := siDblK y3
    let twoX0 := siDblK x0; let twoX3 := siDblK x3
    let twoX0B := siDblK X0; let twoX3B := siDblK X3
    let fourY0Y3 := siDblK (siDblK (siMul56K Y0 Y3))
    let k1Sub22 := siSubK (siSubK K1 twoX0) twoX3
    let k1Sub22B := siSubK (siSubK K1 twoX0B) twoX3B
    let dx0 := siAddK (siMul56K x3 (siSubK (siSubK K1 twoX0) x3)) K2
    S2EnclA b (fun x => -(x 1 * x 1) * (x 1 * x 1) - 2 * (x 0 * x 0) * (x 1 * x 1) + k1 * (x 1 * x
      1) + k2)
      (.full dx0 (siNegK (siDblK (siMul56K twoY0 x3))) (siMul56K twoY3 k1Sub22)
        (siNegK (siDblK twoX3B)) (siNegK (siDblK fourY0Y3)) (siDblK (siSubK k1Sub22B (siDblK
          twoX3B)))) := by
  have hb := embedSBox2A_ok hv; have hy0 := hb.c_mem 0; have hy3 := hb.c_mem 1
  dsimp only; simp only [siInflateK_eq, siMul56K_eq, siDblK_eq, siAddK_eq, siSubK_eq, siNegK_eq]
  let f : ℝ → ℝ → ℝ := fun a c => -(c * c) * (c * c) - 2 * (a * a) * (c * c) + k1 * (c * c) + k2
  let f0 : ℝ → ℝ → ℝ := fun a c => -(2 * (2 * a * (c * c)))
  let f1 : ℝ → ℝ → ℝ := fun a c => 2 * c * (k1 - 2 * (a * a) - 2 * (c * c))
  let f00 : ℝ → ℝ → ℝ := fun _ c => -(2 * (2 * (c * c)))
  let f10 : ℝ → ℝ → ℝ := fun a c => -(2 * (4 * (a * c)))
  let f11 : ℝ → ℝ → ℝ := fun a c => 2 * (k1 - 2 * (a * a) - 2 * (c * c) - 2 * (2 * (c * c)))
  refine s2Encl_of_poly2 hv f f0 f1 f00 f10 f11 _ _ _ _ _ _
    (fun x => by dsimp [f]; fun_prop (disch := simp [contDiffAt_coord2]))
    (fun x => by dsimp [f0]; fun_prop (disch := simp [contDiffAt_coord2]))
    (fun x => by dsimp [f1]; fun_prop (disch := simp [contDiffAt_coord2]))
    (fun a c => by
      have h := hasDerivAt_poly5 (-(c * c * (c * c)) + k1 * (c * c) + k2) 0 (-2 * (c * c)) 0 0 0 a
      convert h using 1 <;> [funext s; skip] <;> dsimp [f, f0] <;> ring)
    (fun a c => by
      have h := hasDerivAt_poly5 k2 0 (k1 - 2 * (a * a)) 0 (-1) 0 c
      convert h using 1 <;> [funext s; skip] <;> dsimp [f, f1] <;> ring)
    (fun a c => by
      have h := hasDerivAt_poly5 0 (-4 * (c * c)) 0 0 0 0 a
      convert h using 1 <;> [funext s; skip] <;> dsimp [f0, f00] <;> ring)
    (fun a c => by
      have h := hasDerivAt_poly5 0 0 (-4 * a) 0 0 0 c
      convert h using 1 <;> [funext s; skip] <;> dsimp [f0, f10] <;> ring)
    (fun a c => by
      have h := hasDerivAt_poly5 (2 * c * (k1 - 2 * (c * c))) 0 (-4 * c) 0 0 0 a
      convert h using 1 <;> [funext s; skip] <;> dsimp [f1, f10] <;> ring)
    (fun a c => by
      have h := hasDerivAt_poly5 0 (2 * (k1 - 2 * (a * a))) 0 (-4) 0 0 c
      convert h using 1 <;> [funext s; skip] <;> dsimp [f1, f11] <;> ring)
    ?_ ?_ ?_ ?_
  · have hx0 := V2Sound.siMem_mul56 hy0 hy0; have hx3 := V2Sound.siMem_mul56 hy3 hy3
    have h1 := V2Sound.siMem_add (V2Sound.siMem_mul56 hx3 (V2Sound.siMem_sub (V2Sound.siMem_sub hK1
      (siMem_dbl' hx0)) hx3)) hK2
    have heq : f (V2Sound.boxMidV2 (box2To6A b) 0) (V2Sound.boxMidV2 (box2To6A b) 1) =
        (V2Sound.boxMidV2 (box2To6A b) 1 * V2Sound.boxMidV2 (box2To6A b) 1) *
          (k1 - 2 * (V2Sound.boxMidV2 (box2To6A b) 0 * V2Sound.boxMidV2 (box2To6A b) 0) -
            V2Sound.boxMidV2 (box2To6A b) 1 * V2Sound.boxMidV2 (box2To6A b) 1) + k2 := by
      dsimp [f]
      ring
    rw [heq]; exact h1
  · have hx3 := V2Sound.siMem_mul56 hy3 hy3
    exact V2Sound.siMem_neg (siMem_dbl' (V2Sound.siMem_mul56 (siMem_dbl' hy0) hx3))
  · have hx0 := V2Sound.siMem_mul56 hy0 hy0; have hx3 := V2Sound.siMem_mul56 hy3 hy3
    exact V2Sound.siMem_mul56 (siMem_dbl' hy3) (V2Sound.siMem_sub (V2Sound.siMem_sub hK1 (siMem_dbl'
      hx0)) (siMem_dbl' hx3))
  · intro ξ0 ξ1 hdξ0 hdξ1
    have hY0 := V2Sound.siMem_inflate hy0 hdξ0; have hY3 := V2Sound.siMem_inflate hy3 hdξ1
    have hX0 := V2Sound.siMem_mul56 hY0 hY0; have hX3 := V2Sound.siMem_mul56 hY3 hY3
    exact ⟨V2Sound.siMem_neg (siMem_dbl' (siMem_dbl' hX3)),
           V2Sound.siMem_neg (siMem_dbl' (siMem_quad' (V2Sound.siMem_mul56 hY0 hY3))),
           siMem_dbl' (V2Sound.siMem_sub (V2Sound.siMem_sub (V2Sound.siMem_sub hK1 (siMem_dbl' hX0))
             (siMem_dbl' hX3)) (siMem_dbl' (siMem_dbl' hX3)))⟩

private theorem mkBilinD4_sound {b : CBox2} (hv : box2ValidB b = true)
    {sa sb_i sc : SI} {ra rb rc : ℝ}
    (ha : V2Sound.siMem sa ra) (hb_i : V2Sound.siMem sb_i rb) (hc : V2Sound.siMem sc rc) :
    let sb := mkSBox2 b
    let y0 := sb.c0; let y3 := sb.c1
    let Y0 := siInflateK y0 sb.w0; let Y3 := siInflateK y3 sb.w1
    let x0 := siMul56K y0 y0; let x3 := siMul56K y3 y3
    let X0 := siMul56K Y0 Y0; let X3 := siMul56K Y3 Y3
    S2EnclA b (fun x => (x 0 * x 0) * (x 1 * x 1) + ra * (x 0 * x 0) + rb * (x 1 * x 1) + rc)
      (mkBilinD4K x0 x3 (siDblK y0) (siDblK y3) X0 X3 (siDblK (siDblK (siMul56K Y0 Y3))) (siMul56K
        x0 x3) sa sb_i sc) := by
  have hbo := embedSBox2A_ok hv; have hy0 := hbo.c_mem 0; have hy3 := hbo.c_mem 1
  dsimp only [mkBilinD4K]; simp only [siInflateK_eq, siMul56K_eq, siDblK_eq, siAddK_eq]
  let f : ℝ → ℝ → ℝ := fun a c => (a * a) * (c * c) + ra * (a * a) + rb * (c * c) + rc
  let f0 : ℝ → ℝ → ℝ := fun a c => 2 * a * (c * c + ra)
  let f1 : ℝ → ℝ → ℝ := fun a c => 2 * c * (a * a + rb)
  let f00 : ℝ → ℝ → ℝ := fun _ c => 2 * (c * c + ra)
  let f10 : ℝ → ℝ → ℝ := fun a c => 4 * (a * c)
  let f11 : ℝ → ℝ → ℝ := fun a _ => 2 * (a * a + rb)
  refine s2Encl_of_poly2 hv f f0 f1 f00 f10 f11 _ _ _ _ _ _
    (fun x => by dsimp [f]; fun_prop (disch := simp [contDiffAt_coord2]))
    (fun x => by dsimp [f0]; fun_prop (disch := simp [contDiffAt_coord2]))
    (fun x => by dsimp [f1]; fun_prop (disch := simp [contDiffAt_coord2]))
    (fun a c => by
      have h := hasDerivAt_poly5 (rb * (c * c) + rc) 0 (c * c + ra) 0 0 0 a
      convert h using 1 <;> [funext s; skip] <;> dsimp [f, f0] <;> ring)
    (fun a c => by
      have h := hasDerivAt_poly5 (ra * (a * a) + rc) 0 (a * a + rb) 0 0 0 c
      convert h using 1 <;> [funext s; skip] <;> dsimp [f, f1] <;> ring)
    (fun a c => by
      have h := hasDerivAt_poly5 0 (2 * (c * c + ra)) 0 0 0 0 a
      convert h using 1 <;> [funext s; skip] <;> dsimp [f0, f00] <;> ring)
    (fun a c => by
      have h := hasDerivAt_poly5 (2 * a * ra) 0 (2 * a) 0 0 0 c
      convert h using 1 <;> [funext s; skip] <;> dsimp [f0, f10] <;> ring)
    (fun a c => by
      have h := hasDerivAt_poly5 (2 * c * rb) 0 (2 * c) 0 0 0 a
      convert h using 1 <;> [funext s; skip] <;> dsimp [f1, f10] <;> ring)
    (fun a c => by
      have h := hasDerivAt_poly5 0 (2 * (a * a + rb)) 0 0 0 0 c
      convert h using 1 <;> [funext s; skip] <;> dsimp [f1, f11] <;> ring)
    ?_ ?_ ?_ ?_
  · have hx0 := V2Sound.siMem_mul56 hy0 hy0; have hx3 := V2Sound.siMem_mul56 hy3 hy3
    have h1 := V2Sound.siMem_add (V2Sound.siMem_add (V2Sound.siMem_mul56 hx0 hx3)
      (V2Sound.siMem_mul56 ha hx0)) (V2Sound.siMem_add (V2Sound.siMem_mul56 hb_i hx3) hc)
    have heq : f (V2Sound.boxMidV2 (box2To6A b) 0) (V2Sound.boxMidV2 (box2To6A b) 1) =
        ((V2Sound.boxMidV2 (box2To6A b) 0 * V2Sound.boxMidV2 (box2To6A b) 0) * (V2Sound.boxMidV2
          (box2To6A b) 1 * V2Sound.boxMidV2 (box2To6A b) 1) +
          ra * (V2Sound.boxMidV2 (box2To6A b) 0 * V2Sound.boxMidV2 (box2To6A b) 0)) +
        (rb * (V2Sound.boxMidV2 (box2To6A b) 1 * V2Sound.boxMidV2 (box2To6A b) 1) + rc) := by
      dsimp [f]
      ring
    rw [heq]; exact h1
  · have hx3 := V2Sound.siMem_mul56 hy3 hy3
    exact V2Sound.siMem_mul56 (siMem_dbl' hy0) (V2Sound.siMem_add hx3 ha)
  · have hx0 := V2Sound.siMem_mul56 hy0 hy0
    exact V2Sound.siMem_mul56 (siMem_dbl' hy3) (V2Sound.siMem_add hx0 hb_i)
  · intro ξ0 ξ1 hdξ0 hdξ1
    have hY0 := V2Sound.siMem_inflate hy0 hdξ0; have hY3 := V2Sound.siMem_inflate hy3 hdξ1
    have hX0 := V2Sound.siMem_mul56 hY0 hY0; have hX3 := V2Sound.siMem_mul56 hY3 hY3
    exact ⟨siMem_dbl' (V2Sound.siMem_add hX3 ha), siMem_quad' (V2Sound.siMem_mul56 hY0 hY3),
      siMem_dbl' (V2Sound.siMem_add hX0 hb_i)⟩

private noncomputable def poly2DPartialZero (p : Poly2D) (a c : ℝ) : ℝ :=
  let r10 := (qrVal p.c10 : ℝ)
  let r11 := (qrVal p.c11 : ℝ)
  let r12 := (qrVal p.c12 : ℝ)
  let r13 := (qrVal p.c13 : ℝ)
  let r14 := (qrVal p.c14 : ℝ)
  let r20 := (qrVal p.c20 : ℝ)
  let r21 := (qrVal p.c21 : ℝ)
  let r22 := (qrVal p.c22 : ℝ)
  let r23 := (qrVal p.c23 : ℝ)
  let r30 := (qrVal p.c30 : ℝ)
  let r31 := (qrVal p.c31 : ℝ)
  let r32 := (qrVal p.c32 : ℝ)
  let r40 := (qrVal p.c40 : ℝ)
  let r41 := (qrVal p.c41 : ℝ)
  let r50 := (qrVal p.c50 : ℝ)
  let u := a - (qrVal p.m1 : ℝ)
  let v := c - (qrVal p.m4 : ℝ)
  (r10 + r11*v + r12*v^2 + r13*v^3 + r14*v^4) +
  2*(r20 + r21*v + r22*v^2 + r23*v^3)*u +
  3*(r30 + r31*v + r32*v^2)*u^2 + 4*(r40 + r41*v)*u^3 + 5*r50*u^4

private noncomputable def poly2DPartialOne (p : Poly2D) (a c : ℝ) : ℝ :=
  let r01 := (qrVal p.c01 : ℝ)
  let r02 := (qrVal p.c02 : ℝ)
  let r03 := (qrVal p.c03 : ℝ)
  let r04 := (qrVal p.c04 : ℝ)
  let r05 := (qrVal p.c05 : ℝ)
  let r11 := (qrVal p.c11 : ℝ)
  let r12 := (qrVal p.c12 : ℝ)
  let r13 := (qrVal p.c13 : ℝ)
  let r14 := (qrVal p.c14 : ℝ)
  let r21 := (qrVal p.c21 : ℝ)
  let r22 := (qrVal p.c22 : ℝ)
  let r23 := (qrVal p.c23 : ℝ)
  let r31 := (qrVal p.c31 : ℝ)
  let r32 := (qrVal p.c32 : ℝ)
  let r41 := (qrVal p.c41 : ℝ)
  let u := a - (qrVal p.m1 : ℝ)
  let v := c - (qrVal p.m4 : ℝ)
  (r01 + 2*r02*v + 3*r03*v^2 + 4*r04*v^3 + 5*r05*v^4) +
  (r11 + 2*r12*v + 3*r13*v^2 + 4*r14*v^3)*u +
  (r21 + 2*r22*v + 3*r23*v^2)*u^2 + (r31 + 2*r32*v)*u^3 + r41*u^4

private noncomputable def poly2DPartialZeroZero (p : Poly2D) (a c : ℝ) : ℝ :=
  let r20 := (qrVal p.c20 : ℝ)
  let r21 := (qrVal p.c21 : ℝ)
  let r22 := (qrVal p.c22 : ℝ)
  let r23 := (qrVal p.c23 : ℝ)
  let r30 := (qrVal p.c30 : ℝ)
  let r31 := (qrVal p.c31 : ℝ)
  let r32 := (qrVal p.c32 : ℝ)
  let r40 := (qrVal p.c40 : ℝ)
  let r41 := (qrVal p.c41 : ℝ)
  let r50 := (qrVal p.c50 : ℝ)
  let u := a - (qrVal p.m1 : ℝ)
  let v := c - (qrVal p.m4 : ℝ)
  2*(r20 + r21*v + r22*v^2 + r23*v^3) +
  6*(r30 + r31*v + r32*v^2)*u + 12*(r40 + r41*v)*u^2 + 20*r50*u^3

private noncomputable def poly2DPartialOneZero (p : Poly2D) (a c : ℝ) : ℝ :=
  let r11 := (qrVal p.c11 : ℝ)
  let r12 := (qrVal p.c12 : ℝ)
  let r13 := (qrVal p.c13 : ℝ)
  let r14 := (qrVal p.c14 : ℝ)
  let r21 := (qrVal p.c21 : ℝ)
  let r22 := (qrVal p.c22 : ℝ)
  let r23 := (qrVal p.c23 : ℝ)
  let r31 := (qrVal p.c31 : ℝ)
  let r32 := (qrVal p.c32 : ℝ)
  let r41 := (qrVal p.c41 : ℝ)
  let u := a - (qrVal p.m1 : ℝ)
  let v := c - (qrVal p.m4 : ℝ)
  (r11 + 2*r12*v + 3*r13*v^2 + 4*r14*v^3) +
  2*(r21 + 2*r22*v + 3*r23*v^2)*u + 3*(r31 + 2*r32*v)*u^2 + 4*r41*u^3

private noncomputable def poly2DPartialOneOne (p : Poly2D) (a c : ℝ) : ℝ :=
  let r02 := (qrVal p.c02 : ℝ)
  let r03 := (qrVal p.c03 : ℝ)
  let r04 := (qrVal p.c04 : ℝ)
  let r05 := (qrVal p.c05 : ℝ)
  let r12 := (qrVal p.c12 : ℝ)
  let r13 := (qrVal p.c13 : ℝ)
  let r14 := (qrVal p.c14 : ℝ)
  let r22 := (qrVal p.c22 : ℝ)
  let r23 := (qrVal p.c23 : ℝ)
  let r32 := (qrVal p.c32 : ℝ)
  let u := a - (qrVal p.m1 : ℝ)
  let v := c - (qrVal p.m4 : ℝ)
  (2*r02 + 6*r03*v + 12*r04*v^2 + 20*r05*v^3) +
  (2*r12 + 6*r13*v + 12*r14*v^2)*u + (2*r22 + 6*r23*v)*u^2 + 2*r32*u^3

private theorem siMem_doubleK_A {I : SI} {x : ℝ} (h : V2Sound.siMem I x) :
    V2Sound.siMem (siDblK I) (2 * x) := by
  rw [siDblK_eq]
  exact siMem_dbl' h

private theorem siMem_quadrupleK_A {I : SI} {x : ℝ} (h : V2Sound.siMem I x) :
    V2Sound.siMem (siDblK (siDblK I)) (4 * x) := by
  rw [siDblK_eq, siDblK_eq]
  exact siMem_quad' h


private theorem siMem_mul3K_A {I : SI} {x : ℝ} (h : V2Sound.siMem I x) :
    V2Sound.siMem (siMul56K I siThree56) (x * 3) := by
  rw [siMul56K_eq]
  exact V2Sound.siMem_mul56 h siMem_siThreeA

private theorem siMem_mul5K_A {I : SI} {x : ℝ} (h : V2Sound.siMem I x) :
    V2Sound.siMem (siMul56K I siFive56) (x * 5) := by
  rw [siMul56K_eq]
  exact V2Sound.siMem_mul56 h siMem_siFiveA

private theorem siMem_mul6K_A {I : SI} {x : ℝ} (h : V2Sound.siMem I x) :
    V2Sound.siMem (siMul56K I siSix56) (x * 6) := by
  rw [siMul56K_eq]
  exact V2Sound.siMem_mul56 h siMem_siSixA


private theorem siMem_mul12K_A {I : SI} {x : ℝ} (h : V2Sound.siMem I x) :
    V2Sound.siMem (siMul56K I siTwelve56) (x * 12) := by
  rw [siMul56K_eq]
  exact V2Sound.siMem_mul56 h siMem_siTwelveA
private theorem siMem_mul20K_A {I : SI} {x : ℝ} (h : V2Sound.siMem I x) :
    V2Sound.siMem (siMul56K I siTwenty56) (x * 20) := by
  rw [siMul56K_eq]
  exact V2Sound.siMem_mul56 h siMem_siTwentyA

private theorem shiftedPoly2DBox_mem {b : CBox2} (hv : box2ValidB b = true) (p : Poly2D) :
    let mid0 := V2Sound.boxMidV2 (box2To6A b) 0
    let mid1 := V2Sound.boxMidV2 (box2To6A b) 1
    let m1 : ℝ := (qrVal p.m1 : ℝ)
    let m4 : ℝ := (qrVal p.m4 : ℝ)
    let left := siSubK (mkSBox2 b).c0 (siPackQR56 p.m1)
    let right := siSubK (mkSBox2 b).c1 (siPackQR56 p.m4)
    V2Sound.siMem left (mid0 - m1) ∧ V2Sound.siMem right (mid1 - m4) ∧
    (∀ ξ, |ξ - mid0| ≤ ((mkSBox2 b).w0 : ℝ) / (pSNat56 : ℝ) →
      V2Sound.siMem (siInflateK left (mkSBox2 b).w0) (ξ - m1)) ∧
    (∀ ξ, |ξ - mid1| ≤ ((mkSBox2 b).w1 : ℝ) / (pSNat56 : ℝ) →
      V2Sound.siMem (siInflateK right (mkSBox2 b).w1) (ξ - m4)) := by
  have hb := embedSBox2A_ok hv
  have hy0 := hb.c_mem 0
  have hy3 := hb.c_mem 1
  set m1 : ℝ := (qrVal p.m1 : ℝ)
  set m4 : ℝ := (qrVal p.m4 : ℝ)
  have hm1 : V2Sound.siMem (siPackQR56 p.m1) m1 := V2Sound.siMem_packQR56 p.m1
  have hm4 : V2Sound.siMem (siPackQR56 p.m4) m4 := V2Sound.siMem_packQR56 p.m4
  have hu0 : V2Sound.siMem (siSubK (mkSBox2 b).c0 (siPackQR56 p.m1)) (V2Sound.boxMidV2 (box2To6A b)
    0 - m1) := by
    rw [siSubK_eq]; exact V2Sound.siMem_sub hy0 hm1
  have hv0 : V2Sound.siMem (siSubK (mkSBox2 b).c1 (siPackQR56 p.m4)) (V2Sound.boxMidV2 (box2To6A b)
    1 - m4) := by
    rw [siSubK_eq]; exact V2Sound.siMem_sub hy3 hm4
  have hU : ∀ ξ0, |ξ0 - V2Sound.boxMidV2 (box2To6A b) 0| ≤ ((mkSBox2 b).w0 : ℝ) / (pSNat56 : ℝ) →
      V2Sound.siMem (siInflateK (siSubK (mkSBox2 b).c0 (siPackQR56 p.m1)) (mkSBox2 b).w0) (ξ0 - m1)
        := fun ξ0 hd => by
    rw [siInflateK_eq]; exact V2Sound.siMem_inflate hu0 (by rwa [sub_sub_sub_cancel_right])
  have hV : ∀ ξ1, |ξ1 - V2Sound.boxMidV2 (box2To6A b) 1| ≤ ((mkSBox2 b).w1 : ℝ) / (pSNat56 : ℝ) →
      V2Sound.siMem (siInflateK (siSubK (mkSBox2 b).c1 (siPackQR56 p.m4)) (mkSBox2 b).w1) (ξ1 - m4)
        := fun ξ1 hd => by
    rw [siInflateK_eq]; exact V2Sound.siMem_inflate hv0 (by rwa [sub_sub_sub_cancel_right])
  exact ⟨hu0, hv0, hU, hV⟩

private theorem poly2DDerivatives_enclose {b : CBox2} (hv : box2ValidB b = true)
    (p : Poly2D) :
    ∀ (sv sg0 sg1 se00 se10 se11 : SI),
      V2Sound.siMem sv ((evalPoly2D p) (V2Sound.boxMidV2 (box2To6A b) 0) (V2Sound.boxMidV2 (box2To6A
        b) 1)) →
      V2Sound.siMem sg0 ((poly2DPartialZero p) (V2Sound.boxMidV2 (box2To6A b) 0) (V2Sound.boxMidV2
        (box2To6A b) 1)) →
      V2Sound.siMem sg1 ((poly2DPartialOne p) (V2Sound.boxMidV2 (box2To6A b) 0) (V2Sound.boxMidV2
        (box2To6A b) 1)) →
      (∀ ξ0 ξ1 : ℝ,
        |ξ0 - V2Sound.boxMidV2 (box2To6A b) 0| ≤ ((mkSBox2 b).w0 : ℝ) / (pSNat56 : ℝ) →
        |ξ1 - V2Sound.boxMidV2 (box2To6A b) 1| ≤ ((mkSBox2 b).w1 : ℝ) / (pSNat56 : ℝ) →
        V2Sound.siMem se00 ((poly2DPartialZeroZero p) ξ0 ξ1) ∧ V2Sound.siMem se10
          ((poly2DPartialOneZero p) ξ0 ξ1) ∧ V2Sound.siMem se11 ((poly2DPartialOneOne p) ξ0
          ξ1)) →
      S2EnclA b (fun x => evalPoly2D p (x 0) (x 1)) (.full sv sg0 sg1 se00 se10 se11) := by
  set m1 : ℝ := (qrVal p.m1 : ℝ); set m4 : ℝ := (qrVal p.m4 : ℝ)
  set r00 : ℝ := (qrVal p.c00 : ℝ); set r10 : ℝ := (qrVal p.c10 : ℝ); set r01 : ℝ := (qrVal p.c01 :
    ℝ)
  set r20 : ℝ := (qrVal p.c20 : ℝ); set r11 : ℝ := (qrVal p.c11 : ℝ); set r02 : ℝ := (qrVal p.c02 :
    ℝ)
  set r30 : ℝ := (qrVal p.c30 : ℝ); set r21 : ℝ := (qrVal p.c21 : ℝ); set r12 : ℝ := (qrVal p.c12 :
    ℝ); set r03 : ℝ := (qrVal p.c03 : ℝ)
  set r40 : ℝ := (qrVal p.c40 : ℝ); set r31 : ℝ := (qrVal p.c31 : ℝ); set r22 : ℝ := (qrVal p.c22 :
    ℝ); set r13 : ℝ := (qrVal p.c13 : ℝ); set r04 : ℝ := (qrVal p.c04 : ℝ)
  set r50 : ℝ := (qrVal p.c50 : ℝ); set r41 : ℝ := (qrVal p.c41 : ℝ); set r32 : ℝ := (qrVal p.c32 :
    ℝ); set r23 : ℝ := (qrVal p.c23 : ℝ); set r14 : ℝ := (qrVal p.c14 : ℝ); set r05 : ℝ := (qrVal
    p.c05 : ℝ)
  let f : ℝ → ℝ → ℝ := fun a c => evalPoly2D p a c
  let f0 := poly2DPartialZero p
  let f1 := poly2DPartialOne p
  let f00 := poly2DPartialZeroZero p
  let f10 := poly2DPartialOneZero p
  let f11 := poly2DPartialOneOne p
  exact fun sv sg0
        sg1 se00 se10 se11 hvm hg0m hg1m hem =>
    s2Encl_of_poly2 hv f f0 f1 f00 f10 f11 sv sg0 sg1 se00 se10 se11
      (fun x => by dsimp [f, evalPoly2D]; fun_prop (disch := simp [contDiffAt_coord2]))
      (fun x => by dsimp [f0, poly2DPartialZero]; fun_prop (disch := simp [contDiffAt_coord2]))
      (fun x => by dsimp [f1, poly2DPartialOne]; fun_prop (disch := simp [contDiffAt_coord2]))
      (fun a c => by
        let v := c - m4
        have h := (hasDerivAt_poly5 (r00 + r01*v + r02*v^2 + r03*v^3 + r04*v^4 + r05*v^5)
          (r10 + r11*v + r12*v^2 + r13*v^3 + r14*v^4) (r20 + r21*v + r22*v^2 + r23*v^3)
          (r30 + r31*v + r32*v^2) (r40 + r41*v) r50 (a - m1)).comp a ((hasDerivAt_id a).sub_const
            m1)
        convert h using 1 <;> [funext s; skip] <;>
          dsimp [f, f0, poly2DPartialZero, evalPoly2D, v] <;> ring)
      (fun a c => by
        let u := a - m1
        have h := (hasDerivAt_poly5 (r00 + r10*u + r20*u^2 + r30*u^3 + r40*u^4 + r50*u^5)
          (r01 + r11*u + r21*u^2 + r31*u^3 + r41*u^4) (r02 + r12*u + r22*u^2 + r32*u^3)
          (r03 + r13*u + r23*u^2) (r04 + r14*u) r05 (c - m4)).comp c ((hasDerivAt_id c).sub_const
            m4)
        convert h using 1 <;> [funext s; skip] <;>
          dsimp [f, f1, poly2DPartialOne, evalPoly2D, u] <;> ring)
      (fun a c => by
        let v := c - m4
        have h := (hasDerivAt_poly5 (r10 + r11*v + r12*v^2 + r13*v^3 + r14*v^4)
          (2*(r20 + r21*v + r22*v^2 + r23*v^3)) (3*(r30 + r31*v + r32*v^2)) (4*(r40 + r41*v))
            (5*r50) 0 (a - m1)).comp a ((hasDerivAt_id a).sub_const m1)
        convert h using 1 <;> [funext s; skip] <;>
          dsimp [f0, poly2DPartialZero, f00, poly2DPartialZeroZero, v] <;> ring)
      (fun a c => by
        let u := a - m1
        have h := (hasDerivAt_poly5 (r10 + 2*r20*u + 3*r30*u^2 + 4*r40*u^3 + 5*r50*u^4)
          (r11 + 2*r21*u + 3*r31*u^2 + 4*r41*u^3) (r12 + 2*r22*u + 3*r32*u^2) (r13 + 2*r23*u) r14 0
            (c - m4)).comp c ((hasDerivAt_id c).sub_const m4)
        convert h using 1 <;> [funext s; skip] <;>
          dsimp [f0, poly2DPartialZero, f10, poly2DPartialOneZero, u] <;> ring)
      (fun a c => by
        let v := c - m4
        have h := (hasDerivAt_poly5 (r01 + 2*r02*v + 3*r03*v^2 + 4*r04*v^3 + 5*r05*v^4)
          (r11 + 2*r12*v + 3*r13*v^2 + 4*r14*v^3) (r21 + 2*r22*v + 3*r23*v^2) (r31 + 2*r32*v) r41 0
            (a - m1)).comp a ((hasDerivAt_id a).sub_const m1)
        convert h using 1 <;> [funext s; skip] <;>
          dsimp [f1, poly2DPartialOne, f10, poly2DPartialOneZero, v] <;> ring)
      (fun a c => by
        let u := a - m1
        have h := (hasDerivAt_poly5 (r01 + r11*u + r21*u^2 + r31*u^3 + r41*u^4)
          (2*(r02 + r12*u + r22*u^2 + r32*u^3)) (3*(r03 + r13*u + r23*u^2)) (4*(r04 + r14*u))
            (5*r05) 0 (c - m4)).comp c ((hasDerivAt_id c).sub_const m4)
        convert h using 1 <;> [funext s; skip] <;>
          dsimp [f1, poly2DPartialOne, f11, poly2DPartialOneOne, u] <;> ring)
      hvm hg0m hg1m hem

private theorem evalPoly2DAnalytic_sound {b : CBox2} (hv : box2ValidB b = true) (p : Poly2D) :
    S2EnclA b (fun x => evalPoly2D p (x 0) (x 1)) (evalPoly2DAnalyticK (mkSBox2 b)
      (packPoly2DAnalyticK (packPoly2D p))) := by
  set m1 : ℝ := (qrVal p.m1 : ℝ); set m4 : ℝ := (qrVal p.m4 : ℝ)
  set r00 : ℝ := (qrVal p.c00 : ℝ); set r10 : ℝ := (qrVal p.c10 : ℝ); set r01 : ℝ := (qrVal p.c01 :
    ℝ)
  set r20 : ℝ := (qrVal p.c20 : ℝ); set r11 : ℝ := (qrVal p.c11 : ℝ); set r02 : ℝ := (qrVal p.c02 :
    ℝ)
  set r30 : ℝ := (qrVal p.c30 : ℝ); set r21 : ℝ := (qrVal p.c21 : ℝ); set r12 : ℝ := (qrVal p.c12 :
    ℝ); set r03 : ℝ := (qrVal p.c03 : ℝ)
  set r40 : ℝ := (qrVal p.c40 : ℝ); set r31 : ℝ := (qrVal p.c31 : ℝ); set r22 : ℝ := (qrVal p.c22 :
    ℝ); set r13 : ℝ := (qrVal p.c13 : ℝ); set r04 : ℝ := (qrVal p.c04 : ℝ)
  set r50 : ℝ := (qrVal p.c50 : ℝ); set r41 : ℝ := (qrVal p.c41 : ℝ); set r32 : ℝ := (qrVal p.c32 :
    ℝ); set r23 : ℝ := (qrVal p.c23 : ℝ); set r14 : ℝ := (qrVal p.c14 : ℝ); set r05 : ℝ := (qrVal
    p.c05 : ℝ)
  have h00 : V2Sound.siMem (siPackQR56 p.c00) r00 := V2Sound.siMem_packQR56 p.c00
  have h10 : V2Sound.siMem (siPackQR56 p.c10) r10 := V2Sound.siMem_packQR56 p.c10
  have h01 : V2Sound.siMem (siPackQR56 p.c01) r01 := V2Sound.siMem_packQR56 p.c01
  have h20 : V2Sound.siMem (siPackQR56 p.c20) r20 := V2Sound.siMem_packQR56 p.c20
  have h11 : V2Sound.siMem (siPackQR56 p.c11) r11 := V2Sound.siMem_packQR56 p.c11
  have h02 : V2Sound.siMem (siPackQR56 p.c02) r02 := V2Sound.siMem_packQR56 p.c02
  have h30 : V2Sound.siMem (siPackQR56 p.c30) r30 := V2Sound.siMem_packQR56 p.c30
  have h21 : V2Sound.siMem (siPackQR56 p.c21) r21 := V2Sound.siMem_packQR56 p.c21
  have h12 : V2Sound.siMem (siPackQR56 p.c12) r12 := V2Sound.siMem_packQR56 p.c12
  have h03 : V2Sound.siMem (siPackQR56 p.c03) r03 := V2Sound.siMem_packQR56 p.c03
  have h40 : V2Sound.siMem (siPackQR56 p.c40) r40 := V2Sound.siMem_packQR56 p.c40
  have h31 : V2Sound.siMem (siPackQR56 p.c31) r31 := V2Sound.siMem_packQR56 p.c31
  have h22 : V2Sound.siMem (siPackQR56 p.c22) r22 := V2Sound.siMem_packQR56 p.c22
  have h13 : V2Sound.siMem (siPackQR56 p.c13) r13 := V2Sound.siMem_packQR56 p.c13
  have h04 : V2Sound.siMem (siPackQR56 p.c04) r04 := V2Sound.siMem_packQR56 p.c04
  have h50 : V2Sound.siMem (siPackQR56 p.c50) r50 := V2Sound.siMem_packQR56 p.c50
  have h41 : V2Sound.siMem (siPackQR56 p.c41) r41 := V2Sound.siMem_packQR56 p.c41
  have h32 : V2Sound.siMem (siPackQR56 p.c32) r32 := V2Sound.siMem_packQR56 p.c32
  have h23 : V2Sound.siMem (siPackQR56 p.c23) r23 := V2Sound.siMem_packQR56 p.c23
  have h14 : V2Sound.siMem (siPackQR56 p.c14) r14 := V2Sound.siMem_packQR56 p.c14
  have h05 : V2Sound.siMem (siPackQR56 p.c05) r05 := V2Sound.siMem_packQR56 p.c05
  let f : ℝ → ℝ → ℝ := fun a c => evalPoly2D p a c
  let f0 := poly2DPartialZero p
  let f1 := poly2DPartialOne p
  let f00 := poly2DPartialZeroZero p
  let f10 := poly2DPartialOneZero p
  let f11 := poly2DPartialOneOne p
  have hbase := poly2DDerivatives_enclose hv p
  unfold evalPoly2DAnalyticK packPoly2DAnalyticK packPoly2D
  dsimp only
  obtain ⟨hu0, hv0, hU, hV⟩ := shiftedPoly2DBox_mem hv p
  cases hdeg : (siIsZeroK (siPackQR56 p.c40) && siIsZeroK (siPackQR56 p.c31) && siIsZeroK
    (siPackQR56 p.c22) &&
      siIsZeroK (siPackQR56 p.c13) && siIsZeroK (siPackQR56 p.c04) &&
      siIsZeroK (siPackQR56 p.c50) && siIsZeroK (siPackQR56 p.c41) && siIsZeroK (siPackQR56 p.c32)
        &&
      siIsZeroK (siPackQR56 p.c23) && siIsZeroK (siPackQR56 p.c14) && siIsZeroK (siPackQR56 p.c05))
        with
  | false =>
    dsimp only
    apply hbase
    · have hq4 := siMem_hAddMul h40 hv0 h41
      have hq3 := siMem_hAddMul h30 hv0 (siMem_hAddMul h31 hv0 h32)
      have hq2 := siMem_hAddMul h20 hv0 (siMem_hAddMul h21 hv0 (siMem_hAddMul h22 hv0 h23))
      have hq1 := siMem_hAddMul h10 hv0 (siMem_hAddMul h11 hv0 (siMem_hAddMul h12 hv0 (siMem_hAddMul
        h13 hv0 h14)))
      have hq0 := siMem_hAddMul h00 hv0 (siMem_hAddMul h01 hv0 (siMem_hAddMul h02 hv0 (siMem_hAddMul
        h03 hv0 (siMem_hAddMul h04 hv0 h05))))
      convert siMem_hAddMul hq0 hu0 (siMem_hAddMul hq1 hu0 (siMem_hAddMul hq2 hu0 (siMem_hAddMul hq3
        hu0 (siMem_hAddMul hq4 hu0 h50)))) using 1
      dsimp [f, evalPoly2D]; ring
    · have hq4 := siMem_hAddMul h40 hv0 h41
      have hq3 := siMem_hAddMul h30 hv0 (siMem_hAddMul h31 hv0 h32)
      have hq2 := siMem_hAddMul h20 hv0 (siMem_hAddMul h21 hv0 (siMem_hAddMul h22 hv0 h23))
      have hq1 := siMem_hAddMul h10 hv0 (siMem_hAddMul h11 hv0 (siMem_hAddMul h12 hv0 (siMem_hAddMul
        h13 hv0 h14)))
      convert siMem_hAddMul hq1 hu0 (siMem_hAddMul (siMem_doubleK_A hq2) hu0 (siMem_hAddMul
        (siMem_mul3K_A hq3) hu0
        (siMem_hAddMul (siMem_quadrupleK_A hq4) hu0 (siMem_mul5K_A h50)))) using 1
      dsimp [f0, poly2DPartialZero]; ring
    · have hqp3 := siMem_hAddMul h31 hv0 (siMem_doubleK_A h32)
      have hqp2 := siMem_hAddMul h21 hv0 (siMem_hAddMul (siMem_doubleK_A h22) hv0 (siMem_mul3K_A
        h23))
      have hqp1 := siMem_hAddMul h11 hv0 (siMem_hAddMul (siMem_doubleK_A h12) hv0 (siMem_hAddMul
        (siMem_mul3K_A h13)
        hv0 (siMem_quadrupleK_A h14)))
      have hqp0 := siMem_hAddMul h01 hv0 (siMem_hAddMul (siMem_doubleK_A h02) hv0 (siMem_hAddMul
        (siMem_mul3K_A h03)
        hv0 (siMem_hAddMul (siMem_quadrupleK_A h04) hv0 (siMem_mul5K_A h05))))
      convert siMem_hAddMul hqp0 hu0 (siMem_hAddMul hqp1 hu0 (siMem_hAddMul hqp2 hu0 (siMem_hAddMul
        hqp3 hu0 h41))) using 1
      dsimp [f1, poly2DPartialOne]; ring
    · intro ξ0 ξ1 hd0 hd1; have hU' := hU ξ0 hd0; have hV' := hV ξ1 hd1
      refine ⟨?_, ?_, ?_⟩
      · have hq4V := siMem_hAddMul (siMem_mul12K_A h40) hV' (siMem_mul12K_A h41)
        have hq3V := siMem_hAddMul (siMem_mul6K_A h30) hV' (siMem_hAddMul (siMem_mul6K_A h31) hV'
          (siMem_mul6K_A h32))
        have hq2V := siMem_hAddMul (siMem_doubleK_A h20) hV' (siMem_hAddMul (siMem_doubleK_A h21)
          hV' (siMem_hAddMul (siMem_doubleK_A
          h22) hV' (siMem_doubleK_A h23)))
        convert siMem_hAddMul hq2V hU' (siMem_hAddMul hq3V hU' (siMem_hAddMul hq4V hU'
          (siMem_mul20K_A
          h50))) using 1
        dsimp [f00, poly2DPartialZeroZero]; ring
      · have hqp3V := siMem_hAddMul (siMem_mul3K_A h31) hV' (siMem_mul6K_A h32)
        have hqp2V := siMem_hAddMul (siMem_doubleK_A h21) hV' (siMem_hAddMul (siMem_doubleK_A
          (siMem_doubleK_A h22)) hV' (siMem_mul6K_A h23))
        have hqp1V := siMem_hAddMul h11 hV' (siMem_hAddMul (siMem_doubleK_A h12) hV' (siMem_hAddMul
          (siMem_mul3K_A h13)
          hV' (siMem_quadrupleK_A h14)))
        convert siMem_hAddMul hqp1V hU' (siMem_hAddMul hqp2V hU' (siMem_hAddMul hqp3V hU'
          (siMem_quadrupleK_A
          h41))) using 1
        dsimp [f10, poly2DPartialOneZero]; ring
      · have hqpp2V := siMem_hAddMul (siMem_doubleK_A h22) hV' (siMem_mul6K_A h23)
        have hqpp1V := siMem_hAddMul (siMem_doubleK_A h12) hV' (siMem_hAddMul (siMem_mul6K_A h13)
          hV' (siMem_mul12K_A h14))
        have hqpp0V := siMem_hAddMul (siMem_doubleK_A h02) hV' (siMem_hAddMul (siMem_mul6K_A h03)
          hV' (siMem_hAddMul
          (siMem_mul12K_A h04) hV' (siMem_mul20K_A h05)))
        convert siMem_hAddMul hqpp0V hU' (siMem_hAddMul hqpp1V hU' (siMem_hAddMul hqpp2V hU'
          (siMem_doubleK_A
          h32))) using 1
        dsimp [f11, poly2DPartialOneOne]; ring
  | true =>
    dsimp only
    simp only [Bool.and_eq_true] at hdeg
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨z40, z31⟩, z22⟩, z13⟩, z04⟩, z50⟩, z41⟩, z32⟩, z23⟩, z14⟩, z05⟩ := hdeg
    have zr40 := siMem_zero_of_isZero h40 z40; have zr31 := siMem_zero_of_isZero h31 z31
    have zr22 := siMem_zero_of_isZero h22 z22; have zr13 := siMem_zero_of_isZero h13 z13
    have zr04 := siMem_zero_of_isZero h04 z04; have zr50 := siMem_zero_of_isZero h50 z50
    have zr41 := siMem_zero_of_isZero h41 z41; have zr32 := siMem_zero_of_isZero h32 z32
    have zr23 := siMem_zero_of_isZero h23 z23; have zr14 := siMem_zero_of_isZero h14 z14
    have zr05 := siMem_zero_of_isZero h05 z05
    dsimp only [r40, r31, r22, r13, r04, r50] at zr40 zr31 zr22 zr13 zr04 zr50
    dsimp only [r41, r32, r23, r14, r05] at zr41 zr32 zr23 zr14 zr05
    apply hbase
    · have hq2 := siMem_hAddMul h20 hv0 h21
      have hq1 := siMem_hAddMul h10 hv0 (siMem_hAddMul h11 hv0 h12)
      have hq0 := siMem_hAddMul h00 hv0 (siMem_hAddMul h01 hv0 (siMem_hAddMul h02 hv0 h03))
      convert siMem_hAddMul hq0 hu0 (siMem_hAddMul hq1 hu0 (siMem_hAddMul hq2 hu0 h30)) using 1
      dsimp [f, evalPoly2D]
      rw [zr40, zr31, zr22, zr13, zr04, zr50, zr41, zr32, zr23, zr14, zr05]; ring
    · have hq2 := siMem_hAddMul h20 hv0 h21
      have hq1 := siMem_hAddMul h10 hv0 (siMem_hAddMul h11 hv0 h12)
      convert siMem_hAddMul hq1 hu0 (siMem_hAddMul (siMem_doubleK_A hq2) hu0 (siMem_mul3K_A h30))
        using 1
      dsimp [f0, poly2DPartialZero]; rw [zr40, zr31, zr22, zr13, zr50, zr41, zr32, zr23, zr14]; ring
    · have hqp1 := siMem_hAddMul h11 hv0 (siMem_doubleK_A h12)
      have hqp0 := siMem_hAddMul h01 hv0 (siMem_hAddMul (siMem_doubleK_A h02) hv0 (siMem_mul3K_A
        h03))
      convert siMem_hAddMul hqp0 hu0 (siMem_hAddMul hqp1 hu0 h21) using 1
      dsimp [f1, poly2DPartialOne]; rw [zr31, zr22, zr13, zr04, zr41, zr32, zr23, zr14, zr05]; ring
    · intro ξ0 ξ1 hd0 hd1; have hU' := hU ξ0 hd0; have hV' := hV ξ1 hd1
      refine ⟨?_, ?_, ?_⟩
      · convert siMem_hAddMul (siMem_hAddMul (siMem_doubleK_A h20) hV' (siMem_doubleK_A h21)) hU'
          (siMem_mul6K_A h30) using 1
        dsimp [f00, poly2DPartialZeroZero]; rw [zr40, zr31, zr22, zr50, zr41, zr32, zr23]; ring
      · convert siMem_hAddMul (siMem_hAddMul h11 hV' (siMem_doubleK_A h12)) hU' (siMem_doubleK_A
          h21) using 1
        dsimp [f10, poly2DPartialOneZero]; rw [zr31, zr22, zr13, zr41, zr32, zr23, zr14]; ring
      · convert siMem_hAddMul (siMem_hAddMul (siMem_doubleK_A h02) hV' (siMem_mul6K_A h03)) hU'
          (siMem_doubleK_A h12) using 1
        dsimp [f11, poly2DPartialOneOne]; rw [zr22, zr13, zr04, zr32, zr23, zr14, zr05]; ring

/-! ## 5. Dihedral Soundness, Leaf Soundness, Stream Tree Soundness & Master Theorem -/

private theorem finishDihFromTK_sound {b : CBox2} (hv : box2ValidB b = true)
    {ft : (Fin 2 → ℝ) → ℝ} {jt R : SJet2} (shifted : Bool)
    (ht : S2EnclA b ft jt) (hok : finishDihFromTK (mkSBox2 b) jt shifted = some R) :
    S2EnclA b (fun x => if !shifted then Real.arctan (ft x) + Real.pi / 2 else Real.arctan ((ft x +
      1) * (1 - ft x)⁻¹) + Real.pi / 4) R := by
  unfold finishDihFromTK at hok
  cases shifted with
  | false =>
    simp only [Option.some.injEq] at hok; subst hok
    rw [s2AddCK_eqA, s2AtanK_eqA]
    simpa only [Bool.not_false, ↓reduceIte] using s2_addCA hv (s2_atanA hv ht) siMem_siPi2A
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [s2SubK_eqA, s2InvPosK_eqA] at hok
    cases hi : s2InvPos (mkSBox2 b) (s2Sub (.const siOne56) jt) with
    | none => simp [hi] at hok
    | some inv1mt =>
      simp only [hi, Option.some.injEq] at hok; subst hok
      rw [s2AddCK_eqA, s2AtanK_eqA, s2MulJetK_eqA, s2AddCK_eqA]
      exact s2_addCA hv (s2_atanA hv (s2_mulA hv (s2_addCA hv ht V2Sound.siMem_one)
        (s2_invPosA hv (s2_subA hv (s2_constA 1 V2Sound.siMem_one) ht) hi))) siMem_siPi4A

private theorem s2_lin_var0 {b : CBox2} (hv : box2ValidB b = true)
    {bv bg : SI} {rg rc : ℝ}
    (hbv : V2Sound.siMem bv (rg * V2Sound.boxMidV2 (box2To6A b) 0 + rc))
    (hbg : V2Sound.siMem bg rg) :
    S2EnclA b (fun x => rg * x 0 + rc) (.lin bv bg .zero) := by
  have hb := embedSBox2A_ok hv
  have hp0 : ∀ x : Fin 6 → ℝ, partial1 0 (pull2To6A fun y => rg * y 0 + rc) x = rg := fun x =>
    partial1_eq_of_upd2 (by
      unfold pull2To6A proj6To2A vec2
      fun_prop (disch := simp [contDiffAt_coord2]))
      (by unfold pull2To6A proj6To2A vec2; simpa using ((hasDerivAt_id (x 0)).const_mul
        rg).add_const rc)
  have hp1 : ∀ x : Fin 6 → ℝ, partial1 1 (pull2To6A fun y => rg * y 0 + rc) x = 0 := fun x =>
    partial1_eq_of_upd2 (by
      unfold pull2To6A proj6To2A vec2
      fun_prop (disch := simp [contDiffAt_coord2]))
      (by unfold pull2To6A proj6To2A vec2; simpa using hasDerivAt_const (x 1) (rg * x 0 + rc))
  have hp2 : ∀ (j i : Fin 6) (x : Fin 6 → ℝ), (embedSBox2A (mkSBox2 b)).a.get i = true →
      partial2 j i (pull2To6A fun y => rg * y 0 + rc) x = 0 := fun j i x hi => by
    unfold partial2
    fin_cases i <;> dsimp only at hi ⊢
    · rw [show (⟨0, by decide⟩ : Fin 6) = 0 from rfl, show (fun y => partial1 0 (pull2To6A fun z =>
      rg * z 0 + rc) y) = fun _ => rg from funext hp0]; simp
    · rw [show (⟨1, by decide⟩ : Fin 6) = 1 from rfl, show (fun y => partial1 1 (pull2To6A fun z =>
      rg * z 0 + rc) y) = fun _ => 0 from funext hp1]; simp
    · simp [embedSBox2A, SBoxA.get] at hi
    · simp [embedSBox2A, SBoxA.get] at hi
    · simp [embedSBox2A, SBoxA.get] at hi
    · simp [embedSBox2A, SBoxA.get] at hi
  refine {
    diff2 := fun x _ => by unfold pull2To6A proj6To2A vec2; fun_prop (disch := simp
      [contDiffAt_coord2])
    v_mem := hbv
    g_mem := fun i hi => by
      fin_cases i <;> dsimp only at hi ⊢
      · rw [show (⟨0, by decide⟩ : Fin 6) = 0 from rfl, hp0]; exact hbg
      · rw [show (⟨1, by decide⟩ : Fin 6) = 1 from rfl, hp1]; simp [embedSJet2A, SJet56.getG,
        SVec6.get, V2Sound.siMem]
      · simp [embedSBox2A, SBoxA.get] at hi
      · simp [embedSBox2A, SBoxA.get] at hi
      · simp [embedSBox2A, SBoxA.get] at hi
      · simp [embedSBox2A, SBoxA.get] at hi
    e_mem := fun i j hi _ ξ _ => by rw [hp2 j i ξ hi]; simp [embedSJet2A, SJet56.getE,
      V2Sound.siMem]
    const_ok := fun _ hc => by cases hc
    lin_ok := fun _ _ _ i hi x _ => by
      fin_cases i <;> dsimp only at hi ⊢
      · rw [show (⟨0, by decide⟩ : Fin 6) = 0 from rfl, hp0, hp0]
      · rw [show (⟨1, by decide⟩ : Fin 6) = 1 from rfl, hp1, hp1]
      · simp [embedSBox2A, SBoxA.get] at hi
      · simp [embedSBox2A, SBoxA.get] at hi
      · simp [embedSBox2A, SBoxA.get] at hi
      · simp [embedSBox2A, SBoxA.get] at hi
    hess_rows := fun _ _ _ h => by cases h }

private theorem s2_lin_var1 {b : CBox2} (_ : box2ValidB b = true)
    {bv bg : SI} {rg rc : ℝ}
    (hbv : V2Sound.siMem bv (rg * V2Sound.boxMidV2 (box2To6A b) 1 + rc))
    (hbg : V2Sound.siMem bg rg) :
    S2EnclA b (fun x => rg * x 1 + rc) (.lin bv .zero bg) := by
  have hp0 : ∀ x : Fin 6 → ℝ, partial1 0 (pull2To6A fun y => rg * y 1 + rc) x = 0 := fun x =>
    partial1_eq_of_upd2 (by
      unfold pull2To6A proj6To2A vec2
      fun_prop (disch := simp [contDiffAt_coord2]))
      (by unfold pull2To6A proj6To2A vec2; simpa using hasDerivAt_const (x 0) (rg * x 1 + rc))
  have hp1 : ∀ x : Fin 6 → ℝ, partial1 1 (pull2To6A fun y => rg * y 1 + rc) x = rg := fun x =>
    partial1_eq_of_upd2 (by
      unfold pull2To6A proj6To2A vec2
      fun_prop (disch := simp [contDiffAt_coord2]))
      (by unfold pull2To6A proj6To2A vec2; simpa using ((hasDerivAt_id (x 1)).const_mul
        rg).add_const rc)
  have hp2 : ∀ (j i : Fin 6) (x : Fin 6 → ℝ), (embedSBox2A (mkSBox2 b)).a.get i = true →
      partial2 j i (pull2To6A fun y => rg * y 1 + rc) x = 0 := fun j i x hi => by
    unfold partial2
    fin_cases i <;> dsimp only at hi ⊢
    · rw [show (⟨0, by decide⟩ : Fin 6) = 0 from rfl, show (fun y => partial1 0 (pull2To6A fun z =>
      rg * z 1 + rc) y) = fun _ => 0 from funext hp0]; simp
    · rw [show (⟨1, by decide⟩ : Fin 6) = 1 from rfl, show (fun y => partial1 1 (pull2To6A fun z =>
      rg * z 1 + rc) y) = fun _ => rg from funext hp1]; simp
    · simp [embedSBox2A, SBoxA.get] at hi
    · simp [embedSBox2A, SBoxA.get] at hi
    · simp [embedSBox2A, SBoxA.get] at hi
    · simp [embedSBox2A, SBoxA.get] at hi
  refine {
    diff2 := fun x _ => by unfold pull2To6A proj6To2A vec2; fun_prop (disch := simp
      [contDiffAt_coord2])
    v_mem := hbv
    g_mem := fun i hi => by
      fin_cases i <;> dsimp only at hi ⊢
      · rw [show (⟨0, by decide⟩ : Fin 6) = 0 from rfl, hp0]; simp [embedSJet2A, SJet56.getG,
        SVec6.get, V2Sound.siMem]
      · rw [show (⟨1, by decide⟩ : Fin 6) = 1 from rfl, hp1]; exact hbg
      · simp [embedSBox2A, SBoxA.get] at hi
      · simp [embedSBox2A, SBoxA.get] at hi
      · simp [embedSBox2A, SBoxA.get] at hi
      · simp [embedSBox2A, SBoxA.get] at hi
    e_mem := fun i j hi _ ξ _ => by rw [hp2 j i ξ hi]; simp [embedSJet2A, SJet56.getE,
      V2Sound.siMem]
    const_ok := fun _ hc => by cases hc
    lin_ok := fun _ _ _ i hi x _ => by
      fin_cases i <;> dsimp only at hi ⊢
      · rw [show (⟨0, by decide⟩ : Fin 6) = 0 from rfl, hp0, hp0]
      · rw [show (⟨1, by decide⟩ : Fin 6) = 1 from rfl, hp1, hp1]
      · simp [embedSBox2A, SBoxA.get] at hi
      · simp [embedSBox2A, SBoxA.get] at hi
      · simp [embedSBox2A, SBoxA.get] at hi
      · simp [embedSBox2A, SBoxA.get] at hi
    hess_rows := fun _ _ _ h => by cases h }

private theorem dih_formula_eq_genA (y1 y2 y3 y4 y5 y6 S D : ℝ) (shifted : Bool) (hy1 : 0 < y1)
  (hDpos : 0 < D)
    (hS : S = y1 * y1 + y2 * y2 + y3 * y3 + y4 * y4 + y5 * y5 + y6 * y6)
    (hD : deltaX (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) = D)
    (hsh : shifted = true → -deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) /
      (2 * y1 * Real.sqrt D) < 1) :
    let d4 := (y5 * y5 - y3 * y3) * (y2 * y2 - y6 * y6) + y1 * y1 * (S - y1 * y1 * 2 - y4 * y4 * 3)
    let t := (-d4) * (y1 * (Real.sqrt D * 2))⁻¹
    (if !shifted then Real.arctan t + Real.pi / 2 else Real.arctan ((t + 1) * (1 - t)⁻¹) + Real.pi /
      4) = dihY y1 y2 y3 y4 y5 y6 := by
  dsimp only
  have hsq : Real.sqrt (4 * (y1 * y1) * D) = 2 * y1 * Real.sqrt D := by
    rw [show (4 : ℝ) * (y1 * y1) = (2 * y1) ^ 2 by ring, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq
      (by linarith)]
  have hd4' : (y5 * y5 - y3 * y3) * (y2 * y2 - y6 * y6) + y1 * y1 * (S - y1 * y1 * 2 - y4 * y4 * 3)
    =
      deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) := by
    rw [hS]
    unfold deltaX4
    ring
  have ht_eq : (-((y5 * y5 - y3 * y3) * (y2 * y2 - y6 * y6) + y1 * y1 * (S - y1 * y1 * 2 - y4 * y4 *
    3))) * (y1 * (Real.sqrt D * 2))⁻¹ =
      -deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) / Real.sqrt (4 * (y1 *
        y1) * deltaX (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6)) := by
    rw [hd4', div_eq_mul_inv, hD, hsq]; ring
  rw [dihY_eq_atn hy1 (by rwa [hD])]
  cases shifted with
  | false => simp only [Bool.not_false, ↓reduceIte]; rw [ht_eq]; ring_nf
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have ht1 : (-((y5 * y5 - y3 * y3) * (y2 * y2 - y6 * y6) + y1 * y1 * (S - y1 * y1 * 2 - y4 * y4 *
      3))) * (y1 * (Real.sqrt D * 2))⁻¹ < 1 := by
      rw [ht_eq, hD, hsq]; simpa [mul_assoc, mul_comm, mul_left_comm] using hsh rfl
    have hshift := arctan_shift_lo ht1
    rw [div_eq_mul_inv] at ht_eq; rw [← ht_eq]; linarith

private theorem dih_formula_eqA (cfg : Poly2DCfg) (root : CBox2) (hroot : OxRootCond (cornerOxCfg
  cfg) (embedCornerBox6 cfg root))
    (k : Nat) (hk : k < 6) (shifted : Bool) (x : Fin 2 → ℝ) (hx : box2Mem root x) :
    let y : Fin 6 → ℝ := embedY cfg x; let (i1, i2, i3, i4, i5, i6) := dihPerm k
    let p : Nat → ℝ := fun j => if h : j < 6 then y ⟨j, h⟩ else 0
    let y1 := p i1; let y2 := p i2; let y3 := p i3; let y4 := p i4; let y5 := p i5; let y6 := p i6
    let S := y 0 * y 0 + y 3 * y 3 + (y 1 * y 1 + y 2 * y 2 + (y 4 * y 4 + y 5 * y 5))
    let d4 := (y5 * y5 - y3 * y3) * (y2 * y2 - y6 * y6) + y1 * y1 * (S - y1 * y1 * 2 - y4 * y4 * 3)
    let t := (-d4) * (y1 * (Real.sqrt (deltaXY y) * 2))⁻¹
    (if !shifted then Real.arctan t + Real.pi / 2 else Real.arctan ((t + 1) * (1 - t)⁻¹) + Real.pi /
      4) = dihYPerm k y := by
  intro y; have hy_mem := embedY_mem_box6 (cfg := cfg) hx
  have hDpos : (0 : ℝ) < deltaXY y := by unfold deltaXY; linarith [hroot.delta_ge50 y hy_mem]
  have hsh := hroot.shift_ok y hy_mem k hk; have hy_pos := hroot.coord_pos y hy_mem
  match k with
  | 0 =>
    exact dih_formula_eq_genA (y 0) (y 1) (y 2) (y 3) (y 4) (y 5) _ (deltaXY y) shifted
      (hy_pos 0) hDpos (by ring) (by unfold deltaXY deltaX; ring) (fun _ => by
        simp only [dihPerm, deltaXY, div_eq_mul_inv] at hsh ⊢
        norm_num at hsh ⊢
        convert hsh using 4)
  | 1 =>
    exact dih_formula_eq_genA (y 1) (y 2) (y 0) (y 4) (y 5) (y 3) _ (deltaXY y) shifted
      (hy_pos 1) hDpos (by ring) (by unfold deltaXY deltaX; ring) (fun _ => by
        simp only [dihPerm, deltaXY, div_eq_mul_inv] at hsh ⊢
        norm_num at hsh ⊢
        convert hsh using 4)
  | 2 =>
    exact dih_formula_eq_genA (y 2) (y 0) (y 1) (y 5) (y 3) (y 4) _ (deltaXY y) shifted
      (hy_pos 2) hDpos (by ring) (by unfold deltaXY deltaX; ring) (fun _ => by
        simp only [dihPerm, deltaXY, div_eq_mul_inv] at hsh ⊢
        norm_num at hsh ⊢
        convert hsh using 4)
  | 3 =>
    exact dih_formula_eq_genA (y 3) (y 2) (y 4) (y 0) (y 5) (y 1) _ (deltaXY y) shifted
      (hy_pos 3) hDpos (by ring) (by unfold deltaXY deltaX; ring) (fun _ => by
        simp only [dihPerm, deltaXY, div_eq_mul_inv] at hsh ⊢
        norm_num at hsh ⊢
        convert hsh using 4)
  | 4 =>
    exact dih_formula_eq_genA (y 4) (y 0) (y 5) (y 1) (y 3) (y 2) _ (deltaXY y) shifted
      (hy_pos 4) hDpos (by ring) (by unfold deltaXY deltaX; ring) (fun _ => by
        simp only [dihPerm, deltaXY, div_eq_mul_inv] at hsh ⊢
        norm_num at hsh ⊢
        convert hsh using 4)
  | 5 =>
    exact dih_formula_eq_genA (y 5) (y 0) (y 4) (y 2) (y 3) (y 1) _ (deltaXY y) shifted
      (hy_pos 5) hDpos (by ring) (by unfold deltaXY deltaX; ring) (fun _ => by
        simp only [dihPerm, deltaXY, div_eq_mul_inv] at hsh ⊢
        norm_num at hsh ⊢
        convert hsh using 4)

private theorem lm_weight_eqA (gHalf isLin : Bool) (yv : ℝ) (hlm : isLin = true → yv ≤ 2 * h0)
  (hlm_gt : isLin = false → 2 * h0 ≤ yv) :
    (if !isLin then (4 * mm1 / Real.pi) * (if gHalf then -(1 / 2 : ℝ) else -1) else (yv * gchi1R +
      gchi0R) * (if gHalf then -(1 / 2 : ℝ) else -1)) =
      -(if gHalf then (1 / 2 : ℝ) else 1) * (4 * mm1 / Real.pi - 8 * mm2 / Real.pi * lmfun (yv / 2))
        := by
  cases isLin with
  | false =>
    have hgt := hlm_gt rfl
    have hlm0 : lmfun (yv / 2) = 0 := by
      unfold lmfun; by_cases h : yv / 2 ≤ h0
      · rw [ite_eq_left h, show h0 - yv / 2 = 0 by linarith, zero_div]
      · exact ite_eq_right h
    rw [hlm0]
    cases gHalf <;> simp [mul_comm]
  | true =>
    have hle := hlm rfl
    have hlmv : lmfun (yv / 2) = (h0 - yv / 2) / (h0 - 1) := by
      unfold lmfun
      exact ite_eq_left (by linarith)
    rw [hlmv]; unfold gchi0R gchi1R h0; cases gHalf <;> simp <;> ring

private theorem option_casesOn_someA {α β : Type} {o : Option α} {f : α → Option β} {r : β}
    (h : Option.casesOn o none f = some r) : ∃ a, o = some a ∧ f a = some r := by
  cases o with
  | none => simp at h
  | some a => exact ⟨a, rfl, h⟩

private theorem evalDihConstWingK_soundA {b : CBox2} (hval : box2ValidB b = true)
    {d : (Fin 2 → ℝ) → ℝ} {inv2SqD : SJet2} {inv2Pre : SJet2FullPre}
    (hinv2E : S2EnclA b (fun x => (d x)⁻¹) inv2SqD)
    (hpre : preFullK (mkSBox2 b) inv2SqD = some inv2Pre) :
    ∀ {fd4 : (Fin 2 → ℝ) → ℝ} {jd4 Rw : SJet2} {yR : ℝ} {iy : SI} {sh : Bool},
      S2EnclA b fd4 jd4 → V2Sound.siMem iy yR⁻¹ →
      evalDihConstWingK (mkSBox2 b) jd4 inv2Pre (siNegK iy) sh = some Rw →
      S2EnclA b (fun x =>
        let t := (-fd4 x) * (yR * d x)⁻¹
        if !sh then Real.arctan t + Real.pi / 2 else Real.arctan ((t + 1) * (1 - t)⁻¹) +
          Real.pi / 4) Rw := by
  intro fd4 jd4 Rw yR iy sh hd4 hiy hw
  unfold evalDihConstWingK at hw
  rw [s2MulPreFullK_eq _ hpre, s2MulKK_eqA, siNegK_eq] at hw
  have htE := s2_congrA (s2_mulKA hval (s2_mulA hval hd4 hinv2E) (V2Sound.siMem_neg hiy))
    (g := fun x => (-fd4 x) * (yR * d x)⁻¹)
    fun x => by rw [mul_inv]; ring
  exact finishDihFromTK_sound hval sh htE hw

private theorem evalDihVarZero_soundA {b : CBox2} (hval : box2ValidB b = true)
    {d : (Fin 2 → ℝ) → ℝ} {jet : SJet2} (h2sqE : S2EnclA b d jet) :
    ∀ {fd4 : (Fin 2 → ℝ) → ℝ} {jd4 Rw : SJet2} {sh : Bool},
      S2EnclA b fd4 jd4 →
      evalDihVar0K (mkSBox2 b) jd4 jet (mkSBox2 b).c0 sh = some Rw →
      S2EnclA b (fun x =>
        let t := (-fd4 x) * (x 0 * d x)⁻¹
        if !sh then Real.arctan t + Real.pi / 2 else Real.arctan ((t + 1) * (1 - t)⁻¹) +
          Real.pi / 4) Rw := by
  set sb := mkSBox2 b with hsb_def
  intro fd4 jd4 Rw sh hd4 hw
  unfold evalDihVar0K at hw
  have hdenE : S2EnclA b (fun x => x 0 * d x)
      (Bool.casesOn (Nat.ble (Nat.succ Nat.zero) sb.w0) (s2MulKK jet sb.c0)
        (s2MulLin0K sb jet sb.c0 siOne56)) := by
    have hbo := embedSBox2A_ok hval
    cases hble : Nat.ble (Nat.succ Nat.zero) sb.w0 with
    | false =>
      dsimp only; rw [s2MulKK_eqA]
      have hw0 : sb.w0 = 0 := by
        cases hw : sb.w0 with
        | zero => rfl
        | succ n =>
          rw [hw, Nat.ble_eq.mpr (Nat.succ_le_succ (Nat.zero_le n))] at hble
          cases hble
      have hx0c : S2EnclA b (fun x => x 0) (.const sb.c0) :=
        V2Sound.sActiveEncl_coord hbo 0 (by
          simp [mkCoordS56, embedSBox2A, embedSJet2A, ← hsb_def, hw0])
      have hm := s2_mulA hval hx0c h2sqE
      have hcomm : s2Mul sb (.const sb.c0) jet = s2MulK jet sb.c0 := rfl
      rwa [hcomm] at hm
    | true =>
      dsimp only
      have hx0l : S2EnclA b (fun x => x 0) (.lin sb.c0 siOne56 .zero) := by
        have hc0 : V2Sound.siMem sb.c0 (1 * V2Sound.boxMidV2 (box2To6A b) 0 + 0) := by
          rw [one_mul, add_zero]; exact hbo.c_mem 0
        simpa [one_mul, add_zero] using s2_lin_var0 hval hc0 V2Sound.siMem_one
      exact s2_congrA (s2_mulLin0K_sound hval h2sqE hx0l) fun x => mul_comm _ _
  obtain ⟨invDen, hi, hw⟩ := option_casesOn_someA hw
  rw [s2InvPosK_eqA] at hi
  rw [s2MulJetK_eqA, s2NegK_eqA] at hw
  exact finishDihFromTK_sound hval sh (s2_mulA hval (s2_negA hval hd4) (s2_invPosA hval
    hdenE hi)) hw

private theorem evalDihVarOne_soundA {b : CBox2} (hval : box2ValidB b = true)
    {d : (Fin 2 → ℝ) → ℝ} {jet : SJet2} (h2sqE : S2EnclA b d jet) :
    ∀ {fd4 : (Fin 2 → ℝ) → ℝ} {jd4 Rw : SJet2} {sh : Bool},
      S2EnclA b fd4 jd4 →
      evalDihVar1K (mkSBox2 b) jd4 jet (mkSBox2 b).c1 sh = some Rw →
      S2EnclA b (fun x =>
        let t := (-fd4 x) * (x 1 * d x)⁻¹
        if !sh then Real.arctan t + Real.pi / 2 else Real.arctan ((t + 1) * (1 - t)⁻¹) +
          Real.pi / 4) Rw := by
  set sb := mkSBox2 b with hsb_def
  intro fd4 jd4 Rw sh hd4 hw
  unfold evalDihVar1K at hw
  have hdenE : S2EnclA b (fun x => x 1 * d x)
      (Bool.casesOn (Nat.ble (Nat.succ Nat.zero) sb.w1) (s2MulKK jet sb.c1)
        (s2MulLin1K sb jet sb.c1 siOne56)) := by
    have hbo := embedSBox2A_ok hval
    cases hble : Nat.ble (Nat.succ Nat.zero) sb.w1 with
    | false =>
      dsimp only; rw [s2MulKK_eqA]
      have hw1 : sb.w1 = 0 := by
        cases hw : sb.w1 with
        | zero => rfl
        | succ n =>
          rw [hw, Nat.ble_eq.mpr (Nat.succ_le_succ (Nat.zero_le n))] at hble
          cases hble
      have hx1c : S2EnclA b (fun x => x 1) (.const sb.c1) :=
        V2Sound.sActiveEncl_coord hbo 1 (by
          simp [mkCoordS56, embedSBox2A, embedSJet2A, ← hsb_def, hw1])
      have hm := s2_mulA hval hx1c h2sqE
      have hcomm : s2Mul sb (.const sb.c1) jet = s2MulK jet sb.c1 := rfl
      rwa [hcomm] at hm
    | true =>
      dsimp only
      have hx1l : S2EnclA b (fun x => x 1) (.lin sb.c1 .zero siOne56) := by
        have hc1 : V2Sound.siMem sb.c1 (1 * V2Sound.boxMidV2 (box2To6A b) 1 + 0) := by
          rw [one_mul, add_zero]; exact hbo.c_mem 1
        simpa [one_mul, add_zero] using s2_lin_var1 hval hc1 V2Sound.siMem_one
      exact s2_congrA (s2_mulLin1K_sound hval h2sqE hx1l) fun x => mul_comm _ _
  obtain ⟨invDen, hi, hw⟩ := option_casesOn_someA hw
  rw [s2InvPosK_eqA] at hi
  rw [s2MulJetK_eqA, s2NegK_eqA] at hw
  exact finishDihFromTK_sound hval sh (s2_mulA hval (s2_negA hval hd4) (s2_invPosA hval
    hdenE hi)) hw

private theorem weightDihVar0_enclose {b : CBox2} (hval : box2ValidB b = true)
    (cfg : Poly2DCfg) {f : (Fin 2 → ℝ) → ℝ} {d0 : SJet2} {negGR : ℝ}
    (hd0E : S2EnclA b f d0)
    (hnegG : V2Sound.siMem (if cfg.gHalf then siNegHalf56 else siNegOne56) negGR) :
    S2EnclA b
      (fun x => f x *
        (if !cfg.lm0 then (4 * mm1 / Real.pi) * negGR + (qrVal cfg.cB : ℝ) else (x 0 * gchi1R
          + gchi0R) * negGR + (qrVal cfg.cB : ℝ)))
      (Bool.casesOn cfg.lm0
        (s2MulK d0 (siAddK (siMul56K si4Mm1Pi (if cfg.gHalf then siNegHalf56 else siNegOne56))
          (siPackQR56 cfg.cB)))
        (s2MulLin0K (mkSBox2 b) d0 (siAddK (siMul56K (mkSBox2 b).c0
          (siMul56K siGchi1 (if cfg.gHalf then siNegHalf56 else siNegOne56)))
          (siAddK (siMul56K siGchi0 (if cfg.gHalf then siNegHalf56 else siNegOne56))
            (siPackQR56 cfg.cB)))
          (siMul56K siGchi1 (if cfg.gHalf then siNegHalf56 else siNegOne56)))) := by
  have hbo := embedSBox2A_ok hval
  set sb := mkSBox2 b
  cases cfg.lm0 with
  | false =>
    dsimp only; rw [siAddK_eq, siMul56K_eq]
    exact s2_mulKA hval hd0E (V2Sound.siMem_add (V2Sound.siMem_mul56 siMem_si4Mm1PiA hnegG)
      (V2Sound.siMem_packQR56 cfg.cB))
  | true =>
    dsimp only
    have hlg : V2Sound.siMem (siMul56K siGchi1 (if cfg.gHalf then siNegHalf56 else
      siNegOne56)) (gchi1R * negGR) := by
      rw [siMul56K_eq]; exact V2Sound.siMem_mul56 siMem_siGchi1A hnegG
    have hlc : V2Sound.siMem (siAddK (siMul56K siGchi0 (if cfg.gHalf then siNegHalf56 else
      siNegOne56)) (siPackQR56 cfg.cB)) (gchi0R * negGR + (qrVal cfg.cB : ℝ)) := by
      rw [siAddK_eq, siMul56K_eq]; exact V2Sound.siMem_add (V2Sound.siMem_mul56
        siMem_siGchi0A hnegG) (V2Sound.siMem_packQR56 cfg.cB)
    have hlv : V2Sound.siMem (siAddK (siMul56K sb.c0 (siMul56K siGchi1 (if cfg.gHalf then
      siNegHalf56 else siNegOne56)))
        (siAddK (siMul56K siGchi0 (if cfg.gHalf then siNegHalf56 else siNegOne56))
          (siPackQR56 cfg.cB)))
        ((gchi1R * negGR) * V2Sound.boxMidV2 (box2To6A b) 0 + (gchi0R * negGR + (qrVal
          cfg.cB : ℝ))) := by
      rw [siAddK_eq, siMul56K_eq]
      have h1 := V2Sound.siMem_add (V2Sound.siMem_mul56 (hbo.c_mem 0) hlg) hlc
      rw [show (gchi1R * negGR) * V2Sound.boxMidV2 (box2To6A b) 0 + (gchi0R * negGR + (qrVal
        cfg.cB : ℝ)) =
          V2Sound.boxMidV2 (box2To6A b) 0 * (gchi1R * negGR) + (gchi0R * negGR + (qrVal
            cfg.cB : ℝ)) by ring]
      exact h1
    exact s2_congrA (s2_mulLin0K_sound hval hd0E (s2_lin_var0 hval hlv hlg)) fun x => by
      congr 1; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]; ring

private theorem weightDihVar3_enclose {b : CBox2} (hval : box2ValidB b = true)
    (cfg : Poly2DCfg) {f : (Fin 2 → ℝ) → ℝ} {d3 : SJet2} {negGR : ℝ}
    (hd3E : S2EnclA b f d3)
    (hnegG : V2Sound.siMem (if cfg.gHalf then siNegHalf56 else siNegOne56) negGR) :
    S2EnclA b
      (fun x => f x *
        (if !cfg.lm3 then (4 * mm1 / Real.pi) * negGR else (x 1 * gchi1R + gchi0R) * negGR))
      (Bool.casesOn cfg.lm3
        (s2MulK d3 (siMul56K si4Mm1Pi (if cfg.gHalf then siNegHalf56 else siNegOne56)))
        (s2MulLin1K (mkSBox2 b) d3 (siAddK (siMul56K (mkSBox2 b).c1
          (siMul56K siGchi1 (if cfg.gHalf then siNegHalf56 else siNegOne56)))
          (siMul56K siGchi0 (if cfg.gHalf then siNegHalf56 else siNegOne56)))
          (siMul56K siGchi1 (if cfg.gHalf then siNegHalf56 else siNegOne56)))) := by
  have hbo := embedSBox2A_ok hval
  set sb := mkSBox2 b
  cases cfg.lm3 with
  | false =>
    dsimp only; rw [siMul56K_eq]
    exact s2_mulKA hval hd3E (V2Sound.siMem_mul56 siMem_si4Mm1PiA hnegG)
  | true =>
    dsimp only
    have hlg : V2Sound.siMem (siMul56K siGchi1 (if cfg.gHalf then siNegHalf56 else
      siNegOne56)) (gchi1R * negGR) := by
      rw [siMul56K_eq]; exact V2Sound.siMem_mul56 siMem_siGchi1A hnegG
    have hlc : V2Sound.siMem (siMul56K siGchi0 (if cfg.gHalf then siNegHalf56 else
      siNegOne56)) (gchi0R * negGR) := by
      rw [siMul56K_eq]; exact V2Sound.siMem_mul56 siMem_siGchi0A hnegG
    have hlv : V2Sound.siMem (siAddK (siMul56K sb.c1 (siMul56K siGchi1 (if cfg.gHalf then
      siNegHalf56 else siNegOne56)))
        (siMul56K siGchi0 (if cfg.gHalf then siNegHalf56 else siNegOne56)))
        ((gchi1R * negGR) * V2Sound.boxMidV2 (box2To6A b) 1 + (gchi0R * negGR)) := by
      rw [siAddK_eq, siMul56K_eq]
      have h1 := V2Sound.siMem_add (V2Sound.siMem_mul56 (hbo.c_mem 1) hlg) hlc
      rw [show (gchi1R * negGR) * V2Sound.boxMidV2 (box2To6A b) 1 + (gchi0R * negGR) =
          V2Sound.boxMidV2 (box2To6A b) 1 * (gchi1R * negGR) + (gchi0R * negGR) by ring]
      exact h1
    exact s2_congrA (s2_mulLin1K_sound hval hd3E (s2_lin_var1 hval hlv hlg)) fun x => by
      congr 1; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]; ring

private theorem cornerFormula_eq_weightedDihedrals {cfg : Poly2DCfg} {root : CBox2}
    (hroot : OxRootCond (cornerOxCfg cfg) (embedCornerBox6 cfg root))
    {x : Fin 2 → ℝ} (hrx : box2Mem root x) :
    let w2R := (qrVal cfg.w2 : ℝ)
    let w3R := (qrVal cfg.w3 : ℝ)
    let w5R := (qrVal cfg.w5 : ℝ)
    let w6R := (qrVal cfg.w6 : ℝ)
    let cVolR := if cfg.gHalf then (1 / 24 : ℝ) else 1 / 12
    let gR := if cfg.gHalf then (1 / 2 : ℝ) else 1
    let negGR := if cfg.gHalf then -(1 / 2 : ℝ) else -1
    oxGenFCfg (cornerOxCfg cfg) (embedY cfg x) - evalPoly2D cfg.poly (x 0) (x 1) =
      Real.sqrt (deltaXY (embedY cfg x)) * cVolR + 8 * mm1 * gR +
      dihYPerm 0 (embedY cfg x) * (if !cfg.lm0 then 4 * mm1 / Real.pi * negGR + (qrVal cfg.cB
        : ℝ) else (x 0 * gchi1R + gchi0R) * negGR + (qrVal cfg.cB : ℝ)) +
      dihYPerm 1 (embedY cfg x) * ((w2R * gchi1R + gchi0R) * negGR) + dihYPerm 2 (embedY cfg
        x) * ((w3R * gchi1R + gchi0R) * negGR) +
      dihYPerm 3 (embedY cfg x) * (if !cfg.lm3 then 4 * mm1 / Real.pi * negGR else (x 1 *
        gchi1R + gchi0R) * negGR) +
      dihYPerm 4 (embedY cfg x) * ((w5R * gchi1R + gchi0R) * negGR) + dihYPerm 5 (embedY cfg
        x) * ((w6R * gchi1R + gchi0R) * negGR) - evalPoly2D cfg.poly (x 0) (x 1) := by
  dsimp only
  let w2R := (qrVal cfg.w2 : ℝ)
  let w3R := (qrVal cfg.w3 : ℝ)
  let w5R := (qrVal cfg.w5 : ℝ)
  let w6R := (qrVal cfg.w6 : ℝ)
  let negGR := if cfg.gHalf then -(1 / 2 : ℝ) else -1
  have hlm_all := hroot.lm_ok (embedY cfg x) (embedY_mem_box6 hrx)
  have hlm0 := lm_weight_eqA cfg.gHalf cfg.lm0 (x 0)
    (fun h => by simpa [cornerOxCfg, embedY, vec6, h] using hlm_all 0)
    (fun h => by simpa [cornerOxCfg, embedY, vec6, h] using hlm_all 0)
  have hlm1 := lm_weight_eqA cfg.gHalf true w2R
    (fun _ => by simpa [cornerOxCfg, embedY, vec6] using hlm_all 1) (fun h => by cases h)
  have hlm2 := lm_weight_eqA cfg.gHalf true w3R
    (fun _ => by simpa [cornerOxCfg, embedY, vec6] using hlm_all 2) (fun h => by cases h)
  have hlm3 := lm_weight_eqA cfg.gHalf cfg.lm3 (x 1)
    (fun h => by simpa [cornerOxCfg, embedY, vec6, h] using hlm_all 3)
    (fun h => by simpa [cornerOxCfg, embedY, vec6, h] using hlm_all 3)
  have hlm4 := lm_weight_eqA cfg.gHalf true w5R
    (fun _ => by simpa [cornerOxCfg, embedY, vec6] using hlm_all 4) (fun h => by cases h)
  have hlm5 := lm_weight_eqA cfg.gHalf true w6R
    (fun _ => by simpa [cornerOxCfg, embedY, vec6] using hlm_all 5) (fun h => by cases h)
  have hlm0' : (if !cfg.lm0 then 4 * mm1 / Real.pi * negGR + (qrVal cfg.cB : ℝ) else (x 0 *
    gchi1R + gchi0R) * negGR + (qrVal cfg.cB : ℝ)) =
      -(if cfg.gHalf then (1 / 2 : ℝ) else 1) * (4 * mm1 / Real.pi - 8 * mm2 / Real.pi *
        lmfun (x 0 / 2)) + (qrVal cfg.cB : ℝ) := by
    cases h0 : cfg.lm0 <;> simp only [h0, Bool.not_false, Bool.not_true, Bool.false_eq_true,
      ↓reduceIte] at hlm0 ⊢ <;> linarith only [hlm0]
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hlm1 hlm2 hlm4 hlm5
  rw [hlm0', hlm1, hlm2, hlm3, hlm4, hlm5]
  unfold oxGenFCfg cornerOxCfg oxGenF gamma4fgcy volY volXf dihYPerm; rw [vol4f_eq]
  dsimp only [w2R, w3R, w5R, w6R]
  simp only [embedY, vec6, deltaXY, dZero, Int.cast_zero, Nat.cast_zero, zero_add, zero_div,
    Rat.cast_zero, Bool.false_eq_true, ↓reduceIte, qrVal_eq_div]
  push_cast
  cases cfg.gHalf <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> ring


private theorem siMem_addK_A {a b : SI} {va vb : ℝ}
    (ha : V2Sound.siMem a va) (hb : V2Sound.siMem b vb) : V2Sound.siMem (siAddK a b) (va + vb) := by
  rw [siAddK_eq]
  exact V2Sound.siMem_add ha hb

private theorem siMem_subK_A {a b : SI} {va vb : ℝ}
    (ha : V2Sound.siMem a va) (hb : V2Sound.siMem b vb) : V2Sound.siMem (siSubK a b) (va - vb) := by
  rw [siSubK_eq]
  exact V2Sound.siMem_sub ha hb

private theorem siMem_mulK_A {a b : SI} {va vb : ℝ}
    (ha : V2Sound.siMem a va) (hb : V2Sound.siMem b vb) :
    V2Sound.siMem (siMul56K a b) (va * vb) := by
  rw [siMul56K_eq]
  exact V2Sound.siMem_mul56 ha hb

private theorem siMem_negK_A {a : SI} {va : ℝ} (ha : V2Sound.siMem a va) :
    V2Sound.siMem (siNegK a) (-va) := by
  rw [siNegK_eq]
  exact V2Sound.siMem_neg ha

private theorem box2SubB_mem {a b : CBox2} (hsub : box2SubB a b = true) {x : Fin 2 → ℝ} (hx :
  box2Mem a x) :
    box2Mem b x := fun i => by
  unfold box2SubB at hsub; simp only [Bool.and_eq_true] at hsub; have hxi := hx i
  fin_cases i
  · exact ⟨le_trans (by exact_mod_cast (qrVal_le _ _).mp hsub.1.1.1) hxi.1, le_trans hxi.2 (by
    exact_mod_cast (qrVal_le _ _).mp hsub.1.1.2)⟩
  · exact ⟨le_trans (by exact_mod_cast (qrVal_le _ _).mp hsub.1.2) hxi.1, le_trans hxi.2 (by
    exact_mod_cast (qrVal_le _ _).mp hsub.2)⟩

theorem checkLeaf2DAnalyticPackedK_sound {cfg : Poly2DCfg} {root : CBox2}
    {pk : PackedPoly2DAnalyticCfg} (hpk : packPoly2DAnalyticCfgK cfg = some pk)
    (hroot : OxRootCond (cornerOxCfg cfg) (embedCornerBox6 cfg root))
    {lf : Leaf2D} (hchk : checkLeaf2DAnalyticPackedK pk root lf = true) :
    ∀ x, box2Mem (leaf2DBox lf) x → evalPoly2D cfg.poly (x 0) (x 1) < oxGenFCfg (cornerOxCfg cfg)
      (embedY cfg x) := by
  unfold checkLeaf2DAnalyticPackedK at hchk
  set b := leaf2DBox lf
  cases hsub : box2SubB b root with | false => simp [hsub] at hchk | true =>
  cases hval : box2ValidB b with | false => simp [hsub, hval] at hchk | true =>
  simp only [hsub, hval, mkSBox2K_eqA] at hchk
  set sb := mkSBox2 b with hsb_def
  cases hr : evalOxCorner2DAnalyticK pk sb lf with | none => simp [hr] at hchk | some r =>
  simp only [hr, s2SlackOkK_eqA] at hchk
  -- Unpack packPoly2DAnalyticCfgK
  unfold packPoly2DAnalyticCfgK at hpk
  rw [packPoly2DCfgK_eqA] at hpk
  simp only [siInvPos56K_eq] at hpk
  cases hiy1 : siInvPos56 (packPoly2DCfg cfg).wy.y1
  · simp [hiy1] at hpk
  rename_i iy1
  cases hiy2 : siInvPos56 (packPoly2DCfg cfg).wy.y2
  · simp [hiy1, hiy2] at hpk
  rename_i iy2
  cases hiy4 : siInvPos56 (packPoly2DCfg cfg).wy.y4
  · simp [hiy1, hiy2, hiy4] at hpk
  rename_i iy4
  cases hiy5 : siInvPos56 (packPoly2DCfg cfg).wy.y5
  · simp [hiy1, hiy2, hiy4, hiy5] at hpk
  rename_i iy5
  simp only [hiy1, hiy2, hiy4, hiy5, Option.some.injEq] at hpk
  subst hpk
  set w2R : ℝ := (qrVal cfg.w2 : ℝ); set w3R : ℝ := (qrVal cfg.w3 : ℝ); set w5R : ℝ := (qrVal cfg.w5
    : ℝ); set w6R : ℝ := (qrVal cfg.w6 : ℝ)
  set x1R := w2R * w2R; set x2R := w3R * w3R; set x4R := w5R * w5R; set x5R := w6R * w6R
  set k1R := (x1R + x2R) + (x4R + x5R)
  set k2R := (x1R - x2R) * (x4R - x5R)
  set k3R := -((x2R - x4R) * (x1R - x5R))
  set k0R := (x1R + x2R) * ((x2R - x4R) * (x1R - x5R)) - x1R * ((x2R - x4R) * (x2R - x4R)) - x2R *
    ((x1R - x5R) * (x1R - x5R))
  set gR : ℝ := if cfg.gHalf then 1 / 2 else 1
  set negGR : ℝ := if cfg.gHalf then -(1 / 2) else -1
  set cVolR : ℝ := if cfg.gHalf then 1 / 24 else 1 / 12
  have hcVol : V2Sound.siMem (if cfg.gHalf then siOne24 else siOne12) cVolR := by
    cases h : cfg.gHalf
    · simpa only [cVolR, h, Bool.false_eq_true, ↓reduceIte] using siMem_siOne12A
    · simpa only [cVolR, h, ↓reduceIte] using siMem_siOne24A
  have hcG : V2Sound.siMem (if cfg.gHalf then siHalf56 else siOne56) gR := by
    cases h : cfg.gHalf
    · simpa only [gR, h, Bool.false_eq_true, ↓reduceIte] using V2Sound.siMem_one
    · simpa only [gR, h, ↓reduceIte] using siMem_siHalfA
  have hnegG : V2Sound.siMem (if cfg.gHalf then siNegHalf56 else siNegOne56) negGR := by
    cases h : cfg.gHalf
    · simpa only [negGR, h, Bool.false_eq_true, ↓reduceIte] using siMem_siNegOneA
    · simpa only [negGR, h, ↓reduceIte] using siMem_siNegHalfA
  have hy1m : V2Sound.siMem (siPackQR56 cfg.w2) w2R := V2Sound.siMem_packQR56 cfg.w2
  have hy2m : V2Sound.siMem (siPackQR56 cfg.w3) w3R := V2Sound.siMem_packQR56 cfg.w3
  have hy4m : V2Sound.siMem (siPackQR56 cfg.w5) w5R := V2Sound.siMem_packQR56 cfg.w5
  have hy5m : V2Sound.siMem (siPackQR56 cfg.w6) w6R := V2Sound.siMem_packQR56 cfg.w6
  have hiy1m : V2Sound.siMem iy1 w2R⁻¹ := (V2Sound.siMem_invPos56 hiy1 hy1m).2
  have hiy2m : V2Sound.siMem iy2 w3R⁻¹ := (V2Sound.siMem_invPos56 hiy2 hy2m).2
  have hiy4m : V2Sound.siMem iy4 w5R⁻¹ := (V2Sound.siMem_invPos56 hiy4 hy4m).2
  have hiy5m : V2Sound.siMem iy5 w6R⁻¹ := (V2Sound.siMem_invPos56 hiy5 hy5m).2
  have hx1m := V2Sound.siMem_mul56 hy1m hy1m
  have hx2m := V2Sound.siMem_mul56 hy2m hy2m
  have hx4m := V2Sound.siMem_mul56 hy4m hy4m
  have hx5m := V2Sound.siMem_mul56 hy5m hy5m
  have hdiff24 := siMem_subK_A hx2m hx4m
  have hdiff15 := siMem_subK_A hx1m hx5m
  have hK1m := siMem_addK_A (siMem_addK_A hx1m hx2m) (siMem_addK_A hx4m hx5m)
  have hK2m := siMem_mulK_A (siMem_subK_A hx1m hx2m) (siMem_subK_A hx4m hx5m)
  have hK3m := siMem_negK_A (siMem_mulK_A hdiff24 hdiff15)
  have hK0m := siMem_subK_A
    (siMem_subK_A (siMem_mulK_A (siMem_addK_A hx1m hx2m) (siMem_mulK_A hdiff24 hdiff15))
      (siMem_mulK_A hx1m (siMem_mulK_A hdiff24 hdiff24)))
    (siMem_mulK_A hx2m (siMem_mulK_A hdiff15 hdiff15))
  -- Unfold evalOxCorner2DAnalyticK
  unfold evalOxCorner2DAnalyticK at hr
  -- Set delta jet
  have hdeltaE := s2_congrA (evalDelta_sound hval hK0m hK1m hK2m hK3m)
    (g := fun x => deltaXY (embedY cfg x)) fun x => by
      dsimp only [k0R, k1R, k2R, k3R, x1R, x2R, x4R, x5R, w2R, w3R, w5R, w6R]
      unfold deltaXY deltaX embedY vec6; ring
  obtain ⟨sqD, hsqK, hr⟩ := option_casesOn_someA hr
  rw [s2SqrtK_eqA] at hsqK
  have hsqE := s2_sqrtA hval hdeltaE hsqK
  have h2sqE := s2_mulKA hval hsqE siMem_siTwoA
  obtain ⟨inv2SqD, hinv2K, hr⟩ := option_casesOn_someA hr
  have hinv2 : s2InvPos (mkSBox2 b) (s2MulK sqD siTwo56) = some inv2SqD := by
    rw [← s2InvPosK_eqA, ← s2MulKK_eqA]; exact hinv2K
  obtain ⟨inv2Pre, hpre, hr⟩ := option_casesOn_someA hr
  dsimp only [packPoly2DCfg] at hr
  have hinv2E := s2_invPosA hval h2sqE hinv2
  -- Check all 6 dihedrals
  have hd4_0E := s2_congrA (evalD4_0_sound hval hK1m hK3m)
    (g := fun x =>
      let y := embedY cfg x
      let S := y 0 * y 0 + y 3 * y 3 + (y 1 * y 1 + y 2 * y 2 + (y 4 * y 4 + y 5 * y 5))
      (y 4 * y 4 - y 2 * y 2) * (y 1 * y 1 - y 5 * y 5) + y 0 * y 0 * (S - y 0 * y 0 * 2 - y 3
        * y 3 * 3))
    (fun x => by
      dsimp only [k1R, k3R, x1R, x2R, x4R, x5R, w2R, w3R, w5R, w6R, embedY, vec6]
      ring)
  have hd4_3E := s2_congrA (evalD4_3_sound hval hK1m hK2m)
    (g := fun x =>
      let y := embedY cfg x
      let S := y 0 * y 0 + y 3 * y 3 + (y 1 * y 1 + y 2 * y 2 + (y 4 * y 4 + y 5 * y 5))
      (y 5 * y 5 - y 4 * y 4) * (y 2 * y 2 - y 1 * y 1) + y 3 * y 3 * (S - y 3 * y 3 * 2 - y 0
        * y 0 * 3))
    (fun x => by
      dsimp only [k1R, k2R, x1R, x2R, x4R, x5R, w2R, w3R, w5R, w6R, embedY, vec6]
      ring)
  have hd4_1E := s2_congrA (mkBilinD4_sound hval (siMem_subK_A hx1m hx2m) (siMem_subK_A hx1m hx5m)
      (siMem_addK_A (siMem_mulK_A hx5m hx2m)
        (siMem_mulK_A hx1m (siMem_subK_A (siMem_subK_A hK1m (siMem_doubleK_A hx1m))
          (siMem_mulK_A hx4m siMem_siThreeA)))))
    (g := fun x =>
      let y := embedY cfg x
      let S := y 0 * y 0 + y 3 * y 3 + (y 1 * y 1 + y 2 * y 2 + (y 4 * y 4 + y 5 * y 5))
      (y 5 * y 5 - y 0 * y 0) * (y 2 * y 2 - y 3 * y 3) + y 1 * y 1 * (S - y 1 * y 1 * 2 - y 4
        * y 4 * 3))
    (fun x => by
      dsimp only [k1R, x1R, x2R, x4R, x5R, w2R, w3R, w5R, w6R, embedY, vec6]
      ring)
  have hd4_2E := s2_congrA (mkBilinD4_sound hval (siMem_subK_A hx2m hx1m) (siMem_subK_A hx2m hx4m)
      (siMem_addK_A (siMem_mulK_A hx1m hx4m)
        (siMem_mulK_A hx2m (siMem_subK_A (siMem_subK_A hK1m (siMem_doubleK_A hx2m))
          (siMem_mulK_A hx5m siMem_siThreeA)))))
    (g := fun x =>
      let y := embedY cfg x
      let S := y 0 * y 0 + y 3 * y 3 + (y 1 * y 1 + y 2 * y 2 + (y 4 * y 4 + y 5 * y 5))
      (y 3 * y 3 - y 1 * y 1) * (y 0 * y 0 - y 4 * y 4) + y 2 * y 2 * (S - y 2 * y 2 * 2 - y 5
        * y 5 * 3))
    (fun x => by
      dsimp only [k1R, x1R, x2R, x4R, x5R, w2R, w3R, w5R, w6R, embedY, vec6]
      ring)
  have hd4_4E := s2_congrA (mkBilinD4_sound hval (siMem_subK_A hx4m hx5m) (siMem_subK_A hx4m hx2m)
      (siMem_addK_A (siMem_mulK_A hx5m hx2m)
        (siMem_mulK_A hx4m (siMem_subK_A (siMem_subK_A hK1m (siMem_doubleK_A hx4m))
          (siMem_mulK_A hx1m siMem_siThreeA)))))
    (g := fun x =>
      let y := embedY cfg x
      let S := y 0 * y 0 + y 3 * y 3 + (y 1 * y 1 + y 2 * y 2 + (y 4 * y 4 + y 5 * y 5))
      (y 3 * y 3 - y 5 * y 5) * (y 0 * y 0 - y 2 * y 2) + y 4 * y 4 * (S - y 4 * y 4 * 2 - y 1
        * y 1 * 3))
    (fun x => by
      dsimp only [k1R, x1R, x2R, x4R, x5R, w2R, w3R, w5R, w6R, embedY, vec6]
      ring)
  have hd4_5E := s2_congrA (mkBilinD4_sound hval (siMem_subK_A hx5m hx4m) (siMem_subK_A hx5m hx1m)
      (siMem_addK_A (siMem_mulK_A hx1m hx4m)
        (siMem_mulK_A hx5m (siMem_subK_A (siMem_subK_A hK1m (siMem_doubleK_A hx5m))
          (siMem_mulK_A hx2m siMem_siThreeA)))))
    (g := fun x =>
      let y := embedY cfg x
      let S := y 0 * y 0 + y 3 * y 3 + (y 1 * y 1 + y 2 * y 2 + (y 4 * y 4 + y 5 * y 5))
      (y 3 * y 3 - y 4 * y 4) * (y 0 * y 0 - y 1 * y 1) + y 5 * y 5 * (S - y 5 * y 5 * 2 - y 2
        * y 2 * 3))
    (fun x => by
      dsimp only [k1R, x1R, x2R, x4R, x5R, w2R, w3R, w5R, w6R, embedY, vec6]
      ring)
  obtain ⟨d0, hd0, hr⟩ := option_casesOn_someA hr
  obtain ⟨d1, hd1, hr⟩ := option_casesOn_someA hr
  obtain ⟨d2, hd2, hr⟩ := option_casesOn_someA hr
  obtain ⟨d3, hd3, hr⟩ := option_casesOn_someA hr
  obtain ⟨d4, hd4, hr⟩ := option_casesOn_someA hr
  obtain ⟨d5, hd5, hr⟩ := option_casesOn_someA hr
  simp only [Option.some.injEq] at hr; subst hr
  have hd0E := evalDihVarZero_soundA hval h2sqE hd4_0E (by rwa [← s2MulKK_eqA])
  have hd1E := evalDihConstWingK_soundA hval hinv2E hpre hd4_1E hiy1m hd1
  have hd2E := evalDihConstWingK_soundA hval hinv2E hpre hd4_2E hiy2m hd2
  have hd3E := evalDihVarOne_soundA hval h2sqE hd4_3E (by rwa [← s2MulKK_eqA])
  have hd4E := evalDihConstWingK_soundA hval hinv2E hpre hd4_4E hiy4m hd4
  have hd5E := evalDihConstWingK_soundA hval hinv2E hpre hd4_5E hiy5m hd5
  have hterm0 := weightDihVar0_enclose hval cfg hd0E hnegG
  have hterm3 := weightDihVar3_enclose hval cfg hd3E hnegG
  have hwm : ∀ {v : ℝ} {s : SI}, V2Sound.siMem s v → V2Sound.siMem (siMul56 (siAdd (siMul56 s
    siGchi1) siGchi0) (if cfg.gHalf then siNegHalf56 else siNegOne56)) ((v * gchi1R + gchi0R)
    * negGR) :=
    fun hm => V2Sound.siMem_mul56 (V2Sound.siMem_add (V2Sound.siMem_mul56 hm siMem_siGchi1A)
      siMem_siGchi0A) hnegG
  simp only [s2SubK_eqA, s2AddK_eqA, s2AddCK_eqA, s2MulKK_eqA] at hchk
  have hacc6 := s2_addA hval (s2_addA hval (s2_addA hval (s2_addA hval (s2_addA hval (s2_addA
    hval
    (s2_addCA hval (s2_mulKA hval hsqE hcVol) (V2Sound.siMem_mul56 siMem_si8Mm1A hcG))
    hterm0) (s2_mulKA hval hd1E (hwm hy1m))) (s2_mulKA hval hd2E (hwm hy2m)))
    hterm3) (s2_mulKA hval hd4E (hwm hy4m))) (s2_mulKA hval hd5E (hwm hy5m))
  have hpos := s2SlackOk_posA hval (s2_subA hval hacc6 (evalPoly2DAnalytic_sound hval
    cfg.poly)) hchk
  intro x hx
  have hpx := hpos x hx
  have hrx := box2SubB_mem hsub hx
  have hd0_eq := dih_formula_eqA cfg root hroot 0 (by decide) (sigBit lf.sig 0) x hrx
  have hd1_eq := dih_formula_eqA cfg root hroot 1 (by decide) (sigBit lf.sig 1) x hrx
  have hd2_eq := dih_formula_eqA cfg root hroot 2 (by decide) (sigBit lf.sig 2) x hrx
  have hd3_eq := dih_formula_eqA cfg root hroot 3 (by decide) (sigBit lf.sig 3) x hrx
  have hd4_eq := dih_formula_eqA cfg root hroot 4 (by decide) (sigBit lf.sig 4) x hrx
  have hd5_eq := dih_formula_eqA cfg root hroot 5 (by decide) (sigBit lf.sig 5) x hrx
  dsimp only [dihPerm] at hd0_eq hd1_eq hd2_eq hd3_eq hd4_eq hd5_eq
  simp only [Nat.reduceLT, ↓reduceDIte] at hd0_eq hd1_eq hd2_eq hd3_eq hd4_eq hd5_eq
  dsimp only [w2R, w3R, w5R, w6R] at hpx
  simp only [embedY, vec6] at hd0_eq hd1_eq hd2_eq hd3_eq hd4_eq hd5_eq hpx
  rw [hd0_eq, hd1_eq, hd2_eq, hd3_eq, hd4_eq, hd5_eq] at hpx
  have hox_eq := cornerFormula_eq_weightedDihedrals hroot hrx
  dsimp only [w2R, w3R, w5R, w6R, embedY, vec6] at hox_eq
  change evalPoly2D cfg.poly (x 0) (x 1) < oxGenFCfg (cornerOxCfg cfg) (vec6 (x 0) (qrVal
    cfg.w2 : ℝ) (qrVal cfg.w3 : ℝ) (x 1) (qrVal cfg.w5 : ℝ) (qrVal cfg.w6 : ℝ))
  linarith only [hpx, hox_eq]

private theorem popLeaf2D_sound {P : Leaf2D → Prop} {box : CBox2} :
    ∀ {cur : List Leaf2D} {rest : List (List Leaf2D)} {cur' : List Leaf2D} {rest' : List (List
      Leaf2D)},
      popLeaf2D box cur rest = some (cur', rest') →
      (∀ lf ∈ cur, P lf) →
      (∀ b ∈ rest, ∀ lf ∈ b, P lf) →
      (∃ lf, box2SubB box (leaf2DBox lf) = true ∧ P lf) ∧
      (∀ lf ∈ cur', P lf) ∧
      (∀ b ∈ rest', ∀ lf ∈ b, P lf)
  | lf :: xs, bs, cur', rest', hpop, hcur, hrest => by
    unfold popLeaf2D at hpop
    cases hsub : box2SubB box (leaf2DBox lf) with
    | false => simp [hsub] at hpop
    | true =>
      simp only [hsub, Option.some.injEq, Prod.mk.injEq] at hpop
      obtain ⟨rfl, rfl⟩ := hpop
      exact ⟨⟨lf, hsub, hcur lf (List.mem_cons_self ..)⟩, fun l hl => hcur l (List.mem_cons_of_mem _
        hl), hrest⟩
  | [], b :: bs, cur', rest', hpop, _, hrest => by
    unfold popLeaf2D at hpop
    exact popLeaf2D_sound hpop (hrest b (List.mem_cons_self ..)) (fun b' hb' => hrest b'
      (List.mem_cons_of_mem _ hb'))
  | [], [], _, _, hpop, _, _ => by simp [popLeaf2D] at hpop


private theorem box2Split_cover (box : CBox2) (d : Fin 2) (c : QR) {x : Fin 2 → ℝ} (hx : box2Mem box
  x) :
    box2Mem (box2SplitLeft box d c) x ∨ box2Mem (box2SplitRight box d c) x := by
  by_cases hle : x d ≤ (qrVal c : ℝ)
  · left; intro i
    have hxi := hx i
    by_cases hi : i = d
    · subst hi; simp [box2SplitLeft, hxi.1, hle]
    · simp [box2SplitLeft, hi, hxi.1, hxi.2]
  · right; intro i
    have hxi := hx i
    by_cases hi : i = d
    · subst hi; simp [box2SplitRight, le_of_not_ge hle, hxi.2]
    · simp [box2SplitRight, hi, hxi.1, hxi.2]

private theorem checkTree2DStreamGo_sound {P : (Fin 2 → ℝ) → Prop} {Q : Leaf2D → Prop}
    (hPQ : ∀ lf, Q lf → ∀ x, box2Mem (leaf2DBox lf) x → P x) :
    ∀ (t : Tree2DS) {cur : List Leaf2D} {rest : List (List Leaf2D)} {box : CBox2} {cur' : List
      Leaf2D} {rest' : List (List Leaf2D)},
      checkTree2DStreamGo cur rest box t = some (cur', rest') →
      (∀ lf ∈ cur, Q lf) →
      (∀ b ∈ rest, ∀ lf ∈ b, Q lf) →
      (∀ x, box2Mem box x → P x) ∧ (∀ lf ∈ cur', Q lf) ∧ (∀ b ∈ rest', ∀ lf ∈ b, Q lf)
  | .cert, _, _, _, _, _, hgo, hcur, hrest => by
    obtain ⟨⟨lf, hsub, hqlf⟩, hcur', hrest'⟩ := popLeaf2D_sound hgo hcur hrest
    exact ⟨fun x hx => hPQ lf hqlf x (box2SubB_mem hsub hx), hcur', hrest'⟩
  | .node d c l r, cur, rest, box, cur', rest', hgo, hcur, hrest => by
    unfold checkTree2DStreamGo at hgo
    cases hl : checkTree2DStreamGo cur rest (box2SplitLeft box d c) l with
    | none => simp [hl] at hgo
    | some p =>
      simp only [hl] at hgo
      obtain ⟨hPl, hcur1, hrest1⟩ := checkTree2DStreamGo_sound hPQ l hl hcur hrest
      obtain ⟨hPr, hcur2, hrest2⟩ := checkTree2DStreamGo_sound hPQ r hgo hcur1 hrest1
      refine ⟨fun x hx => ?_, hcur2, hrest2⟩
      rcases box2Split_cover box d c hx with hxl | hxr
      · exact hPl x hxl
      · exact hPr x hxr

/-- **MASTER ONE-SHOT 2D CORNER POLYNOMIAL THEOREM (`M2DAnalytic56` + `O(N)` Stream Tree)**. -/
theorem oxCorner2D_gt_poly_analytic56 (cfg : Poly2DCfg) (root : CBox2)
    (batches : List (List Leaf2D)) (tree : Tree2DS)
    (hrootB : checkCornerRoot2DB cfg root = true)
    (hbatches : ∀ b ∈ batches, checkLeaf2DBatchAnalytic56 cfg root b = true)
    (htree : checkTree2DStream batches root tree = true) :
    ∀ y1 y4 : ℝ,
      (qrVal (root.lo 0) : ℝ) ≤ y1 → y1 ≤ (qrVal (root.hi 0) : ℝ) →
      (qrVal (root.lo 1) : ℝ) ≤ y4 → y4 ≤ (qrVal (root.hi 1) : ℝ) →
      evalPoly2D cfg.poly y1 y4 <
        oxGenFCfg (cornerOxCfg cfg)
          (vec6 y1 (qrVal cfg.w2 : ℝ) (qrVal cfg.w3 : ℝ) y4 (qrVal cfg.w5 : ℝ) (qrVal cfg.w6 : ℝ))
            := by
  have hroot := oxRootCond_of_checkCornerRoot2DB cfg root hrootB
  unfold checkTree2DStream at htree
  cases hgo : checkTree2DStreamGo [] batches root tree with
  | none => simp [hgo] at htree
  | some p =>
    have hbatch_all : ∀ b ∈ batches, ∀ lf ∈ b, ∃ pk, packPoly2DAnalyticCfgK cfg = some pk ∧
      checkLeaf2DAnalyticPackedK pk root lf = true := by
      intro b hb lf hlf
      have hbm := hbatches b hb
      unfold checkLeaf2DBatchAnalytic56 at hbm
      cases hpk : packPoly2DAnalyticCfgK cfg with
      | none => simp [hpk] at hbm
      | some pk =>
        simp only [hpk] at hbm
        rw [checkLeaf2DBatchAnalyticListK_eq_all] at hbm
        exact ⟨pk, rfl, List.all_eq_true.mp hbm lf hlf⟩
    have hcov := (checkTree2DStreamGo_sound
      (P := fun x => evalPoly2D cfg.poly (x 0) (x 1) < oxGenFCfg (cornerOxCfg cfg) (embedY cfg x))
      (Q := fun lf => ∃ pk, packPoly2DAnalyticCfgK cfg = some pk ∧ checkLeaf2DAnalyticPackedK pk
        root lf = true)
      (fun lf ⟨pk, hpk, hchk⟩ => checkLeaf2DAnalyticPackedK_sound hpk hroot hchk)
      tree hgo (fun _ h => nomatch h) hbatch_all).1
    intro y1 y4 h1l h1h h4l h4h
    exact hcov (vec2 y1 y4) fun i => by
      fin_cases i
      · exact ⟨h1l, h1h⟩
      · exact ⟨h4l, h4h⟩

end Kepler.Nli.OxCompact.Masters
