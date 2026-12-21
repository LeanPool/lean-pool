/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
module

public import LeanPool.Kepler.Text.Local.PentHexDirect.FastJet4
public import LeanPool.Kepler.Text.Local.PentHexDirect.FastJetBridge

/-!
# Fast Jet4Sound

Kepler.Text.Local.PentHexDirect.FastJet4Sound — Zero-Duplication Soundness for `FastJet4`.

Maps `J4` into `SJet56` via `j4ToSJet pin5`:
- `pin5 = false`: active dims `(0,1,2,3)` with `a4 = a5 = false` (`1AEar`, `1AEarDiag`).
- `pin5 = true`:  active dims `(0,1,2,5)` with `a3 = a4 = false` (`1BQCutSP_lo`, `1BQCutSP_hi_hi`).

Reuses `FlatCoreV2Sound`, `AnalyticTetra56Sound`, `CertSoundDirect56`, and `CertSoundLeaf56`
directly.
Trust: zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`.
-/

@[expose] public section

namespace Kepler.Text.Local.PentHexDirect

open OxI
open Kepler.Text
open Kepler.Nli.Engines
open Kepler.Nli.Engines.OxCompact (CBox6 tBox qrToQ boxValidB)
open Kepler.Nli.Engines.LpCompact


/-- Embed a flat 4D `J4` jet into `SJet56` (`pin5=false`: `(0,1,2,3)`; `pin5=true`: `(0,1,2,5)`). -/
def j4ToSJet (pin5 : Bool) (a : SBoxA) (x : J4) : SJet56 :=
  .full x.v
    ⟨Bool.casesOn a.a0 .zero x.g0,
     Bool.casesOn a.a1 .zero x.g1,
     Bool.casesOn a.a2 .zero x.g2,
     Bool.casesOn pin5 (Bool.casesOn a.a3 .zero x.g3) .zero,
     .zero,
     Bool.casesOn pin5 .zero (Bool.casesOn a.a5 .zero x.g3)⟩
    ⟨⟨Bool.casesOn a.a0 .zero x.e00,
      Bool.casesOn (a.a1 && a.a0) .zero x.e10,
      Bool.casesOn a.a1 .zero x.e11,
      Bool.casesOn (a.a2 && a.a0) .zero x.e20,
      Bool.casesOn (a.a2 && a.a1) .zero x.e21,
      Bool.casesOn a.a2 .zero x.e22⟩,
     Bool.casesOn pin5
       (Bool.casesOn a.a3 none (some
         ⟨Bool.casesOn a.a0 .zero x.e30,
          Bool.casesOn a.a1 .zero x.e31,
          Bool.casesOn a.a2 .zero x.e32,
          x.e33⟩))
       none,
     none,
     Bool.casesOn pin5 none
       (Bool.casesOn a.a5 none (some
         ⟨Bool.casesOn a.a0 .zero x.e30,
          Bool.casesOn a.a1 .zero x.e31,
          Bool.casesOn a.a2 .zero x.e32,
          .zero,
          .zero,
          x.e33⟩))⟩

private theorem j4ToSJet_isFull (pin5 : Bool) (a : SBoxA) (x : J4) :
    ∃ v g e, j4ToSJet pin5 a x = .full v g e := ⟨_, _, _, rfl⟩

private theorem j4ToSJet_hess_rows (pin5 : Bool) (a : SBoxA)
    (hinact : if pin5 then a.a3 = false ∧ a.a4 = false else a.a4 = false ∧ a.a5 = false) (x : J4) :
    ∀ v g e, j4ToSJet pin5 a x = .full v g e →
      (a.a3 = true → e.r3.isSome = true) ∧
      (a.a4 = true → e.r4.isSome = true) ∧
      (a.a5 = true → e.r5.isSome = true) := by
  intro v g e h; injection h with _ _ he; subst he
  cases pin5 <;> simp_all [j4ToSJet]

private theorem j4_w_parts (box : SBox56) (pin5 : Bool)
    (haw : ∀ i : Fin 6, box.a.get i = false → box.w.get i = 0)
    (hinact : if pin5 then box.a.a3 = false ∧ box.a.a4 = false else box.a.a4 = false ∧ box.a.a5 =
      false) :
    (box.a.a0 = false → box.w.w0 = 0) ∧
    (box.a.a1 = false → box.w.w1 = 0) ∧
    (box.a.a2 = false → box.w.w2 = 0) ∧
    (if pin5 then box.w.w3 = 0 ∧ box.w.w4 = 0 ∧ (box.a.a5 = false → box.w.w5 = 0)
     else box.w.w4 = 0 ∧ box.w.w5 = 0 ∧ (box.a.a3 = false → box.w.w3 = 0)) := by
  refine ⟨haw 0, haw 1, haw 2, ?_⟩
  cases pin5 <;> simp only [Bool.false_eq_true, ↓reduceIte] at hinact ⊢
  · exact ⟨haw 4 hinact.1, haw 5 hinact.2, haw 3⟩
  · exact ⟨haw 3 hinact.1, haw 4 hinact.2, haw 5⟩

/-! ## `j4VBPB` / `j4PB` Equivalence to `sFullSumsK` -/

private def j4G (pin5 : Bool) (a : SBoxA) (x : J4) : SVec6 :=
  Bool.casesOn pin5
    ⟨Bool.casesOn a.a0 .zero x.g0, Bool.casesOn a.a1 .zero x.g1, Bool.casesOn a.a2 .zero x.g2,
     Bool.casesOn a.a3 .zero x.g3, .zero, .zero⟩
    ⟨Bool.casesOn a.a0 .zero x.g0, Bool.casesOn a.a1 .zero x.g1, Bool.casesOn a.a2 .zero x.g2,
     .zero, .zero, Bool.casesOn a.a5 .zero x.g3⟩

private def j4E (pin5 : Bool) (a : SBoxA) (x : J4) : SHess6 :=
  Bool.casesOn pin5
    ⟨⟨x.e00, Bool.casesOn a.a0 .zero x.e10, x.e11,
      Bool.casesOn a.a0 .zero x.e20, Bool.casesOn a.a1 .zero x.e21, x.e22⟩,
     Bool.casesOn a.a3 none (some ⟨Bool.casesOn a.a0 .zero x.e30, Bool.casesOn a.a1 .zero x.e31,
       Bool.casesOn a.a2 .zero x.e32, x.e33⟩),
     none, none⟩
    ⟨⟨x.e00, Bool.casesOn a.a0 .zero x.e10, x.e11,
      Bool.casesOn a.a0 .zero x.e20, Bool.casesOn a.a1 .zero x.e21, x.e22⟩,
     none, none,
     Bool.casesOn a.a5 none (some ⟨Bool.casesOn a.a0 .zero x.e30, Bool.casesOn a.a1 .zero x.e31,
       Bool.casesOn a.a2 .zero x.e32, .zero, .zero, x.e33⟩)⟩

private theorem j4VBPB_eq_sFullSums (pin5 : Bool) (box : SBox56)
    (hinact : if pin5 then box.a.a3 = false ∧ box.a.a4 = false else box.a.a4 = false ∧ box.a.a5 =
      false)
    (haw : ∀ i : Fin 6, box.a.get i = false → box.w.get i = 0) (x : J4) :
    let w3 := Bool.casesOn pin5 box.w.w3 box.w.w5
    let pb := j4VBPB box.w.w0 box.w.w1 box.w.w2 w3 x
    let fs := sFullSumsK box.w box.a (j4E pin5 box.a x)
    let gs := gradSum56K box.w (j4G pin5 box.a x)
    pb.vb = siInflateK x.v (Nat.add gs fs.herr) ∧
    (box.a.a0 = true → pb.p0 = siInflateK x.g0 fs.r0) ∧
    (box.a.a1 = true → pb.p1 = siInflateK x.g1 fs.r1) ∧
    (box.a.a2 = true → pb.p2 = siInflateK x.g2 fs.r2) ∧
    ((if pin5 then box.a.a5 else box.a.a3) = true →
      pb.p3 = siInflateK x.g3 (if pin5 then fs.rs5 else fs.rs3)) := by
  obtain ⟨hw0, hw1, hw2, hwrest⟩ := j4_w_parts box pin5 haw hinact
  have hm0 : ∀ y : SI, wAbsK box.w.w0 (Bool.casesOn box.a.a0 .zero y) = wAbsK box.w.w0 y := fun y =>
    fj_wAbsK_mask _ _ y hw0
  have hm1 : ∀ y : SI, wAbsK box.w.w1 (Bool.casesOn box.a.a1 .zero y) = wAbsK box.w.w1 y := fun y =>
    fj_wAbsK_mask _ _ y hw1
  have hm2 : ∀ y : SI, wAbsK box.w.w2 (Bool.casesOn box.a.a2 .zero y) = wAbsK box.w.w2 y := fun y =>
    fj_wAbsK_mask _ _ y hw2
  cases pin5 <;> simp only [Bool.false_eq_true, ↓reduceIte] at hinact hwrest ⊢
  · obtain ⟨hw4z, hw5z, hw3f⟩ := hwrest
    rcases hinact with ⟨ha4, ha5⟩
    have hm3 : ∀ y : SI, wAbsK box.w.w3 (Bool.casesOn box.a.a3 .zero y) = wAbsK box.w.w3 y := fun y
      => fj_wAbsK_mask _ _ y hw3f
    have hc3 : ∀ (a : Bool) (f : SRow3 → SI) (z : SRow3),
        wAbsK box.w.w3 (match (if a = true then some z else none) with | none => .zero | some r => f
          r) =
          wAbsK box.w.w3 (if a = true then f z else .zero) := fun a f z => by cases a <;> rfl
    have h3eq : ∀ (a : Bool) (z0 z1 z2 z3 : SI),
        (match (if a = true then some ({ e30 := z0, e31 := z1, e32 := z2, e33 := z3 } : SRow3) else
          none) with
         | none => (0 : Nat)
         | some r => wAbsK box.w.w0 r.e30 + wAbsK box.w.w1 r.e31 + wAbsK box.w.w2 r.e32 + wAbsK
           box.w.w3 r.e33) =
        if a = true then wAbsK box.w.w0 z0 + wAbsK box.w.w1 z1 + wAbsK box.w.w2 z2 + wAbsK box.w.w3
          z3 else 0 :=
      fun a z0 z1 z2 z3 => by cases a <;> simp
    have hf : ∀ (b : Bool) (w : Nat) (hw : b = false → w = 0) (y : SI), wAbsK w (if b = true then y
      else .zero) = wAbsK w y :=
      fun b w hw y => by cases h : b <;> simp [hw, h, fj_wAbsK_zero_w]
    have hmb' : ∀ (b : Bool) (w : Nat) (hw : b = false → w = 0) (k : Nat),
        (if b = true then w * (if b = true then k else Nat.zero) else Nat.zero) = w * k :=
      fun b w hw k => by cases h : b <;> simp [hw, h]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp only [j4VBPB, j4E, j4G, sFullSumsK, row3SumK, gradSum56K, ha4, ha5, hw4z, hw5z,
        fj_wAbsK_zero_w, fj_natCeilShift56K_zero, fj_bool_casesOn_ite, fj_option_casesOn_match,
        Bool.false_eq_true, ↓reduceIte, Nat.add_eq, Nat.mul_eq, Nat.add_zero, Nat.zero_add,
          Nat.zero_mul, Nat.mul_zero, Nat.add_assoc,
        h3eq, hc3, hf _ _ hw0, hf _ _ hw1, hf _ _ hw2, hf _ _ hw3f,
        hmb' _ _ hw0, hmb' _ _ hw1, hmb' _ _ hw2, hmb' _ _ hw3f]
      cases h3 : box.a.a3 <;>
        simp only [h3, Bool.false_eq_true, ↓reduceIte, hw3f, fj_wAbsK_zero_w,
          fj_natCeilShift56K_zero,
          Nat.add_zero, Nat.zero_add, Nat.zero_mul, Nat.mul_zero, Nat.add_assoc,
          hf _ _ hw0, hf _ _ hw1, hf _ _ hw2, hmb' _ _ hw0, hmb' _ _ hw1, hmb' _ _ hw2,
          show ∀ (b : Bool) (w : Nat), (b = false → w = 0) → ∀ k, (if b = true then w * k else 0) =
            w * k from fun b w hw k => by cases h : b <;> simp [hw, h]]
      · congr 3
        refine congrArg₂ (fun a b : Nat => a + b) ?_ (congrArg₂ (fun a b : Nat => a + b) ?_ ?_)
        · cases h : box.a.a0
          · rw [hw0 h, Nat.zero_mul, Nat.zero_mul]
          · simp only [h, ↓reduceIte]
        · cases h : box.a.a1
          · rw [hw1 h, Nat.zero_mul, Nat.zero_mul]
          · simp only [h, ↓reduceIte]
        · rfl
      · congr 3
        refine congrArg₂ (fun a b : Nat => a + b) ?_ (congrArg₂ (fun a b : Nat => a + b) ?_
          (congrArg₂ (fun a b : Nat => a + b) ?_ rfl))
        · cases h : box.a.a0
          · rw [hw0 h, Nat.zero_mul, Nat.zero_mul]
          · simp only [h, ↓reduceIte]
        · cases h : box.a.a1
          · rw [hw1 h, Nat.zero_mul, Nat.zero_mul]
          · simp only [h, ↓reduceIte]
        · cases h : box.a.a2
          · rw [hw2 h, Nat.zero_mul, Nat.zero_mul]
          · simp only [h, ↓reduceIte]
    · intro h0; simp only [j4VBPB, j4E, sFullSumsK, ha4, ha5, hw4z, hw5z, h0, fj_bool_casesOn_ite,
      fj_option_casesOn_match, Bool.false_eq_true, ↓reduceIte, h3eq, hc3, hf _ _ hw3f,
      fj_wAbsK_zero_w, Nat.add_eq, Nat.add_zero, Nat.zero_add, Nat.add_assoc]
      cases h3 : box.a.a3 <;> simp [hw3f, h3, fj_wAbsK_zero_w, Nat.add_assoc]
    · intro h1; simp only [j4VBPB, j4E, sFullSumsK, ha4, ha5, hw4z, hw5z, h1, fj_bool_casesOn_ite,
      fj_option_casesOn_match, Bool.false_eq_true, ↓reduceIte, h3eq, hc3, hf _ _ hw0, hf _ _ hw3f,
      fj_wAbsK_zero_w, Nat.add_eq, Nat.add_zero, Nat.zero_add, Nat.add_assoc]
      cases h3 : box.a.a3 <;> simp [hw3f, h3, fj_wAbsK_zero_w, Nat.add_assoc]
    · intro h2; simp only [j4VBPB, j4E, sFullSumsK, ha4, ha5, hw4z, hw5z, h2, fj_bool_casesOn_ite,
      fj_option_casesOn_match, Bool.false_eq_true, ↓reduceIte, h3eq, hc3, hf _ _ hw0, hf _ _ hw1, hf
      _ _ hw3f, fj_wAbsK_zero_w, Nat.add_eq, Nat.add_zero, Nat.zero_add, Nat.add_assoc]
      cases h3 : box.a.a3 <;> simp [hw3f, h3, fj_wAbsK_zero_w, Nat.add_assoc]
    · intro h3; simp only [j4VBPB, j4E, sFullSumsK, row3SumK, ha4, ha5, hw4z, hw5z, h3,
      fj_bool_casesOn_ite, fj_option_casesOn_match, Bool.false_eq_true, ↓reduceIte, hf _ _ hw0, hf _
      _ hw1, hf _ _ hw2, fj_wAbsK_zero_w, Nat.add_eq, Nat.add_zero, Nat.zero_add, Nat.add_assoc]
  · obtain ⟨hw3z, hw4z, hw5f⟩ := hwrest
    rcases hinact with ⟨ha3, ha4⟩
    have hm5 : ∀ y : SI, wAbsK box.w.w5 (Bool.casesOn box.a.a5 .zero y) = wAbsK box.w.w5 y := fun y
      => fj_wAbsK_mask _ _ y hw5f
    have hc5 : ∀ (a : Bool) (f : SRow5 → SI) (z : SRow5),
        wAbsK box.w.w5 (match (if a = true then some z else none) with | none => .zero | some r => f
          r) =
          wAbsK box.w.w5 (if a = true then f z else .zero) := fun a f z => by cases a <;> rfl
    have h5eq : ∀ (a : Bool) (z0 z1 z2 z5 : SI),
        (match (if a = true then some ({ e50 := z0, e51 := z1, e52 := z2, e53 := .zero, e54 :=
          .zero, e55 := z5 } : SRow5) else none) with
         | none => (0 : Nat)
         | some r => wAbsK box.w.w0 r.e50 + wAbsK box.w.w1 r.e51 + wAbsK box.w.w2 r.e52 + wAbsK
           box.w.w5 r.e55) =
        if a = true then wAbsK box.w.w0 z0 + wAbsK box.w.w1 z1 + wAbsK box.w.w2 z2 + wAbsK box.w.w5
          z5 else 0 :=
      fun a z0 z1 z2 z5 => by cases a <;> simp
    have hf : ∀ (b : Bool) (w : Nat) (hw : b = false → w = 0) (y : SI), wAbsK w (if b = true then y
      else .zero) = wAbsK w y :=
      fun b w hw y => by cases h : b <;> simp [hw, h, fj_wAbsK_zero_w]
    have hmb' : ∀ (b : Bool) (w : Nat) (hw : b = false → w = 0) (k : Nat),
        (if b = true then w * (if b = true then k else Nat.zero) else Nat.zero) = w * k :=
      fun b w hw k => by cases h : b <;> simp [hw, h]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp only [j4VBPB, j4E, j4G, sFullSumsK, row5SumK, gradSum56K, ha3, ha4, hw3z, hw4z,
        fj_wAbsK_zero_w, fj_natCeilShift56K_zero, fj_bool_casesOn_ite, fj_option_casesOn_match,
        Bool.false_eq_true, ↓reduceIte, Nat.add_eq, Nat.mul_eq, Nat.add_zero, Nat.zero_add,
          Nat.zero_mul, Nat.mul_zero, Nat.add_assoc,
        h5eq, hc5, hf _ _ hw0, hf _ _ hw1, hf _ _ hw2, hf _ _ hw5f,
        hmb' _ _ hw0, hmb' _ _ hw1, hmb' _ _ hw2, hmb' _ _ hw5f]
      cases h5 : box.a.a5 <;>
        simp only [h5, Bool.false_eq_true, ↓reduceIte, hw5f, fj_wAbsK_zero_w,
          fj_natCeilShift56K_zero,
          Nat.add_zero, Nat.zero_add, Nat.zero_mul, Nat.mul_zero, Nat.add_assoc,
          hf _ _ hw0, hf _ _ hw1, hf _ _ hw2, hmb' _ _ hw0, hmb' _ _ hw1, hmb' _ _ hw2,
          show ∀ (b : Bool) (w : Nat), (b = false → w = 0) → ∀ k, (if b = true then w * k else 0) =
            w * k from fun b w hw k => by cases h : b <;> simp [hw, h]]
      · congr 3
        refine congrArg₂ (fun a b : Nat => a + b) ?_ (congrArg₂ (fun a b : Nat => a + b) ?_ ?_)
        · cases h : box.a.a0
          · rw [hw0 h, Nat.zero_mul, Nat.zero_mul]
          · simp only [h, ↓reduceIte]
        · cases h : box.a.a1
          · rw [hw1 h, Nat.zero_mul, Nat.zero_mul]
          · simp only [h, ↓reduceIte]
        · rfl
      · congr 3
        refine congrArg₂ (fun a b : Nat => a + b) ?_ (congrArg₂ (fun a b : Nat => a + b) ?_
          (congrArg₂ (fun a b : Nat => a + b) ?_ rfl))
        · cases h : box.a.a0
          · rw [hw0 h, Nat.zero_mul, Nat.zero_mul]
          · simp only [h, ↓reduceIte]
        · cases h : box.a.a1
          · rw [hw1 h, Nat.zero_mul, Nat.zero_mul]
          · simp only [h, ↓reduceIte]
        · cases h : box.a.a2
          · rw [hw2 h, Nat.zero_mul, Nat.zero_mul]
          · simp only [h, ↓reduceIte]
    · intro h0; simp only [j4VBPB, j4E, sFullSumsK, ha3, ha4, hw3z, hw4z, h0, fj_bool_casesOn_ite,
      fj_option_casesOn_match, Bool.false_eq_true, ↓reduceIte, h5eq, hc5, hf _ _ hw5f,
      fj_wAbsK_zero_w, Nat.add_eq, Nat.add_zero, Nat.zero_add, Nat.add_assoc]
      cases h5 : box.a.a5 <;> simp [hw5f, h5, fj_wAbsK_zero_w, Nat.add_assoc]
    · intro h1; simp only [j4VBPB, j4E, sFullSumsK, ha3, ha4, hw3z, hw4z, h1, fj_bool_casesOn_ite,
      fj_option_casesOn_match, Bool.false_eq_true, ↓reduceIte, h5eq, hc5, hf _ _ hw0, hf _ _ hw5f,
      fj_wAbsK_zero_w, Nat.add_eq, Nat.add_zero, Nat.zero_add, Nat.add_assoc]
      cases h5 : box.a.a5 <;> simp [hw5f, h5, fj_wAbsK_zero_w, Nat.add_assoc]
    · intro h2; simp only [j4VBPB, j4E, sFullSumsK, ha3, ha4, hw3z, hw4z, h2, fj_bool_casesOn_ite,
      fj_option_casesOn_match, Bool.false_eq_true, ↓reduceIte, h5eq, hc5, hf _ _ hw0, hf _ _ hw1, hf
      _ _ hw5f, fj_wAbsK_zero_w, Nat.add_eq, Nat.add_zero, Nat.zero_add, Nat.add_assoc]
      cases h5 : box.a.a5 <;> simp [hw5f, h5, fj_wAbsK_zero_w, Nat.add_assoc]
    · intro h5; simp only [j4VBPB, j4E, sFullSumsK, row5SumK, ha3, ha4, hw3z, hw4z, h5,
      fj_bool_casesOn_ite, fj_option_casesOn_match, Bool.false_eq_true, ↓reduceIte, hf _ _ hw0, hf _
      _ hw1, hf _ _ hw2, fj_wAbsK_zero_w, Nat.add_eq, Nat.add_zero, Nat.zero_add, Nat.add_assoc]

private theorem j4PB_eq_sFullSums (pin5 : Bool) (box : SBox56)
    (hinact : if pin5 then box.a.a3 = false ∧ box.a.a4 = false else box.a.a4 = false ∧ box.a.a5 =
      false)
    (haw : ∀ i : Fin 6, box.a.get i = false → box.w.get i = 0) (x : J4) :
    let w3 := Bool.casesOn pin5 box.w.w3 box.w.w5
    let pb := j4PB box.w.w0 box.w.w1 box.w.w2 w3 x
    let fs := sFullSumsK box.w box.a (j4E pin5 box.a x)
    (box.a.a0 = true → pb.p0 = siInflateK x.g0 fs.r0) ∧
    (box.a.a1 = true → pb.p1 = siInflateK x.g1 fs.r1) ∧
    (box.a.a2 = true → pb.p2 = siInflateK x.g2 fs.r2) ∧
    ((if pin5 then box.a.a5 else box.a.a3) = true →
      pb.p3 = siInflateK x.g3 (if pin5 then fs.rs5 else fs.rs3)) :=
  (j4VBPB_eq_sFullSums pin5 box hinact haw x).2

/-! ## Jet Operation Homomorphisms (`SJetEqOn` onto `SJet56` Kernel Ops) -/

private theorem j4_sVBPB_toSJet (pin5 : Bool) (box : SBox56)
    (hinact : if pin5 then box.a.a3 = false ∧ box.a.a4 = false else box.a.a4 = false ∧ box.a.a5 =
      false)
    (haw : ∀ i : Fin 6, box.a.get i = false → box.w.get i = 0) (x : J4) :
    let w3 := Bool.casesOn pin5 box.w.w3 box.w.w5
    let pb := j4VBPB box.w.w0 box.w.w1 box.w.w2 w3 x
    let vp := sVBPB56K box (j4ToSJet pin5 box.a x)
    vp.1 = pb.vb ∧
    sVB56K box (j4ToSJet pin5 box.a x) = pb.vb ∧
    (box.a.a0 = true → vp.2.p0 = pb.p0 ∧ (sPB56K box (j4ToSJet pin5 box.a x)).p0 = pb.p0) ∧
    (box.a.a1 = true → vp.2.p1 = pb.p1 ∧ (sPB56K box (j4ToSJet pin5 box.a x)).p1 = pb.p1) ∧
    (box.a.a2 = true → vp.2.p2 = pb.p2 ∧ (sPB56K box (j4ToSJet pin5 box.a x)).p2 = pb.p2) ∧
    ((if pin5 then box.a.a5 else box.a.a3) = true →
      (if pin5 then vp.2.p5 else vp.2.p3) = pb.p3 ∧
      (if pin5 then (sPB56K box (j4ToSJet pin5 box.a x)).p5 else (sPB56K box (j4ToSJet pin5 box.a
        x)).p3) = pb.p3) := by
  obtain ⟨hw0, hw1, hw2, hwrest⟩ := j4_w_parts box pin5 haw hinact
  have hf : ∀ (b : Bool) (w : Nat), (b = false → w = 0) → ∀ y : SI, wAbsK w (if b = true then y else
    .zero) = wAbsK w y :=
    fun b w hw y => by cases h : b <;> simp [hw, h, fj_wAbsK_zero_w]
  have hfa : ∀ (b c : Bool) (w : Nat), (b = false → w = 0) → ∀ y : SI,
      wAbsK w (if (b && c) = true then y else .zero) = wAbsK w (if c = true then y else .zero) :=
    fun b c w hw y => by cases h : b <;> cases c <;> simp [hw, h, fj_wAbsK_zero_w]
  obtain ⟨hv, h0, h1, h2, h3⟩ := j4VBPB_eq_sFullSums pin5 box hinact haw x
  cases pin5 <;> simp only [Bool.false_eq_true, ↓reduceIte] at hinact hwrest h3 ⊢
  · obtain ⟨hw4z, hw5z, hw3f⟩ := hwrest; rcases hinact with ⟨ha4, ha5⟩
    have hfs : sFullSumsK box.w box.a
        ⟨⟨Bool.casesOn box.a.a0 .zero x.e00, Bool.casesOn (box.a.a1 && box.a.a0) .zero x.e10,
          Bool.casesOn box.a.a1 .zero x.e11, Bool.casesOn (box.a.a2 && box.a.a0) .zero x.e20,
          Bool.casesOn (box.a.a2 && box.a.a1) .zero x.e21, Bool.casesOn box.a.a2 .zero x.e22⟩,
         Bool.casesOn box.a.a3 none (some ⟨Bool.casesOn box.a.a0 .zero x.e30, Bool.casesOn box.a.a1
           .zero x.e31, Bool.casesOn box.a.a2 .zero x.e32, x.e33⟩),
         none, none⟩ = sFullSumsK box.w box.a (j4E false box.a x) := by
      have h3eq : ∀ (a : Bool) (z0 z1 z2 z3 : SI),
          (match (if a = true then some ({ e30 := z0, e31 := z1, e32 := z2, e33 := z3 } : SRow3)
            else none) with
           | none => (0 : Nat)
           | some r => wAbsK box.w.w0 r.e30 + wAbsK box.w.w1 r.e31 + wAbsK box.w.w2 r.e32 + wAbsK
             box.w.w3 r.e33) =
          if a = true then wAbsK box.w.w0 z0 + wAbsK box.w.w1 z1 + wAbsK box.w.w2 z2 + wAbsK
            box.w.w3 z3 else 0 := fun a _ _ _ _ => by cases a <;> simp
      have hc3 : ∀ (a : Bool) (f : SRow3 → SI) (z : SRow3),
          wAbsK box.w.w3 (match (if a = true then some z else none) with | none => .zero | some r =>
            f r) =
            wAbsK box.w.w3 (if a = true then f z else .zero) := fun a _ _ => by cases a <;> rfl
      cases h0' : box.a.a0 <;> cases h1' : box.a.a1 <;> cases h2' : box.a.a2 <;> cases h3' :
        box.a.a3 <;>
        simp only [j4E, sFullSumsK, h0', h1', h2', h3', ha4, ha5, hw0, hw1, hw2, hw3f, hw4z, hw5z,
          fj_wAbsK_zero_w, fj_natCeilShift56K_zero, fj_bool_casesOn_ite, fj_option_casesOn_match,
          Bool.false_eq_true, Bool.and_true, Bool.and_false, Bool.true_and, Bool.false_and,
            ↓reduceIte,
          Nat.add_eq, Nat.mul_eq, Nat.add_zero, Nat.zero_add, Nat.zero_mul, Nat.mul_zero]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa only [sVBPB56K, j4ToSJet, j4G, hfs] using hv.symm
    · simpa only [sVB56K, j4ToSJet, j4G, hfs] using hv.symm
    · intro ha0; refine ⟨by dsimp only [sVBPB56K, j4ToSJet]; rw [hfs, ha0]; exact (h0 ha0).symm, ?_⟩
      simp only [sPB56K, row0SumK, j4ToSJet, j4VBPB, ha4, ha5, hw4z, hw5z, ha0, fj_wAbsK_zero_w,
        fj_bool_casesOn_ite, fj_option_casesOn_match, Bool.false_eq_true, ↓reduceIte, Bool.and_true,
        hf _ _ hw1, hf _ _ hw2, hf _ _ hw3f, Nat.add_eq, Nat.add_zero, Nat.add_assoc]
      cases h3' : box.a.a3 <;> simp [hw3f, h3', fj_wAbsK_zero_w, Nat.add_assoc]
    · intro ha1; refine ⟨by dsimp only [sVBPB56K, j4ToSJet]; rw [hfs, ha1]; exact (h1 ha1).symm, ?_⟩
      simp only [sPB56K, row1SumK, j4ToSJet, j4VBPB, ha4, ha5, hw4z, hw5z, ha1, fj_wAbsK_zero_w,
        fj_bool_casesOn_ite, fj_option_casesOn_match, Bool.false_eq_true, ↓reduceIte, Bool.true_and,
        Bool.and_true, hf _ _ hw0, hf _ _ hw1, hf _ _ hw2, hf _ _ hw3f, Nat.add_eq, Nat.add_zero,
        Nat.add_assoc]
      cases h3' : box.a.a3 <;> simp [hw3f, h3', hf _ _ hw2, fj_wAbsK_zero_w, Nat.add_assoc]
    · intro ha2; refine ⟨by dsimp only [sVBPB56K, j4ToSJet]; rw [hfs, ha2]; exact (h2 ha2).symm, ?_⟩
      simp only [sPB56K, row2SumK, j4ToSJet, j4VBPB, ha4, ha5, hw4z, hw5z, ha2, fj_wAbsK_zero_w,
        fj_bool_casesOn_ite, fj_option_casesOn_match, Bool.false_eq_true, ↓reduceIte, Bool.true_and,
        hf _ _ hw0, hf _ _ hw1, hf _ _ hw2, hf _ _ hw3f, Nat.add_eq, Nat.add_zero, Nat.add_assoc]
      cases h3' : box.a.a3 <;> simp [hw3f, h3', fj_wAbsK_zero_w, Nat.add_assoc]
    · intro ha3; refine ⟨by dsimp only [sVBPB56K, j4ToSJet]; rw [hfs, ha3]; exact (h3 ha3).symm, ?_⟩
      simp only [sPB56K, row3SumK, j4ToSJet, j4VBPB, ha4, ha5, hw4z, hw5z, ha3, fj_wAbsK_zero_w,
        fj_bool_casesOn_ite, fj_option_casesOn_match, Bool.false_eq_true, ↓reduceIte, hf _ _ hw0, hf
        _ _ hw1, hf _ _ hw2, Nat.add_eq, Nat.add_zero, Nat.add_assoc]
  · obtain ⟨hw3z, hw4z, hw5f⟩ := hwrest; rcases hinact with ⟨ha3, ha4⟩
    have hfs : sFullSumsK box.w box.a
        ⟨⟨Bool.casesOn box.a.a0 .zero x.e00, Bool.casesOn (box.a.a1 && box.a.a0) .zero x.e10,
          Bool.casesOn box.a.a1 .zero x.e11, Bool.casesOn (box.a.a2 && box.a.a0) .zero x.e20,
          Bool.casesOn (box.a.a2 && box.a.a1) .zero x.e21, Bool.casesOn box.a.a2 .zero x.e22⟩,
         none, none,
         Bool.casesOn box.a.a5 none (some ⟨Bool.casesOn box.a.a0 .zero x.e30, Bool.casesOn box.a.a1
           .zero x.e31, Bool.casesOn box.a.a2 .zero x.e32, .zero, .zero, x.e33⟩)⟩ = sFullSumsK box.w
           box.a (j4E true box.a x) := by
      have h5eq : ∀ (a : Bool) (z0 z1 z2 z5 : SI),
          (match (if a = true then some ({ e50 := z0, e51 := z1, e52 := z2, e53 := .zero, e54 :=
            .zero, e55 := z5 } : SRow5) else none) with
           | none => (0 : Nat)
           | some r => wAbsK box.w.w0 r.e50 + wAbsK box.w.w1 r.e51 + wAbsK box.w.w2 r.e52 + wAbsK
             box.w.w5 r.e55) =
          if a = true then wAbsK box.w.w0 z0 + wAbsK box.w.w1 z1 + wAbsK box.w.w2 z2 + wAbsK
            box.w.w5 z5 else 0 := fun a _ _ _ _ => by cases a <;> simp
      have hc5 : ∀ (a : Bool) (f : SRow5 → SI) (z : SRow5),
          wAbsK box.w.w5 (match (if a = true then some z else none) with | none => .zero | some r =>
            f r) =
            wAbsK box.w.w5 (if a = true then f z else .zero) := fun a _ _ => by cases a <;> rfl
      cases h0' : box.a.a0 <;> cases h1' : box.a.a1 <;> cases h2' : box.a.a2 <;> cases h5' :
        box.a.a5 <;>
        simp only [j4E, sFullSumsK, h0', h1', h2', h5', ha3, ha4, hw0, hw1, hw2, hw3z, hw4z, hw5f,
          fj_wAbsK_zero_w, fj_natCeilShift56K_zero, fj_bool_casesOn_ite, fj_option_casesOn_match,
          Bool.false_eq_true, Bool.and_true, Bool.and_false, Bool.true_and, Bool.false_and,
            ↓reduceIte,
          Nat.add_eq, Nat.mul_eq, Nat.add_zero, Nat.zero_add, Nat.zero_mul, Nat.mul_zero]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa only [sVBPB56K, j4ToSJet, j4G, hfs] using hv.symm
    · simpa only [sVB56K, j4ToSJet, j4G, hfs] using hv.symm
    · intro ha0; refine ⟨by dsimp only [sVBPB56K, j4ToSJet]; rw [hfs, ha0]; exact (h0 ha0).symm, ?_⟩
      simp only [sPB56K, row0SumK, j4ToSJet, j4VBPB, ha3, ha4, hw3z, hw4z, ha0, fj_wAbsK_zero_w,
        fj_bool_casesOn_ite, fj_option_casesOn_match, Bool.false_eq_true, ↓reduceIte, Bool.and_true,
        hf _ _ hw1, hf _ _ hw2, hf _ _ hw5f, Nat.add_eq, Nat.add_zero, Nat.add_assoc]
      cases h5' : box.a.a5 <;> simp [hw5f, h5', fj_wAbsK_zero_w, Nat.add_assoc]
    · intro ha1; refine ⟨by dsimp only [sVBPB56K, j4ToSJet]; rw [hfs, ha1]; exact (h1 ha1).symm, ?_⟩
      simp only [sPB56K, row1SumK, j4ToSJet, j4VBPB, ha3, ha4, hw3z, hw4z, ha1, fj_wAbsK_zero_w,
        fj_bool_casesOn_ite, fj_option_casesOn_match, Bool.false_eq_true, ↓reduceIte, Bool.true_and,
        Bool.and_true, hf _ _ hw0, hf _ _ hw1, hf _ _ hw2, hf _ _ hw5f, Nat.add_eq, Nat.add_zero,
        Nat.add_assoc]
      cases h5' : box.a.a5 <;> simp [hw5f, h5', hf _ _ hw2, fj_wAbsK_zero_w, Nat.add_assoc]
    · intro ha2; refine ⟨by dsimp only [sVBPB56K, j4ToSJet]; rw [hfs, ha2]; exact (h2 ha2).symm, ?_⟩
      simp only [sPB56K, row2SumK, j4ToSJet, j4VBPB, ha3, ha4, hw3z, hw4z, ha2, fj_wAbsK_zero_w,
        fj_bool_casesOn_ite, fj_option_casesOn_match, Bool.false_eq_true, ↓reduceIte, Bool.true_and,
        hf _ _ hw0, hf _ _ hw1, hf _ _ hw2, hf _ _ hw5f, Nat.add_eq, Nat.add_zero, Nat.add_assoc]
      cases h5' : box.a.a5 <;> simp [hw5f, h5', fj_wAbsK_zero_w, Nat.add_assoc]
    · intro ha5; refine ⟨by dsimp only [sVBPB56K, j4ToSJet]; rw [hfs, ha5]; exact (h3 ha5).symm, ?_⟩
      simp only [sPB56K, row5SumK, j4ToSJet, j4VBPB, ha3, ha4, hw3z, hw4z, ha5, fj_wAbsK_zero_w,
        fj_bool_casesOn_ite, fj_option_casesOn_match, Bool.false_eq_true, ↓reduceIte, hf _ _ hw0, hf
        _ _ hw1, hf _ _ hw2, Nat.add_eq, Nat.add_zero, Nat.add_assoc]

private theorem j4_eqOn_add (pin5 : Bool) (a : SBoxA)
    (hinact : if pin5 then a.a3 = false ∧ a.a4 = false else a.a4 = false ∧ a.a5 = false) (x y : J4)
      :
    SJetEqOn a (j4ToSJet pin5 a (j4Add x y)) (sAddJet56K (j4ToSJet pin5 a x) (j4ToSJet pin5 a y)) :=
      by
  refine ⟨rfl, ?_, ?_⟩
  · intro i hi; cases pin5 <;> fin_cases i <;> simp_all [j4ToSJet, j4Add, sAddJet56K, addGK,
    SJet56.getG, SVec6.get, SBoxA.get]
  · intro i j hi hj; cases pin5 <;> fin_cases i <;> fin_cases j <;> simp_all [j4ToSJet, j4Add,
    sAddJet56K, addHK, SJet56.getE, SHess6.get, SBoxA.get]

private theorem j4_eqOn_neg (pin5 : Bool) (a : SBoxA)
    (hinact : if pin5 then a.a3 = false ∧ a.a4 = false else a.a4 = false ∧ a.a5 = false) (x : J4) :
    SJetEqOn a (j4ToSJet pin5 a (j4Neg x)) (sSubJet56K (.const .zero) (j4ToSJet pin5 a x)) := by
  have hneg : ∀ I : SI, siSub .zero I = siNeg I := fun I => by cases I <;> rfl
  refine ⟨by simp [j4ToSJet, j4Neg, sSubJet56K, SJet56.val, siSubK_eq, siNegK_eq, hneg], ?_, ?_⟩
  · intro i hi; cases pin5 <;> fin_cases i <;> simp_all [j4ToSJet, j4Neg, sSubJet56K, negGK,
    SJet56.getG, SVec6.get, SBoxA.get, siSubK_eq, siNegK_eq, hneg]
  · intro i j hi hj; cases pin5 <;> fin_cases i <;> fin_cases j <;> simp_all [j4ToSJet, j4Neg,
    sSubJet56K, negHK, SJet56.getE, SHess6.get, SBoxA.get, siSubK_eq, siNegK_eq, hneg]

private theorem j4_eqOn_addK (pin5 : Bool) (a : SBoxA)
    (hinact : if pin5 then a.a3 = false ∧ a.a4 = false else a.a4 = false ∧ a.a5 = false) (x : J4) (c
      : SI) :
    SJetEqOn a (j4ToSJet pin5 a (j4AddK x c)) (sAddJet56K (j4ToSJet pin5 a x) (.const c)) := by
  refine ⟨rfl, ?_, ?_⟩
  · intro i hi; cases pin5 <;> fin_cases i <;> simp_all [j4ToSJet, j4AddK, sAddJet56K, SJet56.getG,
    SVec6.get, SBoxA.get, siAddK_eq, fj_siAdd_zero_r]
  · intro i j hi hj; cases pin5 <;> fin_cases i <;> fin_cases j <;> simp_all [j4ToSJet, j4AddK,
    sAddJet56K, SJet56.getE, SHess6.get, SBoxA.get, siAddK_eq, fj_siAdd_zero_r]

private theorem j4_eqOn_addLin (pin5 : Bool) (a : SBoxA)
    (hinact : if pin5 then a.a3 = false ∧ a.a4 = false else a.a4 = false ∧ a.a5 = false)
    (x : J4) (c0 g0 g1 g2 g3 : SI) :
    SJetEqOn a (j4ToSJet pin5 a (j4AddLin x c0 g0 g1 g2 g3))
      (sAddJet56K (j4ToSJet pin5 a x)
        (.lin c0 ⟨g0, g1, g2, if pin5 then .zero else g3, .zero, if pin5 then g3 else .zero⟩)) := by
  refine ⟨rfl, ?_, ?_⟩
  · intro i hi; cases pin5 <;> fin_cases i <;> simp_all [j4ToSJet, j4AddLin, sAddJet56K, addGK,
    SJet56.getG, SVec6.get, SBoxA.get]
  · intro i j hi hj; cases pin5 <;> fin_cases i <;> fin_cases j <;> simp_all [j4ToSJet, j4AddLin,
    sAddJet56K, addHK, SJet56.getE, SHess6.get, SBoxA.get]

private theorem j4_eqOn_mulK (pin5 : Bool) (a : SBoxA)
    (hinact : if pin5 then a.a3 = false ∧ a.a4 = false else a.a4 = false ∧ a.a5 = false) (x : J4) (c
      : SI) :
    SJetEqOn a (j4ToSJet pin5 a (j4MulK x c)) (sMulJetK56K (j4ToSJet pin5 a x) c) := by
  have hbr : ∀ b : Bool, Bool.casesOn b SI.zero SI.zero = SI.zero := fun b => by cases b <;> rfl
  cases c with
  | zero =>
    refine ⟨rfl, ?_, ?_⟩
    · intro i hi; cases pin5 <;> fin_cases i <;> simp_all [j4ToSJet, j4MulK, j4MulKBody, j4Const,
      sMulJetK56K, SJet56.getG, SVec6.get, SBoxA.get]
    · intro i j hi hj; cases pin5 <;> fin_cases i <;> fin_cases j <;> simp_all [j4ToSJet, j4MulK,
      j4MulKBody, j4Const, sMulJetK56K, SJet56.getE, SHess6.get, SBoxA.get]
  | pos _ _ =>
    refine ⟨rfl, ?_, ?_⟩
    · intro i hi; cases pin5 <;> fin_cases i <;> simp_all [j4ToSJet, j4MulK, j4MulKBody,
      sMulJetK56K, mulKGK, fj_bool_casesOn_ite, ite_self, hbr, SJet56.getG, SVec6.get, SBoxA.get]
    · intro i j hi hj; cases pin5 <;> fin_cases i <;> fin_cases j <;> simp_all [j4ToSJet, j4MulK,
      j4MulKBody, sMulJetK56K, mulKHK, fj_bool_casesOn_ite, ite_self, hbr, SJet56.getE, SHess6.get,
      SBoxA.get]
  | neg _ _ =>
    refine ⟨rfl, ?_, ?_⟩
    · intro i hi; cases pin5 <;> fin_cases i <;> simp_all [j4ToSJet, j4MulK, j4MulKBody,
      sMulJetK56K, mulKGK, fj_bool_casesOn_ite, ite_self, hbr, SJet56.getG, SVec6.get, SBoxA.get]
    · intro i j hi hj; cases pin5 <;> fin_cases i <;> fin_cases j <;> simp_all [j4ToSJet, j4MulK,
      j4MulKBody, sMulJetK56K, mulKHK, fj_bool_casesOn_ite, ite_self, hbr, SJet56.getE, SHess6.get,
      SBoxA.get]
  | mix _ _ =>
    refine ⟨rfl, ?_, ?_⟩
    · intro i hi; cases pin5 <;> fin_cases i <;> simp_all [j4ToSJet, j4MulK, j4MulKBody,
      sMulJetK56K, mulKGK, fj_bool_casesOn_ite, ite_self, hbr, SJet56.getG, SVec6.get, SBoxA.get]
    · intro i j hi hj; cases pin5 <;> fin_cases i <;> fin_cases j <;> simp_all [j4ToSJet, j4MulK,
      j4MulKBody, sMulJetK56K, mulKHK, fj_bool_casesOn_ite, ite_self, hbr, SJet56.getE, SHess6.get,
      SBoxA.get]

private theorem j4_eqOn_mul_t (box : SBox56)
    (hinact : box.a.a3 = false ∧ box.a.a4 = false)
    (haw : ∀ i : Fin 6, box.a.get i = false → box.w.get i = 0) (x y : J4) :
    SJetEqOn box.a (j4ToSJet true box.a (j4Mul box.w.w0 box.w.w1 box.w.w2 box.w.w5 x y))
      (sMulJetS56K box (j4ToSJet true box.a x) (j4ToSJet true box.a y)) := by
  obtain ⟨hvA, _, hA0, hA1, hA2, hA3⟩ := j4_sVBPB_toSJet true box hinact haw x
  obtain ⟨hvB, _, hB0, hB1, hB2, hB3⟩ := j4_sVBPB_toSJet true box hinact haw y
  simp only [Bool.false_eq_true, ↓reduceIte] at hA3 hB3
  refine ⟨rfl, ?_, ?_⟩
  · intro i hi; fin_cases i <;> simp_all [j4ToSJet, j4Mul, sMulJetS56K, sMulG56K, SJet56.getG,
    SVec6.get, SBoxA.get]
  · intro i j hi hj
    let ex := match j4ToSJet true box.a x with | .full _ _ e => e | _ => sHessZero
    let ey := match j4ToSJet true box.a y with | .full _ _ e => e | _ => sHessZero
    have hmul_eq : sMulJetS56K box (j4ToSJet true box.a x) (j4ToSJet true box.a y) =
        .full (siMul56K x.v y.v) (sMulG56K x.v y.v (j4G true box.a x) (j4G true box.a y))
          (sMulFullHK box.a (sVBPB56K box (j4ToSJet true box.a x)).1 (sVBPB56K box (j4ToSJet true
            box.a y)).1
            (sVBPB56K box (j4ToSJet true box.a x)).2 (sVBPB56K box (j4ToSJet true box.a y)).2 ex ey)
              := by
      cases h1 : j4ToSJet true box.a x with
      | const _ => simp [j4ToSJet] at h1
      | lin _ _ => simp [j4ToSJet] at h1
      | full _ _ e1 =>
        cases h2 : j4ToSJet true box.a y with
        | const _ => simp [j4ToSJet] at h2
        | lin _ _ => simp [j4ToSJet] at h2
        | full _ _ e2 =>
          dsimp only [ex, ey, j4ToSJet] at h1 h2 ⊢
          cases h1; cases h2
          simp only [j4ToSJet] at hvA hvB ⊢
          rfl
    have hAp0 : box.a.a0 = true → (sVBPB56K box (j4ToSJet true box.a x)).2.p0 = (j4VBPB box.w.w0
      box.w.w1 box.w.w2 box.w.w5 x).p0 := fun h => (hA0 h).1
    have hBp0 : box.a.a0 = true → (sVBPB56K box (j4ToSJet true box.a y)).2.p0 = (j4VBPB box.w.w0
      box.w.w1 box.w.w2 box.w.w5 y).p0 := fun h => (hB0 h).1
    have hAp1 : box.a.a1 = true → (sVBPB56K box (j4ToSJet true box.a x)).2.p1 = (j4VBPB box.w.w0
      box.w.w1 box.w.w2 box.w.w5 x).p1 := fun h => (hA1 h).1
    have hBp1 : box.a.a1 = true → (sVBPB56K box (j4ToSJet true box.a y)).2.p1 = (j4VBPB box.w.w0
      box.w.w1 box.w.w2 box.w.w5 y).p1 := fun h => (hB1 h).1
    have hAp2 : box.a.a2 = true → (sVBPB56K box (j4ToSJet true box.a x)).2.p2 = (j4VBPB box.w.w0
      box.w.w1 box.w.w2 box.w.w5 x).p2 := fun h => (hA2 h).1
    have hBp2 : box.a.a2 = true → (sVBPB56K box (j4ToSJet true box.a y)).2.p2 = (j4VBPB box.w.w0
      box.w.w1 box.w.w2 box.w.w5 y).p2 := fun h => (hB2 h).1
    have hAp5 : box.a.a5 = true → (sVBPB56K box (j4ToSJet true box.a x)).2.p5 = (j4VBPB box.w.w0
      box.w.w1 box.w.w2 box.w.w5 x).p3 := fun h => (hA3 h).1
    have hBp5 : box.a.a5 = true → (sVBPB56K box (j4ToSJet true box.a y)).2.p5 = (j4VBPB box.w.w0
      box.w.w1 box.w.w2 box.w.w5 y).p3 := fun h => (hB3 h).1
    rw [hmul_eq, hvA, hvB]
    generalize (sVBPB56K box (j4ToSJet true box.a x)).2 = PA at hAp0 hAp1 hAp2 hAp5 ⊢
    generalize (sVBPB56K box (j4ToSJet true box.a y)).2 = PB at hBp0 hBp1 hBp2 hBp5 ⊢
    fin_cases i <;> fin_cases j <;> (
      simp only [SBoxA.get, hinact.1, hinact.2] at hi hj
      first
      | exact Bool.noConfusion hi
      | exact Bool.noConfusion hj
      | (dsimp only [ex, ey]
         simp only [sMulFullHK, SJet56.getE, SHess6.get, Option.getD_some, hinact.1, hinact.2, hi,
           hj, id_eq,
           Bool.true_and, Bool.and_true, fj_bool_casesOn_ite, fj_option_casesOn_match, ↓reduceIte,
             Bool.false_eq_true,
           hAp0, hBp0, hAp1, hBp1, hAp2, hBp2, hAp5, hBp5, forall_true_left]
         dsimp only [j4ToSJet, j4Mul, SJet56.getE, SHess6.get]
         simp only [Option.getD_some, hi, hj, id_eq,
           Bool.true_and, Bool.and_true, fj_bool_casesOn_ite, fj_option_casesOn_match, ↓reduceIte,
             Bool.false_eq_true]))

private theorem j4_eqOn_mul (pin5 : Bool) (box : SBox56)
    (hinact : if pin5 then box.a.a3 = false ∧ box.a.a4 = false else box.a.a4 = false ∧ box.a.a5 =
      false)
    (haw : ∀ i : Fin 6, box.a.get i = false → box.w.get i = 0) (x y : J4) :
    let w3 := Bool.casesOn pin5 box.w.w3 box.w.w5
    SJetEqOn box.a (j4ToSJet pin5 box.a (j4Mul box.w.w0 box.w.w1 box.w.w2 w3 x y))
      (sMulJetS56K box (j4ToSJet pin5 box.a x) (j4ToSJet pin5 box.a y)) := by
  cases pin5 with
  | true => exact j4_eqOn_mul_t box hinact haw x y
  | false =>
    obtain ⟨hvA, _, hA0, hA1, hA2, hA3⟩ := j4_sVBPB_toSJet false box hinact haw x
    obtain ⟨hvB, _, hB0, hB1, hB2, hB3⟩ := j4_sVBPB_toSJet false box hinact haw y
    simp only [Bool.false_eq_true, ↓reduceIte] at hinact hA3 hB3
    refine ⟨rfl, ?_, ?_⟩
    · intro i hi; fin_cases i <;> simp_all [j4ToSJet, j4Mul, sMulJetS56K, sMulG56K, SJet56.getG,
      SVec6.get, SBoxA.get]
    · intro i j hi hj
      let ex := match j4ToSJet false box.a x with | .full _ _ e => e | _ => sHessZero
      let ey := match j4ToSJet false box.a y with | .full _ _ e => e | _ => sHessZero
      have hmul_eq : sMulJetS56K box (j4ToSJet false box.a x) (j4ToSJet false box.a y) =
          .full (siMul56K x.v y.v) (sMulG56K x.v y.v (j4G false box.a x) (j4G false box.a y))
            (sMulFullHK box.a (sVBPB56K box (j4ToSJet false box.a x)).1 (sVBPB56K box (j4ToSJet
              false box.a y)).1
              (sVBPB56K box (j4ToSJet false box.a x)).2 (sVBPB56K box (j4ToSJet false box.a y)).2 ex
                ey) := by
        cases h1 : j4ToSJet false box.a x with
        | const _ => simp [j4ToSJet] at h1
        | lin _ _ => simp [j4ToSJet] at h1
        | full _ _ e1 =>
          cases h2 : j4ToSJet false box.a y with
          | const _ => simp [j4ToSJet] at h2
          | lin _ _ => simp [j4ToSJet] at h2
          | full _ _ e2 =>
            dsimp only [ex, ey, j4ToSJet] at h1 h2 ⊢
            cases h1; cases h2
            simp only [j4ToSJet] at hvA hvB ⊢
            rfl
      have hAp0 : box.a.a0 = true → (sVBPB56K box (j4ToSJet false box.a x)).2.p0 = (j4VBPB box.w.w0
        box.w.w1 box.w.w2 box.w.w3 x).p0 := fun h => (hA0 h).1
      have hBp0 : box.a.a0 = true → (sVBPB56K box (j4ToSJet false box.a y)).2.p0 = (j4VBPB box.w.w0
        box.w.w1 box.w.w2 box.w.w3 y).p0 := fun h => (hB0 h).1
      have hAp1 : box.a.a1 = true → (sVBPB56K box (j4ToSJet false box.a x)).2.p1 = (j4VBPB box.w.w0
        box.w.w1 box.w.w2 box.w.w3 x).p1 := fun h => (hA1 h).1
      have hBp1 : box.a.a1 = true → (sVBPB56K box (j4ToSJet false box.a y)).2.p1 = (j4VBPB box.w.w0
        box.w.w1 box.w.w2 box.w.w3 y).p1 := fun h => (hB1 h).1
      have hAp2 : box.a.a2 = true → (sVBPB56K box (j4ToSJet false box.a x)).2.p2 = (j4VBPB box.w.w0
        box.w.w1 box.w.w2 box.w.w3 x).p2 := fun h => (hA2 h).1
      have hBp2 : box.a.a2 = true → (sVBPB56K box (j4ToSJet false box.a y)).2.p2 = (j4VBPB box.w.w0
        box.w.w1 box.w.w2 box.w.w3 y).p2 := fun h => (hB2 h).1
      have hAp3 : box.a.a3 = true → (sVBPB56K box (j4ToSJet false box.a x)).2.p3 = (j4VBPB box.w.w0
        box.w.w1 box.w.w2 box.w.w3 x).p3 := fun h => (hA3 h).1
      have hBp3 : box.a.a3 = true → (sVBPB56K box (j4ToSJet false box.a y)).2.p3 = (j4VBPB box.w.w0
        box.w.w1 box.w.w2 box.w.w3 y).p3 := fun h => (hB3 h).1
      rw [hmul_eq, hvA, hvB]
      fin_cases i <;> fin_cases j <;> (
        simp only [SBoxA.get, hinact.1, hinact.2] at hi hj
        first
        | exact Bool.noConfusion hi
        | exact Bool.noConfusion hj
        | (dsimp only [ex, ey]
           simp only [sMulFullHK, hinact.1, hinact.2, SJet56.getE, SHess6.get, Option.getD_some, hi,
             hj, id_eq,
             Bool.true_and, Bool.and_true, fj_bool_casesOn_ite, fj_option_casesOn_match, ↓reduceIte,
               Bool.false_eq_true,
             hAp0, hBp0, hAp1, hBp1, hAp2, hBp2, hAp3, hBp3, forall_true_left]
           simp only [j4ToSJet, j4Mul, SJet56.getE, SHess6.get, Option.getD_some, hi, hj, id_eq,
             Bool.true_and, Bool.and_true, fj_bool_casesOn_ite, fj_option_casesOn_match, ↓reduceIte,
               Bool.false_eq_true]))

private theorem j4_eqOn_unary_of_pb (pin5 : Bool) (box : SBox56)
    (hinact : if pin5 then box.a.a3 = false ∧ box.a.a4 = false else box.a.a4 = false ∧ box.a.a5 =
      false)
    (x : J4) (PA : SVec6)
    (h0 : box.a.a0 = true → PA.p0 = (j4VBPB box.w.w0 box.w.w1 box.w.w2 (Bool.casesOn pin5 box.w.w3
      box.w.w5) x).p0)
    (h1 : box.a.a1 = true → PA.p1 = (j4VBPB box.w.w0 box.w.w1 box.w.w2 (Bool.casesOn pin5 box.w.w3
      box.w.w5) x).p1)
    (h2 : box.a.a2 = true → PA.p2 = (j4VBPB box.w.w0 box.w.w1 box.w.w2 (Bool.casesOn pin5 box.w.w3
      box.w.w5) x).p2)
    (h3 : (if pin5 then box.a.a5 else box.a.a3) = true →
      (if pin5 then PA.p5 else PA.p3) = (j4VBPB box.w.w0 box.w.w1 box.w.w2 (Bool.casesOn pin5
        box.w.w3 box.w.w5) x).p3)
    (uV uFv uFb uSb : SI) :
    let w3 := Bool.casesOn pin5 box.w.w3 box.w.w5
    let pb := j4VBPB box.w.w0 box.w.w1 box.w.w2 w3 x
    SJetEqOn box.a (j4ToSJet pin5 box.a (j4Unary x pb uV uFv uFb uSb))
      (sUnaryJetWithPB56K box.a (j4ToSJet pin5 box.a x) PA uV uFv uFb uSb) := by
  cases pin5 <;> simp only [Bool.false_eq_true, ↓reduceIte] at hinact h3
  · refine ⟨rfl, ?_, ?_⟩
    · intro i hi; fin_cases i <;> simp_all [j4ToSJet, j4Unary, sUnaryJetWithPB56K, mulKGK,
      SJet56.getG, SVec6.get, SBoxA.get]
    · intro i j hi hj
      fin_cases i <;> fin_cases j <;>
        first
        | (simp only [SBoxA.get, hinact.1, hinact.2, Bool.false_eq_true] at hi hj; done)
        | (simp only [SBoxA.get, hinact.1, hinact.2] at hi hj
           simp only [sUnaryJetWithPB56K, sUnaryFullHK, mulKGK, SJet56.getE, SHess6.get,
             Option.getD_some, hi, hj,
             Bool.true_and, Bool.and_true, fj_bool_casesOn_ite, fj_option_casesOn_match, ↓reduceIte,
               Bool.false_eq_true,
             h0, h1, h2, h3, forall_true_left]
           simp only [j4ToSJet, j4Unary, SJet56.getE, SHess6.get, Option.getD_some, hi, hj,
             Bool.true_and, Bool.and_true, fj_bool_casesOn_ite, fj_option_casesOn_match, ↓reduceIte,
               Bool.false_eq_true])
  · refine ⟨rfl, ?_, ?_⟩
    · intro i hi; fin_cases i <;> simp_all [j4ToSJet, j4Unary, sUnaryJetWithPB56K, mulKGK,
      SJet56.getG, SVec6.get, SBoxA.get]
    · intro i j hi hj
      fin_cases i <;> fin_cases j <;>
        first
        | (simp only [SBoxA.get, hinact.1, hinact.2, Bool.false_eq_true] at hi hj; done)
        | (simp only [SBoxA.get, hinact.1, hinact.2] at hi hj
           simp only [sUnaryJetWithPB56K, sUnaryFullHK, mulKGK, SJet56.getE, SHess6.get,
             Option.getD_some, hi, hj,
             Bool.true_and, Bool.and_true, fj_bool_casesOn_ite, fj_option_casesOn_match, ↓reduceIte,
               Bool.false_eq_true,
             h0, h1, h2, h3, forall_true_left]
           simp only [j4ToSJet, j4Unary, SJet56.getE, SHess6.get, Option.getD_some, hi, hj,
             Bool.true_and, Bool.and_true, fj_bool_casesOn_ite, fj_option_casesOn_match, ↓reduceIte,
               Bool.false_eq_true])

private theorem j4_eqOn_invPos (pin5 : Bool) (box : SBox56)
    (hinact : if pin5 then box.a.a3 = false ∧ box.a.a4 = false else box.a.a4 = false ∧ box.a.a5 =
      false)
    (haw : ∀ i : Fin 6, box.a.get i = false → box.w.get i = 0)
    {x r : J4} (h : j4InvPos box.w.w0 box.w.w1 box.w.w2 (Bool.casesOn pin5 box.w.w3 box.w.w5) x =
      some r) :
    ∃ R, sInvJet56K true box (j4ToSJet pin5 box.a x) = some R ∧ SJetEqOn box.a (j4ToSJet pin5 box.a
      r) R := by
  obtain ⟨hv, _, h0, h1, h2, h3⟩ := j4_sVBPB_toSJet pin5 box hinact haw x
  unfold j4InvPos at h
  cases hi1 : siInvPos56K x.v <;> simp [hi1] at h; rename_i invV
  cases hi2 : siInvPos56K (j4VBPB box.w.w0 box.w.w1 box.w.w2 (Bool.casesOn pin5 box.w.w3 box.w.w5)
    x).vb <;> simp [hi2] at h; rename_i invB; subst h
  have hs : sInvJet56K true box (j4ToSJet pin5 box.a x) =
      some (sUnaryJetWithPB56K box.a (j4ToSJet pin5 box.a x) (sVBPB56K box (j4ToSJet pin5 box.a
        x)).2
        invV (siNegK (siMul56K invV invV))
        (siNegK (siMul56K invB invB)) (siDblK (siMul56K (siMul56K invB invB) invB))) := by
    have hdef : sInvJet56K true box (j4ToSJet pin5 box.a x) =
        Option.casesOn (siInvPos56K x.v) none fun invV' =>
          Option.casesOn (siInvPos56K (sVBPB56K box (j4ToSJet pin5 box.a x)).1) none fun invB' =>
            let invB2 := siMul56K invB' invB'
            some (sUnaryJetWithPB56K box.a (j4ToSJet pin5 box.a x) (sVBPB56K box (j4ToSJet pin5
              box.a x)).2
              invV' (siNegK (siMul56K invV' invV')) (siNegK invB2) (siDblK (siMul56K invB2 invB')))
                := by
      cases pin5 <;> rfl
    rw [hdef, hi1, hv, hi2]
  exact ⟨_, hs, j4_eqOn_unary_of_pb pin5 box hinact x _ (fun h => (h0 h).1) (fun h => (h1 h).1) (fun
    h => (h2 h).1) (fun h => (h3 h).1)
    invV (siNegK (siMul56K invV invV))
    (siNegK (siMul56K invB invB)) (siDblK (siMul56K (siMul56K invB invB) invB))⟩

private theorem j4_eqOn_sqrt (pin5 : Bool) (box : SBox56)
    (hinact : if pin5 then box.a.a3 = false ∧ box.a.a4 = false else box.a.a4 = false ∧ box.a.a5 =
      false)
    (haw : ∀ i : Fin 6, box.a.get i = false → box.w.get i = 0)
    {p0 p1 p2 p3 : QR} {x r : J4}
    (h : j4Sqrt box.w.w0 box.w.w1 box.w.w2 (Bool.casesOn pin5 box.w.w3 box.w.w5) p0 p1 p2 p3 x =
      some r) :
    ∃ R, sSqrtJet56K box p0 p1 p2 p3 (j4ToSJet pin5 box.a x) = some R ∧ SJetEqOn box.a (j4ToSJet
      pin5 box.a r) R := by
  obtain ⟨hv, _, h0, h1, h2, h3⟩ := j4_sVBPB_toSJet pin5 box hinact haw x
  unfold j4Sqrt at h
  cases h1' : siSqrtBr56K x.v p0 p1 <;> simp [h1'] at h; rename_i uV
  cases h2' : siSqrtBr56K (j4VBPB box.w.w0 box.w.w1 box.w.w2 (Bool.casesOn pin5 box.w.w3 box.w.w5)
    x).vb p2 p3 <;> simp [h2'] at h; rename_i uB
  cases h3' : siInvPos56K (siDblK uV) <;> simp [h3'] at h; rename_i uFv
  cases h4' : siInvPos56K (siDblK uB) <;> simp [h4'] at h; rename_i uFb
  cases h5' : siInvPos56K (siDblK (j4VBPB box.w.w0 box.w.w1 box.w.w2 (Bool.casesOn pin5 box.w.w3
    box.w.w5) x).vb) <;> simp [h5'] at h; rename_i inv2VB; subst h
  have hs : sSqrtJet56K box p0 p1 p2 p3 (j4ToSJet pin5 box.a x) =
      some (sUnaryJetWithPB56K box.a (j4ToSJet pin5 box.a x) (sVBPB56K box (j4ToSJet pin5 box.a
        x)).2
        uV uFv uFb (siNegK (siMul56K uFb inv2VB))) := by
    have hdef : sSqrtJet56K box p0 p1 p2 p3 (j4ToSJet pin5 box.a x) =
        Option.casesOn (siSqrtBr56K x.v p0 p1) none fun uV' =>
          Option.casesOn (siSqrtBr56K (sVBPB56K box (j4ToSJet pin5 box.a x)).1 p2 p3) none fun uB'
            =>
            Option.casesOn (siInvPos56K (siDblK uV')) none fun uFv' =>
              Option.casesOn (siInvPos56K (siDblK uB')) none fun uFb' =>
                Option.casesOn (siInvPos56K (siDblK (sVBPB56K box (j4ToSJet pin5 box.a x)).1)) none
                  fun inv2VB' =>
                  some (sUnaryJetWithPB56K box.a (j4ToSJet pin5 box.a x) (sVBPB56K box (j4ToSJet
                    pin5 box.a x)).2
                    uV' uFv' uFb' (siNegK (siMul56K uFb' inv2VB'))) := by
      cases pin5 <;> rfl
    rw [hdef, h1']; dsimp only; rw [hv, h2']; dsimp only; rw [h3']; dsimp only; rw [h4']; dsimp
      only; rw [h5']
  exact ⟨_, hs, j4_eqOn_unary_of_pb pin5 box hinact x _ (fun h => (h0 h).1) (fun h => (h1 h).1) (fun
    h => (h2 h).1) (fun h => (h3 h).1)
    uV uFv uFb (siNegK (siMul56K uFb inv2VB))⟩

private theorem j4_eqOn_atan (pin5 : Bool) (box : SBox56)
    (hinact : if pin5 then box.a.a3 = false ∧ box.a.a4 = false else box.a.a4 = false ∧ box.a.a5 =
      false)
    (haw : ∀ i : Fin 6, box.a.get i = false → box.w.get i = 0) (x : J4) :
    ∃ R, sAtanJet56K box (j4ToSJet pin5 box.a x) = some R ∧
      SJetEqOn box.a (j4ToSJet pin5 box.a (j4Atan box.w.w0 box.w.w1 box.w.w2 (Bool.casesOn pin5
        box.w.w3 box.w.w5) x)) R := by
  obtain ⟨hv, _, h0, h1, h2, h3⟩ := j4_sVBPB_toSJet pin5 box hinact haw x
  cases pin5 <;> simp only [Bool.false_eq_true, ↓reduceIte] at hinact h3 ⊢
  · refine ⟨sUnaryJetWithPB56K box.a (j4ToSJet false box.a x) (sVBPB56K box (j4ToSJet false box.a
    x)).2
      (siAtanValue56K x.v) (siAtanFirst56K x.v)
      (siAtanFirst56K (sVBPB56K box (j4ToSJet false box.a x)).1)
      (siCapTight56K (sVBPB56K box (j4ToSJet false box.a x)).1), rfl, ?_⟩
    rw [hv]
    exact j4_eqOn_unary_of_pb false box hinact x (sVBPB56K box (j4ToSJet false box.a x)).2
      (fun h => (h0 h).1) (fun h => (h1 h).1) (fun h => (h2 h).1) (fun h => (h3 h).1) _ _ _ _
  · refine ⟨sUnaryJetWithPB56K box.a (j4ToSJet true box.a x) (sVBPB56K box (j4ToSJet true box.a
    x)).2
      (siAtanValue56K x.v) (siAtanFirst56K x.v)
      (siAtanFirst56K (sVBPB56K box (j4ToSJet true box.a x)).1)
      (siCapTight56K (sVBPB56K box (j4ToSJet true box.a x)).1), rfl, ?_⟩
    rw [hv]
    exact j4_eqOn_unary_of_pb true box hinact x (sVBPB56K box (j4ToSJet true box.a x)).2
      (fun h => (h0 h).1) (fun h => (h1 h).1) (fun h => (h2 h).1) (fun h => (h3 h).1) _ _ _ _

private theorem j4_eqOn_mulAff0 (pin5 : Bool) (box : SBox56)
    (hinact : if pin5 then box.a.a3 = false ∧ box.a.a4 = false else box.a.a4 = false ∧ box.a.a5 =
      false)
    (haw : ∀ i : Fin 6, box.a.get i = false → box.w.get i = 0) (av s : SI) (x : J4) :
    SJetEqOn box.a (j4ToSJet pin5 box.a (j4MulAff0 box.w.w0 box.w.w1 box.w.w2 (Bool.casesOn pin5
      box.w.w3 box.w.w5) av s x))
      (tetraMulAff0K box av s (j4ToSJet pin5 box.a x)) := by
  obtain ⟨_, _, h0, h1, h2, h3⟩ := j4_sVBPB_toSJet pin5 box hinact haw x
  cases pin5 <;> simp only [Bool.false_eq_true, ↓reduceIte] at hinact h3
  · have hp0 : box.a.a0 = true → (sPB56K box (j4ToSJet false box.a x)).p0 = (j4PB box.w.w0 box.w.w1
    box.w.w2 box.w.w3 x).p0 := fun h => (h0 h).2
    have hp1 : box.a.a1 = true → (sPB56K box (j4ToSJet false box.a x)).p1 = (j4PB box.w.w0 box.w.w1
      box.w.w2 box.w.w3 x).p1 := fun h => (h1 h).2
    have hp2 : box.a.a2 = true → (sPB56K box (j4ToSJet false box.a x)).p2 = (j4PB box.w.w0 box.w.w1
      box.w.w2 box.w.w3 x).p2 := fun h => (h2 h).2
    have hp3 : box.a.a3 = true → (sPB56K box (j4ToSJet false box.a x)).p3 = (j4PB box.w.w0 box.w.w1
      box.w.w2 box.w.w3 x).p3 := fun h => (h3 h).2
    dsimp only [j4ToSJet] at hp0 hp1 hp2 hp3
    simp only [fj_bool_casesOn_ite] at hp0 hp1 hp2 hp3
    refine ⟨rfl, ?_, ?_⟩
    · intro i hi; fin_cases i <;> simp_all [j4ToSJet, j4MulAff0, tetraMulAff0K, SJet56.getG,
      SVec6.get, SBoxA.get]
    · intro i j hi hj
      fin_cases i <;> fin_cases j <;>
        first
        | (simp only [SBoxA.get, hinact.1, hinact.2, Bool.false_eq_true] at hi hj; done)
        | (simp only [SBoxA.get, hinact.1, hinact.2] at hi hj
           dsimp only [tetraMulAff0K, j4ToSJet]
           simp only [fj_bool_casesOn_ite]
           simp only [hi, hj, Bool.true_and, Bool.and_true, ↓reduceIte, forall_true_left] at hp0 hp1
             hp2 hp3 ⊢
           try simp only [hp0]
           try simp only [hp1]
           try simp only [hp2]
           try simp only [hp3]
           simp only [j4MulAff0, j4ToSJet, SJet56.getE, SHess6.get, Option.getD_some, hi, hj, id_eq,
             Bool.true_and, Bool.and_true, fj_bool_casesOn_ite, fj_option_casesOn_match, ↓reduceIte,
               Bool.false_eq_true])
  · have hp0 : box.a.a0 = true → (sPB56K box (j4ToSJet true box.a x)).p0 = (j4PB box.w.w0 box.w.w1
    box.w.w2 box.w.w5 x).p0 := fun h => (h0 h).2
    have hp1 : box.a.a1 = true → (sPB56K box (j4ToSJet true box.a x)).p1 = (j4PB box.w.w0 box.w.w1
      box.w.w2 box.w.w5 x).p1 := fun h => (h1 h).2
    have hp2 : box.a.a2 = true → (sPB56K box (j4ToSJet true box.a x)).p2 = (j4PB box.w.w0 box.w.w1
      box.w.w2 box.w.w5 x).p2 := fun h => (h2 h).2
    have hp5 : box.a.a5 = true → (sPB56K box (j4ToSJet true box.a x)).p5 = (j4PB box.w.w0 box.w.w1
      box.w.w2 box.w.w5 x).p3 := fun h => (h3 h).2
    dsimp only [j4ToSJet] at hp0 hp1 hp2 hp5
    simp only [fj_bool_casesOn_ite] at hp0 hp1 hp2 hp5
    refine ⟨rfl, ?_, ?_⟩
    · intro i hi; fin_cases i <;> simp_all [j4ToSJet, j4MulAff0, tetraMulAff0K, SJet56.getG,
      SVec6.get, SBoxA.get]
    · intro i j hi hj
      fin_cases i <;> fin_cases j <;>
        first
        | (simp only [SBoxA.get, hinact.1, hinact.2, Bool.false_eq_true] at hi hj; done)
        | (simp only [SBoxA.get, hinact.1, hinact.2] at hi hj
           dsimp only [tetraMulAff0K, j4ToSJet]
           simp only [fj_bool_casesOn_ite]
           simp only [hi, hj, Bool.true_and, Bool.and_true, ↓reduceIte, forall_true_left] at hp0 hp1
             hp2 hp5 ⊢
           try simp only [hp0]
           try simp only [hp1]
           try simp only [hp2]
           try simp only [hp5]
           simp only [j4MulAff0, j4ToSJet, SJet56.getE, SHess6.get, Option.getD_some, hi, hj, id_eq,
             Bool.true_and, Bool.and_true, fj_bool_casesOn_ite, fj_option_casesOn_match, ↓reduceIte,
               Bool.false_eq_true])

private theorem j4_eqOn_mulAff1 (pin5 : Bool) (box : SBox56)
    (hinact : if pin5 then box.a.a3 = false ∧ box.a.a4 = false else box.a.a4 = false ∧ box.a.a5 =
      false)
    (haw : ∀ i : Fin 6, box.a.get i = false → box.w.get i = 0) (av s : SI) (x : J4) :
    SJetEqOn box.a (j4ToSJet pin5 box.a (j4MulAff1 box.w.w0 box.w.w1 box.w.w2 (Bool.casesOn pin5
      box.w.w3 box.w.w5) av s x))
      (tetraMulAff1K box av s (j4ToSJet pin5 box.a x)) := by
  obtain ⟨_, _, h0, h1, h2, h3⟩ := j4_sVBPB_toSJet pin5 box hinact haw x
  cases pin5 <;> simp only [Bool.false_eq_true, ↓reduceIte] at hinact h3
  · have hp0 : box.a.a0 = true → (sPB56K box (j4ToSJet false box.a x)).p0 = (j4PB box.w.w0 box.w.w1
    box.w.w2 box.w.w3 x).p0 := fun h => (h0 h).2
    have hp1 : box.a.a1 = true → (sPB56K box (j4ToSJet false box.a x)).p1 = (j4PB box.w.w0 box.w.w1
      box.w.w2 box.w.w3 x).p1 := fun h => (h1 h).2
    have hp2 : box.a.a2 = true → (sPB56K box (j4ToSJet false box.a x)).p2 = (j4PB box.w.w0 box.w.w1
      box.w.w2 box.w.w3 x).p2 := fun h => (h2 h).2
    have hp3 : box.a.a3 = true → (sPB56K box (j4ToSJet false box.a x)).p3 = (j4PB box.w.w0 box.w.w1
      box.w.w2 box.w.w3 x).p3 := fun h => (h3 h).2
    dsimp only [j4ToSJet] at hp0 hp1 hp2 hp3
    simp only [fj_bool_casesOn_ite] at hp0 hp1 hp2 hp3
    refine ⟨rfl, ?_, ?_⟩
    · intro i hi; fin_cases i <;> simp_all [j4ToSJet, j4MulAff1, tetraMulAff1K, SJet56.getG,
      SVec6.get, SBoxA.get]
    · intro i j hi hj
      fin_cases i <;> fin_cases j <;>
        first
        | (simp only [SBoxA.get, hinact.1, hinact.2, Bool.false_eq_true] at hi hj; done)
        | (simp only [SBoxA.get, hinact.1, hinact.2] at hi hj
           dsimp only [tetraMulAff1K, j4ToSJet]
           simp only [fj_bool_casesOn_ite]
           simp only [hi, hj, Bool.true_and, Bool.and_true, ↓reduceIte, forall_true_left] at hp0 hp1
             hp2 hp3 ⊢
           try simp only [hp0]
           try simp only [hp1]
           try simp only [hp2]
           try simp only [hp3]
           simp only [j4MulAff1, j4ToSJet, SJet56.getE, SHess6.get, Option.getD_some, hi, hj, id_eq,
             Bool.true_and, Bool.and_true, fj_bool_casesOn_ite, fj_option_casesOn_match, ↓reduceIte,
               Bool.false_eq_true])
  · have hp0 : box.a.a0 = true → (sPB56K box (j4ToSJet true box.a x)).p0 = (j4PB box.w.w0 box.w.w1
    box.w.w2 box.w.w5 x).p0 := fun h => (h0 h).2
    have hp1 : box.a.a1 = true → (sPB56K box (j4ToSJet true box.a x)).p1 = (j4PB box.w.w0 box.w.w1
      box.w.w2 box.w.w5 x).p1 := fun h => (h1 h).2
    have hp2 : box.a.a2 = true → (sPB56K box (j4ToSJet true box.a x)).p2 = (j4PB box.w.w0 box.w.w1
      box.w.w2 box.w.w5 x).p2 := fun h => (h2 h).2
    have hp5 : box.a.a5 = true → (sPB56K box (j4ToSJet true box.a x)).p5 = (j4PB box.w.w0 box.w.w1
      box.w.w2 box.w.w5 x).p3 := fun h => (h3 h).2
    dsimp only [j4ToSJet] at hp0 hp1 hp2 hp5
    simp only [fj_bool_casesOn_ite] at hp0 hp1 hp2 hp5
    refine ⟨rfl, ?_, ?_⟩
    · intro i hi; fin_cases i <;> simp_all [j4ToSJet, j4MulAff1, tetraMulAff1K, SJet56.getG,
      SVec6.get, SBoxA.get]
    · intro i j hi hj
      fin_cases i <;> fin_cases j <;>
        first
        | (simp only [SBoxA.get, hinact.1, hinact.2, Bool.false_eq_true] at hi hj; done)
        | (simp only [SBoxA.get, hinact.1, hinact.2] at hi hj
           dsimp only [tetraMulAff1K, j4ToSJet]
           simp only [fj_bool_casesOn_ite]
           simp only [hi, hj, Bool.true_and, Bool.and_true, ↓reduceIte, forall_true_left] at hp0 hp1
             hp2 hp5 ⊢
           try simp only [hp0]
           try simp only [hp1]
           try simp only [hp2]
           try simp only [hp5]
           simp only [j4MulAff1, j4ToSJet, SJet56.getE, SHess6.get, Option.getD_some, hi, hj, id_eq,
             Bool.true_and, Bool.and_true, fj_bool_casesOn_ite, fj_option_casesOn_match, ↓reduceIte,
               Bool.false_eq_true])

private theorem j4_eqOn_mulAff2 (pin5 : Bool) (box : SBox56)
    (hinact : if pin5 then box.a.a3 = false ∧ box.a.a4 = false else box.a.a4 = false ∧ box.a.a5 =
      false)
    (haw : ∀ i : Fin 6, box.a.get i = false → box.w.get i = 0) (av s : SI) (x : J4) :
    SJetEqOn box.a (j4ToSJet pin5 box.a (j4MulAff2 box.w.w0 box.w.w1 box.w.w2 (Bool.casesOn pin5
      box.w.w3 box.w.w5) av s x))
      (tetraMulAff2K box av s (j4ToSJet pin5 box.a x)) := by
  obtain ⟨_, _, h0, h1, h2, h3⟩ := j4_sVBPB_toSJet pin5 box hinact haw x
  cases pin5 <;> simp only [Bool.false_eq_true, ↓reduceIte] at hinact h3
  · have hp0 : box.a.a0 = true → (sPB56K box (j4ToSJet false box.a x)).p0 = (j4PB box.w.w0 box.w.w1
    box.w.w2 box.w.w3 x).p0 := fun h => (h0 h).2
    have hp1 : box.a.a1 = true → (sPB56K box (j4ToSJet false box.a x)).p1 = (j4PB box.w.w0 box.w.w1
      box.w.w2 box.w.w3 x).p1 := fun h => (h1 h).2
    have hp2 : box.a.a2 = true → (sPB56K box (j4ToSJet false box.a x)).p2 = (j4PB box.w.w0 box.w.w1
      box.w.w2 box.w.w3 x).p2 := fun h => (h2 h).2
    have hp3 : box.a.a3 = true → (sPB56K box (j4ToSJet false box.a x)).p3 = (j4PB box.w.w0 box.w.w1
      box.w.w2 box.w.w3 x).p3 := fun h => (h3 h).2
    dsimp only [j4ToSJet] at hp0 hp1 hp2 hp3
    simp only [fj_bool_casesOn_ite] at hp0 hp1 hp2 hp3
    refine ⟨rfl, ?_, ?_⟩
    · intro i hi; fin_cases i <;> simp_all [j4ToSJet, j4MulAff2, tetraMulAff2K, SJet56.getG,
      SVec6.get, SBoxA.get]
    · intro i j hi hj
      fin_cases i <;> fin_cases j <;>
        first
        | (simp only [SBoxA.get, hinact.1, hinact.2, Bool.false_eq_true] at hi hj; done)
        | (simp only [SBoxA.get, hinact.1, hinact.2] at hi hj
           dsimp only [tetraMulAff2K, j4ToSJet]
           simp only [fj_bool_casesOn_ite]
           simp only [hi, hj, Bool.true_and, Bool.and_true, ↓reduceIte, forall_true_left] at hp0 hp1
             hp2 hp3 ⊢
           try simp only [hp0]
           try simp only [hp1]
           try simp only [hp2]
           try simp only [hp3]
           simp only [j4MulAff2, j4ToSJet, SJet56.getE, SHess6.get, Option.getD_some, hi, hj, id_eq,
             Bool.true_and, Bool.and_true, fj_bool_casesOn_ite, fj_option_casesOn_match, ↓reduceIte,
               Bool.false_eq_true])
  · have hp0 : box.a.a0 = true → (sPB56K box (j4ToSJet true box.a x)).p0 = (j4PB box.w.w0 box.w.w1
    box.w.w2 box.w.w5 x).p0 := fun h => (h0 h).2
    have hp1 : box.a.a1 = true → (sPB56K box (j4ToSJet true box.a x)).p1 = (j4PB box.w.w0 box.w.w1
      box.w.w2 box.w.w5 x).p1 := fun h => (h1 h).2
    have hp2 : box.a.a2 = true → (sPB56K box (j4ToSJet true box.a x)).p2 = (j4PB box.w.w0 box.w.w1
      box.w.w2 box.w.w5 x).p2 := fun h => (h2 h).2
    have hp5 : box.a.a5 = true → (sPB56K box (j4ToSJet true box.a x)).p5 = (j4PB box.w.w0 box.w.w1
      box.w.w2 box.w.w5 x).p3 := fun h => (h3 h).2
    dsimp only [j4ToSJet] at hp0 hp1 hp2 hp5
    simp only [fj_bool_casesOn_ite] at hp0 hp1 hp2 hp5
    refine ⟨rfl, ?_, ?_⟩
    · intro i hi; fin_cases i <;> simp_all [j4ToSJet, j4MulAff2, tetraMulAff2K, SJet56.getG,
      SVec6.get, SBoxA.get]
    · intro i j hi hj
      fin_cases i <;> fin_cases j <;>
        first
        | (simp only [SBoxA.get, hinact.1, hinact.2, Bool.false_eq_true] at hi hj; done)
        | (simp only [SBoxA.get, hinact.1, hinact.2] at hi hj
           dsimp only [tetraMulAff2K, j4ToSJet]
           simp only [fj_bool_casesOn_ite]
           simp only [hi, hj, Bool.true_and, Bool.and_true, ↓reduceIte, forall_true_left] at hp0 hp1
             hp2 hp5 ⊢
           try simp only [hp0]
           try simp only [hp1]
           try simp only [hp2]
           try simp only [hp5]
           simp only [j4MulAff2, j4ToSJet, SJet56.getE, SHess6.get, Option.getD_some, hi, hj, id_eq,
             Bool.true_and, Bool.and_true, fj_bool_casesOn_ite, fj_option_casesOn_match, ↓reduceIte,
               Bool.false_eq_true])

/-! ## Exact Leaf-Checker Equivalence -/

private abbrev j4QuadRes (x : SN) (vLo : Nat) : Bool :=
  SN.casesOn x
    (fun tot => Nat.ble (tot + 1) vLo)
    (fun tot => if Nat.beq tot Nat.zero = true then Nat.ble (Nat.succ Nat.zero) vLo else true)

private theorem j4_quadRes_congr {x y : SN} {vLo : Nat} (h : fjSnZ x = fjSnZ y) :
    j4QuadRes x vLo = j4QuadRes y vLo := by
  cases x with
  | pos a => cases y with
    | pos b =>
      simp only [fjSnZ] at h
      have hab : a = b := by omega
      subst hab; rfl
    | neg b =>
      simp only [fjSnZ] at h
      have hab : a = 0 ∧ b = 0 := by omega
      rcases hab with ⟨rfl, rfl⟩; rfl
  | neg a => cases y with
    | pos b =>
      simp only [fjSnZ] at h
      have hab : a = 0 ∧ b = 0 := by omega
      rcases hab with ⟨rfl, rfl⟩; rfl
    | neg b =>
      simp only [fjSnZ] at h
      have hab : a = b := by omega
      subst hab; rfl

theorem j4SlackOk_eq (pin5 : Bool) (box : SBox56)
    (hinact : if pin5 then box.a.a3 = false ∧ box.a.a4 = false else box.a.a4 = false ∧ box.a.a5 =
      false)
    (haw : ∀ i : Fin 6, box.a.get i = false → box.w.get i = 0) (r : J4) :
    j4SlackOk box.w.w0 box.w.w1 box.w.w2 (Bool.casesOn pin5 box.w.w3 box.w.w5) r =
      sSlackOk56K box (j4ToSJet pin5 box.a r) := by
  obtain ⟨hw0, hw1, hw2, hwrest⟩ := j4_w_parts box pin5 haw hinact
  have hf : ∀ (b : Bool) (w : Nat), (b = false → w = 0) → ∀ y : SI, wAbsK w (if b = true then y else
    .zero) = wAbsK w y :=
    fun b w hw y => by cases h : b <;> simp [hw, h, fj_wAbsK_zero_w]
  have hmb : ∀ (b : Bool) (w k : Nat), (b = false → w = 0) → (if b = true then w * k else 0) = w * k
    :=
    fun b w k hw => by cases h : b <;> simp [hw, h]
  have hmb2 : ∀ (b : Bool) (w k : Nat), (b = false → w = 0) → (if b = true then if b = true then w *
    k else 0 else 0) = w * k :=
    fun b w k hw => by cases h : b <;> simp [hw, h]
  cases pin5 <;> simp only [Bool.false_eq_true, ↓reduceIte] at hinact hwrest ⊢
  · obtain ⟨hw4z, hw5z, hw3f⟩ := hwrest; rcases hinact with ⟨ha4, ha5⟩
    have h3eq : ∀ (a : Bool) (z0 z1 z2 z3 : SI),
        (match (if a = true then some ({ e30 := z0, e31 := z1, e32 := z2, e33 := z3 } : SRow3) else
          none) with
         | none => (0 : Nat)
         | some s => wAbsK box.w.w0 s.e30 + wAbsK box.w.w1 s.e31 + wAbsK box.w.w2 s.e32 + wAbsK
           box.w.w3 s.e33) =
        if a = true then wAbsK box.w.w0 z0 + wAbsK box.w.w1 z1 + wAbsK box.w.w2 z2 + wAbsK box.w.w3
          z3 else 0 := fun a _ _ _ _ => by cases a <;> simp
    have herr : gradSum56K box.w (j4G false box.a r) + (sFullSumsK box.w box.a (j4E false box.a
      r)).herr =
        natCeilShift56K (wAbsK box.w.w0 r.g0 + wAbsK box.w.w1 r.g1 + wAbsK box.w.w2 r.g2 + wAbsK
          box.w.w3 r.g3) +
        natCeilShift57K (box.w.w0 * natCeilShift56K (wAbsK box.w.w0 r.e00 + wAbsK box.w.w1 r.e10 +
          wAbsK box.w.w2 r.e20 + wAbsK box.w.w3 r.e30) +
          box.w.w1 * natCeilShift56K (wAbsK box.w.w0 r.e10 + wAbsK box.w.w1 r.e11 + wAbsK box.w.w2
            r.e21 + wAbsK box.w.w3 r.e31) +
          box.w.w2 * natCeilShift56K (wAbsK box.w.w0 r.e20 + wAbsK box.w.w1 r.e21 + wAbsK box.w.w2
            r.e22 + wAbsK box.w.w3 r.e32) +
          box.w.w3 * natCeilShift56K (wAbsK box.w.w0 r.e30 + wAbsK box.w.w1 r.e31 + wAbsK box.w.w2
            r.e32 + wAbsK box.w.w3 r.e33)) := by
      simp only [gradSum56K, j4G, j4E, sFullSumsK, row3SumK, ha4, ha5, hw4z, hw5z,
        fj_wAbsK_zero_w, fj_natCeilShift56K_zero, fj_bool_casesOn_ite, fj_option_casesOn_match,
        Bool.false_eq_true, ↓reduceIte, h3eq, hf _ _ hw0, hf _ _ hw1, hf _ _ hw2, hf _ _ hw3f,
        hmb2 _ _ _ hw0, hmb2 _ _ _ hw1, hmb2 _ _ _ hw2, hmb2 _ _ _ hw3f,
        hmb _ _ _ hw0, hmb _ _ _ hw1, hmb _ _ _ hw2, hmb _ _ _ hw3f,
        Nat.add_eq, Nat.mul_eq, Nat.add_zero, Nat.zero_add, Nat.zero_mul, Nat.mul_zero,
          Nat.add_assoc]
      cases h0' : box.a.a0 <;> cases h1' : box.a.a1 <;> cases h2' : box.a.a2 <;> cases h3' :
        box.a.a3 <;>
        simp [hw0, hw1, hw2, hw3f, h0', h1', h2', h3', fj_wAbsK_zero_w, Nat.add_assoc]
    have hfs : sFullSumsK box.w box.a (match j4ToSJet false box.a r with | .full _ _ e => e | _ =>
      sHessZero) =
        sFullSumsK box.w box.a (j4E false box.a r) := by
      cases h0' : box.a.a0 <;> cases h1' : box.a.a1 <;> cases h2' : box.a.a2 <;> cases h3' :
        box.a.a3 <;>
        simp only [j4ToSJet, j4E, sFullSumsK, h0', h1', h2', h3', ha4, ha5, hw0, hw1, hw2, hw3f,
          hw4z, hw5z,
          fj_wAbsK_zero_w, fj_natCeilShift56K_zero, fj_bool_casesOn_ite, fj_option_casesOn_match,
          Bool.false_eq_true, Bool.and_true, Bool.and_false, Bool.true_and, Bool.false_and,
            ↓reduceIte,
          Nat.add_eq, Nat.mul_eq, Nat.add_zero, Nat.zero_add, Nat.zero_mul, Nat.mul_zero]
    cases hv : r.v with
    | zero => simp [j4SlackOk, sSlackOk56K, j4ToSJet, SJet56.val, hv]
    | neg _ _ => simp [j4SlackOk, sSlackOk56K, j4ToSJet, SJet56.val, hv]
    | mix _ _ => simp [j4SlackOk, sSlackOk56K, j4ToSJet, SJet56.val, hv]
    | pos lo hi =>
      dsimp only [j4SlackOk, sSlackOk56K, j4ToSJet, SJet56.val]; rw [hv]
      have hfs' := congrArg SFullSums.herr hfs
      change Nat.ble (Nat.add (Nat.add _ _) 1) lo =
        Nat.ble (Nat.add (Nat.add (gradSum56K box.w (j4G false box.a r))
          (sFullSumsK box.w box.a (match j4ToSJet false box.a r with | .full _ _ e => e | _ =>
            sHessZero)).herr) 1) lo
      rw [hfs']
      refine congrArg (fun n => Nat.ble (Nat.add n 1) lo) ?_
      rw [show (gradSum56K box.w (j4G false box.a r)).add (sFullSumsK box.w box.a (j4E false box.a
        r)).herr =
        gradSum56K box.w (j4G false box.a r) + (sFullSumsK box.w box.a (j4E false box.a r)).herr
          from rfl, herr]
      simp only [Nat.add_eq, Nat.mul_eq]
  · obtain ⟨hw3z, hw4z, hw5f⟩ := hwrest; rcases hinact with ⟨ha3, ha4⟩
    have h5eq : ∀ (a : Bool) (z0 z1 z2 z5 : SI),
        (match (if a = true then some ({ e50 := z0, e51 := z1, e52 := z2, e53 := .zero, e54 :=
          .zero, e55 := z5 } : SRow5) else none) with
         | none => (0 : Nat)
         | some s => wAbsK box.w.w0 s.e50 + wAbsK box.w.w1 s.e51 + wAbsK box.w.w2 s.e52 + wAbsK
           box.w.w5 s.e55) =
        if a = true then wAbsK box.w.w0 z0 + wAbsK box.w.w1 z1 + wAbsK box.w.w2 z2 + wAbsK box.w.w5
          z5 else 0 := fun a _ _ _ _ => by cases a <;> simp
    have herr : gradSum56K box.w (j4G true box.a r) + (sFullSumsK box.w box.a (j4E true box.a
      r)).herr =
        natCeilShift56K (wAbsK box.w.w0 r.g0 + wAbsK box.w.w1 r.g1 + wAbsK box.w.w2 r.g2 + wAbsK
          box.w.w5 r.g3) +
        natCeilShift57K (box.w.w0 * natCeilShift56K (wAbsK box.w.w0 r.e00 + wAbsK box.w.w1 r.e10 +
          wAbsK box.w.w2 r.e20 + wAbsK box.w.w5 r.e30) +
          box.w.w1 * natCeilShift56K (wAbsK box.w.w0 r.e10 + wAbsK box.w.w1 r.e11 + wAbsK box.w.w2
            r.e21 + wAbsK box.w.w5 r.e31) +
          box.w.w2 * natCeilShift56K (wAbsK box.w.w0 r.e20 + wAbsK box.w.w1 r.e21 + wAbsK box.w.w2
            r.e22 + wAbsK box.w.w5 r.e32) +
          box.w.w5 * natCeilShift56K (wAbsK box.w.w0 r.e30 + wAbsK box.w.w1 r.e31 + wAbsK box.w.w2
            r.e32 + wAbsK box.w.w5 r.e33)) := by
      simp only [gradSum56K, j4G, j4E, sFullSumsK, row5SumK, ha3, ha4, hw3z, hw4z,
        fj_wAbsK_zero_w, fj_natCeilShift56K_zero, fj_bool_casesOn_ite, fj_option_casesOn_match,
        Bool.false_eq_true, ↓reduceIte, h5eq, hf _ _ hw0, hf _ _ hw1, hf _ _ hw2, hf _ _ hw5f,
        hmb2 _ _ _ hw0, hmb2 _ _ _ hw1, hmb2 _ _ _ hw2, hmb2 _ _ _ hw5f,
        hmb _ _ _ hw0, hmb _ _ _ hw1, hmb _ _ _ hw2, hmb _ _ _ hw5f,
        Nat.add_eq, Nat.mul_eq, Nat.add_zero, Nat.zero_add, Nat.zero_mul, Nat.mul_zero,
          Nat.add_assoc]
      cases h0' : box.a.a0 <;> cases h1' : box.a.a1 <;> cases h2' : box.a.a2 <;> cases h5' :
        box.a.a5 <;>
        simp [hw0, hw1, hw2, hw5f, h0', h1', h2', h5', fj_wAbsK_zero_w, Nat.add_assoc]
    have hfs : sFullSumsK box.w box.a (match j4ToSJet true box.a r with | .full _ _ e => e | _ =>
      sHessZero) =
        sFullSumsK box.w box.a (j4E true box.a r) := by
      cases h0' : box.a.a0 <;> cases h1' : box.a.a1 <;> cases h2' : box.a.a2 <;> cases h5' :
        box.a.a5 <;>
        simp only [j4ToSJet, j4E, sFullSumsK, h0', h1', h2', h5', ha3, ha4, hw0, hw1, hw2, hw3z,
          hw4z, hw5f,
          fj_wAbsK_zero_w, fj_natCeilShift56K_zero, fj_bool_casesOn_ite, fj_option_casesOn_match,
          Bool.false_eq_true, Bool.and_true, Bool.and_false, Bool.true_and, Bool.false_and,
            ↓reduceIte,
          Nat.add_eq, Nat.mul_eq, Nat.add_zero, Nat.zero_add, Nat.zero_mul, Nat.mul_zero]
    cases hv : r.v with
    | zero => simp [j4SlackOk, sSlackOk56K, j4ToSJet, SJet56.val, hv]
    | neg _ _ => simp [j4SlackOk, sSlackOk56K, j4ToSJet, SJet56.val, hv]
    | mix _ _ => simp [j4SlackOk, sSlackOk56K, j4ToSJet, SJet56.val, hv]
    | pos lo hi =>
      dsimp only [j4SlackOk, sSlackOk56K, j4ToSJet, SJet56.val]; rw [hv]
      have hfs' := congrArg SFullSums.herr hfs
      change Nat.ble (Nat.add (Nat.add _ _) 1) lo =
        Nat.ble (Nat.add (Nat.add (gradSum56K box.w (j4G true box.a r))
          (sFullSumsK box.w box.a (match j4ToSJet true box.a r with | .full _ _ e => e | _ =>
            sHessZero)).herr) 1) lo
      rw [hfs']
      refine congrArg (fun n => Nat.ble (Nat.add n 1) lo) ?_
      rw [show (gradSum56K box.w (j4G true box.a r)).add (sFullSumsK box.w box.a (j4E true box.a
        r)).herr =
        gradSum56K box.w (j4G true box.a r) + (sFullSumsK box.w box.a (j4E true box.a r)).herr from
          rfl, herr]
      simp only [Nat.add_eq, Nat.mul_eq]

theorem j4CheckQuadCert_eq (pin5 : Bool) (box : SBox56)
    (hinact : if pin5 then box.a.a3 = false ∧ box.a.a4 = false else box.a.a4 = false ∧ box.a.a5 =
      false)
    (r : J4) :
    j4CheckQuadCert box.a.a0 box.a.a1 box.a.a2 (Bool.casesOn pin5 box.a.a3 box.a.a5)
      box.w.w0 box.w.w1 box.w.w2 (Bool.casesOn pin5 box.w.w3 box.w.w5) r =
      sCheckQuadCert56 box (j4ToSJet pin5 box.a r) := by
  have hQ0 : ∀ w g e off, sQuadCostOne false w g e off = snZero := fun _ _ _ _ => rfl
  have hQg : ∀ (b : Bool) (w : Nat) (g e : SI) (o : Nat),
      sQuadCostOne b w (if b = true then g else .zero) (if b = true then e else .zero) o =
      sQuadCostOne b w g e o := fun b _ _ _ _ => by cases b <;> rfl
  have habs : ∀ (b1 b2 : Bool) (x : SI),
      (if b1 = true then if b2 = true then siAbsK (if (b1 && b2) = true then x else .zero) else 0
        else 0) =
      if b1 = true then if b2 = true then siAbsK x else 0 else 0 := fun b1 b2 _ => by cases b1 <;>
        cases b2 <;> rfl
  have hadd0r : ∀ x, Nat.add x 0 = x := Nat.add_zero
  have hadd0l : ∀ x, Nat.add 0 x = x := Nat.zero_add
  have hmul0l : ∀ x, Nat.mul 0 x = 0 := Nat.zero_mul
  cases hv : r.v with
  | zero => cases pin5 <;> simp [j4CheckQuadCert, sCheckQuadCert56, j4ToSJet, SJet56.val, hv]
  | neg _ _ => cases pin5 <;> simp [j4CheckQuadCert, sCheckQuadCert56, j4ToSJet, SJet56.val, hv]
  | mix _ _ => cases pin5 <;> simp [j4CheckQuadCert, sCheckQuadCert56, j4ToSJet, SJet56.val, hv]
  | pos lo hi =>
    cases pin5 <;> simp only [Bool.false_eq_true, ↓reduceIte] at hinact ⊢
    · have hsi : ∀ (b : Bool) (x : SI), (if b = true then siAbsK (if b = true then x else SI.zero)
      else 0) = if b = true then siAbsK x else 0 := fun b _ => by cases b <;> rfl
      have hlhs : ∀ (c0 c1 c2 c3 : SN),
          j4QuadRes (snAdd (snAdd (snAdd c0 c1) c2) c3) lo =
          j4QuadRes (snAdd (snAdd (snAdd c0 c1) (snAdd c2 c3)) (snAdd snZero snZero)) lo :=
        fun _ _ _ _ => j4_quadRes_congr (vLo := lo) (by simp only [fj_snZ_snAdd, fj_snZ_snZero,
          add_zero, add_assoc])
      dsimp only [j4CheckQuadCert, sCheckQuadCert56, j4ToSJet, SJet56.val]
      rw [hv, hinact.1, hinact.2]
      cases h3' : box.a.a3 <;>
        (simp only [h3', hQ0, hQg, habs, hsi, fj_bool_casesOn_ite, fj_option_casesOn_match,
            fj_natCeilDiv_zero,
           Bool.false_eq_true, ↓reduceIte, hadd0r, hadd0l, hmul0l, Nat.add_zero, Nat.zero_add,
             Nat.zero_mul, Nat.mul_zero];
         exact hlhs _ _ _ _)
    · have hsi : ∀ (b : Bool) (x : SI), (if b = true then siAbsK (if b = true then x else SI.zero)
      else 0) = if b = true then siAbsK x else 0 := fun b _ => by cases b <;> rfl
      have hlhs : ∀ (c0 c1 c2 c5 : SN),
          j4QuadRes (snAdd (snAdd (snAdd c0 c1) c2) c5) lo =
          j4QuadRes (snAdd (snAdd (snAdd c0 c1) (snAdd c2 snZero)) (snAdd snZero c5)) lo :=
        fun _ _ _ _ => j4_quadRes_congr (vLo := lo) (by simp only [fj_snZ_snAdd, fj_snZ_snZero,
          add_zero, zero_add, add_assoc])
      dsimp only [j4CheckQuadCert, sCheckQuadCert56, j4ToSJet, SJet56.val]
      rw [hv, hinact.1, hinact.2]
      cases h5' : box.a.a5 <;>
        (simp only [h5', hQ0, hQg, habs, hsi, fj_bool_casesOn_ite, fj_option_casesOn_match,
            fj_natCeilDiv_zero,
           Bool.false_eq_true, ↓reduceIte, hadd0r, hadd0l, hmul0l, Nat.add_zero, Nat.zero_add,
             Nat.zero_mul, Nat.mul_zero];
         exact hlhs _ _ _ _)

private theorem j4_chol_eq_aux_f (vLo : Nat) (a0 a1 a2 a3 : Bool) (w0 w1 w2 w3 w4 w5 : Nat)
    (lam0 lam1 lam2 lam3 lam4 lam5 : Nat)
    (a00 a11 a22 a33 p10 p20 p21 p30 p31 p32 g0 g1 g2 g3 : SN)
    (rg0 rg1 rg2 rg3 d0 d1 d2 d3 : Nat)
    (l10 l20 l21 l30 l31 l32 y1 y2 y3 : SN)
    (q10a q10b q20a q20b q21a q21b q30a q30b q31a q31b q32a q32b : SN) :
    sCholCheckCosts vLo a0 a1 a2 a3 false false w0 w1 w2 w3 w4 w5
      lam0 lam1 lam2 lam3 lam4 lam5
      a00 a11 a22 a33 snZero snZero
      p10 p20 p21 p30 p31 p32 snZero snZero snZero snZero snZero snZero snZero snZero snZero
      g0 g1 g2 g3 snZero snZero rg0 rg1 rg2 rg3 Nat.zero Nat.zero
      d0 d1 d2 d3 (Nat.succ Nat.zero) (Nat.succ Nat.zero)
      l10 l20 l21 l30 l31 l32 snZero snZero snZero snZero snZero snZero snZero snZero snZero
      y1 y2 y3 snZero snZero
      q10a q10b q20a q20b q21a q21b q30a q30b q31a q31b q32a q32b
      snZero snZero snZero snZero snZero snZero snZero snZero snZero snZero snZero snZero snZero
        snZero snZero snZero snZero snZero =
    (let lin0 := Bool.casesOn a0 0 (snNatCeilShift56 (Nat.mul rg0 w0))
     let lin1 := Bool.casesOn a1 0 (snNatCeilShift56 (Nat.mul (Nat.add (snBracketRes g1 (snAdd q10a
       y1) (snAdd q10b y1)) rg1) w1))
     let lin2 := Bool.casesOn a2 0 (snNatCeilShift56 (Nat.mul (Nat.add (snBracketRes g2 (snAdd
       (snAdd q20a q21a) y2) (snAdd (snAdd q20b q21b) y2)) rg2) w2))
     let lin3 := Bool.casesOn a3 0 (snNatCeilShift56 (Nat.mul (Nat.add (snBracketRes g3 (snAdd
       (snAdd (snAdd q30a q31a) q32a) y3) (snAdd (snAdd (snAdd q30b q31b) q32b) y3)) rg3) w3))
     let totLin := Nat.add (Nat.add (Nat.add lin0 lin1) lin2) lin3
     let q0 := Bool.casesOn a0 0 (let ay := snAbs g0; snNatCeilDiv (Nat.mul ay ay) (Nat.mul 2 d0))
     let q1 := Bool.casesOn a1 0 (let ay := snAbs y1; snNatCeilDiv (Nat.mul ay ay) (Nat.mul 2 d1))
     let q2 := Bool.casesOn a2 0 (let ay := snAbs y2; snNatCeilDiv (Nat.mul ay ay) (Nat.mul 2 d2))
     let q3 := Bool.casesOn a3 0 (let ay := snAbs y3; snNatCeilDiv (Nat.mul ay ay) (Nat.mul 2 d3))
     let totQ := Nat.add (Nat.add (Nat.add q0 q1) q2) q3
     Bool.casesOn (Nat.ble vLo (Nat.add totLin totQ))
       (let fcT (a b : SN) (d : Nat) := snFloorCeil56 (snMulNat (snMul a b) d)
        let fcL (a : SN) (d : Nat) := snFloorCeil28 (snMulNat a d)
        let r10 := Bool.casesOn a1 0 (Bool.casesOn a0 0 (let p := fcL l10 d0; snBracketRes p10 p.1
          p.2))
        let r20 := Bool.casesOn a2 0 (Bool.casesOn a0 0 (let p := fcL l20 d0; snBracketRes p20 p.1
          p.2))
        let r21 := Bool.casesOn a2 0 (Bool.casesOn a1 0 (let p0 : SN × SN := Bool.casesOn a0
          (snZero, snZero) (fcT l20 l10 d0); let p1 := fcL l21 d1; snBracketRes p21 (snAdd p0.1
          p1.1) (snAdd p0.2 p1.2)))
        let r30 := Bool.casesOn a3 0 (Bool.casesOn a0 0 (let p := fcL l30 d0; snBracketRes p30 p.1
          p.2))
        let r31 := Bool.casesOn a3 0 (Bool.casesOn a1 0 (let p0 : SN × SN := Bool.casesOn a0
          (snZero, snZero) (fcT l30 l10 d0); let p1 := fcL l31 d1; snBracketRes p31 (snAdd p0.1
          p1.1) (snAdd p0.2 p1.2)))
        let r32 := Bool.casesOn a3 0 (Bool.casesOn a2 0 (let p0 : SN × SN := Bool.casesOn a0
          (snZero, snZero) (fcT l30 l20 d0); let p1 : SN × SN := Bool.casesOn a1 (snZero, snZero)
          (fcT l31 l21 d1); let p2 := fcL l32 d2; snBracketRes p32 (snAdd (snAdd p0.1 p1.1) p2.1)
          (snAdd (snAdd p0.2 p1.2) p2.2)))
        let sqC (l : SN) (d : Nat) := let a := snAbs l; snNatCeilShift56 (Nat.mul (Nat.mul a a) d)
        let sh0 := Bool.casesOn a0 0 (let mo := Nat.add (Nat.add (snNatCeilDiv (Nat.mul r10 w1) w0)
          (snNatCeilDiv (Nat.mul r20 w2) w0)) (snNatCeilDiv (Nat.mul r30 w3) w0); snNatCeilShift113
          (Nat.mul (Nat.mul (Nat.add lam0 (snSubPos (.pos (Nat.add d0 mo)) a00)) w0) w0))
        let sh1 := Bool.casesOn a1 0 (let md := Nat.add (Bool.casesOn a0 0 (sqC l10 d0)) d1; let mo
          := Nat.add (Nat.add (snNatCeilDiv (Nat.mul r10 w0) w1) (snNatCeilDiv (Nat.mul r21 w2) w1))
          (snNatCeilDiv (Nat.mul r31 w3) w1); snNatCeilShift113 (Nat.mul (Nat.mul (Nat.add lam1
          (snSubPos (.pos (Nat.add md mo)) a11)) w1) w1))
        let sh2 := Bool.casesOn a2 0 (let md := Nat.add (Nat.add (Bool.casesOn a0 0 (sqC l20 d0))
          (Bool.casesOn a1 0 (sqC l21 d1))) d2; let mo := Nat.add (Nat.add (snNatCeilDiv (Nat.mul
          r20 w0) w2) (snNatCeilDiv (Nat.mul r21 w1) w2)) (snNatCeilDiv (Nat.mul r32 w3) w2);
          snNatCeilShift113 (Nat.mul (Nat.mul (Nat.add lam2 (snSubPos (.pos (Nat.add md mo)) a22))
          w2) w2))
        let sh3 := Bool.casesOn a3 0 (let md := Nat.add (Nat.add (Nat.add (Bool.casesOn a0 0 (sqC
          l30 d0)) (Bool.casesOn a1 0 (sqC l31 d1))) (Bool.casesOn a2 0 (sqC l32 d2))) d3; let mo :=
          Nat.add (Nat.add (snNatCeilDiv (Nat.mul r30 w0) w3) (snNatCeilDiv (Nat.mul r31 w1) w3))
          (snNatCeilDiv (Nat.mul r32 w2) w3); snNatCeilShift113 (Nat.mul (Nat.mul (Nat.add lam3
          (snSubPos (.pos (Nat.add md mo)) a33)) w3) w3))
        let totSh := Nat.add (Nat.add (Nat.add sh0 sh1) sh2) sh3
        Nat.ble (Nat.add (Nat.add (Nat.add totLin totSh) totQ) (Nat.succ Nat.zero)) vLo)
       false) := by
  have hadd0r : ∀ x, Nat.add x 0 = x := Nat.add_zero
  have hadd0l : ∀ x, Nat.add 0 x = x := Nat.zero_add
  have hmul0l : ∀ x, Nat.mul 0 x = 0 := Nat.zero_mul
  have hbr0 : ∀ (b : Bool), Bool.casesOn b 0 0 = 0 := fun b => by cases b <;> rfl
  have hbr0' : ∀ (b : Bool), Bool.casesOn b Nat.zero Nat.zero = Nat.zero := fun b => by cases b <;>
    rfl
  have hbrZ : ∀ (b : Bool), Bool.casesOn b snZero snZero = snZero := fun b => by cases b <;> rfl
  have hbrZZ : ∀ (b : Bool), Bool.casesOn b (snZero, snZero) (snZero, snZero) = (snZero, snZero) :=
    fun b => by cases b <;> rfl
  dsimp only [sCholCheckCosts]
  have hassoc : ∀ a b c d, Nat.add (Nat.add a b) (Nat.add c d) = Nat.add (Nat.add (Nat.add a b) c) d
    :=
    fun _ _ _ _ => (Nat.add_assoc _ _ _).symm
  simp only [hbr0, hbr0', hadd0r, hadd0l, hmul0l, fj_natCeilDiv_zero, Nat.add_zero, Nat.zero_add,
    Nat.zero_mul, Nat.mul_zero, hassoc]

private theorem j4_chol_eq_aux_t (vLo : Nat) (a0 a1 a2 a5 : Bool) (w0 w1 w2 w3 w4 w5 : Nat)
    (lam0 lam1 lam2 lam3 lam4 lam5 : Nat)
    (a00 a11 a22 a55 p10 p20 p21 p50 p51 p52 g0 g1 g2 g5 : SN)
    (rg0 rg1 rg2 rg5 d0 d1 d2 d5 : Nat)
    (l10 l20 l21 l50 l51 l52 y1 y2 y5 : SN)
    (q10a q10b q20a q20b q21a q21b q50a q50b q51a q51b q52a q52b : SN) :
    sCholCheckCosts vLo a0 a1 a2 false false a5 w0 w1 w2 w3 w4 w5
      lam0 lam1 lam2 lam3 lam4 lam5
      a00 a11 a22 snZero snZero a55
      p10 p20 p21 snZero snZero snZero snZero snZero snZero snZero p50 p51 p52 snZero snZero
      g0 g1 g2 snZero snZero g5 rg0 rg1 rg2 Nat.zero Nat.zero rg5
      d0 d1 d2 (Nat.succ Nat.zero) (Nat.succ Nat.zero) d5
      l10 l20 l21 snZero snZero snZero snZero snZero snZero snZero l50 l51 l52 snZero snZero
      y1 y2 snZero snZero y5
      q10a q10b q20a q20b q21a q21b
      snZero snZero snZero snZero snZero snZero snZero snZero snZero snZero snZero snZero snZero
        snZero
      q50a q50b q51a q51b q52a q52b snZero snZero snZero snZero =
    (let lin0 := Bool.casesOn a0 0 (snNatCeilShift56 (Nat.mul rg0 w0))
     let lin1 := Bool.casesOn a1 0 (snNatCeilShift56 (Nat.mul (Nat.add (snBracketRes g1 (snAdd q10a
       y1) (snAdd q10b y1)) rg1) w1))
     let lin2 := Bool.casesOn a2 0 (snNatCeilShift56 (Nat.mul (Nat.add (snBracketRes g2 (snAdd
       (snAdd q20a q21a) y2) (snAdd (snAdd q20b q21b) y2)) rg2) w2))
     let lin5 := Bool.casesOn a5 0 (snNatCeilShift56 (Nat.mul (Nat.add (snBracketRes g5 (snAdd
       (snAdd (snAdd q50a q51a) q52a) y5) (snAdd (snAdd (snAdd q50b q51b) q52b) y5)) rg5) w5))
     let totLin := Nat.add (Nat.add (Nat.add lin0 lin1) lin2) lin5
     let q0 := Bool.casesOn a0 0 (let ay := snAbs g0; snNatCeilDiv (Nat.mul ay ay) (Nat.mul 2 d0))
     let q1 := Bool.casesOn a1 0 (let ay := snAbs y1; snNatCeilDiv (Nat.mul ay ay) (Nat.mul 2 d1))
     let q2 := Bool.casesOn a2 0 (let ay := snAbs y2; snNatCeilDiv (Nat.mul ay ay) (Nat.mul 2 d2))
     let q5 := Bool.casesOn a5 0 (let ay := snAbs y5; snNatCeilDiv (Nat.mul ay ay) (Nat.mul 2 d5))
     let totQ := Nat.add (Nat.add (Nat.add q0 q1) q2) q5
     Bool.casesOn (Nat.ble vLo (Nat.add totLin totQ))
       (let fcT (a b : SN) (d : Nat) := snFloorCeil56 (snMulNat (snMul a b) d)
        let fcL (a : SN) (d : Nat) := snFloorCeil28 (snMulNat a d)
        let r10 := Bool.casesOn a1 0 (Bool.casesOn a0 0 (let p := fcL l10 d0; snBracketRes p10 p.1
          p.2))
        let r20 := Bool.casesOn a2 0 (Bool.casesOn a0 0 (let p := fcL l20 d0; snBracketRes p20 p.1
          p.2))
        let r21 := Bool.casesOn a2 0 (Bool.casesOn a1 0 (let p0 : SN × SN := Bool.casesOn a0
          (snZero, snZero) (fcT l20 l10 d0); let p1 := fcL l21 d1; snBracketRes p21 (snAdd p0.1
          p1.1) (snAdd p0.2 p1.2)))
        let r50 := Bool.casesOn a5 0 (Bool.casesOn a0 0 (let p := fcL l50 d0; snBracketRes p50 p.1
          p.2))
        let r51 := Bool.casesOn a5 0 (Bool.casesOn a1 0 (let p0 : SN × SN := Bool.casesOn a0
          (snZero, snZero) (fcT l50 l10 d0); let p1 := fcL l51 d1; snBracketRes p51 (snAdd p0.1
          p1.1) (snAdd p0.2 p1.2)))
        let r52 := Bool.casesOn a5 0 (Bool.casesOn a2 0 (let p0 : SN × SN := Bool.casesOn a0
          (snZero, snZero) (fcT l50 l20 d0); let p1 : SN × SN := Bool.casesOn a1 (snZero, snZero)
          (fcT l51 l21 d1); let p2 := fcL l52 d2; snBracketRes p52 (snAdd (snAdd p0.1 p1.1) p2.1)
          (snAdd (snAdd p0.2 p1.2) p2.2)))
        let sqC (l : SN) (d : Nat) := let a := snAbs l; snNatCeilShift56 (Nat.mul (Nat.mul a a) d)
        let sh0 := Bool.casesOn a0 0 (let mo := Nat.add (Nat.add (snNatCeilDiv (Nat.mul r10 w1) w0)
          (snNatCeilDiv (Nat.mul r20 w2) w0)) (snNatCeilDiv (Nat.mul r50 w5) w0); snNatCeilShift113
          (Nat.mul (Nat.mul (Nat.add lam0 (snSubPos (.pos (Nat.add d0 mo)) a00)) w0) w0))
        let sh1 := Bool.casesOn a1 0 (let md := Nat.add (Bool.casesOn a0 0 (sqC l10 d0)) d1; let mo
          := Nat.add (Nat.add (snNatCeilDiv (Nat.mul r10 w0) w1) (snNatCeilDiv (Nat.mul r21 w2) w1))
          (snNatCeilDiv (Nat.mul r51 w5) w1); snNatCeilShift113 (Nat.mul (Nat.mul (Nat.add lam1
          (snSubPos (.pos (Nat.add md mo)) a11)) w1) w1))
        let sh2 := Bool.casesOn a2 0 (let md := Nat.add (Nat.add (Bool.casesOn a0 0 (sqC l20 d0))
          (Bool.casesOn a1 0 (sqC l21 d1))) d2; let mo := Nat.add (Nat.add (snNatCeilDiv (Nat.mul
          r20 w0) w2) (snNatCeilDiv (Nat.mul r21 w1) w2)) (snNatCeilDiv (Nat.mul r52 w5) w2);
          snNatCeilShift113 (Nat.mul (Nat.mul (Nat.add lam2 (snSubPos (.pos (Nat.add md mo)) a22))
          w2) w2))
        let sh5 := Bool.casesOn a5 0 (let md := Nat.add (Nat.add (Nat.add (Bool.casesOn a0 0 (sqC
          l50 d0)) (Bool.casesOn a1 0 (sqC l51 d1))) (Bool.casesOn a2 0 (sqC l52 d2))) d5; let mo :=
          Nat.add (Nat.add (snNatCeilDiv (Nat.mul r50 w0) w5) (snNatCeilDiv (Nat.mul r51 w1) w5))
          (snNatCeilDiv (Nat.mul r52 w2) w5); snNatCeilShift113 (Nat.mul (Nat.mul (Nat.add lam5
          (snSubPos (.pos (Nat.add md mo)) a55)) w5) w5))
        let totSh := Nat.add (Nat.add (Nat.add sh0 sh1) sh2) sh5
        Nat.ble (Nat.add (Nat.add (Nat.add totLin totSh) totQ) (Nat.succ Nat.zero)) vLo)
       false) := by
  have hadd0r : ∀ x, Nat.add x 0 = x := Nat.add_zero
  have hadd0l : ∀ x, Nat.add 0 x = x := Nat.zero_add
  have hmul0l : ∀ x, Nat.mul 0 x = 0 := Nat.zero_mul
  have hbr0 : ∀ (b : Bool), Bool.casesOn b 0 0 = 0 := fun b => by cases b <;> rfl
  have hbr0' : ∀ (b : Bool), Bool.casesOn b Nat.zero Nat.zero = Nat.zero := fun b => by cases b <;>
    rfl
  have hbrZ : ∀ (b : Bool), Bool.casesOn b snZero snZero = snZero := fun b => by cases b <;> rfl
  have hbrZZ : ∀ (b : Bool), Bool.casesOn b (snZero, snZero) (snZero, snZero) = (snZero, snZero) :=
    fun b => by cases b <;> rfl
  have hZ2 : ∀ a b c e, fjSnZ (snAdd (snAdd (snAdd (snAdd (snAdd a b) c) snZero) snZero) e) =
      fjSnZ (snAdd (snAdd (snAdd a b) c) e) := fun _ _ _ _ => by simp only [fj_snZ_snAdd,
        fj_snZ_snZero, add_zero]
  have hlin5 : snBracketRes g5 (snAdd (snAdd (snAdd (snAdd (snAdd q50a q51a) q52a) snZero) snZero)
    y5)
      (snAdd (snAdd (snAdd (snAdd (snAdd q50b q51b) q52b) snZero) snZero) y5) =
      snBracketRes g5 (snAdd (snAdd (snAdd q50a q51a) q52a) y5)
      (snAdd (snAdd (snAdd q50b q51b) q52b) y5) := fj_snBracketRes_congr rfl (hZ2 ..) (hZ2 ..)
  dsimp only [sCholCheckCosts]
  simp only [hbr0, hbr0', hadd0r, hadd0l, hmul0l, fj_natCeilDiv_zero, Nat.add_zero, Nat.zero_add,
    Nat.zero_mul, Nat.mul_zero, hlin5]

theorem j4CheckDualChol_eq (pin5 : Bool) (box : SBox56)
    (hinact : if pin5 then box.a.a3 = false ∧ box.a.a4 = false else box.a.a4 = false ∧ box.a.a5 =
      false)
    (r : J4) (lam : Fin 6 → Nat) :
    j4CheckDualChol box.a.a0 box.a.a1 box.a.a2 (Bool.casesOn pin5 box.a.a3 box.a.a5)
      box.w.w0 box.w.w1 box.w.w2 (Bool.casesOn pin5 box.w.w3 box.w.w5) r
      (lam 0) (lam 1) (lam 2) (Bool.casesOn pin5 (lam 3) (lam 5)) =
      sCheckDualChol56 box (j4ToSJet pin5 box.a r) lam := by
  have hbr0 : ∀ (b : Bool), Bool.casesOn b 0 0 = 0 := fun b => by cases b <;> rfl
  have hbr0' : ∀ (b : Bool), Bool.casesOn b Nat.zero Nat.zero = Nat.zero := fun b => by cases b <;>
    rfl
  have hbrZ : ∀ (b : Bool), Bool.casesOn b snZero snZero = snZero := fun b => by cases b <;> rfl
  have hbrZZ : ∀ (b : Bool), Bool.casesOn b (snZero, snZero) (snZero, snZero) = (snZero, snZero) :=
    fun b => by cases b <;> rfl
  have hadd0r : ∀ x, Nat.add x 0 = x := Nat.add_zero
  have hmul0l : ∀ x, Nat.mul 0 x = 0 := Nat.zero_mul
  have hpair_congr : ∀ (b1 b2 : Bool) (x : SI),
      (if b1 = true then if b2 = true then siMidRad (if (b1 && b2) = true then x else .zero) else
        (snZero, 0) else (snZero, 0)) =
      if b1 = true then if b2 = true then siMidRad x else (snZero, 0) else (snZero, 0) := fun b1 b2
        _ => by cases b1 <;> cases b2 <;> rfl
  have hgr_congr : ∀ (b : Bool) (x : SI),
      (if b = true then siMidRad (if b = true then x else .zero) else (snZero, 0)) =
      if b = true then siMidRad x else (snZero, 0) := fun b _ => by cases b <;> rfl
  have hite_same : ∀ (b : Bool) {α : Type} (x : α), (if b = true then x else x) = x := fun b _ _ =>
    by cases b <;> rfl
  have hlo_congr : ∀ (b : Bool) (x : SI),
      (if b = true then siLoSN (if b = true then x else SI.zero) else snZero) =
      if b = true then siLoSN x else snZero := fun b _ => by cases b <;> rfl
  have hmid_eq : ∀ (b : Bool) (x : SI), (if b = true then (siMidRad (if b = true then x else
    SI.zero)).1 else snZero) =
      if b = true then (siMidRad x).1 else snZero := fun b _ => by cases b <;> rfl
  have hrad_eq : ∀ (b : Bool) (x : SI), (if b = true then (siMidRad (if b = true then x else
    SI.zero)).2 else 0) =
      if b = true then (siMidRad x).2 else 0 := fun b _ => by cases b <;> rfl
  have hrad_p : ∀ (b1 b2 : Bool) (x : SI), (if b1 = true then if b2 = true then (siMidRad (if (b1 &&
    b2) = true then x else SI.zero)).2 else 0 else 0) =
      if b1 = true then if b2 = true then (siMidRad x).2 else 0 else 0 := fun b1 b2 _ => by cases b1
        <;> cases b2 <;> rfl
  have hlo_id : ∀ (b : Bool) (x : SI) (o l : Nat),
      (if b = true then snAdd (snSub (siLoSN (if b = true then x else SI.zero)) (.pos o)) (.pos l)
        else snZero) =
      (if b = true then snAdd (snSub (siLoSN x) (.pos o)) (.pos l) else snZero) := fun b _ _ _ => by
        cases b <;> rfl
  have hlo_pos : ∀ (b : Bool) (x : SI) (o l : Nat),
      (if b = true then snToPosNat? (if b = true then snAdd (snSub (siLoSN (if b = true then x else
        SI.zero)) (.pos o)) (.pos l) else snZero) else some 1) =
      (if b = true then snToPosNat? (snAdd (snSub (siLoSN x) (.pos o)) (.pos l)) else some 1) := fun
        b _ _ _ => by cases b <;> rfl
  have hsub0r : ∀ x : SN, snSub x snZero = x := fun x => by
    cases x with
    | pos n => have h : Nat.ble 0 n = true := by cases n <;> rfl
               simp [snSub, snZero, h]
    | neg n => simp [snSub, snZero]
  have hsubT0r : ∀ x : SN, snSub x (snSubT snZero snZero 1) = x := fun x => hsub0r x
  have stepIte : ∀ (b : Bool) (x y : SN) (f g : Nat → Bool),
      (b = true → x = y) → (∀ d, f d = g d) →
      Option.casesOn (motive := fun _ => Bool) (if b = true then snToPosNat? x else some (Nat.succ
        Nat.zero)) false f =
      Option.casesOn (motive := fun _ => Bool) (if b = true then snToPosNat? y else some (Nat.succ
        Nat.zero)) false g := by
    intro b x y f g hxy hfg
    have hopt : (if b = true then snToPosNat? x else some (Nat.succ Nat.zero)) =
                (if b = true then snToPosNat? y else some (Nat.succ Nat.zero)) := by
      cases b with | false => rfl | true => rw [hxy rfl]
    rw [hopt]
    cases (if b = true then snToPosNat? y else some (Nat.succ Nat.zero)) with | none => rfl | some d
      => exact hfg d
  have stepSome : ∀ (x y : SN) (f g : Nat → Bool),
      x = y → (∀ d, f d = g d) →
      Option.casesOn (motive := fun _ => Bool) (snToPosNat? x) false f =
      Option.casesOn (motive := fun _ => Bool) (snToPosNat? y) false g := by
    intro x y f g hxy hfg; subst hxy
    cases snToPosNat? x with | none => rfl | some d => exact hfg d
  cases hv : r.v with
  | zero => cases pin5 <;> simp [j4CheckDualChol, sCheckDualChol56, j4ToSJet, SJet56.val, hv]
  | neg _ _ => cases pin5 <;> simp [j4CheckDualChol, sCheckDualChol56, j4ToSJet, SJet56.val, hv]
  | mix _ _ => cases pin5 <;> simp [j4CheckDualChol, sCheckDualChol56, j4ToSJet, SJet56.val, hv]
  | pos lo hi =>
    cases pin5 <;> simp only [Bool.false_eq_true, ↓reduceIte] at hinact ⊢
    · dsimp only [j4CheckDualChol, sCheckDualChol56, j4ToSJet, SJet56.val]
      rw [hv, hinact.1, hinact.2]
      cases ha3 : box.a.a3
      · simp only [ha3, hbr0, hbr0', hite_same, hpair_congr, hgr_congr, hlo_congr, hmid_eq, hrad_eq,
        hrad_p, hlo_id, hlo_pos,
          fj_bool_casesOn_ite, fj_option_casesOn_match,
          Bool.false_eq_true, ↓reduceIte, fj_natCeilDiv_zero, Nat.add_zero, Nat.zero_add,
            Nat.zero_mul, Nat.mul_zero, hadd0r, hmul0l, hsub0r, hsubT0r]
        simp only [← fj_option_casesOn_match]
        apply stepIte; · intro h0; simp only [h0, ↓reduceIte, hrad_p, hadd0r, hmul0l,
          fj_natCeilDiv_zero, Nat.add_zero, Nat.zero_add, Nat.zero_mul, Nat.mul_zero, hsub0r,
          hsubT0r]
        intro d0
        apply stepIte; · intro h1; simp only [h1, ↓reduceIte, hrad_p, hadd0r, hmul0l,
          fj_natCeilDiv_zero, Nat.add_zero, Nat.zero_add, Nat.zero_mul, Nat.mul_zero, hsub0r,
          hsubT0r]
        intro d1
        apply stepIte; · intro h2; simp only [h2, ↓reduceIte, hrad_p, hadd0r, hmul0l,
          fj_natCeilDiv_zero, Nat.add_zero, Nat.zero_add, Nat.zero_mul, Nat.mul_zero, hsub0r,
          hsubT0r]
        intro d2
        simp only [hsub0r, hsubT0r, ← fj_bool_casesOn_ite, hbrZ, hbrZZ]
        symm; rw [j4_chol_eq_aux_f]
        dsimp only
        simp only [hbr0, hbr0', hadd0r, hmul0l, fj_natCeilDiv_zero, Nat.add_zero, Nat.zero_add,
          Nat.zero_mul, Nat.mul_zero]
      · simp only [ha3, hbr0, hbr0', hite_same, hpair_congr, hgr_congr, hlo_congr, hmid_eq, hrad_eq,
        hrad_p, hlo_id, hlo_pos,
          fj_bool_casesOn_ite, fj_option_casesOn_match,
          Bool.false_eq_true, ↓reduceIte, fj_natCeilDiv_zero, Nat.add_zero, Nat.zero_add,
            Nat.zero_mul, Nat.mul_zero, hadd0r, hmul0l, hsub0r, hsubT0r]
        simp only [← fj_option_casesOn_match]
        apply stepIte; · intro h0; simp only [h0, ↓reduceIte, hrad_p, hadd0r, hmul0l,
          fj_natCeilDiv_zero, Nat.add_zero, Nat.zero_add, Nat.zero_mul, Nat.mul_zero, hsub0r,
          hsubT0r]
        intro d0
        apply stepIte; · intro h1; simp only [h1, ↓reduceIte, hrad_p, hadd0r, hmul0l,
          fj_natCeilDiv_zero, Nat.add_zero, Nat.zero_add, Nat.zero_mul, Nat.mul_zero, hsub0r,
          hsubT0r]
        intro d1
        apply stepIte; · intro h2; simp only [h2, ↓reduceIte, hrad_p, hadd0r, hmul0l,
          fj_natCeilDiv_zero, Nat.add_zero, Nat.zero_add, Nat.zero_mul, Nat.mul_zero, hsub0r,
          hsubT0r]
        intro d2
        apply stepSome; · simp only [hrad_p, hadd0r, hmul0l, fj_natCeilDiv_zero, Nat.add_zero,
          Nat.zero_add, Nat.zero_mul, Nat.mul_zero, hsub0r, hsubT0r]
        intro d3
        simp only [hsub0r, hsubT0r, ← fj_bool_casesOn_ite, hbrZ, hbrZZ]
        symm; rw [j4_chol_eq_aux_f]
    · dsimp only [j4CheckDualChol, sCheckDualChol56, j4ToSJet, SJet56.val]
      rw [hv, hinact.1, hinact.2]
      cases ha5 : box.a.a5
      · simp only [ha5, hbr0, hbr0', hite_same, hpair_congr, hgr_congr, hlo_congr, hmid_eq, hrad_eq,
        hrad_p, hlo_id, hlo_pos,
          fj_bool_casesOn_ite, fj_option_casesOn_match,
          Bool.false_eq_true, ↓reduceIte, fj_natCeilDiv_zero, Nat.add_zero, Nat.zero_add,
            Nat.zero_mul, Nat.mul_zero, hadd0r, hmul0l, hsub0r, hsubT0r]
        simp only [← fj_option_casesOn_match]
        apply stepIte; · intro h0; simp only [h0, ↓reduceIte, hrad_p, hadd0r, hmul0l,
          fj_natCeilDiv_zero, Nat.add_zero, Nat.zero_add, Nat.zero_mul, Nat.mul_zero, hsub0r,
          hsubT0r]
        intro d0
        apply stepIte; · intro h1; simp only [h1, ↓reduceIte, hrad_p, hadd0r, hmul0l,
          fj_natCeilDiv_zero, Nat.add_zero, Nat.zero_add, Nat.zero_mul, Nat.mul_zero, hsub0r,
          hsubT0r]
        intro d1
        apply stepIte; · intro h2; simp only [h2, ↓reduceIte, hrad_p, hadd0r, hmul0l,
          fj_natCeilDiv_zero, Nat.add_zero, Nat.zero_add, Nat.zero_mul, Nat.mul_zero, hsub0r,
          hsubT0r]
        intro d2
        simp only [hsub0r, hsubT0r, ← fj_bool_casesOn_ite, hbrZ, hbrZZ]
        symm; rw [j4_chol_eq_aux_t]
        dsimp only
        simp only [hbr0, hbr0', hadd0r, hmul0l, fj_natCeilDiv_zero, Nat.add_zero, Nat.zero_add,
          Nat.zero_mul, Nat.mul_zero]
      · simp only [ha5, hbr0, hbr0', hite_same, hpair_congr, hgr_congr, hlo_congr, hmid_eq, hrad_eq,
        hrad_p, hlo_id, hlo_pos,
          fj_bool_casesOn_ite, fj_option_casesOn_match,
          Bool.false_eq_true, ↓reduceIte, fj_natCeilDiv_zero, Nat.add_zero, Nat.zero_add,
            Nat.zero_mul, Nat.mul_zero, hadd0r, hmul0l, hsub0r, hsubT0r]
        simp only [← fj_option_casesOn_match]
        apply stepIte; · intro h0; simp only [h0, ↓reduceIte, hrad_p, hadd0r, hmul0l,
          fj_natCeilDiv_zero, Nat.add_zero, Nat.zero_add, Nat.zero_mul, Nat.mul_zero, hsub0r,
          hsubT0r]
        intro d0
        apply stepIte; · intro h1; simp only [h1, ↓reduceIte, hrad_p, hadd0r, hmul0l,
          fj_natCeilDiv_zero, Nat.add_zero, Nat.zero_add, Nat.zero_mul, Nat.mul_zero, hsub0r,
          hsubT0r]
        intro d1
        apply stepIte; · intro h2; simp only [h2, ↓reduceIte, hrad_p, hadd0r, hmul0l,
          fj_natCeilDiv_zero, Nat.add_zero, Nat.zero_add, Nat.zero_mul, Nat.mul_zero, hsub0r,
          hsubT0r]
        intro d2
        apply stepSome; · simp only [hrad_p, hadd0r, hmul0l, fj_natCeilDiv_zero, Nat.add_zero,
          Nat.zero_add, Nat.zero_mul, Nat.mul_zero, hsub0r, hsubT0r]
        intro d5
        simp only [hsub0r, hsubT0r, ← fj_bool_casesOn_ite, hbrZ, hbrZZ]
        symm; rw [j4_chol_eq_aux_t]

theorem j4CheckMonoDir_eq (pin5 : Bool) (box : SBox56)
    (hinact : if pin5 then box.a.a3 = false ∧ box.a.a4 = false else box.a.a4 = false ∧ box.a.a5 =
      false)
    (haw : ∀ i : Fin 6, box.a.get i = false → box.w.get i = 0)
    (r : J4) (dim : Fin 6) (toHi : Bool) :
    j4CheckMonoDir pin5 box r dim toHi = sCheckMonoDir56 box (j4ToSJet pin5 box.a r) dim toHi := by
  obtain ⟨_, _, h0, h1, h2, h3⟩ := j4_sVBPB_toSJet pin5 box hinact haw r
  unfold j4CheckMonoDir sCheckMonoDir56
  cases pin5 <;> simp only [Bool.false_eq_true, ↓reduceIte] at hinact h3 ⊢
  · have hp0 : box.a.a0 = true → (sPB56 box (j4ToSJet false box.a r)).p0 = (j4VBPB box.w.w0 box.w.w1
    box.w.w2 box.w.w3 r).p0 := fun h => (h0 h).2
    have hp1 : box.a.a1 = true → (sPB56 box (j4ToSJet false box.a r)).p1 = (j4VBPB box.w.w0 box.w.w1
      box.w.w2 box.w.w3 r).p1 := fun h => (h1 h).2
    have hp2 : box.a.a2 = true → (sPB56 box (j4ToSJet false box.a r)).p2 = (j4VBPB box.w.w0 box.w.w1
      box.w.w2 box.w.w3 r).p2 := fun h => (h2 h).2
    have hp3 : box.a.a3 = true → (sPB56 box (j4ToSJet false box.a r)).p3 = (j4VBPB box.w.w0 box.w.w1
      box.w.w2 box.w.w3 r).p3 := fun h => (h3 h).2
    fin_cases dim
    · cases h : box.a.a0 <;> simp only [h, hp0, Nat.ble, Nat.beq, forall_true_left,
      fj_bool_casesOn_ite, Bool.false_eq_true, ↓reduceIte] <;> rfl
    · cases h : box.a.a1 <;> simp only [h, hp1, Nat.ble, Nat.beq, forall_true_left,
      fj_bool_casesOn_ite, Bool.false_eq_true, ↓reduceIte] <;> rfl
    · cases h : box.a.a2 <;> simp only [h, hp2, Nat.ble, Nat.beq, forall_true_left,
      fj_bool_casesOn_ite, Bool.false_eq_true, ↓reduceIte] <;> rfl
    · cases h : box.a.a3 <;> simp only [h, hp3, Nat.ble, Nat.beq, forall_true_left,
      fj_bool_casesOn_ite, Bool.false_eq_true, ↓reduceIte] <;> rfl
    · simp [Nat.ble, Nat.beq, hinact.1]
    · simp [Nat.ble, Nat.beq, hinact.2]
  · have hp0 : box.a.a0 = true → (sPB56 box (j4ToSJet true box.a r)).p0 = (j4VBPB box.w.w0 box.w.w1
    box.w.w2 box.w.w5 r).p0 := fun h => (h0 h).2
    have hp1 : box.a.a1 = true → (sPB56 box (j4ToSJet true box.a r)).p1 = (j4VBPB box.w.w0 box.w.w1
      box.w.w2 box.w.w5 r).p1 := fun h => (h1 h).2
    have hp2 : box.a.a2 = true → (sPB56 box (j4ToSJet true box.a r)).p2 = (j4VBPB box.w.w0 box.w.w1
      box.w.w2 box.w.w5 r).p2 := fun h => (h2 h).2
    have hp5 : box.a.a5 = true → (sPB56 box (j4ToSJet true box.a r)).p5 = (j4VBPB box.w.w0 box.w.w1
      box.w.w2 box.w.w5 r).p3 := fun h => (h3 h).2
    fin_cases dim
    · cases h : box.a.a0 <;> simp only [h, hp0, Nat.ble, Nat.beq, forall_true_left,
      fj_bool_casesOn_ite, Bool.false_eq_true, ↓reduceIte] <;> rfl
    · cases h : box.a.a1 <;> simp only [h, hp1, Nat.ble, Nat.beq, forall_true_left,
      fj_bool_casesOn_ite, Bool.false_eq_true, ↓reduceIte] <;> rfl
    · cases h : box.a.a2 <;> simp only [h, hp2, Nat.ble, Nat.beq, forall_true_left,
      fj_bool_casesOn_ite, Bool.false_eq_true, ↓reduceIte] <;> rfl
    · simp [Nat.ble, Nat.beq, hinact.1]
    · simp [Nat.ble, Nat.beq, hinact.2]
    · cases h : box.a.a5 <;> simp only [h, hp5, Nat.ble, Nat.beq, forall_true_left,
      fj_bool_casesOn_ite, Bool.false_eq_true, ↓reduceIte] <;> rfl

theorem j4CheckConcave_eq (pin5 : Bool) (box : SBox56)
    (hinact : if pin5 then box.a.a3 = false ∧ box.a.a4 = false else box.a.a4 = false ∧ box.a.a5 =
      false)
    (r : J4) (dim : Fin 6) :
    j4CheckConcave pin5 box r dim = sCheckConcave56K box (j4ToSJet pin5 box.a r) dim := by
  unfold j4CheckConcave sCheckConcave56K
  cases pin5 <;> simp only [Bool.false_eq_true, ↓reduceIte] at hinact ⊢
  · fin_cases dim <;> cases h0 : box.a.a0 <;> cases h1 : box.a.a1 <;> cases h2 : box.a.a2 <;> cases
    h3 : box.a.a3 <;>
      simp [j4ToSJet, Nat.ble, Nat.beq, hinact.1, hinact.2, h0, h1, h2, h3]
  · fin_cases dim <;> cases h0 : box.a.a0 <;> cases h1 : box.a.a1 <;> cases h2 : box.a.a2 <;> cases
    h5 : box.a.a5 <;>
      simp [j4ToSJet, Nat.ble, Nat.beq, hinact.1, hinact.2, h0, h1, h2, h5]

/-! ## `checkPhTree4` Reduction to `checkPhTreeDirect` -/

private theorem fj_inact_splitL (pin5 : Bool) (cur : CBox6) (dim : Fin 6) (cut : QR)
    (hi : if pin5 then (mkSBox56 cur).a.a3 = false ∧ (mkSBox56 cur).a.a4 = false
          else (mkSBox56 cur).a.a4 = false ∧ (mkSBox56 cur).a.a5 = false)
    (hc : (cur.lo dim).le cut = true ∧ cut.le (cur.hi dim) = true) (hv : boxValidB cur.lo cur.hi =
      true) :
    if pin5 then (mkSBox56 (OxCompact.boxSplitLeft cur dim cut)).a.a3 = false ∧ (mkSBox56
      (OxCompact.boxSplitLeft cur dim cut)).a.a4 = false
    else (mkSBox56 (OxCompact.boxSplitLeft cur dim cut)).a.a4 = false ∧ (mkSBox56
      (OxCompact.boxSplitLeft cur dim cut)).a.a5 = false := by
  cases pin5 <;> simp only [Bool.false_eq_true, ↓reduceIte] at hi ⊢
  · exact ⟨fj_boxSplitLeft_a_false cur dim cut 4 hi.1 hc hv, fj_boxSplitLeft_a_false cur dim cut 5
    hi.2 hc hv⟩
  · exact ⟨fj_boxSplitLeft_a_false cur dim cut 3 hi.1 hc hv, fj_boxSplitLeft_a_false cur dim cut 4
    hi.2 hc hv⟩

private theorem fj_inact_splitR (pin5 : Bool) (cur : CBox6) (dim : Fin 6) (cut : QR)
    (hi : if pin5 then (mkSBox56 cur).a.a3 = false ∧ (mkSBox56 cur).a.a4 = false
          else (mkSBox56 cur).a.a4 = false ∧ (mkSBox56 cur).a.a5 = false)
    (hc : (cur.lo dim).le cut = true ∧ cut.le (cur.hi dim) = true) (hv : boxValidB cur.lo cur.hi =
      true) :
    if pin5 then (mkSBox56 (OxCompact.boxSplitRight cur dim cut)).a.a3 = false ∧ (mkSBox56
      (OxCompact.boxSplitRight cur dim cut)).a.a4 = false
    else (mkSBox56 (OxCompact.boxSplitRight cur dim cut)).a.a4 = false ∧ (mkSBox56
      (OxCompact.boxSplitRight cur dim cut)).a.a5 = false := by
  cases pin5 <;> simp only [Bool.false_eq_true, ↓reduceIte] at hi ⊢
  · exact ⟨fj_boxSplitRight_a_false cur dim cut 4 hi.1 hc hv, fj_boxSplitRight_a_false cur dim cut 5
    hi.2 hc hv⟩
  · exact ⟨fj_boxSplitRight_a_false cur dim cut 3 hi.1 hc hv, fj_boxSplitRight_a_false cur dim cut 4
    hi.2 hc hv⟩

private theorem fj_inact_pin (pin5 : Bool) (cur : CBox6) (dim : Fin 6) (toHi : Bool)
    (hi : if pin5 then (mkSBox56 cur).a.a3 = false ∧ (mkSBox56 cur).a.a4 = false
          else (mkSBox56 cur).a.a4 = false ∧ (mkSBox56 cur).a.a5 = false)
    (hv : boxValidB cur.lo cur.hi = true) :
    if pin5 then (mkSBox56 (boxPinFace cur dim toHi)).a.a3 = false ∧ (mkSBox56 (boxPinFace cur dim
      toHi)).a.a4 = false
    else (mkSBox56 (boxPinFace cur dim toHi)).a.a4 = false ∧ (mkSBox56 (boxPinFace cur dim
      toHi)).a.a5 = false := by
  cases pin5 <;> simp only [Bool.false_eq_true, ↓reduceIte] at hi ⊢
  · exact ⟨fj_boxPinFace_a_false cur dim toHi 4 hi.1 hv, fj_boxPinFace_a_false cur dim toHi 5 hi.2
    hv⟩
  · exact ⟨fj_boxPinFace_a_false cur dim toHi 3 hi.1 hv, fj_boxPinFace_a_false cur dim toHi 4 hi.2
    hv⟩

theorem checkPhTree4_eq_direct (pin5 : Bool)
    (evs : List (SBox56 → Nat → List QR → Option J4))
    (symPairs : List (Fin 6 × Fin 6)) (cur : CBox6) (tree : LpTreeL2Plus)
    (hv : boxValidB cur.lo cur.hi = true)
    (hinact : if pin5 then (mkSBox56 cur).a.a3 = false ∧ (mkSBox56 cur).a.a4 = false
              else (mkSBox56 cur).a.a4 = false ∧ (mkSBox56 cur).a.a5 = false) :
    checkPhTree4 pin5 evs symPairs cur tree =
      checkPhTreeDirect (evs.map fun ev box t s => (ev box t s).map (j4ToSJet pin5 box.a)) symPairs
        cur tree := by
  induction tree generalizing symPairs cur with
  | k2t tags sqrts =>
    simp only [checkPhTree4, checkPhTreeDirect, checkPhLeaf4, checkPhLeafDirect, hv,
      fj_bool_casesOn_ite, ↓reduceIte, List.getElem?_map]
    cases evs[0]? with | none => rfl | some ev =>
      simp only [Option.map_some]; cases ev (mkSBox56 cur) tags sqrts with | none => rfl | some r =>
        simp only [Option.map_some]; have h := j4SlackOk_eq pin5 _ hinact (fj_w_zero_of_a_false cur)
          r; rwa [fj_bool_casesOn_ite] at h
  | quad tags sqrts =>
    simp only [checkPhTree4, checkPhTreeDirect, checkPhLeaf4, checkPhLeafDirect, hv,
      fj_bool_casesOn_ite, ↓reduceIte, List.getElem?_map]
    cases evs[0]? with | none => rfl | some ev =>
      simp only [Option.map_some]; cases ev (mkSBox56 cur) tags sqrts with | none => rfl | some r =>
        simp only [Option.map_some]; simpa only [fj_bool_casesOn_ite] using j4CheckQuadCert_eq pin5
          _ hinact r
  | dualChol tags sqrts lam =>
    simp only [checkPhTree4, checkPhTreeDirect, checkPhLeaf4, checkPhLeafDirect, hv,
      fj_bool_casesOn_ite, ↓reduceIte, List.getElem?_map]
    cases evs[0]? with | none => rfl | some ev =>
      simp only [Option.map_some]; cases ev (mkSBox56 cur) tags sqrts with | none => rfl | some r =>
        simp only [Option.map_some]; simpa only [fj_bool_casesOn_ite] using j4CheckDualChol_eq pin5
          _ hinact r lam
  | disj idx leaf _ =>
    cases leaf with
    | k2t tags sqrts =>
      simp only [checkPhTree4, checkPhTreeDirect, checkPhLeaf4, checkPhLeafDirect, hv,
        fj_bool_casesOn_ite, ↓reduceIte, List.getElem?_map]
      cases evs[idx]? with | none => rfl | some ev =>
        simp only [Option.map_some]; cases ev (mkSBox56 cur) tags sqrts with | none => rfl | some r
          =>
          simp only [Option.map_some]; have h := j4SlackOk_eq pin5 _ hinact (fj_w_zero_of_a_false
            cur) r; rwa [fj_bool_casesOn_ite] at h
    | quad tags sqrts =>
      simp only [checkPhTree4, checkPhTreeDirect, checkPhLeaf4, checkPhLeafDirect, hv,
        fj_bool_casesOn_ite, ↓reduceIte, List.getElem?_map]
      cases evs[idx]? with | none => rfl | some ev =>
        simp only [Option.map_some]; cases ev (mkSBox56 cur) tags sqrts with | none => rfl | some r
          =>
          simp only [Option.map_some]; simpa only [fj_bool_casesOn_ite] using j4CheckQuadCert_eq
            pin5 _ hinact r
    | dualChol tags sqrts lam =>
      simp only [checkPhTree4, checkPhTreeDirect, checkPhLeaf4, checkPhLeafDirect, hv,
        fj_bool_casesOn_ite, ↓reduceIte, List.getElem?_map]
      cases evs[idx]? with | none => rfl | some ev =>
        simp only [Option.map_some]; cases ev (mkSBox56 cur) tags sqrts with | none => rfl | some r
          =>
          simp only [Option.map_some]; simpa only [fj_bool_casesOn_ite] using j4CheckDualChol_eq
            pin5 _ hinact r lam
    | _ => simp [checkPhTree4, checkPhTreeDirect, checkPhLeaf4, checkPhLeafDirect]
  | bisect dim cut l r ihl ihr =>
    simp only [checkPhTree4, checkPhTreeDirect]
    by_cases hc : ((cur.lo dim).le cut && cut.le (cur.hi dim)) = true
    · obtain ⟨hc1, hc2⟩ := (Bool.and_eq_true _ _).mp hc
      have hvl : boxValidB (OxCompact.boxSplitLeft cur dim cut).lo (OxCompact.boxSplitLeft cur dim
        cut).hi = true := by
        simp only [OxCompact.boxValidB, List.all_eq_true] at hv ⊢
        intro i hi; by_cases h : i = dim; · subst h; simp [OxCompact.boxSplitLeft, hc1]
        · simpa [OxCompact.boxSplitLeft, h] using hv i hi
      have hvr : boxValidB (OxCompact.boxSplitRight cur dim cut).lo (OxCompact.boxSplitRight cur dim
        cut).hi = true := by
        simp only [OxCompact.boxValidB, List.all_eq_true] at hv ⊢
        intro i hi; by_cases h : i = dim; · subst h; simp [OxCompact.boxSplitRight, hc2]
        · simpa [OxCompact.boxSplitRight, h] using hv i hi
      simp only [hc, Bool.true_and,
        ihl symPairs _ hvl (fj_inact_splitL pin5 cur dim cut hinact ⟨hc1, hc2⟩ hv),
        ihr symPairs _ hvr (fj_inact_splitR pin5 cur dim cut hinact ⟨hc1, hc2⟩ hv)]
    · have hcf : ((cur.lo dim).le cut && cut.le (cur.hi dim)) = false := Bool.eq_false_iff.mpr hc
      simp only [hcf, Bool.false_and]
  | monoPin dim toHi tags sqrts child ih =>
    cases evs with
    | nil => simp [checkPhTree4, checkPhTreeDirect]
    | cons ev rest =>
      cases rest with
      | cons _ _ => simp [checkPhTree4, checkPhTreeDirect]
      | nil =>
        have hstep : (Bool.casesOn (boxValidB cur.lo cur.hi) false
            (let box := mkSBox56 cur; match ev box tags sqrts with | some root => j4CheckMonoDir
              pin5 box root dim toHi | none => false)) =
            checkPhMonoStepDirect (fun box t s => (ev box t s).map (j4ToSJet pin5 box.a)) cur dim
              toHi tags sqrts := by
          simp only [checkPhMonoStepDirect, hv, fj_bool_casesOn_ite, ↓reduceIte]
          cases ev (mkSBox56 cur) tags sqrts with | none => rfl | some r => exact j4CheckMonoDir_eq
            pin5 _ hinact (fj_w_zero_of_a_false cur) r dim toHi
        have hv' : boxValidB (boxPinFace cur dim toHi).lo (boxPinFace cur dim toHi).hi = true := by
          simp only [OxCompact.boxValidB, List.all_eq_true] at hv ⊢
          intro i hi; by_cases h : i = dim; · subst h; cases toHi <;> simp only [boxPinFace,
            ↓reduceIte] <;> exact (OxCompact.qrVal_le _ _).mpr le_rfl
          · simpa [boxPinFace, h] using hv i hi
        simp only [checkPhTree4, checkPhTreeDirect, List.map_cons, List.map_nil, hv,
          fj_bool_casesOn_ite, ↓reduceIte]
        cases he : ev (mkSBox56 cur) tags sqrts with
        | none => simp [checkPhMonoStepDirect, hv, he]
        | some r =>
          have hm := j4CheckMonoDir_eq pin5 (mkSBox56 cur) hinact (fj_w_zero_of_a_false cur) r dim
            toHi
          simp only [checkPhMonoStepDirect, hv, he, Option.map_some, fj_bool_casesOn_ite,
            ↓reduceIte, ← hm]
          by_cases hmd : j4CheckMonoDir pin5 (mkSBox56 cur) r dim toHi = true
          · simp only [hmd, Bool.false_eq_true, ↓reduceIte]; exact ih _ _ hv' (fj_inact_pin pin5 cur
            dim toHi hinact hv)
          · simp only [hmd, Bool.false_eq_true, ↓reduceIte]
  | concaveSplit dim tags sqrts loChild hiChild ihLo ihHi =>
    cases evs with
    | nil => simp [checkPhTree4, checkPhTreeDirect]
    | cons ev rest =>
      cases rest with
      | cons _ _ => simp [checkPhTree4, checkPhTreeDirect]
      | nil =>
        have hstep : (Bool.casesOn (boxValidB cur.lo cur.hi) false
            (let box := mkSBox56 cur; match ev box tags sqrts with | some root => j4CheckConcave
              pin5 box root dim | none => false)) =
            checkPhConcaveStepDirect (fun box t s => (ev box t s).map (j4ToSJet pin5 box.a)) cur dim
              tags sqrts := by
          simp only [checkPhConcaveStepDirect, hv, fj_bool_casesOn_ite, ↓reduceIte]
          cases ev (mkSBox56 cur) tags sqrts with | none => rfl | some r => exact j4CheckConcave_eq
            pin5 _ hinact r dim
        have hvLo : boxValidB (boxPinFace cur dim false).lo (boxPinFace cur dim false).hi = true :=
          by
          simp only [OxCompact.boxValidB, List.all_eq_true] at hv ⊢
          intro i hi; by_cases h : i = dim; · subst h; simp only [boxPinFace, ↓reduceIte]; exact
            (OxCompact.qrVal_le _ _).mpr le_rfl
          · simpa [boxPinFace, h] using hv i hi
        have hvHi : boxValidB (boxPinFace cur dim true).lo (boxPinFace cur dim true).hi = true := by
          simp only [OxCompact.boxValidB, List.all_eq_true] at hv ⊢
          intro i hi; by_cases h : i = dim; · subst h; simp only [boxPinFace, ↓reduceIte]; exact
            (OxCompact.qrVal_le _ _).mpr le_rfl
          · simpa [boxPinFace, h] using hv i hi
        simp only [checkPhTree4, checkPhTreeDirect, List.map_cons, List.map_nil, hv,
          fj_bool_casesOn_ite, ↓reduceIte]
        cases he : ev (mkSBox56 cur) tags sqrts with
        | none => simp [checkPhConcaveStepDirect, hv, he]
        | some r =>
          have hc := j4CheckConcave_eq pin5 (mkSBox56 cur) hinact r dim
          simp only [checkPhConcaveStepDirect, hv, he, Option.map_some, fj_bool_casesOn_ite,
            ↓reduceIte, ← hc]
          by_cases hcc : j4CheckConcave pin5 (mkSBox56 cur) r dim = true
          · simp only [hcc, Bool.false_eq_true, ↓reduceIte]; rw [ihLo _ _ hvLo (fj_inact_pin pin5
            cur dim false hinact hv), ihHi _ _ hvHi (fj_inact_pin pin5 cur dim true hinact hv)];
            simp only [List.map_cons, List.map_nil]
          · simp only [hcc, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil]
  | symPrune _ _ => rfl
  | guardPrune => rfl

/-! ## Common 4D Analytic Geometry Soundness & Public Wrappers -/

private theorem j4_geom_sound (pin5 : Bool) {b : CBox6} (hb : V2Sound.SBoxOk (mkSBox56 b) b)
    (hinact : if pin5 then (mkSBox56 b).a.a3 = false ∧ (mkSBox56 b).a.a4 = false
              else (mkSBox56 b).a.a4 = false ∧ (mkSBox56 b).a.a5 = false)
    {tags : Nat} {s0 s1 s2 s3 : QR} {delta eA2 d4_0 d4_1 d4_2 sqrtD invEA2 dih0 dih1 dih2 : J4}
    (hsq : j4Sqrt (mkSBox56 b).w.w0 (mkSBox56 b).w.w1 (mkSBox56 b).w.w2 (Bool.casesOn pin5 (mkSBox56
      b).w.w3 (mkSBox56 b).w.w5) s0 s1 s2 s3 delta = some sqrtD)
    (hinv : j4InvPos (mkSBox56 b).w.w0 (mkSBox56 b).w.w1 (mkSBox56 b).w.w2 (Bool.casesOn pin5
      (mkSBox56 b).w.w3 (mkSBox56 b).w.w5) eA2 = some invEA2)
    (hd0 : j4DihAnalytic (mkSBox56 b).w.w0 (mkSBox56 b).w.w1 (mkSBox56 b).w.w2 (Bool.casesOn pin5
      (mkSBox56 b).w.w3 (mkSBox56 b).w.w5) (tags % 4) d4_0
      (j4MulAff0 (mkSBox56 b).w.w0 (mkSBox56 b).w.w1 (mkSBox56 b).w.w2 (Bool.casesOn pin5 (mkSBox56
        b).w.w3 (mkSBox56 b).w.w5) (mkSBox56 b).c.c0 siOne56 (j4MulK sqrtD phSiTwo)) = some dih0)
    (hd1 : j4DihAnalytic (mkSBox56 b).w.w0 (mkSBox56 b).w.w1 (mkSBox56 b).w.w2 (Bool.casesOn pin5
      (mkSBox56 b).w.w3 (mkSBox56 b).w.w5) ((tags / 4) % 4) d4_1
      (j4MulAff1 (mkSBox56 b).w.w0 (mkSBox56 b).w.w1 (mkSBox56 b).w.w2 (Bool.casesOn pin5 (mkSBox56
        b).w.w3 (mkSBox56 b).w.w5) (mkSBox56 b).c.c1 siOne56 (j4MulK sqrtD phSiTwo)) = some dih1)
    (hd2 : j4DihAnalytic (mkSBox56 b).w.w0 (mkSBox56 b).w.w1 (mkSBox56 b).w.w2 (Bool.casesOn pin5
      (mkSBox56 b).w.w3 (mkSBox56 b).w.w5) ((tags / 16) % 4) d4_2
      (j4MulAff2 (mkSBox56 b).w.w0 (mkSBox56 b).w.w1 (mkSBox56 b).w.w2 (Bool.casesOn pin5 (mkSBox56
        b).w.w3 (mkSBox56 b).w.w5) (mkSBox56 b).c.c2 siOne56 (j4MulK sqrtD phSiTwo)) = some dih2)
    (hDel : V2Sound.SActiveEncl (mkSBox56 b) b AnalyticTetra56Sound.tDeltaY (j4ToSJet pin5 (mkSBox56
      b).a delta))
    (hEA2 : V2Sound.SActiveEncl (mkSBox56 b) b AnalyticTetra56Sound.tEulerA2Y (j4ToSJet pin5
      (mkSBox56 b).a eA2))
    (hD4_0 : V2Sound.SActiveEncl (mkSBox56 b) b AnalyticTetra56Sound.tD4_0Y (j4ToSJet pin5 (mkSBox56
      b).a d4_0))
    (hD4_1 : V2Sound.SActiveEncl (mkSBox56 b) b AnalyticTetra56Sound.tD4_1Y (j4ToSJet pin5 (mkSBox56
      b).a d4_1))
    (hD4_2 : V2Sound.SActiveEncl (mkSBox56 b) b AnalyticTetra56Sound.tD4_2Y (j4ToSJet pin5 (mkSBox56
      b).a d4_2)) :
    let box := mkSBox56 b
    let w3 := Bool.casesOn pin5 box.w.w3 box.w.w5
    let sol := j4MulK (j4Atan box.w.w0 box.w.w1 box.w.w2 w3 (j4Mul box.w.w0 box.w.w1 box.w.w2 w3
      sqrtD invEA2)) phSiTwo
    ∃ (fSol fD0 fD1 fD2 : (Fin 6 → ℝ) → ℝ),
      V2Sound.SActiveEncl box b fSol (j4ToSJet pin5 box.a sol) ∧
      V2Sound.SActiveEncl box b fD0 (j4ToSJet pin5 box.a dih0) ∧
      V2Sound.SActiveEncl box b fD1 (j4ToSJet pin5 box.a dih1) ∧
      V2Sound.SActiveEncl box b fD2 (j4ToSJet pin5 box.a dih2) ∧
      (∀ x, V2Sound.boxMemV2 b x → 0 < AnalyticTetra56Sound.tDeltaY x) ∧
      (∀ x, V2Sound.boxMemV2 b x → fSol x = Real.arctan (Real.sqrt (AnalyticTetra56Sound.tDeltaY x)
        * (AnalyticTetra56Sound.tEulerA2Y x)⁻¹) * 2) ∧
      (∀ x, V2Sound.boxMemV2 b x → fD0 x = Real.pi / 2 + Real.arctan (-(AnalyticTetra56Sound.tD4_0Y
        x) * (x 0 * (Real.sqrt (AnalyticTetra56Sound.tDeltaY x) * 2))⁻¹)) ∧
      (∀ x, V2Sound.boxMemV2 b x → fD1 x = Real.pi / 2 + Real.arctan (-(AnalyticTetra56Sound.tD4_1Y
        x) * (x 1 * (Real.sqrt (AnalyticTetra56Sound.tDeltaY x) * 2))⁻¹)) ∧
      (∀ x, V2Sound.boxMemV2 b x → fD2 x = Real.pi / 2 + Real.arctan (-(AnalyticTetra56Sound.tD4_2Y
        x) * (x 2 * (Real.sqrt (AnalyticTetra56Sound.tDeltaY x) * 2))⁻¹)) := by
  intro box w3 sol
  have haw := fj_w_zero_of_a_false b
  obtain ⟨Rsq, hRsq, hEqSq⟩ := j4_eqOn_sqrt pin5 box hinact haw hsq
  obtain ⟨hDelPos, hSD_R⟩ := V2Sound.sActiveEncl_sqrt hb hDel (sSqrtJet56K_eq box s0 s1 s2 s3 _ ▸
    hRsq)
  have hSD := sActiveEncl_of_eqOn (j4ToSJet_isFull _ _ _) (j4ToSJet_hess_rows _ _ hinact _) hEqSq
    hSD_R
  have h2SD := sActiveEncl_of_eqOn (j4ToSJet_isFull _ _ _) (j4ToSJet_hess_rows _ _ hinact _)
    (j4_eqOn_mulK pin5 box.a hinact sqrtD phSiTwo) (by rw [sMulJetK56K_eq]; exact
      V2Sound.sActiveEncl_mulK hb hSD (V2Sound.sActiveEncl_const 2 fj_siMem_two))
  obtain ⟨Rinv, hRinv, hEqInv⟩ := j4_eqOn_invPos pin5 box hinact haw hinv
  have hInv := sActiveEncl_of_eqOn (j4ToSJet_isFull _ _ _) (j4ToSJet_hess_rows _ _ hinact _) hEqInv
    (V2Sound.sActiveEncl_inv hb hEA2 (by rwa [sInvJet56K_eq] at hRinv)).2
  have hProd := sActiveEncl_of_eqOn (j4ToSJet_isFull _ _ _) (j4ToSJet_hess_rows _ _ hinact _)
    (j4_eqOn_mul pin5 box hinact haw sqrtD invEA2) (by rw [sMulJetS56K_eq]; exact
      V2Sound.sActiveEncl_mulS hb hSD hInv)
  obtain ⟨Rat, hRat, hEqAt⟩ := j4_eqOn_atan pin5 box hinact haw (j4Mul box.w.w0 box.w.w1 box.w.w2 w3
    sqrtD invEA2)
  have hAt := sActiveEncl_of_eqOn (j4ToSJet_isFull _ _ _) (j4ToSJet_hess_rows _ _ hinact _) hEqAt
    (V2Sound.sActiveEncl_atan hb hProd (by rwa [sAtanJet56K_eq] at hRat))
  have hSol := sActiveEncl_of_eqOn (j4ToSJet_isFull _ _ _) (j4ToSJet_hess_rows _ _ hinact _)
    (j4_eqOn_mulK pin5 box.a hinact _ phSiTwo) (by rw [sMulJetK56K_eq]; exact
      V2Sound.sActiveEncl_mulK hb hAt (V2Sound.sActiveEncl_const 2 fj_siMem_two))
  have hDih_sound : ∀ (tag : Nat) {fd4 fDen : (Fin 6 → ℝ) → ℝ} {d4 den res : J4},
      V2Sound.SActiveEncl box b fd4 (j4ToSJet pin5 box.a d4) →
      V2Sound.SActiveEncl box b fDen (j4ToSJet pin5 box.a den) →
      j4DihAnalytic box.w.w0 box.w.w1 box.w.w2 w3 tag d4 den = some res →
      ∃ f, V2Sound.SActiveEncl box b f (j4ToSJet pin5 box.a res) ∧
        ∀ x, V2Sound.boxMemV2 b x → f x = Real.pi / 2 + Real.arctan (-(fd4 x) * (fDen x)⁻¹) := by
    intro tag fd4 fDen d4 den res hD4 hDen hdih
    unfold j4DihAnalytic at hdih
    cases hdi : j4InvPos box.w.w0 box.w.w1 box.w.w2 w3 den with
    | none => simp [hdi] at hdih
    | some invDen =>
      simp [hdi] at hdih
      obtain ⟨Ri, hRi, hEqI⟩ := j4_eqOn_invPos pin5 box hinact haw hdi
      have hInvD := sActiveEncl_of_eqOn (j4ToSJet_isFull _ _ _) (j4ToSJet_hess_rows _ _ hinact _)
        hEqI
        (V2Sound.sActiveEncl_inv hb hDen (by rwa [sInvJet56K_eq] at hRi)).2
      have hNegD := sActiveEncl_of_eqOn (j4ToSJet_isFull _ _ _) (j4ToSJet_hess_rows _ _ hinact _)
        (j4_eqOn_neg pin5 box.a hinact d4) (by rw [sSubJet56K_eq]; exact V2Sound.sActiveEncl_sub hb
          (V2Sound.sActiveEncl_const 0 V2Sound.siMem_zero) hD4)
      set t := j4Mul box.w.w0 box.w.w1 box.w.w2 w3 (j4Neg d4) invDen
      have hT := sActiveEncl_of_eqOn (j4ToSJet_isFull _ _ _) (j4ToSJet_hess_rows _ _ hinact _)
        (j4_eqOn_mul pin5 box hinact haw (j4Neg d4) invDen) (by rw [sMulJetS56K_eq]; exact
          V2Sound.sActiveEncl_mulS hb hNegD hInvD)
      have hTeq : ∀ x, (0 - fd4 x) * (fDen x)⁻¹ = -(fd4 x) * (fDen x)⁻¹ := fun _ => by ring
      by_cases ht0 : Nat.beq tag 0 = true
      · simp [ht0] at hdih; subst hdih
        obtain ⟨Ra, hRa, hEqA⟩ := j4_eqOn_atan pin5 box hinact haw t
        have hA := sActiveEncl_of_eqOn (j4ToSJet_isFull _ _ _) (j4ToSJet_hess_rows _ _ hinact _)
          hEqA
          (V2Sound.sActiveEncl_atan hb hT (by rwa [sAtanJet56K_eq] at hRa))
        have hAdd := sActiveEncl_of_eqOn (j4ToSJet_isFull _ _ _) (j4ToSJet_hess_rows _ _ hinact _)
          (j4_eqOn_addK pin5 box.a hinact _ phSiPi2) (by rw [sAddJet56K_eq]; exact
            V2Sound.sActiveEncl_add hb hA (V2Sound.sActiveEncl_const _ ph_siMem_pi2))
        exact ⟨_, hAdd, fun x _ => by rw [hTeq]; ring⟩
      · have ht0f : Nat.beq tag 0 = false := Bool.eq_false_iff.mpr ht0
        simp only [ht0f, fj_bool_casesOn_ite, Bool.false_eq_true, ↓reduceIte] at hdih
        by_cases ht1 : Nat.beq tag 1 = true
        · simp only [ht1, ↓reduceIte] at hdih
          cases h1m : j4InvPos box.w.w0 box.w.w1 box.w.w2 w3 (j4AddK (j4Neg t) siOne56) with
          | none => simp [h1m] at hdih
          | some inv1mt =>
            simp [h1m] at hdih; subst hdih
            have hNegT := sActiveEncl_of_eqOn (j4ToSJet_isFull _ _ _) (j4ToSJet_hess_rows _ _ hinact
              _)
              (j4_eqOn_neg pin5 box.a hinact t) (by rw [sSubJet56K_eq]; exact
                V2Sound.sActiveEncl_sub hb (V2Sound.sActiveEncl_const 0 V2Sound.siMem_zero) hT)
            have h1mt := sActiveEncl_of_eqOn (j4ToSJet_isFull _ _ _) (j4ToSJet_hess_rows _ _ hinact
              _)
              (j4_eqOn_addK pin5 box.a hinact (j4Neg t) siOne56) (by rw [sAddJet56K_eq]; exact
                V2Sound.sActiveEncl_add hb hNegT (V2Sound.sActiveEncl_const 1 V2Sound.siMem_one))
            obtain ⟨Ri1, hRi1, hEqI1⟩ := j4_eqOn_invPos pin5 box hinact haw h1m
            obtain ⟨hpos1, hInv1_R⟩ := V2Sound.sActiveEncl_inv hb h1mt (by rwa [sInvJet56K_eq] at
              hRi1)
            have hInv1 := sActiveEncl_of_eqOn (j4ToSJet_isFull _ _ _) (j4ToSJet_hess_rows _ _ hinact
              _) hEqI1 hInv1_R
            have htp1 := sActiveEncl_of_eqOn (j4ToSJet_isFull _ _ _) (j4ToSJet_hess_rows _ _ hinact
              _)
              (j4_eqOn_addK pin5 box.a hinact t siOne56) (by rw [sAddJet56K_eq]; exact
                V2Sound.sActiveEncl_add hb hT (V2Sound.sActiveEncl_const 1 V2Sound.siMem_one))
            have hArg := sActiveEncl_of_eqOn (j4ToSJet_isFull _ _ _) (j4ToSJet_hess_rows _ _ hinact
              _)
              (j4_eqOn_mul pin5 box hinact haw _ inv1mt) (by rw [sMulJetS56K_eq]; exact
                V2Sound.sActiveEncl_mulS hb htp1 hInv1)
            obtain ⟨Ra, hRa, hEqA⟩ := j4_eqOn_atan pin5 box hinact haw _
            have hA := sActiveEncl_of_eqOn (j4ToSJet_isFull _ _ _) (j4ToSJet_hess_rows _ _ hinact _)
              hEqA
              (V2Sound.sActiveEncl_atan hb hArg (by rwa [sAtanJet56K_eq] at hRa))
            have hAdd := sActiveEncl_of_eqOn (j4ToSJet_isFull _ _ _) (j4ToSJet_hess_rows _ _ hinact
              _)
              (j4_eqOn_addK pin5 box.a hinact _ phSiPi4) (by rw [sAddJet56K_eq]; exact
                V2Sound.sActiveEncl_add hb hA (V2Sound.sActiveEncl_const _ ph_siMem_pi4))
            refine ⟨_, hAdd, fun x hx => ?_⟩
            have hp : (0 - fd4 x) * (fDen x)⁻¹ < 1 := by have := hpos1 rfl x hx; linarith
            rw [show (0 - (0 - fd4 x) * (fDen x)⁻¹ + 1)⁻¹ = (1 - (0 - fd4 x) * (fDen x)⁻¹)⁻¹ by
              ring_nf,
              add_comm (Real.arctan _), fj_arctan_shift_lo hp, hTeq]
        · have ht1f : Nat.beq tag 1 = false := Bool.eq_false_iff.mpr ht1
          simp only [ht1f, Bool.false_eq_true, ↓reduceIte] at hdih
          cases h1p : j4InvPos box.w.w0 box.w.w1 box.w.w2 w3 (j4AddK t siOne56) with
          | none => simp [h1p] at hdih
          | some invtp1 =>
            simp [h1p] at hdih; subst hdih
            have htp1 := sActiveEncl_of_eqOn (j4ToSJet_isFull _ _ _) (j4ToSJet_hess_rows _ _ hinact
              _)
              (j4_eqOn_addK pin5 box.a hinact t siOne56) (by rw [sAddJet56K_eq]; exact
                V2Sound.sActiveEncl_add hb hT (V2Sound.sActiveEncl_const 1 V2Sound.siMem_one))
            obtain ⟨Ri1, hRi1, hEqI1⟩ := j4_eqOn_invPos pin5 box hinact haw h1p
            obtain ⟨hpos1, hInv1_R⟩ := V2Sound.sActiveEncl_inv hb htp1 (by rwa [sInvJet56K_eq] at
              hRi1)
            have hInv1 := sActiveEncl_of_eqOn (j4ToSJet_isFull _ _ _) (j4ToSJet_hess_rows _ _ hinact
              _) hEqI1 hInv1_R
            have htm1 := sActiveEncl_of_eqOn (j4ToSJet_isFull _ _ _) (j4ToSJet_hess_rows _ _ hinact
              _)
              (j4_eqOn_addK pin5 box.a hinact t (siNegK siOne56))
              (by rw [sAddJet56K_eq]; exact V2Sound.sActiveEncl_add hb hT (V2Sound.sActiveEncl_const
                (-1) (by rw [siNegK_eq]; exact V2Sound.siMem_neg V2Sound.siMem_one)))
            have hArg := sActiveEncl_of_eqOn (j4ToSJet_isFull _ _ _) (j4ToSJet_hess_rows _ _ hinact
              _)
              (j4_eqOn_mul pin5 box hinact haw _ invtp1) (by rw [sMulJetS56K_eq]; exact
                V2Sound.sActiveEncl_mulS hb htm1 hInv1)
            obtain ⟨Ra, hRa, hEqA⟩ := j4_eqOn_atan pin5 box hinact haw _
            have hA := sActiveEncl_of_eqOn (j4ToSJet_isFull _ _ _) (j4ToSJet_hess_rows _ _ hinact _)
              hEqA
              (V2Sound.sActiveEncl_atan hb hArg (by rwa [sAtanJet56K_eq] at hRa))
            have hAdd := sActiveEncl_of_eqOn (j4ToSJet_isFull _ _ _) (j4ToSJet_hess_rows _ _ hinact
              _)
              (j4_eqOn_addK pin5 box.a hinact _ phSiThreePi4) (by rw [sAddJet56K_eq]; exact
                V2Sound.sActiveEncl_add hb hA (V2Sound.sActiveEncl_const _ ph_siMem_threePi4))
            refine ⟨_, hAdd, fun x hx => ?_⟩
            have hp : -1 < (0 - fd4 x) * (fDen x)⁻¹ := by have := hpos1 rfl x hx; linarith
            rw [show (0 - fd4 x) * (fDen x)⁻¹ + -1 = (0 - fd4 x) * (fDen x)⁻¹ - 1 by ring,
              add_comm (Real.arctan _), fj_arctan_shift_hi hp, hTeq]
  have hDen0 := sActiveEncl_of_eqOn (j4ToSJet_isFull _ _ _) (j4ToSJet_hess_rows _ _ hinact _)
    (j4_eqOn_mulAff0 pin5 box hinact haw box.c.c0 siOne56 (j4MulK sqrtD phSiTwo))
    (by rw [AnalyticTetra56Sound.tetraMulAff0K_eq]; exact V2Sound.sActiveEncl_mulS hb
      (fj_linCoord_encl hb 0) h2SD)
  have hDen1 := sActiveEncl_of_eqOn (j4ToSJet_isFull _ _ _) (j4ToSJet_hess_rows _ _ hinact _)
    (j4_eqOn_mulAff1 pin5 box hinact haw box.c.c1 siOne56 (j4MulK sqrtD phSiTwo))
    (by rw [AnalyticTetra56Sound.tetraMulAff1K_eq]; exact V2Sound.sActiveEncl_mulS hb
      (fj_linCoord_encl hb 1) h2SD)
  have hDen2 := sActiveEncl_of_eqOn (j4ToSJet_isFull _ _ _) (j4ToSJet_hess_rows _ _ hinact _)
    (j4_eqOn_mulAff2 pin5 box hinact haw box.c.c2 siOne56 (j4MulK sqrtD phSiTwo))
    (by rw [AnalyticTetra56Sound.tetraMulAff2K_eq]; exact V2Sound.sActiveEncl_mulS hb
      (fj_linCoord_encl hb 2) h2SD)
  obtain ⟨fD0, hFD0, hD0_eq⟩ := hDih_sound (tags % 4) hD4_0 hDen0 hd0
  obtain ⟨fD1, hFD1, hD1_eq⟩ := hDih_sound ((tags / 4) % 4) hD4_1 hDen1 hd1
  obtain ⟨fD2, hFD2, hD2_eq⟩ := hDih_sound ((tags / 16) % 4) hD4_2 hDen2 hd2
  exact ⟨_, fD0, fD1, fD2, hSol, hFD0, hFD1, hFD2, hDelPos, fun _ _ => rfl, hD0_eq, hD1_eq, hD2_eq⟩

theorem checkPhTree4_single_sound (pin5 : Bool) {root : CBox6}
    {ev : SBox56 → Nat → List OxI.QR → Option J4} {F : (Fin 6 → ℝ) → ℝ}
    (hinact : if pin5 then (mkSBox56 root).a.a3 = false ∧ (mkSBox56 root).a.a4 = false
              else (mkSBox56 root).a.a4 = false ∧ (mkSBox56 root).a.a5 = false)
    (hsp : PhDirectSpec root (fun box t s => (ev box t s).map (j4ToSJet pin5 box.a)) F)
    (symPairs : List (Fin 6 × Fin 6)) (tree : LpTreeL2Plus)
    (hchk : checkPhTree4 pin5 [ev] symPairs root tree = true) :
    ∀ x, (tBox root).mem x → (∀ p ∈ symPairs, x p.1 ≤ x p.2) → 0 < F x := by
  intro x hx hsym
  obtain ⟨G, hG, hpos⟩ := fj_checkPhTree_sound_of_eq (evs := [ev]) (Fs := [F]) rfl
    (fun idx e he => by cases idx with | zero => simp at he; subst he; exact ⟨F, rfl, hsp⟩ | succ _
      => simp at he)
    symPairs tree hchk (checkPhTree4_eq_direct pin5 [ev] symPairs root tree (fj_boxValidB_of_mem hx)
      hinact) x hx hsym
  simp only [List.mem_singleton] at hG; subst hG; exact hpos

/-- Soundness for `evPh4Ear` (`1AEar`, `1AEarDiag`: `pin5 = false`, `a4 = a5 = false`). -/
theorem euler4_1AEar_pos_j4 (c0 : OxI.QR) (c0Eff : SI)
    (hc0 : V2Sound.siMem c0Eff ((qrToQ c0 : ℝ) - sol0))
    (root : CBox6) (ha4 : (mkSBox56 root).a.a4 = false) (ha5 : (mkSBox56 root).a.a5 = false)
    (symPairs : List (Fin 6 × Fin 6)) (tree : LpTreeL2Plus)
    (hpos : ∀ x, (tBox root).mem x → ∀ i : Fin 6, 0 < x i)
    (hu1 : ∀ x, (tBox root).mem x → 0 < upsX (x 0 * x 0) (x 1 * x 1) (x 5 * x 5))
    (hu2 : ∀ x, (tBox root).mem x → 0 < upsX (x 1 * x 1) (x 2 * x 2) (x 3 * x 3))
    (hu3 : ∀ x, (tBox root).mem x → 0 < upsX (x 0 * x 0) (x 2 * x 2) (x 4 * x 4))
    (hea : ∀ x, (tBox root).mem x → 0 < twoEulerAY (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))
    (hchk : checkPhTree4 false [evPh4Ear c0Eff] symPairs root tree = true) :
    ∀ x, (tBox root).mem x → (∀ p ∈ symPairs, x p.1 ≤ x p.2) →
      0 < taum (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) + (qrToQ c0 : ℝ) := by
  have hsp : PhDirectSpec root (fun box t s => (evPh4Ear c0Eff box t s).map (j4ToSJet false box.a))
      (fun y => taum (y 0) (y 1) (y 2) (y 3) (y 4) (y 5) + (qrToQ c0 : ℝ)) := by
    refine ⟨fun cur tags sqrts R hv hsub hev => ?_⟩
    have hb := V2Sound.mkSBox56_ok hv
    have ha4c : (mkSBox56 cur).a.a4 = false := fj_a_false_of_sub 4 hv hsub ha4
    have ha5c : (mkSBox56 cur).a.a5 = false := fj_a_false_of_sub 5 hv hsub ha5
    have hin : if false then (mkSBox56 cur).a.a3 = false ∧ (mkSBox56 cur).a.a4 = false
               else (mkSBox56 cur).a.a4 = false ∧ (mkSBox56 cur).a.a5 = false := ⟨ha4c, ha5c⟩
    have haw := fj_w_zero_of_a_false cur
    set box := mkSBox56 cur
    match sqrts with
    | [s0, s1, s2, s3] =>
      unfold evPh4Ear mkJ4Ear at hev; dsimp only at hev
      simp only [fj_option_casesOn_match] at hev
      split at hev; · cases hev
      rename_i sqrtD hsq
      split at hev; · cases hev
      rename_i invEA2 hinv
      split at hev; · cases hev
      rename_i dih0 hd0
      split at hev; · cases hev
      rename_i dih1 hd1
      split at hev; · cases hev
      rename_i dih2 hd2
      simp only [Option.map_some, Option.some.injEq] at hev
      subst hev
      have hDel0 := AnalyticTetra56Sound.mkTetraPre56_delta_encl hb
      have hEA20 := AnalyticTetra56Sound.mkEulerA2Jet56_encl hb
      have hD4_00 := AnalyticTetra56Sound.mkD4Jet0_encl hb
      have hD4_10 := AnalyticTetra56Sound.mkD4Jet1_encl hb
      have hD4_20 := AnalyticTetra56Sound.mkD4Jet2_encl hb
      obtain ⟨fSol, fD0, fD1, fD2, hSol, hD0, hD1, hD2, hDelPos, hSolEq, hD0Eq, hD1Eq, hD2Eq⟩ :=
        j4_geom_sound false hb hin hsq hinv hd0 hd1 hd2
          (sActiveEncl_of_eqOn (Y := (mkTetraPre56 box).delta) (j4ToSJet_isFull _ _ _)
            (j4ToSJet_hess_rows _ _ hin _)
            ⟨rfl, fun i hi => by dsimp only [box] at hi ha4c ha5c ⊢; fin_cases i <;> (simp only
              [SBoxA.get, ha4c, ha5c] at hi; first | exact Bool.noConfusion hi | (dsimp only
              [j4ToSJet, mkTetraPre56, SJet56.getG, SVec6.get]; try simp only [hi, ha4c, ha5c,
              ↓reduceIte, Bool.false_eq_true, fj_bool_casesOn_ite])),
                  fun i j hi hj => by dsimp only [box] at hi hj ha4c ha5c ⊢; fin_cases i <;>
                    fin_cases j <;> (simp only [SBoxA.get, ha4c, ha5c] at hi hj; first | exact
                    Bool.noConfusion hi | exact Bool.noConfusion hj | (dsimp only [j4ToSJet,
                    mkTetraPre56, SJet56.getE, SHess6.get]; simp only [Option.getD_some, hi, hj,
                    ha4c, ha5c, Bool.true_and, Bool.and_true, ↓reduceIte, Bool.false_eq_true,
                    fj_bool_casesOn_ite]))⟩
            hDel0)
          (sActiveEncl_of_eqOn (Y := mkEulerA2Jet56 box.a (mkTetraPre56 box)) (j4ToSJet_isFull _ _
            _) (j4ToSJet_hess_rows _ _ hin _)
            ⟨rfl, fun i hi => by dsimp only [box] at hi ha4c ha5c ⊢; fin_cases i <;> (simp only
              [SBoxA.get, ha4c, ha5c] at hi; first | exact Bool.noConfusion hi | (dsimp only
              [j4ToSJet, mkEulerA2Jet56, mkTetraPre56, SJet56.getG, SVec6.get]; try simp only [hi,
              ha4c, ha5c, ↓reduceIte, Bool.false_eq_true, fj_bool_casesOn_ite])),
                  fun i j hi hj => by dsimp only [box] at hi hj ha4c ha5c ⊢; fin_cases i <;>
                    fin_cases j <;> (simp only [SBoxA.get, ha4c, ha5c] at hi hj; first | exact
                    Bool.noConfusion hi | exact Bool.noConfusion hj | (dsimp only [j4ToSJet,
                    mkEulerA2Jet56, mkTetraPre56, SJet56.getE, SHess6.get]; simp only
                    [Option.getD_some, hi, hj, ha4c, ha5c, Bool.true_and, Bool.and_true, ↓reduceIte,
                    Bool.false_eq_true, fj_bool_casesOn_ite]))⟩
            hEA20)
          (sActiveEncl_of_eqOn (Y := mkD4Jet0 box.a (mkTetraPre56 box)) (j4ToSJet_isFull _ _ _)
            (j4ToSJet_hess_rows _ _ hin _)
            ⟨rfl, fun i hi => by dsimp only [box] at hi ha4c ha5c ⊢; fin_cases i <;> (simp only
              [SBoxA.get, ha4c, ha5c] at hi; first | exact Bool.noConfusion hi | (dsimp only
              [j4ToSJet, mkD4Jet0, mkTetraPre56, SJet56.getG, SVec6.get]; try simp only [hi, ha4c,
              ha5c, ↓reduceIte, Bool.false_eq_true, fj_bool_casesOn_ite])),
                  fun i j hi hj => by dsimp only [box] at hi hj ha4c ha5c ⊢; fin_cases i <;>
                    fin_cases j <;> (simp only [SBoxA.get, ha4c, ha5c] at hi hj; first | exact
                    Bool.noConfusion hi | exact Bool.noConfusion hj | (dsimp only [j4ToSJet,
                    mkD4Jet0, mkTetraPre56, SJet56.getE, SHess6.get]; simp only [Option.getD_some,
                    hi, hj, ha4c, ha5c, Bool.true_and, Bool.and_true, ↓reduceIte,
                    Bool.false_eq_true, fj_bool_casesOn_ite]))⟩
            hD4_00)
          (sActiveEncl_of_eqOn (Y := mkD4Jet1 box.a (mkTetraPre56 box)) (j4ToSJet_isFull _ _ _)
            (j4ToSJet_hess_rows _ _ hin _)
            ⟨rfl, fun i hi => by dsimp only [box] at hi ha4c ha5c ⊢; fin_cases i <;> (simp only
              [SBoxA.get, ha4c, ha5c] at hi; first | exact Bool.noConfusion hi | (dsimp only
              [j4ToSJet, mkD4Jet1, mkTetraPre56, SJet56.getG, SVec6.get]; try simp only [hi, ha4c,
              ha5c, ↓reduceIte, Bool.false_eq_true, fj_bool_casesOn_ite])),
                  fun i j hi hj => by dsimp only [box] at hi hj ha4c ha5c ⊢; fin_cases i <;>
                    fin_cases j <;> (simp only [SBoxA.get, ha4c, ha5c] at hi hj; first | exact
                    Bool.noConfusion hi | exact Bool.noConfusion hj | (dsimp only [j4ToSJet,
                    mkD4Jet1, mkTetraPre56, SJet56.getE, SHess6.get]; simp only [Option.getD_some,
                    hi, hj, ha4c, ha5c, Bool.true_and, Bool.and_true, ↓reduceIte,
                    Bool.false_eq_true, fj_bool_casesOn_ite]))⟩
            hD4_10)
          (sActiveEncl_of_eqOn (Y := mkD4Jet2 box.a (mkTetraPre56 box)) (j4ToSJet_isFull _ _ _)
            (j4ToSJet_hess_rows _ _ hin _)
            ⟨rfl, fun i hi => by dsimp only [box] at hi ha4c ha5c ⊢; fin_cases i <;> (simp only
              [SBoxA.get, ha4c, ha5c] at hi; first | exact Bool.noConfusion hi | (dsimp only
              [j4ToSJet, mkD4Jet2, mkTetraPre56, SJet56.getG, SVec6.get]; try simp only [hi, ha4c,
              ha5c, ↓reduceIte, Bool.false_eq_true, fj_bool_casesOn_ite])),
                  fun i j hi hj => by dsimp only [box] at hi hj ha4c ha5c ⊢; fin_cases i <;>
                    fin_cases j <;> (simp only [SBoxA.get, ha4c, ha5c] at hi hj; first | exact
                    Bool.noConfusion hi | exact Bool.noConfusion hj | (dsimp only [j4ToSJet,
                    mkD4Jet2, mkTetraPre56, SJet56.getE, SHess6.get]; simp only [Option.getD_some,
                    hi, hj, ha4c, ha5c, Bool.true_and, Bool.and_true, ↓reduceIte,
                    Bool.false_eq_true, fj_bool_casesOn_ite]))⟩
            hD4_20)
      have hw0 := fj_linAff0_encl (b := cur) ((25 / 13 : ℝ) * const1) 0 ph_siMem_rhoSlope
        (by simpa [zero_add] using V2Sound.siMem_mul56 (V2Sound.siMem_sub (hb.c_mem 0) fj_siMem_two)
          ph_siMem_rhoSlope)
      have hw1 := fj_linAff1_encl (b := cur) ((25 / 13 : ℝ) * const1) 0 ph_siMem_rhoSlope
        (by simpa [zero_add] using V2Sound.siMem_mul56 (V2Sound.siMem_sub (hb.c_mem 1) fj_siMem_two)
          ph_siMem_rhoSlope)
      have hw2 := fj_linAff2_encl (b := cur) ((25 / 13 : ℝ) * const1) 0 ph_siMem_rhoSlope
        (by simpa [zero_add] using V2Sound.siMem_mul56 (V2Sound.siMem_sub (hb.c_mem 2) fj_siMem_two)
          ph_siMem_rhoSlope)
      have hwd0 := sActiveEncl_of_eqOn (j4ToSJet_isFull _ _ _) (j4ToSJet_hess_rows _ _ hin _)
        (j4_eqOn_mulAff0 false box hin haw _ _ _) (by rw [AnalyticTetra56Sound.tetraMulAff0K_eq];
          exact V2Sound.sActiveEncl_mulS hb hw0 hD0)
      have hwd1 := sActiveEncl_of_eqOn (j4ToSJet_isFull _ _ _) (j4ToSJet_hess_rows _ _ hin _)
        (j4_eqOn_mulAff1 false box hin haw _ _ _) (by rw [AnalyticTetra56Sound.tetraMulAff1K_eq];
          exact V2Sound.sActiveEncl_mulS hb hw1 hD1)
      have hwd2 := sActiveEncl_of_eqOn (j4ToSJet_isFull _ _ _) (j4ToSJet_hess_rows _ _ hin _)
        (j4_eqOn_mulAff2 false box hin haw _ _ _) (by rw [AnalyticTetra56Sound.tetraMulAff2K_eq];
          exact V2Sound.sActiveEncl_mulS hb hw2 hD2)
      have h12 := sActiveEncl_of_eqOn (j4ToSJet_isFull _ _ _) (j4ToSJet_hess_rows _ _ hin _)
        (j4_eqOn_add false box.a hin _ _) (by rw [sAddJet56K_eq]; exact V2Sound.sActiveEncl_add hb
          hwd0 hwd1)
      have h123 := sActiveEncl_of_eqOn (j4ToSJet_isFull _ _ _) (j4ToSJet_hess_rows _ _ hin _)
        (j4_eqOn_add false box.a hin _ _) (by rw [sAddJet56K_eq]; exact V2Sound.sActiveEncl_add hb
          h12 hwd2)
      have hmain := sActiveEncl_of_eqOn (j4ToSJet_isFull _ _ _) (j4ToSJet_hess_rows _ _ hin _)
        (j4_eqOn_add false box.a hin _ _) (by rw [sAddJet56K_eq]; exact V2Sound.sActiveEncl_add hb
          hSol h123)
      have hfin := sActiveEncl_of_eqOn (j4ToSJet_isFull _ _ _) (j4ToSJet_hess_rows _ _ hin _)
        (j4_eqOn_addK false box.a hin _ c0Eff) (by rw [sAddJet56K_eq]; exact V2Sound.sActiveEncl_add
          hb hmain (V2Sound.sActiveEncl_const _ hc0))
      refine ⟨_, by simpa only [← siAddK_eq, ← siMul56K_eq, ← siSubK_eq, show box.c.get 0 = box.c.c0
        from rfl, show box.c.get 1 = box.c.c1 from rfl, show box.c.get 2 = box.c.c2 from rfl] using
        hfin, fun y hy => ?_⟩
      have hys := hsub y hy
      obtain ⟨hd0', hd1', hd2'⟩ := fj_dih_sol_eq (hpos y hys) (hDelPos y hy)
      have hs' := fj_sol_eq_of_geom (hpos y hys) (hu1 y hys) (hu2 y hys) (hu3 y hys) (hea y hys)
        (hDelPos y hy)
      have hsol_def : solY (y 0) (y 1) (y 2) (y 3) (y 4) (y 5) =
          dihY (y 0) (y 1) (y 2) (y 3) (y 4) (y 5) +
          dihY (y 1) (y 2) (y 0) (y 4) (y 5) (y 3) +
          dihY (y 2) (y 0) (y 1) (y 5) (y 3) (y 4) - Real.pi := by unfold solY; ring
      have htau := taum_eq_rho_dihY (y 0) (y 1) (y 2) (y 3) (y 4) (y 5)
      have hrho0 : rho (y 0) = 1 + (y 0 - 2) * ((25 / 13 : ℝ) * const1) := by rw
        [Kepler.Nli.Kc.rho_eq]; ring
      have hrho1 : rho (y 1) = 1 + (y 1 - 2) * ((25 / 13 : ℝ) * const1) := by rw
        [Kepler.Nli.Kc.rho_eq]; ring
      have hrho2 : rho (y 2) = 1 + (y 2 - 2) * ((25 / 13 : ℝ) * const1) := by rw
        [Kepler.Nli.Kc.rho_eq]; ring
      simp only [hSolEq y hy, hD0Eq y hy, hD1Eq y hy, hD2Eq y hy, hs', hd0', hd1', hd2',
        hsol_def, htau, hrho0, hrho1, hrho2]
      ring
    | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ => cases hev
  exact checkPhTree4_single_sound false ⟨ha4, ha5⟩ hsp symPairs tree hchk

/-- Soundness for `evPh4LagrangePin4` (`1BQCutSP_lo`, `1BQCutSP_hi_hi`: `pin5 = true`, `a3 = a4 =
false`). -/
theorem lagrange4_1BQCutSP_pos_j4 (cDih r1 c0 : OxI.QR) (cHalfSub cTwoDih cR1 c0Eff : SI)
    (hHalf : V2Sound.siMem cHalfSub ((1 / 2 : ℝ) - (qrToQ cDih : ℝ)))
    (hTwo : V2Sound.siMem cTwoDih (2 * (qrToQ cDih : ℝ)))
    (hR1 : V2Sound.siMem cR1 (qrToQ r1 : ℝ))
    (hc0 : V2Sound.siMem c0Eff (-(sol0 * (1 / 2 : ℝ)) - Real.pi * (qrToQ cDih : ℝ) + (qrToQ c0 :
      ℝ)))
    (root : CBox6) (ha3 : (mkSBox56 root).a.a3 = false) (ha4 : (mkSBox56 root).a.a4 = false)
    (symPairs : List (Fin 6 × Fin 6)) (tree : LpTreeL2Plus)
    (hpos : ∀ x, (tBox root).mem x → ∀ i : Fin 6, 0 < x i)
    (hu1 : ∀ x, (tBox root).mem x → 0 < upsX (x 0 * x 0) (x 1 * x 1) (x 5 * x 5))
    (hu2 : ∀ x, (tBox root).mem x → 0 < upsX (x 1 * x 1) (x 2 * x 2) (x 3 * x 3))
    (hu3 : ∀ x, (tBox root).mem x → 0 < upsX (x 0 * x 0) (x 2 * x 2) (x 4 * x 4))
    (hea : ∀ x, (tBox root).mem x → 0 < twoEulerAY (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))
    (hchk : checkPhTree4 true [evPh4LagrangePin4 cHalfSub cTwoDih cR1 c0Eff] symPairs root tree =
      true) :
    ∀ x, (tBox root).mem x → (∀ p ∈ symPairs, x p.1 ≤ x p.2) →
      0 < lagrangeFGen5 (qrToQ cDih : ℝ) (qrToQ r1 : ℝ) (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) + (qrToQ
        c0 : ℝ) := by
  have hsp : PhDirectSpec root (fun box t s => (evPh4LagrangePin4 cHalfSub cTwoDih cR1 c0Eff box t
    s).map (j4ToSJet true box.a))
      (fun y => lagrangeFGen5 (qrToQ cDih : ℝ) (qrToQ r1 : ℝ) (y 0) (y 1) (y 2) (y 3) (y 4) (y 5) +
        (qrToQ c0 : ℝ)) := by
    refine ⟨fun cur tags sqrts R hv hsub hev => ?_⟩
    have hb := V2Sound.mkSBox56_ok hv
    have ha3c : (mkSBox56 cur).a.a3 = false := fj_a_false_of_sub 3 hv hsub ha3
    have ha4c : (mkSBox56 cur).a.a4 = false := fj_a_false_of_sub 4 hv hsub ha4
    have hin : if true then (mkSBox56 cur).a.a3 = false ∧ (mkSBox56 cur).a.a4 = false
               else (mkSBox56 cur).a.a4 = false ∧ (mkSBox56 cur).a.a5 = false := ⟨ha3c, ha4c⟩
    have haw := fj_w_zero_of_a_false cur
    set box := mkSBox56 cur
    match sqrts with
    | [s0, s1, s2, s3] =>
      unfold evPh4LagrangePin4 at hev; dsimp only at hev
      simp only [fj_option_casesOn_match] at hev
      split at hev; · cases hev
      rename_i sqrtD hsq
      split at hev; · cases hev
      rename_i invEA2 hinv
      split at hev; · cases hev
      rename_i dih0 hd0
      split at hev; · cases hev
      rename_i dih1 hd1
      split at hev; · cases hev
      rename_i dih2 hd2
      simp only [Option.map_some, Option.some.injEq] at hev
      subst hev
      have hDel0 := AnalyticTetra56Sound.mkTetraPre56_delta_encl hb
      have hEA20 := AnalyticTetra56Sound.mkEulerA2Jet56_encl hb
      have hD4_00 := AnalyticTetra56Sound.mkD4Jet0_encl hb
      have hD4_10 := AnalyticTetra56Sound.mkD4Jet1_encl hb
      have hD4_20 := AnalyticTetra56Sound.mkD4Jet2_encl hb
      obtain ⟨fSol, fD0, fD1, fD2, hSol, hD0, hD1, hD2, hDelPos, hSolEq, hD0Eq, hD1Eq, hD2Eq⟩ :=
        j4_geom_sound true hb hin hsq hinv hd0 hd1 hd2
          (sActiveEncl_of_eqOn (Y := (mkTetraPre56 box).delta) (j4ToSJet_isFull _ _ _)
            (j4ToSJet_hess_rows _ _ hin _)
            ⟨rfl, fun i hi => by dsimp only [box] at hi ha3c ha4c ⊢; fin_cases i <;> (simp only
              [SBoxA.get, ha3c, ha4c] at hi; first | exact Bool.noConfusion hi | (dsimp only
              [j4ToSJet, mkTetraPre56, SJet56.getG, SVec6.get]; try simp only [hi, ha3c, ha4c,
              ↓reduceIte, Bool.false_eq_true, fj_bool_casesOn_ite])),
                  fun i j hi hj => by dsimp only [box] at hi hj ha3c ha4c ⊢; fin_cases i <;>
                    fin_cases j <;> (simp only [SBoxA.get, ha3c, ha4c] at hi hj; first | exact
                    Bool.noConfusion hi | exact Bool.noConfusion hj | (dsimp only [j4ToSJet,
                    mkTetraPre56, SJet56.getE, SHess6.get]; simp only [Option.getD_some, hi, hj,
                    ha3c, ha4c, Bool.true_and, Bool.and_true, ↓reduceIte, Bool.false_eq_true,
                    fj_bool_casesOn_ite]))⟩
            hDel0)
          (sActiveEncl_of_eqOn (Y := mkEulerA2Jet56 box.a (mkTetraPre56 box)) (j4ToSJet_isFull _ _
            _) (j4ToSJet_hess_rows _ _ hin _)
            ⟨rfl, fun i hi => by dsimp only [box] at hi ha3c ha4c ⊢; fin_cases i <;> (simp only
              [SBoxA.get, ha3c, ha4c] at hi; first | exact Bool.noConfusion hi | (dsimp only
              [j4ToSJet, mkEulerA2Jet56, mkTetraPre56, SJet56.getG, SVec6.get]; try simp only [hi,
              ha3c, ha4c, ↓reduceIte, Bool.false_eq_true, fj_bool_casesOn_ite])),
                  fun i j hi hj => by dsimp only [box] at hi hj ha3c ha4c ⊢; fin_cases i <;>
                    fin_cases j <;> (simp only [SBoxA.get, ha3c, ha4c] at hi hj; first | exact
                    Bool.noConfusion hi | exact Bool.noConfusion hj | (dsimp only [j4ToSJet,
                    mkEulerA2Jet56, mkTetraPre56, SJet56.getE, SHess6.get]; simp only
                    [Option.getD_some, hi, hj, ha3c, ha4c, Bool.true_and, Bool.and_true, ↓reduceIte,
                    Bool.false_eq_true, fj_bool_casesOn_ite]))⟩
            hEA20)
          (sActiveEncl_of_eqOn (Y := mkD4Jet0 box.a (mkTetraPre56 box)) (j4ToSJet_isFull _ _ _)
            (j4ToSJet_hess_rows _ _ hin _)
            ⟨rfl, fun i hi => by dsimp only [box] at hi ha3c ha4c ⊢; fin_cases i <;> (simp only
              [SBoxA.get, ha3c, ha4c] at hi; first | exact Bool.noConfusion hi | (dsimp only
              [j4ToSJet, mkD4Jet0, mkTetraPre56, SJet56.getG, SVec6.get]; try simp only [hi, ha3c,
              ha4c, ↓reduceIte, Bool.false_eq_true, fj_bool_casesOn_ite])),
                  fun i j hi hj => by dsimp only [box] at hi hj ha3c ha4c ⊢; fin_cases i <;>
                    fin_cases j <;> (simp only [SBoxA.get, ha3c, ha4c] at hi hj; first | exact
                    Bool.noConfusion hi | exact Bool.noConfusion hj | (dsimp only [j4ToSJet,
                    mkD4Jet0, mkTetraPre56, SJet56.getE, SHess6.get]; simp only [Option.getD_some,
                    hi, hj, ha3c, ha4c, Bool.true_and, Bool.and_true, ↓reduceIte,
                    Bool.false_eq_true, fj_bool_casesOn_ite]))⟩
            hD4_00)
          (sActiveEncl_of_eqOn (Y := mkD4Jet1 box.a (mkTetraPre56 box)) (j4ToSJet_isFull _ _ _)
            (j4ToSJet_hess_rows _ _ hin _)
            ⟨rfl, fun i hi => by dsimp only [box] at hi ha3c ha4c ⊢; fin_cases i <;> (simp only
              [SBoxA.get, ha3c, ha4c] at hi; first | exact Bool.noConfusion hi | (dsimp only
              [j4ToSJet, mkD4Jet1, mkTetraPre56, SJet56.getG, SVec6.get]; try simp only [hi, ha3c,
              ha4c, ↓reduceIte, Bool.false_eq_true, fj_bool_casesOn_ite])),
                  fun i j hi hj => by dsimp only [box] at hi hj ha3c ha4c ⊢; fin_cases i <;>
                    fin_cases j <;> (simp only [SBoxA.get, ha3c, ha4c] at hi hj; first | exact
                    Bool.noConfusion hi | exact Bool.noConfusion hj | (dsimp only [j4ToSJet,
                    mkD4Jet1, mkTetraPre56, SJet56.getE, SHess6.get]; simp only [Option.getD_some,
                    hi, hj, ha3c, ha4c, Bool.true_and, Bool.and_true, ↓reduceIte,
                    Bool.false_eq_true, fj_bool_casesOn_ite]))⟩
            hD4_10)
          (sActiveEncl_of_eqOn (Y := mkD4Jet2 box.a (mkTetraPre56 box)) (j4ToSJet_isFull _ _ _)
            (j4ToSJet_hess_rows _ _ hin _)
            ⟨rfl, fun i hi => by dsimp only [box] at hi ha3c ha4c ⊢; fin_cases i <;> (simp only
              [SBoxA.get, ha3c, ha4c] at hi; first | exact Bool.noConfusion hi | (dsimp only
              [j4ToSJet, mkD4Jet2, mkTetraPre56, SJet56.getG, SVec6.get]; try simp only [hi, ha3c,
              ha4c, ↓reduceIte, Bool.false_eq_true, fj_bool_casesOn_ite])),
                  fun i j hi hj => by dsimp only [box] at hi hj ha3c ha4c ⊢; fin_cases i <;>
                    fin_cases j <;> (simp only [SBoxA.get, ha3c, ha4c] at hi hj; first | exact
                    Bool.noConfusion hi | exact Bool.noConfusion hj | (dsimp only [j4ToSJet,
                    mkD4Jet2, mkTetraPre56, SJet56.getE, SHess6.get]; simp only [Option.getD_some,
                    hi, hj, ha3c, ha4c, Bool.true_and, Bool.and_true, ↓reduceIte,
                    Bool.false_eq_true, fj_bool_casesOn_ite]))⟩
            hD4_20)
      have hw0 := fj_linAff0_encl (b := cur) ((1 / 2 : ℝ) * ((25 / 13 : ℝ) * const1)) (2 * (qrToQ
        cDih : ℝ))
        ph_siMem_halfRhoSlope
        (by rw [add_comm]; exact V2Sound.siMem_add
              (V2Sound.siMem_mul56 (V2Sound.siMem_sub (hb.c_mem 0) fj_siMem_two)
                ph_siMem_halfRhoSlope) hTwo)
      have hw1 := fj_linAff1_encl (b := cur) ((1 / 2 : ℝ) * ((25 / 13 : ℝ) * const1)) 0
        ph_siMem_halfRhoSlope
        (by simpa [zero_add] using V2Sound.siMem_mul56 (V2Sound.siMem_sub (hb.c_mem 1) fj_siMem_two)
          ph_siMem_halfRhoSlope)
      have hw2 := fj_linAff2_encl (b := cur) ((1 / 2 : ℝ) * ((25 / 13 : ℝ) * const1)) 0
        ph_siMem_halfRhoSlope
        (by simpa [zero_add] using V2Sound.siMem_mul56 (V2Sound.siMem_sub (hb.c_mem 2) fj_siMem_two)
          ph_siMem_halfRhoSlope)
      have hwd0 := sActiveEncl_of_eqOn (j4ToSJet_isFull _ _ _) (j4ToSJet_hess_rows _ _ hin _)
        (j4_eqOn_mulAff0 true box hin haw _ _ _) (by rw [AnalyticTetra56Sound.tetraMulAff0K_eq];
          exact V2Sound.sActiveEncl_mulS hb hw0 hD0)
      have hwd1 := sActiveEncl_of_eqOn (j4ToSJet_isFull _ _ _) (j4ToSJet_hess_rows _ _ hin _)
        (j4_eqOn_mulAff1 true box hin haw _ _ _) (by rw [AnalyticTetra56Sound.tetraMulAff1K_eq];
          exact V2Sound.sActiveEncl_mulS hb hw1 hD1)
      have hwd2 := sActiveEncl_of_eqOn (j4ToSJet_isFull _ _ _) (j4ToSJet_hess_rows _ _ hin _)
        (j4_eqOn_mulAff2 true box hin haw _ _ _) (by rw [AnalyticTetra56Sound.tetraMulAff2K_eq];
          exact V2Sound.sActiveEncl_mulS hb hw2 hD2)
      have hsK := sActiveEncl_of_eqOn (j4ToSJet_isFull _ _ _) (j4ToSJet_hess_rows _ _ hin _)
        (j4_eqOn_mulK true box.a hin _ cHalfSub) (by rw [sMulJetK56K_eq]; exact
          V2Sound.sActiveEncl_mulK hb hSol (V2Sound.sActiveEncl_const _ hHalf))
      have h12 := sActiveEncl_of_eqOn (j4ToSJet_isFull _ _ _) (j4ToSJet_hess_rows _ _ hin _)
        (j4_eqOn_add true box.a hin _ _) (by rw [sAddJet56K_eq]; exact V2Sound.sActiveEncl_add hb
          hwd0 hwd1)
      have h123 := sActiveEncl_of_eqOn (j4ToSJet_isFull _ _ _) (j4ToSJet_hess_rows _ _ hin _)
        (j4_eqOn_add true box.a hin _ _) (by rw [sAddJet56K_eq]; exact V2Sound.sActiveEncl_add hb
          h12 hwd2)
      have hmain := sActiveEncl_of_eqOn (j4ToSJet_isFull _ _ _) (j4ToSJet_hess_rows _ _ hin _)
        (j4_eqOn_add true box.a hin _ _) (by rw [sAddJet56K_eq]; exact V2Sound.sActiveEncl_add hb
          hsK h123)
      have hlin := V2Sound.sActiveEncl_add hb (V2Sound.sActiveEncl_const _ hc0)
        (V2Sound.sActiveEncl_mulK hb
          (V2Sound.sActiveEncl_sub hb
            (V2Sound.sActiveEncl_mulK hb (fj_linCoord_encl hb 0) (V2Sound.sActiveEncl_const 2
              fj_siMem_two))
            (V2Sound.sActiveEncl_add hb (fj_linCoord_encl hb 1) (fj_linCoord_encl hb 2)))
          (V2Sound.sActiveEncl_const _ hR1))
      have hlinE : V2Sound.SActiveEncl box cur
          (fun y => (-(sol0 * (1 / 2 : ℝ)) - Real.pi * (qrToQ cDih : ℝ) + (qrToQ c0 : ℝ)) +
            (y 0 * 2 - (y 1 + y 2)) * (qrToQ r1 : ℝ))
          (.lin (siAddK c0Eff (siMul56K cR1 (siSubK (siDblK box.c.c0) (siAddK box.c.c1 box.c.c2))))
            ⟨siDblK cR1, siNegK cR1, siNegK cR1, .zero, .zero, .zero⟩) := by
        let f : (Fin 6 → ℝ) → ℝ := fun y =>
          (-(sol0 * (1 / 2 : ℝ)) - Real.pi * (qrToQ cDih : ℝ) + (qrToQ c0 : ℝ)) +
          (y 0 * 2 - (y 1 + y 2)) * (qrToQ r1 : ℝ)
        have hfd : ∀ x : Fin 6 → ℝ, HasFDerivAt f
            ((2 * (qrToQ r1 : ℝ)) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 => ℝ) 0 +
             (-(qrToQ r1 : ℝ)) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 => ℝ) 1 +
             (-(qrToQ r1 : ℝ)) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 => ℝ) 2) x :=
               fun x => by
          have p := fun k : Fin 6 => (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 => ℝ)
            k).hasFDerivAt (x := x)
          have h := (hasFDerivAt_const (-(sol0 * (1 / 2 : ℝ)) - Real.pi * (qrToQ cDih : ℝ) + (qrToQ
            c0 : ℝ)) x).add
            ((((p 0).mul_const 2).sub ((p 1).add (p 2))).mul_const (qrToQ r1 : ℝ))
          convert h using 1
          · ext v; dsimp only [f]; simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply,
            ContinuousLinearMap.proj_apply]
          · ext v; change (2 * (qrToQ r1 : ℝ)) * v 0 + (-(qrToQ r1 : ℝ)) * v 1 + (-(qrToQ r1 : ℝ)) *
            v 2 =
              0 + (qrToQ r1 : ℝ) * (2 * v 0 - (v 1 + v 2)); ring
        have hp1 : ∀ (i : Fin 6) (x : Fin 6 → ℝ),
            OxCompact.Partial2.partial1 i f x =
              match i.val with | 0 => 2 * (qrToQ r1 : ℝ) | 1 => -(qrToQ r1 : ℝ) | 2 => -(qrToQ r1 :
                ℝ) | _ => 0 := fun i x => by
          unfold OxCompact.Partial2.partial1; rw [(hfd x).fderiv]
          fin_cases i <;> simp [OxCompact.Partial2.coord, Pi.single_apply]
        have hp2 : ∀ (j i : Fin 6) (x : Fin 6 → ℝ), OxCompact.Partial2.partial2 j i f x = 0 := fun j
          i x => by
          unfold OxCompact.Partial2.partial2
          rw [show (fun y => OxCompact.Partial2.partial1 i f y) = fun _ => _ from funext (hp1 i)];
            simp
        refine {
          diff2 := fun x _ => by
            have p := fun k : Fin 6 => (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 => ℝ)
              k).contDiff.contDiffAt (x := x) (n := (2 : ℕ∞))
            exact contDiffAt_const.add ((((p 0).mul contDiffAt_const).sub ((p 1).add (p 2))).mul
              contDiffAt_const)
          v_mem := by
            have hdbl : ∀ I : SI, siDbl I = siAdd I I := fun I => by cases I <;> rfl
            simp only [siAddK_eq, siMul56K_eq, siSubK_eq, siDblK_eq, hdbl]
            rw [show (V2Sound.boxMidV2 cur 0 * 2 - (V2Sound.boxMidV2 cur 1 + V2Sound.boxMidV2 cur
              2)) * (qrToQ r1 : ℝ) =
              (qrToQ r1 : ℝ) * ((V2Sound.boxMidV2 cur 0 + V2Sound.boxMidV2 cur 0) -
                (V2Sound.boxMidV2 cur 1 + V2Sound.boxMidV2 cur 2)) by ring]
            exact V2Sound.siMem_add hc0 (V2Sound.siMem_mul56 hR1 (V2Sound.siMem_sub
              (V2Sound.siMem_add (hb.c_mem 0) (hb.c_mem 0)) (V2Sound.siMem_add (hb.c_mem 1)
                (hb.c_mem 2))))
          g_mem := fun i _ => by
            rw [hp1 i]
            fin_cases i <;> simp only [SJet56.getG, SVec6.get]
            · have hdbl : siDbl cR1 = siAdd cR1 cR1 := by cases cR1 <;> rfl
              rw [siDblK_eq, hdbl]; simpa [two_mul] using V2Sound.siMem_add hR1 hR1
            · rw [siNegK_eq]; exact V2Sound.siMem_neg hR1
            · rw [siNegK_eq]; exact V2Sound.siMem_neg hR1
            · exact V2Sound.siMem_zero
            · exact V2Sound.siMem_zero
            · exact V2Sound.siMem_zero
          e_mem := fun i j _ _ ξ _ => by rw [hp2 j i ξ]; simp [SJet56.getE, V2Sound.siMem]
          const_ok := fun _ h => by cases h
          lin_ok := fun _ _ _ i _ x _ => by rw [hp1 i x, hp1 i (V2Sound.boxMidV2 cur)]
          hess_rows := fun _ _ _ h => by cases h }
      have hfin := sActiveEncl_of_eqOn (j4ToSJet_isFull _ _ _) (j4ToSJet_hess_rows _ _ hin _)
        (j4_eqOn_addLin true box.a hin _ _ _ _ _ _) (by rw [sAddJet56K_eq]; exact
          V2Sound.sActiveEncl_add hb hmain hlinE)
      refine ⟨_, by simpa only [← siAddK_eq, ← siMul56K_eq, ← siSubK_eq, show box.c.get 0 = box.c.c0
        from rfl, show box.c.get 1 = box.c.c1 from rfl, show box.c.get 2 = box.c.c2 from rfl] using
        hfin, fun y hy => ?_⟩
      have hys := hsub y hy
      obtain ⟨hd0', hd1', hd2'⟩ := fj_dih_sol_eq (hpos y hys) (hDelPos y hy)
      have hs' := fj_sol_eq_of_geom (hpos y hys) (hu1 y hys) (hu2 y hys) (hu3 y hys) (hea y hys)
        (hDelPos y hy)
      have hsol_def : solY (y 0) (y 1) (y 2) (y 3) (y 4) (y 5) =
          dihY (y 0) (y 1) (y 2) (y 3) (y 4) (y 5) +
          dihY (y 1) (y 2) (y 0) (y 4) (y 5) (y 3) +
          dihY (y 2) (y 0) (y 1) (y 5) (y 3) (y 4) - Real.pi := by unfold solY; ring
      have htau := taum_eq_rho_dihY (y 0) (y 1) (y 2) (y 3) (y 4) (y 5)
      have hrho0 : rho (y 0) = 1 + (y 0 - 2) * ((25 / 13 : ℝ) * const1) := by rw
        [Kepler.Nli.Kc.rho_eq]; ring
      have hrho1 : rho (y 1) = 1 + (y 1 - 2) * ((25 / 13 : ℝ) * const1) := by rw
        [Kepler.Nli.Kc.rho_eq]; ring
      have hrho2 : rho (y 2) = 1 + (y 2 - 2) * ((25 / 13 : ℝ) * const1) := by rw
        [Kepler.Nli.Kc.rho_eq]; ring
      simp only [hSolEq y hy, hD0Eq y hy, hD1Eq y hy, hD2Eq y hy, hs', hd0', hd1', hd2',
        hsol_def, lagrangeFGen5, htau, hrho0, hrho1, hrho2]
      ring
    | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ => cases hev
  exact checkPhTree4_single_sound true ⟨ha3, ha4⟩ hsp symPairs tree hchk

end Kepler.Text.Local.PentHexDirect
