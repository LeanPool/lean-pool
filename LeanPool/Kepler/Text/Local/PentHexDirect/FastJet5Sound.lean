/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
module

public import LeanPool.Kepler.Text.Local.PentHexDirect.FastJet5
public import LeanPool.Kepler.Text.Local.PentHexDirect.FastJetBridge

/-!
# Fast Jet5Sound

Kepler.Text.Local.PentHexDirect.FastJet5Sound — Zero-Duplication Soundness for `FastJet5`.

Maps `J5` into `SJet56` via `j5ToSJet` (masking inactive entries and pinning `r3 = none`)
and reuses `FlatCoreV2Sound`, `AnalyticTetra56Sound`, `CertSoundDirect56`, and `CertSoundLeaf56`
100% directly — ZERO duplicated real analysis or Cholesky proofs!

Trust: zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`.
-/

@[expose] public section

namespace Kepler.Text.Local.PentHexDirect

open OxI
open Kepler.Text
open Kepler.Nli.Engines
open Kepler.Nli.Engines.OxCompact (CBox6 tBox qrToQ boxValidB)
open Kepler.Nli.Engines.LpCompact


/-- Embed a flat 5D `J5` jet into `SJet56` on active coordinates `(0,1,2,4,5)` (`dim 3` pinned). -/
def j5ToSJet (a : SBoxA) (x : J5) : SJet56 :=
  .full x.v
    ⟨Bool.casesOn a.a0 .zero x.g0,
     Bool.casesOn a.a1 .zero x.g1,
     Bool.casesOn a.a2 .zero x.g2,
     .zero,
     Bool.casesOn a.a4 .zero x.g4,
     Bool.casesOn a.a5 .zero x.g5⟩
    ⟨⟨Bool.casesOn a.a0 .zero x.e00,
      Bool.casesOn (a.a1 && a.a0) .zero x.e10,
      Bool.casesOn a.a1 .zero x.e11,
      Bool.casesOn (a.a2 && a.a0) .zero x.e20,
      Bool.casesOn (a.a2 && a.a1) .zero x.e21,
      Bool.casesOn a.a2 .zero x.e22⟩,
     none,
     Bool.casesOn a.a4 none (some
       ⟨Bool.casesOn a.a0 .zero x.e40,
        Bool.casesOn a.a1 .zero x.e41,
        Bool.casesOn a.a2 .zero x.e42,
        .zero,
        x.e44⟩),
     Bool.casesOn a.a5 none (some
       ⟨Bool.casesOn a.a0 .zero x.e50,
        Bool.casesOn a.a1 .zero x.e51,
        Bool.casesOn a.a2 .zero x.e52,
        .zero,
        Bool.casesOn a.a4 .zero x.e54,
        x.e55⟩)⟩

private theorem j5ToSJet_isFull (a : SBoxA) (x : J5) : ∃ v g e, j5ToSJet a x = .full v g e :=
  ⟨_, _, _, rfl⟩

private theorem j5ToSJet_hess_rows (a : SBoxA) (ha3 : a.a3 = false) (x : J5) :
    ∀ v g e, j5ToSJet a x = .full v g e →
      (a.a3 = true → e.r3.isSome = true) ∧
      (a.a4 = true → e.r4.isSome = true) ∧
      (a.a5 = true → e.r5.isSome = true) := by
  intro v g e h; injection h with _ _ he; subst he
  refine ⟨?_, ?_, ?_⟩
  · intro h3; rw [ha3] at h3; cases h3
  · intro h4; change (Bool.casesOn a.a4 none (some _) : Option SRow4).isSome = true; rw [h4]; rfl
  · intro h5; change (Bool.casesOn a.a5 none (some _) : Option SRow5).isSome = true; rw [h5]; rfl

/-! ## `j5VBPB` / `j5PB` Equivalence to `sFullSumsK` (`a3 = false`) -/

private theorem j5_w_eq_zero (box : SBox56) (haw : ∀ i : Fin 6, box.a.get i = false → box.w.get i =
  0) :
    (box.a.a0 = false → box.w.w0 = 0) ∧
    (box.a.a1 = false → box.w.w1 = 0) ∧
    (box.a.a2 = false → box.w.w2 = 0) ∧
    (box.a.a3 = false → box.w.w3 = 0) ∧
    (box.a.a4 = false → box.w.w4 = 0) ∧
    (box.a.a5 = false → box.w.w5 = 0) :=
  ⟨haw 0, haw 1, haw 2, haw 3, haw 4, haw 5⟩

private def j5G (a : SBoxA) (x : J5) : SVec6 :=
  ⟨Bool.casesOn a.a0 .zero x.g0, Bool.casesOn a.a1 .zero x.g1, Bool.casesOn a.a2 .zero x.g2,
   .zero, Bool.casesOn a.a4 .zero x.g4, Bool.casesOn a.a5 .zero x.g5⟩

private def j5E (a : SBoxA) (x : J5) : SHess6 :=
  ⟨⟨x.e00, Bool.casesOn a.a0 .zero x.e10, x.e11,
    Bool.casesOn a.a0 .zero x.e20, Bool.casesOn a.a1 .zero x.e21, x.e22⟩,
   none,
   Bool.casesOn a.a4 none (some ⟨Bool.casesOn a.a0 .zero x.e40, Bool.casesOn a.a1 .zero x.e41,
     Bool.casesOn a.a2 .zero x.e42, .zero, x.e44⟩),
   Bool.casesOn a.a5 none (some ⟨Bool.casesOn a.a0 .zero x.e50, Bool.casesOn a.a1 .zero x.e51,
     Bool.casesOn a.a2 .zero x.e52, .zero, Bool.casesOn a.a4 .zero x.e54, x.e55⟩)⟩

private theorem j5VBPB_eq_sFullSums (box : SBox56) (ha3 : box.a.a3 = false)
    (haw : ∀ i : Fin 6, box.a.get i = false → box.w.get i = 0) (x : J5) :
    let pb := j5VBPB box.w x
    let fs := sFullSumsK box.w box.a (j5E box.a x)
    let gs := gradSum56K box.w (j5G box.a x)
    pb.vb = siInflateK x.v (Nat.add gs fs.herr) ∧
    (box.a.a0 = true → pb.p0 = siInflateK x.g0 fs.r0) ∧
    (box.a.a1 = true → pb.p1 = siInflateK x.g1 fs.r1) ∧
    (box.a.a2 = true → pb.p2 = siInflateK x.g2 fs.r2) ∧
    (box.a.a4 = true → pb.p4 = siInflateK x.g4 fs.rs4) ∧
    (box.a.a5 = true → pb.p5 = siInflateK x.g5 fs.rs5) := by
  obtain ⟨hw0, hw1, hw2, hw3, hw4, hw5⟩ := j5_w_eq_zero box haw
  have h3z : box.w.w3 = 0 := hw3 ha3
  have hm0 : ∀ y : SI, wAbsK box.w.w0 (Bool.casesOn box.a.a0 .zero y) = wAbsK box.w.w0 y := fun y =>
    fj_wAbsK_mask _ _ y hw0
  have hm1 : ∀ y : SI, wAbsK box.w.w1 (Bool.casesOn box.a.a1 .zero y) = wAbsK box.w.w1 y := fun y =>
    fj_wAbsK_mask _ _ y hw1
  have hm2 : ∀ y : SI, wAbsK box.w.w2 (Bool.casesOn box.a.a2 .zero y) = wAbsK box.w.w2 y := fun y =>
    fj_wAbsK_mask _ _ y hw2
  have hm4 : ∀ y : SI, wAbsK box.w.w4 (Bool.casesOn box.a.a4 .zero y) = wAbsK box.w.w4 y := fun y =>
    fj_wAbsK_mask _ _ y hw4
  have hm5 : ∀ y : SI, wAbsK box.w.w5 (Bool.casesOn box.a.a5 .zero y) = wAbsK box.w.w5 y := fun y =>
    fj_wAbsK_mask _ _ y hw5
  have h4eq : ∀ (a : Bool) (z0 z1 z2 z4 : SI),
      (match (if a = true then some ({ e40 := z0, e41 := z1, e42 := z2, e43 := .zero, e44 := z4 } :
        SRow4) else none) with
       | none => (0 : Nat)
       | some r => wAbsK box.w.w0 r.e40 + wAbsK box.w.w1 r.e41 + wAbsK box.w.w2 r.e42 + wAbsK
         box.w.w4 r.e44) =
      if a = true then wAbsK box.w.w0 z0 + wAbsK box.w.w1 z1 + wAbsK box.w.w2 z2 + wAbsK box.w.w4 z4
        else 0 :=
    fun a _ _ _ _ => by cases a <;> simp
  have h5eq : ∀ (a : Bool) (z0 z1 z2 z4 z5 : SI),
      (match (if a = true then some ({ e50 := z0, e51 := z1, e52 := z2, e53 := .zero, e54 := z4, e55
        := z5 } : SRow5) else none) with
       | none => (0 : Nat)
       | some r => wAbsK box.w.w0 r.e50 + wAbsK box.w.w1 r.e51 + wAbsK box.w.w2 r.e52 + wAbsK
         box.w.w4 r.e54 + wAbsK box.w.w5 r.e55) =
      if a = true then wAbsK box.w.w0 z0 + wAbsK box.w.w1 z1 + wAbsK box.w.w2 z2 + wAbsK box.w.w4 z4
        + wAbsK box.w.w5 z5 else 0 :=
    fun a _ _ _ _ _ => by cases a <;> simp
  have hc4 : ∀ (a : Bool) (f : SRow4 → SI) (z : SRow4),
      wAbsK box.w.w4 (match (if a = true then some z else none) with | none => .zero | some r => f
        r) =
        wAbsK box.w.w4 (if a = true then f z else .zero) := fun a _ _ => by cases a <;> rfl
  have hc5 : ∀ (a : Bool) (f : SRow5 → SI) (z : SRow5),
      wAbsK box.w.w5 (match (if a = true then some z else none) with | none => .zero | some r => f
        r) =
        wAbsK box.w.w5 (if a = true then f z else .zero) := fun a _ _ => by cases a <;> rfl
  have hf : ∀ (b : Bool) (w : Nat) (hw : b = false → w = 0) (y : SI), wAbsK w (if b = true then y
    else .zero) = wAbsK w y :=
    fun b w hw y => by cases h : b <;> simp [hw, h, fj_wAbsK_zero_w]
  have hmb' : ∀ (b : Bool) (w : Nat) (hw : b = false → w = 0) (k : Nat),
      (if b = true then w * (if b = true then k else Nat.zero) else Nat.zero) = w * k :=
    fun b w hw k => by cases h : b <;> simp [hw, h]
  have hmb1 : ∀ (b : Bool) (w : Nat) (hw : b = false → w = 0) (k : Nat),
      (if b = true then w * k else 0) = w * k :=
    fun b w hw k => by cases h : b <;> simp [hw, h]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · cases h4 : box.a.a4 <;> cases h5 : box.a.a5
    · simp only [j5VBPB, j5E, j5G, sFullSumsK, row5SumK, gradSum56K, ha3, h3z, h4, h5, hw4, hw5,
        fj_wAbsK_zero_w, fj_natCeilShift56K_zero, fj_bool_casesOn_ite, fj_option_casesOn_match,
        Bool.false_eq_true, ↓reduceIte, Nat.add_eq, Nat.mul_eq, Nat.add_zero, Nat.zero_add,
          Nat.zero_mul, Nat.mul_zero, Nat.add_assoc,
        hf _ _ hw0, hf _ _ hw1, hf _ _ hw2, hf _ _ hw4, hf _ _ hw5, hmb' _ _ hw0, hmb' _ _ hw1, hmb'
          _ _ hw2, hmb1 _ _ hw0, hmb1 _ _ hw1, hmb1 _ _ hw2]
      congr 3
      refine congrArg₂ (fun a b : Nat => a + b) ?_ (congrArg₂ (fun a b : Nat => a + b) ?_ rfl)
      · cases h : box.a.a0
        · rw [hw0 h, Nat.zero_mul, Nat.zero_mul]
        · simp only [h, ↓reduceIte]
      · cases h : box.a.a1
        · rw [hw1 h, Nat.zero_mul, Nat.zero_mul]
        · simp only [h, ↓reduceIte]
    · simp only [j5VBPB, j5E, j5G, sFullSumsK, row5SumK, gradSum56K, ha3, h3z, h4, h5, hw4, hw5,
        fj_wAbsK_zero_w, fj_natCeilShift56K_zero, fj_bool_casesOn_ite, fj_option_casesOn_match,
        Bool.false_eq_true, ↓reduceIte, Nat.add_eq, Nat.mul_eq, Nat.add_zero, Nat.zero_add,
          Nat.zero_mul, Nat.mul_zero, Nat.add_assoc,
        hf _ _ hw0, hf _ _ hw1, hf _ _ hw2, hf _ _ hw4, hf _ _ hw5, hmb' _ _ hw0, hmb' _ _ hw1, hmb'
          _ _ hw2, hmb1 _ _ hw0, hmb1 _ _ hw1, hmb1 _ _ hw2]
      congr 3
      refine congrArg₂ (fun a b : Nat => a + b) ?_ (congrArg₂ (fun a b : Nat => a + b) ?_ (congrArg₂
        (fun a b : Nat => a + b) ?_ rfl))
      · cases h : box.a.a0
        · rw [hw0 h, Nat.zero_mul, Nat.zero_mul]
        · simp only [h, ↓reduceIte]
      · cases h : box.a.a1
        · rw [hw1 h, Nat.zero_mul, Nat.zero_mul]
        · simp only [h, ↓reduceIte]
      · cases h : box.a.a2
        · rw [hw2 h, Nat.zero_mul, Nat.zero_mul]
        · simp only [h, ↓reduceIte]
    · simp only [j5VBPB, j5E, j5G, sFullSumsK, row5SumK, gradSum56K, ha3, h3z, h4, h5, hw4, hw5,
        fj_wAbsK_zero_w, fj_natCeilShift56K_zero, fj_bool_casesOn_ite, fj_option_casesOn_match,
        Bool.false_eq_true, ↓reduceIte, Nat.add_eq, Nat.mul_eq, Nat.add_zero, Nat.zero_add,
          Nat.zero_mul, Nat.mul_zero, Nat.add_assoc,
        hf _ _ hw0, hf _ _ hw1, hf _ _ hw2, hf _ _ hw4, hf _ _ hw5, hmb' _ _ hw0, hmb' _ _ hw1, hmb'
          _ _ hw2, hmb1 _ _ hw0, hmb1 _ _ hw1, hmb1 _ _ hw2]
      congr 3
      refine congrArg₂ (fun a b : Nat => a + b) ?_ (congrArg₂ (fun a b : Nat => a + b) ?_ (congrArg₂
        (fun a b : Nat => a + b) ?_ rfl))
      · cases h : box.a.a0
        · rw [hw0 h, Nat.zero_mul, Nat.zero_mul]
        · simp only [h, ↓reduceIte]
      · cases h : box.a.a1
        · rw [hw1 h, Nat.zero_mul, Nat.zero_mul]
        · simp only [h, ↓reduceIte]
      · cases h : box.a.a2
        · rw [hw2 h, Nat.zero_mul, Nat.zero_mul]
        · simp only [h, ↓reduceIte]
    · simp only [j5VBPB, j5E, j5G, sFullSumsK, row5SumK, gradSum56K, ha3, h3z, h4, h5, hw4, hw5,
        fj_wAbsK_zero_w, fj_natCeilShift56K_zero, fj_bool_casesOn_ite, fj_option_casesOn_match,
        Bool.false_eq_true, ↓reduceIte, Nat.add_eq, Nat.mul_eq, Nat.add_zero, Nat.zero_add,
          Nat.zero_mul, Nat.mul_zero, Nat.add_assoc,
        hf _ _ hw0, hf _ _ hw1, hf _ _ hw2, hf _ _ hw4, hf _ _ hw5, hmb' _ _ hw0, hmb' _ _ hw1, hmb'
          _ _ hw2, hmb1 _ _ hw0, hmb1 _ _ hw1, hmb1 _ _ hw2]
      congr 3
      refine congrArg₂ (fun a b : Nat => a + b) ?_ (congrArg₂ (fun a b : Nat => a + b) ?_ (congrArg₂
        (fun a b : Nat => a + b) ?_ (congrArg₂ (fun a b : Nat => a + b) ?_ rfl)))
      · cases h : box.a.a0
        · rw [hw0 h, Nat.zero_mul, Nat.zero_mul]
        · simp only [h, ↓reduceIte]
      · cases h : box.a.a1
        · rw [hw1 h, Nat.zero_mul, Nat.zero_mul]
        · simp only [h, ↓reduceIte]
      · cases h : box.a.a2
        · rw [hw2 h, Nat.zero_mul, Nat.zero_mul]
        · simp only [h, ↓reduceIte]
      · rfl
  · intro h0; simp only [j5VBPB, j5E, sFullSumsK, ha3, h3z, h0, fj_bool_casesOn_ite,
    fj_option_casesOn_match, Bool.false_eq_true, ↓reduceIte, fj_wAbsK_zero_w, hf _ _ hw4, hf _ _
    hw5, h4eq, h5eq, hc4, hc5, Nat.add_eq, Nat.add_zero, Nat.zero_add, Nat.add_assoc]
    cases h4 : box.a.a4 <;> cases h5 : box.a.a5 <;> simp [hw4, hw5, h4, h5, fj_wAbsK_zero_w,
      Nat.add_assoc]
  · intro h1; simp only [j5VBPB, j5E, sFullSumsK, ha3, h3z, h1, fj_bool_casesOn_ite,
    fj_option_casesOn_match, Bool.false_eq_true, ↓reduceIte, fj_wAbsK_zero_w, hf _ _ hw0, hf _ _
    hw4, hf _ _ hw5, h4eq, h5eq, hc4, hc5, Nat.add_eq, Nat.add_zero, Nat.zero_add, Nat.add_assoc]
    cases h4 : box.a.a4 <;> cases h5 : box.a.a5 <;> simp [hw4, hw5, h4, h5, fj_wAbsK_zero_w,
      Nat.add_assoc]
  · intro h2; simp only [j5VBPB, j5E, sFullSumsK, ha3, h3z, h2, fj_bool_casesOn_ite,
    fj_option_casesOn_match, Bool.false_eq_true, ↓reduceIte, fj_wAbsK_zero_w, hf _ _ hw0, hf _ _
    hw1, hf _ _ hw4, hf _ _ hw5, h4eq, h5eq, hc4, hc5, Nat.add_eq, Nat.add_zero, Nat.zero_add,
    Nat.add_assoc]
    cases h4 : box.a.a4 <;> cases h5 : box.a.a5 <;> simp [hw4, hw5, h4, h5, fj_wAbsK_zero_w,
      Nat.add_assoc]
  · intro h4; simp only [j5VBPB, j5E, sFullSumsK, row5SumK, ha3, h3z, h4, fj_bool_casesOn_ite,
    fj_option_casesOn_match, Bool.false_eq_true, ↓reduceIte, fj_wAbsK_zero_w, hf _ _ hw0, hf _ _
    hw1, hf _ _ hw2, hf _ _ hw5, h5eq, hc5, Nat.add_eq, Nat.add_zero, Nat.zero_add, Nat.add_assoc]
    cases h5 : box.a.a5 <;> simp [hw5, h5, fj_wAbsK_zero_w, Nat.add_assoc]
  · intro h5; simp only [j5VBPB, j5E, sFullSumsK, row5SumK, ha3, h3z, h5, fj_bool_casesOn_ite,
    fj_option_casesOn_match, Bool.false_eq_true, ↓reduceIte, fj_wAbsK_zero_w, hf _ _ hw0, hf _ _
    hw1, hf _ _ hw2, hf _ _ hw4, h4eq, hc4, Nat.add_eq, Nat.add_zero, Nat.zero_add, Nat.add_assoc]
    cases h4 : box.a.a4 <;> simp [hw4, h4, fj_wAbsK_zero_w, Nat.add_assoc]

private theorem j5PB_eq_sFullSums (box : SBox56) (ha3 : box.a.a3 = false)
    (haw : ∀ i : Fin 6, box.a.get i = false → box.w.get i = 0) (x : J5) :
    let pb := j5PB box.w x
    let fs := sFullSumsK box.w box.a (j5E box.a x)
    (box.a.a0 = true → pb.p0 = siInflateK x.g0 fs.r0) ∧
    (box.a.a1 = true → pb.p1 = siInflateK x.g1 fs.r1) ∧
    (box.a.a2 = true → pb.p2 = siInflateK x.g2 fs.r2) ∧
    (box.a.a4 = true → pb.p4 = siInflateK x.g4 fs.rs4) ∧
    (box.a.a5 = true → pb.p5 = siInflateK x.g5 fs.rs5) := by
  have h := j5VBPB_eq_sFullSums box ha3 haw x
  exact h.2

private theorem j5_sVBPB_toSJet (box : SBox56) (ha3 : box.a.a3 = false)
    (haw : ∀ i : Fin 6, box.a.get i = false → box.w.get i = 0) (x : J5) :
    let pb := j5VBPB box.w x
    let vp := sVBPB56K box (j5ToSJet box.a x)
    vp.1 = pb.vb ∧
    sVB56K box (j5ToSJet box.a x) = pb.vb ∧
    (box.a.a0 = true → vp.2.p0 = pb.p0 ∧ (sPB56K box (j5ToSJet box.a x)).p0 = pb.p0) ∧
    (box.a.a1 = true → vp.2.p1 = pb.p1 ∧ (sPB56K box (j5ToSJet box.a x)).p1 = pb.p1) ∧
    (box.a.a2 = true → vp.2.p2 = pb.p2 ∧ (sPB56K box (j5ToSJet box.a x)).p2 = pb.p2) ∧
    (box.a.a4 = true → vp.2.p4 = pb.p4 ∧ (sPB56K box (j5ToSJet box.a x)).p4 = pb.p4) ∧
    (box.a.a5 = true → vp.2.p5 = pb.p5 ∧ (sPB56K box (j5ToSJet box.a x)).p5 = pb.p5) := by
  obtain ⟨hw0, hw1, hw2, hw3, hw4, hw5⟩ := j5_w_eq_zero box haw
  have h3z : box.w.w3 = 0 := hw3 ha3
  have hf : ∀ (b : Bool) (w : Nat), (b = false → w = 0) → ∀ y : SI, wAbsK w (if b = true then y else
    .zero) = wAbsK w y :=
    fun b w hw y => by cases h : b <;> simp [hw, h, fj_wAbsK_zero_w]
  have hfa : ∀ (b c : Bool) (w : Nat), (b = false → w = 0) → ∀ y : SI,
      wAbsK w (if (b && c) = true then y else .zero) = wAbsK w (if c = true then y else .zero) :=
    fun b c w hw y => by cases h : b <;> cases c <;> simp [hw, h, fj_wAbsK_zero_w]
  have h4eq : ∀ (a : Bool) (z0 z1 z2 z4 : SI),
      (match (if a = true then some ({ e40 := z0, e41 := z1, e42 := z2, e43 := .zero, e44 := z4 } :
        SRow4) else none) with
       | none => (0 : Nat)
       | some r => wAbsK box.w.w0 r.e40 + wAbsK box.w.w1 r.e41 + wAbsK box.w.w2 r.e42 + wAbsK
         box.w.w4 r.e44) =
      if a = true then wAbsK box.w.w0 z0 + wAbsK box.w.w1 z1 + wAbsK box.w.w2 z2 + wAbsK box.w.w4 z4
        else 0 := fun a _ _ _ _ => by cases a <;> simp
  have h5eq : ∀ (a : Bool) (z0 z1 z2 z4 z5 : SI),
      (match (if a = true then some ({ e50 := z0, e51 := z1, e52 := z2, e53 := .zero, e54 := z4, e55
        := z5 } : SRow5) else none) with
       | none => (0 : Nat)
       | some r => wAbsK box.w.w0 r.e50 + wAbsK box.w.w1 r.e51 + wAbsK box.w.w2 r.e52 + wAbsK
         box.w.w4 r.e54 + wAbsK box.w.w5 r.e55) =
      if a = true then wAbsK box.w.w0 z0 + wAbsK box.w.w1 z1 + wAbsK box.w.w2 z2 + wAbsK box.w.w4 z4
        + wAbsK box.w.w5 z5 else 0 := fun a _ _ _ _ _ => by cases a <;> simp
  have hc4 : ∀ (a : Bool) (f : SRow4 → SI) (z : SRow4),
      wAbsK box.w.w4 (match (if a = true then some z else none) with | none => .zero | some r => f
        r) =
        wAbsK box.w.w4 (if a = true then f z else .zero) := fun a _ _ => by cases a <;> rfl
  have hc5 : ∀ (a : Bool) (f : SRow5 → SI) (z : SRow5),
      wAbsK box.w.w5 (match (if a = true then some z else none) with | none => .zero | some r => f
        r) =
        wAbsK box.w.w5 (if a = true then f z else .zero) := fun a _ _ => by cases a <;> rfl
  have hfs : sFullSumsK box.w box.a
      ⟨⟨Bool.casesOn box.a.a0 .zero x.e00, Bool.casesOn (box.a.a1 && box.a.a0) .zero x.e10,
        Bool.casesOn box.a.a1 .zero x.e11, Bool.casesOn (box.a.a2 && box.a.a0) .zero x.e20,
        Bool.casesOn (box.a.a2 && box.a.a1) .zero x.e21, Bool.casesOn box.a.a2 .zero x.e22⟩,
       none,
       Bool.casesOn box.a.a4 none (some ⟨Bool.casesOn box.a.a0 .zero x.e40, Bool.casesOn box.a.a1
         .zero x.e41, Bool.casesOn box.a.a2 .zero x.e42, .zero, x.e44⟩),
       Bool.casesOn box.a.a5 none (some ⟨Bool.casesOn box.a.a0 .zero x.e50, Bool.casesOn box.a.a1
         .zero x.e51, Bool.casesOn box.a.a2 .zero x.e52, .zero, Bool.casesOn box.a.a4 .zero x.e54,
         x.e55⟩)⟩ =
      sFullSumsK box.w box.a (j5E box.a x) := by
    cases h1' : box.a.a1 <;> cases h2' : box.a.a2 <;> cases h4' : box.a.a4 <;> cases h5' : box.a.a5
      <;>
      simp only [j5E, sFullSumsK, row5SumK, h1', h2', h4', h5', ha3, h3z,
        hw1, hw2, hw4, hw5, fj_wAbsK_zero_w, fj_natCeilShift56K_zero,
        fj_bool_casesOn_ite, fj_option_casesOn_match,
        Bool.false_eq_true, Bool.and_true, Bool.and_false, Bool.true_and, Bool.false_and,
          ↓reduceIte,
        Nat.add_eq, Nat.mul_eq, Nat.add_zero, Nat.zero_add, Nat.zero_mul, Nat.mul_zero,
        hf _ _ hw0]
  obtain ⟨hv, h0, h1, h2, h4, h5⟩ := j5VBPB_eq_sFullSums box ha3 haw x
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [sVBPB56K, j5ToSJet, j5G, hfs] using hv.symm
  · simpa only [sVB56K, j5ToSJet, j5G, hfs] using hv.symm
  · intro ha0; refine ⟨by dsimp only [sVBPB56K, j5ToSJet]; rw [hfs, ha0]; exact (h0 ha0).symm, ?_⟩
    simp only [sPB56K, row0SumK, j5ToSJet, j5VBPB, ha3, h3z, ha0, fj_wAbsK_zero_w,
      fj_bool_casesOn_ite, fj_option_casesOn_match, Bool.false_eq_true, ↓reduceIte, Bool.and_true,
      h4eq, h5eq, hc4, hc5, hf _ _ hw1, hf _ _ hw2, hf _ _ hw4, hf _ _ hw5, Nat.add_eq,
      Nat.add_zero, Nat.zero_add, Nat.add_assoc]
    cases h4' : box.a.a4 <;> cases h5' : box.a.a5 <;> simp [hw4, hw5, h4', h5', fj_wAbsK_zero_w,
      Nat.add_assoc]
  · intro ha1; refine ⟨by dsimp only [sVBPB56K, j5ToSJet]; rw [hfs, ha1]; exact (h1 ha1).symm, ?_⟩
    simp only [sPB56K, row1SumK, j5ToSJet, j5VBPB, ha3, h3z, ha1, fj_wAbsK_zero_w,
      fj_bool_casesOn_ite, fj_option_casesOn_match, Bool.false_eq_true, ↓reduceIte, Bool.true_and,
      Bool.and_true, h4eq, h5eq, hc4, hc5, hf _ _ hw0, hf _ _ hw1, hf _ _ hw2, hf _ _ hw4, hf _ _
      hw5, Nat.add_eq, Nat.add_zero, Nat.zero_add, Nat.add_assoc]
    cases h4' : box.a.a4 <;> cases h5' : box.a.a5 <;> simp [hw4, hw5, h4', h5', hf _ _ hw2,
      fj_wAbsK_zero_w, Nat.add_assoc]
  · intro ha2; refine ⟨by dsimp only [sVBPB56K, j5ToSJet]; rw [hfs, ha2]; exact (h2 ha2).symm, ?_⟩
    simp only [sPB56K, row2SumK, j5ToSJet, j5VBPB, ha3, h3z, ha2, fj_wAbsK_zero_w,
      fj_bool_casesOn_ite, fj_option_casesOn_match, Bool.false_eq_true, ↓reduceIte, Bool.true_and,
      h4eq, h5eq, hc4, hc5, hf _ _ hw0, hf _ _ hw1, hf _ _ hw2, hf _ _ hw4, hf _ _ hw5, Nat.add_eq,
      Nat.add_zero, Nat.zero_add, Nat.add_assoc]
    cases h4' : box.a.a4 <;> cases h5' : box.a.a5 <;> simp [hw4, hw5, h4', h5', fj_wAbsK_zero_w,
      Nat.add_assoc]
  · intro ha4; refine ⟨by dsimp only [sVBPB56K, j5ToSJet]; rw [hfs, ha4]; exact (h4 ha4).symm, ?_⟩
    simp only [sPB56K, row4SumK, j5ToSJet, j5VBPB, ha3, h3z, ha4, fj_wAbsK_zero_w,
      fj_bool_casesOn_ite, fj_option_casesOn_match, Bool.false_eq_true, ↓reduceIte, h5eq, hc5, hf _
      _ hw0, hf _ _ hw1, hf _ _ hw2, hf _ _ hw5, Nat.add_eq, Nat.add_zero, Nat.zero_add,
      Nat.add_assoc]
    cases h5' : box.a.a5 <;> simp [hw5, h5', fj_wAbsK_zero_w, Nat.add_assoc]
  · intro ha5; refine ⟨by dsimp only [sVBPB56K, j5ToSJet]; rw [hfs, ha5]; exact (h5 ha5).symm, ?_⟩
    simp only [sPB56K, row5SumK, j5ToSJet, j5VBPB, ha3, h3z, ha5, fj_wAbsK_zero_w,
      fj_bool_casesOn_ite, fj_option_casesOn_match, Bool.false_eq_true, ↓reduceIte, hf _ _ hw0, hf _
      _ hw1, hf _ _ hw2, hf _ _ hw4, Nat.add_eq, Nat.add_zero, Nat.zero_add, Nat.add_assoc]

/-! ## Jet Operation Homomorphisms (`SJetEqOn` onto `SJet56` Kernel Ops) -/

private theorem j5_eqOn_add (a : SBoxA) (ha3 : a.a3 = false) (x y : J5) :
    SJetEqOn a (j5ToSJet a (j5Add x y)) (sAddJet56K (j5ToSJet a x) (j5ToSJet a y)) := by
  refine ⟨rfl, ?_, ?_⟩
  · intro i hi; fin_cases i <;> simp_all [j5ToSJet, j5Add, sAddJet56K, addGK, SJet56.getG,
    SVec6.get, SBoxA.get]
  · intro i j hi hj; fin_cases i <;> fin_cases j <;> simp_all [j5ToSJet, j5Add, sAddJet56K, addHK,
    SJet56.getE, SHess6.get, SBoxA.get]

private theorem j5_eqOn_neg (a : SBoxA) (ha3 : a.a3 = false) (x : J5) :
    SJetEqOn a (j5ToSJet a (j5Neg x)) (sSubJet56K (.const .zero) (j5ToSJet a x)) := by
  have hneg : ∀ I : SI, siSub .zero I = siNeg I := fun I => by cases I <;> rfl
  refine ⟨by simp [j5ToSJet, j5Neg, sSubJet56K, SJet56.val, siSubK_eq, siNegK_eq, hneg], ?_, ?_⟩
  · intro i hi; fin_cases i <;> simp_all [j5ToSJet, j5Neg, sSubJet56K, negGK, SJet56.getG,
    SVec6.get, SBoxA.get, siSubK_eq, siNegK_eq, hneg]
  · intro i j hi hj; fin_cases i <;> fin_cases j <;> simp_all [j5ToSJet, j5Neg, sSubJet56K, negHK,
    SJet56.getE, SHess6.get, SBoxA.get, siSubK_eq, siNegK_eq, hneg]

private theorem j5_eqOn_addK (a : SBoxA) (ha3 : a.a3 = false) (x : J5) (c : SI) :
    SJetEqOn a (j5ToSJet a (j5AddK x c)) (sAddJet56K (j5ToSJet a x) (.const c)) := by
  refine ⟨rfl, ?_, ?_⟩
  · intro i hi; fin_cases i <;> simp_all [j5ToSJet, j5AddK, sAddJet56K, SJet56.getG, SVec6.get,
    SBoxA.get, siAddK_eq, fj_siAdd_zero_r]
  · intro i j hi hj; fin_cases i <;> fin_cases j <;> simp_all [j5ToSJet, j5AddK, sAddJet56K,
    SJet56.getE, SHess6.get, SBoxA.get, siAddK_eq, fj_siAdd_zero_r]

private theorem j5_eqOn_mulK (a : SBoxA) (ha3 : a.a3 = false) (x : J5) (c : SI) :
    SJetEqOn a (j5ToSJet a (j5MulK x c)) (sMulJetK56K (j5ToSJet a x) c) := by
  cases c with
  | zero =>
    refine ⟨rfl, ?_, ?_⟩
    · intro i hi; fin_cases i <;> simp_all [j5ToSJet, j5MulK, j5Const, sMulJetK56K, SJet56.getG,
      SVec6.get, SBoxA.get]
    · intro i j hi hj; fin_cases i <;> fin_cases j <;> simp_all [j5ToSJet, j5MulK, j5Const,
      sMulJetK56K, SJet56.getE, SHess6.get, SBoxA.get]
  | pos _ _ =>
    refine ⟨rfl, ?_, ?_⟩
    · intro i hi; fin_cases i <;> simp_all [j5ToSJet, j5MulK, j5MulKBody, sMulJetK56K, mulKGK,
      SJet56.getG, SVec6.get, SBoxA.get]
    · intro i j hi hj; fin_cases i <;> fin_cases j <;> simp_all [j5ToSJet, j5MulK, j5MulKBody,
      sMulJetK56K, mulKHK, SJet56.getE, SHess6.get, SBoxA.get]
  | neg _ _ =>
    refine ⟨rfl, ?_, ?_⟩
    · intro i hi; fin_cases i <;> simp_all [j5ToSJet, j5MulK, j5MulKBody, sMulJetK56K, mulKGK,
      SJet56.getG, SVec6.get, SBoxA.get]
    · intro i j hi hj; fin_cases i <;> fin_cases j <;> simp_all [j5ToSJet, j5MulK, j5MulKBody,
      sMulJetK56K, mulKHK, SJet56.getE, SHess6.get, SBoxA.get]
  | mix _ _ =>
    refine ⟨rfl, ?_, ?_⟩
    · intro i hi; fin_cases i <;> simp_all [j5ToSJet, j5MulK, j5MulKBody, sMulJetK56K, mulKGK,
      SJet56.getG, SVec6.get, SBoxA.get]
    · intro i j hi hj; fin_cases i <;> fin_cases j <;> simp_all [j5ToSJet, j5MulK, j5MulKBody,
      sMulJetK56K, mulKHK, SJet56.getE, SHess6.get, SBoxA.get]

private theorem j5_eqOn_mul (box : SBox56) (ha3 : box.a.a3 = false)
    (haw : ∀ i : Fin 6, box.a.get i = false → box.w.get i = 0) (x y : J5) :
    SJetEqOn box.a (j5ToSJet box.a (j5Mul box.w x y)) (sMulJetS56K box (j5ToSJet box.a x) (j5ToSJet
      box.a y)) := by
  obtain ⟨hvA, _, hA0, hA1, hA2, hA4, hA5⟩ := j5_sVBPB_toSJet box ha3 haw x
  obtain ⟨hvB, _, hB0, hB1, hB2, hB4, hB5⟩ := j5_sVBPB_toSJet box ha3 haw y
  refine ⟨rfl, ?_, ?_⟩
  · intro i hi; fin_cases i <;> simp_all [j5ToSJet, j5Mul, sMulJetS56K, sMulG56K, SJet56.getG,
    SVec6.get, SBoxA.get]
  · intro i j hi hj
    have hAp0 : box.a.a0 = true → (sVBPB56K box (j5ToSJet box.a x)).2.p0 = (j5VBPB box.w x).p0 :=
      fun h => (hA0 h).1
    have hBp0 : box.a.a0 = true → (sVBPB56K box (j5ToSJet box.a y)).2.p0 = (j5VBPB box.w y).p0 :=
      fun h => (hB0 h).1
    have hAp1 : box.a.a1 = true → (sVBPB56K box (j5ToSJet box.a x)).2.p1 = (j5VBPB box.w x).p1 :=
      fun h => (hA1 h).1
    have hBp1 : box.a.a1 = true → (sVBPB56K box (j5ToSJet box.a y)).2.p1 = (j5VBPB box.w y).p1 :=
      fun h => (hB1 h).1
    have hAp2 : box.a.a2 = true → (sVBPB56K box (j5ToSJet box.a x)).2.p2 = (j5VBPB box.w x).p2 :=
      fun h => (hA2 h).1
    have hBp2 : box.a.a2 = true → (sVBPB56K box (j5ToSJet box.a y)).2.p2 = (j5VBPB box.w y).p2 :=
      fun h => (hB2 h).1
    have hAp4 : box.a.a4 = true → (sVBPB56K box (j5ToSJet box.a x)).2.p4 = (j5VBPB box.w x).p4 :=
      fun h => (hA4 h).1
    have hBp4 : box.a.a4 = true → (sVBPB56K box (j5ToSJet box.a y)).2.p4 = (j5VBPB box.w y).p4 :=
      fun h => (hB4 h).1
    have hAp5 : box.a.a5 = true → (sVBPB56K box (j5ToSJet box.a x)).2.p5 = (j5VBPB box.w x).p5 :=
      fun h => (hA5 h).1
    have hBp5 : box.a.a5 = true → (sVBPB56K box (j5ToSJet box.a y)).2.p5 = (j5VBPB box.w y).p5 :=
      fun h => (hB5 h).1
    have hmul_eq : sMulJetS56K box (j5ToSJet box.a x) (j5ToSJet box.a y) =
        .full (siMul56K x.v y.v) (sMulG56K x.v y.v (j5G box.a x) (j5G box.a y))
          (sMulFullHK box.a (sVBPB56K box (j5ToSJet box.a x)).1 (sVBPB56K box (j5ToSJet box.a y)).1
            (sVBPB56K box (j5ToSJet box.a x)).2 (sVBPB56K box (j5ToSJet box.a y)).2
            (match j5ToSJet box.a x with | .full _ _ e => e | _ => sHessZero)
            (match j5ToSJet box.a y with | .full _ _ e => e | _ => sHessZero)) := rfl
    rw [hmul_eq, hvA, hvB]
    fin_cases i <;> fin_cases j <;>
      first
      | (simp only [SBoxA.get, ha3, Bool.false_eq_true] at hi hj; done)
      | (simp only [SBoxA.get, ha3] at hi hj
         simp only [sMulFullHK, SJet56.getE, SHess6.get, Option.getD_some, hi, hj,
           Bool.true_and, Bool.and_true, fj_bool_casesOn_ite, fj_option_casesOn_match, ↓reduceIte,
             Bool.false_eq_true,
           hAp0, hBp0, hAp1, hBp1, hAp2, hBp2, hAp4, hBp4, hAp5, hBp5, forall_true_left]
         simp only [j5ToSJet, j5Mul, SJet56.getE, SHess6.get, Option.getD_some, hi, hj,
           Bool.true_and, Bool.and_true, fj_bool_casesOn_ite, fj_option_casesOn_match, ↓reduceIte,
             Bool.false_eq_true])

private theorem j5_eqOn_unary_of_pb (box : SBox56) (ha3 : box.a.a3 = false)
    (x : J5) (PA : SVec6)
    (h0 : box.a.a0 = true → PA.p0 = (j5VBPB box.w x).p0)
    (h1 : box.a.a1 = true → PA.p1 = (j5VBPB box.w x).p1)
    (h2 : box.a.a2 = true → PA.p2 = (j5VBPB box.w x).p2)
    (h4 : box.a.a4 = true → PA.p4 = (j5VBPB box.w x).p4)
    (h5 : box.a.a5 = true → PA.p5 = (j5VBPB box.w x).p5)
    (uV uFv uFb uSb : SI) :
    let pb := j5VBPB box.w x
    SJetEqOn box.a (j5ToSJet box.a (j5Unary x pb uV uFv uFb uSb))
      (sUnaryJetWithPB56K box.a (j5ToSJet box.a x) PA uV uFv uFb uSb) := by
  refine ⟨rfl, ?_, ?_⟩
  · intro i hi; fin_cases i <;> simp_all [j5ToSJet, j5Unary, sUnaryJetWithPB56K, mulKGK,
    SJet56.getG, SVec6.get, SBoxA.get]
  · intro i j hi hj
    fin_cases i <;> fin_cases j <;>
      first
      | (simp only [SBoxA.get, ha3, Bool.false_eq_true] at hi hj; done)
      | (simp only [SBoxA.get, ha3] at hi hj
         simp only [sUnaryJetWithPB56K, sUnaryFullHK, mulKGK, SJet56.getE, SHess6.get,
           Option.getD_some, hi, hj,
           Bool.true_and, Bool.and_true, fj_bool_casesOn_ite, fj_option_casesOn_match, ↓reduceIte,
             Bool.false_eq_true,
           h0, h1, h2, h4, h5, forall_true_left]
         simp only [j5ToSJet, j5Unary, SJet56.getE, SHess6.get, Option.getD_some, hi, hj,
           Bool.true_and, Bool.and_true, fj_bool_casesOn_ite, fj_option_casesOn_match, ↓reduceIte,
             Bool.false_eq_true])

private theorem j5_eqOn_invPos (box : SBox56) (ha3 : box.a.a3 = false)
    (haw : ∀ i : Fin 6, box.a.get i = false → box.w.get i = 0)
    {x r : J5} (h : j5InvPos box.w x = some r) :
    ∃ R, sInvJet56K true box (j5ToSJet box.a x) = some R ∧ SJetEqOn box.a (j5ToSJet box.a r) R := by
  obtain ⟨hv, _, h0, h1, h2, h4, h5⟩ := j5_sVBPB_toSJet box ha3 haw x
  unfold j5InvPos at h
  cases hi1 : siInvPos56K x.v with
  | none => simp [hi1] at h
  | some invV =>
    simp [hi1] at h
    cases hi2 : siInvPos56K (j5VBPB box.w x).vb with
    | none => simp [hi2] at h
    | some invB =>
      simp [hi2] at h; subst h
      have hs : sInvJet56K true box (j5ToSJet box.a x) =
          some (sUnaryJetWithPB56K box.a (j5ToSJet box.a x) (sVBPB56K box (j5ToSJet box.a x)).2
            invV (siNegK (siMul56K invV invV))
            (siNegK (siMul56K invB invB)) (siDblK (siMul56K (siMul56K invB invB) invB))) := by
        have hdef : sInvJet56K true box (j5ToSJet box.a x) =
            Option.casesOn (siInvPos56K x.v) none fun invV' =>
              Option.casesOn (siInvPos56K (sVBPB56K box (j5ToSJet box.a x)).1) none fun invB' =>
                let invB2 := siMul56K invB' invB'
                some (sUnaryJetWithPB56K box.a (j5ToSJet box.a x) (sVBPB56K box (j5ToSJet box.a
                  x)).2
                  invV' (siNegK (siMul56K invV' invV')) (siNegK invB2) (siDblK (siMul56K invB2
                    invB'))) := rfl
        rw [hdef, hi1, hv, hi2]
      exact ⟨_, hs, j5_eqOn_unary_of_pb box ha3 x _
        (fun h => (h0 h).1) (fun h => (h1 h).1) (fun h => (h2 h).1) (fun h => (h4 h).1) (fun h =>
          (h5 h).1)
        invV (siNegK (siMul56K invV invV))
        (siNegK (siMul56K invB invB)) (siDblK (siMul56K (siMul56K invB invB) invB))⟩

private theorem j5_eqOn_sqrt (box : SBox56) (ha3 : box.a.a3 = false)
    (haw : ∀ i : Fin 6, box.a.get i = false → box.w.get i = 0)
    {p0 p1 p2 p3 : QR} {x r : J5} (h : j5Sqrt box.w p0 p1 p2 p3 x = some r) :
    ∃ R, sSqrtJet56K box p0 p1 p2 p3 (j5ToSJet box.a x) = some R ∧ SJetEqOn box.a (j5ToSJet box.a r)
      R := by
  obtain ⟨hv, _, h0, h1, h2, h4, h5⟩ := j5_sVBPB_toSJet box ha3 haw x
  unfold j5Sqrt at h
  cases h1' : siSqrtBr56K x.v p0 p1 <;> simp [h1'] at h; rename_i uV
  cases h2' : siSqrtBr56K (j5VBPB box.w x).vb p2 p3 <;> simp [h2'] at h; rename_i uB
  cases h3' : siInvPos56K (siDblK uV) <;> simp [h3'] at h; rename_i uFv
  cases h4' : siInvPos56K (siDblK uB) <;> simp [h4'] at h; rename_i uFb
  cases h5' : siInvPos56K (siDblK (j5VBPB box.w x).vb) <;> simp [h5'] at h; rename_i inv2VB; subst h
  have hs : sSqrtJet56K box p0 p1 p2 p3 (j5ToSJet box.a x) =
      some (sUnaryJetWithPB56K box.a (j5ToSJet box.a x) (sVBPB56K box (j5ToSJet box.a x)).2
        uV uFv uFb (siNegK (siMul56K uFb inv2VB))) := by
    have hdef : sSqrtJet56K box p0 p1 p2 p3 (j5ToSJet box.a x) =
        Option.casesOn (siSqrtBr56K x.v p0 p1) none fun uV' =>
          Option.casesOn (siSqrtBr56K (sVBPB56K box (j5ToSJet box.a x)).1 p2 p3) none fun uB' =>
            Option.casesOn (siInvPos56K (siDblK uV')) none fun uFv' =>
              Option.casesOn (siInvPos56K (siDblK uB')) none fun uFb' =>
                Option.casesOn (siInvPos56K (siDblK (sVBPB56K box (j5ToSJet box.a x)).1)) none fun
                  inv2VB' =>
                  some (sUnaryJetWithPB56K box.a (j5ToSJet box.a x) (sVBPB56K box (j5ToSJet box.a
                    x)).2
                    uV' uFv' uFb' (siNegK (siMul56K uFb' inv2VB'))) := rfl
    rw [hdef, h1']; dsimp only; rw [hv, h2']; dsimp only; rw [h3']; dsimp only; rw [h4']; dsimp
      only; rw [h5']
  exact ⟨_, hs, j5_eqOn_unary_of_pb box ha3 x _
    (fun h => (h0 h).1) (fun h => (h1 h).1) (fun h => (h2 h).1) (fun h => (h4 h).1) (fun h => (h5
      h).1)
    uV uFv uFb (siNegK (siMul56K uFb inv2VB))⟩

private theorem j5_eqOn_atan (box : SBox56) (ha3 : box.a.a3 = false)
    (haw : ∀ i : Fin 6, box.a.get i = false → box.w.get i = 0) (x : J5) :
    ∃ R, sAtanJet56K box (j5ToSJet box.a x) = some R ∧ SJetEqOn box.a (j5ToSJet box.a (j5Atan box.w
      x)) R := by
  obtain ⟨hv, _, h0, h1, h2, h4, h5⟩ := j5_sVBPB_toSJet box ha3 haw x
  have hs : sAtanJet56K box (j5ToSJet box.a x) =
      some (sUnaryJetWithPB56K box.a (j5ToSJet box.a x) (sVBPB56K box (j5ToSJet box.a x)).2
        (siAtanValue56K x.v) (siAtanFirst56K x.v)
        (siAtanFirst56K (j5VBPB box.w x).vb) (siCapTight56K (j5VBPB box.w x).vb)) := by
    have hdef : sAtanJet56K box (j5ToSJet box.a x) =
        some (sUnaryJetWithPB56K box.a (j5ToSJet box.a x) (sVBPB56K box (j5ToSJet box.a x)).2
          (siAtanValue56K x.v) (siAtanFirst56K x.v)
          (siAtanFirst56K (sVBPB56K box (j5ToSJet box.a x)).1) (siCapTight56K (sVBPB56K box
            (j5ToSJet box.a x)).1)) := rfl
    rw [hdef, hv]
  exact ⟨_, hs, j5_eqOn_unary_of_pb box ha3 x _
    (fun h => (h0 h).1) (fun h => (h1 h).1) (fun h => (h2 h).1) (fun h => (h4 h).1) (fun h => (h5
      h).1)
    (siAtanValue56K x.v) (siAtanFirst56K x.v)
    (siAtanFirst56K (j5VBPB box.w x).vb) (siCapTight56K (j5VBPB box.w x).vb)⟩

private theorem j5_eqOn_mulAff0 (box : SBox56) (ha3 : box.a.a3 = false)
    (haw : ∀ i : Fin 6, box.a.get i = false → box.w.get i = 0) (av s : SI) (x : J5) :
    SJetEqOn box.a (j5ToSJet box.a (j5MulAff0 box.w av s x))
      (tetraMulAff0K box av s (j5ToSJet box.a x)) := by
  obtain ⟨_, _, h0, h1, h2, h4, h5⟩ := j5_sVBPB_toSJet box ha3 haw x
  have hp0 : box.a.a0 = true → (sPB56K box (j5ToSJet box.a x)).p0 = (j5PB box.w x).p0 := fun h =>
    (h0 h).2
  have hp1 : box.a.a1 = true → (sPB56K box (j5ToSJet box.a x)).p1 = (j5PB box.w x).p1 := fun h =>
    (h1 h).2
  have hp2 : box.a.a2 = true → (sPB56K box (j5ToSJet box.a x)).p2 = (j5PB box.w x).p2 := fun h =>
    (h2 h).2
  have hp4 : box.a.a4 = true → (sPB56K box (j5ToSJet box.a x)).p4 = (j5PB box.w x).p4 := fun h =>
    (h4 h).2
  have hp5 : box.a.a5 = true → (sPB56K box (j5ToSJet box.a x)).p5 = (j5PB box.w x).p5 := fun h =>
    (h5 h).2
  dsimp only [j5ToSJet] at hp0 hp1 hp2 hp4 hp5
  simp only [fj_bool_casesOn_ite] at hp0 hp1 hp2 hp4 hp5
  refine ⟨rfl, ?_, ?_⟩
  · intro i hi; fin_cases i <;> simp_all [j5ToSJet, j5MulAff0, tetraMulAff0K, SJet56.getG,
    SVec6.get, SBoxA.get]
  · intro i j hi hj
    fin_cases i <;> fin_cases j <;>
      first
      | (simp only [SBoxA.get, ha3, Bool.false_eq_true] at hi hj; done)
      | (simp only [SBoxA.get, ha3] at hi hj
         dsimp only [tetraMulAff0K, j5ToSJet]
         simp only [fj_bool_casesOn_ite]
         simp only [hi, hj, Bool.true_and, Bool.and_true, ↓reduceIte, forall_true_left] at hp0 hp1
           hp2 hp4 hp5 ⊢
         try simp only [hp0]
         try simp only [hp1]
         try simp only [hp2]
         try simp only [hp4]
         try simp only [hp5]
         simp only [j5MulAff0, j5ToSJet, SJet56.getE, SHess6.get, Option.getD_some, hi, hj, id_eq,
           Bool.true_and, Bool.and_true, fj_bool_casesOn_ite, fj_option_casesOn_match, ↓reduceIte,
             Bool.false_eq_true])

private theorem j5_eqOn_mulAff1 (box : SBox56) (ha3 : box.a.a3 = false)
    (haw : ∀ i : Fin 6, box.a.get i = false → box.w.get i = 0) (av s : SI) (x : J5) :
    SJetEqOn box.a (j5ToSJet box.a (j5MulAff1 box.w av s x))
      (tetraMulAff1K box av s (j5ToSJet box.a x)) := by
  obtain ⟨_, _, h0, h1, h2, h4, h5⟩ := j5_sVBPB_toSJet box ha3 haw x
  have hp0 : box.a.a0 = true → (sPB56K box (j5ToSJet box.a x)).p0 = (j5PB box.w x).p0 := fun h =>
    (h0 h).2
  have hp1 : box.a.a1 = true → (sPB56K box (j5ToSJet box.a x)).p1 = (j5PB box.w x).p1 := fun h =>
    (h1 h).2
  have hp2 : box.a.a2 = true → (sPB56K box (j5ToSJet box.a x)).p2 = (j5PB box.w x).p2 := fun h =>
    (h2 h).2
  have hp4 : box.a.a4 = true → (sPB56K box (j5ToSJet box.a x)).p4 = (j5PB box.w x).p4 := fun h =>
    (h4 h).2
  have hp5 : box.a.a5 = true → (sPB56K box (j5ToSJet box.a x)).p5 = (j5PB box.w x).p5 := fun h =>
    (h5 h).2
  dsimp only [j5ToSJet] at hp0 hp1 hp2 hp4 hp5
  simp only [fj_bool_casesOn_ite] at hp0 hp1 hp2 hp4 hp5
  refine ⟨rfl, ?_, ?_⟩
  · intro i hi; fin_cases i <;> simp_all [j5ToSJet, j5MulAff1, tetraMulAff1K, SJet56.getG,
    SVec6.get, SBoxA.get]
  · intro i j hi hj
    fin_cases i <;> fin_cases j <;>
      first
      | (simp only [SBoxA.get, ha3, Bool.false_eq_true] at hi hj; done)
      | (simp only [SBoxA.get, ha3] at hi hj
         dsimp only [tetraMulAff1K, j5ToSJet]
         simp only [fj_bool_casesOn_ite]
         simp only [hi, hj, Bool.true_and, Bool.and_true, ↓reduceIte, forall_true_left] at hp0 hp1
           hp2 hp4 hp5 ⊢
         try simp only [hp0]
         try simp only [hp1]
         try simp only [hp2]
         try simp only [hp4]
         try simp only [hp5]
         simp only [j5MulAff1, j5ToSJet, SJet56.getE, SHess6.get, Option.getD_some, hi, hj, id_eq,
           Bool.true_and, Bool.and_true, fj_bool_casesOn_ite, fj_option_casesOn_match, ↓reduceIte,
             Bool.false_eq_true])

private theorem j5_eqOn_mulAff2 (box : SBox56) (ha3 : box.a.a3 = false)
    (haw : ∀ i : Fin 6, box.a.get i = false → box.w.get i = 0) (av s : SI) (x : J5) :
    SJetEqOn box.a (j5ToSJet box.a (j5MulAff2 box.w av s x))
      (tetraMulAff2K box av s (j5ToSJet box.a x)) := by
  obtain ⟨_, _, h0, h1, h2, h4, h5⟩ := j5_sVBPB_toSJet box ha3 haw x
  have hp0 : box.a.a0 = true → (sPB56K box (j5ToSJet box.a x)).p0 = (j5PB box.w x).p0 := fun h =>
    (h0 h).2
  have hp1 : box.a.a1 = true → (sPB56K box (j5ToSJet box.a x)).p1 = (j5PB box.w x).p1 := fun h =>
    (h1 h).2
  have hp2 : box.a.a2 = true → (sPB56K box (j5ToSJet box.a x)).p2 = (j5PB box.w x).p2 := fun h =>
    (h2 h).2
  have hp4 : box.a.a4 = true → (sPB56K box (j5ToSJet box.a x)).p4 = (j5PB box.w x).p4 := fun h =>
    (h4 h).2
  have hp5 : box.a.a5 = true → (sPB56K box (j5ToSJet box.a x)).p5 = (j5PB box.w x).p5 := fun h =>
    (h5 h).2
  dsimp only [j5ToSJet] at hp0 hp1 hp2 hp4 hp5
  simp only [fj_bool_casesOn_ite] at hp0 hp1 hp2 hp4 hp5
  refine ⟨rfl, ?_, ?_⟩
  · intro i hi; fin_cases i <;> simp_all [j5ToSJet, j5MulAff2, tetraMulAff2K, SJet56.getG,
    SVec6.get, SBoxA.get]
  · intro i j hi hj
    fin_cases i <;> fin_cases j <;>
      first
      | (simp only [SBoxA.get, ha3, Bool.false_eq_true] at hi hj; done)
      | (simp only [SBoxA.get, ha3] at hi hj
         dsimp only [tetraMulAff2K, j5ToSJet]
         simp only [fj_bool_casesOn_ite]
         simp only [hi, hj, Bool.true_and, Bool.and_true, ↓reduceIte, forall_true_left] at hp0 hp1
           hp2 hp4 hp5 ⊢
         try simp only [hp0]
         try simp only [hp1]
         try simp only [hp2]
         try simp only [hp4]
         try simp only [hp5]
         simp only [j5MulAff2, j5ToSJet, SJet56.getE, SHess6.get, Option.getD_some, hi, hj, id_eq,
           Bool.true_and, Bool.and_true, fj_bool_casesOn_ite, fj_option_casesOn_match, ↓reduceIte,
             Bool.false_eq_true])

/-! ## Closed-Form `J5Pre` Exact Match to `AnalyticTetra56` (`a3 = false`) -/

private theorem j5ToSJet_mkJ5Pre_delta (box : SBox56) (ha3 : box.a.a3 = false) :
    j5ToSJet box.a (mkJ5Pre box).delta = (mkTetraPre56 box).delta := by
  cases h0 : box.a.a0 <;> cases h1 : box.a.a1 <;> cases h2 : box.a.a2 <;>
    cases h4 : box.a.a4 <;> cases h5 : box.a.a5 <;>
    simp [j5ToSJet, mkJ5Pre, mkTetraPre56, h0, h1, h2, h4, h5, ha3]

private theorem j5ToSJet_mkJ5EulerA2 (box : SBox56) (ha3 : box.a.a3 = false) :
    j5ToSJet box.a (mkJ5EulerA2 (mkJ5Pre box)) = mkEulerA2Jet56 box.a (mkTetraPre56 box) := by
  cases h0 : box.a.a0 <;> cases h1 : box.a.a1 <;> cases h2 : box.a.a2 <;>
    cases h4 : box.a.a4 <;> cases h5 : box.a.a5 <;>
    simp [j5ToSJet, mkJ5EulerA2, mkEulerA2Jet56, mkJ5Pre, mkTetraPre56, h0, h1, h2, h4, h5, ha3]

private theorem j5ToSJet_mkJ5D4_0 (box : SBox56) (ha3 : box.a.a3 = false) :
    j5ToSJet box.a (mkJ5D4_0 (mkJ5Pre box)) = mkD4Jet0 box.a (mkTetraPre56 box) := by
  cases h0 : box.a.a0 <;> cases h1 : box.a.a1 <;> cases h2 : box.a.a2 <;>
    cases h4 : box.a.a4 <;> cases h5 : box.a.a5 <;>
    simp [j5ToSJet, mkJ5D4_0, mkD4Jet0, mkJ5Pre, mkTetraPre56, h0, h1, h2, h4, h5, ha3]

private theorem j5ToSJet_mkJ5D4_1 (box : SBox56) (ha3 : box.a.a3 = false) :
    j5ToSJet box.a (mkJ5D4_1 (mkJ5Pre box)) = mkD4Jet1 box.a (mkTetraPre56 box) := by
  cases h0 : box.a.a0 <;> cases h1 : box.a.a1 <;> cases h2 : box.a.a2 <;>
    cases h4 : box.a.a4 <;> cases h5 : box.a.a5 <;>
    simp [j5ToSJet, mkJ5D4_1, mkD4Jet1, mkJ5Pre, mkTetraPre56, h0, h1, h2, h4, h5, ha3]

private theorem j5ToSJet_mkJ5D4_2 (box : SBox56) (ha3 : box.a.a3 = false) :
    j5ToSJet box.a (mkJ5D4_2 (mkJ5Pre box)) = mkD4Jet2 box.a (mkTetraPre56 box) := by
  cases h0 : box.a.a0 <;> cases h1 : box.a.a1 <;> cases h2 : box.a.a2 <;>
    cases h4 : box.a.a4 <;> cases h5 : box.a.a5 <;>
    simp [j5ToSJet, mkJ5D4_2, mkD4Jet2, mkJ5Pre, mkTetraPre56, h0, h1, h2, h4, h5, ha3]

/-! ## Exact Leaf-Checker Soundness (`a3 = false`) -/

private abbrev j5QuadRes (x : SN) (vLo : Nat) : Bool :=
  SN.casesOn x
    (fun tot => Nat.ble (tot + 1) vLo)
    (fun tot => if Nat.beq tot Nat.zero = true then Nat.ble (Nat.succ Nat.zero) vLo else true)

private theorem j5_quadRes_congr {x y : SN} {vLo : Nat} (h : fjSnZ x = fjSnZ y) :
    j5QuadRes x vLo = j5QuadRes y vLo := by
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

theorem j5SlackOk_eq (box : SBox56) (ha3 : box.a.a3 = false)
    (haw : ∀ i : Fin 6, box.a.get i = false → box.w.get i = 0) (r : J5) :
    j5SlackOk box r = sSlackOk56K box (j5ToSJet box.a r) := by
  obtain ⟨hw0, hw1, hw2, hw3, hw4, hw5⟩ := j5_w_eq_zero box haw
  have h3z : box.w.w3 = 0 := hw3 ha3
  have hf : ∀ (b : Bool) (w : Nat), (b = false → w = 0) → ∀ y : SI, wAbsK w (if b = true then y else
    .zero) = wAbsK w y :=
    fun b w hw y => by cases h : b <;> simp [hw, h, fj_wAbsK_zero_w]
  have hmb : ∀ (b : Bool) (w k : Nat), (b = false → w = 0) → (if b = true then w * k else 0) = w * k
    :=
    fun b w k hw => by cases h : b <;> simp [hw, h]
  have hmb2 : ∀ (b : Bool) (w k : Nat), (b = false → w = 0) → (if b = true then if b = true then w *
    k else 0 else 0) = w * k :=
    fun b w k hw => by cases h : b <;> simp [hw, h]
  have h4eq : ∀ (a : Bool) (z0 z1 z2 z4 : SI),
      (match (if a = true then some ({ e40 := z0, e41 := z1, e42 := z2, e43 := .zero, e44 := z4 } :
        SRow4) else none) with
       | none => (0 : Nat)
       | some s => wAbsK box.w.w0 s.e40 + wAbsK box.w.w1 s.e41 + wAbsK box.w.w2 s.e42 + wAbsK
         box.w.w4 s.e44) =
      if a = true then wAbsK box.w.w0 z0 + wAbsK box.w.w1 z1 + wAbsK box.w.w2 z2 + wAbsK box.w.w4 z4
        else 0 := fun a _ _ _ _ => by cases a <;> simp
  have h5eq : ∀ (a : Bool) (z0 z1 z2 z4 z5 : SI),
      (match (if a = true then some ({ e50 := z0, e51 := z1, e52 := z2, e53 := .zero, e54 := z4, e55
        := z5 } : SRow5) else none) with
       | none => (0 : Nat)
       | some s => wAbsK box.w.w0 s.e50 + wAbsK box.w.w1 s.e51 + wAbsK box.w.w2 s.e52 + wAbsK
         box.w.w4 s.e54 + wAbsK box.w.w5 s.e55) =
      if a = true then wAbsK box.w.w0 z0 + wAbsK box.w.w1 z1 + wAbsK box.w.w2 z2 + wAbsK box.w.w4 z4
        + wAbsK box.w.w5 z5 else 0 := fun a _ _ _ _ _ => by cases a <;> simp
  have herr : gradSum56K box.w (j5G box.a r) + (sFullSumsK box.w box.a (j5E box.a r)).herr =
      natCeilShift56K (wAbsK box.w.w0 r.g0 + wAbsK box.w.w1 r.g1 + wAbsK box.w.w2 r.g2 + wAbsK
        box.w.w4 r.g4 + wAbsK box.w.w5 r.g5) +
      natCeilShift57K (box.w.w0 * natCeilShift56K (wAbsK box.w.w0 r.e00 + wAbsK box.w.w1 r.e10 +
        wAbsK box.w.w2 r.e20 + wAbsK box.w.w4 r.e40 + wAbsK box.w.w5 r.e50) +
        box.w.w1 * natCeilShift56K (wAbsK box.w.w0 r.e10 + wAbsK box.w.w1 r.e11 + wAbsK box.w.w2
          r.e21 + wAbsK box.w.w4 r.e41 + wAbsK box.w.w5 r.e51) +
        box.w.w2 * natCeilShift56K (wAbsK box.w.w0 r.e20 + wAbsK box.w.w1 r.e21 + wAbsK box.w.w2
          r.e22 + wAbsK box.w.w4 r.e42 + wAbsK box.w.w5 r.e52) +
        box.w.w4 * natCeilShift56K (wAbsK box.w.w0 r.e40 + wAbsK box.w.w1 r.e41 + wAbsK box.w.w2
          r.e42 + wAbsK box.w.w4 r.e44 + wAbsK box.w.w5 r.e54) +
        box.w.w5 * natCeilShift56K (wAbsK box.w.w0 r.e50 + wAbsK box.w.w1 r.e51 + wAbsK box.w.w2
          r.e52 + wAbsK box.w.w4 r.e54 + wAbsK box.w.w5 r.e55)) := by
    simp only [gradSum56K, j5G, j5E, sFullSumsK, row5SumK, ha3, h3z,
      fj_wAbsK_zero_w, fj_natCeilShift56K_zero, fj_bool_casesOn_ite, fj_option_casesOn_match,
      Bool.false_eq_true, ↓reduceIte, h4eq, h5eq,
      hf _ _ hw0, hf _ _ hw1, hf _ _ hw2, hf _ _ hw4, hf _ _ hw5,
      hmb2 _ _ _ hw0, hmb2 _ _ _ hw1, hmb2 _ _ _ hw2, hmb2 _ _ _ hw4, hmb2 _ _ _ hw5,
      hmb _ _ _ hw0, hmb _ _ _ hw1, hmb _ _ _ hw2, hmb _ _ _ hw4, hmb _ _ _ hw5,
      Nat.add_eq, Nat.mul_eq, Nat.add_zero, Nat.zero_add, Nat.zero_mul, Nat.mul_zero, Nat.add_assoc]
    cases h0' : box.a.a0 <;> cases h1' : box.a.a1 <;> cases h2' : box.a.a2 <;> cases h4' : box.a.a4
      <;> cases h5' : box.a.a5 <;>
      simp [hw0, hw1, hw2, hw4, hw5, h0', h1', h2', h4', h5', fj_wAbsK_zero_w, Nat.add_assoc]
  have hfs : sFullSumsK box.w box.a (match j5ToSJet box.a r with | .full _ _ e => e | _ =>
    sHessZero) =
      sFullSumsK box.w box.a (j5E box.a r) := by
    cases h1' : box.a.a1 <;> cases h2' : box.a.a2 <;> cases h4' : box.a.a4 <;> cases h5' : box.a.a5
      <;>
      simp only [j5ToSJet, j5E, sFullSumsK, row5SumK, h1', h2', h4', h5', ha3, h3z,
        hw1, hw2, hw4, hw5, fj_wAbsK_zero_w, fj_natCeilShift56K_zero,
        fj_bool_casesOn_ite, fj_option_casesOn_match,
        Bool.false_eq_true, Bool.and_true, Bool.and_false, Bool.true_and, Bool.false_and,
          ↓reduceIte,
        Nat.add_eq, Nat.mul_eq, Nat.add_zero, Nat.zero_add, Nat.zero_mul, Nat.mul_zero,
        hf _ _ hw0]
  cases hv : r.v with
  | zero => simp [j5SlackOk, sSlackOk56K, j5ToSJet, SJet56.val, hv]
  | neg _ _ => simp [j5SlackOk, sSlackOk56K, j5ToSJet, SJet56.val, hv]
  | mix _ _ => simp [j5SlackOk, sSlackOk56K, j5ToSJet, SJet56.val, hv]
  | pos lo hi =>
    dsimp only [j5SlackOk, sSlackOk56K, j5ToSJet, SJet56.val]
    rw [hv]
    have hfs' : (sFullSumsK box.w box.a (match j5ToSJet box.a r with | .full _ _ e => e | _ =>
      sHessZero)).herr =
        (sFullSumsK box.w box.a (j5E box.a r)).herr := congrArg SFullSums.herr hfs
    change Nat.ble (Nat.add (Nat.add _ _) 1) lo =
      Nat.ble (Nat.add (Nat.add (gradSum56K box.w (j5G box.a r))
        (sFullSumsK box.w box.a (match j5ToSJet box.a r with | .full _ _ e => e | _ =>
          sHessZero)).herr) 1) lo
    rw [hfs']
    refine congrArg (fun n => Nat.ble (Nat.add n 1) lo) ?_
    rw [show (gradSum56K box.w (j5G box.a r)).add (sFullSumsK box.w box.a (j5E box.a r)).herr =
      gradSum56K box.w (j5G box.a r) + (sFullSumsK box.w box.a (j5E box.a r)).herr from rfl, herr]
    simp only [Nat.add_eq, Nat.mul_eq]

theorem j5CheckQuadCert_eq (box : SBox56) (ha3 : box.a.a3 = false) (r : J5) :
    j5CheckQuadCert box r = sCheckQuadCert56 box (j5ToSJet box.a r) := by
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
  | zero => simp [j5CheckQuadCert, sCheckQuadCert56, j5ToSJet, SJet56.val, hv]
  | neg _ _ => simp [j5CheckQuadCert, sCheckQuadCert56, j5ToSJet, SJet56.val, hv]
  | mix _ _ => simp [j5CheckQuadCert, sCheckQuadCert56, j5ToSJet, SJet56.val, hv]
  | pos lo hi =>
    have hsi : ∀ (b : Bool) (x : SI), (if b = true then siAbsK (if b = true then x else SI.zero)
      else 0) = if b = true then siAbsK x else 0 := fun b _ => by cases b <;> rfl
    have hlhs : ∀ (c0 c1 c2 c4 c5 : SN),
        j5QuadRes (snAdd (snAdd (snAdd c0 c1) c2) (snAdd c4 c5)) lo =
        j5QuadRes (snAdd (snAdd (snAdd c0 c1) (snAdd c2 snZero)) (snAdd c4 c5)) lo :=
      fun _ _ _ _ _ => j5_quadRes_congr (vLo := lo) (by simp only [fj_snZ_snAdd, fj_snZ_snZero,
        add_zero, add_assoc])
    dsimp only [j5CheckQuadCert, sCheckQuadCert56, j5ToSJet, SJet56.val]
    rw [hv, ha3]
    cases h4' : box.a.a4 <;> cases h5' : box.a.a5 <;>
      (simp only [h4', h5', hQ0, hQg, habs, hsi, fj_bool_casesOn_ite, fj_option_casesOn_match,
          fj_natCeilDiv_zero,
         Bool.false_eq_true, ↓reduceIte, hadd0r, hadd0l, hmul0l, Nat.add_zero, Nat.zero_add,
           Nat.zero_mul, Nat.mul_zero];
       exact hlhs _ _ _ _ _)

private theorem j5_chol_eq_aux (vLo : Nat) (a0 a1 a2 a4 a5 : Bool) (w0 w1 w2 w3 w4 w5 : Nat)
    (lam0 lam1 lam2 lam3 lam4 lam5 : Nat)
    (a00 a11 a22 a44 a55 : SN)
    (p10 p20 p21 p40 p41 p42 p50 p51 p52 p54 : SN)
    (g0 g1 g2 g4 g5 : SN) (rg0 rg1 rg2 rg4 rg5 : Nat)
    (d0 d1 d2 d4 d5 : Nat)
    (l10 l20 l40 l50 l21 l41 l51 l42 l52 l54 : SN)
    (y1 y2 y4 y5 : SN)
    (q10a q10b q20a q20b q21a q21b q40a q40b q41a q41b q42a q42b q50a q50b q51a q51b q52a q52b q54a
      q54b : SN) :
    sCholCheckCosts vLo a0 a1 a2 false a4 a5 w0 w1 w2 w3 w4 w5
      lam0 lam1 lam2 lam3 lam4 lam5
      a00 a11 a22 snZero a44 a55
      p10 p20 p21 snZero snZero snZero p40 p41 p42 snZero p50 p51 p52 snZero p54
      g0 g1 g2 snZero g4 g5 rg0 rg1 rg2 Nat.zero rg4 rg5
      d0 d1 d2 (Nat.succ Nat.zero) d4 d5
      l10 l20 l21 snZero snZero snZero l40 l41 l42 snZero l50 l51 l52 snZero l54
      y1 y2 snZero y4 y5
      q10a q10b q20a q20b q21a q21b snZero snZero snZero snZero snZero snZero
      q40a q40b q41a q41b q42a q42b snZero snZero
      q50a q50b q51a q51b q52a q52b snZero snZero q54a q54b =
    (let lin0 := Bool.casesOn a0 0 (snNatCeilShift56 (Nat.mul rg0 w0))
     let lin1 := Bool.casesOn a1 0 (snNatCeilShift56 (Nat.mul (Nat.add (snBracketRes g1 (snAdd q10a
       y1) (snAdd q10b y1)) rg1) w1))
     let lin2 := Bool.casesOn a2 0 (snNatCeilShift56 (Nat.mul (Nat.add (snBracketRes g2 (snAdd
       (snAdd q20a q21a) y2) (snAdd (snAdd q20b q21b) y2)) rg2) w2))
     let lin4 := Bool.casesOn a4 0 (snNatCeilShift56 (Nat.mul (Nat.add (snBracketRes g4 (snAdd
       (snAdd (snAdd q40a q41a) q42a) y4) (snAdd (snAdd (snAdd q40b q41b) q42b) y4)) rg4) w4))
     let lin5 := Bool.casesOn a5 0 (snNatCeilShift56 (Nat.mul (Nat.add (snBracketRes g5 (snAdd
       (snAdd (snAdd (snAdd q50a q51a) q52a) q54a) y5) (snAdd (snAdd (snAdd (snAdd q50b q51b) q52b)
       q54b) y5)) rg5) w5))
     let totLin := Nat.add (Nat.add (Nat.add lin0 lin1) lin2) (Nat.add lin4 lin5)
     let q0 := Bool.casesOn a0 0 (let ay := snAbs g0; snNatCeilDiv (Nat.mul ay ay) (Nat.mul 2 d0))
     let q1 := Bool.casesOn a1 0 (let ay := snAbs y1; snNatCeilDiv (Nat.mul ay ay) (Nat.mul 2 d1))
     let q2 := Bool.casesOn a2 0 (let ay := snAbs y2; snNatCeilDiv (Nat.mul ay ay) (Nat.mul 2 d2))
     let q4 := Bool.casesOn a4 0 (let ay := snAbs y4; snNatCeilDiv (Nat.mul ay ay) (Nat.mul 2 d4))
     let q5 := Bool.casesOn a5 0 (let ay := snAbs y5; snNatCeilDiv (Nat.mul ay ay) (Nat.mul 2 d5))
     let totQ := Nat.add (Nat.add (Nat.add q0 q1) q2) (Nat.add q4 q5)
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
        let r40 := Bool.casesOn a4 0 (Bool.casesOn a0 0 (let p := fcL l40 d0; snBracketRes p40 p.1
          p.2))
        let r41 := Bool.casesOn a4 0 (Bool.casesOn a1 0 (let p0 : SN × SN := Bool.casesOn a0
          (snZero, snZero) (fcT l40 l10 d0); let p1 := fcL l41 d1; snBracketRes p41 (snAdd p0.1
          p1.1) (snAdd p0.2 p1.2)))
        let r42 := Bool.casesOn a4 0 (Bool.casesOn a2 0 (let p0 : SN × SN := Bool.casesOn a0
          (snZero, snZero) (fcT l40 l20 d0); let p1 : SN × SN := Bool.casesOn a1 (snZero, snZero)
          (fcT l41 l21 d1); let p2 := fcL l42 d2; snBracketRes p42 (snAdd (snAdd p0.1 p1.1) p2.1)
          (snAdd (snAdd p0.2 p1.2) p2.2)))
        let r50 := Bool.casesOn a5 0 (Bool.casesOn a0 0 (let p := fcL l50 d0; snBracketRes p50 p.1
          p.2))
        let r51 := Bool.casesOn a5 0 (Bool.casesOn a1 0 (let p0 : SN × SN := Bool.casesOn a0
          (snZero, snZero) (fcT l50 l10 d0); let p1 := fcL l51 d1; snBracketRes p51 (snAdd p0.1
          p1.1) (snAdd p0.2 p1.2)))
        let r52 := Bool.casesOn a5 0 (Bool.casesOn a2 0 (let p0 : SN × SN := Bool.casesOn a0
          (snZero, snZero) (fcT l50 l20 d0); let p1 : SN × SN := Bool.casesOn a1 (snZero, snZero)
          (fcT l51 l21 d1); let p2 := fcL l52 d2; snBracketRes p52 (snAdd (snAdd p0.1 p1.1) p2.1)
          (snAdd (snAdd p0.2 p1.2) p2.2)))
        let r54 := Bool.casesOn a5 0 (Bool.casesOn a4 0 (let p0 : SN × SN := Bool.casesOn a0
          (snZero, snZero) (fcT l50 l40 d0); let p1 : SN × SN := Bool.casesOn a1 (snZero, snZero)
          (fcT l51 l41 d1); let p2 : SN × SN := Bool.casesOn a2 (snZero, snZero) (fcT l52 l42 d2);
          let p4 := fcL l54 d4; snBracketRes p54 (snAdd (snAdd (snAdd p0.1 p1.1) p2.1) p4.1) (snAdd
          (snAdd (snAdd p0.2 p1.2) p2.2) p4.2)))
        let sqC (l : SN) (d : Nat) := let a := snAbs l; snNatCeilShift56 (Nat.mul (Nat.mul a a) d)
        let sh0 := Bool.casesOn a0 0 (let mo := Nat.add (Nat.add (Nat.add (snNatCeilDiv (Nat.mul r10
          w1) w0) (snNatCeilDiv (Nat.mul r20 w2) w0)) (snNatCeilDiv (Nat.mul r40 w4) w0))
          (snNatCeilDiv (Nat.mul r50 w5) w0); snNatCeilShift113 (Nat.mul (Nat.mul (Nat.add lam0
          (snSubPos (.pos (Nat.add d0 mo)) a00)) w0) w0))
        let sh1 := Bool.casesOn a1 0 (let md := Nat.add (Bool.casesOn a0 0 (sqC l10 d0)) d1; let mo
          := Nat.add (Nat.add (Nat.add (snNatCeilDiv (Nat.mul r10 w0) w1) (snNatCeilDiv (Nat.mul r21
          w2) w1)) (snNatCeilDiv (Nat.mul r41 w4) w1)) (snNatCeilDiv (Nat.mul r51 w5) w1);
          snNatCeilShift113 (Nat.mul (Nat.mul (Nat.add lam1 (snSubPos (.pos (Nat.add md mo)) a11))
          w1) w1))
        let sh2 := Bool.casesOn a2 0 (let md := Nat.add (Nat.add (Bool.casesOn a0 0 (sqC l20 d0))
          (Bool.casesOn a1 0 (sqC l21 d1))) d2; let mo := Nat.add (Nat.add (Nat.add (snNatCeilDiv
          (Nat.mul r20 w0) w2) (snNatCeilDiv (Nat.mul r21 w1) w2)) (snNatCeilDiv (Nat.mul r42 w4)
          w2)) (snNatCeilDiv (Nat.mul r52 w5) w2); snNatCeilShift113 (Nat.mul (Nat.mul (Nat.add lam2
          (snSubPos (.pos (Nat.add md mo)) a22)) w2) w2))
        let sh4 := Bool.casesOn a4 0 (let md := Nat.add (Nat.add (Nat.add (Bool.casesOn a0 0 (sqC
          l40 d0)) (Bool.casesOn a1 0 (sqC l41 d1))) (Bool.casesOn a2 0 (sqC l42 d2))) d4; let mo :=
          Nat.add (Nat.add (Nat.add (snNatCeilDiv (Nat.mul r40 w0) w4) (snNatCeilDiv (Nat.mul r41
          w1) w4)) (snNatCeilDiv (Nat.mul r42 w2) w4)) (snNatCeilDiv (Nat.mul r54 w5) w4);
          snNatCeilShift113 (Nat.mul (Nat.mul (Nat.add lam4 (snSubPos (.pos (Nat.add md mo)) a44))
          w4) w4))
        let sh5 := Bool.casesOn a5 0 (let md := Nat.add (Nat.add (Nat.add (Nat.add (Bool.casesOn a0
          0 (sqC l50 d0)) (Bool.casesOn a1 0 (sqC l51 d1))) (Bool.casesOn a2 0 (sqC l52 d2)))
          (Bool.casesOn a4 0 (sqC l54 d4))) d5; let mo := Nat.add (Nat.add (Nat.add (snNatCeilDiv
          (Nat.mul r50 w0) w5) (snNatCeilDiv (Nat.mul r51 w1) w5)) (snNatCeilDiv (Nat.mul r52 w2)
          w5)) (snNatCeilDiv (Nat.mul r54 w4) w5); snNatCeilShift113 (Nat.mul (Nat.mul (Nat.add lam5
          (snSubPos (.pos (Nat.add md mo)) a55)) w5) w5))
        let totSh := Nat.add (Nat.add (Nat.add sh0 sh1) sh2) (Nat.add sh4 sh5)
        Nat.ble (Nat.add (Nat.add (Nat.add totLin totSh) totQ) (Nat.succ Nat.zero)) vLo)
       false) := by
  have hadd0r : ∀ x, Nat.add x 0 = x := Nat.add_zero
  have hadd0l : ∀ x, Nat.add 0 x = x := Nat.zero_add
  have hmul0l : ∀ x, Nat.mul 0 x = 0 := Nat.zero_mul
  have hz0 : ∀ x, fjSnZ (snAdd x snZero) = fjSnZ x := fj_snEq_add_zero_r
  have hbr_eq : ∀ (g x1 x2 y1 y2 : SN), fjSnZ x1 = fjSnZ x2 → fjSnZ y1 = fjSnZ y2 →
      snBracketRes g x1 y1 = snBracketRes g x2 y2 := fun _ _ _ _ _ h1 h2 => fj_snBracketRes_congr
        rfl h1 h2
  have hZ1 : ∀ a b c e, fjSnZ (snAdd (snAdd (snAdd (snAdd a b) c) snZero) e) =
      fjSnZ (snAdd (snAdd (snAdd a b) c) e) := fun _ _ _ _ => by simp only [fj_snZ_snAdd,
        fj_snZ_snZero, add_zero]
  have hlin4 : snBracketRes g4 (snAdd (snAdd (snAdd (snAdd q40a q41a) q42a) snZero) y4)
      (snAdd (snAdd (snAdd (snAdd q40b q41b) q42b) snZero) y4) =
      snBracketRes g4 (snAdd (snAdd (snAdd q40a q41a) q42a) y4)
      (snAdd (snAdd (snAdd q40b q41b) q42b) y4) := hbr_eq _ _ _ _ _ (hZ1 ..) (hZ1 ..)
  have hlin5 : snBracketRes g5 (snAdd (snAdd (snAdd (snAdd (snAdd q50a q51a) q52a) snZero) q54a) y5)
      (snAdd (snAdd (snAdd (snAdd (snAdd q50b q51b) q52b) snZero) q54b) y5) =
      snBracketRes g5 (snAdd (snAdd (snAdd (snAdd q50a q51a) q52a) q54a) y5)
      (snAdd (snAdd (snAdd (snAdd q50b q51b) q52b) q54b) y5) :=
    hbr_eq _ _ _ _ _ (by simp only [fj_snZ_snAdd, fj_snZ_snZero, add_zero]) (by simp only
      [fj_snZ_snAdd, fj_snZ_snZero, add_zero])
  have hr54 : ∀ (x0 x1 x2 x4 z0 z1 z2 z4 : SN),
      snBracketRes p54 (snAdd (snAdd (snAdd (snAdd x0 x1) x2) snZero) x4)
        (snAdd (snAdd (snAdd (snAdd z0 z1) z2) snZero) z4) =
      snBracketRes p54 (snAdd (snAdd (snAdd x0 x1) x2) x4)
        (snAdd (snAdd (snAdd z0 z1) z2) z4) := fun _ _ _ _ _ _ _ _ => hbr_eq _ _ _ _ _ (hZ1 ..) (hZ1
          ..)
  have hbr0 : ∀ (b : Bool), Bool.casesOn b 0 0 = 0 := fun b => by cases b <;> rfl
  have hbr0' : ∀ (b : Bool), Bool.casesOn b Nat.zero Nat.zero = Nat.zero := fun b => by cases b <;>
    rfl
  have hbrZ : ∀ (b : Bool), Bool.casesOn b snZero snZero = snZero := fun b => by cases b <;> rfl
  have hbrZZ : ∀ (b : Bool), Bool.casesOn b (snZero, snZero) (snZero, snZero) = (snZero, snZero) :=
    fun b => by cases b <;> rfl
  dsimp only [sCholCheckCosts]
  simp only [hbr0, hbr0', hadd0r, hadd0l, hmul0l, fj_natCeilDiv_zero, Nat.add_zero, Nat.zero_add,
    Nat.zero_mul, Nat.mul_zero,
    hlin4, hlin5, hr54]

theorem j5CheckDualChol_eq (box : SBox56) (ha3 : box.a.a3 = false) (r : J5) (lam : Fin 6 → Nat) :
    j5CheckDualChol box r lam = sCheckDualChol56 box (j5ToSJet box.a r) lam := by
  have hsub0 : ∀ x, fjSnZ (snSub x snZero) = fjSnZ x := fun x => by rw [fj_snZ_snSub, fj_snZ_snZero,
    sub_zero]
  have hsubT0l : ∀ b d, fjSnZ (snSubT snZero b d) = 0 := fj_snSubT_zero_l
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
  have hsubT0_eq : ∀ (a : SN), fjSnZ (snSub a (snSubT snZero snZero 1)) = fjSnZ a :=
    fun a => by rw [fj_snZ_snSub, hsubT0l, sub_zero]
  cases hv : r.v with
  | zero => simp [j5CheckDualChol, sCheckDualChol56, j5ToSJet, SJet56.val, hv]
  | neg _ _ => simp [j5CheckDualChol, sCheckDualChol56, j5ToSJet, SJet56.val, hv]
  | mix _ _ => simp [j5CheckDualChol, sCheckDualChol56, j5ToSJet, SJet56.val, hv]
  | pos lo hi =>
    dsimp only [j5CheckDualChol, sCheckDualChol56, j5ToSJet, SJet56.val]
    rw [hv, ha3]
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
      cases (if b = true then snToPosNat? y else some (Nat.succ Nat.zero)) with | none => rfl | some
        d => exact hfg d
    have stepSome : ∀ (x y : SN) (f g : Nat → Bool),
        x = y → (∀ d, f d = g d) →
        Option.casesOn (motive := fun _ => Bool) (snToPosNat? x) false f =
        Option.casesOn (motive := fun _ => Bool) (snToPosNat? y) false g := by
      intro x y f g hxy hfg; subst hxy
      cases snToPosNat? x with | none => rfl | some d => exact hfg d
    cases ha4 : box.a.a4 <;> cases ha5 : box.a.a5
    · simp only [ha4, ha5, hbr0, hbr0', hite_same, hpair_congr, hgr_congr, hlo_congr, hmid_eq,
      hrad_eq, hrad_p, hlo_id, hlo_pos,
        fj_bool_casesOn_ite, fj_option_casesOn_match,
        Bool.false_eq_true, ↓reduceIte, fj_natCeilDiv_zero, Nat.add_zero, Nat.zero_add,
          Nat.zero_mul, Nat.mul_zero, hadd0r, hmul0l, hsub0r, hsubT0r]
      simp only [← fj_option_casesOn_match]
      apply stepIte; · intro h0; simp only [h0, ↓reduceIte, hrad_p, hadd0r, hmul0l,
        fj_natCeilDiv_zero, Nat.add_zero, Nat.zero_add, Nat.zero_mul, Nat.mul_zero, hsub0r, hsubT0r]
      intro d0
      apply stepIte; · intro h1; simp only [h1, ↓reduceIte, hrad_p, hadd0r, hmul0l,
        fj_natCeilDiv_zero, Nat.add_zero, Nat.zero_add, Nat.zero_mul, Nat.mul_zero, hsub0r, hsubT0r]
      intro d1
      apply stepIte; · intro h2; simp only [h2, ↓reduceIte, hrad_p, hadd0r, hmul0l,
        fj_natCeilDiv_zero, Nat.add_zero, Nat.zero_add, Nat.zero_mul, Nat.mul_zero, hsub0r, hsubT0r]
      intro d2
      simp only [hsub0r, hsubT0r, ← fj_bool_casesOn_ite, hbrZ, hbrZZ]
      symm; rw [j5_chol_eq_aux]
      dsimp only
      simp only [hbr0, hbr0', hadd0r, hmul0l, fj_natCeilDiv_zero, Nat.add_zero, Nat.zero_add,
        Nat.zero_mul, Nat.mul_zero]
    · simp only [ha4, ha5, hbr0, hbr0', hite_same, hpair_congr, hgr_congr, hlo_congr, hmid_eq,
      hrad_eq, hrad_p, hlo_id, hlo_pos,
        fj_bool_casesOn_ite, fj_option_casesOn_match,
        Bool.false_eq_true, ↓reduceIte, fj_natCeilDiv_zero, Nat.add_zero, Nat.zero_add,
          Nat.zero_mul, Nat.mul_zero, hadd0r, hmul0l, hsub0r, hsubT0r]
      simp only [← fj_option_casesOn_match]
      apply stepIte; · intro h0; simp only [h0, ↓reduceIte, hrad_p, hadd0r, hmul0l,
        fj_natCeilDiv_zero, Nat.add_zero, Nat.zero_add, Nat.zero_mul, Nat.mul_zero, hsub0r, hsubT0r]
      intro d0
      apply stepIte; · intro h1; simp only [h1, ↓reduceIte, hrad_p, hadd0r, hmul0l,
        fj_natCeilDiv_zero, Nat.add_zero, Nat.zero_add, Nat.zero_mul, Nat.mul_zero, hsub0r, hsubT0r]
      intro d1
      apply stepIte; · intro h2; simp only [h2, ↓reduceIte, hrad_p, hadd0r, hmul0l,
        fj_natCeilDiv_zero, Nat.add_zero, Nat.zero_add, Nat.zero_mul, Nat.mul_zero, hsub0r, hsubT0r]
      intro d2
      apply stepSome; · simp only [hrad_p, hadd0r, hmul0l, fj_natCeilDiv_zero, Nat.add_zero,
        Nat.zero_add, Nat.zero_mul, Nat.mul_zero, hsub0r, hsubT0r]
      intro d5
      simp only [hsub0r, hsubT0r, ← fj_bool_casesOn_ite, hbrZ, hbrZZ]
      symm; rw [j5_chol_eq_aux]
      dsimp only
      simp only [hbr0, hbr0', hadd0r, hmul0l, fj_natCeilDiv_zero, Nat.add_zero, Nat.zero_add,
        Nat.zero_mul, Nat.mul_zero]
    · simp only [ha4, ha5, hbr0, hbr0', hite_same, hpair_congr, hgr_congr, hlo_congr, hmid_eq,
      hrad_eq, hrad_p, hlo_id, hlo_pos,
        fj_bool_casesOn_ite, fj_option_casesOn_match,
        Bool.false_eq_true, ↓reduceIte, fj_natCeilDiv_zero, Nat.add_zero, Nat.zero_add,
          Nat.zero_mul, Nat.mul_zero, hadd0r, hmul0l, hsub0r, hsubT0r]
      simp only [← fj_option_casesOn_match]
      apply stepIte; · intro h0; simp only [h0, ↓reduceIte, hrad_p, hadd0r, hmul0l,
        fj_natCeilDiv_zero, Nat.add_zero, Nat.zero_add, Nat.zero_mul, Nat.mul_zero, hsub0r, hsubT0r]
      intro d0
      apply stepIte; · intro h1; simp only [h1, ↓reduceIte, hrad_p, hadd0r, hmul0l,
        fj_natCeilDiv_zero, Nat.add_zero, Nat.zero_add, Nat.zero_mul, Nat.mul_zero, hsub0r, hsubT0r]
      intro d1
      apply stepIte; · intro h2; simp only [h2, ↓reduceIte, hrad_p, hadd0r, hmul0l,
        fj_natCeilDiv_zero, Nat.add_zero, Nat.zero_add, Nat.zero_mul, Nat.mul_zero, hsub0r, hsubT0r]
      intro d2
      apply stepSome; · simp only [hrad_p, hadd0r, hmul0l, fj_natCeilDiv_zero, Nat.add_zero,
        Nat.zero_add, Nat.zero_mul, Nat.mul_zero, hsub0r, hsubT0r]
      intro d4
      simp only [hsub0r, hsubT0r, ← fj_bool_casesOn_ite, hbrZ, hbrZZ]
      symm; rw [j5_chol_eq_aux]
      dsimp only
      simp only [hbr0, hbr0', hadd0r, hmul0l, fj_natCeilDiv_zero, Nat.add_zero, Nat.zero_add,
        Nat.zero_mul, Nat.mul_zero]
    · simp only [ha4, ha5, hbr0, hbr0', hite_same, hpair_congr, hgr_congr, hlo_congr, hmid_eq,
      hrad_eq, hrad_p, hlo_id, hlo_pos,
        fj_bool_casesOn_ite, fj_option_casesOn_match,
        Bool.false_eq_true, ↓reduceIte, fj_natCeilDiv_zero, Nat.add_zero, Nat.zero_add,
          Nat.zero_mul, Nat.mul_zero, hadd0r, hmul0l, hsub0r, hsubT0r]
      simp only [← fj_option_casesOn_match]
      apply stepIte; · intro h0; simp only [h0, ↓reduceIte, hrad_p, hadd0r, hmul0l,
        fj_natCeilDiv_zero, Nat.add_zero, Nat.zero_add, Nat.zero_mul, Nat.mul_zero, hsub0r, hsubT0r]
      intro d0
      apply stepIte; · intro h1; simp only [h1, ↓reduceIte, hrad_p, hadd0r, hmul0l,
        fj_natCeilDiv_zero, Nat.add_zero, Nat.zero_add, Nat.zero_mul, Nat.mul_zero, hsub0r, hsubT0r]
      intro d1
      apply stepIte; · intro h2; simp only [h2, ↓reduceIte, hrad_p, hadd0r, hmul0l,
        fj_natCeilDiv_zero, Nat.add_zero, Nat.zero_add, Nat.zero_mul, Nat.mul_zero, hsub0r, hsubT0r]
      intro d2
      apply stepSome; · simp only [hrad_p, hadd0r, hmul0l, fj_natCeilDiv_zero, Nat.add_zero,
        Nat.zero_add, Nat.zero_mul, Nat.mul_zero, hsub0r, hsubT0r]
      intro d4
      apply stepSome; · simp only [hrad_p, hadd0r, hmul0l, fj_natCeilDiv_zero, Nat.add_zero,
        Nat.zero_add, Nat.zero_mul, Nat.mul_zero, hsub0r, hsubT0r]
      intro d5
      simp only [hsub0r, hsubT0r, ← fj_bool_casesOn_ite, hbrZ, hbrZZ]
      symm; rw [j5_chol_eq_aux]

theorem j5CheckMonoDir_eq (box : SBox56) (ha3 : box.a.a3 = false)
    (haw : ∀ i : Fin 6, box.a.get i = false → box.w.get i = 0)
    (r : J5) (dim : Fin 6) (toHi : Bool) :
    j5CheckMonoDir box r dim toHi = sCheckMonoDir56 box (j5ToSJet box.a r) dim toHi := by
  obtain ⟨_, _, h0, h1, h2, h4, h5⟩ := j5_sVBPB_toSJet box ha3 haw r
  have hp0 : box.a.a0 = true → (sPB56 box (j5ToSJet box.a r)).p0 = (j5VBPB box.w r).p0 := fun h =>
    (h0 h).2
  have hp1 : box.a.a1 = true → (sPB56 box (j5ToSJet box.a r)).p1 = (j5VBPB box.w r).p1 := fun h =>
    (h1 h).2
  have hp2 : box.a.a2 = true → (sPB56 box (j5ToSJet box.a r)).p2 = (j5VBPB box.w r).p2 := fun h =>
    (h2 h).2
  have hp4 : box.a.a4 = true → (sPB56 box (j5ToSJet box.a r)).p4 = (j5VBPB box.w r).p4 := fun h =>
    (h4 h).2
  have hp5 : box.a.a5 = true → (sPB56 box (j5ToSJet box.a r)).p5 = (j5VBPB box.w r).p5 := fun h =>
    (h5 h).2
  unfold j5CheckMonoDir sCheckMonoDir56
  fin_cases dim
  · cases h : box.a.a0 <;> simp only [h, hp0, Nat.ble, Nat.beq, forall_true_left,
    fj_bool_casesOn_ite, Bool.false_eq_true, ↓reduceIte] <;> rfl
  · cases h : box.a.a1 <;> simp only [h, hp1, Nat.ble, Nat.beq, forall_true_left,
    fj_bool_casesOn_ite, Bool.false_eq_true, ↓reduceIte] <;> rfl
  · cases h : box.a.a2 <;> simp only [h, hp2, Nat.ble, Nat.beq, forall_true_left,
    fj_bool_casesOn_ite, Bool.false_eq_true, ↓reduceIte] <;> rfl
  · simp [Nat.ble, Nat.beq, ha3]
  · cases h : box.a.a4 <;> simp only [h, hp4, Nat.ble, Nat.beq, forall_true_left,
    fj_bool_casesOn_ite, Bool.false_eq_true, ↓reduceIte] <;> rfl
  · cases h : box.a.a5 <;> simp only [h, hp5, Nat.ble, Nat.beq, forall_true_left,
    fj_bool_casesOn_ite, Bool.false_eq_true, ↓reduceIte] <;> rfl

theorem j5CheckConcave_eq (box : SBox56) (ha3 : box.a.a3 = false) (r : J5) (dim : Fin 6) :
    j5CheckConcave box r dim = sCheckConcave56K box (j5ToSJet box.a r) dim := by
  unfold j5CheckConcave sCheckConcave56K
  fin_cases dim <;> cases h0 : box.a.a0 <;> cases h1 : box.a.a1 <;> cases h2 : box.a.a2 <;>
    cases h4 : box.a.a4 <;> cases h5 : box.a.a5 <;>
    simp [j5ToSJet, Nat.ble, Nat.beq, ha3, h0, h1, h2, h4, h5]

/-! ## Soundness of `j5` Evaluators via `SJetEqOn` -/

private theorem j5_geom_sound {b : CBox6} (hb : V2Sound.SBoxOk (mkSBox56 b) b)
    (ha3 : (mkSBox56 b).a.a3 = false)
    {tags : Nat} {s0 s1 s2 s3 : QR} {sqrtD invEA2 dih0 dih1 dih2 : J5}
    (hsq : j5Sqrt (mkSBox56 b).w s0 s1 s2 s3 (mkJ5Pre (mkSBox56 b)).delta = some sqrtD)
    (hinv : j5InvPos (mkSBox56 b).w (mkJ5EulerA2 (mkJ5Pre (mkSBox56 b))) = some invEA2)
    (hd0 : j5DihAnalytic (mkSBox56 b).w (tags % 4) (mkJ5D4_0 (mkJ5Pre (mkSBox56 b)))
      (j5MulAff0 (mkSBox56 b).w (mkSBox56 b).c.c0 siOne56 (j5MulK sqrtD phSiTwo)) = some dih0)
    (hd1 : j5DihAnalytic (mkSBox56 b).w ((tags / 4) % 4) (mkJ5D4_1 (mkJ5Pre (mkSBox56 b)))
      (j5MulAff1 (mkSBox56 b).w (mkSBox56 b).c.c1 siOne56 (j5MulK sqrtD phSiTwo)) = some dih1)
    (hd2 : j5DihAnalytic (mkSBox56 b).w ((tags / 16) % 4) (mkJ5D4_2 (mkJ5Pre (mkSBox56 b)))
      (j5MulAff2 (mkSBox56 b).w (mkSBox56 b).c.c2 siOne56 (j5MulK sqrtD phSiTwo)) = some dih2) :
    let box := mkSBox56 b
    let sol := j5MulK (j5Atan box.w (j5Mul box.w sqrtD invEA2)) phSiTwo
    ∃ (fSol fD0 fD1 fD2 : (Fin 6 → ℝ) → ℝ),
      V2Sound.SActiveEncl box b fSol (j5ToSJet box.a sol) ∧
      V2Sound.SActiveEncl box b fD0 (j5ToSJet box.a dih0) ∧
      V2Sound.SActiveEncl box b fD1 (j5ToSJet box.a dih1) ∧
      V2Sound.SActiveEncl box b fD2 (j5ToSJet box.a dih2) ∧
      (∀ x, V2Sound.boxMemV2 b x → 0 < AnalyticTetra56Sound.tDeltaY x) ∧
      (∀ x, V2Sound.boxMemV2 b x → fSol x = Real.arctan (Real.sqrt (AnalyticTetra56Sound.tDeltaY x)
        * (AnalyticTetra56Sound.tEulerA2Y x)⁻¹) * 2) ∧
      (∀ x, V2Sound.boxMemV2 b x → fD0 x = Real.pi / 2 + Real.arctan (-(AnalyticTetra56Sound.tD4_0Y
        x) * (x 0 * (Real.sqrt (AnalyticTetra56Sound.tDeltaY x) * 2))⁻¹)) ∧
      (∀ x, V2Sound.boxMemV2 b x → fD1 x = Real.pi / 2 + Real.arctan (-(AnalyticTetra56Sound.tD4_1Y
        x) * (x 1 * (Real.sqrt (AnalyticTetra56Sound.tDeltaY x) * 2))⁻¹)) ∧
      (∀ x, V2Sound.boxMemV2 b x → fD2 x = Real.pi / 2 + Real.arctan (-(AnalyticTetra56Sound.tD4_2Y
        x) * (x 2 * (Real.sqrt (AnalyticTetra56Sound.tDeltaY x) * 2))⁻¹)) := by
  intro box sol
  have haw : ∀ i : Fin 6, box.a.get i = false → box.w.get i = 0 := fun i hi => by
    have := hb.a_eq i; rw [hi] at this; exact Nat.eq_zero_of_not_pos (of_decide_eq_false this.symm)
  have hDel0 := AnalyticTetra56Sound.mkTetraPre56_delta_encl hb
  have hDelJ : V2Sound.SActiveEncl box b AnalyticTetra56Sound.tDeltaY (j5ToSJet box.a (mkJ5Pre
    box).delta) := by
    rwa [j5ToSJet_mkJ5Pre_delta box ha3]
  obtain ⟨Rsq, hRsq, hEqSq⟩ := j5_eqOn_sqrt box ha3 haw hsq
  have hRsq' := sSqrtJet56K_eq box s0 s1 s2 s3 _ ▸ hRsq
  obtain ⟨hDelPos, hSD_R⟩ := V2Sound.sActiveEncl_sqrt hb hDelJ hRsq'
  have hSD := sActiveEncl_of_eqOn (j5ToSJet_isFull _ _) (j5ToSJet_hess_rows _ ha3 _) hEqSq hSD_R
  have h2SD_R := V2Sound.sActiveEncl_mulK hb hSD (V2Sound.sActiveEncl_const 2 fj_siMem_two)
  have h2SD := sActiveEncl_of_eqOn (j5ToSJet_isFull _ _) (j5ToSJet_hess_rows _ ha3 _)
    (j5_eqOn_mulK box.a ha3 sqrtD phSiTwo) (by rw [sMulJetK56K_eq]; exact h2SD_R)
  have hEA2J : V2Sound.SActiveEncl box b AnalyticTetra56Sound.tEulerA2Y (j5ToSJet box.a (mkJ5EulerA2
    (mkJ5Pre box))) := by
    rw [j5ToSJet_mkJ5EulerA2 box ha3]; exact AnalyticTetra56Sound.mkEulerA2Jet56_encl hb
  obtain ⟨Rinv, hRinv, hEqInv⟩ := j5_eqOn_invPos box ha3 haw hinv
  have hinv_R := (V2Sound.sActiveEncl_inv hb hEA2J (by rwa [sInvJet56K_eq] at hRinv)).2
  have hInv := sActiveEncl_of_eqOn (j5ToSJet_isFull _ _) (j5ToSJet_hess_rows _ ha3 _) hEqInv hinv_R
  have hProd_R := V2Sound.sActiveEncl_mulS hb hSD hInv
  have hProd := sActiveEncl_of_eqOn (j5ToSJet_isFull _ _) (j5ToSJet_hess_rows _ ha3 _)
    (j5_eqOn_mul box ha3 haw sqrtD invEA2) (by rw [sMulJetS56K_eq]; exact hProd_R)
  obtain ⟨Rat, hRat, hEqAt⟩ := j5_eqOn_atan box ha3 haw (j5Mul box.w sqrtD invEA2)
  have hAt_R := V2Sound.sActiveEncl_atan hb hProd (by rwa [sAtanJet56K_eq] at hRat)
  have hAt := sActiveEncl_of_eqOn (j5ToSJet_isFull _ _) (j5ToSJet_hess_rows _ ha3 _) hEqAt hAt_R
  have hSol_R := V2Sound.sActiveEncl_mulK hb hAt (V2Sound.sActiveEncl_const 2 fj_siMem_two)
  have hSol := sActiveEncl_of_eqOn (j5ToSJet_isFull _ _) (j5ToSJet_hess_rows _ ha3 _)
    (j5_eqOn_mulK box.a ha3 _ phSiTwo) (by rw [sMulJetK56K_eq]; exact hSol_R)
  have hDih_sound : ∀ (tag : Nat) {fd4 fDen : (Fin 6 → ℝ) → ℝ} {d4 den res : J5},
      V2Sound.SActiveEncl box b fd4 (j5ToSJet box.a d4) →
      V2Sound.SActiveEncl box b fDen (j5ToSJet box.a den) →
      j5DihAnalytic box.w tag d4 den = some res →
      ∃ f, V2Sound.SActiveEncl box b f (j5ToSJet box.a res) ∧
        ∀ x, V2Sound.boxMemV2 b x → f x = Real.pi / 2 + Real.arctan (-(fd4 x) * (fDen x)⁻¹) := by
    intro tag fd4 fDen d4 den res hD4 hDen hdih
    unfold j5DihAnalytic at hdih
    cases hdi : j5InvPos box.w den with
    | none => simp [hdi] at hdih
    | some invDen =>
      simp [hdi] at hdih
      obtain ⟨Ri, hRi, hEqI⟩ := j5_eqOn_invPos box ha3 haw hdi
      have hInvD := sActiveEncl_of_eqOn (j5ToSJet_isFull _ _) (j5ToSJet_hess_rows _ ha3 _) hEqI
        (V2Sound.sActiveEncl_inv hb hDen (by rwa [sInvJet56K_eq] at hRi)).2
      have hNegD := sActiveEncl_of_eqOn (j5ToSJet_isFull _ _) (j5ToSJet_hess_rows _ ha3 _)
        (j5_eqOn_neg box.a ha3 d4) (by rw [sSubJet56K_eq]; exact V2Sound.sActiveEncl_sub hb
          (V2Sound.sActiveEncl_const 0 V2Sound.siMem_zero) hD4)
      set t := j5Mul box.w (j5Neg d4) invDen
      have hT := sActiveEncl_of_eqOn (j5ToSJet_isFull _ _) (j5ToSJet_hess_rows _ ha3 _)
        (j5_eqOn_mul box ha3 haw (j5Neg d4) invDen) (by rw [sMulJetS56K_eq]; exact
          V2Sound.sActiveEncl_mulS hb hNegD hInvD)
      have hTeq : ∀ x, (0 - fd4 x) * (fDen x)⁻¹ = -(fd4 x) * (fDen x)⁻¹ := fun x => by ring
      by_cases ht0 : Nat.beq tag 0 = true
      · simp [ht0] at hdih; subst hdih
        obtain ⟨Ra, hRa, hEqA⟩ := j5_eqOn_atan box ha3 haw t
        have hA := sActiveEncl_of_eqOn (j5ToSJet_isFull _ _) (j5ToSJet_hess_rows _ ha3 _) hEqA
          (V2Sound.sActiveEncl_atan hb hT (by rwa [sAtanJet56K_eq] at hRa))
        have hAdd := sActiveEncl_of_eqOn (j5ToSJet_isFull _ _) (j5ToSJet_hess_rows _ ha3 _)
          (j5_eqOn_addK box.a ha3 _ phSiPi2) (by rw [sAddJet56K_eq]; exact V2Sound.sActiveEncl_add
            hb hA (V2Sound.sActiveEncl_const _ ph_siMem_pi2))
        exact ⟨_, hAdd, fun x _ => by rw [hTeq]; ring⟩
      · have ht0f : Nat.beq tag 0 = false := Bool.eq_false_iff.mpr ht0
        simp only [ht0f, fj_bool_casesOn_ite, Bool.false_eq_true, ↓reduceIte] at hdih
        by_cases ht1 : Nat.beq tag 1 = true
        · simp only [ht1, ↓reduceIte] at hdih
          cases h1m : j5InvPos box.w (j5Sub (j5Const siOne56) t) with
          | none => simp [h1m] at hdih
          | some inv1mt =>
            simp [h1m] at hdih; subst hdih
            have h1mtJ : V2Sound.SActiveEncl box b (fun x => 1 - (0 - fd4 x) * (fDen x)⁻¹) (j5ToSJet
              box.a (j5Sub (j5Const siOne56) t)) := by
              have hs := V2Sound.sActiveEncl_sub hb (V2Sound.sActiveEncl_const 1 V2Sound.siMem_one)
                hT
              have hng : ∀ I : SI, siSubK .zero I = siNegK I := fun I => by cases I <;> rfl
              have hneg_ite : ∀ (b : Bool) (x : SI), siNegK (if b = true then x else SI.zero) = if b
                = true then siNegK x else SI.zero := fun b _ => by cases b <;> rfl
              have heqS : SJetEqOn box.a (j5ToSJet box.a (j5Sub (j5Const siOne56) t)) (sSubJet56K
                (.const siOne56) (j5ToSJet box.a t)) := by
                refine ⟨rfl, ?_, ?_⟩
                · intro i hi; fin_cases i <;> (simp only [j5ToSJet, j5Sub, j5Const, sSubJet56K,
                  negGK, SJet56.getG, SVec6.get, SBoxA.get, hi, ha3, ↓reduceIte, Bool.false_eq_true,
                  fj_bool_casesOn_ite, hng, hneg_ite]; try rfl)
                · intro i j hi hj; fin_cases i <;> fin_cases j <;>
                    first
                    | (simp only [SBoxA.get, ha3, Bool.false_eq_true] at hi hj; done)
                    | (simp only [SBoxA.get, ha3] at hi hj
                       simp only [j5ToSJet, j5Sub, j5Const, sSubJet56K, negHK, SJet56.getE,
                         SHess6.get, Option.getD_some, hi, hj, ha3, Bool.true_and, Bool.and_true,
                         ↓reduceIte, Bool.false_eq_true, fj_bool_casesOn_ite, hng, hneg_ite]
                       try rfl)
              exact sActiveEncl_of_eqOn (j5ToSJet_isFull _ _) (j5ToSJet_hess_rows _ ha3 _) heqS (by
                rw [sSubJet56K_eq]; exact hs)
            obtain ⟨Ri1, hRi1, hEqI1⟩ := j5_eqOn_invPos box ha3 haw h1m
            obtain ⟨hpos1, hInv1_R⟩ := V2Sound.sActiveEncl_inv hb h1mtJ (by rwa [sInvJet56K_eq] at
              hRi1)
            have hInv1 := sActiveEncl_of_eqOn (j5ToSJet_isFull _ _) (j5ToSJet_hess_rows _ ha3 _)
              hEqI1 hInv1_R
            have htp1 := sActiveEncl_of_eqOn (j5ToSJet_isFull _ _) (j5ToSJet_hess_rows _ ha3 _)
              (j5_eqOn_addK box.a ha3 t siOne56) (by rw [sAddJet56K_eq]; exact
                V2Sound.sActiveEncl_add hb hT (V2Sound.sActiveEncl_const 1 V2Sound.siMem_one))
            have hArg := sActiveEncl_of_eqOn (j5ToSJet_isFull _ _) (j5ToSJet_hess_rows _ ha3 _)
              (j5_eqOn_mul box ha3 haw _ inv1mt) (by rw [sMulJetS56K_eq]; exact
                V2Sound.sActiveEncl_mulS hb htp1 hInv1)
            obtain ⟨Ra, hRa, hEqA⟩ := j5_eqOn_atan box ha3 haw _
            have hA := sActiveEncl_of_eqOn (j5ToSJet_isFull _ _) (j5ToSJet_hess_rows _ ha3 _) hEqA
              (V2Sound.sActiveEncl_atan hb hArg (by rwa [sAtanJet56K_eq] at hRa))
            have hAdd := sActiveEncl_of_eqOn (j5ToSJet_isFull _ _) (j5ToSJet_hess_rows _ ha3 _)
              (j5_eqOn_addK box.a ha3 _ phSiPi4) (by rw [sAddJet56K_eq]; exact
                V2Sound.sActiveEncl_add hb hA (V2Sound.sActiveEncl_const _ ph_siMem_pi4))
            refine ⟨_, hAdd, fun x hx => ?_⟩
            have hp : (0 - fd4 x) * (fDen x)⁻¹ < 1 := by have := hpos1 rfl x hx; linarith
            rw [add_comm (Real.arctan _), fj_arctan_shift_lo hp, hTeq]
        · have ht1f : Nat.beq tag 1 = false := Bool.eq_false_iff.mpr ht1
          simp only [ht1f, Bool.false_eq_true, ↓reduceIte] at hdih
          cases h1p : j5InvPos box.w (j5AddK t siOne56) with
          | none => simp [h1p] at hdih
          | some invtp1 =>
            simp [h1p] at hdih; subst hdih
            have htp1 := sActiveEncl_of_eqOn (j5ToSJet_isFull _ _) (j5ToSJet_hess_rows _ ha3 _)
              (j5_eqOn_addK box.a ha3 t siOne56) (by rw [sAddJet56K_eq]; exact
                V2Sound.sActiveEncl_add hb hT (V2Sound.sActiveEncl_const 1 V2Sound.siMem_one))
            obtain ⟨Ri1, hRi1, hEqI1⟩ := j5_eqOn_invPos box ha3 haw h1p
            obtain ⟨hpos1, hInv1_R⟩ := V2Sound.sActiveEncl_inv hb htp1 (by rwa [sInvJet56K_eq] at
              hRi1)
            have hInv1 := sActiveEncl_of_eqOn (j5ToSJet_isFull _ _) (j5ToSJet_hess_rows _ ha3 _)
              hEqI1 hInv1_R
            have htm1 := sActiveEncl_of_eqOn (j5ToSJet_isFull _ _) (j5ToSJet_hess_rows _ ha3 _)
              (j5_eqOn_addK box.a ha3 t (siNegK siOne56))
              (by rw [sAddJet56K_eq]; exact V2Sound.sActiveEncl_add hb hT (V2Sound.sActiveEncl_const
                (-1) (by rw [siNegK_eq]; exact V2Sound.siMem_neg V2Sound.siMem_one)))
            have hArg := sActiveEncl_of_eqOn (j5ToSJet_isFull _ _) (j5ToSJet_hess_rows _ ha3 _)
              (j5_eqOn_mul box ha3 haw _ invtp1) (by rw [sMulJetS56K_eq]; exact
                V2Sound.sActiveEncl_mulS hb htm1 hInv1)
            obtain ⟨Ra, hRa, hEqA⟩ := j5_eqOn_atan box ha3 haw _
            have hA := sActiveEncl_of_eqOn (j5ToSJet_isFull _ _) (j5ToSJet_hess_rows _ ha3 _) hEqA
              (V2Sound.sActiveEncl_atan hb hArg (by rwa [sAtanJet56K_eq] at hRa))
            have hAdd := sActiveEncl_of_eqOn (j5ToSJet_isFull _ _) (j5ToSJet_hess_rows _ ha3 _)
              (j5_eqOn_addK box.a ha3 _ phSiThreePi4) (by rw [sAddJet56K_eq]; exact
                V2Sound.sActiveEncl_add hb hA (V2Sound.sActiveEncl_const _ ph_siMem_threePi4))
            refine ⟨_, hAdd, fun x hx => ?_⟩
            have hp : -1 < (0 - fd4 x) * (fDen x)⁻¹ := by have := hpos1 rfl x hx; linarith
            rw [show (0 - fd4 x) * (fDen x)⁻¹ + -1 = (0 - fd4 x) * (fDen x)⁻¹ - 1 by ring,
              add_comm (Real.arctan _), fj_arctan_shift_hi hp, hTeq]
  have hDen0 := sActiveEncl_of_eqOn (j5ToSJet_isFull _ _) (j5ToSJet_hess_rows _ ha3 _)
    (j5_eqOn_mulAff0 box ha3 haw box.c.c0 siOne56 (j5MulK sqrtD phSiTwo))
    (by rw [AnalyticTetra56Sound.tetraMulAff0K_eq]; exact V2Sound.sActiveEncl_mulS hb
      (fj_linCoord_encl hb 0) h2SD)
  have hDen1 := sActiveEncl_of_eqOn (j5ToSJet_isFull _ _) (j5ToSJet_hess_rows _ ha3 _)
    (j5_eqOn_mulAff1 box ha3 haw box.c.c1 siOne56 (j5MulK sqrtD phSiTwo))
    (by rw [AnalyticTetra56Sound.tetraMulAff1K_eq]; exact V2Sound.sActiveEncl_mulS hb
      (fj_linCoord_encl hb 1) h2SD)
  have hDen2 := sActiveEncl_of_eqOn (j5ToSJet_isFull _ _) (j5ToSJet_hess_rows _ ha3 _)
    (j5_eqOn_mulAff2 box ha3 haw box.c.c2 siOne56 (j5MulK sqrtD phSiTwo))
    (by rw [AnalyticTetra56Sound.tetraMulAff2K_eq]; exact V2Sound.sActiveEncl_mulS hb
      (fj_linCoord_encl hb 2) h2SD)
  have hD4_0 : V2Sound.SActiveEncl box b AnalyticTetra56Sound.tD4_0Y (j5ToSJet box.a (mkJ5D4_0
    (mkJ5Pre box))) := by
    rw [j5ToSJet_mkJ5D4_0 box ha3]; exact AnalyticTetra56Sound.mkD4Jet0_encl hb
  have hD4_1 : V2Sound.SActiveEncl box b AnalyticTetra56Sound.tD4_1Y (j5ToSJet box.a (mkJ5D4_1
    (mkJ5Pre box))) := by
    rw [j5ToSJet_mkJ5D4_1 box ha3]; exact AnalyticTetra56Sound.mkD4Jet1_encl hb
  have hD4_2 : V2Sound.SActiveEncl box b AnalyticTetra56Sound.tD4_2Y (j5ToSJet box.a (mkJ5D4_2
    (mkJ5Pre box))) := by
    rw [j5ToSJet_mkJ5D4_2 box ha3]; exact AnalyticTetra56Sound.mkD4Jet2_encl hb
  obtain ⟨fD0, hFD0, hD0_eq⟩ := hDih_sound (tags % 4) hD4_0 hDen0 hd0
  obtain ⟨fD1, hFD1, hD1_eq⟩ := hDih_sound ((tags / 4) % 4) hD4_1 hDen1 hd1
  obtain ⟨fD2, hFD2, hD2_eq⟩ := hDih_sound ((tags / 16) % 4) hD4_2 hDen2 hd2
  exact ⟨_, fD0, fD1, fD2, hSol, hFD0, hFD1, hFD2, hDelPos, fun _ _ => rfl, hD0_eq, hD1_eq, hD2_eq⟩

/-! ## `checkPhTree5` Reduction to `checkPhTreeDirect` -/

theorem checkPhTree5_eq_direct
    (evs : List (SBox56 → Nat → List QR → Option J5))
    (symPairs : List (Fin 6 × Fin 6)) (cur : CBox6) (tree : LpTreeL2Plus)
    (hv : boxValidB cur.lo cur.hi = true)
    (ha3 : (mkSBox56 cur).a.a3 = false) :
    checkPhTree5 evs symPairs cur tree =
      checkPhTreeDirect (evs.map fun ev box t s => (ev box t s).map (j5ToSJet box.a)) symPairs cur
        tree := by
  induction tree generalizing symPairs cur with
  | k2t tags sqrts =>
    simp only [checkPhTree5, checkPhTreeDirect, checkPhLeaf5, checkPhLeafDirect, hv,
      fj_bool_casesOn_ite, ↓reduceIte, List.getElem?_map]
    cases evs[0]? with
    | none => rfl
    | some ev =>
      simp only [Option.map_some]
      cases ev (mkSBox56 cur) tags sqrts with
      | none => rfl
      | some r => simp only [Option.map_some]; exact j5SlackOk_eq (mkSBox56 cur) ha3
        (fj_w_zero_of_a_false cur) r
  | quad tags sqrts =>
    simp only [checkPhTree5, checkPhTreeDirect, checkPhLeaf5, checkPhLeafDirect, hv,
      fj_bool_casesOn_ite, ↓reduceIte, List.getElem?_map]
    cases evs[0]? with
    | none => rfl
    | some ev =>
      simp only [Option.map_some]
      cases ev (mkSBox56 cur) tags sqrts with
      | none => rfl
      | some r => simp only [Option.map_some]; exact j5CheckQuadCert_eq (mkSBox56 cur) ha3 r
  | dualChol tags sqrts lam =>
    simp only [checkPhTree5, checkPhTreeDirect, checkPhLeaf5, checkPhLeafDirect, hv,
      fj_bool_casesOn_ite, ↓reduceIte, List.getElem?_map]
    cases evs[0]? with
    | none => rfl
    | some ev =>
      simp only [Option.map_some]
      cases ev (mkSBox56 cur) tags sqrts with
      | none => rfl
      | some r => simp only [Option.map_some]; exact j5CheckDualChol_eq (mkSBox56 cur) ha3 r lam
  | disj idx leaf _ =>
    cases leaf with
    | k2t tags sqrts =>
      simp only [checkPhTree5, checkPhTreeDirect, checkPhLeaf5, checkPhLeafDirect, hv,
        fj_bool_casesOn_ite, ↓reduceIte, List.getElem?_map]
      cases evs[idx]? with
      | none => rfl
      | some ev => simp only [Option.map_some]; cases ev (mkSBox56 cur) tags sqrts with | none =>
        rfl | some r => simp only [Option.map_some]; exact j5SlackOk_eq (mkSBox56 cur) ha3
        (fj_w_zero_of_a_false cur) r
    | quad tags sqrts =>
      simp only [checkPhTree5, checkPhTreeDirect, checkPhLeaf5, checkPhLeafDirect, hv,
        fj_bool_casesOn_ite, ↓reduceIte, List.getElem?_map]
      cases evs[idx]? with
      | none => rfl
      | some ev => simp only [Option.map_some]; cases ev (mkSBox56 cur) tags sqrts with | none =>
        rfl | some r => simp only [Option.map_some]; exact j5CheckQuadCert_eq (mkSBox56 cur) ha3 r
    | dualChol tags sqrts lam =>
      simp only [checkPhTree5, checkPhTreeDirect, checkPhLeaf5, checkPhLeafDirect, hv,
        fj_bool_casesOn_ite, ↓reduceIte, List.getElem?_map]
      cases evs[idx]? with
      | none => rfl
      | some ev => simp only [Option.map_some]; cases ev (mkSBox56 cur) tags sqrts with | none =>
        rfl | some r => simp only [Option.map_some]; exact j5CheckDualChol_eq (mkSBox56 cur) ha3 r
        lam
    | _ => simp [checkPhTree5, checkPhTreeDirect, checkPhLeaf5, checkPhLeafDirect]
  | bisect dim cut l r ihl ihr =>
    simp only [checkPhTree5, checkPhTreeDirect]
    by_cases hc : ((cur.lo dim).le cut && cut.le (cur.hi dim)) = true
    · obtain ⟨hc1, hc2⟩ := (Bool.and_eq_true _ _).mp hc
      have hvl : boxValidB (OxCompact.boxSplitLeft cur dim cut).lo (OxCompact.boxSplitLeft cur dim
        cut).hi = true := by
        simp only [OxCompact.boxValidB, Bool.and_eq_true, List.all_eq_true] at hv ⊢
        intro i hi
        by_cases h : i = dim
        · subst h; simp [OxCompact.boxSplitLeft, hc1]
        · simpa [OxCompact.boxSplitLeft, h] using hv i hi
      have hvr : boxValidB (OxCompact.boxSplitRight cur dim cut).lo (OxCompact.boxSplitRight cur dim
        cut).hi = true := by
        simp only [OxCompact.boxValidB, Bool.and_eq_true, List.all_eq_true] at hv ⊢
        intro i hi
        by_cases h : i = dim
        · subst h; simp [OxCompact.boxSplitRight, hc2]
        · simpa [OxCompact.boxSplitRight, h] using hv i hi
      have ha3l := fj_boxSplitLeft_a_false cur dim cut 3 ha3 ⟨hc1, hc2⟩ hv
      have ha3r := fj_boxSplitRight_a_false cur dim cut 3 ha3 ⟨hc1, hc2⟩ hv
      simp only [hc, Bool.true_and, ihl symPairs _ hvl ha3l, ihr symPairs _ hvr ha3r]
    · have hcf : ((cur.lo dim).le cut && cut.le (cur.hi dim)) = false := Bool.eq_false_iff.mpr hc
      simp only [hcf, Bool.false_and]
  | monoPin dim toHi tags sqrts child ih =>
    cases evs with
    | nil => simp [checkPhTree5, checkPhTreeDirect]
    | cons ev rest =>
      cases rest with
      | cons _ _ => simp [checkPhTree5, checkPhTreeDirect]
      | nil =>
        have hstep_eq : checkPhMonoStep5 ev cur dim toHi tags sqrts =
            checkPhMonoStepDirect (fun box t s => (ev box t s).map (j5ToSJet box.a)) cur dim toHi
              tags sqrts := by
          simp only [checkPhMonoStep5, checkPhMonoStepDirect, hv, fj_bool_casesOn_ite, ↓reduceIte]
          cases ev (mkSBox56 cur) tags sqrts with
          | none => rfl
          | some r => exact j5CheckMonoDir_eq (mkSBox56 cur) ha3 (fj_w_zero_of_a_false cur) r dim
            toHi
        have hv' : boxValidB (boxPinFace cur dim toHi).lo (boxPinFace cur dim toHi).hi = true := by
          simp only [OxCompact.boxValidB, List.all_eq_true] at hv ⊢
          intro i hi; by_cases h : i = dim
          · subst h; cases toHi <;> simp only [boxPinFace, ↓reduceIte] <;> exact (OxCompact.qrVal_le
            _ _).mpr le_rfl
          · simpa [boxPinFace, h] using hv i hi
        have ha3' := fj_boxPinFace_a_false cur dim toHi 3 ha3 hv
        simp only [checkPhTree5, checkPhTreeDirect, List.map_cons, List.map_nil, hstep_eq]
        split <;> [exact ih _ _ hv' ha3'; rfl]
  | concaveSplit dim tags sqrts loChild hiChild ihLo ihHi =>
    cases evs with
    | nil => simp [checkPhTree5, checkPhTreeDirect]
    | cons ev rest =>
      cases rest with
      | cons _ _ => simp [checkPhTree5, checkPhTreeDirect]
      | nil =>
        have hstep_eq : checkPhConcaveStep5 ev cur dim tags sqrts =
            checkPhConcaveStepDirect (fun box t s => (ev box t s).map (j5ToSJet box.a)) cur dim tags
              sqrts := by
          simp only [checkPhConcaveStep5, checkPhConcaveStepDirect, hv, fj_bool_casesOn_ite,
            ↓reduceIte]
          cases ev (mkSBox56 cur) tags sqrts with
          | none => rfl
          | some r => exact j5CheckConcave_eq (mkSBox56 cur) ha3 r dim
        have hvLo : boxValidB (boxPinFace cur dim false).lo (boxPinFace cur dim false).hi = true :=
          by
          simp only [OxCompact.boxValidB, List.all_eq_true] at hv ⊢
          intro i hi; by_cases h : i = dim
          · subst h; simp only [boxPinFace, ↓reduceIte]; exact (OxCompact.qrVal_le _ _).mpr le_rfl
          · simpa [boxPinFace, h] using hv i hi
        have hvHi : boxValidB (boxPinFace cur dim true).lo (boxPinFace cur dim true).hi = true := by
          simp only [OxCompact.boxValidB, List.all_eq_true] at hv ⊢
          intro i hi; by_cases h : i = dim
          · subst h; simp only [boxPinFace, ↓reduceIte]; exact (OxCompact.qrVal_le _ _).mpr le_rfl
          · simpa [boxPinFace, h] using hv i hi
        have ha3Lo := fj_boxPinFace_a_false cur dim false 3 ha3 hv
        have ha3Hi := fj_boxPinFace_a_false cur dim true 3 ha3 hv
        simp only [checkPhTree5, checkPhTreeDirect, List.map_cons, List.map_nil, hstep_eq]
        simp only [List.map_cons, List.map_nil] at ihLo ihHi
        split <;> [simp only [ihLo _ _ hvLo ha3Lo, ihHi _ _ hvHi ha3Hi]; rfl]
  | symPrune a b => rfl
  | guardPrune => rfl

/-! ## Public Soundness Wrappers for `FastJet5` Shards -/

private theorem j5_eqOn_addLin (a : SBoxA) (ha3 : a.a3 = false) (x : J5) (c0 g0 g1 g2 g4 g5 : SI) :
    SJetEqOn a (j5ToSJet a (j5AddLin x c0 g0 g1 g2 g4 g5))
      (sAddJet56K (j5ToSJet a x) (.lin c0 ⟨g0, g1, g2, .zero, g4, g5⟩)) := by
  refine ⟨rfl, ?_, ?_⟩
  · intro i hi; fin_cases i <;> simp_all [j5ToSJet, j5AddLin, sAddJet56K, addGK, SJet56.getG,
    SVec6.get, SBoxA.get]
  · intro i j hi hj; fin_cases i <;> fin_cases j <;> simp_all [j5ToSJet, j5AddLin, sAddJet56K,
    addHK, SJet56.getE, SHess6.get, SBoxA.get]

private theorem j5_eqOn_lin (a : SBoxA) (ha3 : a.a3 = false) (v g0 g1 g2 g4 g5 : SI) :
    SJetEqOn a (j5ToSJet a (j5Lin v g0 g1 g2 g4 g5)) (.lin v ⟨g0, g1, g2, .zero, g4, g5⟩) := by
  refine ⟨rfl, ?_, ?_⟩
  · intro i hi; fin_cases i <;> simp_all [j5ToSJet, j5Lin, SJet56.getG, SVec6.get, SBoxA.get]
  · intro i j hi hj; fin_cases i <;> fin_cases j <;> simp_all [j5ToSJet, j5Lin, SJet56.getE,
    SHess6.get, SBoxA.get]

private theorem j5_lin5_full_encl {b : CBox6} (hb : V2Sound.SBoxOk (mkSBox56 b) b)
    (c0 c1 c2 c3 c5 c6 : ℝ) {vS c1S c2S c3S c5S c6S : SI}
    (hv : V2Sound.siMem vS (((c0 + c1 * V2Sound.boxMidV2 b 0) +
      (c2 * V2Sound.boxMidV2 b 1 + c3 * V2Sound.boxMidV2 b 2)) +
      (c5 * V2Sound.boxMidV2 b 4 + c6 * V2Sound.boxMidV2 b 5)))
    (hc1 : V2Sound.siMem c1S c1) (hc2 : V2Sound.siMem c2S c2) (hc3 : V2Sound.siMem c3S c3)
    (hc5 : V2Sound.siMem c5S c5) (hc6 : V2Sound.siMem c6S c6) :
    V2Sound.SActiveEncl (mkSBox56 b) b (fun x => c0 + c1 * x 0 + c2 * x 1 + c3 * x 2 + c5 * x 4 + c6
      * x 5)
      (.lin vS ⟨c1S, c2S, c3S, .zero, c5S, c6S⟩) := by
  let f : (Fin 6 → ℝ) → ℝ := fun x => c0 + c1 * x 0 + c2 * x 1 + c3 * x 2 + c5 * x 4 + c6 * x 5
  have hfd : ∀ x : Fin 6 → ℝ, HasFDerivAt f
      (c1 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 => ℝ) 0 +
       c2 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 => ℝ) 1 +
       c3 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 => ℝ) 2 +
       c5 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 => ℝ) 4 +
       c6 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 => ℝ) 5) x := fun x => by
    have p := fun k : Fin 6 => (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 => ℝ)
      k).hasFDerivAt (x := x)
    have h0 := (((((hasFDerivAt_const c0 x).add ((p 0).const_mul c1)).add ((p 1).const_mul c2)).add
      ((p 2).const_mul c3)).add ((p 4).const_mul c5)).add ((p 5).const_mul c6)
    have h1 := h0.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => by
      dsimp only [f, Pi.add_apply, ContinuousLinearMap.proj_apply])
    simpa only [zero_add] using h1
  have hp1 : ∀ (i : Fin 6) (x : Fin 6 → ℝ),
      OxCompact.Partial2.partial1 i f x = match i.val with | 0 => c1 | 1 => c2 | 2 => c3 | 3 => 0 |
        4 => c5 | _ => c6 := fun i x => by
    unfold OxCompact.Partial2.partial1; rw [(hfd x).fderiv]
    fin_cases i <;> simp [OxCompact.Partial2.coord, Pi.single_apply]
  have hp2 : ∀ (j i : Fin 6) (x : Fin 6 → ℝ), OxCompact.Partial2.partial2 j i f x = 0 := fun j i x
    => by
    unfold OxCompact.Partial2.partial2
    rw [show (fun y => OxCompact.Partial2.partial1 i f y) = fun _ => match i.val with | 0 => c1 | 1
      => c2 | 2 => c3 | 3 => 0 | 4 => c5 | _ => c6 from funext (hp1 i)]
    simp
  refine {
    diff2 := fun x _ => by
      have p := fun k : Fin 6 => (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 => ℝ)
        k).contDiff.contDiffAt (x := x) (n := (2 : ℕ∞))
      exact (((((contDiffAt_const.add (contDiffAt_const.mul (p 0))).add (contDiffAt_const.mul (p
        1))).add
        (contDiffAt_const.mul (p 2))).add (contDiffAt_const.mul (p 4))).add (contDiffAt_const.mul (p
          5)))
    v_mem := by
      have hmid : f (V2Sound.boxMidV2 b) = (((c0 + c1 * V2Sound.boxMidV2 b 0) +
          (c2 * V2Sound.boxMidV2 b 1 + c3 * V2Sound.boxMidV2 b 2)) +
          (c5 * V2Sound.boxMidV2 b 4 + c6 * V2Sound.boxMidV2 b 5)) := by dsimp only [f]; ring
      change V2Sound.siMem vS (f (V2Sound.boxMidV2 b))
      rwa [hmid]
    g_mem := fun i _ => by
      rw [hp1 i]
      fin_cases i <;> simp only [SJet56.getG, SVec6.get]
      · exact hc1
      · exact hc2
      · exact hc3
      · exact V2Sound.siMem_zero
      · exact hc5
      · exact hc6
    e_mem := fun i j _ _ ξ _ => by rw [hp2 j i ξ]; simp [SJet56.getE, V2Sound.siMem]
    const_ok := fun _ h => by cases h
    lin_ok := fun _ _ _ i _ x _ => by rw [hp1 i x, hp1 i (V2Sound.boxMidV2 b)]
    hess_rows := fun _ _ _ h => by cases h }

theorem evPh5Lagrange_spec (cDih r1 c0 : OxI.QR)
    (cHalfSub cTwoDih cR1 c0Eff : SI)
    (hHalf : V2Sound.siMem cHalfSub ((1 / 2 : ℝ) - (qrToQ cDih : ℝ)))
    (hTwo : V2Sound.siMem cTwoDih (2 * (qrToQ cDih : ℝ)))
    (hR1 : V2Sound.siMem cR1 (qrToQ r1 : ℝ))
    (hc0 : V2Sound.siMem c0Eff (-(sol0 * (1 / 2 : ℝ)) - Real.pi * (qrToQ cDih : ℝ) + (qrToQ c0 :
      ℝ)))
    (root : CBox6) (ha3 : (mkSBox56 root).a.a3 = false)
    (hpos : ∀ x, (tBox root).mem x → ∀ i : Fin 6, 0 < x i)
    (hu1 : ∀ x, (tBox root).mem x → 0 < upsX (x 0 * x 0) (x 1 * x 1) (x 5 * x 5))
    (hu2 : ∀ x, (tBox root).mem x → 0 < upsX (x 1 * x 1) (x 2 * x 2) (x 3 * x 3))
    (hu3 : ∀ x, (tBox root).mem x → 0 < upsX (x 0 * x 0) (x 2 * x 2) (x 4 * x 4))
    (hea : ∀ x, (tBox root).mem x → 0 < twoEulerAY (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)) :
    PhDirectSpec root (fun box t s => (evPh5Lagrange cHalfSub cTwoDih cR1 c0Eff box t s).map
      (j5ToSJet box.a))
      (fun y => lagrangeFGen5 (qrToQ cDih : ℝ) (qrToQ r1 : ℝ) (y 0) (y 1) (y 2) (y 3) (y 4) (y 5) +
        (qrToQ c0 : ℝ)) := by
  refine ⟨fun cur tags sqrts R hv hsub hev => ?_⟩
  have hb := V2Sound.mkSBox56_ok hv
  have ha3c : (mkSBox56 cur).a.a3 = false := fj_a_false_of_sub 3 hv hsub ha3
  have haw := fj_w_zero_of_a_false cur
  set box := mkSBox56 cur
  match sqrts with
  | [s0, s1, s2, s3] =>
    unfold evPh5Lagrange at hev; dsimp only at hev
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
    obtain ⟨fSol, fD0, fD1, fD2, hSol, hD0, hD1, hD2, hDelPos, hSolEq, hD0Eq, hD1Eq, hD2Eq⟩ :=
      j5_geom_sound hb ha3c hsq hinv hd0 hd1 hd2
    have hw0 := fj_linAff0_encl (b := cur) ((1 / 2 : ℝ) * ((25 / 13 : ℝ) * const1)) (2 * (qrToQ cDih
      : ℝ))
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
    have hwd0 := sActiveEncl_of_eqOn (j5ToSJet_isFull _ _) (j5ToSJet_hess_rows _ ha3c _)
      (j5_eqOn_mulAff0 box ha3c haw _ _ _) (by rw [AnalyticTetra56Sound.tetraMulAff0K_eq]; exact
        V2Sound.sActiveEncl_mulS hb hw0 hD0)
    have hwd1 := sActiveEncl_of_eqOn (j5ToSJet_isFull _ _) (j5ToSJet_hess_rows _ ha3c _)
      (j5_eqOn_mulAff1 box ha3c haw _ _ _) (by rw [AnalyticTetra56Sound.tetraMulAff1K_eq]; exact
        V2Sound.sActiveEncl_mulS hb hw1 hD1)
    have hwd2 := sActiveEncl_of_eqOn (j5ToSJet_isFull _ _) (j5ToSJet_hess_rows _ ha3c _)
      (j5_eqOn_mulAff2 box ha3c haw _ _ _) (by rw [AnalyticTetra56Sound.tetraMulAff2K_eq]; exact
        V2Sound.sActiveEncl_mulS hb hw2 hD2)
    have hsK := sActiveEncl_of_eqOn (j5ToSJet_isFull _ _) (j5ToSJet_hess_rows _ ha3c _)
      (j5_eqOn_mulK box.a ha3c _ cHalfSub) (by rw [sMulJetK56K_eq]; exact V2Sound.sActiveEncl_mulK
        hb hSol (V2Sound.sActiveEncl_const _ hHalf))
    have h12 := sActiveEncl_of_eqOn (j5ToSJet_isFull _ _) (j5ToSJet_hess_rows _ ha3c _)
      (j5_eqOn_add box.a ha3c _ _) (by rw [sAddJet56K_eq]; exact V2Sound.sActiveEncl_add hb hwd0
        hwd1)
    have h123 := sActiveEncl_of_eqOn (j5ToSJet_isFull _ _) (j5ToSJet_hess_rows _ ha3c _)
      (j5_eqOn_add box.a ha3c _ _) (by rw [sAddJet56K_eq]; exact V2Sound.sActiveEncl_add hb h12
        hwd2)
    have hmain := sActiveEncl_of_eqOn (j5ToSJet_isFull _ _) (j5ToSJet_hess_rows _ ha3c _)
      (j5_eqOn_add box.a ha3c _ _) (by rw [sAddJet56K_eq]; exact V2Sound.sActiveEncl_add hb hsK
        h123)
    have hlinM : V2Sound.siMem (siAddK c0Eff (siMul56K cR1 (siSubK (siDblK box.c.c0) (siAddK
      box.c.c1 box.c.c2))))
        (((-(sol0 * (1 / 2 : ℝ)) - Real.pi * (qrToQ cDih : ℝ) + (qrToQ c0 : ℝ)) +
          (2 * (qrToQ r1 : ℝ)) * V2Sound.boxMidV2 cur 0) +
          ((-(qrToQ r1 : ℝ)) * V2Sound.boxMidV2 cur 1 + (-(qrToQ r1 : ℝ)) * V2Sound.boxMidV2 cur 2)
            +
          (0 * V2Sound.boxMidV2 cur 4 + 0 * V2Sound.boxMidV2 cur 5)) := by
      have hdbl : ∀ I : SI, siDbl I = siAdd I I := fun I => by cases I <;> rfl
      simp only [siAddK_eq, siSubK_eq, siMul56K_eq, siDblK_eq, hdbl]
      have : ((-(sol0 * (1 / 2 : ℝ)) - Real.pi * (qrToQ cDih : ℝ) + (qrToQ c0 : ℝ)) +
          (2 * (qrToQ r1 : ℝ)) * V2Sound.boxMidV2 cur 0) +
          ((-(qrToQ r1 : ℝ)) * V2Sound.boxMidV2 cur 1 + (-(qrToQ r1 : ℝ)) * V2Sound.boxMidV2 cur 2)
            +
          (0 * V2Sound.boxMidV2 cur 4 + 0 * V2Sound.boxMidV2 cur 5) =
          (-(sol0 * (1 / 2 : ℝ)) - Real.pi * (qrToQ cDih : ℝ) + (qrToQ c0 : ℝ)) +
          (qrToQ r1 : ℝ) * ((V2Sound.boxMidV2 cur 0 + V2Sound.boxMidV2 cur 0) -
            (V2Sound.boxMidV2 cur 1 + V2Sound.boxMidV2 cur 2)) := by ring
      rw [this]
      exact V2Sound.siMem_add hc0 (V2Sound.siMem_mul56 hR1 (V2Sound.siMem_sub
        (V2Sound.siMem_add (hb.c_mem 0) (hb.c_mem 0)) (V2Sound.siMem_add (hb.c_mem 1) (hb.c_mem
          2))))
    have hlin := j5_lin5_full_encl hb (-(sol0 * (1 / 2 : ℝ)) - Real.pi * (qrToQ cDih : ℝ) + (qrToQ
      c0 : ℝ))
      (2 * (qrToQ r1 : ℝ)) (-(qrToQ r1 : ℝ)) (-(qrToQ r1 : ℝ)) 0 0
      (c1S := siDblK cR1) (c2S := siNegK cR1) (c3S := siNegK cR1) (c5S := .zero) (c6S := .zero)
        hlinM
      (by have hdbl : ∀ I : SI, siDbl I = siAdd I I := fun I => by cases I <;> rfl
          rw [siDblK_eq, hdbl]; simpa [two_mul] using V2Sound.siMem_add hR1 hR1)
      (by rw [siNegK_eq]; exact V2Sound.siMem_neg hR1)
      (by rw [siNegK_eq]; exact V2Sound.siMem_neg hR1)
      V2Sound.siMem_zero V2Sound.siMem_zero
    have hfin := sActiveEncl_of_eqOn (j5ToSJet_isFull _ _) (j5ToSJet_hess_rows _ ha3c _)
      (j5_eqOn_addLin box.a ha3c _ _ _ _ _ _ _) (by rw [sAddJet56K_eq]; exact
        V2Sound.sActiveEncl_add hb hmain hlin)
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

theorem evPh5Euler_spec (c0 cy0 cy1 cy2 cy4 cy5 : ℝ)
    (c0Eff cy0S cy1S cy2S cy4S cy5S : SI)
    (hc0 : V2Sound.siMem c0Eff (c0 - sol0))
    (hcy0 : V2Sound.siMem cy0S cy0) (hcy1 : V2Sound.siMem cy1S cy1)
    (hcy2 : V2Sound.siMem cy2S cy2) (hcy4 : V2Sound.siMem cy4S cy4) (hcy5 : V2Sound.siMem cy5S cy5)
    (root : CBox6) (ha3 : (mkSBox56 root).a.a3 = false)
    (hpos : ∀ x, (tBox root).mem x → ∀ i : Fin 6, 0 < x i)
    (hu1 : ∀ x, (tBox root).mem x → 0 < upsX (x 0 * x 0) (x 1 * x 1) (x 5 * x 5))
    (hu2 : ∀ x, (tBox root).mem x → 0 < upsX (x 1 * x 1) (x 2 * x 2) (x 3 * x 3))
    (hu3 : ∀ x, (tBox root).mem x → 0 < upsX (x 0 * x 0) (x 2 * x 2) (x 4 * x 4))
    (hea : ∀ x, (tBox root).mem x → 0 < twoEulerAY (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)) :
    PhDirectSpec root (fun box t s => (evPh5Euler c0Eff cy0S cy1S cy2S cy4S cy5S box t s).map
      (j5ToSJet box.a))
      (fun y => taum (y 0) (y 1) (y 2) (y 3) (y 4) (y 5) +
        (c0 + (y 0 * cy0 + y 1 * cy1 + y 2 * cy2 + y 4 * cy4 + y 5 * cy5))) := by
  refine ⟨fun cur tags sqrts R hv hsub hev => ?_⟩
  have hb := V2Sound.mkSBox56_ok hv
  have ha3c : (mkSBox56 cur).a.a3 = false := fj_a_false_of_sub 3 hv hsub ha3
  have haw := fj_w_zero_of_a_false cur
  set box := mkSBox56 cur
  match sqrts with
  | [s0, s1, s2, s3] =>
    unfold evPh5Euler at hev; dsimp only at hev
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
    obtain ⟨fSol, fD0, fD1, fD2, hSol, hD0, hD1, hD2, hDelPos, hSolEq, hD0Eq, hD1Eq, hD2Eq⟩ :=
      j5_geom_sound hb ha3c hsq hinv hd0 hd1 hd2
    have hw0 := fj_linAff0_encl (b := cur) ((25 / 13 : ℝ) * const1) 0 ph_siMem_rhoSlope
      (by simpa [zero_add] using V2Sound.siMem_mul56 (V2Sound.siMem_sub (hb.c_mem 0) fj_siMem_two)
        ph_siMem_rhoSlope)
    have hw1 := fj_linAff1_encl (b := cur) ((25 / 13 : ℝ) * const1) 0 ph_siMem_rhoSlope
      (by simpa [zero_add] using V2Sound.siMem_mul56 (V2Sound.siMem_sub (hb.c_mem 1) fj_siMem_two)
        ph_siMem_rhoSlope)
    have hw2 := fj_linAff2_encl (b := cur) ((25 / 13 : ℝ) * const1) 0 ph_siMem_rhoSlope
      (by simpa [zero_add] using V2Sound.siMem_mul56 (V2Sound.siMem_sub (hb.c_mem 2) fj_siMem_two)
        ph_siMem_rhoSlope)
    have hwd0 := sActiveEncl_of_eqOn (j5ToSJet_isFull _ _) (j5ToSJet_hess_rows _ ha3c _)
      (j5_eqOn_mulAff0 box ha3c haw _ _ _) (by rw [AnalyticTetra56Sound.tetraMulAff0K_eq]; exact
        V2Sound.sActiveEncl_mulS hb hw0 hD0)
    have hwd1 := sActiveEncl_of_eqOn (j5ToSJet_isFull _ _) (j5ToSJet_hess_rows _ ha3c _)
      (j5_eqOn_mulAff1 box ha3c haw _ _ _) (by rw [AnalyticTetra56Sound.tetraMulAff1K_eq]; exact
        V2Sound.sActiveEncl_mulS hb hw1 hD1)
    have hwd2 := sActiveEncl_of_eqOn (j5ToSJet_isFull _ _) (j5ToSJet_hess_rows _ ha3c _)
      (j5_eqOn_mulAff2 box ha3c haw _ _ _) (by rw [AnalyticTetra56Sound.tetraMulAff2K_eq]; exact
        V2Sound.sActiveEncl_mulS hb hw2 hD2)
    have h12 := sActiveEncl_of_eqOn (j5ToSJet_isFull _ _) (j5ToSJet_hess_rows _ ha3c _)
      (j5_eqOn_add box.a ha3c _ _) (by rw [sAddJet56K_eq]; exact V2Sound.sActiveEncl_add hb hwd0
        hwd1)
    have h123 := sActiveEncl_of_eqOn (j5ToSJet_isFull _ _) (j5ToSJet_hess_rows _ ha3c _)
      (j5_eqOn_add box.a ha3c _ _) (by rw [sAddJet56K_eq]; exact V2Sound.sActiveEncl_add hb h12
        hwd2)
    have hmain := sActiveEncl_of_eqOn (j5ToSJet_isFull _ _) (j5ToSJet_hess_rows _ ha3c _)
      (j5_eqOn_add box.a ha3c _ _) (by rw [sAddJet56K_eq]; exact V2Sound.sActiveEncl_add hb hSol
        h123)
    have hlinM : V2Sound.siMem
        (siAddK (siAddK (siAddK c0Eff (siMul56K cy0S box.c.c0))
          (siAddK (siMul56K cy1S box.c.c1) (siMul56K cy2S box.c.c2)))
          (siAddK (siMul56K cy4S box.c.c4) (siMul56K cy5S box.c.c5)))
        ((((c0 - sol0) + cy0 * V2Sound.boxMidV2 cur 0) +
          (cy1 * V2Sound.boxMidV2 cur 1 + cy2 * V2Sound.boxMidV2 cur 2)) +
          (cy4 * V2Sound.boxMidV2 cur 4 + cy5 * V2Sound.boxMidV2 cur 5)) := by
      simp only [siAddK_eq, siMul56K_eq]
      exact V2Sound.siMem_add
        (V2Sound.siMem_add (V2Sound.siMem_add hc0 (V2Sound.siMem_mul56 hcy0 (hb.c_mem 0)))
          (V2Sound.siMem_add (V2Sound.siMem_mul56 hcy1 (hb.c_mem 1)) (V2Sound.siMem_mul56 hcy2
            (hb.c_mem 2))))
        (V2Sound.siMem_add (V2Sound.siMem_mul56 hcy4 (hb.c_mem 4)) (V2Sound.siMem_mul56 hcy5
          (hb.c_mem 5)))
    have hlin := j5_lin5_full_encl hb (c0 - sol0) cy0 cy1 cy2 cy4 cy5 hlinM hcy0 hcy1 hcy2 hcy4 hcy5
    have hfin := sActiveEncl_of_eqOn (j5ToSJet_isFull _ _) (j5ToSJet_hess_rows _ ha3c _)
      (j5_eqOn_addLin box.a ha3c _ _ _ _ _ _ _) (by rw [sAddJet56K_eq]; exact
        V2Sound.sActiveEncl_add hb hmain hlin)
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

theorem evPh5LinearQR_spec (root : CBox6) (ha3 : (mkSBox56 root).a.a3 = false)
    (c0 c1 c2 c3 c5 c6 : OxI.QR) :
    PhDirectSpec root (fun box t s => (evPh5LinearQR c0 c1 c2 c3 c5 c6 box t s).map (j5ToSJet
      box.a))
      (fun y => (qrToQ c0 : ℝ) + (qrToQ c1 : ℝ) * y 0 + (qrToQ c2 : ℝ) * y 1 +
        (qrToQ c3 : ℝ) * y 2 + (qrToQ c5 : ℝ) * y 4 + (qrToQ c6 : ℝ) * y 5) := by
  refine ⟨fun cur _ _ R hv hsub hev => ?_⟩
  have hb := V2Sound.mkSBox56_ok hv
  have ha3c : (mkSBox56 cur).a.a3 = false := fj_a_false_of_sub 3 hv hsub ha3
  unfold evPh5LinearQR evPh5Linear at hev
  simp only [Option.map_some, Option.some.injEq, siAddK_eq, siMul56K_eq, siPackQR56K_eq] at hev
  subst hev
  have hc0 := V2Sound.siMem_packQR56 c0; have hc1 := V2Sound.siMem_packQR56 c1
  have hc2 := V2Sound.siMem_packQR56 c2; have hc3 := V2Sound.siMem_packQR56 c3
  have hc5 := V2Sound.siMem_packQR56 c5; have hc6 := V2Sound.siMem_packQR56 c6
  have hvS := V2Sound.siMem_add
    (V2Sound.siMem_add (V2Sound.siMem_add hc0 (V2Sound.siMem_mul56 hc1 (hb.c_mem 0)))
      (V2Sound.siMem_add (V2Sound.siMem_mul56 hc2 (hb.c_mem 1)) (V2Sound.siMem_mul56 hc3 (hb.c_mem
        2))))
    (V2Sound.siMem_add (V2Sound.siMem_mul56 hc5 (hb.c_mem 4)) (V2Sound.siMem_mul56 hc6 (hb.c_mem
      5)))
  have hL := j5_lin5_full_encl hb (qrToQ c0 : ℝ) (qrToQ c1 : ℝ) (qrToQ c2 : ℝ) (qrToQ c3 : ℝ) (qrToQ
    c5 : ℝ) (qrToQ c6 : ℝ)
    hvS hc1 hc2 hc3 hc5 hc6
  exact ⟨_, sActiveEncl_of_eqOn (j5ToSJet_isFull _ _) (j5ToSJet_hess_rows _ ha3c _)
    (j5_eqOn_lin (mkSBox56 cur).a ha3c _ _ _ _ _ _) hL, fun _ _ => rfl⟩

theorem checkPhTree5_single_sound {root : CBox6}
    {ev : SBox56 → Nat → List OxI.QR → Option J5} {F : (Fin 6 → ℝ) → ℝ}
    (ha3 : (mkSBox56 root).a.a3 = false)
    (hsp : PhDirectSpec root (fun box t s => (ev box t s).map (j5ToSJet box.a)) F)
    (symPairs : List (Fin 6 × Fin 6)) (tree : LpTreeL2Plus)
    (hchk : checkPhTree5 [ev] symPairs root tree = true) :
    ∀ x, (tBox root).mem x → (∀ p ∈ symPairs, x p.1 ≤ x p.2) → 0 < F x := by
  intro x hx hsym
  obtain ⟨G, hG, hpos⟩ := fj_checkPhTree_sound_of_eq (evs := [ev]) (Fs := [F]) rfl
    (fun idx e he => by cases idx with | zero => simp at he; subst he; exact ⟨F, rfl, hsp⟩ | succ _
      => simp at he)
    symPairs tree hchk (checkPhTree5_eq_direct [ev] symPairs root tree (fj_boxValidB_of_mem hx) ha3)
      x hx hsym
  simp only [List.mem_singleton] at hG; subst hG; exact hpos

theorem disj3_j5_sound {root : CBox6}
    {ev0 ev1 ev2 : SBox56 → Nat → List OxI.QR → Option J5} {F0 F1 F2 : (Fin 6 → ℝ) → ℝ}
    (ha3 : (mkSBox56 root).a.a3 = false)
    (h0 : PhDirectSpec root (fun box t s => (ev0 box t s).map (j5ToSJet box.a)) F0)
    (h1 : PhDirectSpec root (fun box t s => (ev1 box t s).map (j5ToSJet box.a)) F1)
    (h2 : PhDirectSpec root (fun box t s => (ev2 box t s).map (j5ToSJet box.a)) F2)
    (symPairs : List (Fin 6 × Fin 6)) (tree : LpTreeL2Plus)
    (hchk : checkPhTree5 [ev0, ev1, ev2] symPairs root tree = true) :
    ∀ x, (tBox root).mem x → (∀ p ∈ symPairs, x p.1 ≤ x p.2) →
      0 < F0 x ∨ 0 < F1 x ∨ 0 < F2 x := by
  intro x hx hsym
  obtain ⟨G, hG, hpos⟩ := fj_checkPhTree_sound_of_eq (evs := [ev0, ev1, ev2]) (Fs := [F0, F1, F2])
    rfl
    (fun idx e he => by
      match idx with
      | 0 => simp at he; subst he; exact ⟨F0, rfl, h0⟩
      | 1 => simp at he; subst he; exact ⟨F1, rfl, h1⟩
      | 2 => simp at he; subst he; exact ⟨F2, rfl, h2⟩
      | _ + 3 => simp at he)
    symPairs tree hchk (checkPhTree5_eq_direct [ev0, ev1, ev2] symPairs root tree
      (fj_boxValidB_of_mem hx) ha3) x hx hsym
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hG
  rcases hG with rfl | rfl | rfl
  · exact Or.inl hpos
  · exact Or.inr (Or.inl hpos)
  · exact Or.inr (Or.inr hpos)

theorem lagrange5_pos_j5 (cDih r1 c0 : OxI.QR) (cHalfSub cTwoDih cR1 c0Eff : SI)
    (hHalf : V2Sound.siMem cHalfSub ((1 / 2 : ℝ) - (qrToQ cDih : ℝ)))
    (hTwo : V2Sound.siMem cTwoDih (2 * (qrToQ cDih : ℝ)))
    (hR1 : V2Sound.siMem cR1 (qrToQ r1 : ℝ))
    (hc0 : V2Sound.siMem c0Eff (-(sol0 * (1 / 2 : ℝ)) - Real.pi * (qrToQ cDih : ℝ) + (qrToQ c0 :
      ℝ)))
    (root : CBox6) (ha3 : (mkSBox56 root).a.a3 = false) (symPairs : List (Fin 6 × Fin 6)) (tree :
      LpTreeL2Plus)
    (hpos : ∀ x, (tBox root).mem x → ∀ i : Fin 6, 0 < x i)
    (hu1 : ∀ x, (tBox root).mem x → 0 < upsX (x 0 * x 0) (x 1 * x 1) (x 5 * x 5))
    (hu2 : ∀ x, (tBox root).mem x → 0 < upsX (x 1 * x 1) (x 2 * x 2) (x 3 * x 3))
    (hu3 : ∀ x, (tBox root).mem x → 0 < upsX (x 0 * x 0) (x 2 * x 2) (x 4 * x 4))
    (hea : ∀ x, (tBox root).mem x → 0 < twoEulerAY (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))
    (hchk : checkPhTree5 [evPh5Lagrange cHalfSub cTwoDih cR1 c0Eff] symPairs root tree = true) :
    ∀ x, (tBox root).mem x → (∀ p ∈ symPairs, x p.1 ≤ x p.2) →
      0 < lagrangeFGen5 (qrToQ cDih : ℝ) (qrToQ r1 : ℝ) (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) + (qrToQ
        c0 : ℝ) :=
  checkPhTree5_single_sound ha3 (evPh5Lagrange_spec cDih r1 c0 cHalfSub cTwoDih cR1 c0Eff hHalf hTwo
    hR1 hc0 root ha3 hpos hu1 hu2 hu3 hea) symPairs tree hchk

theorem euler5_1AMid_pos_j5 (c0 : OxI.QR) (c0Eff : SI)
    (hc0 : V2Sound.siMem c0Eff ((qrToQ c0 : ℝ) - sol0))
    (root : CBox6) (ha3 : (mkSBox56 root).a.a3 = false) (symPairs : List (Fin 6 × Fin 6)) (tree :
      LpTreeL2Plus)
    (hpos : ∀ x, (tBox root).mem x → ∀ i : Fin 6, 0 < x i)
    (hu1 : ∀ x, (tBox root).mem x → 0 < upsX (x 0 * x 0) (x 1 * x 1) (x 5 * x 5))
    (hu2 : ∀ x, (tBox root).mem x → 0 < upsX (x 1 * x 1) (x 2 * x 2) (x 3 * x 3))
    (hu3 : ∀ x, (tBox root).mem x → 0 < upsX (x 0 * x 0) (x 2 * x 2) (x 4 * x 4))
    (hea : ∀ x, (tBox root).mem x → 0 < twoEulerAY (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))
    (hchk : checkPhTree5 [evPh5Euler c0Eff .zero .zero .zero .zero .zero] symPairs root tree = true)
      :
    ∀ x, (tBox root).mem x → (∀ p ∈ symPairs, x p.1 ≤ x p.2) →
      0 < taum (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) + (qrToQ c0 : ℝ) := by
  intro x hx hsym
  have h := checkPhTree5_single_sound ha3 (evPh5Euler_spec (qrToQ c0 : ℝ) 0 0 0 0 0 c0Eff .zero
    .zero .zero .zero .zero
    hc0 V2Sound.siMem_zero V2Sound.siMem_zero V2Sound.siMem_zero V2Sound.siMem_zero
      V2Sound.siMem_zero
    root ha3 hpos hu1 hu2 hu3 hea) symPairs tree hchk x hx hsym
  simpa only [mul_zero, add_zero] using h

theorem euler5_mid5_spec_j5 (c0 cy0 cy1 cy2 cy4 cy5 : OxI.QR) (root : CBox6)
    (ha3 : (mkSBox56 root).a.a3 = false)
    (hpos : ∀ x, (tBox root).mem x → ∀ i : Fin 6, 0 < x i)
    (hu1 : ∀ x, (tBox root).mem x → 0 < upsX (x 0 * x 0) (x 1 * x 1) (x 5 * x 5))
    (hu2 : ∀ x, (tBox root).mem x → 0 < upsX (x 1 * x 1) (x 2 * x 2) (x 3 * x 3))
    (hu3 : ∀ x, (tBox root).mem x → 0 < upsX (x 0 * x 0) (x 2 * x 2) (x 4 * x 4))
    (hea : ∀ x, (tBox root).mem x → 0 < twoEulerAY (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)) :
    PhDirectSpec root (fun box t s => (evPh5EulerMid5 c0 cy0 cy1 cy2 cy4 cy5 box t s).map (j5ToSJet
      box.a))
      (fun y => taum (y 0) (y 1) (y 2) (y 3) (y 4) (y 5) +
        ((qrToQ c0 : ℝ) + (y 0 * (qrToQ cy0 : ℝ) + y 1 * (qrToQ cy1 : ℝ) + y 2 * (qrToQ cy2 : ℝ) +
          y 4 * (qrToQ cy4 : ℝ) + y 5 * (qrToQ cy5 : ℝ)))) := by
  unfold evPh5EulerMid5; simp only [siSubK_eq, siPackQR56K_eq]
  exact evPh5Euler_spec _ _ _ _ _ _ _ _ _ _ _ _
    (V2Sound.siMem_sub (V2Sound.siMem_packQR56 c0) ph_siMem_sol0)
    (V2Sound.siMem_packQR56 cy0) (V2Sound.siMem_packQR56 cy1) (V2Sound.siMem_packQR56 cy2)
    (V2Sound.siMem_packQR56 cy4) (V2Sound.siMem_packQR56 cy5)
    root ha3 hpos hu1 hu2 hu3 hea

end Kepler.Text.Local.PentHexDirect
