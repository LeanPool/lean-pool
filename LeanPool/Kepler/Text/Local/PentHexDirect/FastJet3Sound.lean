/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
module

public import LeanPool.Kepler.Text.Local.PentHexDirect.FastJet3
public import LeanPool.Kepler.Text.Local.PentHexDirect.FastJetBridge

/-!
# Fast Jet3Sound

Kepler.Text.Local.PentHexDirect.FastJet3Sound — Zero-Duplication Soundness for `FastJet3`.

Maps `J3` into `SJet56` via `j3ToSJet` (masking `r3 = r4 = r5 = none`, requiring `a3 = a4 = a5 =
false`)
and reuses `FlatCoreV2Sound`, `AnalyticTetra56Sound`, `CertSoundDirect56`, and `CertSoundLeaf56`
directly.

Exports:
- `checkPhTree3_single_sound`, `disj2_j3_sound`, `disj3_j3_sound`
- `evPh3EarSolQR_spec` (`5T1_Ear`, `6T1_Ear`)
- `evPh3Mid6_pos_j3` (`6T1_Mid`, all 35 buckets)
- `evPh3_1BQCutPP_pos_j3` (`1BQCutPP_pin`)
- `evPh3LinearQR_spec` (3D linear guard)

Trust: zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`.
-/

@[expose] public section

namespace Kepler.Text.Local.PentHexDirect

open OxI
open Kepler.Text
open Kepler.Nli.Engines
open Kepler.Nli.Engines.OxCompact (CBox6 tBox qrToQ boxValidB)
open Kepler.Nli.Engines.LpCompact


/-- Embed a flat 3D `J3` jet into `SJet56` on active coordinates `(0,1,2)`. -/
def j3ToSJet (a : SBoxA) (x : J3) : SJet56 :=
  .full x.v
    ⟨Bool.casesOn a.a0 .zero x.g0,
     Bool.casesOn a.a1 .zero x.g1,
     Bool.casesOn a.a2 .zero x.g2,
     .zero, .zero, .zero⟩
    ⟨⟨Bool.casesOn a.a0 .zero x.e00,
      Bool.casesOn (a.a1 && a.a0) .zero x.e10,
      Bool.casesOn a.a1 .zero x.e11,
      Bool.casesOn (a.a2 && a.a0) .zero x.e20,
      Bool.casesOn (a.a2 && a.a1) .zero x.e21,
      Bool.casesOn a.a2 .zero x.e22⟩,
     none, none, none⟩

private theorem j3ToSJet_isFull (a : SBoxA) (x : J3) :
    ∃ v g e, j3ToSJet a x = .full v g e := ⟨_, _, _, rfl⟩

private theorem j3ToSJet_hess_rows (a : SBoxA) (ha : a.a3 = false ∧ a.a4 = false ∧ a.a5 = false) (x
  : J3) :
    ∀ v g e, j3ToSJet a x = .full v g e →
      (a.a3 = true → e.r3.isSome = true) ∧
      (a.a4 = true → e.r4.isSome = true) ∧
      (a.a5 = true → e.r5.isSome = true) := by
  intro v g e h; injection h with _ _ he; subst he; simp_all

/-! ## `j3VBPB` / `j3PB` Equivalence to `sFullSumsK` (`a3 = a4 = a5 = false`) -/

private def j3G (a : SBoxA) (x : J3) : SVec6 :=
  ⟨Bool.casesOn a.a0 .zero x.g0, Bool.casesOn a.a1 .zero x.g1, Bool.casesOn a.a2 .zero x.g2, .zero,
    .zero, .zero⟩

private def j3E (a : SBoxA) (x : J3) : SHess6 :=
  ⟨⟨x.e00, Bool.casesOn a.a0 .zero x.e10, x.e11,
    Bool.casesOn a.a0 .zero x.e20, Bool.casesOn a.a1 .zero x.e21, x.e22⟩,
   none, none, none⟩

private theorem j3VBPB_eq_sFullSums (box : SBox56)
    (ha : box.a.a3 = false ∧ box.a.a4 = false ∧ box.a.a5 = false)
    (haw : ∀ i : Fin 6, box.a.get i = false → box.w.get i = 0) (x : J3) :
    let pb := j3VBPB box.w x
    let fs := sFullSumsK box.w box.a (j3E box.a x)
    let gs := gradSum56K box.w (j3G box.a x)
    pb.vb = siInflateK x.v (Nat.add gs fs.herr) ∧
    (box.a.a0 = true → pb.p0 = siInflateK x.g0 fs.r0) ∧
    (box.a.a1 = true → pb.p1 = siInflateK x.g1 fs.r1) ∧
    (box.a.a2 = true → pb.p2 = siInflateK x.g2 fs.r2) := by
  have hw0 : box.a.a0 = false → box.w.w0 = 0 := haw 0
  have hw1 : box.a.a1 = false → box.w.w1 = 0 := haw 1
  have hw2 : box.a.a2 = false → box.w.w2 = 0 := haw 2
  have hw3z : box.w.w3 = 0 := haw 3 ha.1
  have hw4z : box.w.w4 = 0 := haw 4 ha.2.1
  have hw5z : box.w.w5 = 0 := haw 5 ha.2.2
  have hf : ∀ (b : Bool) (w : Nat) (hw : b = false → w = 0) (y : SI),
      wAbsK w (if b = true then y else .zero) = wAbsK w y :=
    fun b w hw y => by cases h : b <;> simp [hw, h, fj_wAbsK_zero_w]
  have hmb' : ∀ (b : Bool) (w : Nat) (hw : b = false → w = 0) (k : Nat),
      (if b = true then w * (if b = true then k else Nat.zero) else Nat.zero) = w * k :=
    fun b w hw k => by cases h : b <;> simp [hw, h]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [j3VBPB, j3E, j3G, sFullSumsK, gradSum56K,
      ha.2.1, ha.2.2, hw3z, hw4z, hw5z,
      fj_wAbsK_zero_w, fj_natCeilShift56K_zero,
      fj_bool_casesOn_ite, fj_option_casesOn_match, Bool.false_eq_true, ↓reduceIte,
      Nat.add_eq, Nat.mul_eq, Nat.add_zero, Nat.zero_add, Nat.zero_mul, Nat.mul_zero, Nat.add_assoc,
      hf _ _ hw0, hf _ _ hw1, hf _ _ hw2,
      hmb' _ _ hw0, hmb' _ _ hw1, hmb' _ _ hw2]
    congr 3
    refine congrArg₂ (fun a b : Nat => a + b) ?_ (congrArg₂ (fun a b : Nat => a + b) ?_ ?_)
    · cases h : box.a.a0
      · simp only [hw0 h, Nat.zero_mul, Bool.false_eq_true, ↓reduceIte, Nat.zero_eq]
      · simp only [h, ↓reduceIte]
    · cases h : box.a.a1
      · simp only [hw1 h, Nat.zero_mul, Bool.false_eq_true, ↓reduceIte, Nat.zero_eq]
      · simp only [h, ↓reduceIte]
    · cases h : box.a.a2
      · simp only [hw2 h, Nat.zero_mul, Bool.false_eq_true, ↓reduceIte, Nat.zero_eq]
      · simp only [h, ↓reduceIte]
  · intro h0
    have hm1 : ∀ (y : SI), wAbsK box.w.w1 (Bool.casesOn box.a.a1 .zero y) = wAbsK box.w.w1 y := fun
      y => fj_wAbsK_mask _ _ y hw1
    have hm2 : ∀ (y : SI), wAbsK box.w.w2 (Bool.casesOn box.a.a2 .zero y) = wAbsK box.w.w2 y := fun
      y => fj_wAbsK_mask _ _ y hw2
    simp [j3VBPB, j3E, sFullSumsK, ha.1, ha.2.1, ha.2.2, hw3z, hw4z, hw5z, h0, fj_wAbsK_zero_w,
      Nat.add_eq, Nat.add_zero]
  · intro h1
    have hm0 : ∀ (y : SI), wAbsK box.w.w0 (Bool.casesOn box.a.a0 .zero y) = wAbsK box.w.w0 y := fun
      y => fj_wAbsK_mask _ _ y hw0
    simp [j3VBPB, j3E, sFullSumsK, ha.1, ha.2.1, ha.2.2, hw3z, hw4z, hw5z, h1, hm0, fj_wAbsK_zero_w,
      Nat.add_eq, Nat.add_zero]
  · intro h2
    have hm0 : ∀ (y : SI), wAbsK box.w.w0 (Bool.casesOn box.a.a0 .zero y) = wAbsK box.w.w0 y := fun
      y => fj_wAbsK_mask _ _ y hw0
    have hm1 : ∀ (y : SI), wAbsK box.w.w1 (Bool.casesOn box.a.a1 .zero y) = wAbsK box.w.w1 y := fun
      y => fj_wAbsK_mask _ _ y hw1
    simp [j3VBPB, j3E, sFullSumsK, ha.1, ha.2.1, ha.2.2, hw3z, hw4z, hw5z, h2, hm0, hm1,
      fj_wAbsK_zero_w, Nat.add_eq, Nat.add_zero]

private theorem j3_sVBPB_toSJet (box : SBox56)
    (ha : box.a.a3 = false ∧ box.a.a4 = false ∧ box.a.a5 = false)
    (haw : ∀ i : Fin 6, box.a.get i = false → box.w.get i = 0) (x : J3) :
    let pb := j3VBPB box.w x
    let vp := sVBPB56K box (j3ToSJet box.a x)
    vp.1 = pb.vb ∧
    sVB56K box (j3ToSJet box.a x) = pb.vb ∧
    (box.a.a0 = true → vp.2.p0 = pb.p0 ∧ (sPB56K box (j3ToSJet box.a x)).p0 = pb.p0) ∧
    (box.a.a1 = true → vp.2.p1 = pb.p1 ∧ (sPB56K box (j3ToSJet box.a x)).p1 = pb.p1) ∧
    (box.a.a2 = true → vp.2.p2 = pb.p2 ∧ (sPB56K box (j3ToSJet box.a x)).p2 = pb.p2) ∧
    (gradSum56K box.w (j3G box.a x) + (sFullSumsK box.w box.a (j3E box.a x)).herr =
      natCeilShift56K (wAbsK box.w.w0 x.g0 + wAbsK box.w.w1 x.g1 + wAbsK box.w.w2 x.g2) +
      natCeilShift57K (box.w.w0 * natCeilShift56K (wAbsK box.w.w0 x.e00 + wAbsK box.w.w1 x.e10 +
        wAbsK box.w.w2 x.e20) +
        box.w.w1 * natCeilShift56K (wAbsK box.w.w0 x.e10 + wAbsK box.w.w1 x.e11 + wAbsK box.w.w2
          x.e21) +
        box.w.w2 * natCeilShift56K (wAbsK box.w.w0 x.e20 + wAbsK box.w.w1 x.e21 + wAbsK box.w.w2
          x.e22))) := by
  have hw0 : box.a.a0 = false → box.w.w0 = 0 := haw 0
  have hw1 : box.a.a1 = false → box.w.w1 = 0 := haw 1
  have hw2 : box.a.a2 = false → box.w.w2 = 0 := haw 2
  have hw3z : box.w.w3 = 0 := haw 3 ha.1
  have hw4z : box.w.w4 = 0 := haw 4 ha.2.1
  have hw5z : box.w.w5 = 0 := haw 5 ha.2.2
  have hf : ∀ (b : Bool) (w : Nat), (b = false → w = 0) → ∀ y : SI,
      wAbsK w (if b = true then y else .zero) = wAbsK w y :=
    fun b w hw y => by cases h : b <;> simp [hw, h, fj_wAbsK_zero_w]
  have hfa : ∀ (b c : Bool) (w : Nat), (b = false → w = 0) → ∀ y : SI,
      wAbsK w (if (b && c) = true then y else .zero) = wAbsK w (if c = true then y else .zero) :=
    fun b c w hw y => by cases h : b <;> cases c <;> simp [hw, h, fj_wAbsK_zero_w]
  have hfs : sFullSumsK box.w box.a
      ⟨⟨Bool.casesOn box.a.a0 .zero x.e00, Bool.casesOn (box.a.a1 && box.a.a0) .zero x.e10,
        Bool.casesOn box.a.a1 .zero x.e11, Bool.casesOn (box.a.a2 && box.a.a0) .zero x.e20,
        Bool.casesOn (box.a.a2 && box.a.a1) .zero x.e21, Bool.casesOn box.a.a2 .zero x.e22⟩,
       none, none, none⟩ = sFullSumsK box.w box.a (j3E box.a x) := by
    cases h0' : box.a.a0 <;> cases h1' : box.a.a1 <;> cases h2' : box.a.a2 <;>
      simp only [j3E, sFullSumsK, h0', h1', h2', ha.1, ha.2.1, ha.2.2,
        hw0, hw1, hw2, hw3z, hw4z, hw5z,
        fj_wAbsK_zero_w, fj_natCeilShift56K_zero, fj_bool_casesOn_ite, fj_option_casesOn_match,
        Bool.false_eq_true, Bool.and_true, Bool.and_false, Bool.true_and, Bool.false_and,
          ↓reduceIte,
        Nat.add_eq, Nat.mul_eq, Nat.add_zero, Nat.zero_add, Nat.zero_mul, Nat.mul_zero]
  obtain ⟨hv, h0, h1, h2⟩ := j3VBPB_eq_sFullSums box ha haw x
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [sVBPB56K, j3ToSJet, j3G, hfs] using hv.symm
  · simpa only [sVB56K, j3ToSJet, j3G, hfs] using hv.symm
  · intro ha0; refine ⟨?_, ?_⟩
    · dsimp only [sVBPB56K, j3ToSJet]; rw [hfs, ha0]; exact (h0 ha0).symm
    · simp only [sPB56K, row0SumK, j3ToSJet, j3VBPB, ha.1, ha.2.1, ha.2.2, hw3z, hw4z, hw5z, ha0,
        fj_wAbsK_zero_w, fj_bool_casesOn_ite, fj_option_casesOn_match, Bool.false_eq_true,
          ↓reduceIte,
        Bool.and_true, hf _ _ hw1, hf _ _ hw2, Nat.add_eq, Nat.add_zero]
  · intro ha1; refine ⟨?_, ?_⟩
    · dsimp only [sVBPB56K, j3ToSJet]; rw [hfs, ha1]; exact (h1 ha1).symm
    · simp only [sPB56K, row1SumK, j3ToSJet, j3VBPB, ha.1, ha.2.1, ha.2.2, hw3z, hw4z, hw5z, ha1,
        fj_wAbsK_zero_w, fj_bool_casesOn_ite, fj_option_casesOn_match, Bool.false_eq_true,
          ↓reduceIte,
        Bool.true_and, Bool.and_true, hf _ _ hw0, hf _ _ hw1, hf _ _ hw2, Nat.add_eq, Nat.add_zero]
  · intro ha2; refine ⟨?_, ?_⟩
    · dsimp only [sVBPB56K, j3ToSJet]; rw [hfs, ha2]; exact (h2 ha2).symm
    · simp only [sPB56K, row2SumK, j3ToSJet, j3VBPB, ha.1, ha.2.1, ha.2.2, hw3z, hw4z, hw5z, ha2,
        fj_wAbsK_zero_w, fj_bool_casesOn_ite, fj_option_casesOn_match, Bool.false_eq_true,
          ↓reduceIte,
        Bool.true_and, hf _ _ hw0, hf _ _ hw1, hf _ _ hw2, Nat.add_eq, Nat.add_zero]
  · simp only [j3E, j3G, sFullSumsK, gradSum56K, ha.2.1, ha.2.2, hw3z, hw4z, hw5z,
      fj_wAbsK_zero_w, fj_natCeilShift56K_zero, fj_bool_casesOn_ite, fj_option_casesOn_match,
      Bool.false_eq_true, ↓reduceIte, Nat.add_eq, Nat.mul_eq, Nat.add_zero, Nat.zero_add,
        Nat.zero_mul, Nat.mul_zero, Nat.add_assoc,
      hf _ _ hw0, hf _ _ hw1, hf _ _ hw2,
      show ∀ (b : Bool) (w : Nat), (b = false → w = 0) → ∀ k, (if b = true then w * (if b = true
        then k else Nat.zero) else Nat.zero) = w * k from fun b w hw k => by cases h : b <;> simp
        [hw, h]]
    congr 2
    refine congrArg₂ (fun a b : Nat => a + b) ?_ (congrArg₂ (fun a b : Nat => a + b) ?_ ?_)
    · cases h : box.a.a0
      · simp only [hw0 h, Nat.zero_mul, Bool.false_eq_true, ↓reduceIte, Nat.zero_eq]
      · simp only [h, ↓reduceIte]
    · cases h : box.a.a1
      · simp only [hw1 h, Nat.zero_mul, Bool.false_eq_true, ↓reduceIte, Nat.zero_eq]
      · simp only [h, ↓reduceIte]
    · cases h : box.a.a2
      · simp only [hw2 h, Nat.zero_mul, Bool.false_eq_true, ↓reduceIte, Nat.zero_eq]
      · simp only [h, ↓reduceIte]

private theorem j3PB_eq_sFullSums (box : SBox56)
    (ha : box.a.a3 = false ∧ box.a.a4 = false ∧ box.a.a5 = false)
    (haw : ∀ i : Fin 6, box.a.get i = false → box.w.get i = 0) (x : J3) :
    let (p0, p1, p2) := j3PB box.w x
    let fs := sFullSumsK box.w box.a (j3E box.a x)
    (box.a.a0 = true → p0 = siInflateK x.g0 fs.r0) ∧
    (box.a.a1 = true → p1 = siInflateK x.g1 fs.r1) ∧
    (box.a.a2 = true → p2 = siInflateK x.g2 fs.r2) :=
  (j3VBPB_eq_sFullSums box ha haw x).2

/-! ## Jet Operation Homomorphisms (`SJetEqOn`) -/

private theorem j3_eqOn_const (a : SBoxA) (ha : a.a3 = false ∧ a.a4 = false ∧ a.a5 = false) (v : SI)
  :
    SJetEqOn a (j3ToSJet a (j3Const v)) (.const v) := by
  refine ⟨rfl, ?_, ?_⟩
  · intro i hi; fin_cases i <;> simp_all [j3ToSJet, j3Const, SJet56.getG, SVec6.get, SBoxA.get]
  · intro i j hi hj; fin_cases i <;> fin_cases j <;> simp_all [j3ToSJet, j3Const, SJet56.getE,
    SHess6.get, SBoxA.get]

private theorem j3_eqOn_lin (a : SBoxA) (ha : a.a3 = false ∧ a.a4 = false ∧ a.a5 = false) (v g0 g1
  g2 : SI) :
    SJetEqOn a (j3ToSJet a (j3Lin v g0 g1 g2)) (.lin v ⟨g0, g1, g2, .zero, .zero, .zero⟩) := by
  refine ⟨rfl, ?_, ?_⟩
  · intro i hi; fin_cases i <;> simp_all [j3ToSJet, j3Lin, SJet56.getG, SVec6.get, SBoxA.get]
  · intro i j hi hj; fin_cases i <;> fin_cases j <;> simp_all [j3ToSJet, j3Lin, SJet56.getE,
    SHess6.get, SBoxA.get]

private theorem j3_eqOn_add (a : SBoxA) (ha : a.a3 = false ∧ a.a4 = false ∧ a.a5 = false) (x y : J3)
  :
    SJetEqOn a (j3ToSJet a (j3Add x y)) (sAddJet56K (j3ToSJet a x) (j3ToSJet a y)) := by
  refine ⟨rfl, ?_, ?_⟩
  · intro i hi; fin_cases i <;> simp_all [j3ToSJet, j3Add, sAddJet56K, addGK, SJet56.getG,
    SVec6.get, SBoxA.get]
  · intro i j hi hj; fin_cases i <;> fin_cases j <;> simp_all [j3ToSJet, j3Add, sAddJet56K, addHK,
    SJet56.getE, SHess6.get, SBoxA.get]

private theorem j3_eqOn_sub (a : SBoxA) (ha : a.a3 = false ∧ a.a4 = false ∧ a.a5 = false) (x y : J3)
  :
    SJetEqOn a (j3ToSJet a (j3Sub x y)) (sSubJet56K (j3ToSJet a x) (j3ToSJet a y)) := by
  refine ⟨rfl, ?_, ?_⟩
  · intro i hi; fin_cases i <;> simp_all [j3ToSJet, j3Sub, sSubJet56K, subGK, SJet56.getG,
    SVec6.get, SBoxA.get]
  · intro i j hi hj; fin_cases i <;> fin_cases j <;> simp_all [j3ToSJet, j3Sub, sSubJet56K, subHK,
    SJet56.getE, SHess6.get, SBoxA.get]

private theorem j3_eqOn_neg (a : SBoxA) (ha : a.a3 = false ∧ a.a4 = false ∧ a.a5 = false) (x : J3) :
    SJetEqOn a (j3ToSJet a (j3Neg x)) (sSubJet56K (.const .zero) (j3ToSJet a x)) := by
  have hneg : ∀ I : SI, siSub .zero I = siNeg I := fun I => by cases I <;> rfl
  refine ⟨by simp [j3ToSJet, j3Neg, sSubJet56K, SJet56.val, siSubK_eq, siNegK_eq, hneg], ?_, ?_⟩
  · intro i hi; fin_cases i <;> simp_all [j3ToSJet, j3Neg, sSubJet56K, negGK, SJet56.getG,
    SVec6.get, SBoxA.get, siSubK_eq, siNegK_eq, hneg]
  · intro i j hi hj; fin_cases i <;> fin_cases j <;> simp_all [j3ToSJet, j3Neg, sSubJet56K, negHK,
    SJet56.getE, SHess6.get, SBoxA.get, siSubK_eq, siNegK_eq, hneg]

private theorem j3_eqOn_addK (a : SBoxA) (ha : a.a3 = false ∧ a.a4 = false ∧ a.a5 = false) (x : J3)
  (c : SI) :
    SJetEqOn a (j3ToSJet a (j3AddK x c)) (sAddJet56K (j3ToSJet a x) (.const c)) := by
  refine ⟨rfl, ?_, ?_⟩
  · intro i hi; fin_cases i <;> simp_all [j3ToSJet, j3AddK, sAddJet56K, SJet56.getG, SVec6.get,
    SBoxA.get, siAddK_eq, fj_siAdd_zero_r]
  · intro i j hi hj; fin_cases i <;> fin_cases j <;> simp_all [j3ToSJet, j3AddK, sAddJet56K,
    SJet56.getE, SHess6.get, SBoxA.get, siAddK_eq, fj_siAdd_zero_r]

private theorem j3_eqOn_addLin (a : SBoxA) (ha : a.a3 = false ∧ a.a4 = false ∧ a.a5 = false) (x :
  J3) (c0 g0 g1 g2 : SI) :
    SJetEqOn a (j3ToSJet a (j3AddLin x c0 g0 g1 g2))
      (sAddJet56K (j3ToSJet a x) (.lin c0 ⟨g0, g1, g2, .zero, .zero, .zero⟩)) := by
  refine ⟨rfl, ?_, ?_⟩
  · intro i hi; fin_cases i <;> simp_all [j3ToSJet, j3AddLin, sAddJet56K, addGK, SJet56.getG,
    SVec6.get, SBoxA.get]
  · intro i j hi hj; fin_cases i <;> fin_cases j <;> simp_all [j3ToSJet, j3AddLin, sAddJet56K,
    addHK, SJet56.getE, SHess6.get, SBoxA.get]

private theorem j3_eqOn_mulK (a : SBoxA) (ha : a.a3 = false ∧ a.a4 = false ∧ a.a5 = false) (x : J3)
  (c : SI) :
    SJetEqOn a (j3ToSJet a (j3MulK x c)) (sMulJetK56K (j3ToSJet a x) c) := by
  have hbr : ∀ b : Bool, Bool.casesOn b SI.zero SI.zero = SI.zero := fun b => by cases b <;> rfl
  cases c with
  | zero =>
    refine ⟨rfl, ?_, ?_⟩
    · intro i hi; fin_cases i <;> simp_all [j3ToSJet, j3MulK, j3Const, sMulJetK56K, SJet56.getG,
      SVec6.get, SBoxA.get]
    · intro i j hi hj; fin_cases i <;> fin_cases j <;> simp_all [j3ToSJet, j3MulK, j3Const,
      sMulJetK56K, SJet56.getE, SHess6.get, SBoxA.get]
  | pos _ _ =>
    refine ⟨rfl, ?_, ?_⟩
    · intro i hi; fin_cases i <;> simp_all [j3ToSJet, j3MulK, sMulJetK56K, mulKGK,
      fj_bool_casesOn_ite, ite_self, hbr, SJet56.getG, SVec6.get, SBoxA.get]
    · intro i j hi hj; fin_cases i <;> fin_cases j <;> simp_all [j3ToSJet, j3MulK, sMulJetK56K,
      mulKHK, fj_bool_casesOn_ite, ite_self, hbr, SJet56.getE, SHess6.get, SBoxA.get]
  | neg _ _ =>
    refine ⟨rfl, ?_, ?_⟩
    · intro i hi; fin_cases i <;> simp_all [j3ToSJet, j3MulK, sMulJetK56K, mulKGK,
      fj_bool_casesOn_ite, ite_self, hbr, SJet56.getG, SVec6.get, SBoxA.get]
    · intro i j hi hj; fin_cases i <;> fin_cases j <;> simp_all [j3ToSJet, j3MulK, sMulJetK56K,
      mulKHK, fj_bool_casesOn_ite, ite_self, hbr, SJet56.getE, SHess6.get, SBoxA.get]
  | mix _ _ =>
    refine ⟨rfl, ?_, ?_⟩
    · intro i hi; fin_cases i <;> simp_all [j3ToSJet, j3MulK, sMulJetK56K, mulKGK,
      fj_bool_casesOn_ite, ite_self, hbr, SJet56.getG, SVec6.get, SBoxA.get]
    · intro i j hi hj; fin_cases i <;> fin_cases j <;> simp_all [j3ToSJet, j3MulK, sMulJetK56K,
      mulKHK, fj_bool_casesOn_ite, ite_self, hbr, SJet56.getE, SHess6.get, SBoxA.get]

private theorem j3_eqOn_sqr (box : SBox56) (ha : box.a.a3 = false ∧ box.a.a4 = false ∧ box.a.a5 =
  false)
    (haw : ∀ i : Fin 6, box.a.get i = false → box.w.get i = 0) (x : J3) :
    SJetEqOn box.a (j3ToSJet box.a (j3Sqr box.w x)) (sSqrJet56K box (j3ToSJet box.a x)) := by
  obtain ⟨hv, _, h0, h1, h2, _⟩ := j3_sVBPB_toSJet box ha haw x
  refine ⟨rfl, ?_, ?_⟩
  · intro i hi; fin_cases i <;> simp_all [j3ToSJet, j3Sqr, sSqrJet56K, SJet56.getG, SVec6.get,
    SBoxA.get]
  · intro i j hi hj
    have hsq_eq : sSqrJet56K box (j3ToSJet box.a x) =
        .full (siMul56K x.v x.v)
          ⟨siDblK (siMul56K (j3G box.a x).p0 x.v), siDblK (siMul56K (j3G box.a x).p1 x.v),
           siDblK (siMul56K (j3G box.a x).p2 x.v), siDblK (siMul56K (j3G box.a x).p3 x.v),
           siDblK (siMul56K (j3G box.a x).p4 x.v), siDblK (siMul56K (j3G box.a x).p5 x.v)⟩
          (sSqrFullHK box.a (sVBPB56K box (j3ToSJet box.a x)).1 (sVBPB56K box (j3ToSJet box.a x)).2
            (match j3ToSJet box.a x with | .full _ _ e => e | _ => sHessZero)) := rfl
    have hp0 : box.a.a0 = true → (sVBPB56K box (j3ToSJet box.a x)).2.p0 = (j3VBPB box.w x).p0 := fun
      h => (h0 h).1
    have hp1 : box.a.a1 = true → (sVBPB56K box (j3ToSJet box.a x)).2.p1 = (j3VBPB box.w x).p1 := fun
      h => (h1 h).1
    have hp2 : box.a.a2 = true → (sVBPB56K box (j3ToSJet box.a x)).2.p2 = (j3VBPB box.w x).p2 := fun
      h => (h2 h).1
    rw [hsq_eq, hv]
    fin_cases i <;> fin_cases j <;>
      first
      | (simp only [SBoxA.get, ha.1, ha.2.1, ha.2.2, Bool.false_eq_true] at hi hj; done)
      | (simp only [SBoxA.get, ha.1, ha.2.1, ha.2.2] at hi hj
         simp only [sSqrFullHK, SJet56.getE, SHess6.get, hi, hj,
           Bool.true_and, Bool.and_true, fj_bool_casesOn_ite, fj_option_casesOn_match, ↓reduceIte,
             Bool.false_eq_true,
           hp0, hp1, hp2, forall_true_left]
         simp only [j3ToSJet, j3Sqr, SJet56.getE, SHess6.get, hi, hj,
           Bool.true_and, Bool.and_true, fj_bool_casesOn_ite, fj_option_casesOn_match, ↓reduceIte,
             Bool.false_eq_true])

private theorem j3_eqOn_mul (box : SBox56) (ha : box.a.a3 = false ∧ box.a.a4 = false ∧ box.a.a5 =
  false)
    (haw : ∀ i : Fin 6, box.a.get i = false → box.w.get i = 0) (x y : J3) :
    SJetEqOn box.a (j3ToSJet box.a (j3Mul box.w x y)) (sMulJetS56K box (j3ToSJet box.a x) (j3ToSJet
      box.a y)) := by
  obtain ⟨hvA, _, hA0, hA1, hA2, _⟩ := j3_sVBPB_toSJet box ha haw x
  obtain ⟨hvB, _, hB0, hB1, hB2, _⟩ := j3_sVBPB_toSJet box ha haw y
  refine ⟨rfl, ?_, ?_⟩
  · intro i hi; fin_cases i <;> simp_all [j3ToSJet, j3Mul, sMulJetS56K, sMulG56K, SJet56.getG,
    SVec6.get, SBoxA.get]
  · intro i j hi hj
    have hmul_eq : sMulJetS56K box (j3ToSJet box.a x) (j3ToSJet box.a y) =
        .full (siMul56K x.v y.v) (sMulG56K x.v y.v (j3G box.a x) (j3G box.a y))
          (sMulFullHK box.a (sVBPB56K box (j3ToSJet box.a x)).1 (sVBPB56K box (j3ToSJet box.a y)).1
            (sVBPB56K box (j3ToSJet box.a x)).2 (sVBPB56K box (j3ToSJet box.a y)).2
            (match j3ToSJet box.a x with | .full _ _ e => e | _ => sHessZero)
            (match j3ToSJet box.a y with | .full _ _ e => e | _ => sHessZero)) := rfl
    have hAp0 : box.a.a0 = true → (sVBPB56K box (j3ToSJet box.a x)).2.p0 = (j3VBPB box.w x).p0 :=
      fun h => (hA0 h).1
    have hBp0 : box.a.a0 = true → (sVBPB56K box (j3ToSJet box.a y)).2.p0 = (j3VBPB box.w y).p0 :=
      fun h => (hB0 h).1
    have hAp1 : box.a.a1 = true → (sVBPB56K box (j3ToSJet box.a x)).2.p1 = (j3VBPB box.w x).p1 :=
      fun h => (hA1 h).1
    have hBp1 : box.a.a1 = true → (sVBPB56K box (j3ToSJet box.a y)).2.p1 = (j3VBPB box.w y).p1 :=
      fun h => (hB1 h).1
    have hAp2 : box.a.a2 = true → (sVBPB56K box (j3ToSJet box.a x)).2.p2 = (j3VBPB box.w x).p2 :=
      fun h => (hA2 h).1
    have hBp2 : box.a.a2 = true → (sVBPB56K box (j3ToSJet box.a y)).2.p2 = (j3VBPB box.w y).p2 :=
      fun h => (hB2 h).1
    rw [hmul_eq, hvA, hvB]
    fin_cases i <;> fin_cases j <;>
      first
      | (simp only [SBoxA.get, ha.1, ha.2.1, ha.2.2, Bool.false_eq_true] at hi hj; done)
      | (simp only [SBoxA.get, ha.1, ha.2.1, ha.2.2] at hi hj
         simp only [sMulFullHK, SJet56.getE, SHess6.get, hi, hj,
           Bool.true_and, Bool.and_true, fj_bool_casesOn_ite, fj_option_casesOn_match, ↓reduceIte,
             Bool.false_eq_true,
           hAp0, hBp0, hAp1, hBp1, hAp2, hBp2, forall_true_left]
         simp only [j3ToSJet, j3Mul, SJet56.getE, SHess6.get, hi, hj,
           Bool.true_and, Bool.and_true, fj_bool_casesOn_ite, fj_option_casesOn_match, ↓reduceIte,
             Bool.false_eq_true])

private theorem j3_eqOn_unary_of_pb (box : SBox56) (ha : box.a.a3 = false ∧ box.a.a4 = false ∧
  box.a.a5 = false)
    (x : J3) (PA : SVec6)
    (h0 : box.a.a0 = true → PA.p0 = (j3VBPB box.w x).p0)
    (h1 : box.a.a1 = true → PA.p1 = (j3VBPB box.w x).p1)
    (h2 : box.a.a2 = true → PA.p2 = (j3VBPB box.w x).p2)
    (uV uFv uFb uSb : SI) :
    let pb := j3VBPB box.w x
    SJetEqOn box.a (j3ToSJet box.a (j3Unary x pb.p0 pb.p1 pb.p2 uV uFv uFb uSb))
      (sUnaryJetWithPB56K box.a (j3ToSJet box.a x) PA uV uFv uFb uSb) := by
  refine ⟨rfl, ?_, ?_⟩
  · intro i hi; fin_cases i <;> simp_all [j3ToSJet, j3Unary, sUnaryJetWithPB56K, mulKGK,
    SJet56.getG, SVec6.get, SBoxA.get]
  · intro i j hi hj
    fin_cases i <;> fin_cases j <;>
      first
      | (simp only [SBoxA.get, ha.1, ha.2.1, ha.2.2, Bool.false_eq_true] at hi hj; done)
      | (simp only [SBoxA.get, ha.1, ha.2.1, ha.2.2] at hi hj
         simp only [sUnaryJetWithPB56K, sUnaryFullHK, mulKGK, SJet56.getE, SHess6.get, hi, hj,
           Bool.true_and, Bool.and_true, fj_bool_casesOn_ite, fj_option_casesOn_match, ↓reduceIte,
             Bool.false_eq_true,
           h0, h1, h2, forall_true_left]
         simp only [j3ToSJet, j3Unary, SJet56.getE, SHess6.get, hi, hj,
           Bool.true_and, Bool.and_true, fj_bool_casesOn_ite, fj_option_casesOn_match, ↓reduceIte,
             Bool.false_eq_true])

private theorem j3_eqOn_invPos (box : SBox56) (ha : box.a.a3 = false ∧ box.a.a4 = false ∧ box.a.a5 =
  false)
    (haw : ∀ i : Fin 6, box.a.get i = false → box.w.get i = 0) {x r : J3} (h : j3InvPos box.w x =
      some r) :
    ∃ R, sInvJet56K true box (j3ToSJet box.a x) = some R ∧ SJetEqOn box.a (j3ToSJet box.a r) R := by
  obtain ⟨hv, _, h0, h1, h2, _⟩ := j3_sVBPB_toSJet box ha haw x
  unfold j3InvPos at h
  cases hi1 : siInvPos56K x.v with
  | none => simp [hi1] at h
  | some invV =>
    simp [hi1] at h
    cases hi2 : siInvPos56K (j3VBPB box.w x).vb with
    | none => simp [hi2] at h
    | some invB =>
      simp [hi2] at h; subst h
      have hs : sInvJet56K true box (j3ToSJet box.a x) =
          some (sUnaryJetWithPB56K box.a (j3ToSJet box.a x) (sVBPB56K box (j3ToSJet box.a x)).2
            invV (siNegK (siMul56K invV invV))
            (siNegK (siMul56K invB invB)) (siDblK (siMul56K (siMul56K invB invB) invB))) := by
        have hdef : sInvJet56K true box (j3ToSJet box.a x) =
            Option.casesOn (siInvPos56K x.v) none fun invV' =>
              Option.casesOn (siInvPos56K (sVBPB56K box (j3ToSJet box.a x)).1) none fun invB' =>
                let invB2 := siMul56K invB' invB'
                some (sUnaryJetWithPB56K box.a (j3ToSJet box.a x) (sVBPB56K box (j3ToSJet box.a
                  x)).2
                  invV' (siNegK (siMul56K invV' invV')) (siNegK invB2) (siDblK (siMul56K invB2
                    invB'))) := rfl
        rw [hdef, hi1, hv, hi2]
      exact ⟨_, hs, j3_eqOn_unary_of_pb box ha x _ (fun h => (h0 h).1) (fun h => (h1 h).1) (fun h =>
        (h2 h).1)
        invV (siNegK (siMul56K invV invV))
        (siNegK (siMul56K invB invB)) (siDblK (siMul56K (siMul56K invB invB) invB))⟩

private theorem j3_eqOn_sqrt (box : SBox56) (ha : box.a.a3 = false ∧ box.a.a4 = false ∧ box.a.a5 =
  false)
    (haw : ∀ i : Fin 6, box.a.get i = false → box.w.get i = 0) {p0 p1 p2 p3 : QR} {x r : J3}
    (h : j3Sqrt box.w p0 p1 p2 p3 x = some r) :
    ∃ R, sSqrtJet56K box p0 p1 p2 p3 (j3ToSJet box.a x) = some R ∧ SJetEqOn box.a (j3ToSJet box.a r)
      R := by
  obtain ⟨hv, _, h0, h1, h2, _⟩ := j3_sVBPB_toSJet box ha haw x
  unfold j3Sqrt at h
  cases h1' : siSqrtBr56K x.v p0 p1 <;> simp [h1'] at h; rename_i uV
  cases h2' : siSqrtBr56K (j3VBPB box.w x).vb p2 p3 <;> simp [h2'] at h; rename_i uB
  cases h3' : siInvPos56K (siDblK uV) <;> simp [h3'] at h; rename_i uFv
  cases h4' : siInvPos56K (siDblK uB) <;> simp [h4'] at h; rename_i uFb
  cases h5' : siInvPos56K (siDblK (j3VBPB box.w x).vb) <;> simp [h5'] at h; rename_i inv2VB; subst h
  have hs : sSqrtJet56K box p0 p1 p2 p3 (j3ToSJet box.a x) =
      some (sUnaryJetWithPB56K box.a (j3ToSJet box.a x) (sVBPB56K box (j3ToSJet box.a x)).2
        uV uFv uFb (siNegK (siMul56K uFb inv2VB))) := by
    have hdef : sSqrtJet56K box p0 p1 p2 p3 (j3ToSJet box.a x) =
        Option.casesOn (siSqrtBr56K x.v p0 p1) none fun uV' =>
          Option.casesOn (siSqrtBr56K (sVBPB56K box (j3ToSJet box.a x)).1 p2 p3) none fun uB' =>
            Option.casesOn (siInvPos56K (siDblK uV')) none fun uFv' =>
              Option.casesOn (siInvPos56K (siDblK uB')) none fun uFb' =>
                Option.casesOn (siInvPos56K (siDblK (sVBPB56K box (j3ToSJet box.a x)).1)) none fun
                  inv2VB' =>
                  some (sUnaryJetWithPB56K box.a (j3ToSJet box.a x) (sVBPB56K box (j3ToSJet box.a
                    x)).2
                    uV' uFv' uFb' (siNegK (siMul56K uFb' inv2VB'))) := rfl
    rw [hdef, h1']; dsimp only; rw [hv, h2']; dsimp only; rw [h3']; dsimp only; rw [h4']; dsimp
      only; rw [h5']
  exact ⟨_, hs, j3_eqOn_unary_of_pb box ha x _ (fun h => (h0 h).1) (fun h => (h1 h).1) (fun h => (h2
    h).1)
    uV uFv uFb (siNegK (siMul56K uFb inv2VB))⟩

private theorem j3_eqOn_atan (box : SBox56) (ha : box.a.a3 = false ∧ box.a.a4 = false ∧ box.a.a5 =
  false)
    (haw : ∀ i : Fin 6, box.a.get i = false → box.w.get i = 0) (x : J3) :
    ∃ R, sAtanJet56K box (j3ToSJet box.a x) = some R ∧ SJetEqOn box.a (j3ToSJet box.a (j3Atan box.w
      x)) R := by
  obtain ⟨hv, _, h0, h1, h2, _⟩ := j3_sVBPB_toSJet box ha haw x
  have hs : sAtanJet56K box (j3ToSJet box.a x) =
      some (sUnaryJetWithPB56K box.a (j3ToSJet box.a x) (sVBPB56K box (j3ToSJet box.a x)).2
        (siAtanValue56K x.v) (siAtanFirst56K x.v)
        (siAtanFirst56K (j3VBPB box.w x).vb) (siCapTight56K (j3VBPB box.w x).vb)) := by
    have hdef : sAtanJet56K box (j3ToSJet box.a x) =
        some (sUnaryJetWithPB56K box.a (j3ToSJet box.a x) (sVBPB56K box (j3ToSJet box.a x)).2
          (siAtanValue56K x.v) (siAtanFirst56K x.v)
          (siAtanFirst56K (sVBPB56K box (j3ToSJet box.a x)).1) (siCapTight56K (sVBPB56K box
            (j3ToSJet box.a x)).1)) := rfl
    rw [hdef, hv]
  exact ⟨_, hs, j3_eqOn_unary_of_pb box ha x _ (fun h => (h0 h).1) (fun h => (h1 h).1) (fun h => (h2
    h).1)
    (siAtanValue56K x.v) (siAtanFirst56K x.v)
    (siAtanFirst56K (j3VBPB box.w x).vb) (siCapTight56K (j3VBPB box.w x).vb)⟩

private theorem j3_eqOn_mulAff0 (box : SBox56) (ha : box.a.a3 = false ∧ box.a.a4 = false ∧ box.a.a5
  = false)
    (haw : ∀ i : Fin 6, box.a.get i = false → box.w.get i = 0) (av s : SI) (x : J3) :
    SJetEqOn box.a (j3ToSJet box.a (j3MulAff0 box.w av s x))
      (tetraMulAff0K box av s (j3ToSJet box.a x)) := by
  obtain ⟨_, _, h0, h1, h2, _⟩ := j3_sVBPB_toSJet box ha haw x
  have hp0 : box.a.a0 = true → (sPB56K box (j3ToSJet box.a x)).p0 = (j3PB box.w x).1 := fun h => (h0
    h).2
  have hp1 : box.a.a1 = true → (sPB56K box (j3ToSJet box.a x)).p1 = (j3PB box.w x).2.1 := fun h =>
    (h1 h).2
  have hp2 : box.a.a2 = true → (sPB56K box (j3ToSJet box.a x)).p2 = (j3PB box.w x).2.2 := fun h =>
    (h2 h).2
  have hdef : tetraMulAff0K box av s (j3ToSJet box.a x) =
      let va := siInflateK av (natCeilShift56K (wAbsK box.w.w0 s))
      let pb := sPB56K box (j3ToSJet box.a x)
      let g := j3G box.a x
      let e := match j3ToSJet box.a x with | .full _ _ e => e | _ => sHessZero
      .full (siMul56K av x.v)
        ⟨siAddK (siMul56K g.p0 av) (siMul56K s x.v), siMul56K g.p1 av, siMul56K g.p2 av,
         siMul56K g.p3 av, siMul56K g.p4 av, siMul56K g.p5 av⟩
        ⟨⟨siAddK (siAddK (siMul56K e.r012.e00 va) (siMul56K s pb.p0)) (siMul56K s pb.p0),
          siAddK (siMul56K e.r012.e10 va) (siMul56K s pb.p1), siMul56K e.r012.e11 va,
          siAddK (siMul56K e.r012.e20 va) (siMul56K s pb.p2), siMul56K e.r012.e21 va, siMul56K
            e.r012.e22 va⟩,
         none, none, none⟩ := by simp [tetraMulAff0K, j3ToSJet, j3G, ha.1, ha.2.1, ha.2.2]
  refine ⟨rfl, ?_, ?_⟩
  · intro i hi; fin_cases i <;> simp_all [j3ToSJet, j3MulAff0, tetraMulAff0K, SJet56.getG,
    SVec6.get, SBoxA.get]
  · intro i j hi hj
    rw [hdef]
    fin_cases i <;> fin_cases j <;>
      first
      | (simp only [SBoxA.get, ha.1, ha.2.1, ha.2.2, Bool.false_eq_true] at hi hj; done)
      | (simp only [SBoxA.get, ha.1, ha.2.1, ha.2.2] at hi hj
         simp only [j3MulAff0, SJet56.getE, SHess6.get, Option.getD_some, hi, hj,
           Bool.true_and, Bool.and_true, fj_bool_casesOn_ite, fj_option_casesOn_match, ↓reduceIte,
             Bool.false_eq_true,
           hp0, hp1, hp2, forall_true_left]
         simp only [j3ToSJet, SJet56.getE, SHess6.get, Option.getD_some, hi, hj,
           Bool.true_and, Bool.and_true, fj_bool_casesOn_ite, fj_option_casesOn_match, ↓reduceIte,
             Bool.false_eq_true])

private theorem j3_eqOn_mulAff1 (box : SBox56) (ha : box.a.a3 = false ∧ box.a.a4 = false ∧ box.a.a5
  = false)
    (haw : ∀ i : Fin 6, box.a.get i = false → box.w.get i = 0) (av s : SI) (x : J3) :
    SJetEqOn box.a (j3ToSJet box.a (j3MulAff1 box.w av s x))
      (tetraMulAff1K box av s (j3ToSJet box.a x)) := by
  obtain ⟨_, _, h0, h1, h2, _⟩ := j3_sVBPB_toSJet box ha haw x
  have hp0 : box.a.a0 = true → (sPB56K box (j3ToSJet box.a x)).p0 = (j3PB box.w x).1 := fun h => (h0
    h).2
  have hp1 : box.a.a1 = true → (sPB56K box (j3ToSJet box.a x)).p1 = (j3PB box.w x).2.1 := fun h =>
    (h1 h).2
  have hp2 : box.a.a2 = true → (sPB56K box (j3ToSJet box.a x)).p2 = (j3PB box.w x).2.2 := fun h =>
    (h2 h).2
  have hdef : tetraMulAff1K box av s (j3ToSJet box.a x) =
      let va := siInflateK av (natCeilShift56K (wAbsK box.w.w1 s))
      let pb := sPB56K box (j3ToSJet box.a x)
      let g := j3G box.a x
      let e := match j3ToSJet box.a x with | .full _ _ e => e | _ => sHessZero
      .full (siMul56K av x.v)
        ⟨siMul56K g.p0 av, siAddK (siMul56K g.p1 av) (siMul56K s x.v), siMul56K g.p2 av,
         siMul56K g.p3 av, siMul56K g.p4 av, siMul56K g.p5 av⟩
        ⟨⟨siMul56K e.r012.e00 va, siAddK (siMul56K e.r012.e10 va) (siMul56K s pb.p0),
          siAddK (siAddK (siMul56K e.r012.e11 va) (siMul56K s pb.p1)) (siMul56K s pb.p1),
          siMul56K e.r012.e20 va, siAddK (siMul56K e.r012.e21 va) (siMul56K s pb.p2), siMul56K
            e.r012.e22 va⟩,
         none, none, none⟩ := by simp [tetraMulAff1K, j3ToSJet, j3G, ha.1, ha.2.1, ha.2.2]
  refine ⟨rfl, ?_, ?_⟩
  · intro i hi; fin_cases i <;> simp_all [j3ToSJet, j3MulAff1, tetraMulAff1K, SJet56.getG,
    SVec6.get, SBoxA.get]
  · intro i j hi hj
    rw [hdef]
    fin_cases i <;> fin_cases j <;>
      first
      | (simp only [SBoxA.get, ha.1, ha.2.1, ha.2.2, Bool.false_eq_true] at hi hj; done)
      | (simp only [SBoxA.get, ha.1, ha.2.1, ha.2.2] at hi hj
         simp only [j3MulAff1, SJet56.getE, SHess6.get, Option.getD_some, hi, hj,
           Bool.true_and, Bool.and_true, fj_bool_casesOn_ite, fj_option_casesOn_match, ↓reduceIte,
             Bool.false_eq_true,
           hp0, hp1, hp2, forall_true_left]
         simp only [j3ToSJet, SJet56.getE, SHess6.get, Option.getD_some, hi, hj,
           Bool.true_and, Bool.and_true, fj_bool_casesOn_ite, fj_option_casesOn_match, ↓reduceIte,
             Bool.false_eq_true])

private theorem j3_eqOn_mulAff2 (box : SBox56) (ha : box.a.a3 = false ∧ box.a.a4 = false ∧ box.a.a5
  = false)
    (haw : ∀ i : Fin 6, box.a.get i = false → box.w.get i = 0) (av s : SI) (x : J3) :
    SJetEqOn box.a (j3ToSJet box.a (j3MulAff2 box.w av s x))
      (tetraMulAff2K box av s (j3ToSJet box.a x)) := by
  obtain ⟨_, _, h0, h1, h2, _⟩ := j3_sVBPB_toSJet box ha haw x
  have hp0 : box.a.a0 = true → (sPB56K box (j3ToSJet box.a x)).p0 = (j3PB box.w x).1 := fun h => (h0
    h).2
  have hp1 : box.a.a1 = true → (sPB56K box (j3ToSJet box.a x)).p1 = (j3PB box.w x).2.1 := fun h =>
    (h1 h).2
  have hp2 : box.a.a2 = true → (sPB56K box (j3ToSJet box.a x)).p2 = (j3PB box.w x).2.2 := fun h =>
    (h2 h).2
  have hdef : tetraMulAff2K box av s (j3ToSJet box.a x) =
      let va := siInflateK av (natCeilShift56K (wAbsK box.w.w2 s))
      let pb := sPB56K box (j3ToSJet box.a x)
      let g := j3G box.a x
      let e := match j3ToSJet box.a x with | .full _ _ e => e | _ => sHessZero
      .full (siMul56K av x.v)
        ⟨siMul56K g.p0 av, siMul56K g.p1 av, siAddK (siMul56K g.p2 av) (siMul56K s x.v),
         siMul56K g.p3 av, siMul56K g.p4 av, siMul56K g.p5 av⟩
        ⟨⟨siMul56K e.r012.e00 va, siMul56K e.r012.e10 va, siMul56K e.r012.e11 va,
          siAddK (siMul56K e.r012.e20 va) (siMul56K s pb.p0),
          siAddK (siMul56K e.r012.e21 va) (siMul56K s pb.p1),
          siAddK (siAddK (siMul56K e.r012.e22 va) (siMul56K s pb.p2)) (siMul56K s pb.p2)⟩,
         none, none, none⟩ := by simp [tetraMulAff2K, j3ToSJet, j3G, ha.1, ha.2.1, ha.2.2]
  refine ⟨rfl, ?_, ?_⟩
  · intro i hi; fin_cases i <;> simp_all [j3ToSJet, j3MulAff2, tetraMulAff2K, SJet56.getG,
    SVec6.get, SBoxA.get]
  · intro i j hi hj
    rw [hdef]
    fin_cases i <;> fin_cases j <;>
      first
      | (simp only [SBoxA.get, ha.1, ha.2.1, ha.2.2, Bool.false_eq_true] at hi hj; done)
      | (simp only [SBoxA.get, ha.1, ha.2.1, ha.2.2] at hi hj
         simp only [j3MulAff2, SJet56.getE, SHess6.get, Option.getD_some, hi, hj,
           Bool.true_and, Bool.and_true, fj_bool_casesOn_ite, fj_option_casesOn_match, ↓reduceIte,
             Bool.false_eq_true,
           hp0, hp1, hp2, forall_true_left]
         simp only [j3ToSJet, SJet56.getE, SHess6.get, Option.getD_some, hi, hj,
           Bool.true_and, Bool.and_true, fj_bool_casesOn_ite, fj_option_casesOn_match, ↓reduceIte,
             Bool.false_eq_true])

/-! ## Exact Leaf-Checker Equivalence -/

theorem j3SlackOk_eq (box : SBox56) (ha : box.a.a3 = false ∧ box.a.a4 = false ∧ box.a.a5 = false)
    (haw : ∀ i : Fin 6, box.a.get i = false → box.w.get i = 0) (r : J3) :
    j3SlackOk box r = sSlackOk56K box (j3ToSJet box.a r) := by
  obtain ⟨_, _, _, _, _, hinfl⟩ := j3_sVBPB_toSJet box ha haw r
  have hw0 : box.a.a0 = false → box.w.w0 = 0 := haw 0
  have hw1 : box.a.a1 = false → box.w.w1 = 0 := haw 1
  have hw2 : box.a.a2 = false → box.w.w2 = 0 := haw 2
  have hw3z : box.w.w3 = 0 := haw 3 ha.1
  have hw4z : box.w.w4 = 0 := haw 4 ha.2.1
  have hw5z : box.w.w5 = 0 := haw 5 ha.2.2
  have hf : ∀ (b : Bool) (w : Nat), (b = false → w = 0) → ∀ y : SI, wAbsK w (if b = true then y else
    .zero) = wAbsK w y :=
    fun b w hw y => by cases h : b <;> simp [hw, h, fj_wAbsK_zero_w]
  have hfa : ∀ (b c : Bool) (w : Nat), (b = false → w = 0) → ∀ y : SI,
      wAbsK w (if (b && c) = true then y else .zero) = wAbsK w (if c = true then y else .zero) :=
    fun b c w hw y => by cases h : b <;> cases c <;> simp [hw, h, fj_wAbsK_zero_w]
  have hfs : sFullSumsK box.w box.a
      ⟨⟨Bool.casesOn box.a.a0 .zero r.e00, Bool.casesOn (box.a.a1 && box.a.a0) .zero r.e10,
        Bool.casesOn box.a.a1 .zero r.e11, Bool.casesOn (box.a.a2 && box.a.a0) .zero r.e20,
        Bool.casesOn (box.a.a2 && box.a.a1) .zero r.e21, Bool.casesOn box.a.a2 .zero r.e22⟩,
       none, none, none⟩ = sFullSumsK box.w box.a (j3E box.a r) := by
    cases h0' : box.a.a0 <;> cases h1' : box.a.a1 <;> cases h2' : box.a.a2 <;>
      simp only [j3E, sFullSumsK, h0', h1', h2', ha.1, ha.2.1, ha.2.2,
        hw0, hw1, hw2, hw3z, hw4z, hw5z,
        fj_wAbsK_zero_w, fj_natCeilShift56K_zero, fj_bool_casesOn_ite, fj_option_casesOn_match,
        Bool.false_eq_true, Bool.and_true, Bool.and_false, Bool.true_and, Bool.false_and,
          ↓reduceIte,
        Nat.add_eq, Nat.mul_eq, Nat.add_zero, Nat.zero_add, Nat.zero_mul, Nat.mul_zero]
  simp only [j3SlackOk, sSlackOk56K, j3ToSJet, SJet56.val, hfs]
  have heq : Nat.add (gradSum56K box.w ⟨Bool.casesOn box.a.a0 .zero r.g0, Bool.casesOn box.a.a1
    .zero r.g1, Bool.casesOn box.a.a2 .zero r.g2, .zero, .zero, .zero⟩)
      (sFullSumsK box.w box.a (j3E box.a r)).herr =
      natCeilShift56K (wAbsK box.w.w0 r.g0 + wAbsK box.w.w1 r.g1 + wAbsK box.w.w2 r.g2) +
      natCeilShift57K (box.w.w0 * natCeilShift56K (wAbsK box.w.w0 r.e00 + wAbsK box.w.w1 r.e10 +
        wAbsK box.w.w2 r.e20) +
        box.w.w1 * natCeilShift56K (wAbsK box.w.w0 r.e10 + wAbsK box.w.w1 r.e11 + wAbsK box.w.w2
          r.e21) +
        box.w.w2 * natCeilShift56K (wAbsK box.w.w0 r.e20 + wAbsK box.w.w1 r.e21 + wAbsK box.w.w2
          r.e22)) := hinfl
  simp only [heq, Nat.add_eq, Nat.mul_eq]

private abbrev j3QuadRes (x : SN) (vLo : Nat) : Bool :=
  SN.casesOn x
    (fun tot => Nat.ble (tot + 1) vLo)
    (fun tot => if Nat.beq tot Nat.zero = true then Nat.ble (Nat.succ Nat.zero) vLo else true)

private theorem j3_quadRes_congr {x y : SN} {vLo : Nat} (h : fjSnZ x = fjSnZ y) :
    j3QuadRes x vLo = j3QuadRes y vLo := by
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

theorem j3CheckQuadCert_eq (box : SBox56) (ha : box.a.a3 = false ∧ box.a.a4 = false ∧ box.a.a5 =
  false) (r : J3) :
    j3CheckQuadCert box r = sCheckQuadCert56 box (j3ToSJet box.a r) := by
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
  have hmul0l : ∀ x, Nat.mul 0 x = 0 := Nat.zero_mul
  cases hv : r.v with
  | zero => simp [j3CheckQuadCert, sCheckQuadCert56, j3ToSJet, SJet56.val, hv]
  | neg _ _ => simp [j3CheckQuadCert, sCheckQuadCert56, j3ToSJet, SJet56.val, hv]
  | mix _ _ => simp [j3CheckQuadCert, sCheckQuadCert56, j3ToSJet, SJet56.val, hv]
  | pos lo hi =>
    dsimp only [j3CheckQuadCert, sCheckQuadCert56, j3ToSJet, SJet56.val]
    rw [hv, ha.1, ha.2.1, ha.2.2]
    simp only [hQ0, hQg, habs, fj_bool_casesOn_ite, fj_option_casesOn_match, fj_natCeilDiv_zero,
      Bool.false_eq_true, ↓reduceIte, hadd0r, hmul0l]
    have hlhs : ∀ (c0 c1 c2 : SN),
        j3QuadRes (snAdd (snAdd c0 c1) c2) lo =
        j3QuadRes (snAdd (snAdd (snAdd c0 c1) (snAdd c2 snZero)) (snAdd snZero snZero)) lo :=
      fun _ _ _ => j3_quadRes_congr (vLo := lo) (by simp only [fj_snZ_snAdd, fj_snZ_snZero,
        add_zero])
    exact hlhs _ _ _

private theorem j3_chol_eq_aux (vLo : Nat) (a0 a1 a2 : Bool) (w0 w1 w2 w3 w4 w5 : Nat)
    (lam0 lam1 lam2 lam3 lam4 lam5 : Nat)
    (a00 a11 a22 p10 p20 p21 g0 g1 g2 : SN) (rg0 rg1 rg2 d0 d1 d2 : Nat)
    (l10 l20 l21 y1 y2 : SN) (q10 q20 q21 : SN × SN) :
    sCholCheckCosts vLo a0 a1 a2 false false false w0 w1 w2 w3 w4 w5
      lam0 lam1 lam2 lam3 lam4 lam5
      a00 a11 a22 snZero snZero snZero
      p10 p20 p21 snZero snZero snZero snZero snZero snZero snZero snZero snZero snZero snZero
        snZero
      g0 g1 g2 snZero snZero snZero rg0 rg1 rg2 0 0 0
      d0 d1 d2 1 1 1
      l10 l20 l21 snZero snZero snZero snZero snZero snZero snZero snZero snZero snZero snZero
        snZero
      y1 y2 snZero snZero snZero
      q10.1 q10.2 q20.1 q20.2 q21.1 q21.2
      snZero snZero snZero snZero snZero snZero snZero snZero snZero snZero snZero snZero snZero
        snZero snZero snZero snZero snZero snZero snZero snZero snZero snZero snZero =
    (let lin0 := Bool.casesOn a0 0 (snNatCeilShift56 (Nat.mul rg0 w0))
     let lin1 := Bool.casesOn a1 0 (snNatCeilShift56 (Nat.mul (Nat.add (snBracketRes g1 (snAdd q10.1
       y1) (snAdd q10.2 y1)) rg1) w1))
     let lin2 := Bool.casesOn a2 0 (snNatCeilShift56 (Nat.mul (Nat.add (snBracketRes g2 (snAdd
       (snAdd q20.1 q21.1) y2) (snAdd (snAdd q20.2 q21.2) y2)) rg2) w2))
     let totLin := Nat.add (Nat.add lin0 lin1) lin2
     let q0 := Bool.casesOn a0 0 (let ay := snAbs g0; snNatCeilDiv (Nat.mul ay ay) (Nat.mul 2 d0))
     let q1 := Bool.casesOn a1 0 (let ay := snAbs y1; snNatCeilDiv (Nat.mul ay ay) (Nat.mul 2 d1))
     let q2 := Bool.casesOn a2 0 (let ay := snAbs y2; snNatCeilDiv (Nat.mul ay ay) (Nat.mul 2 d2))
     let totQ := Nat.add (Nat.add q0 q1) q2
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
        let sqC (l : SN) (d : Nat) := let a := snAbs l; snNatCeilShift56 (Nat.mul (Nat.mul a a) d)
        let sh0 := Bool.casesOn a0 0 (let mo := Nat.add (snNatCeilDiv (Nat.mul r10 w1) w0)
          (snNatCeilDiv (Nat.mul r20 w2) w0); snNatCeilShift113 (Nat.mul (Nat.mul (Nat.add lam0
          (snSubPos (.pos (Nat.add d0 mo)) a00)) w0) w0))
        let sh1 := Bool.casesOn a1 0 (let md := Nat.add (Bool.casesOn a0 0 (sqC l10 d0)) d1; let mo
          := Nat.add (snNatCeilDiv (Nat.mul r10 w0) w1) (snNatCeilDiv (Nat.mul r21 w2) w1);
          snNatCeilShift113 (Nat.mul (Nat.mul (Nat.add lam1 (snSubPos (.pos (Nat.add md mo)) a11))
          w1) w1))
        let sh2 := Bool.casesOn a2 0 (let md := Nat.add (Nat.add (Bool.casesOn a0 0 (sqC l20 d0))
          (Bool.casesOn a1 0 (sqC l21 d1))) d2; let mo := Nat.add (snNatCeilDiv (Nat.mul r20 w0) w2)
          (snNatCeilDiv (Nat.mul r21 w1) w2); snNatCeilShift113 (Nat.mul (Nat.mul (Nat.add lam2
          (snSubPos (.pos (Nat.add md mo)) a22)) w2) w2))
        let totSh := Nat.add (Nat.add sh0 sh1) sh2
        Nat.ble (Nat.add (Nat.add (Nat.add totLin totSh) totQ) (Nat.succ Nat.zero)) vLo)
       false) := by
  have hadd0r : ∀ x, Nat.add x 0 = x := Nat.add_zero
  have hadd0l : ∀ x, Nat.add 0 x = x := Nat.zero_add
  have hmul0l : ∀ x, Nat.mul 0 x = 0 := Nat.zero_mul
  have hbr0 : ∀ (b : Bool), Bool.casesOn b 0 0 = 0 := fun b => by cases b <;> rfl
  have hbr0' : ∀ (b : Bool), Bool.casesOn b Nat.zero Nat.zero = Nat.zero := fun b => by cases b <;>
    rfl
  dsimp only [sCholCheckCosts]
  simp only [hbr0, hbr0', hadd0r, hadd0l, hmul0l, fj_natCeilDiv_zero, Nat.add_zero, Nat.zero_add,
    Nat.zero_mul, Nat.mul_zero]

theorem j3CheckDualChol_eq (box : SBox56) (ha : box.a.a3 = false ∧ box.a.a4 = false ∧ box.a.a5 =
  false)
    (r : J3) (lam : Fin 6 → Nat) :
    j3CheckDualChol box r lam = sCheckDualChol56 box (j3ToSJet box.a r) lam := by
  have hbr0 : ∀ (b : Bool), Bool.casesOn b 0 0 = 0 := fun b => by cases b <;> rfl
  have hbr0' : ∀ (b : Bool), Bool.casesOn b Nat.zero Nat.zero = Nat.zero := fun b => by cases b <;>
    rfl
  have hbrz : ∀ (b : Bool) (x : SI), Bool.casesOn b SI.zero (Bool.casesOn b x SI.zero) = SI.zero :=
    fun b _ => by cases b <;> rfl
  have hbrp : ∀ (b : Bool) (x : SI), Bool.casesOn b (snZero, Nat.zero) (siMidRad (Bool.casesOn b x
    SI.zero)) = (snZero, Nat.zero) := fun b _ => by cases b <;> rfl
  have hadd0r : ∀ x, Nat.add x 0 = x := Nat.add_zero
  have hmul0l : ∀ x, Nat.mul 0 x = 0 := Nat.zero_mul
  have hite_same : ∀ (b : Bool) {α : Type} (x : α), (if b = true then x else x) = x := fun b _ _ =>
    by cases b <;> rfl
  have hpair_congr : ∀ (b1 b2 : Bool) (x : SI),
      (if b1 = true then if b2 = true then siMidRad (if (b1 && b2) = true then x else SI.zero) else
        (snZero, 0) else (snZero, 0)) =
      if b1 = true then if b2 = true then siMidRad x else (snZero, 0) else (snZero, 0) := fun b1 b2
        _ => by cases b1 <;> cases b2 <;> rfl
  have hgr_congr : ∀ (b : Bool) (x : SI),
      (if b = true then siMidRad (if b = true then x else SI.zero) else (snZero, 0)) =
      if b = true then siMidRad x else (snZero, 0) := fun b _ => by cases b <;> rfl
  have hlo_congr : ∀ (b : Bool) (x : SI),
      (if b = true then siLoSN (if b = true then x else SI.zero) else snZero) =
      if b = true then siLoSN x else snZero := fun b _ => by cases b <;> rfl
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
  cases hv : r.v with
  | zero => simp [j3CheckDualChol, sCheckDualChol56, j3ToSJet, SJet56.val, hv]
  | neg _ _ => simp [j3CheckDualChol, sCheckDualChol56, j3ToSJet, SJet56.val, hv]
  | mix _ _ => simp [j3CheckDualChol, sCheckDualChol56, j3ToSJet, SJet56.val, hv]
  | pos lo hi =>
    dsimp only [j3CheckDualChol, sCheckDualChol56, j3ToSJet, SJet56.val]
    rw [hv, ha.1, ha.2.1, ha.2.2]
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
    simp only [hbr0, hbr0', hbrz, hbrp, hite_same, hpair_congr, hgr_congr, hlo_congr,
      hlo_id, hlo_pos, hmid_eq, hrad_eq, hrad_p, fj_bool_casesOn_ite, fj_option_casesOn_match,
      fj_natCeilDiv_zero, Bool.false_eq_true, ↓reduceIte, hadd0r, hmul0l,
      Nat.add_zero, Nat.zero_add, Nat.zero_mul, Nat.mul_zero]
    simp only [← fj_option_casesOn_match]
    apply stepIte; · intro h0; simp only [h0, ↓reduceIte, hrad_p, hadd0r, hmul0l,
      fj_natCeilDiv_zero, Nat.add_zero, Nat.zero_add, Nat.zero_mul, Nat.mul_zero]
    intro d0
    apply stepIte; · intro h1; simp only [h1, ↓reduceIte, hrad_p, hadd0r, hmul0l,
      fj_natCeilDiv_zero, Nat.add_zero, Nat.zero_add, Nat.zero_mul, Nat.mul_zero]
    intro d1
    apply stepIte; · intro h2; simp only [h2, ↓reduceIte, hrad_p, hadd0r, hmul0l,
      fj_natCeilDiv_zero, Nat.add_zero, Nat.zero_add, Nat.zero_mul, Nat.mul_zero]
    intro d2
    simp only [← fj_bool_casesOn_ite]
    exact (j3_chol_eq_aux lo box.a.a0 box.a.a1 box.a.a2 box.w.w0 box.w.w1 box.w.w2 box.w.w3 box.w.w4
      box.w.w5
      _ _ _ ((lam 3).mul 70368744177664) ((lam 4).mul 70368744177664) ((lam 5).mul 70368744177664)
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).symm

theorem j3CheckMonoDir_eq (box : SBox56) (ha : box.a.a3 = false ∧ box.a.a4 = false ∧ box.a.a5 =
  false)
    (haw : ∀ i : Fin 6, box.a.get i = false → box.w.get i = 0) (r : J3) (dim : Fin 6) (toHi : Bool)
      :
    j3CheckMonoDir box r dim toHi = sCheckMonoDir56 box (j3ToSJet box.a r) dim toHi := by
  obtain ⟨_, _, h0, h1, h2, _⟩ := j3_sVBPB_toSJet box ha haw r
  have hp0 : box.a.a0 = true → (sPB56 box (j3ToSJet box.a r)).p0 = (j3PB box.w r).1 := fun h => (h0
    h).2
  have hp1 : box.a.a1 = true → (sPB56 box (j3ToSJet box.a r)).p1 = (j3PB box.w r).2.1 := fun h =>
    (h1 h).2
  have hp2 : box.a.a2 = true → (sPB56 box (j3ToSJet box.a r)).p2 = (j3PB box.w r).2.2 := fun h =>
    (h2 h).2
  unfold j3CheckMonoDir sCheckMonoDir56
  fin_cases dim
  · cases h : box.a.a0 <;> simp only [h, hp0, Nat.ble, Nat.beq, forall_true_left,
    fj_bool_casesOn_ite, Bool.false_eq_true, ↓reduceIte]
  · cases h : box.a.a1 <;> simp only [h, hp1, Nat.ble, Nat.beq, forall_true_left,
    fj_bool_casesOn_ite, Bool.false_eq_true, ↓reduceIte]
  · cases h : box.a.a2 <;> simp only [h, hp2, Nat.ble, Nat.beq, forall_true_left,
    fj_bool_casesOn_ite, Bool.false_eq_true, ↓reduceIte]
  · simp [Nat.ble, Nat.beq, ha.1]
  · simp [Nat.ble, Nat.beq, ha.2.1]
  · simp [Nat.ble, Nat.beq, ha.2.2]

theorem j3CheckConcave_eq (box : SBox56) (ha : box.a.a3 = false ∧ box.a.a4 = false ∧ box.a.a5 =
  false)
    (r : J3) (dim : Fin 6) :
    j3CheckConcave box r dim = sCheckConcave56K box (j3ToSJet box.a r) dim := by
  unfold j3CheckConcave sCheckConcave56K
  fin_cases dim <;> cases h0 : box.a.a0 <;> cases h1 : box.a.a1 <;> cases h2 : box.a.a2 <;>
    simp [j3ToSJet, Nat.ble, Nat.beq, ha.1, ha.2.1, ha.2.2, h0, h1, h2]

/-! ## `checkPhTree3` Reduction to `checkPhTreeDirect` -/

theorem checkPhTree3_eq_direct
    (evs : List (SBox56 → Nat → List QR → Option J3))
    (symPairs : List (Fin 6 × Fin 6)) (cur : CBox6) (tree : LpTreeL2Plus)
    (hv : boxValidB cur.lo cur.hi = true)
    (ha : (mkSBox56 cur).a.a3 = false ∧ (mkSBox56 cur).a.a4 = false ∧ (mkSBox56 cur).a.a5 = false) :
    checkPhTree3 evs symPairs cur tree =
      checkPhTreeDirect (evs.map fun ev box t s => (ev box t s).map (j3ToSJet box.a)) symPairs cur
        tree := by
  induction tree generalizing symPairs cur with
  | k2t tags sqrts =>
    simp only [checkPhTree3, checkPhTreeDirect, checkPhLeaf3, checkPhLeafDirect, hv,
      fj_bool_casesOn_ite, ↓reduceIte, List.getElem?_map]
    cases evs[0]? with
    | none => rfl
    | some ev =>
      simp only [Option.map_some]
      cases ev (mkSBox56 cur) tags sqrts with
      | none => rfl
      | some r => simp only [Option.map_some]; exact j3SlackOk_eq _ ha (fj_w_zero_of_a_false cur) r
  | quad tags sqrts =>
    simp only [checkPhTree3, checkPhTreeDirect, checkPhLeaf3, checkPhLeafDirect, hv,
      fj_bool_casesOn_ite, ↓reduceIte, List.getElem?_map]
    cases evs[0]? with
    | none => rfl
    | some ev =>
      simp only [Option.map_some]
      cases ev (mkSBox56 cur) tags sqrts with
      | none => rfl
      | some r => simp only [Option.map_some]; exact j3CheckQuadCert_eq _ ha r
  | dualChol tags sqrts lam =>
    simp only [checkPhTree3, checkPhTreeDirect, checkPhLeaf3, checkPhLeafDirect, hv,
      fj_bool_casesOn_ite, ↓reduceIte, List.getElem?_map]
    cases evs[0]? with
    | none => rfl
    | some ev =>
      simp only [Option.map_some]
      cases ev (mkSBox56 cur) tags sqrts with
      | none => rfl
      | some r => simp only [Option.map_some]; exact j3CheckDualChol_eq _ ha r lam
  | disj idx leaf _ =>
    cases leaf with
    | k2t tags sqrts =>
      simp only [checkPhTree3, checkPhTreeDirect, checkPhLeaf3, checkPhLeafDirect, hv,
        fj_bool_casesOn_ite, ↓reduceIte, List.getElem?_map]
      cases evs[idx]? with
      | none => rfl
      | some ev =>
        simp only [Option.map_some]
        cases ev (mkSBox56 cur) tags sqrts with
        | none => rfl
        | some r => simp only [Option.map_some]; exact j3SlackOk_eq _ ha (fj_w_zero_of_a_false cur)
          r
    | quad tags sqrts =>
      simp only [checkPhTree3, checkPhTreeDirect, checkPhLeaf3, checkPhLeafDirect, hv,
        fj_bool_casesOn_ite, ↓reduceIte, List.getElem?_map]
      cases evs[idx]? with
      | none => rfl
      | some ev =>
        simp only [Option.map_some]
        cases ev (mkSBox56 cur) tags sqrts with
        | none => rfl
        | some r => simp only [Option.map_some]; exact j3CheckQuadCert_eq _ ha r
    | dualChol tags sqrts lam =>
      simp only [checkPhTree3, checkPhTreeDirect, checkPhLeaf3, checkPhLeafDirect, hv,
        fj_bool_casesOn_ite, ↓reduceIte, List.getElem?_map]
      cases evs[idx]? with
      | none => rfl
      | some ev =>
        simp only [Option.map_some]
        cases ev (mkSBox56 cur) tags sqrts with
        | none => rfl
        | some r => simp only [Option.map_some]; exact j3CheckDualChol_eq _ ha r lam
    | _ => simp [checkPhTree3, checkPhTreeDirect, checkPhLeaf3, checkPhLeafDirect]
  | bisect dim cut l r ihl ihr =>
    simp only [checkPhTree3, checkPhTreeDirect]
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
        ihl symPairs _ hvl ⟨fj_boxSplitLeft_a_false cur dim cut 3 ha.1 ⟨hc1, hc2⟩ hv,
          fj_boxSplitLeft_a_false cur dim cut 4 ha.2.1 ⟨hc1, hc2⟩ hv,
          fj_boxSplitLeft_a_false cur dim cut 5 ha.2.2 ⟨hc1, hc2⟩ hv⟩,
        ihr symPairs _ hvr ⟨fj_boxSplitRight_a_false cur dim cut 3 ha.1 ⟨hc1, hc2⟩ hv,
          fj_boxSplitRight_a_false cur dim cut 4 ha.2.1 ⟨hc1, hc2⟩ hv,
          fj_boxSplitRight_a_false cur dim cut 5 ha.2.2 ⟨hc1, hc2⟩ hv⟩]
    · have hcf : ((cur.lo dim).le cut && cut.le (cur.hi dim)) = false := Bool.eq_false_iff.mpr hc
      simp only [hcf, Bool.false_and]
  | monoPin dim toHi tags sqrts child ih =>
    cases evs with
    | nil => simp [checkPhTree3, checkPhTreeDirect]
    | cons ev rest =>
      cases rest with
      | cons _ _ => simp [checkPhTree3, checkPhTreeDirect]
      | nil =>
        have hstep : (Bool.casesOn (boxValidB cur.lo cur.hi) false
            (let box := mkSBox56 cur; match ev box tags sqrts with | some root => j3CheckMonoDir box
              root dim toHi | none => false)) =
            checkPhMonoStepDirect (fun box t s => (ev box t s).map (j3ToSJet box.a)) cur dim toHi
              tags sqrts := by
          simp only [checkPhMonoStepDirect, hv, fj_bool_casesOn_ite, ↓reduceIte]
          cases ev (mkSBox56 cur) tags sqrts with | none => rfl | some r => exact j3CheckMonoDir_eq
            _ ha (fj_w_zero_of_a_false cur) r dim toHi
        have hv' : boxValidB (boxPinFace cur dim toHi).lo (boxPinFace cur dim toHi).hi = true := by
          simp only [OxCompact.boxValidB, List.all_eq_true] at hv ⊢
          intro i hi; by_cases h : i = dim
          · subst h; cases toHi <;> simp only [boxPinFace, ↓reduceIte] <;> exact (OxCompact.qrVal_le
            _ _).mpr le_rfl
          · simpa [boxPinFace, h] using hv i hi
        simp only [checkPhTree3, checkPhTreeDirect, checkPhMonoStepDirect, List.map_cons,
          List.map_nil, hv, fj_bool_casesOn_ite, ↓reduceIte]
        cases hev : ev (mkSBox56 cur) tags sqrts with
        | none => simp only [Option.map_none, Bool.false_eq_true, ↓reduceIte]
        | some root =>
          simp only [Option.map_some]
          have hm := j3CheckMonoDir_eq (mkSBox56 cur) ha (fj_w_zero_of_a_false cur) root dim toHi
          simp only [hm]
          by_cases hst : sCheckMonoDir56 (mkSBox56 cur) (j3ToSJet (mkSBox56 cur).a root) dim toHi =
            true
          · simp only [hst, ↓reduceIte]
            exact ih _ _ hv' ⟨fj_boxPinFace_a_false cur dim toHi 3 ha.1 hv,
              fj_boxPinFace_a_false cur dim toHi 4 ha.2.1 hv, fj_boxPinFace_a_false cur dim toHi 5
                ha.2.2 hv⟩
          · simp only [Bool.eq_false_iff.mpr hst, Bool.false_eq_true, ↓reduceIte]
  | concaveSplit dim tags sqrts loChild hiChild ihLo ihHi =>
    cases evs with
    | nil => simp [checkPhTree3, checkPhTreeDirect]
    | cons ev rest =>
      cases rest with
      | cons _ _ => simp [checkPhTree3, checkPhTreeDirect]
      | nil =>
        have hstep : (Bool.casesOn (boxValidB cur.lo cur.hi) false
            (let box := mkSBox56 cur; match ev box tags sqrts with | some root => j3CheckConcave box
              root dim | none => false)) =
            checkPhConcaveStepDirect (fun box t s => (ev box t s).map (j3ToSJet box.a)) cur dim tags
              sqrts := by
          simp only [checkPhConcaveStepDirect, hv, fj_bool_casesOn_ite, ↓reduceIte]
          cases ev (mkSBox56 cur) tags sqrts with | none => rfl | some r => exact j3CheckConcave_eq
            _ ha r dim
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
        simp only [checkPhTree3, checkPhTreeDirect, checkPhConcaveStepDirect, List.map_cons,
          List.map_nil, hv, fj_bool_casesOn_ite, ↓reduceIte]
        cases hev : ev (mkSBox56 cur) tags sqrts with
        | none => simp only [Option.map_none, Bool.false_eq_true, ↓reduceIte]
        | some root =>
          simp only [Option.map_some]
          have hm := j3CheckConcave_eq (mkSBox56 cur) ha root dim
          simp only [hm]
          by_cases hst : sCheckConcave56K (mkSBox56 cur) (j3ToSJet (mkSBox56 cur).a root) dim = true
          · simp only [hst, ↓reduceIte]
            simp only [List.map_cons, List.map_nil] at ihLo ihHi
            rw [ihLo _ _ hvLo ⟨fj_boxPinFace_a_false cur dim false 3 ha.1 hv, fj_boxPinFace_a_false
              cur dim false 4 ha.2.1 hv, fj_boxPinFace_a_false cur dim false 5 ha.2.2 hv⟩,
                ihHi _ _ hvHi ⟨fj_boxPinFace_a_false cur dim true 3 ha.1 hv, fj_boxPinFace_a_false
                  cur dim true 4 ha.2.1 hv, fj_boxPinFace_a_false cur dim true 5 ha.2.2 hv⟩]
          · simp only [Bool.eq_false_iff.mpr hst, Bool.false_eq_true, ↓reduceIte]
  | symPrune _ _ => rfl
  | guardPrune => rfl

/-! ## `j3` Tree Soundness Wrappers -/

theorem checkPhTree3_single_sound {root : CBox6}
    {ev : SBox56 → Nat → List OxI.QR → Option J3} {F : (Fin 6 → ℝ) → ℝ}
    (ha : (mkSBox56 root).a.a3 = false ∧ (mkSBox56 root).a.a4 = false ∧ (mkSBox56 root).a.a5 =
      false)
    (hsp : PhDirectSpec root (fun box t s => (ev box t s).map (j3ToSJet box.a)) F)
    (symPairs : List (Fin 6 × Fin 6)) (tree : LpTreeL2Plus)
    (hchk : checkPhTree3 [ev] symPairs root tree = true) :
    ∀ x, (tBox root).mem x → (∀ p ∈ symPairs, x p.1 ≤ x p.2) → 0 < F x := by
  intro x hx hsym
  obtain ⟨G, hG, hpos⟩ := fj_checkPhTree_sound_of_eq (evs := [ev]) (Fs := [F]) rfl
    (fun idx e he => by cases idx with | zero => simp at he; subst he; exact ⟨F, rfl, hsp⟩ | succ _
      => simp at he)
    symPairs tree hchk (checkPhTree3_eq_direct [ev] symPairs root tree (fj_boxValidB_of_mem hx) ha)
      x hx hsym
  simp only [List.mem_singleton] at hG; subst hG; exact hpos

theorem disj2_j3_sound {root : CBox6}
    {ev0 ev1 : SBox56 → Nat → List OxI.QR → Option J3} {F0 F1 : (Fin 6 → ℝ) → ℝ}
    (ha : (mkSBox56 root).a.a3 = false ∧ (mkSBox56 root).a.a4 = false ∧ (mkSBox56 root).a.a5 =
      false)
    (h0 : PhDirectSpec root (fun box t s => (ev0 box t s).map (j3ToSJet box.a)) F0)
    (h1 : PhDirectSpec root (fun box t s => (ev1 box t s).map (j3ToSJet box.a)) F1)
    (symPairs : List (Fin 6 × Fin 6)) (tree : LpTreeL2Plus)
    (hchk : checkPhTree3 [ev0, ev1] symPairs root tree = true) :
    ∀ x, (tBox root).mem x → (∀ p ∈ symPairs, x p.1 ≤ x p.2) → 0 < F0 x ∨ 0 < F1 x := by
  intro x hx hsym
  obtain ⟨G, hG, hpos⟩ := fj_checkPhTree_sound_of_eq (evs := [ev0, ev1]) (Fs := [F0, F1]) rfl
    (fun idx e he => by
      match idx with
      | 0 => simp at he; subst he; exact ⟨F0, rfl, h0⟩
      | 1 => simp at he; subst he; exact ⟨F1, rfl, h1⟩
      | _ + 2 => simp at he)
    symPairs tree hchk (checkPhTree3_eq_direct [ev0, ev1] symPairs root tree (fj_boxValidB_of_mem
      hx) ha) x hx hsym
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hG
  rcases hG with rfl | rfl <;> [exact Or.inl hpos; exact Or.inr hpos]

theorem disj3_j3_sound {root : CBox6}
    {ev0 ev1 ev2 : SBox56 → Nat → List OxI.QR → Option J3} {F0 F1 F2 : (Fin 6 → ℝ) → ℝ}
    (ha : (mkSBox56 root).a.a3 = false ∧ (mkSBox56 root).a.a4 = false ∧ (mkSBox56 root).a.a5 =
      false)
    (h0 : PhDirectSpec root (fun box t s => (ev0 box t s).map (j3ToSJet box.a)) F0)
    (h1 : PhDirectSpec root (fun box t s => (ev1 box t s).map (j3ToSJet box.a)) F1)
    (h2 : PhDirectSpec root (fun box t s => (ev2 box t s).map (j3ToSJet box.a)) F2)
    (symPairs : List (Fin 6 × Fin 6)) (tree : LpTreeL2Plus)
    (hchk : checkPhTree3 [ev0, ev1, ev2] symPairs root tree = true) :
    ∀ x, (tBox root).mem x → (∀ p ∈ symPairs, x p.1 ≤ x p.2) → 0 < F0 x ∨ 0 < F1 x ∨ 0 < F2 x := by
  intro x hx hsym
  obtain ⟨G, hG, hpos⟩ := fj_checkPhTree_sound_of_eq (evs := [ev0, ev1, ev2]) (Fs := [F0, F1, F2])
    rfl
    (fun idx e he => by
      match idx with
      | 0 => simp at he; subst he; exact ⟨F0, rfl, h0⟩
      | 1 => simp at he; subst he; exact ⟨F1, rfl, h1⟩
      | 2 => simp at he; subst he; exact ⟨F2, rfl, h2⟩
      | _ + 3 => simp at he)
    symPairs tree hchk (checkPhTree3_eq_direct [ev0, ev1, ev2] symPairs root tree
      (fj_boxValidB_of_mem hx) ha) x hx hsym
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hG
  rcases hG with rfl | rfl | rfl
  · exact Or.inl hpos
  · exact Or.inr (Or.inl hpos)
  · exact Or.inr (Or.inr hpos)

/-! ## `j3` Analytic Building Blocks & Public Evaluator Specs -/

private theorem j3_sub_a_false {root cur : CBox6} (hv : boxValidB cur.lo cur.hi = true)
    (hsub : ∀ x, (tBox cur).mem x → (tBox root).mem x)
    (ha : (mkSBox56 root).a.a3 = false ∧ (mkSBox56 root).a.a4 = false ∧ (mkSBox56 root).a.a5 =
      false) :
    (mkSBox56 cur).a.a3 = false ∧ (mkSBox56 cur).a.a4 = false ∧ (mkSBox56 cur).a.a5 = false :=
  ⟨fj_a_false_of_sub 3 hv hsub ha.1, fj_a_false_of_sub 4 hv hsub ha.2.1, fj_a_false_of_sub 5 hv hsub
    ha.2.2⟩

private theorem j3_lin3_encl {b : CBox6}
    (c0 g0 g1 g2 : ℝ) {vS g0S g1S g2S : SI}
    (hv : V2Sound.siMem vS (c0 + g0 * V2Sound.boxMidV2 b 0 + g1 * V2Sound.boxMidV2 b 1 + g2 *
      V2Sound.boxMidV2 b 2))
    (hg0 : V2Sound.siMem g0S g0) (hg1 : V2Sound.siMem g1S g1) (hg2 : V2Sound.siMem g2S g2) :
    V2Sound.SActiveEncl (mkSBox56 b) b (fun x => c0 + g0 * x 0 + g1 * x 1 + g2 * x 2)
      (.lin vS ⟨g0S, g1S, g2S, .zero, .zero, .zero⟩) := by
  let f : (Fin 6 → ℝ) → ℝ := fun x => c0 + g0 * x 0 + g1 * x 1 + g2 * x 2
  have hfd : ∀ x : Fin 6 → ℝ, HasFDerivAt f
      (g0 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 => ℝ) 0 +
       g1 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 => ℝ) 1 +
       g2 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 => ℝ) 2) x := fun x => by
    have p := fun k : Fin 6 => (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 => ℝ)
      k).hasFDerivAt (x := x)
    exact ((((hasFDerivAt_const c0 x).add ((p 0).const_mul g0)).add ((p 1).const_mul g1)).add ((p
      2).const_mul g2)).congr_fderiv (by simp)
  have hp1 : ∀ (i : Fin 6) (x : Fin 6 → ℝ),
      OxCompact.Partial2.partial1 i f x = match i.val with | 0 => g0 | 1 => g1 | 2 => g2 | _ => 0 :=
        fun i x => by
    unfold OxCompact.Partial2.partial1; rw [(hfd x).fderiv]
    fin_cases i <;> simp [OxCompact.Partial2.coord, Pi.single_apply]
  have hp2 : ∀ (j i : Fin 6) (x : Fin 6 → ℝ), OxCompact.Partial2.partial2 j i f x = 0 := fun j i x
    => by
    unfold OxCompact.Partial2.partial2
    rw [show (fun y => OxCompact.Partial2.partial1 i f y) = fun _ => _ from funext (hp1 i)]; simp
  refine {
    diff2 := fun x _ => by
      have p := fun k : Fin 6 => (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 => ℝ)
        k).contDiff.contDiffAt (x := x) (n := (2 : ℕ∞))
      exact (((contDiffAt_const.add (contDiffAt_const.mul (p 0))).add (contDiffAt_const.mul (p
        1))).add (contDiffAt_const.mul (p 2)))
    v_mem := hv
    g_mem := fun i _ => by
      rw [hp1 i]; fin_cases i <;> simp only [SJet56.getG, SVec6.get]
      · exact hg0
      · exact hg1
      · exact hg2
      · exact V2Sound.siMem_zero
      · exact V2Sound.siMem_zero
      · exact V2Sound.siMem_zero
    e_mem := fun i j _ _ ξ _ => by rw [hp2 j i ξ]; simp [SJet56.getE, V2Sound.siMem]
    const_ok := fun _ h => by cases h
    lin_ok := fun _ _ _ i _ x _ => by rw [hp1 i x, hp1 i (V2Sound.boxMidV2 b)]
    hess_rows := fun _ _ _ h => by cases h }

private theorem j3_sqrLin_encl {b : CBox6} (hb : V2Sound.SBoxOk (mkSBox56 b) b)
    (ha : (mkSBox56 b).a.a3 = false ∧ (mkSBox56 b).a.a4 = false ∧ (mkSBox56 b).a.a5 = false)
    (c0 g0 g1 g2 : ℝ) {vS g0S g1S g2S : SI}
    (hv : V2Sound.siMem vS (c0 + g0 * V2Sound.boxMidV2 b 0 + g1 * V2Sound.boxMidV2 b 1 + g2 *
      V2Sound.boxMidV2 b 2))
    (hg0 : V2Sound.siMem g0S g0) (hg1 : V2Sound.siMem g1S g1) (hg2 : V2Sound.siMem g2S g2) :
    V2Sound.SActiveEncl (mkSBox56 b) b (fun x => (c0 + g0 * x 0 + g1 * x 1 + g2 * x 2) * (c0 + g0 *
      x 0 + g1 * x 1 + g2 * x 2))
      (j3ToSJet (mkSBox56 b).a (j3SqrLin vS g0S g1S g2S)) := by
  have hlin := j3_lin3_encl c0 g0 g1 g2 hv hg0 hg1 hg2
  have hsq := V2Sound.sActiveEncl_sqr hb hlin
  have heq : SJetEqOn (mkSBox56 b).a (j3ToSJet (mkSBox56 b).a (j3SqrLin vS g0S g1S g2S))
      (sSqrJet56K (mkSBox56 b) (.lin vS ⟨g0S, g1S, g2S, .zero, .zero, .zero⟩)) := by
    refine ⟨rfl, ?_, ?_⟩
    · intro i hi; fin_cases i <;> simp_all [j3ToSJet, j3SqrLin, sSqrJet56K, SJet56.getG, SVec6.get,
      SBoxA.get, siDblK_eq, siMul56K_eq]
    · intro i j hi hj; fin_cases i <;> fin_cases j <;>
        simp_all [j3ToSJet, j3SqrLin, sSqrJet56K, sSqrLinHK, SJet56.getE, SHess6.get, SBoxA.get,
          SVec6.get, siDblK_eq, siMul56K_eq]
  exact sActiveEncl_of_eqOn (j3ToSJet_isFull _ _) (j3ToSJet_hess_rows _ ha _) heq (by rwa
    [sSqrJet56K_eq])

private theorem j3_sqrCoord_encl {b : CBox6} (hb : V2Sound.SBoxOk (mkSBox56 b) b)
    (ha : (mkSBox56 b).a.a3 = false ∧ (mkSBox56 b).a.a4 = false ∧ (mkSBox56 b).a.a5 = false)
    (k : Fin 6) (hk : k.val < 3) (j : J3)
    (hv : j.v = siMul56K ((mkSBox56 b).c.get k) ((mkSBox56 b).c.get k))
    (hg : ∀ i : Fin 6, (mkSBox56 b).a.get i = true →
      (j3ToSJet (mkSBox56 b).a j).getG i = if i = k then siDblK ((mkSBox56 b).c.get k) else .zero)
    (he : ∀ i l : Fin 6, (mkSBox56 b).a.get i = true → (mkSBox56 b).a.get l = true →
      (j3ToSJet (mkSBox56 b).a j).getE i l = if i = k ∧ l = k then phSiTwo else .zero) :
    V2Sound.SActiveEncl (mkSBox56 b) b (fun x => x k * x k) (j3ToSJet (mkSBox56 b).a j) := by
  let p : (Fin 6 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 => ℝ) k
  have hfd : ∀ x : Fin 6 → ℝ, HasFDerivAt (fun y : Fin 6 → ℝ => y k * y k) ((2 * x k) • p) x := fun
    x =>
    (p.hasFDerivAt.mul p.hasFDerivAt).congr_fderiv (by ext v; simp [p]; ring)
  have hp1 : ∀ (i : Fin 6) (x : Fin 6 → ℝ),
      OxCompact.Partial2.partial1 i (fun y => y k * y k) x = if i = k then 2 * x k else 0 := fun i x
        => by
    unfold OxCompact.Partial2.partial1; rw [(hfd x).fderiv]
    simp [p, OxCompact.Partial2.coord, Pi.single_apply, eq_comm]
  have hp2 : ∀ (l i : Fin 6) (ξ : Fin 6 → ℝ),
      OxCompact.Partial2.partial2 l i (fun y => y k * y k) ξ = if i = k ∧ l = k then 2 else 0 := fun
        l i ξ => by
    unfold OxCompact.Partial2.partial2
    rw [show (fun y => OxCompact.Partial2.partial1 i (fun z => z k * z k) y) = fun y => if i = k
      then 2 * y k else 0 from funext (hp1 i)]
    by_cases hik : i = k
    · simp only [hik, true_and, ↓reduceIte]
      rw [show fderiv ℝ (fun y : Fin 6 → ℝ => 2 * y k) ξ = (2 : ℝ) • p from ((p.hasFDerivAt (x :=
        ξ)).const_mul 2).fderiv]
      simp [p, OxCompact.Partial2.coord, Pi.single_apply, eq_comm]
    · simp [hik]
  have _ := hk
  refine {
    diff2 := fun x _ => (p.contDiff.contDiffAt (x := x) (n := (2 : ℕ∞))).mul (p.contDiff.contDiffAt
      (x := x) (n := (2 : ℕ∞)))
    v_mem := by dsimp [j3ToSJet]; rw [hv, siMul56K_eq]; exact V2Sound.siMem_mul56 (hb.c_mem k)
      (hb.c_mem k)
    g_mem := fun i hi => by
      rw [hg i hi, hp1 i]
      by_cases hik : i = k
      · simp only [hik, ↓reduceIte, siDblK_eq, two_mul]
        have hdbl : siDbl ((mkSBox56 b).c.get k) = siAdd ((mkSBox56 b).c.get k) ((mkSBox56 b).c.get
          k) := by
          cases (mkSBox56 b).c.get k <;> rfl
        rw [hdbl]; exact V2Sound.siMem_add (hb.c_mem k) (hb.c_mem k)
      · simp only [hik, ↓reduceIte]; exact V2Sound.siMem_zero
    e_mem := fun i l hi hl ξ _ => by
      rw [he i l hi hl, hp2 l i ξ]
      by_cases h : i = k ∧ l = k
      · simp only [h, ↓reduceIte]; exact fj_siMem_two
      · simp only [h, ↓reduceIte]; exact V2Sound.siMem_zero
    const_ok := fun _ h => by cases h
    lin_ok := fun _ _ h => by cases h
    hess_rows := j3ToSJet_hess_rows _ ha _ }

private theorem j3_sqrY0_encl {b : CBox6} (hb : V2Sound.SBoxOk (mkSBox56 b) b)
    (ha : (mkSBox56 b).a.a3 = false ∧ (mkSBox56 b).a.a4 = false ∧ (mkSBox56 b).a.a5 = false) :
    V2Sound.SActiveEncl (mkSBox56 b) b (fun x => x 0 * x 0) (j3ToSJet (mkSBox56 b).a (j3SqrY0
      (mkSBox56 b).c.c0)) :=
  j3_sqrCoord_encl hb ha 0 (by omega) _ rfl
    (fun i hi => by fin_cases i <;> simp_all [j3ToSJet, j3SqrY0, SJet56.getG, SVec6.get, SBoxA.get];
      rfl)
    (fun i l hi hl => by fin_cases i <;> fin_cases l <;> simp_all [j3ToSJet, j3SqrY0, SJet56.getE,
      SHess6.get, SBoxA.get])

private theorem j3_sqrY1_encl {b : CBox6} (hb : V2Sound.SBoxOk (mkSBox56 b) b)
    (ha : (mkSBox56 b).a.a3 = false ∧ (mkSBox56 b).a.a4 = false ∧ (mkSBox56 b).a.a5 = false) :
    V2Sound.SActiveEncl (mkSBox56 b) b (fun x => x 1 * x 1) (j3ToSJet (mkSBox56 b).a (j3SqrY1
      (mkSBox56 b).c.c1)) :=
  j3_sqrCoord_encl hb ha 1 (by omega) _ rfl
    (fun i hi => by fin_cases i <;> simp_all [j3ToSJet, j3SqrY1, SJet56.getG, SVec6.get, SBoxA.get];
      rfl)
    (fun i l hi hl => by fin_cases i <;> fin_cases l <;> simp_all [j3ToSJet, j3SqrY1, SJet56.getE,
      SHess6.get, SBoxA.get])

private theorem j3_sqrY2_encl {b : CBox6} (hb : V2Sound.SBoxOk (mkSBox56 b) b)
    (ha : (mkSBox56 b).a.a3 = false ∧ (mkSBox56 b).a.a4 = false ∧ (mkSBox56 b).a.a5 = false) :
    V2Sound.SActiveEncl (mkSBox56 b) b (fun x => x 2 * x 2) (j3ToSJet (mkSBox56 b).a (j3SqrY2
      (mkSBox56 b).c.c2)) :=
  j3_sqrCoord_encl hb ha 2 (by omega) _ rfl
    (fun i hi => by fin_cases i <;> simp_all [j3ToSJet, j3SqrY2, SJet56.getG, SVec6.get, SBoxA.get];
      rfl)
    (fun i l hi hl => by fin_cases i <;> fin_cases l <;> simp_all [j3ToSJet, j3SqrY2, SJet56.getE,
      SHess6.get, SBoxA.get])

private theorem j3_delta_encl {b : CBox6} (hb : V2Sound.SBoxOk (mkSBox56 b) b)
    (ha : (mkSBox56 b).a.a3 = false ∧ (mkSBox56 b).a.a4 = false ∧ (mkSBox56 b).a.a5 = false)
    {fx0 fx1 fx2 fx3 fx4 fx5 : (Fin 6 → ℝ) → ℝ} {x0 x1 x2 x3 x4 x5 : J3}
    (hx0 : V2Sound.SActiveEncl (mkSBox56 b) b fx0 (j3ToSJet (mkSBox56 b).a x0))
    (hx1 : V2Sound.SActiveEncl (mkSBox56 b) b fx1 (j3ToSJet (mkSBox56 b).a x1))
    (hx2 : V2Sound.SActiveEncl (mkSBox56 b) b fx2 (j3ToSJet (mkSBox56 b).a x2))
    (hx3 : V2Sound.SActiveEncl (mkSBox56 b) b fx3 (j3ToSJet (mkSBox56 b).a x3))
    (hx4 : V2Sound.SActiveEncl (mkSBox56 b) b fx4 (j3ToSJet (mkSBox56 b).a x4))
    (hx5 : V2Sound.SActiveEncl (mkSBox56 b) b fx5 (j3ToSJet (mkSBox56 b).a x5)) :
    let box := mkSBox56 b
    let res := j3Delta box.w x0 x1 x2 x3 x4 x5
    ∃ fDel,
      V2Sound.SActiveEncl box b fDel (j3ToSJet box.a res.1) ∧
      V2Sound.SActiveEncl box b (fun x => fx1 x + fx2 x - fx3 x) (j3ToSJet box.a res.2.1) ∧
      V2Sound.SActiveEncl box b (fun x => fx0 x + fx2 x - fx4 x) (j3ToSJet box.a res.2.2.1) ∧
      V2Sound.SActiveEncl box b (fun x => fx0 x + fx1 x - fx5 x) (j3ToSJet box.a res.2.2.2) ∧
      (∀ x, fDel x = deltaX (fx0 x) (fx1 x) (fx2 x) (fx3 x) (fx4 x) (fx5 x)) := by
  intro box res
  have haw := fj_w_zero_of_a_false b
  have mkAdd := fun {fa fb} {a c} hA hB => sActiveEncl_of_eqOn (j3ToSJet_isFull _ _)
    (j3ToSJet_hess_rows _ ha _) (j3_eqOn_add box.a ha a c) (by rw [sAddJet56K_eq]; exact
    V2Sound.sActiveEncl_add hb (fa := fa) (fb := fb) hA hB)
  have mkSub := fun {fa fb} {a c} hA hB => sActiveEncl_of_eqOn (j3ToSJet_isFull _ _)
    (j3ToSJet_hess_rows _ ha _) (j3_eqOn_sub box.a ha a c) (by rw [sSubJet56K_eq]; exact
    V2Sound.sActiveEncl_sub hb (fa := fa) (fb := fb) hA hB)
  have mkMul := fun {fa fb} {a c} hA hB => sActiveEncl_of_eqOn (j3ToSJet_isFull _ _)
    (j3ToSJet_hess_rows _ ha _) (j3_eqOn_mul box ha haw a c) (by rw [sMulJetS56K_eq]; exact
    V2Sound.sActiveEncl_mulS hb (fa := fa) (fb := fb) hA hB)
  have mkSqr := fun {fa} {a} hA => sActiveEncl_of_eqOn (j3ToSJet_isFull _ _) (j3ToSJet_hess_rows _
    ha _) (j3_eqOn_sqr box ha haw a) (by rw [sSqrJet56K_eq]; exact V2Sound.sActiveEncl_sqr hb (fa :=
    fa) hA)
  have mkMulK := fun {fa} {a} {kS kR} hA hk => sActiveEncl_of_eqOn (j3ToSJet_isFull _ _)
    (j3ToSJet_hess_rows _ ha _) (j3_eqOn_mulK box.a ha a kS) (by rw [sMulJetK56K_eq]; exact
    V2Sound.sActiveEncl_mulK hb (fa := fa) hA (V2Sound.sActiveEncl_const kR hk))
  dsimp only [res, j3Delta]
  have ha1 := mkSub (mkAdd hx1 hx2) hx3
  have ha2 := mkSub (mkAdd hx0 hx2) hx4
  have ha3 := mkSub (mkAdd hx0 hx1) hx5
  have hxa1 := mkMul hx0 (mkSqr ha1)
  have hxa2 := mkMul hx1 (mkSqr ha2)
  have hxa3 := mkMul hx2 (mkSqr ha3)
  have ht4x := mkMul (mkMulK hx0 fj_siMem_four) (mkMul hx1 hx2)
  have hta123 := mkMul (mkMul ha1 ha2) ha3
  exact ⟨_, mkSub (mkAdd ht4x hta123) (mkAdd (mkAdd hxa1 hxa2) hxa3), ha1, ha2, ha3, fun _ => by
    unfold deltaX; ring⟩

private theorem j3_dih_sound {b : CBox6} (hb : V2Sound.SBoxOk (mkSBox56 b) b)
    (ha : (mkSBox56 b).a.a3 = false ∧ (mkSBox56 b).a.a4 = false ∧ (mkSBox56 b).a.a5 = false)
    (tag : Nat) {fS fDen fx1 fx2 fx3 fx4 fx5 fx6 : (Fin 6 → ℝ) → ℝ}
    {S yTwoSqrtD xk xb xc xd xe xf res : J3}
    (hS : V2Sound.SActiveEncl (mkSBox56 b) b fS (j3ToSJet (mkSBox56 b).a S))
    (hDen : V2Sound.SActiveEncl (mkSBox56 b) b fDen (j3ToSJet (mkSBox56 b).a yTwoSqrtD))
    (hxk : V2Sound.SActiveEncl (mkSBox56 b) b fx1 (j3ToSJet (mkSBox56 b).a xk))
    (hxb : V2Sound.SActiveEncl (mkSBox56 b) b fx2 (j3ToSJet (mkSBox56 b).a xb))
    (hxc : V2Sound.SActiveEncl (mkSBox56 b) b fx3 (j3ToSJet (mkSBox56 b).a xc))
    (hxd : V2Sound.SActiveEncl (mkSBox56 b) b fx4 (j3ToSJet (mkSBox56 b).a xd))
    (hxe : V2Sound.SActiveEncl (mkSBox56 b) b fx5 (j3ToSJet (mkSBox56 b).a xe))
    (hxf : V2Sound.SActiveEncl (mkSBox56 b) b fx6 (j3ToSJet (mkSBox56 b).a xf))
    (hsum : ∀ x, fS x = fx1 x + fx2 x + fx3 x + fx4 x + fx5 x + fx6 x)
    (hev : j3Dih (mkSBox56 b).w tag S yTwoSqrtD xk xb xc xd xe xf = some res) :
    ∃ fD, V2Sound.SActiveEncl (mkSBox56 b) b fD (j3ToSJet (mkSBox56 b).a res) ∧
      ∀ x, V2Sound.boxMemV2 b x → fD x = Real.pi / 2 + Real.arctan (-deltaX4 (fx1 x) (fx2 x) (fx3 x)
        (fx4 x) (fx5 x) (fx6 x) * (fDen x)⁻¹) := by
  set box := mkSBox56 b
  have haw := fj_w_zero_of_a_false b
  have mkAdd := fun {fa fb} {a c} hA hB => sActiveEncl_of_eqOn (j3ToSJet_isFull _ _)
    (j3ToSJet_hess_rows _ ha _) (j3_eqOn_add box.a ha a c) (by rw [sAddJet56K_eq]; exact
    V2Sound.sActiveEncl_add hb (fa := fa) (fb := fb) hA hB)
  have mkSub := fun {fa fb} {a c} hA hB => sActiveEncl_of_eqOn (j3ToSJet_isFull _ _)
    (j3ToSJet_hess_rows _ ha _) (j3_eqOn_sub box.a ha a c) (by rw [sSubJet56K_eq]; exact
    V2Sound.sActiveEncl_sub hb (fa := fa) (fb := fb) hA hB)
  have mkMul := fun {fa fb} {a c} hA hB => sActiveEncl_of_eqOn (j3ToSJet_isFull _ _)
    (j3ToSJet_hess_rows _ ha _) (j3_eqOn_mul box ha haw a c) (by rw [sMulJetS56K_eq]; exact
    V2Sound.sActiveEncl_mulS hb (fa := fa) (fb := fb) hA hB)
  have mkMulK := fun {fa} {a} {kS kR} hA hk => sActiveEncl_of_eqOn (j3ToSJet_isFull _ _)
    (j3ToSJet_hess_rows _ ha _) (j3_eqOn_mulK box.a ha a kS) (by rw [sMulJetK56K_eq]; exact
    V2Sound.sActiveEncl_mulK hb (fa := fa) hA (V2Sound.sActiveEncl_const kR hk))
  have mkAddK := fun {fa} {a} {kS kR} hA hk => sActiveEncl_of_eqOn (j3ToSJet_isFull _ _)
    (j3ToSJet_hess_rows _ ha _) (j3_eqOn_addK box.a ha a kS) (by rw [sAddJet56K_eq]; exact
    V2Sound.sActiveEncl_add hb (fa := fa) hA (V2Sound.sActiveEncl_const kR hk))
  have h3 : V2Sound.siMem phSiThree 3 := by unfold V2Sound.siMem phSiThree pSNat56; norm_num
  have hd4 := mkAdd (mkMul (mkSub hxe hxc) (mkSub hxb hxf)) (mkMul hxk (mkSub (mkSub hS (mkMulK hxk
    fj_siMem_two)) (mkMulK hxd h3)))
  have hd4_eq : ∀ x, (fx5 x - fx3 x) * (fx2 x - fx6 x) + fx1 x * (fS x - fx1 x * 2 - fx4 x * 3) =
      deltaX4 (fx1 x) (fx2 x) (fx3 x) (fx4 x) (fx5 x) (fx6 x) := fun x => by rw [hsum x]; unfold
        deltaX4; ring
  unfold j3Dih at hev
  cases hdi : j3InvPos box.w yTwoSqrtD with
  | none => simp [hdi] at hev
  | some invDen =>
    simp [hdi] at hev
    obtain ⟨Ri, hRi, hEqI⟩ := j3_eqOn_invPos box ha haw hdi
    have hInvD := sActiveEncl_of_eqOn (j3ToSJet_isFull _ _) (j3ToSJet_hess_rows _ ha _) hEqI
      (V2Sound.sActiveEncl_inv hb hDen (by rwa [sInvJet56K_eq] at hRi)).2
    have hNegD := sActiveEncl_of_eqOn (j3ToSJet_isFull _ _) (j3ToSJet_hess_rows _ ha _)
      (j3_eqOn_neg box.a ha _) (by rw [sSubJet56K_eq]; exact V2Sound.sActiveEncl_sub hb
        (V2Sound.sActiveEncl_const 0 V2Sound.siMem_zero) hd4)
    have hT := mkMul hNegD hInvD
    by_cases ht0 : Nat.beq tag 0 = true
    · simp [ht0] at hev; subst hev
      obtain ⟨Ra, hRa, hEqA⟩ := j3_eqOn_atan box ha haw _
      have hA := sActiveEncl_of_eqOn (j3ToSJet_isFull _ _) (j3ToSJet_hess_rows _ ha _) hEqA
        (V2Sound.sActiveEncl_atan hb hT (by rwa [sAtanJet56K_eq] at hRa))
      exact ⟨_, mkAddK hA ph_siMem_pi2, fun x _ => by simp only [zero_sub, hd4_eq x]; ring⟩
    · have ht0f : Nat.beq tag 0 = false := Bool.eq_false_iff.mpr ht0
      simp only [ht0f, fj_bool_casesOn_ite, Bool.false_eq_true, ↓reduceIte] at hev
      by_cases ht1 : Nat.beq tag 1 = true
      · simp only [ht1, ↓reduceIte, fj_option_casesOn_match] at hev
        cases h1m : j3InvPos box.w (j3Sub (j3Const siOne56) (j3Mul box.w (j3Neg (j3Add (j3Mul box.w
          (j3Sub xe xc) (j3Sub xb xf)) (j3Mul box.w xk (j3Sub (j3Sub S (j3MulK xk phSiTwo)) (j3MulK
          xd phSiThree))))) invDen)) with
        | none => rw [h1m] at hev; cases hev
        | some inv1mt =>
          rw [h1m] at hev; simp only [Option.some.injEq] at hev; subst hev
          have h1c := sActiveEncl_of_eqOn (b := b) (j3ToSJet_isFull _ _) (j3ToSJet_hess_rows _ ha _)
            (j3_eqOn_const box.a ha siOne56) (V2Sound.sActiveEncl_const 1 V2Sound.siMem_one)
          obtain ⟨Ri1, hRi1, hEqI1⟩ := j3_eqOn_invPos box ha haw h1m
          obtain ⟨hpos1, hInv1_R⟩ := V2Sound.sActiveEncl_inv hb (mkSub h1c hT) (by rwa
            [sInvJet56K_eq] at hRi1)
          have hInv1 := sActiveEncl_of_eqOn (j3ToSJet_isFull _ _) (j3ToSJet_hess_rows _ ha _) hEqI1
            hInv1_R
          have hArg := mkMul (mkAddK hT V2Sound.siMem_one) hInv1
          obtain ⟨Ra, hRa, hEqA⟩ := j3_eqOn_atan box ha haw _
          have hA := sActiveEncl_of_eqOn (j3ToSJet_isFull _ _) (j3ToSJet_hess_rows _ ha _) hEqA
            (V2Sound.sActiveEncl_atan hb hArg (by rwa [sAtanJet56K_eq] at hRa))
          refine ⟨_, mkAddK hA ph_siMem_pi4, fun x hx => ?_⟩
          have hp : (0 - ((fx5 x - fx3 x) * (fx2 x - fx6 x) + fx1 x * (fS x - fx1 x * 2 - fx4 x *
            3))) * (fDen x)⁻¹ < 1 := by
            have := hpos1 rfl x hx; linarith
          rw [add_comm (Real.arctan _), fj_arctan_shift_lo hp]; simp only [zero_sub, hd4_eq x]
      · have ht1f : Nat.beq tag 1 = false := Bool.eq_false_iff.mpr ht1
        simp only [ht1f, Bool.false_eq_true, ↓reduceIte, fj_option_casesOn_match] at hev
        cases h1p : j3InvPos box.w (j3AddK (j3Mul box.w (j3Neg (j3Add (j3Mul box.w (j3Sub xe xc)
          (j3Sub xb xf)) (j3Mul box.w xk (j3Sub (j3Sub S (j3MulK xk phSiTwo)) (j3MulK xd
          phSiThree))))) invDen) siOne56) with
        | none => rw [h1p] at hev; cases hev
        | some invtp1 =>
          rw [h1p] at hev; simp only [Option.some.injEq] at hev; subst hev
          obtain ⟨Ri1, hRi1, hEqI1⟩ := j3_eqOn_invPos box ha haw h1p
          obtain ⟨hpos1, hInv1_R⟩ := V2Sound.sActiveEncl_inv hb (mkAddK hT V2Sound.siMem_one) (by
            rwa [sInvJet56K_eq] at hRi1)
          have hInv1 := sActiveEncl_of_eqOn (j3ToSJet_isFull _ _) (j3ToSJet_hess_rows _ ha _) hEqI1
            hInv1_R
          have hArg := mkMul (mkAddK hT (kS := siNegK siOne56) (kR := -1) (by rw [siNegK_eq]; exact
            V2Sound.siMem_neg V2Sound.siMem_one)) hInv1
          obtain ⟨Ra, hRa, hEqA⟩ := j3_eqOn_atan box ha haw _
          have hA := sActiveEncl_of_eqOn (j3ToSJet_isFull _ _) (j3ToSJet_hess_rows _ ha _) hEqA
            (V2Sound.sActiveEncl_atan hb hArg (by rwa [sAtanJet56K_eq] at hRa))
          refine ⟨_, mkAddK hA ph_siMem_threePi4, fun x hx => ?_⟩
          have hp : -1 < (0 - ((fx5 x - fx3 x) * (fx2 x - fx6 x) + fx1 x * (fS x - fx1 x * 2 - fx4 x
            * 3))) * (fDen x)⁻¹ := by
            have := hpos1 rfl x hx; linarith
          simp only [← sub_eq_add_neg]; rw [add_comm (Real.arctan _), fj_arctan_shift_hi hp]; simp
            only [zero_sub, hd4_eq x]

private theorem j3_sol_sound {b : CBox6} (hb : V2Sound.SBoxOk (mkSBox56 b) b)
    (ha : (mkSBox56 b).a.a3 = false ∧ (mkSBox56 b).a.a4 = false ∧ (mkSBox56 b).a.a5 = false)
    {fa1 fa2 fa3 fSD : (Fin 6 → ℝ) → ℝ} {a1 a2 a3 sqrtD res : J3}
    (h1 : V2Sound.SActiveEncl (mkSBox56 b) b fa1 (j3ToSJet (mkSBox56 b).a a1))
    (h2 : V2Sound.SActiveEncl (mkSBox56 b) b fa2 (j3ToSJet (mkSBox56 b).a a2))
    (h3 : V2Sound.SActiveEncl (mkSBox56 b) b fa3 (j3ToSJet (mkSBox56 b).a a3))
    (hSD : V2Sound.SActiveEncl (mkSBox56 b) b fSD (j3ToSJet (mkSBox56 b).a sqrtD))
    (hev : j3Sol (mkSBox56 b) a1 a2 a3 sqrtD = some res) :
    ∃ fS, V2Sound.SActiveEncl (mkSBox56 b) b fS (j3ToSJet (mkSBox56 b).a res) ∧
      ∀ x, fS x = Real.arctan (fSD x * (2 * x 0 * x 1 * x 2 + x 0 * fa1 x + x 1 * fa2 x + x 2 * fa3
        x)⁻¹) * 2 := by
  set box := mkSBox56 b
  have haw := fj_w_zero_of_a_false b
  have mkAdd := fun {fa fb} {u v} hA hB => sActiveEncl_of_eqOn (j3ToSJet_isFull _ _)
    (j3ToSJet_hess_rows _ ha _) (j3_eqOn_add box.a ha u v) (by rw [sAddJet56K_eq]; exact
    V2Sound.sActiveEncl_add hb (fa := fa) (fb := fb) hA hB)
  have mkMul := fun {fa fb} {u v} hA hB => sActiveEncl_of_eqOn (j3ToSJet_isFull _ _)
    (j3ToSJet_hess_rows _ ha _) (j3_eqOn_mul box ha haw u v) (by rw [sMulJetS56K_eq]; exact
    V2Sound.sActiveEncl_mulS hb (fa := fa) (fb := fb) hA hB)
  have mkMulK := fun {fa} {u} {kS kR} hA hk => sActiveEncl_of_eqOn (j3ToSJet_isFull _ _)
    (j3ToSJet_hess_rows _ ha _) (j3_eqOn_mulK box.a ha u kS) (by rw [sMulJetK56K_eq]; exact
    V2Sound.sActiveEncl_mulK hb (fa := fa) hA (V2Sound.sActiveEncl_const kR hk))
  have mkA0 := fun {fb} {u} hB => sActiveEncl_of_eqOn (j3ToSJet_isFull _ _) (j3ToSJet_hess_rows _ ha
    _) (j3_eqOn_mulAff0 box ha haw box.c.c0 siOne56 u) (by rw
    [AnalyticTetra56Sound.tetraMulAff0K_eq]; exact V2Sound.sActiveEncl_mulS hb (fj_linCoord_encl hb
    0) (fb := fb) hB)
  have mkA1 := fun {fb} {u} hB => sActiveEncl_of_eqOn (j3ToSJet_isFull _ _) (j3ToSJet_hess_rows _ ha
    _) (j3_eqOn_mulAff1 box ha haw box.c.c1 siOne56 u) (by rw
    [AnalyticTetra56Sound.tetraMulAff1K_eq]; exact V2Sound.sActiveEncl_mulS hb (fj_linCoord_encl hb
    1) (fb := fb) hB)
  have mkA2 := fun {fb} {u} hB => sActiveEncl_of_eqOn (j3ToSJet_isFull _ _) (j3ToSJet_hess_rows _ ha
    _) (j3_eqOn_mulAff2 box ha haw box.c.c2 siOne56 u) (by rw
    [AnalyticTetra56Sound.tetraMulAff2K_eq]; exact V2Sound.sActiveEncl_mulS hb (fj_linCoord_encl hb
    2) (fb := fb) hB)
  unfold j3Sol at hev
  have hy2 := sActiveEncl_of_eqOn (j3ToSJet_isFull _ _) (j3ToSJet_hess_rows _ ha _)
    (j3_eqOn_lin box.a ha box.c.c2 .zero .zero siOne56) (j3_lin3_encl 0 0 0 1 (by simpa [show
      box.c.c2 = box.c.get 2 from rfl] using hb.c_mem 2) V2Sound.siMem_zero V2Sound.siMem_zero
      V2Sound.siMem_one)
  have heA2 := mkAdd (mkMulK (mkA0 (mkA1 hy2)) fj_siMem_two) (mkAdd (mkAdd (mkA0 h1) (mkA1 h2))
    (mkA2 h3))
  simp only [fj_option_casesOn_match] at hev
  cases hinv : j3InvPos box.w (j3Add (j3MulK (j3MulAff0 box.w box.c.c0 siOne56 (j3MulAff1 box.w
    box.c.c1 siOne56 (j3Lin box.c.c2 .zero .zero siOne56))) phSiTwo)
      (j3Add (j3Add (j3MulAff0 box.w box.c.c0 siOne56 a1) (j3MulAff1 box.w box.c.c1 siOne56 a2))
        (j3MulAff2 box.w box.c.c2 siOne56 a3))) with
  | none => rw [hinv] at hev; cases hev
  | some invEA2 =>
    rw [hinv] at hev; simp only [Option.some.injEq] at hev; subst hev
    obtain ⟨Ri, hRi, hEqI⟩ := j3_eqOn_invPos box ha haw hinv
    have hInv := sActiveEncl_of_eqOn (j3ToSJet_isFull _ _) (j3ToSJet_hess_rows _ ha _) hEqI
      (V2Sound.sActiveEncl_inv hb heA2 (by rwa [sInvJet56K_eq] at hRi)).2
    have hProd := mkMul hSD hInv
    obtain ⟨Ra, hRa, hEqA⟩ := j3_eqOn_atan box ha haw _
    have hAt := sActiveEncl_of_eqOn (j3ToSJet_isFull _ _) (j3ToSJet_hess_rows _ ha _) hEqA
      (V2Sound.sActiveEncl_atan hb hProd (by rwa [sAtanJet56K_eq] at hRa))
    exact ⟨_, mkMulK hAt fj_siMem_two, fun x => by ring_nf⟩

private theorem j3_dih_taum_eq {y0 y1 y2 d3 d4 d5 : ℝ}
    (hy0 : 0 < y0) (hy1 : 0 < y1) (hy2 : 0 < y2) (hD : 0 < deltaY y0 y1 y2 d3 d4 d5) :
    let D := deltaY y0 y1 y2 d3 d4 d5
    Real.pi / 2 + Real.arctan (-(deltaX4 (y0 * y0) (y1 * y1) (y2 * y2) (d3 * d3) (d4 * d4) (d5 *
      d5)) * (y0 * (Real.sqrt D * 2))⁻¹) =
      dihY y0 y1 y2 d3 d4 d5 ∧
    Real.pi / 2 + Real.arctan (-(deltaX4 (y1 * y1) (y2 * y2) (y0 * y0) (d4 * d4) (d5 * d5) (d3 *
      d3)) * (y1 * (Real.sqrt D * 2))⁻¹) =
      dihY y1 y2 y0 d4 d5 d3 ∧
    Real.pi / 2 + Real.arctan (-(deltaX4 (y2 * y2) (y0 * y0) (y1 * y1) (d5 * d5) (d3 * d3) (d4 *
      d4)) * (y2 * (Real.sqrt D * 2))⁻¹) =
      dihY y2 y0 y1 d5 d3 d4 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Kepler.Text.OxAtanBridge.dihY_eq_atn hy0 hD]
    have hsq : y0 * (Real.sqrt (deltaY y0 y1 y2 d3 d4 d5) * 2) = Real.sqrt (4 * (y0 * y0) * deltaY
      y0 y1 y2 d3 d4 d5) := by
      rw [fj_sqrt_4_mul_sq hy0]; ring
    rw [hsq]; rfl
  · have hsym : deltaX (y1 * y1) (y2 * y2) (y0 * y0) (d4 * d4) (d5 * d5) (d3 * d3) = deltaY y0 y1 y2
    d3 d4 d5 := by unfold deltaY deltaX; ring
    rw [Kepler.Text.OxAtanBridge.dihY_eq_atn hy1 (by rw [hsym]; exact hD), hsym]
    have hsq : y1 * (Real.sqrt (deltaY y0 y1 y2 d3 d4 d5) * 2) = Real.sqrt (4 * (y1 * y1) * deltaY
      y0 y1 y2 d3 d4 d5) := by
      rw [fj_sqrt_4_mul_sq hy1]; ring
    rw [hsq]
  · have hsym : deltaX (y2 * y2) (y0 * y0) (y1 * y1) (d5 * d5) (d3 * d3) (d4 * d4) = deltaY y0 y1 y2
    d3 d4 d5 := by unfold deltaY deltaX; ring
    rw [Kepler.Text.OxAtanBridge.dihY_eq_atn hy2 (by rw [hsym]; exact hD), hsym]
    have hsq : y2 * (Real.sqrt (deltaY y0 y1 y2 d3 d4 d5) * 2) = Real.sqrt (4 * (y2 * y2) * deltaY
      y0 y1 y2 d3 d4 d5) := by
      rw [fj_sqrt_4_mul_sq hy2]; ring
    rw [hsq]

private theorem fj_rho_eq (y : ℝ) : rho y = 1 + (y - 2) * ((25 / 13 : ℝ) * const1) := by
  rw [Kepler.Nli.Kc.rho_eq]; ring

/-- Spec for `evPh3EarSolQR` (`5T1_Ear`, `6T1_Ear`). Requires `twoEulerAY > 0` (e.g. via
`fj_twoEulerAY_pos_of_ear_d_le_4`). -/
theorem evPh3EarSolQR_spec (d3_0 s3_0 s3_1 c0 cy0 cy1 cy2 c3 : OxI.QR) (root : CBox6)
    (ha : (mkSBox56 root).a.a3 = false ∧ (mkSBox56 root).a.a4 = false ∧ (mkSBox56 root).a.a5 =
      false)
    (hpos : ∀ x, (tBox root).mem x → ∀ i : Fin 3, 0 < x ⟨i.val, by omega⟩)
    (hd_pos : ∀ x, (tBox root).mem x → 0 < lin3Dd3 (qrToQ d3_0 : ℝ) (qrToQ s3_0 : ℝ) (qrToQ s3_1 :
      ℝ) x)
    (hu1 : ∀ x, (tBox root).mem x → 0 < upsX (x 0 * x 0) (x 1 * x 1) 4)
    (hu2 : ∀ x, (tBox root).mem x → 0 < upsX (x 1 * x 1) (x 2 * x 2) (lin3Dd3 (qrToQ d3_0 : ℝ)
      (qrToQ s3_0 : ℝ) (qrToQ s3_1 : ℝ) x ^ 2))
    (hu3 : ∀ x, (tBox root).mem x → 0 < upsX (x 0 * x 0) (x 2 * x 2) 4)
    (hea : ∀ x, (tBox root).mem x → 0 < twoEulerAY (x 0) (x 1) (x 2) (lin3Dd3 (qrToQ d3_0 : ℝ)
      (qrToQ s3_0 : ℝ) (qrToQ s3_1 : ℝ) x) 2 2) :
    PhDirectSpec root (fun box t s => (evPh3EarSolQR d3_0 s3_0 s3_1 c0 cy0 cy1 cy2 c3 box t s).map
      (j3ToSJet box.a))
      (lin3DDirectTaumTarget (qrToQ d3_0 : ℝ) (qrToQ s3_0 : ℝ) (qrToQ s3_1 : ℝ)
        2 0 2 0 (qrToQ c0 : ℝ) (qrToQ cy0 : ℝ) (qrToQ cy1 : ℝ) (qrToQ cy2 : ℝ) (qrToQ c3 : ℝ)) := by
  refine ⟨fun cur tags sqrts R hv hsub hev => ?_⟩
  have hb := V2Sound.mkSBox56_ok hv
  have hac := j3_sub_a_false hv hsub ha
  have haw := fj_w_zero_of_a_false cur
  set box := mkSBox56 cur
  match sqrts with
  | [s0, s1, s2, s3] =>
    unfold evPh3EarSolQR evPh3EarSol at hev; dsimp only at hev
    simp only [fj_option_casesOn_match] at hev
    split at hev; · cases hev
    rename_i sqrtD hsq
    split at hev; · cases hev
    rename_i sol hsol
    split at hev; · cases hev
    rename_i dih0 hd0
    split at hev; · cases hev
    rename_i dih1 hd1
    split at hev; · cases hev
    rename_i dih2 hd2
    simp only [Option.map_some, Option.some.injEq] at hev; subst hev
    have hd3_mem := V2Sound.siMem_packQR56 d3_0; have hs30_mem := V2Sound.siMem_packQR56 s3_0; have
      hs31_mem := V2Sound.siMem_packQR56 s3_1
    have hx0 := j3_sqrY0_encl hb hac; have hx1 := j3_sqrY1_encl hb hac; have hx2 := j3_sqrY2_encl hb
      hac
    have hd3v : V2Sound.siMem (siAddK (siAddK (siPackQR56K d3_0) (siMul56K (siPackQR56K s3_0)
      box.c.c0))
        (siMul56K (siPackQR56K s3_1) (siAddK box.c.c1 box.c.c2)))
        ((qrToQ d3_0 : ℝ) + (qrToQ s3_0 : ℝ) * V2Sound.boxMidV2 cur 0 + (qrToQ s3_1 : ℝ) *
          V2Sound.boxMidV2 cur 1 + (qrToQ s3_1 : ℝ) * V2Sound.boxMidV2 cur 2) := by
      simp only [siAddK_eq, siMul56K_eq, siPackQR56K_eq]
      rw [show (qrToQ d3_0 : ℝ) + (qrToQ s3_0 : ℝ) * V2Sound.boxMidV2 cur 0 + (qrToQ s3_1 : ℝ) *
        V2Sound.boxMidV2 cur 1 + (qrToQ s3_1 : ℝ) * V2Sound.boxMidV2 cur 2 =
        ((qrToQ d3_0 : ℝ) + (qrToQ s3_0 : ℝ) * V2Sound.boxMidV2 cur 0) + (qrToQ s3_1 : ℝ) *
          (V2Sound.boxMidV2 cur 1 + V2Sound.boxMidV2 cur 2) by ring]
      exact V2Sound.siMem_add (V2Sound.siMem_add hd3_mem (V2Sound.siMem_mul56 hs30_mem (hb.c_mem
        0)))
        (V2Sound.siMem_mul56 hs31_mem (V2Sound.siMem_add (hb.c_mem 1) (hb.c_mem 2)))
    have hx3 := j3_sqrLin_encl hb hac (qrToQ d3_0 : ℝ) (qrToQ s3_0 : ℝ) (qrToQ s3_1 : ℝ) (qrToQ s3_1
      : ℝ) hd3v
      (g0S := siPackQR56K s3_0) (g1S := siPackQR56K s3_1) (g2S := siPackQR56K s3_1)
      (by rw [siPackQR56K_eq]; exact hs30_mem)
      (by rw [siPackQR56K_eq]; exact hs31_mem)
      (by rw [siPackQR56K_eq]; exact hs31_mem)
    have hx4 := sActiveEncl_of_eqOn (b := cur) (j3ToSJet_isFull _ _) (j3ToSJet_hess_rows _ hac _)
      (j3_eqOn_const box.a hac phSiFour) (V2Sound.sActiveEncl_const 4 fj_siMem_four)
    have hx5 := sActiveEncl_of_eqOn (b := cur) (j3ToSJet_isFull _ _) (j3ToSJet_hess_rows _ hac _)
      (j3_eqOn_const box.a hac phSiFour) (V2Sound.sActiveEncl_const 4 fj_siMem_four)
    obtain ⟨fDel, hDel, hA1, hA2, hA3, hDelEq⟩ := j3_delta_encl hb hac hx0 hx1 hx2 hx3 hx4 hx5
    obtain ⟨Rsq, hRsq, hEqSq⟩ := j3_eqOn_sqrt box hac haw hsq
    obtain ⟨hDelPos, hSD_R⟩ := V2Sound.sActiveEncl_sqrt hb hDel (sSqrtJet56K_eq box s0 s1 s2 s3 _ ▸
      hRsq)
    have hSD := sActiveEncl_of_eqOn (j3ToSJet_isFull _ _) (j3ToSJet_hess_rows _ hac _) hEqSq hSD_R
    have mkAdd := fun {fa fb} {u v} hA hB => sActiveEncl_of_eqOn (j3ToSJet_isFull _ _)
      (j3ToSJet_hess_rows _ hac _) (j3_eqOn_add box.a hac u v) (by rw [sAddJet56K_eq]; exact
      V2Sound.sActiveEncl_add hb (fa := fa) (fb := fb) hA hB)
    have h8 := sActiveEncl_of_eqOn (b := cur) (j3ToSJet_isFull _ _) (j3ToSJet_hess_rows _ hac _)
      (j3_eqOn_const box.a hac phSiEight) (V2Sound.sActiveEncl_const 8 fj_siMem_eight)
    have hS := mkAdd (mkAdd (mkAdd hx0 hx1) hx2) (mkAdd hx3 h8)
    have h2SD := sActiveEncl_of_eqOn (j3ToSJet_isFull _ _) (j3ToSJet_hess_rows _ hac _)
      (j3_eqOn_mulK box.a hac sqrtD phSiTwo) (by rw [sMulJetK56K_eq]; exact V2Sound.sActiveEncl_mulK
      hb hSD (V2Sound.sActiveEncl_const 2 fj_siMem_two))
    have hDen0 := sActiveEncl_of_eqOn (j3ToSJet_isFull _ _) (j3ToSJet_hess_rows _ hac _)
      (j3_eqOn_mulAff0 box hac haw box.c.c0 siOne56 _) (by rw
      [AnalyticTetra56Sound.tetraMulAff0K_eq]; exact V2Sound.sActiveEncl_mulS hb (fj_linCoord_encl
      hb 0) h2SD)
    have hDen1 := sActiveEncl_of_eqOn (j3ToSJet_isFull _ _) (j3ToSJet_hess_rows _ hac _)
      (j3_eqOn_mulAff1 box hac haw box.c.c1 siOne56 _) (by rw
      [AnalyticTetra56Sound.tetraMulAff1K_eq]; exact V2Sound.sActiveEncl_mulS hb (fj_linCoord_encl
      hb 1) h2SD)
    have hDen2 := sActiveEncl_of_eqOn (j3ToSJet_isFull _ _) (j3ToSJet_hess_rows _ hac _)
      (j3_eqOn_mulAff2 box hac haw box.c.c2 siOne56 _) (by rw
      [AnalyticTetra56Sound.tetraMulAff2K_eq]; exact V2Sound.sActiveEncl_mulS hb (fj_linCoord_encl
      hb 2) h2SD)
    obtain ⟨fSol, hSol, hSolEq⟩ := j3_sol_sound hb hac hA1 hA2 hA3 hSD hsol
    obtain ⟨fD0, hD0, hD0Eq⟩ := j3_dih_sound hb hac (tags % 4) hS hDen0 hx0 hx1 hx2 hx3 hx4 hx5 (fun
      _ => by ring) hd0
    obtain ⟨fD1, hD1, hD1Eq⟩ := j3_dih_sound hb hac ((tags / 4) % 4) hS hDen1 hx1 hx2 hx0 hx4 hx5
      hx3 (fun _ => by ring) hd1
    obtain ⟨fD2, hD2, hD2Eq⟩ := j3_dih_sound hb hac ((tags / 16) % 4) hS hDen2 hx2 hx0 hx1 hx5 hx3
      hx4 (fun _ => by ring) hd2
    have hw0 := fj_linAff0_encl (b := cur) ((25 / 13 : ℝ) * const1) 0 ph_siMem_rhoSlope (by simpa
      [zero_add] using V2Sound.siMem_mul56 (V2Sound.siMem_sub (hb.c_mem 0) fj_siMem_two)
      ph_siMem_rhoSlope)
    have hw1 := fj_linAff1_encl (b := cur) ((25 / 13 : ℝ) * const1) 0 ph_siMem_rhoSlope (by simpa
      [zero_add] using V2Sound.siMem_mul56 (V2Sound.siMem_sub (hb.c_mem 1) fj_siMem_two)
      ph_siMem_rhoSlope)
    have hw2 := fj_linAff2_encl (b := cur) ((25 / 13 : ℝ) * const1) 0 ph_siMem_rhoSlope (by simpa
      [zero_add] using V2Sound.siMem_mul56 (V2Sound.siMem_sub (hb.c_mem 2) fj_siMem_two)
      ph_siMem_rhoSlope)
    have hwd0 := sActiveEncl_of_eqOn (j3ToSJet_isFull _ _) (j3ToSJet_hess_rows _ hac _)
      (j3_eqOn_mulAff0 box hac haw _ _ _) (by rw [AnalyticTetra56Sound.tetraMulAff0K_eq]; exact
      V2Sound.sActiveEncl_mulS hb hw0 hD0)
    have hwd1 := sActiveEncl_of_eqOn (j3ToSJet_isFull _ _) (j3ToSJet_hess_rows _ hac _)
      (j3_eqOn_mulAff1 box hac haw _ _ _) (by rw [AnalyticTetra56Sound.tetraMulAff1K_eq]; exact
      V2Sound.sActiveEncl_mulS hb hw1 hD1)
    have hwd2 := sActiveEncl_of_eqOn (j3ToSJet_isFull _ _) (j3ToSJet_hess_rows _ hac _)
      (j3_eqOn_mulAff2 box hac haw _ _ _) (by rw [AnalyticTetra56Sound.tetraMulAff2K_eq]; exact
      V2Sound.sActiveEncl_mulS hb hw2 hD2)
    have hmain := mkAdd hSol (mkAdd (mkAdd hwd0 hwd1) hwd2)
    have hc0e := V2Sound.siMem_sub (V2Sound.siMem_packQR56 c0) ph_siMem_sol0
    have hcy0 := V2Sound.siMem_packQR56 cy0; have hcy1 := V2Sound.siMem_packQR56 cy1
    have hcy2 := V2Sound.siMem_packQR56 cy2; have hc3m := V2Sound.siMem_packQR56 c3
    have hlinM : V2Sound.siMem
        (siAddK (siAddK (siAddK (siSubK (siPackQR56K c0) phSiSol0) (siMul56K (siPackQR56K cy0)
          box.c.c0))
          (siAddK (siMul56K (siPackQR56K cy1) box.c.c1) (siMul56K (siPackQR56K cy2) box.c.c2)))
          (siMul56K (siPackQR56K c3) (siAddK (siAddK (siPackQR56K d3_0) (siMul56K (siPackQR56K s3_0)
            box.c.c0))
            (siMul56K (siPackQR56K s3_1) (siAddK box.c.c1 box.c.c2)))))
        (((qrToQ c0 : ℝ) - sol0 + (qrToQ c3 : ℝ) * (qrToQ d3_0 : ℝ)) +
        ((qrToQ cy0 : ℝ) + (qrToQ c3 : ℝ) * (qrToQ s3_0 : ℝ)) * V2Sound.boxMidV2 cur 0 +
        ((qrToQ cy1 : ℝ) + (qrToQ c3 : ℝ) * (qrToQ s3_1 : ℝ)) * V2Sound.boxMidV2 cur 1 +
        ((qrToQ cy2 : ℝ) + (qrToQ c3 : ℝ) * (qrToQ s3_1 : ℝ)) * V2Sound.boxMidV2 cur 2) := by
      simp only [siAddK_eq, siSubK_eq, siMul56K_eq, siPackQR56K_eq]
      rw [show ((qrToQ c0 : ℝ) - sol0 + (qrToQ c3 : ℝ) * (qrToQ d3_0 : ℝ)) +
          ((qrToQ cy0 : ℝ) + (qrToQ c3 : ℝ) * (qrToQ s3_0 : ℝ)) * V2Sound.boxMidV2 cur 0 +
          ((qrToQ cy1 : ℝ) + (qrToQ c3 : ℝ) * (qrToQ s3_1 : ℝ)) * V2Sound.boxMidV2 cur 1 +
          ((qrToQ cy2 : ℝ) + (qrToQ c3 : ℝ) * (qrToQ s3_1 : ℝ)) * V2Sound.boxMidV2 cur 2 =
          ((((qrToQ c0 : ℝ) - sol0) + (qrToQ cy0 : ℝ) * V2Sound.boxMidV2 cur 0) +
            ((qrToQ cy1 : ℝ) * V2Sound.boxMidV2 cur 1 + (qrToQ cy2 : ℝ) * V2Sound.boxMidV2 cur 2)) +
          (qrToQ c3 : ℝ) * ((qrToQ d3_0 : ℝ) + (qrToQ s3_0 : ℝ) * V2Sound.boxMidV2 cur 0 +
            (qrToQ s3_1 : ℝ) * V2Sound.boxMidV2 cur 1 + (qrToQ s3_1 : ℝ) * V2Sound.boxMidV2 cur 2)
              by ring]
      exact V2Sound.siMem_add
        (V2Sound.siMem_add (V2Sound.siMem_add hc0e (V2Sound.siMem_mul56 hcy0 (hb.c_mem 0)))
          (V2Sound.siMem_add (V2Sound.siMem_mul56 hcy1 (hb.c_mem 1)) (V2Sound.siMem_mul56 hcy2
            (hb.c_mem 2))))
        (V2Sound.siMem_mul56 hc3m (by simpa only [siAddK_eq, siMul56K_eq, siPackQR56K_eq] using
          hd3v))
    have hlin := j3_lin3_encl ((qrToQ c0 : ℝ) - sol0 + (qrToQ c3 : ℝ) * (qrToQ d3_0 : ℝ))
      ((qrToQ cy0 : ℝ) + (qrToQ c3 : ℝ) * (qrToQ s3_0 : ℝ))
      ((qrToQ cy1 : ℝ) + (qrToQ c3 : ℝ) * (qrToQ s3_1 : ℝ))
      ((qrToQ cy2 : ℝ) + (qrToQ c3 : ℝ) * (qrToQ s3_1 : ℝ)) hlinM
      (V2Sound.siMem_add hcy0 (V2Sound.siMem_mul56 hc3m hs30_mem))
      (V2Sound.siMem_add hcy1 (V2Sound.siMem_mul56 hc3m hs31_mem))
      (V2Sound.siMem_add hcy2 (V2Sound.siMem_mul56 hc3m hs31_mem))
    have hfin := sActiveEncl_of_eqOn (j3ToSJet_isFull _ _) (j3ToSJet_hess_rows _ hac _)
      (j3_eqOn_addLin box.a hac _ _ _ _ _) (by rw [sAddJet56K_eq]; exact V2Sound.sActiveEncl_add hb
        hmain hlin)
    refine ⟨_, by simpa only [← siAddK_eq, ← siMul56K_eq, ← siSubK_eq, ← siPackQR56K_eq, show
      box.c.get 0 = box.c.c0 from rfl, show box.c.get 1 = box.c.c1 from rfl, show box.c.get 2 =
      box.c.c2 from rfl] using hfin, fun y hy => ?_⟩
    have hys := hsub y hy
    set dy := lin3Dd3 (qrToQ d3_0 : ℝ) (qrToQ s3_0 : ℝ) (qrToQ s3_1 : ℝ) y
    have hdeq : (qrToQ d3_0 : ℝ) + (qrToQ s3_0 : ℝ) * y 0 + (qrToQ s3_1 : ℝ) * y 1 + (qrToQ s3_1 :
      ℝ) * y 2 = dy := by
      dsimp only [dy, lin3Dd3]; ring
    have hDy : 0 < deltaY (y 0) (y 1) (y 2) dy 2 2 := by
      have h := hDelPos y hy; rw [hDelEq y, hdeq] at h; unfold deltaY; convert h using 2 <;> ring
    have hy0p : 0 < y 0 := hpos y hys 0; have hy1p : 0 < y 1 := hpos y hys 1; have hy2p : 0 < y 2 :=
      hpos y hys 2
    obtain ⟨hd0', hd1', hd2'⟩ := j3_dih_taum_eq hy0p hy1p hy2p hDy
    have hsEq := solY_eq_two_arctan_eulerA (y 0) (y 1) (y 2) dy 2 2 hy0p hy1p hy2p
      (by norm_num; exact hu1 y hys) (by simpa [sq] using hu2 y hys) (by norm_num; exact hu3 y hys)
        (hea y hys) hDy
    have hsol_def : solY (y 0) (y 1) (y 2) dy 2 2 =
        dihY (y 0) (y 1) (y 2) dy 2 2 + dihY (y 1) (y 2) (y 0) 2 2 dy + dihY (y 2) (y 0) (y 1) 2 dy
          2 - Real.pi := by
      unfold solY; ring
    have htau := taum_eq_rho_dihY (y 0) (y 1) (y 2) dy 2 2
    have hrho0 : rho (y 0) = 1 + (y 0 - 2) * ((25 / 13 : ℝ) * const1) := by rw [fj_rho_eq]
    have hrho1 : rho (y 1) = 1 + (y 1 - 2) * ((25 / 13 : ℝ) * const1) := by rw [fj_rho_eq]
    have hrho2 : rho (y 2) = 1 + (y 2 - 2) * ((25 / 13 : ℝ) * const1) := by rw [fj_rho_eq]
    rw [hSolEq y, hD0Eq y hy, hD1Eq y hy, hD2Eq y hy, hDelEq y, hdeq]
    have h2sq : (2 : ℝ) * 2 = 4 := by norm_num
    have hA_eq : 2 * y 0 * y 1 * y 2 + y 0 * (y 1 * y 1 + y 2 * y 2 - dy * dy) +
        y 1 * (y 0 * y 0 + y 2 * y 2 - 4) + y 2 * (y 0 * y 0 + y 1 * y 1 - 4) =
        twoEulerAY (y 0) (y 1) (y 2) dy 2 2 := by unfold twoEulerAY; ring
    have hX_eq : deltaX (y 0 * y 0) (y 1 * y 1) (y 2 * y 2) (dy * dy) 4 4 = deltaY (y 0) (y 1) (y 2)
      dy 2 2 := by
      unfold deltaY; norm_num
    rw [hA_eq, hX_eq]
    have hsEq' : Real.arctan (Real.sqrt (deltaY (y 0) (y 1) (y 2) dy 2 2) * (twoEulerAY (y 0) (y 1)
      (y 2) dy 2 2)⁻¹) * 2 =
        solY (y 0) (y 1) (y 2) dy 2 2 := by rw [hsEq]
    rw [hsEq', ← h2sq, hd0', hd1', hd2']
    unfold lin3DDirectTaumTarget; dsimp only [lin3Dd3, lin3Dd4, lin3Dd5]
    have hdeq' : (qrToQ d3_0 : ℝ) + (qrToQ s3_0 : ℝ) * y 0 + (qrToQ s3_1 : ℝ) * (y 1 + y 2) = dy :=
      by
      dsimp only [dy, lin3Dd3]
    simp only [zero_mul, add_zero, hdeq', hDy, ↓reduceIte]
    rw [htau, hsol_def, hrho0, hrho1, hrho2]; dsimp only [dy, lin3Dd3]; ring
  | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ => cases hev

/-- Positivity wrapper for `evPh3Mid6` (`6T1_Mid`, all 35 buckets). -/
theorem evPh3Mid6_pos_j3 (b0 b1 b2 : Nat) (cGoal : OxI.QR)
    (root : CBox6) (ha : (mkSBox56 root).a.a3 = false ∧ (mkSBox56 root).a.a4 = false ∧ (mkSBox56
      root).a.a5 = false)
    (symPairs : List (Fin 6 × Fin 6)) (tree : LpTreeL2Plus)
    (hpos : ∀ x, (tBox root).mem x → ∀ i : Fin 3, 0 < x ⟨i.val, by omega⟩)
    (hchk : checkPhTree3 [evPh3Mid6 b0 b1 b2 cGoal] symPairs root tree = true) :
    ∀ x, (tBox root).mem x → (∀ p ∈ symPairs, x p.1 ≤ x p.2) →
      0 < lin3DDirectTaumTarget
        (qrToQ (bk6Spec b0).2.1 : ℝ) 0 (qrToQ (bk6Spec b0).2.2 : ℝ)
        (qrToQ (bk6Spec b1).2.1 : ℝ) (qrToQ (bk6Spec b1).2.2 : ℝ)
        (qrToQ (bk6Spec b2).2.1 : ℝ) (qrToQ (bk6Spec b2).2.2 : ℝ)
        (qrToQ cGoal : ℝ) 0 0 0 0 x := by
  have hsp : PhDirectSpec root (fun box t s => (evPh3Mid6 b0 b1 b2 cGoal box t s).map (j3ToSJet
    box.a))
      (lin3DDirectTaumTarget
        (qrToQ (bk6Spec b0).2.1 : ℝ) 0 (qrToQ (bk6Spec b0).2.2 : ℝ)
        (qrToQ (bk6Spec b1).2.1 : ℝ) (qrToQ (bk6Spec b1).2.2 : ℝ)
        (qrToQ (bk6Spec b2).2.1 : ℝ) (qrToQ (bk6Spec b2).2.2 : ℝ)
        (qrToQ cGoal : ℝ) 0 0 0 0) := by
    refine ⟨fun cur tags sqrts R hv hsub hev => ?_⟩
    have hb := V2Sound.mkSBox56_ok hv
    have hac := j3_sub_a_false hv hsub ha
    have haw := fj_w_zero_of_a_false cur
    set box := mkSBox56 cur
    match sqrts with
    | [s0, s1, s2, s3] =>
      unfold evPh3Mid6 at hev; dsimp only at hev
      simp only [fj_option_casesOn_match] at hev
      split at hev; · cases hev
      rename_i sqrtD hsq
      split at hev; · cases hev
      rename_i dih0 hd0
      split at hev; · cases hev
      rename_i dih1 hd1
      split at hev; · cases hev
      rename_i dih2 hd2
      simp only [Option.map_some, Option.some.injEq] at hev; subst hev
      have hx0 := j3_sqrY0_encl hb hac; have hx1 := j3_sqrY1_encl hb hac; have hx2 := j3_sqrY2_encl
        hb hac
      have hm := fun (bi : Nat) => (⟨by simp [bk6SpecSI, siPackQR56K_eq]; exact
        V2Sound.siMem_packQR56 _,
                                     by simp [bk6SpecSI, siPackQR56K_eq]; exact
                                       V2Sound.siMem_packQR56 _⟩ :
        V2Sound.siMem (bk6SpecSI bi).1 (qrToQ (bk6Spec bi).2.1 : ℝ) ∧ V2Sound.siMem (bk6SpecSI bi).2
          (qrToQ (bk6Spec bi).2.2 : ℝ))
      have hd3v : V2Sound.siMem (siAddK (bk6SpecSI b0).1 (siMul56K (bk6SpecSI b0).2 (siAddK box.c.c1
        box.c.c2)))
          ((qrToQ (bk6Spec b0).2.1 : ℝ) + 0 * V2Sound.boxMidV2 cur 0 + (qrToQ (bk6Spec b0).2.2 : ℝ)
            * V2Sound.boxMidV2 cur 1 + (qrToQ (bk6Spec b0).2.2 : ℝ) * V2Sound.boxMidV2 cur 2) := by
        simp only [siAddK_eq, siMul56K_eq]
        rw [show (qrToQ (bk6Spec b0).2.1 : ℝ) + 0 * V2Sound.boxMidV2 cur 0 + (qrToQ (bk6Spec b0).2.2
          : ℝ) * V2Sound.boxMidV2 cur 1 + (qrToQ (bk6Spec b0).2.2 : ℝ) * V2Sound.boxMidV2 cur 2 =
          (qrToQ (bk6Spec b0).2.1 : ℝ) + (qrToQ (bk6Spec b0).2.2 : ℝ) * (V2Sound.boxMidV2 cur 1 +
            V2Sound.boxMidV2 cur 2) by ring]
        exact V2Sound.siMem_add (hm b0).1 (V2Sound.siMem_mul56 (hm b0).2 (V2Sound.siMem_add
          (hb.c_mem 1) (hb.c_mem 2)))
      have hd4v : V2Sound.siMem (siAddK (bk6SpecSI b1).1 (siMul56K (bk6SpecSI b1).2 (siAddK box.c.c0
        box.c.c2)))
          ((qrToQ (bk6Spec b1).2.1 : ℝ) + (qrToQ (bk6Spec b1).2.2 : ℝ) * V2Sound.boxMidV2 cur 0 + 0
            * V2Sound.boxMidV2 cur 1 + (qrToQ (bk6Spec b1).2.2 : ℝ) * V2Sound.boxMidV2 cur 2) := by
        simp only [siAddK_eq, siMul56K_eq]
        rw [show (qrToQ (bk6Spec b1).2.1 : ℝ) + (qrToQ (bk6Spec b1).2.2 : ℝ) * V2Sound.boxMidV2 cur
          0 + 0 * V2Sound.boxMidV2 cur 1 + (qrToQ (bk6Spec b1).2.2 : ℝ) * V2Sound.boxMidV2 cur 2 =
          (qrToQ (bk6Spec b1).2.1 : ℝ) + (qrToQ (bk6Spec b1).2.2 : ℝ) * (V2Sound.boxMidV2 cur 0 +
            V2Sound.boxMidV2 cur 2) by ring]
        exact V2Sound.siMem_add (hm b1).1 (V2Sound.siMem_mul56 (hm b1).2 (V2Sound.siMem_add
          (hb.c_mem 0) (hb.c_mem 2)))
      have hd5v : V2Sound.siMem (siAddK (bk6SpecSI b2).1 (siMul56K (bk6SpecSI b2).2 (siAddK box.c.c0
        box.c.c1)))
          ((qrToQ (bk6Spec b2).2.1 : ℝ) + (qrToQ (bk6Spec b2).2.2 : ℝ) * V2Sound.boxMidV2 cur 0 +
            (qrToQ (bk6Spec b2).2.2 : ℝ) * V2Sound.boxMidV2 cur 1 + 0 * V2Sound.boxMidV2 cur 2) :=
            by
        simp only [siAddK_eq, siMul56K_eq]
        rw [show (qrToQ (bk6Spec b2).2.1 : ℝ) + (qrToQ (bk6Spec b2).2.2 : ℝ) * V2Sound.boxMidV2 cur
          0 + (qrToQ (bk6Spec b2).2.2 : ℝ) * V2Sound.boxMidV2 cur 1 + 0 * V2Sound.boxMidV2 cur 2 =
          (qrToQ (bk6Spec b2).2.1 : ℝ) + (qrToQ (bk6Spec b2).2.2 : ℝ) * (V2Sound.boxMidV2 cur 0 +
            V2Sound.boxMidV2 cur 1) by ring]
        exact V2Sound.siMem_add (hm b2).1 (V2Sound.siMem_mul56 (hm b2).2 (V2Sound.siMem_add
          (hb.c_mem 0) (hb.c_mem 1)))
      have hx3 := j3_sqrLin_encl hb hac _ 0 _ _ hd3v V2Sound.siMem_zero (hm b0).2 (hm b0).2
      have hx4 := j3_sqrLin_encl hb hac _ _ 0 _ hd4v (hm b1).2 V2Sound.siMem_zero (hm b1).2
      have hx5 := j3_sqrLin_encl hb hac _ _ _ 0 hd5v (hm b2).2 (hm b2).2 V2Sound.siMem_zero
      obtain ⟨fDel, hDel, _, _, _, hDelEq⟩ := j3_delta_encl hb hac hx0 hx1 hx2 hx3 hx4 hx5
      obtain ⟨Rsq, hRsq, hEqSq⟩ := j3_eqOn_sqrt box hac haw hsq
      obtain ⟨hDelPos, hSD_R⟩ := V2Sound.sActiveEncl_sqrt hb hDel (sSqrtJet56K_eq box s0 s1 s2 s3 _
        ▸ hRsq)
      have hSD := sActiveEncl_of_eqOn (j3ToSJet_isFull _ _) (j3ToSJet_hess_rows _ hac _) hEqSq hSD_R
      have mkAdd := fun {fa fb} {u v} hA hB => sActiveEncl_of_eqOn (j3ToSJet_isFull _ _)
        (j3ToSJet_hess_rows _ hac _) (j3_eqOn_add box.a hac u v) (by rw [sAddJet56K_eq]; exact
        V2Sound.sActiveEncl_add hb (fa := fa) (fb := fb) hA hB)
      have hS := mkAdd (mkAdd (mkAdd hx0 hx1) hx2) (mkAdd (mkAdd hx3 hx4) hx5)
      have h2SD := sActiveEncl_of_eqOn (j3ToSJet_isFull _ _) (j3ToSJet_hess_rows _ hac _)
        (j3_eqOn_mulK box.a hac sqrtD phSiTwo) (by rw [sMulJetK56K_eq]; exact
        V2Sound.sActiveEncl_mulK hb hSD (V2Sound.sActiveEncl_const 2 fj_siMem_two))
      have hDen0 := sActiveEncl_of_eqOn (j3ToSJet_isFull _ _) (j3ToSJet_hess_rows _ hac _)
        (j3_eqOn_mulAff0 box hac haw box.c.c0 siOne56 _) (by rw
        [AnalyticTetra56Sound.tetraMulAff0K_eq]; exact V2Sound.sActiveEncl_mulS hb (fj_linCoord_encl
        hb 0) h2SD)
      have hDen1 := sActiveEncl_of_eqOn (j3ToSJet_isFull _ _) (j3ToSJet_hess_rows _ hac _)
        (j3_eqOn_mulAff1 box hac haw box.c.c1 siOne56 _) (by rw
        [AnalyticTetra56Sound.tetraMulAff1K_eq]; exact V2Sound.sActiveEncl_mulS hb (fj_linCoord_encl
        hb 1) h2SD)
      have hDen2 := sActiveEncl_of_eqOn (j3ToSJet_isFull _ _) (j3ToSJet_hess_rows _ hac _)
        (j3_eqOn_mulAff2 box hac haw box.c.c2 siOne56 _) (by rw
        [AnalyticTetra56Sound.tetraMulAff2K_eq]; exact V2Sound.sActiveEncl_mulS hb (fj_linCoord_encl
        hb 2) h2SD)
      obtain ⟨fD0, hD0, hD0Eq⟩ := j3_dih_sound hb hac (tags % 4) hS hDen0 hx0 hx1 hx2 hx3 hx4 hx5
        (fun _ => by ring) hd0
      obtain ⟨fD1, hD1, hD1Eq⟩ := j3_dih_sound hb hac ((tags / 4) % 4) hS hDen1 hx1 hx2 hx0 hx4 hx5
        hx3 (fun _ => by ring) hd1
      obtain ⟨fD2, hD2, hD2Eq⟩ := j3_dih_sound hb hac ((tags / 16) % 4) hS hDen2 hx2 hx0 hx1 hx5 hx3
        hx4 (fun _ => by ring) hd2
      have hr0 := fj_linAff0_encl (b := cur) ((25 / 13 : ℝ) * const1) 1 ph_siMem_rhoSlope
        (V2Sound.siMem_add V2Sound.siMem_one (V2Sound.siMem_mul56 (V2Sound.siMem_sub (hb.c_mem 0)
        fj_siMem_two) ph_siMem_rhoSlope))
      have hr1 := fj_linAff1_encl (b := cur) ((25 / 13 : ℝ) * const1) 1 ph_siMem_rhoSlope
        (V2Sound.siMem_add V2Sound.siMem_one (V2Sound.siMem_mul56 (V2Sound.siMem_sub (hb.c_mem 1)
        fj_siMem_two) ph_siMem_rhoSlope))
      have hr2 := fj_linAff2_encl (b := cur) ((25 / 13 : ℝ) * const1) 1 ph_siMem_rhoSlope
        (V2Sound.siMem_add V2Sound.siMem_one (V2Sound.siMem_mul56 (V2Sound.siMem_sub (hb.c_mem 2)
        fj_siMem_two) ph_siMem_rhoSlope))
      have hrd0 := sActiveEncl_of_eqOn (j3ToSJet_isFull _ _) (j3ToSJet_hess_rows _ hac _)
        (j3_eqOn_mulAff0 box hac haw _ _ _) (by rw [AnalyticTetra56Sound.tetraMulAff0K_eq]; exact
        V2Sound.sActiveEncl_mulS hb hr0 hD0)
      have hrd1 := sActiveEncl_of_eqOn (j3ToSJet_isFull _ _) (j3ToSJet_hess_rows _ hac _)
        (j3_eqOn_mulAff1 box hac haw _ _ _) (by rw [AnalyticTetra56Sound.tetraMulAff1K_eq]; exact
        V2Sound.sActiveEncl_mulS hb hr1 hD1)
      have hrd2 := sActiveEncl_of_eqOn (j3ToSJet_isFull _ _) (j3ToSJet_hess_rows _ hac _)
        (j3_eqOn_mulAff2 box hac haw _ _ _) (by rw [AnalyticTetra56Sound.tetraMulAff2K_eq]; exact
        V2Sound.sActiveEncl_mulS hb hr2 hD2)
      have hc0e : V2Sound.siMem (siSubK (siPackQR56K cGoal) phSiPiPlusSol0) ((qrToQ cGoal : ℝ) -
        (Real.pi + sol0)) := by
        simp only [siSubK_eq, siPackQR56K_eq]; exact V2Sound.siMem_sub (V2Sound.siMem_packQR56
          cGoal) ph_siMem_piPlusSol0
      have hfin := sActiveEncl_of_eqOn (j3ToSJet_isFull _ _) (j3ToSJet_hess_rows _ hac _)
        (j3_eqOn_addK box.a hac _ _) (by rw [sAddJet56K_eq]; exact V2Sound.sActiveEncl_add hb (mkAdd
          (mkAdd hrd0 hrd1) hrd2) (V2Sound.sActiveEncl_const _ hc0e))
      refine ⟨_, by simpa only [← siAddK_eq, ← siMul56K_eq, ← siSubK_eq, show box.c.get 0 = box.c.c0
        from rfl, show box.c.get 1 = box.c.c1 from rfl, show box.c.get 2 = box.c.c2 from rfl] using
        hfin, fun y hy => ?_⟩
      have hys := hsub y hy
      set d3y := lin3Dd3 (qrToQ (bk6Spec b0).2.1 : ℝ) 0 (qrToQ (bk6Spec b0).2.2 : ℝ) y
      set d4y := lin3Dd4 (qrToQ (bk6Spec b1).2.1 : ℝ) (qrToQ (bk6Spec b1).2.2 : ℝ) y
      set d5y := lin3Dd5 (qrToQ (bk6Spec b2).2.1 : ℝ) (qrToQ (bk6Spec b2).2.2 : ℝ) y
      have hd3e : (qrToQ (bk6Spec b0).2.1 : ℝ) + 0 * y 0 + (qrToQ (bk6Spec b0).2.2 : ℝ) * y 1 +
        (qrToQ (bk6Spec b0).2.2 : ℝ) * y 2 = d3y := by dsimp only [d3y, lin3Dd3]; ring
      have hd4e : (qrToQ (bk6Spec b1).2.1 : ℝ) + (qrToQ (bk6Spec b1).2.2 : ℝ) * y 0 + 0 * y 1 +
        (qrToQ (bk6Spec b1).2.2 : ℝ) * y 2 = d4y := by dsimp only [d4y, lin3Dd4]; ring
      have hd5e : (qrToQ (bk6Spec b2).2.1 : ℝ) + (qrToQ (bk6Spec b2).2.2 : ℝ) * y 0 + (qrToQ
        (bk6Spec b2).2.2 : ℝ) * y 1 + 0 * y 2 = d5y := by dsimp only [d5y, lin3Dd5]; ring
      have hDy : 0 < deltaY (y 0) (y 1) (y 2) d3y d4y d5y := by
        have h := hDelPos y hy; rw [hDelEq y, hd3e, hd4e, hd5e] at h; unfold deltaY; convert h using
          2 <;> ring
      obtain ⟨hd0', hd1', hd2'⟩ := j3_dih_taum_eq (y0 := y 0) (y1 := y 1) (y2 := y 2)
        (by simpa using hpos y hys 0) (by simpa using hpos y hys 1) (by simpa using hpos y hys 2)
          hDy
      have htau := taum_eq_rho_dihY (y 0) (y 1) (y 2) d3y d4y d5y
      have hrho0 : rho (y 0) = 1 + (y 0 - 2) * ((25 / 13 : ℝ) * const1) := by rw [fj_rho_eq]
      have hrho1 : rho (y 1) = 1 + (y 1 - 2) * ((25 / 13 : ℝ) * const1) := by rw [fj_rho_eq]
      have hrho2 : rho (y 2) = 1 + (y 2 - 2) * ((25 / 13 : ℝ) * const1) := by rw [fj_rho_eq]
      rw [hD0Eq y hy, hD1Eq y hy, hD2Eq y hy, hDelEq y, hd3e, hd4e, hd5e]
      rw [show deltaX (y 0 * y 0) (y 1 * y 1) (y 2 * y 2) (d3y * d3y) (d4y * d4y) (d5y * d5y) =
        deltaY (y 0) (y 1) (y 2) d3y d4y d5y from rfl,
        hd0', hd1', hd2']
      unfold lin3DDirectTaumTarget; dsimp only
      simp only [show lin3Dd3 (qrToQ (bk6Spec b0).2.1 : ℝ) 0 (qrToQ (bk6Spec b0).2.2 : ℝ) y = d3y
        from rfl,
        show lin3Dd4 (qrToQ (bk6Spec b1).2.1 : ℝ) (qrToQ (bk6Spec b1).2.2 : ℝ) y = d4y from rfl,
        show lin3Dd5 (qrToQ (bk6Spec b2).2.1 : ℝ) (qrToQ (bk6Spec b2).2.2 : ℝ) y = d5y from rfl,
        hDy, ↓reduceIte, htau, hrho0, hrho1, hrho2]
      ring
    | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ => cases hev
  exact checkPhTree3_single_sound ha hsp symPairs tree hchk

/-- Spec for `evPh3LinearQR` (3D linear guard `c0 + c1*y0 + c2*y1 + c3*y2`). -/
theorem evPh3LinearQR_spec (root : CBox6)
    (ha : (mkSBox56 root).a.a3 = false ∧ (mkSBox56 root).a.a4 = false ∧ (mkSBox56 root).a.a5 =
      false)
    (c0 c1 c2 c3 : OxI.QR) :
    PhDirectSpec root (fun box t s => (evPh3LinearQR c0 c1 c2 c3 box t s).map (j3ToSJet box.a))
      (fun y => (qrToQ c0 : ℝ) + (qrToQ c1 : ℝ) * y 0 + (qrToQ c2 : ℝ) * y 1 + (qrToQ c3 : ℝ) * y 2)
        := by
  refine ⟨fun cur _ _ R hv hsub hev => ?_⟩
  have hb := V2Sound.mkSBox56_ok hv
  have hac := j3_sub_a_false hv hsub ha
  unfold evPh3LinearQR evPh3Linear at hev
  simp only [Option.map_some, Option.some.injEq] at hev
  subst hev
  have hc0 := V2Sound.siMem_packQR56 c0; have hc1 := V2Sound.siMem_packQR56 c1
  have hc2 := V2Sound.siMem_packQR56 c2; have hc3 := V2Sound.siMem_packQR56 c3
  have hvS : V2Sound.siMem (siAddK (siAddK (siPackQR56K c0) (siMul56K (siPackQR56K c1) (mkSBox56
    cur).c.c0))
      (siAddK (siMul56K (siPackQR56K c2) (mkSBox56 cur).c.c1) (siMul56K (siPackQR56K c3) (mkSBox56
        cur).c.c2)))
      ((qrToQ c0 : ℝ) + (qrToQ c1 : ℝ) * V2Sound.boxMidV2 cur 0 +
      (qrToQ c2 : ℝ) * V2Sound.boxMidV2 cur 1 + (qrToQ c3 : ℝ) * V2Sound.boxMidV2 cur 2) := by
    simp only [siAddK_eq, siMul56K_eq, siPackQR56K_eq]
    rw [show (qrToQ c0 : ℝ) + (qrToQ c1 : ℝ) * V2Sound.boxMidV2 cur 0 +
        (qrToQ c2 : ℝ) * V2Sound.boxMidV2 cur 1 + (qrToQ c3 : ℝ) * V2Sound.boxMidV2 cur 2 =
        ((qrToQ c0 : ℝ) + (qrToQ c1 : ℝ) * V2Sound.boxMidV2 cur 0) +
        ((qrToQ c2 : ℝ) * V2Sound.boxMidV2 cur 1 + (qrToQ c3 : ℝ) * V2Sound.boxMidV2 cur 2) by ring]
    exact V2Sound.siMem_add
      (V2Sound.siMem_add hc0 (V2Sound.siMem_mul56 hc1 (hb.c_mem 0)))
      (V2Sound.siMem_add (V2Sound.siMem_mul56 hc2 (hb.c_mem 1)) (V2Sound.siMem_mul56 hc3 (hb.c_mem
        2)))
  exact ⟨_, sActiveEncl_of_eqOn (b := cur) (j3ToSJet_isFull _ _) (j3ToSJet_hess_rows _ hac _)
    (j3_eqOn_lin (mkSBox56 cur).a hac _ _ _ _)
    (j3_lin3_encl (b := cur) _ _ _ _ hvS
      (by rw [siPackQR56K_eq]; exact hc1) (by rw [siPackQR56K_eq]; exact hc2) (by rw
        [siPackQR56K_eq]; exact hc3)),
    fun _ _ => rfl⟩

private lemma j3_c_sub_eq {root cur : CBox6} (i : Fin 6) (hv : boxValidB cur.lo cur.hi = true)
    (hsub : ∀ x, (tBox cur).mem x → (tBox root).mem x) (hai : (mkSBox56 root).a.get i = false) :
    (mkSBox56 cur).c.get i = (mkSBox56 root).c.get i := by
  have hvcur : ∀ j : Fin 6, (V2Sound.qrToQ (cur.lo j) : ℝ) ≤ (V2Sound.qrToQ (cur.hi j) : ℝ) := fun j
    =>
    V2Sound.qrToQ_le_R (List.all_eq_true.mp hv j (List.mem_finRange j))
  have hloM : (tBox cur).mem (fun j => (V2Sound.qrToQ (cur.lo j) : ℝ)) := fun j => ⟨le_rfl, hvcur j⟩
  have hhiM : (tBox cur).mem (fun j => (V2Sound.qrToQ (cur.hi j) : ℝ)) := fun j => ⟨hvcur j, le_rfl⟩
  have hvr := fj_boxValidB_of_mem (hsub _ hloM)
  have hr_eq : (V2Sound.qrToQ (root.lo i) : ℝ) = (V2Sound.qrToQ (root.hi i) : ℝ) := by
    exact_mod_cast (fj_a_false_iff hvr i).mp hai
  have h1 : (V2Sound.qrToQ (root.lo i) : ℝ) ≤ (V2Sound.qrToQ (cur.lo i) : ℝ) ∧ (V2Sound.qrToQ
    (cur.lo i) : ℝ) ≤ (V2Sound.qrToQ (root.hi i) : ℝ) := hsub _ hloM i
  have h2 : (V2Sound.qrToQ (root.lo i) : ℝ) ≤ (V2Sound.qrToQ (cur.hi i) : ℝ) ∧ (V2Sound.qrToQ
    (cur.hi i) : ℝ) ≤ (V2Sound.qrToQ (root.hi i) : ℝ) := hsub _ hhiM i
  have hmid : V2Sound.qrToQ (OxCompact.qrMid (cur.lo i) (cur.hi i)) = V2Sound.qrToQ (OxCompact.qrMid
    (root.lo i) (root.hi i)) := by
    rw [V2Sound.qrMid_toQ_v2, V2Sound.qrMid_toQ_v2]
    have hcl : V2Sound.qrToQ (cur.lo i) = V2Sound.qrToQ (root.lo i) := by exact_mod_cast (by
      linarith [h1.1, h1.2, h2.1, h2.2, hvcur i] : (V2Sound.qrToQ (cur.lo i) : ℝ) = (V2Sound.qrToQ
      (root.lo i) : ℝ))
    have hch : V2Sound.qrToQ (cur.hi i) = V2Sound.qrToQ (root.hi i) := by exact_mod_cast (by
      linarith [h1.1, h1.2, h2.1, h2.2, hvcur i] : (V2Sound.qrToQ (cur.hi i) : ℝ) = (V2Sound.qrToQ
      (root.hi i) : ℝ))
    rw [hcl, hch]
  unfold mkSBox56 mkSBox56K
  fin_cases i <;> exact fj_siPackQR56K_congr hmid

private lemma j3Pre_core_encl {cur : CBox6} {d3 d4 d5 : SI} {s0 s1 s2 s3 : OxI.QR}
    {tags : Nat} {sqrtD invEA2 dih0 dih1 dih2 : J3}
    (hv : boxValidB cur.lo cur.hi = true)
    (hac : (mkSBox56 cur).a.a3 = false ∧ (mkSBox56 cur).a.a4 = false ∧ (mkSBox56 cur).a.a5 = false)
    (hc3e : (mkSBox56 cur).c.c3 = d3) (hc4e : (mkSBox56 cur).c.c4 = d4) (hc5e : (mkSBox56 cur).c.c5
      = d5)
    (hsq : j3Sqrt (mkSBox56 cur).w s0 s1 s2 s3 (mkJ3Pre (mkSBox56 cur) d3 d4 d5).delta = some sqrtD)
    (hinv : j3InvPos (mkSBox56 cur).w (mkJ3EulerA2 (mkJ3Pre (mkSBox56 cur) d3 d4 d5)) = some invEA2)
    (hd0 : j3DihAnalytic (mkSBox56 cur).w (tags % 4) (mkJ3D4_0 (mkJ3Pre (mkSBox56 cur) d3 d4 d5))
      (j3MulAff0 (mkSBox56 cur).w (mkSBox56 cur).c.c0 siOne56 (j3MulK sqrtD phSiTwo)) = some dih0)
    (hd1 : j3DihAnalytic (mkSBox56 cur).w ((tags / 4) % 4) (mkJ3D4_1 (mkJ3Pre (mkSBox56 cur) d3 d4
      d5))
      (j3MulAff1 (mkSBox56 cur).w (mkSBox56 cur).c.c1 siOne56 (j3MulK sqrtD phSiTwo)) = some dih1)
    (hd2 : j3DihAnalytic (mkSBox56 cur).w ((tags / 16) % 4) (mkJ3D4_2 (mkJ3Pre (mkSBox56 cur) d3 d4
      d5))
      (j3MulAff2 (mkSBox56 cur).w (mkSBox56 cur).c.c2 siOne56 (j3MulK sqrtD phSiTwo)) = some dih2) :
    (∀ y, V2Sound.boxMemV2 cur y → 0 < AnalyticTetra56Sound.tDeltaY y) ∧
    V2Sound.SActiveEncl (mkSBox56 cur) cur
      (fun y => Real.arctan (Real.sqrt (AnalyticTetra56Sound.tDeltaY y) *
        (AnalyticTetra56Sound.tEulerA2Y y)⁻¹) * 2)
      (j3ToSJet (mkSBox56 cur).a (j3MulK (j3Atan (mkSBox56 cur).w (j3Mul (mkSBox56 cur).w sqrtD
        invEA2)) phSiTwo)) ∧
    (∃ fD0, V2Sound.SActiveEncl (mkSBox56 cur) cur fD0 (j3ToSJet (mkSBox56 cur).a dih0) ∧
      ∀ y, V2Sound.boxMemV2 cur y → fD0 y = Real.pi / 2 + Real.arctan (-(AnalyticTetra56Sound.tD4_0Y
        y) * (y 0 * (Real.sqrt (AnalyticTetra56Sound.tDeltaY y) * 2))⁻¹)) ∧
    (∃ fD1, V2Sound.SActiveEncl (mkSBox56 cur) cur fD1 (j3ToSJet (mkSBox56 cur).a dih1) ∧
      ∀ y, V2Sound.boxMemV2 cur y → fD1 y = Real.pi / 2 + Real.arctan (-(AnalyticTetra56Sound.tD4_1Y
        y) * (y 1 * (Real.sqrt (AnalyticTetra56Sound.tDeltaY y) * 2))⁻¹)) ∧
    (∃ fD2, V2Sound.SActiveEncl (mkSBox56 cur) cur fD2 (j3ToSJet (mkSBox56 cur).a dih2) ∧
      ∀ y, V2Sound.boxMemV2 cur y → fD2 y = Real.pi / 2 + Real.arctan (-(AnalyticTetra56Sound.tD4_2Y
        y) * (y 2 * (Real.sqrt (AnalyticTetra56Sound.tDeltaY y) * 2))⁻¹)) := by
  have hb := V2Sound.mkSBox56_ok hv
  have haw := fj_w_zero_of_a_false cur
  set box := mkSBox56 cur
  have hDel : V2Sound.SActiveEncl box cur AnalyticTetra56Sound.tDeltaY (j3ToSJet box.a (mkJ3Pre box
    d3 d4 d5).delta) := by
    convert AnalyticTetra56Sound.mkTetraPre56_delta_encl hb using 1
    cases h0 : box.a.a0 <;> cases h1 : box.a.a1 <;> cases h2 : box.a.a2 <;>
      simp [j3ToSJet, mkJ3Pre, mkTetraPre56, h0, h1, h2, hac.1, hac.2.1, hac.2.2, hc3e, hc4e, hc5e]
  have hEA2 : V2Sound.SActiveEncl box cur AnalyticTetra56Sound.tEulerA2Y (j3ToSJet box.a
    (mkJ3EulerA2 (mkJ3Pre box d3 d4 d5))) := by
    convert AnalyticTetra56Sound.mkEulerA2Jet56_encl hb using 1
    cases h0 : box.a.a0 <;> cases h1 : box.a.a1 <;> cases h2 : box.a.a2 <;>
      simp [j3ToSJet, mkJ3EulerA2, mkJ3Pre, mkEulerA2Jet56, mkTetraPre56, h0, h1, h2, hac.1,
        hac.2.1, hac.2.2, hc3e, hc4e, hc5e]
  have hD4_0 : V2Sound.SActiveEncl box cur AnalyticTetra56Sound.tD4_0Y (j3ToSJet box.a (mkJ3D4_0
    (mkJ3Pre box d3 d4 d5))) := by
    convert AnalyticTetra56Sound.mkD4Jet0_encl hb using 1
    cases h0 : box.a.a0 <;> cases h1 : box.a.a1 <;> cases h2 : box.a.a2 <;>
      simp [j3ToSJet, mkJ3D4_0, mkJ3Pre, mkD4Jet0, mkTetraPre56, h0, h1, h2, hac.1, hac.2.1,
        hac.2.2, hc3e, hc4e, hc5e]
  have hD4_1 : V2Sound.SActiveEncl box cur AnalyticTetra56Sound.tD4_1Y (j3ToSJet box.a (mkJ3D4_1
    (mkJ3Pre box d3 d4 d5))) := by
    convert AnalyticTetra56Sound.mkD4Jet1_encl hb using 1
    cases h0 : box.a.a0 <;> cases h1 : box.a.a1 <;> cases h2 : box.a.a2 <;>
      simp [j3ToSJet, mkJ3D4_1, mkJ3Pre, mkD4Jet1, mkTetraPre56, h0, h1, h2, hac.1, hac.2.1,
        hac.2.2, hc3e, hc4e, hc5e]
  have hD4_2 : V2Sound.SActiveEncl box cur AnalyticTetra56Sound.tD4_2Y (j3ToSJet box.a (mkJ3D4_2
    (mkJ3Pre box d3 d4 d5))) := by
    convert AnalyticTetra56Sound.mkD4Jet2_encl hb using 1
    cases h0 : box.a.a0 <;> cases h1 : box.a.a1 <;> cases h2 : box.a.a2 <;>
      simp [j3ToSJet, mkJ3D4_2, mkJ3Pre, mkD4Jet2, mkTetraPre56, h0, h1, h2, hac.1, hac.2.1,
        hac.2.2, hc3e, hc4e, hc5e]
  obtain ⟨Rsq, hRsq, hEqSq⟩ := j3_eqOn_sqrt box hac haw hsq
  obtain ⟨hDelPos, hSD_R⟩ := V2Sound.sActiveEncl_sqrt hb hDel (sSqrtJet56K_eq box s0 s1 s2 s3 _ ▸
    hRsq)
  have hSD := sActiveEncl_of_eqOn (j3ToSJet_isFull _ _) (j3ToSJet_hess_rows _ hac _) hEqSq hSD_R
  have h2SD := sActiveEncl_of_eqOn (j3ToSJet_isFull _ _) (j3ToSJet_hess_rows _ hac _) (j3_eqOn_mulK
    box.a hac sqrtD phSiTwo) (by rw [sMulJetK56K_eq]; exact V2Sound.sActiveEncl_mulK hb hSD
    (V2Sound.sActiveEncl_const 2 fj_siMem_two))
  obtain ⟨Rinv, hRinv, hEqInv⟩ := j3_eqOn_invPos box hac haw hinv
  have hInv := sActiveEncl_of_eqOn (j3ToSJet_isFull _ _) (j3ToSJet_hess_rows _ hac _) hEqInv
    (V2Sound.sActiveEncl_inv hb hEA2 (by rwa [sInvJet56K_eq] at hRinv)).2
  have hProd := sActiveEncl_of_eqOn (j3ToSJet_isFull _ _) (j3ToSJet_hess_rows _ hac _) (j3_eqOn_mul
    box hac haw sqrtD invEA2) (by rw [sMulJetS56K_eq]; exact V2Sound.sActiveEncl_mulS hb hSD hInv)
  obtain ⟨Rat, hRat, hEqAt⟩ := j3_eqOn_atan box hac haw _
  have hAt := sActiveEncl_of_eqOn (j3ToSJet_isFull _ _) (j3ToSJet_hess_rows _ hac _) hEqAt
    (V2Sound.sActiveEncl_atan hb hProd (by rwa [sAtanJet56K_eq] at hRat))
  have hSol := sActiveEncl_of_eqOn (j3ToSJet_isFull _ _) (j3ToSJet_hess_rows _ hac _) (j3_eqOn_mulK
    box.a hac _ phSiTwo) (by rw [sMulJetK56K_eq]; exact V2Sound.sActiveEncl_mulK hb hAt
    (V2Sound.sActiveEncl_const 2 fj_siMem_two))
  have hDihA : ∀ (tag : Nat) {fd4 fDen : (Fin 6 → ℝ) → ℝ} {d4j den res : J3},
      V2Sound.SActiveEncl box cur fd4 (j3ToSJet box.a d4j) → V2Sound.SActiveEncl box cur fDen
        (j3ToSJet box.a den) →
      j3DihAnalytic box.w tag d4j den = some res →
      ∃ f, V2Sound.SActiveEncl box cur f (j3ToSJet box.a res) ∧
        ∀ x, V2Sound.boxMemV2 cur x → f x = Real.pi / 2 + Real.arctan (-(fd4 x) * (fDen x)⁻¹) := by
    intro tag fd4 fDen d4j den res hD4 hDen hdih
    unfold j3DihAnalytic at hdih
    cases hdi : j3InvPos box.w den with
    | none => simp [hdi] at hdih
    | some invDen =>
      simp [hdi] at hdih
      obtain ⟨Ri, hRi, hEqI⟩ := j3_eqOn_invPos box hac haw hdi
      have hInvD := sActiveEncl_of_eqOn (j3ToSJet_isFull _ _) (j3ToSJet_hess_rows _ hac _) hEqI
        (V2Sound.sActiveEncl_inv hb hDen (by rwa [sInvJet56K_eq] at hRi)).2
      have hNegD := sActiveEncl_of_eqOn (j3ToSJet_isFull _ _) (j3ToSJet_hess_rows _ hac _)
        (j3_eqOn_neg box.a hac d4j) (by rw [sSubJet56K_eq]; exact V2Sound.sActiveEncl_sub hb
        (V2Sound.sActiveEncl_const 0 V2Sound.siMem_zero) hD4)
      have hT := sActiveEncl_of_eqOn (j3ToSJet_isFull _ _) (j3ToSJet_hess_rows _ hac _) (j3_eqOn_mul
        box hac haw _ invDen) (by rw [sMulJetS56K_eq]; exact V2Sound.sActiveEncl_mulS hb hNegD
        hInvD)
      by_cases ht0 : Nat.beq tag 0 = true
      · simp [ht0] at hdih; subst hdih
        obtain ⟨Ra, hRa, hEqA⟩ := j3_eqOn_atan box hac haw _
        have hA := sActiveEncl_of_eqOn (j3ToSJet_isFull _ _) (j3ToSJet_hess_rows _ hac _) hEqA
          (V2Sound.sActiveEncl_atan hb hT (by rwa [sAtanJet56K_eq] at hRa))
        exact ⟨_, sActiveEncl_of_eqOn (j3ToSJet_isFull _ _) (j3ToSJet_hess_rows _ hac _)
          (j3_eqOn_addK box.a hac _ phSiPi2) (by rw [sAddJet56K_eq]; exact V2Sound.sActiveEncl_add
          hb hA (V2Sound.sActiveEncl_const _ ph_siMem_pi2)), fun _ _ => by ring⟩
      · have ht0f := Bool.eq_false_iff.mpr ht0
        simp only [ht0f, fj_bool_casesOn_ite] at hdih
        by_cases ht1 : Nat.beq tag 1 = true
        · simp only [ht1, ↓reduceIte, fj_option_casesOn_match] at hdih
          cases h1m : j3InvPos box.w (j3Sub (j3Const siOne56) (j3Mul box.w (j3Neg d4j) invDen)) with
          | none => rw [h1m] at hdih; cases hdih
          | some inv1mt =>
            rw [h1m] at hdih; simp only [Option.some.injEq] at hdih; subst hdih
            have h1c := sActiveEncl_of_eqOn (b := cur) (j3ToSJet_isFull _ _) (j3ToSJet_hess_rows _
              hac _) (j3_eqOn_const box.a hac siOne56) (V2Sound.sActiveEncl_const 1
              V2Sound.siMem_one)
            have h1mt := sActiveEncl_of_eqOn (j3ToSJet_isFull _ _) (j3ToSJet_hess_rows _ hac _)
              (j3_eqOn_sub box.a hac _ _) (by rw [sSubJet56K_eq]; exact V2Sound.sActiveEncl_sub hb
              h1c hT)
            obtain ⟨Ri1, hRi1, hEqI1⟩ := j3_eqOn_invPos box hac haw h1m
            obtain ⟨hpos1, hInv1_R⟩ := V2Sound.sActiveEncl_inv hb h1mt (by rwa [sInvJet56K_eq] at
              hRi1)
            have hInv1 := sActiveEncl_of_eqOn (j3ToSJet_isFull _ _) (j3ToSJet_hess_rows _ hac _)
              hEqI1 hInv1_R
            have htp1 := sActiveEncl_of_eqOn (j3ToSJet_isFull _ _) (j3ToSJet_hess_rows _ hac _)
              (j3_eqOn_addK box.a hac _ siOne56) (by rw [sAddJet56K_eq]; exact
              V2Sound.sActiveEncl_add hb hT (V2Sound.sActiveEncl_const 1 V2Sound.siMem_one))
            have hArg := sActiveEncl_of_eqOn (j3ToSJet_isFull _ _) (j3ToSJet_hess_rows _ hac _)
              (j3_eqOn_mul box hac haw _ inv1mt) (by rw [sMulJetS56K_eq]; exact
              V2Sound.sActiveEncl_mulS hb htp1 hInv1)
            obtain ⟨Ra, hRa, hEqA⟩ := j3_eqOn_atan box hac haw _
            have hA := sActiveEncl_of_eqOn (j3ToSJet_isFull _ _) (j3ToSJet_hess_rows _ hac _) hEqA
              (V2Sound.sActiveEncl_atan hb hArg (by rwa [sAtanJet56K_eq] at hRa))
            refine ⟨_, sActiveEncl_of_eqOn (j3ToSJet_isFull _ _) (j3ToSJet_hess_rows _ hac _)
              (j3_eqOn_addK box.a hac _ phSiPi4) (by rw [sAddJet56K_eq]; exact
              V2Sound.sActiveEncl_add hb hA (V2Sound.sActiveEncl_const _ ph_siMem_pi4)), fun x hx =>
              ?_⟩
            have hp : (0 - fd4 x) * (fDen x)⁻¹ < 1 := by have := hpos1 rfl x hx; linarith
            rw [add_comm (Real.arctan _), fj_arctan_shift_lo hp]; ring
        · have ht1f := Bool.eq_false_iff.mpr ht1
          simp only [ht1f, Bool.false_eq_true, ↓reduceIte, fj_option_casesOn_match] at hdih
          cases h1p : j3InvPos box.w (j3AddK (j3Mul box.w (j3Neg d4j) invDen) siOne56) with
          | none => rw [h1p] at hdih; cases hdih
          | some invtp1 =>
            rw [h1p] at hdih; simp only [Option.some.injEq] at hdih; subst hdih
            have htp1 := sActiveEncl_of_eqOn (j3ToSJet_isFull _ _) (j3ToSJet_hess_rows _ hac _)
              (j3_eqOn_addK box.a hac _ siOne56) (by rw [sAddJet56K_eq]; exact
              V2Sound.sActiveEncl_add hb hT (V2Sound.sActiveEncl_const 1 V2Sound.siMem_one))
            obtain ⟨Ri1, hRi1, hEqI1⟩ := j3_eqOn_invPos box hac haw h1p
            obtain ⟨hpos1, hInv1_R⟩ := V2Sound.sActiveEncl_inv hb htp1 (by rwa [sInvJet56K_eq] at
              hRi1)
            have hInv1 := sActiveEncl_of_eqOn (j3ToSJet_isFull _ _) (j3ToSJet_hess_rows _ hac _)
              hEqI1 hInv1_R
            have htm1 := sActiveEncl_of_eqOn (j3ToSJet_isFull _ _) (j3ToSJet_hess_rows _ hac _)
              (j3_eqOn_addK box.a hac _ (siNegK siOne56)) (by rw [sAddJet56K_eq]; exact
              V2Sound.sActiveEncl_add hb hT (V2Sound.sActiveEncl_const (-1) (by rw [siNegK_eq];
              exact V2Sound.siMem_neg V2Sound.siMem_one)))
            have hArg := sActiveEncl_of_eqOn (j3ToSJet_isFull _ _) (j3ToSJet_hess_rows _ hac _)
              (j3_eqOn_mul box hac haw _ invtp1) (by rw [sMulJetS56K_eq]; exact
              V2Sound.sActiveEncl_mulS hb htm1 hInv1)
            obtain ⟨Ra, hRa, hEqA⟩ := j3_eqOn_atan box hac haw _
            have hA := sActiveEncl_of_eqOn (j3ToSJet_isFull _ _) (j3ToSJet_hess_rows _ hac _) hEqA
              (V2Sound.sActiveEncl_atan hb hArg (by rwa [sAtanJet56K_eq] at hRa))
            refine ⟨_, sActiveEncl_of_eqOn (j3ToSJet_isFull _ _) (j3ToSJet_hess_rows _ hac _)
              (j3_eqOn_addK box.a hac _ phSiThreePi4) (by rw [sAddJet56K_eq]; exact
              V2Sound.sActiveEncl_add hb hA (V2Sound.sActiveEncl_const _ ph_siMem_threePi4)), fun x
              hx => ?_⟩
            have hp : -1 < (0 - fd4 x) * (fDen x)⁻¹ := by have := hpos1 rfl x hx; linarith
            simp only [← sub_eq_add_neg]; rw [add_comm (Real.arctan _), fj_arctan_shift_hi hp]; ring
  have hDen0 := sActiveEncl_of_eqOn (j3ToSJet_isFull _ _) (j3ToSJet_hess_rows _ hac _)
    (j3_eqOn_mulAff0 box hac haw box.c.c0 siOne56 _) (by rw [AnalyticTetra56Sound.tetraMulAff0K_eq];
    exact V2Sound.sActiveEncl_mulS hb (fj_linCoord_encl hb 0) h2SD)
  have hDen1 := sActiveEncl_of_eqOn (j3ToSJet_isFull _ _) (j3ToSJet_hess_rows _ hac _)
    (j3_eqOn_mulAff1 box hac haw box.c.c1 siOne56 _) (by rw [AnalyticTetra56Sound.tetraMulAff1K_eq];
    exact V2Sound.sActiveEncl_mulS hb (fj_linCoord_encl hb 1) h2SD)
  have hDen2 := sActiveEncl_of_eqOn (j3ToSJet_isFull _ _) (j3ToSJet_hess_rows _ hac _)
    (j3_eqOn_mulAff2 box hac haw box.c.c2 siOne56 _) (by rw [AnalyticTetra56Sound.tetraMulAff2K_eq];
    exact V2Sound.sActiveEncl_mulS hb (fj_linCoord_encl hb 2) h2SD)
  exact ⟨hDelPos, hSol, hDihA (tags % 4) hD4_0 hDen0 hd0, hDihA ((tags / 4) % 4) hD4_1 hDen1 hd1,
    hDihA ((tags / 16) % 4) hD4_2 hDen2 hd2⟩

/-- Positivity wrapper for `evPh3Lagrange` (`1BQCutPP_pin`, `1BQCutSP3D`: `d3, d4, d5` pinned). -/
theorem evPh3Lagrange_pos_j3 (d3 d4 d5 : SI) (cDih r1 c0 : OxI.QR) (cHalfSub cTwoDih cR1 c0Eff : SI)
    (hHalf : V2Sound.siMem cHalfSub ((1 / 2 : ℝ) - (qrToQ cDih : ℝ)))
    (hTwo : V2Sound.siMem cTwoDih (2 * (qrToQ cDih : ℝ)))
    (hR1 : V2Sound.siMem cR1 (qrToQ r1 : ℝ))
    (hc0 : V2Sound.siMem c0Eff (-(sol0 * (1 / 2 : ℝ)) - Real.pi * (qrToQ cDih : ℝ) + (qrToQ c0 :
      ℝ)))
    (root : CBox6) (ha : (mkSBox56 root).a.a3 = false ∧ (mkSBox56 root).a.a4 = false ∧ (mkSBox56
      root).a.a5 = false)
    (hd3 : (mkSBox56 root).c.c3 = d3) (hd4 : (mkSBox56 root).c.c4 = d4) (hd5 : (mkSBox56 root).c.c5
      = d5)
    (symPairs : List (Fin 6 × Fin 6)) (tree : LpTreeL2Plus)
    (hpos : ∀ x, (tBox root).mem x → ∀ i : Fin 6, 0 < x i)
    (hu1 : ∀ x, (tBox root).mem x → 0 < upsX (x 0 * x 0) (x 1 * x 1) (x 5 * x 5))
    (hu2 : ∀ x, (tBox root).mem x → 0 < upsX (x 1 * x 1) (x 2 * x 2) (x 3 * x 3))
    (hu3 : ∀ x, (tBox root).mem x → 0 < upsX (x 0 * x 0) (x 2 * x 2) (x 4 * x 4))
    (hea : ∀ x, (tBox root).mem x → 0 < twoEulerAY (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))
    (hchk : checkPhTree3 [evPh3Lagrange d3 d4 d5 cHalfSub cTwoDih cR1 c0Eff] symPairs root tree =
      true) :
    ∀ x, (tBox root).mem x → (∀ p ∈ symPairs, x p.1 ≤ x p.2) →
      0 < lagrangeFGen5 (qrToQ cDih : ℝ) (qrToQ r1 : ℝ) (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) + (qrToQ
        c0 : ℝ) := by
  have hsp : PhDirectSpec root (fun box t s => (evPh3Lagrange d3 d4 d5 cHalfSub cTwoDih cR1 c0Eff
    box t s).map (j3ToSJet box.a))
      (fun y => lagrangeFGen5 (qrToQ cDih : ℝ) (qrToQ r1 : ℝ) (y 0) (y 1) (y 2) (y 3) (y 4) (y 5) +
        (qrToQ c0 : ℝ)) := by
    refine ⟨fun cur tags sqrts R hv hsub hev => ?_⟩
    have hb := V2Sound.mkSBox56_ok hv
    have hac := j3_sub_a_false hv hsub ha
    have hc3e : (mkSBox56 cur).c.c3 = d3 := (j3_c_sub_eq 3 hv hsub ha.1).trans hd3
    have hc4e : (mkSBox56 cur).c.c4 = d4 := (j3_c_sub_eq 4 hv hsub ha.2.1).trans hd4
    have hc5e : (mkSBox56 cur).c.c5 = d5 := (j3_c_sub_eq 5 hv hsub ha.2.2).trans hd5
    have haw := fj_w_zero_of_a_false cur
    set box := mkSBox56 cur
    match sqrts with
    | [s0, s1, s2, s3] =>
      unfold evPh3Lagrange at hev; dsimp only at hev; simp only [fj_option_casesOn_match] at hev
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
      simp only [Option.map_some, Option.some.injEq] at hev; subst hev
      obtain ⟨hDelPos, hSol, ⟨fD0, hD0, hD0Eq⟩, ⟨fD1, hD1, hD1Eq⟩, ⟨fD2, hD2, hD2Eq⟩⟩ :=
        j3Pre_core_encl hv hac hc3e hc4e hc5e hsq hinv hd0 hd1 hd2
      have hw0 := fj_linAff0_encl (b := cur) ((1 / 2 : ℝ) * ((25 / 13 : ℝ) * const1)) (2 * (qrToQ
        cDih : ℝ)) ph_siMem_halfRhoSlope
        (by rw [add_comm]; exact V2Sound.siMem_add (V2Sound.siMem_mul56 (V2Sound.siMem_sub (hb.c_mem
          0) fj_siMem_two) ph_siMem_halfRhoSlope) hTwo)
      have hw1 := fj_linAff1_encl (b := cur) ((1 / 2 : ℝ) * ((25 / 13 : ℝ) * const1)) 0
        ph_siMem_halfRhoSlope
        (by simpa [zero_add] using V2Sound.siMem_mul56 (V2Sound.siMem_sub (hb.c_mem 1) fj_siMem_two)
          ph_siMem_halfRhoSlope)
      have hw2 := fj_linAff2_encl (b := cur) ((1 / 2 : ℝ) * ((25 / 13 : ℝ) * const1)) 0
        ph_siMem_halfRhoSlope
        (by simpa [zero_add] using V2Sound.siMem_mul56 (V2Sound.siMem_sub (hb.c_mem 2) fj_siMem_two)
          ph_siMem_halfRhoSlope)
      have hwd0 := sActiveEncl_of_eqOn (j3ToSJet_isFull _ _) (j3ToSJet_hess_rows _ hac _)
        (j3_eqOn_mulAff0 box hac haw _ _ _) (by rw [AnalyticTetra56Sound.tetraMulAff0K_eq]; exact
        V2Sound.sActiveEncl_mulS hb hw0 hD0)
      have hwd1 := sActiveEncl_of_eqOn (j3ToSJet_isFull _ _) (j3ToSJet_hess_rows _ hac _)
        (j3_eqOn_mulAff1 box hac haw _ _ _) (by rw [AnalyticTetra56Sound.tetraMulAff1K_eq]; exact
        V2Sound.sActiveEncl_mulS hb hw1 hD1)
      have hwd2 := sActiveEncl_of_eqOn (j3ToSJet_isFull _ _) (j3ToSJet_hess_rows _ hac _)
        (j3_eqOn_mulAff2 box hac haw _ _ _) (by rw [AnalyticTetra56Sound.tetraMulAff2K_eq]; exact
        V2Sound.sActiveEncl_mulS hb hw2 hD2)
      have hsK := sActiveEncl_of_eqOn (j3ToSJet_isFull _ _) (j3ToSJet_hess_rows _ hac _)
        (j3_eqOn_mulK box.a hac _ cHalfSub) (by rw [sMulJetK56K_eq]; exact V2Sound.sActiveEncl_mulK
        hb hSol (V2Sound.sActiveEncl_const _ hHalf))
      have mkAdd := fun {fa fb} {u v} hA hB => sActiveEncl_of_eqOn (j3ToSJet_isFull _ _)
        (j3ToSJet_hess_rows _ hac _) (j3_eqOn_add box.a hac u v) (by rw [sAddJet56K_eq]; exact
        V2Sound.sActiveEncl_add hb (fa := fa) (fb := fb) hA hB)
      have hmain := mkAdd hsK (mkAdd (mkAdd hwd0 hwd1) hwd2)
      have hlinM : V2Sound.siMem (siAddK c0Eff (siMul56K cR1 (siSubK (siDblK box.c.c0) (siAddK
        box.c.c1 box.c.c2))))
          ((-(sol0 * (1 / 2 : ℝ)) - Real.pi * (qrToQ cDih : ℝ) + (qrToQ c0 : ℝ)) +
          (2 * (qrToQ r1 : ℝ)) * V2Sound.boxMidV2 cur 0 + (-(qrToQ r1 : ℝ)) * V2Sound.boxMidV2 cur 1
            + (-(qrToQ r1 : ℝ)) * V2Sound.boxMidV2 cur 2) := by
        simp only [siAddK_eq, siSubK_eq, siMul56K_eq, siDblK_eq]
        rw [show (-(sol0 * (1 / 2 : ℝ)) - Real.pi * (qrToQ cDih : ℝ) + (qrToQ c0 : ℝ)) +
            (2 * (qrToQ r1 : ℝ)) * V2Sound.boxMidV2 cur 0 + (-(qrToQ r1 : ℝ)) * V2Sound.boxMidV2 cur
              1 + (-(qrToQ r1 : ℝ)) * V2Sound.boxMidV2 cur 2 =
            (-(sol0 * (1 / 2 : ℝ)) - Real.pi * (qrToQ cDih : ℝ) + (qrToQ c0 : ℝ)) +
            (qrToQ r1 : ℝ) * ((V2Sound.boxMidV2 cur 0 + V2Sound.boxMidV2 cur 0) - (V2Sound.boxMidV2
              cur 1 + V2Sound.boxMidV2 cur 2)) by ring]
        rw [show siDbl box.c.c0 = siAdd box.c.c0 box.c.c0 by cases box.c.c0 <;> rfl]
        exact V2Sound.siMem_add hc0 (V2Sound.siMem_mul56 hR1 (V2Sound.siMem_sub
          (V2Sound.siMem_add (hb.c_mem 0) (hb.c_mem 0)) (V2Sound.siMem_add (hb.c_mem 1) (hb.c_mem
            2))))
      have hlin := j3_lin3_encl _ _ _ _ hlinM
        (g0S := siDblK cR1) (g1S := siNegK cR1) (g2S := siNegK cR1)
        (by rw [siDblK_eq, show siDbl cR1 = siAdd cR1 cR1 by cases cR1 <;> rfl, two_mul]; exact
          V2Sound.siMem_add hR1 hR1)
        (by rw [siNegK_eq]; exact V2Sound.siMem_neg hR1) (by rw [siNegK_eq]; exact V2Sound.siMem_neg
          hR1)
      have hfin := sActiveEncl_of_eqOn (j3ToSJet_isFull _ _) (j3ToSJet_hess_rows _ hac _)
        (j3_eqOn_addLin box.a hac _ _ _ _ _) (by rw [sAddJet56K_eq]; exact V2Sound.sActiveEncl_add
        hb hmain hlin)
      refine ⟨_, by simpa only [← siAddK_eq, ← siMul56K_eq, ← siSubK_eq, show box.c.get 0 = box.c.c0
        from rfl, show box.c.get 1 = box.c.c1 from rfl, show box.c.get 2 = box.c.c2 from rfl] using
        hfin, fun y hy => ?_⟩
      have hys := hsub y hy
      obtain ⟨hd0', hd1', hd2'⟩ := fj_dih_sol_eq (hpos y hys) (hDelPos y hy)
      have hs' := fj_sol_eq_of_geom (hpos y hys) (hu1 y hys) (hu2 y hys) (hu3 y hys) (hea y hys)
        (hDelPos y hy)
      have hsol_def : solY (y 0) (y 1) (y 2) (y 3) (y 4) (y 5) =
          dihY (y 0) (y 1) (y 2) (y 3) (y 4) (y 5) + dihY (y 1) (y 2) (y 0) (y 4) (y 5) (y 3) + dihY
            (y 2) (y 0) (y 1) (y 5) (y 3) (y 4) - Real.pi := by unfold solY; ring
      have htau := taum_eq_rho_dihY (y 0) (y 1) (y 2) (y 3) (y 4) (y 5)
      have hrho0 : rho (y 0) = 1 + (y 0 - 2) * ((25 / 13 : ℝ) * const1) := by rw [fj_rho_eq]
      have hrho1 : rho (y 1) = 1 + (y 1 - 2) * ((25 / 13 : ℝ) * const1) := by rw [fj_rho_eq]
      have hrho2 : rho (y 2) = 1 + (y 2 - 2) * ((25 / 13 : ℝ) * const1) := by rw [fj_rho_eq]
      simp only [hD0Eq y hy, hD1Eq y hy, hD2Eq y hy, hs', hd0', hd1', hd2', hsol_def, lagrangeFGen5,
        htau, hrho0, hrho1, hrho2]
      ring
    | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ => cases hev
  exact checkPhTree3_single_sound ha hsp symPairs tree hchk

/-- Positivity wrapper for `evPh3Euler` (`1AMid`, `1AMidDiag`, `1AMidPro`: `d3, d4, d5` pinned). -/
theorem evPh3Euler_pos_j3 (d3 d4 d5 : SI) (c0 : OxI.QR) (c0Eff : SI)
    (hc0 : V2Sound.siMem c0Eff ((qrToQ c0 : ℝ) - sol0))
    (root : CBox6) (ha : (mkSBox56 root).a.a3 = false ∧ (mkSBox56 root).a.a4 = false ∧ (mkSBox56
      root).a.a5 = false)
    (hd3 : (mkSBox56 root).c.c3 = d3) (hd4 : (mkSBox56 root).c.c4 = d4) (hd5 : (mkSBox56 root).c.c5
      = d5)
    (symPairs : List (Fin 6 × Fin 6)) (tree : LpTreeL2Plus)
    (hpos : ∀ x, (tBox root).mem x → ∀ i : Fin 6, 0 < x i)
    (hu1 : ∀ x, (tBox root).mem x → 0 < upsX (x 0 * x 0) (x 1 * x 1) (x 5 * x 5))
    (hu2 : ∀ x, (tBox root).mem x → 0 < upsX (x 1 * x 1) (x 2 * x 2) (x 3 * x 3))
    (hu3 : ∀ x, (tBox root).mem x → 0 < upsX (x 0 * x 0) (x 2 * x 2) (x 4 * x 4))
    (hea : ∀ x, (tBox root).mem x → 0 < twoEulerAY (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))
    (hchk : checkPhTree3 [evPh3Euler d3 d4 d5 c0Eff] symPairs root tree = true) :
    ∀ x, (tBox root).mem x → (∀ p ∈ symPairs, x p.1 ≤ x p.2) →
      0 < taum (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) + (qrToQ c0 : ℝ) := by
  have hsp : PhDirectSpec root (fun box t s => (evPh3Euler d3 d4 d5 c0Eff box t s).map (j3ToSJet
    box.a))
      (fun y => taum (y 0) (y 1) (y 2) (y 3) (y 4) (y 5) + (qrToQ c0 : ℝ)) := by
    refine ⟨fun cur tags sqrts R hv hsub hev => ?_⟩
    have hb := V2Sound.mkSBox56_ok hv
    have hac := j3_sub_a_false hv hsub ha
    have hc3e : (mkSBox56 cur).c.c3 = d3 := (j3_c_sub_eq 3 hv hsub ha.1).trans hd3
    have hc4e : (mkSBox56 cur).c.c4 = d4 := (j3_c_sub_eq 4 hv hsub ha.2.1).trans hd4
    have hc5e : (mkSBox56 cur).c.c5 = d5 := (j3_c_sub_eq 5 hv hsub ha.2.2).trans hd5
    have haw := fj_w_zero_of_a_false cur
    set box := mkSBox56 cur
    match sqrts with
    | [s0, s1, s2, s3] =>
      unfold evPh3Euler at hev; dsimp only at hev; simp only [fj_option_casesOn_match] at hev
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
      simp only [Option.map_some, Option.some.injEq] at hev; subst hev
      obtain ⟨hDelPos, hSol, ⟨fD0, hD0, hD0Eq⟩, ⟨fD1, hD1, hD1Eq⟩, ⟨fD2, hD2, hD2Eq⟩⟩ :=
        j3Pre_core_encl hv hac hc3e hc4e hc5e hsq hinv hd0 hd1 hd2
      have hw0 := fj_linAff0_encl (b := cur) ((25 / 13 : ℝ) * const1) 0 ph_siMem_rhoSlope
        (by simpa [zero_add] using V2Sound.siMem_mul56 (V2Sound.siMem_sub (hb.c_mem 0) fj_siMem_two)
          ph_siMem_rhoSlope)
      have hw1 := fj_linAff1_encl (b := cur) ((25 / 13 : ℝ) * const1) 0 ph_siMem_rhoSlope
        (by simpa [zero_add] using V2Sound.siMem_mul56 (V2Sound.siMem_sub (hb.c_mem 1) fj_siMem_two)
          ph_siMem_rhoSlope)
      have hw2 := fj_linAff2_encl (b := cur) ((25 / 13 : ℝ) * const1) 0 ph_siMem_rhoSlope
        (by simpa [zero_add] using V2Sound.siMem_mul56 (V2Sound.siMem_sub (hb.c_mem 2) fj_siMem_two)
          ph_siMem_rhoSlope)
      have hwd0 := sActiveEncl_of_eqOn (j3ToSJet_isFull _ _) (j3ToSJet_hess_rows _ hac _)
        (j3_eqOn_mulAff0 box hac haw _ _ _) (by rw [AnalyticTetra56Sound.tetraMulAff0K_eq]; exact
        V2Sound.sActiveEncl_mulS hb hw0 hD0)
      have hwd1 := sActiveEncl_of_eqOn (j3ToSJet_isFull _ _) (j3ToSJet_hess_rows _ hac _)
        (j3_eqOn_mulAff1 box hac haw _ _ _) (by rw [AnalyticTetra56Sound.tetraMulAff1K_eq]; exact
        V2Sound.sActiveEncl_mulS hb hw1 hD1)
      have hwd2 := sActiveEncl_of_eqOn (j3ToSJet_isFull _ _) (j3ToSJet_hess_rows _ hac _)
        (j3_eqOn_mulAff2 box hac haw _ _ _) (by rw [AnalyticTetra56Sound.tetraMulAff2K_eq]; exact
        V2Sound.sActiveEncl_mulS hb hw2 hD2)
      have mkAdd := fun {fa fb} {u v} hA hB => sActiveEncl_of_eqOn (j3ToSJet_isFull _ _)
        (j3ToSJet_hess_rows _ hac _) (j3_eqOn_add box.a hac u v) (by rw [sAddJet56K_eq]; exact
        V2Sound.sActiveEncl_add hb (fa := fa) (fb := fb) hA hB)
      have hmain := mkAdd hSol (mkAdd (mkAdd hwd0 hwd1) hwd2)
      have hfin := sActiveEncl_of_eqOn (j3ToSJet_isFull _ _) (j3ToSJet_hess_rows _ hac _)
        (j3_eqOn_addK box.a hac _ c0Eff) (by rw [sAddJet56K_eq]; exact V2Sound.sActiveEncl_add hb
        hmain (V2Sound.sActiveEncl_const _ hc0))
      refine ⟨_, by simpa only [← siMul56K_eq, ← siSubK_eq, show box.c.get 0 = box.c.c0 from rfl,
        show box.c.get 1 = box.c.c1 from rfl, show box.c.get 2 = box.c.c2 from rfl] using hfin, fun
        y hy => ?_⟩
      have hys := hsub y hy
      obtain ⟨hd0', hd1', hd2'⟩ := fj_dih_sol_eq (hpos y hys) (hDelPos y hy)
      have hs' := fj_sol_eq_of_geom (hpos y hys) (hu1 y hys) (hu2 y hys) (hu3 y hys) (hea y hys)
        (hDelPos y hy)
      have hsol_def : solY (y 0) (y 1) (y 2) (y 3) (y 4) (y 5) =
          dihY (y 0) (y 1) (y 2) (y 3) (y 4) (y 5) + dihY (y 1) (y 2) (y 0) (y 4) (y 5) (y 3) + dihY
            (y 2) (y 0) (y 1) (y 5) (y 3) (y 4) - Real.pi := by unfold solY; ring
      have htau := taum_eq_rho_dihY (y 0) (y 1) (y 2) (y 3) (y 4) (y 5)
      have hrho0 : rho (y 0) = 1 + (y 0 - 2) * ((25 / 13 : ℝ) * const1) := by rw [fj_rho_eq]
      have hrho1 : rho (y 1) = 1 + (y 1 - 2) * ((25 / 13 : ℝ) * const1) := by rw [fj_rho_eq]
      have hrho2 : rho (y 2) = 1 + (y 2 - 2) * ((25 / 13 : ℝ) * const1) := by rw [fj_rho_eq]
      simp only [hD0Eq y hy, hD1Eq y hy, hD2Eq y hy, hs', hd0', hd1', hd2', hsol_def, htau, hrho0,
        hrho1, hrho2]
      ring
    | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ => cases hev
  exact checkPhTree3_single_sound ha hsp symPairs tree hchk

end Kepler.Text.Local.PentHexDirect
