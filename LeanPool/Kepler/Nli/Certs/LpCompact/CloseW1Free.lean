/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
module

public import LeanPool.Kepler.LP.StaticBridge.LpIneqProps
public import LeanPool.Kepler.Nli.Certs.LpCompact.CloseW1Helpers
public import LeanPool.Kepler.Nli.Engines.LpCompact.FlatCoreSound
public import LeanPool.Kepler.Nli.Certs.LpCompact.W2.CloseW2Taum82

/-!
# Close W1Free

Kepler.Nli.LpCompact.CloseW1Free — Direct Cross-Family & Dominance Closures for Wave W1:
  1. `lpW1_2390583444` (`lpIneqStatement_021`) ← inlined `Flat56` proof (detaches `NegCtlFlat56`)
  2. `lpW1_6988401556` (`lpIneqStatement_076`) ← dominance from `W2.lpW2_8248508703` + 7-node
     `AnalyticLp` `monoPin` corner cert (detaches
     `T11Direct`/`Has140`/`BoxBMono`/`T11_7823243247S3`)

Trust: zero `sorry` / `admit` / `axiom` / `native_decide`.
-/

@[expose] public section

namespace Kepler.Nli.LpCompact.CloseW1

open OxI
open Kepler.Text
open Kepler.Nli.Kc
open Kepler.Assembly (lpIneqStatement_021 lpIneqStatement_076)
open Kepler.Nli.Engines.OxCompact (CBox6 tBox qrToQ qrToQ_def vec6 mk2 mkc mks)
open Kepler.Nli.Engines.LpCompact


/-! ## 1. `nliLp_2390583444` (`lpIneqStatement_021`, inlined `Flat56` proof) -/

section Pilot239


private def p239_dualSqrts56 : List QR :=
  [⟨(7678711391893 : Int), 999999999999⟩, ⟨(3839355695947 : Int), 499999999999⟩,
   ⟨(7439515302759 : Int), 999999999999⟩, ⟨(7910678184581 : Int), 999999999999⟩,
   ⟨(188441492097 : Int), 24999999999⟩, ⟨(7537659683881 : Int), 999999999999⟩,
   ⟨(36547362569 : Int), 4999999999⟩, ⟨(3879569518323 : Int), 499999999999⟩]

private def p239_cosElimDag56 : Nat → List QR → List (NNode 6) :=
  mkCosElimAdapter 0 false ⟨(32809221 : Int), 39999999⟩
    (vec6 ⟨(159149 : Int), 999999⟩ ⟨(-6203 : Int), 31249⟩ ⟨(-99653 : Int), 499999⟩
          ⟨(590083 : Int), 999999⟩ ⟨(-888111 : Int), 9999999⟩ ⟨(-440923 : Int), 4999999⟩)
    ⟨(1 : Int), 999999999999⟩

private def p239_rootBox : CBox6 :=
  ⟨vec6 ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩,
   vec6 ⟨(109 : Int), 49⟩ ⟨(109 : Int), 49⟩ ⟨(109 : Int), 49⟩ ⟨(9 : Int), 3⟩ ⟨(9 : Int), 3⟩ ⟨(9 :
     Int), 3⟩⟩

private theorem cosElim_pos_of_treeFlat56 (dihSlot : Fin 3) (negSign : Bool) (Lc0 : OxI.QR)
    (Ly : Fin 6 → OxI.QR) (remQ : OxI.QR)
    (guard : Option LpGuard) (root : CBox6) (symPairs : List (Fin 6 × Fin 6)) (tree : LpTreeL2Plus)
    (hchk : checkLpTreeFlat56 [mkCosElimAdapter dihSlot negSign Lc0 Ly remQ] guard symPairs root
      tree = true) :
    ∀ x, (tBox root).mem x → (∀ p ∈ symPairs, x p.1 ≤ x p.2) → guardActive guard x →
      0 < cosElimTarget dihSlot negSign (qrToQ Lc0 : ℝ) (fun i => (qrToQ (Ly i) : ℝ)) (qrToQ remQ :
        ℝ) x := by
  refine checkLpTreeFlat56_single_sound (mkCosElimAdapter dihSlot negSign Lc0 Ly remQ) _ guard root
    ?_ ?_ symPairs tree hchk
  · intro _ sqrts nd h; unfold mkCosElimAdapter at h
    match sqrts with
    | [u0, u1, u2, u3, v0, v1, v2, v3] =>
      unfold mkCosElimNodes at h
      repeat' (first | rcases List.mem_append.mp h with h | h)
      · exact vocab_lpPrelude nd h
      · simp only [mkc, mk2, List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl |
        rfl <;> simp
      · exact vocab_appendAffine Ly 6 0 _ _ rfl nd h
      · simp only [mkc, mk2, List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with
          rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|hlast
        all_goals (try simp)
        cases negSign <;> simp only [Bool.false_eq_true, ↓reduceIte] at hlast <;>
          subst hlast <;> simp
      · exact vocab_ups _ _ _ _ nd h
      · exact vocab_ups _ _ _ _ nd h
      · simp only [mks, mk2, List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with
        rfl|rfl|rfl <;> simp
      · simp only [mk2, List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with
        rfl|rfl|rfl|rfl|rfl <;> simp
      · exact vocab_d4 _ _ _ _ _ _ _ _ nd h
      · simp only [mk2, List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | hlast
        · simp
        · cases negSign <;> simp only [Bool.false_eq_true, ↓reduceIte] at hlast <;>
            subst hlast <;> simp
    | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _] | [_, _, _, _, _, _] | [_, _,
      _, _, _, _, _] | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ => simp at h
  · intro _ sqrts hne; unfold mkCosElimAdapter at hne ⊢
    match sqrts with
    | [u0, u1, u2, u3, v0, v1, v2, v3] =>
      obtain ⟨ff, fs, hf, hff⟩ := fold_mkCosElimNodes dihSlot negSign Lc0 Ly remQ u0 u1 u2 u3 v0 v1
        v2 v3
      exact ⟨ff, fs, hf, fun x _ => hff x⟩
    | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _] | [_, _, _, _, _, _] | [_, _,
      _, _, _, _, _] | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ => simp at hne

private noncomputable def p239_x0 : CBox6 :=
  ⟨vec6 ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩,
   vec6 ⟨(109 : Int), 49⟩ ⟨(109 : Int), 49⟩ ⟨(109 : Int), 49⟩ ⟨(9 : Int), 3⟩ ⟨(2 : Int), 0⟩ ⟨(9 :
     Int), 3⟩⟩
private noncomputable def p239_t0 : LpTreeL2Plus :=
  .concaveSplit 5 0 [⟨(3824524058931 : Int), 499999999999⟩, ⟨(7649048117863 : Int), 999999999999⟩,
    ⟨(421743301003 : Int), 62499999999⟩, ⟨(8454691996867 : Int), 999999999999⟩, ⟨(3670476808263 :
    Int), 499999999999⟩, ⟨(7340953616527 : Int), 999999999999⟩, ⟨(3438223675097 : Int),
    499999999999⟩, ⟨(7777767792883 : Int), 999999999999⟩] (
   .k2t 0 [⟨(3670476808263 : Int), 499999999999⟩, ⟨(7340953616527 : Int), 999999999999⟩,
     ⟨(3438223675097 : Int), 499999999999⟩, ⟨(7777767792883 : Int), 999999999999⟩, ⟨(3670476808263 :
     Int), 499999999999⟩, ⟨(7340953616527 : Int), 999999999999⟩, ⟨(3438223675097 : Int),
     499999999999⟩, ⟨(7777767792883 : Int), 999999999999⟩]) (
   .concaveSplit 2 0 [⟨(792622979417 : Int), 99999999999⟩, ⟨(7926229794171 : Int), 999999999999⟩,
     ⟨(92412646177 : Int), 12499999999⟩, ⟨(4212885459813 : Int), 499999999999⟩, ⟨(3670476808263 :
     Int), 499999999999⟩, ⟨(7340953616527 : Int), 999999999999⟩, ⟨(3438223675097 : Int),
     499999999999⟩, ⟨(7777767792883 : Int), 999999999999⟩] (
    .quad 0 [⟨(792622979417 : Int), 99999999999⟩, ⟨(7926229794171 : Int), 999999999999⟩,
      ⟨(92412646177 : Int), 12499999999⟩, ⟨(4212885459813 : Int), 499999999999⟩, ⟨(1425612884201 :
      Int), 199999999999⟩, ⟨(3564032210503 : Int), 499999999999⟩, ⟨(6926420012531 : Int),
      999999999999⟩, ⟨(915519922213 : Int), 124999999999⟩]) (
    .bisect 3 ⟨(17 : Int), 7⟩ (
     .monoPin 1 false 0 [⟨(792622979417 : Int), 99999999999⟩, ⟨(7926229794171 : Int), 999999999999⟩,
       ⟨(92412646177 : Int), 12499999999⟩, ⟨(4212885459813 : Int), 499999999999⟩, ⟨(188441492097 :
       Int), 24999999999⟩, ⟨(7537659683881 : Int), 999999999999⟩, ⟨(36547362569 : Int), 4999999999⟩,
       ⟨(3879569518323 : Int), 499999999999⟩] (
      .dualChol 0 p239_dualSqrts56 (vec6Nat 43405 0 0 66468 0 0))) (
     .k2t 0 [⟨(792622979417 : Int), 99999999999⟩, ⟨(7926229794171 : Int), 999999999999⟩,
       ⟨(92412646177 : Int), 12499999999⟩, ⟨(4212885459813 : Int), 499999999999⟩, ⟨(188441492097 :
       Int), 24999999999⟩, ⟨(7537659683881 : Int), 999999999999⟩, ⟨(36547362569 : Int), 4999999999⟩,
       ⟨(3879569518323 : Int), 499999999999⟩])))
private theorem p239_h0 : checkLpTreeFlat56 [p239_cosElimDag56] none [] p239_x0 p239_t0 = true := by
  decide +kernel

private noncomputable def p239_x1 : CBox6 :=
  ⟨vec6 ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(9 : Int), 3⟩ ⟨(2 : Int), 0⟩,
   vec6 ⟨(109 : Int), 49⟩ ⟨(109 : Int), 49⟩ ⟨(109 : Int), 49⟩ ⟨(9 : Int), 3⟩ ⟨(9 : Int), 3⟩ ⟨(2 :
     Int), 0⟩⟩
private noncomputable def p239_t1 : LpTreeL2Plus :=
  .concaveSplit 1 0 [⟨(3670476808263 : Int), 499999999999⟩, ⟨(7340953616527 : Int), 999999999999⟩,
    ⟨(3438223675097 : Int), 499999999999⟩, ⟨(7777767792883 : Int), 999999999999⟩, ⟨(792622979417 :
    Int), 99999999999⟩, ⟨(7926229794171 : Int), 999999999999⟩, ⟨(92412646177 : Int), 12499999999⟩,
    ⟨(4212885459813 : Int), 499999999999⟩] (
   .quad 0 [⟨(1425612884201 : Int), 199999999999⟩, ⟨(3564032210503 : Int), 499999999999⟩,
     ⟨(6926420012531 : Int), 999999999999⟩, ⟨(915519922213 : Int), 124999999999⟩, ⟨(792622979417 :
     Int), 99999999999⟩, ⟨(7926229794171 : Int), 999999999999⟩, ⟨(92412646177 : Int), 12499999999⟩,
     ⟨(4212885459813 : Int), 499999999999⟩]) (
   .bisect 3 ⟨(17 : Int), 7⟩ (
    .monoPin 2 false 0 [⟨(188441492097 : Int), 24999999999⟩, ⟨(7537659683881 : Int), 999999999999⟩,
      ⟨(36547362569 : Int), 4999999999⟩, ⟨(3879569518323 : Int), 499999999999⟩, ⟨(792622979417 :
      Int), 99999999999⟩, ⟨(7926229794171 : Int), 999999999999⟩, ⟨(92412646177 : Int), 12499999999⟩,
      ⟨(4212885459813 : Int), 499999999999⟩] (
     .dualChol 0 [⟨(188441492097 : Int), 24999999999⟩, ⟨(7537659683881 : Int), 999999999999⟩,
       ⟨(36547362569 : Int), 4999999999⟩, ⟨(3879569518323 : Int), 499999999999⟩, ⟨(7678711391893 :
       Int), 999999999999⟩, ⟨(3839355695947 : Int), 499999999999⟩, ⟨(7439515302759 : Int),
       999999999999⟩, ⟨(7910678184581 : Int), 999999999999⟩] (vec6Nat 43410 0 0 66470 0 0))) (
    .k2t 0 [⟨(188441492097 : Int), 24999999999⟩, ⟨(7537659683881 : Int), 999999999999⟩,
      ⟨(36547362569 : Int), 4999999999⟩, ⟨(3879569518323 : Int), 499999999999⟩, ⟨(792622979417 :
      Int), 99999999999⟩, ⟨(7926229794171 : Int), 999999999999⟩, ⟨(92412646177 : Int), 12499999999⟩,
      ⟨(4212885459813 : Int), 499999999999⟩]))
private theorem p239_h1 : checkLpTreeFlat56 [p239_cosElimDag56] none [] p239_x1 p239_t1 = true := by
  decide +kernel

private noncomputable def p239_x2 : CBox6 :=
  ⟨vec6 ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(9 : Int), 3⟩ ⟨(9 : Int), 3⟩,
   vec6 ⟨(109 : Int), 49⟩ ⟨(2 : Int), 0⟩ ⟨(109 : Int), 49⟩ ⟨(9 : Int), 3⟩ ⟨(9 : Int), 3⟩ ⟨(9 : Int),
     3⟩⟩
private noncomputable def p239_t2 : LpTreeL2Plus :=
  .concaveSplit 2 0 [⟨(7678711391893 : Int), 999999999999⟩, ⟨(3839355695947 : Int), 499999999999⟩,
    ⟨(7439515302759 : Int), 999999999999⟩, ⟨(7910678184581 : Int), 999999999999⟩, ⟨(792622979417 :
    Int), 99999999999⟩, ⟨(7926229794171 : Int), 999999999999⟩, ⟨(92412646177 : Int), 12499999999⟩,
    ⟨(4212885459813 : Int), 499999999999⟩] (
   .quad 0 [⟨(7678711391893 : Int), 999999999999⟩, ⟨(3839355695947 : Int), 499999999999⟩,
     ⟨(7439515302759 : Int), 999999999999⟩, ⟨(7910678184581 : Int), 999999999999⟩, ⟨(7678711391893 :
     Int), 999999999999⟩, ⟨(3839355695947 : Int), 499999999999⟩, ⟨(7439515302759 : Int),
     999999999999⟩, ⟨(7910678184581 : Int), 999999999999⟩]) (
   .bisect 3 ⟨(17 : Int), 7⟩ (
    .monoPin 3 false 0 [⟨(7678711391893 : Int), 999999999999⟩, ⟨(3839355695947 : Int),
      499999999999⟩, ⟨(7439515302759 : Int), 999999999999⟩, ⟨(7910678184581 : Int), 999999999999⟩,
      ⟨(4079475142711 : Int), 499999999999⟩, ⟨(8158950285423 : Int), 999999999999⟩, ⟨(7899261495861
      : Int), 999999999999⟩, ⟨(1051328083753 : Int), 124999999999⟩] (
     .quad 0 [⟨(7678711391893 : Int), 999999999999⟩, ⟨(3839355695947 : Int), 499999999999⟩,
       ⟨(7439515302759 : Int), 999999999999⟩, ⟨(7910678184581 : Int), 999999999999⟩, ⟨(4079475142711
       : Int), 499999999999⟩, ⟨(8158950285423 : Int), 999999999999⟩, ⟨(7899261495861 : Int),
       999999999999⟩, ⟨(1051328083753 : Int), 124999999999⟩])) (
    .quad 0 [⟨(7678711391893 : Int), 999999999999⟩, ⟨(3839355695947 : Int), 499999999999⟩,
      ⟨(7439515302759 : Int), 999999999999⟩, ⟨(7910678184581 : Int), 999999999999⟩, ⟨(4079475142711
      : Int), 499999999999⟩, ⟨(8158950285423 : Int), 999999999999⟩, ⟨(7899261495861 : Int),
      999999999999⟩, ⟨(1051328083753 : Int), 124999999999⟩]))
private theorem p239_h2 : checkLpTreeFlat56 [p239_cosElimDag56] none [] p239_x2 p239_t2 = true := by
  decide +kernel

private noncomputable def p239_x3 : CBox6 :=
  ⟨vec6 ⟨(2 : Int), 0⟩ ⟨(109 : Int), 49⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(9 : Int), 3⟩ ⟨(9 : Int),
      3⟩,
   vec6 ⟨(109 : Int), 49⟩ ⟨(109 : Int), 49⟩ ⟨(109 : Int), 49⟩ ⟨(9 : Int), 3⟩ ⟨(9 : Int), 3⟩ ⟨(9 :
     Int), 3⟩⟩
private noncomputable def p239_t3 : LpTreeL2Plus :=
  .concaveSplit 2 0 [⟨(4079475142711 : Int), 499999999999⟩, ⟨(8158950285423 : Int), 999999999999⟩,
    ⟨(7899261495861 : Int), 999999999999⟩, ⟨(1051328083753 : Int), 124999999999⟩, ⟨(792622979417 :
    Int), 99999999999⟩, ⟨(7926229794171 : Int), 999999999999⟩, ⟨(92412646177 : Int), 12499999999⟩,
    ⟨(4212885459813 : Int), 499999999999⟩] (
   .bisect 3 ⟨(17 : Int), 7⟩ (
    .monoPin 3 false 0 [⟨(4079475142711 : Int), 499999999999⟩, ⟨(8158950285423 : Int),
      999999999999⟩, ⟨(7899261495861 : Int), 999999999999⟩, ⟨(1051328083753 : Int), 124999999999⟩,
      ⟨(7678711391893 : Int), 999999999999⟩, ⟨(3839355695947 : Int), 499999999999⟩, ⟨(7439515302759
      : Int), 999999999999⟩, ⟨(7910678184581 : Int), 999999999999⟩] (
     .quad 0 [⟨(4079475142711 : Int), 499999999999⟩, ⟨(8158950285423 : Int), 999999999999⟩,
       ⟨(7899261495861 : Int), 999999999999⟩, ⟨(1051328083753 : Int), 124999999999⟩, ⟨(7678711391893
       : Int), 999999999999⟩, ⟨(3839355695947 : Int), 499999999999⟩, ⟨(7439515302759 : Int),
       999999999999⟩, ⟨(7910678184581 : Int), 999999999999⟩])) (
    .quad 0 [⟨(4079475142711 : Int), 499999999999⟩, ⟨(8158950285423 : Int), 999999999999⟩,
      ⟨(7899261495861 : Int), 999999999999⟩, ⟨(1051328083753 : Int), 124999999999⟩, ⟨(7678711391893
      : Int), 999999999999⟩, ⟨(3839355695947 : Int), 499999999999⟩, ⟨(7439515302759 : Int),
      999999999999⟩, ⟨(7910678184581 : Int), 999999999999⟩])) (
   .quad 0 [⟨(4079475142711 : Int), 499999999999⟩, ⟨(8158950285423 : Int), 999999999999⟩,
     ⟨(7899261495861 : Int), 999999999999⟩, ⟨(1051328083753 : Int), 124999999999⟩, ⟨(4079475142711 :
     Int), 499999999999⟩, ⟨(8158950285423 : Int), 999999999999⟩, ⟨(7899261495861 : Int),
     999999999999⟩, ⟨(1051328083753 : Int), 124999999999⟩])
private theorem p239_h3 : checkLpTreeFlat56 [p239_cosElimDag56] none [] p239_x3 p239_t3 = true := by
  decide +kernel

private noncomputable def p239_x4 : CBox6 :=
  ⟨vec6 ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(9 : Int), 3⟩ ⟨(9 : Int), 3⟩,
   vec6 ⟨(109 : Int), 49⟩ ⟨(109 : Int), 49⟩ ⟨(109 : Int), 49⟩ ⟨(9 : Int), 3⟩ ⟨(9 : Int), 3⟩ ⟨(9 :
     Int), 3⟩⟩
private noncomputable def p239_t4 : LpTreeL2Plus :=
  .concaveSplit 1 0 [⟨(792622979417 : Int), 99999999999⟩, ⟨(7926229794171 : Int), 999999999999⟩,
    ⟨(92412646177 : Int), 12499999999⟩, ⟨(4212885459813 : Int), 499999999999⟩, ⟨(792622979417 :
    Int), 99999999999⟩, ⟨(7926229794171 : Int), 999999999999⟩, ⟨(92412646177 : Int), 12499999999⟩,
    ⟨(4212885459813 : Int), 499999999999⟩] p239_t2 p239_t3
private theorem p239_h4 : checkLpTreeFlat56 [p239_cosElimDag56] none [] p239_x4 p239_t4 = true :=
  checkLpTreeFlat56_concaveSplit_eq p239_x2 p239_x3 (by decide +kernel) p239_h2 p239_h3

private noncomputable def p239_x5 : CBox6 :=
  ⟨vec6 ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(9 : Int), 3⟩ ⟨(2 : Int), 0⟩,
   vec6 ⟨(109 : Int), 49⟩ ⟨(109 : Int), 49⟩ ⟨(109 : Int), 49⟩ ⟨(9 : Int), 3⟩ ⟨(9 : Int), 3⟩ ⟨(9 :
     Int), 3⟩⟩
private noncomputable def p239_t5 : LpTreeL2Plus :=
  .concaveSplit 5 0 [⟨(3824524058931 : Int), 499999999999⟩, ⟨(7649048117863 : Int), 999999999999⟩,
    ⟨(421743301003 : Int), 62499999999⟩, ⟨(8454691996867 : Int), 999999999999⟩, ⟨(792622979417 :
    Int), 99999999999⟩, ⟨(7926229794171 : Int), 999999999999⟩, ⟨(92412646177 : Int), 12499999999⟩,
    ⟨(4212885459813 : Int), 499999999999⟩] p239_t1 p239_t4
private theorem p239_h5 : checkLpTreeFlat56 [p239_cosElimDag56] none [] p239_x5 p239_t5 = true :=
  checkLpTreeFlat56_concaveSplit_eq p239_x1 p239_x4 (by decide +kernel) p239_h1 p239_h4

private noncomputable def p239_tree : LpTreeL2Plus :=
  .concaveSplit 4 0 [⟨(3824524058931 : Int), 499999999999⟩, ⟨(7649048117863 : Int), 999999999999⟩,
    ⟨(421743301003 : Int), 62499999999⟩, ⟨(8454691996867 : Int), 999999999999⟩, ⟨(3824524058931 :
    Int), 499999999999⟩, ⟨(7649048117863 : Int), 999999999999⟩, ⟨(421743301003 : Int), 62499999999⟩,
    ⟨(8454691996867 : Int), 999999999999⟩] p239_t0 p239_t5
private theorem p239_cert : checkLpTreeFlat56 [p239_cosElimDag56] none [] p239_rootBox p239_tree =
    true :=
  checkLpTreeFlat56_concaveSplit_eq p239_x0 p239_x5 (by decide +kernel) p239_h0 p239_h5

/-- 1. `nliLp_2390583444` (`lpIneqStatement_021`): inlined `Flat56` proof (detaches `NegCtlFlat56`).
-/
theorem lpW1_2390583444 : lpIneqStatement_021 := by
  intro y1 y2 y3 y4 y5 y6 hy1 hy2 hy3 hy4 hy5 hy6
  have h1 : (2 : ℝ) ≤ y1 ∧ y1 ≤ 109 / 50 := ⟨hy1.1, by linarith [hy1.2, (show (2.18 : ℝ) = 109 / 50
    by norm_num)]⟩
  have h2 : (2 : ℝ) ≤ y2 ∧ y2 ≤ 109 / 50 := ⟨hy2.1, by linarith [hy2.2, (show (2.18 : ℝ) = 109 / 50
    by norm_num)]⟩
  have h3 : (2 : ℝ) ≤ y3 ∧ y3 ≤ 109 / 50 := ⟨hy3.1, by linarith [hy3.2, (show (2.18 : ℝ) = 109 / 50
    by norm_num)]⟩
  have h4 : (2 : ℝ) ≤ y4 ∧ y4 ≤ 9 / 4 := ⟨hy4.1, by linarith [hy4.2, (show (2.25 : ℝ) = 9 / 4 by
    norm_num)]⟩
  have h5 : (2 : ℝ) ≤ y5 ∧ y5 ≤ 9 / 4 := ⟨hy5.1, by linarith [hy5.2, (show (2.25 : ℝ) = 9 / 4 by
    norm_num)]⟩
  have h6 : (2 : ℝ) ≤ y6 ∧ y6 ≤ 9 / 4 := ⟨hy6.1, by linarith [hy6.2, (show (2.25 : ℝ) = 9 / 4 by
    norm_num)]⟩
  set x : Fin 6 → ℝ := vec6 y1 y2 y3 y4 y5 y6
  have hxmem : (tBox p239_rootBox).mem x := by
    intro i
    fin_cases i <;>
      (dsimp [x, p239_rootBox, tBox, vec6]; simp only [qrToQ_def]; norm_num)
    · exact h1
    · exact h2
    · exact h3
    · exact h4
    · exact h5
    · exact h6
  have hpos_cert := cosElim_pos_of_treeFlat56 0 false
    ⟨(32809221 : Int), 39999999⟩
    (vec6 ⟨(159149 : Int), 999999⟩ ⟨(-6203 : Int), 31249⟩ ⟨(-99653 : Int), 499999⟩
          ⟨(590083 : Int), 999999⟩ ⟨(-888111 : Int), 9999999⟩ ⟨(-440923 : Int), 4999999⟩)
    ⟨(1 : Int), 999999999999⟩
    none p239_rootBox [] p239_tree p239_cert x hxmem (fun _ h => by cases h) trivial
  have hLc_cast : (qrToQ ⟨(32809221 : Int), 39999999⟩ : ℝ) = 32809221 / 40000000 := by
    simp only [qrToQ_def]; norm_num
  have hRm_cast : (qrToQ ⟨(1 : Int), 999999999999⟩ : ℝ) = 1 / 1000000000000 := by
    simp only [qrToQ_def]; norm_num
  have hLy_cast : (fun i : Fin 6 => (qrToQ (vec6 ⟨(159149 : Int), 999999⟩ ⟨(-6203 : Int), 31249⟩
      ⟨(-99653 : Int), 499999⟩ ⟨(590083 : Int), 999999⟩ ⟨(-888111 : Int), 9999999⟩ ⟨(-440923 : Int),
        4999999⟩ i) : ℝ)) =
      vec6 (159149 / 1000000) (-(6203 / 31250)) (-(99653 / 500000))
           (590083 / 1000000) (-(888111 / 10000000)) (-(440923 / 5000000)) := by
    funext i
    fin_cases i <;>
      (dsimp [vec6]; simp only [qrToQ_def]; norm_num)
  rw [hLc_cast, hLy_cast, hRm_cast] at hpos_cert
  set L : ℝ := 32809221 / 40000000 +
    (y1 * (159149 / 1000000) + y2 * -(6203 / 31250) + y3 * -(99653 / 500000) +
     y4 * (590083 / 1000000) + y5 * -(888111 / 10000000) + y6 * -(440923 / 5000000))
  have hpi_lo : (3.141592 : ℝ) < Real.pi := Real.pi_gt_d6
  have hpi_hi : Real.pi < (3.141593 : ℝ) := Real.pi_lt_d6
  have hL_lo : (105 / 100 : ℝ) ≤ L := by dsimp only [L]; linarith
  have hL_hi : L ≤ (135 / 100 : ℝ) := by dsimp only [L]; linarith
  have hL_abs : |L - Real.pi / 2| ≤ 53 / 100 := by
    rw [abs_le]; constructor <;> linarith
  have hrem_ok : |L - Real.pi / 2| ^ 13 / 6227020800 ≤ 1 / 1000000000000 := by
    have hpow : |L - Real.pi / 2| ^ 13 ≤ (53 / 100 : ℝ) ^ 13 :=
      pow_le_pow_left₀ (abs_nonneg _) hL_abs 13
    have hnum : (53 / 100 : ℝ) ^ 13 / 6227020800 ≤ 1 / 1000000000000 := by norm_num
    linarith
  have hcert_eq : (negSinPoly11 (L - Real.pi / 2) - 1 / 1000000000000) *
      (Real.sqrt (upsX (y1 * y1) (y2 * y2) (y6 * y6)) * Real.sqrt (upsX (y1 * y1) (y3 * y3) (y5 *
        y5))) -
      deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) =
      cosElimTarget 0 false (32809221 / 40000000)
        (vec6 (159149 / 1000000) (-(6203 / 31250)) (-(99653 / 500000))
              (590083 / 1000000) (-(888111 / 10000000)) (-(440923 / 5000000)))
        (1 / 1000000000000) x := by
    unfold cosElimTarget
    simp only [Bool.false_eq_true, ↓reduceIte, Fin.val_zero, Fin.sum_univ_six, x, vec6, L]
  have hD : 0 < deltaY y1 y2 y3 y4 y5 y6 :=
    deltaY_pos_252_30_4 ⟨h1.1, by linarith [h1.2]⟩ ⟨h2.1, by linarith [h2.2]⟩
      ⟨h3.1, by linarith [h3.2]⟩ ⟨h4.1, by linarith [h4.2]⟩
      ⟨h5.1, by linarith [h5.2]⟩ ⟨h6.1, by linarith [h6.2]⟩
  have hgt := dihY_gt_of_cosElim (y1 := y1) (y2 := y2) (y3 := y3) (y4 := y4) (y5 := y5) (y6 := y6)
    (L := L) (rem := 1 / 1000000000000)
    (by linarith) hD
    (upsX_pos_tri (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by
      linarith))
    (upsX_pos_tri (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by
      linarith))
    (by linarith) (by linarith) hrem_ok (by rw [hcert_eq]; exact hpos_cert)
  have hf1 : (0.0012 : ℝ) = 3 / 2500 := by norm_num
  have hf2 : (1.08627 : ℝ) = 108627 / 100000 := by norm_num
  have hf3 : (0.159149 : ℝ) = 159149 / 1000000 := by norm_num
  have hf4 : (0.198496 : ℝ) = 6203 / 31250 := by norm_num
  have hf5 : (2.1 : ℝ) = 21 / 10 := by norm_num
  have hf6 : (0.199306 : ℝ) = 99653 / 500000 := by norm_num
  have hf7 : (0.590083 : ℝ) = 590083 / 1000000 := by norm_num
  have hf8 : (0.0888111 : ℝ) = 888111 / 10000000 := by norm_num
  have hf9 : (2.25 : ℝ) = 9 / 4 := by norm_num
  have hf10 : (0.0881846 : ℝ) = 440923 / 5000000 := by norm_num
  rw [hf1, hf2, hf3, hf4, hf5, hf6, hf7, hf8, hf9, hf10]
  dsimp only [L] at hgt
  linarith

end Pilot239

/-! ## 2. `nliLp_6988401556` (`lpIneqStatement_076`): `8248508703` Dominance + 7-Node Corner Cert -/

private def corner6988_box : CBox6 :=
  ⟨vec6 ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩,
   vec6 ⟨(323 : Int), 159⟩ ⟨(233 : Int), 114⟩ ⟨(233 : Int), 114⟩ ⟨(257 : Int), 99⟩ ⟨(533 : Int),
     264⟩ ⟨(533 : Int), 264⟩⟩

private def corner6988_tree : LpTreeL2Plus :=
  .monoPin 4 false 0 [⟨(12139478636696 : Int), 999999999999⟩, ⟨(12139678636696 : Int),
    999999999999⟩, ⟨(9938860245434 : Int), 999999999999⟩, ⟨(14329898235868 : Int), 999999999999⟩] (
   .monoPin 5 false 0 [⟨(12114766084698 : Int), 999999999999⟩, ⟨(12114966084698 : Int),
     999999999999⟩, ⟨(9938860245434 : Int), 999999999999⟩, ⟨(14281102819431 : Int), 999999999999⟩] (
    .monoPin 3 false 0 [⟨(12090037624894 : Int), 999999999999⟩, ⟨(12090237624894 : Int),
      999999999999⟩, ⟨(9938860245434 : Int), 999999999999⟩, ⟨(14232269509531 : Int), 999999999999⟩]
      (
     .monoPin 0 false 0 [⟨(12106117330624 : Int), 999999999999⟩, ⟨(12106317330624 : Int),
       999999999999⟩, ⟨(9979519162304 : Int), 999999999999⟩, ⟨(14232269509531 : Int), 999999999999⟩]
       (
      .monoPin 1 false 0 [⟨(12089181405878 : Int), 999999999999⟩, ⟨(12089381405878 : Int),
        999999999999⟩, ⟨(9979519162304 : Int), 999999999999⟩, ⟨(14197319579523 : Int),
        999999999999⟩] (
       .monoPin 2 false 0 [⟨(12034331530675 : Int), 999999999999⟩, ⟨(12034531530675 : Int),
         999999999999⟩, ⟨(9979519162304 : Int), 999999999999⟩, ⟨(14088533567413 : Int),
         999999999999⟩] (
        .k2t 0 [⟨(11979419162304 : Int), 999999999999⟩, ⟨(11979619162304 : Int), 999999999999⟩,
          ⟨(11978519162304 : Int), 999999999999⟩, ⟨(11980519162304 : Int), 999999999999⟩]))))))

private theorem corner6988_cert :
    checkLpTreeAnalytic [.eulerTaum0 ⟨(-103 : Int), 999⟩ (fun _ => ⟨(0 : Int), 0⟩)] none []
      corner6988_box corner6988_tree = true := by
  decide +kernel

/-- 2. `nliLp_6988401556` (`lpIneqStatement_076`): `8248508703` dominance + 7-node corner `monoPin`.
-/
theorem lpW1_6988401556 : lpIneqStatement_076 := by
  intro y1 y2 y3 y4 y5 y6 hy1 hy2 hy3 hy4 hy5 hy6
  have h82 := Kepler.Nli.LpCompact.W2.lpW2_8248508703 y1 y2 y3 y4 y5 y6 hy1 hy2 hy3 hy4 hy5 hy6
  have hfl0 : (2.0 : ℝ) = 2 := by norm_num
  have hfl1 : (2.52 : ℝ) = 63 / 25 := by norm_num
  have hfl2 : (0.1 : ℝ) = 1 / 10 := by norm_num
  have hfl3 : (0.265 : ℝ) = 53 / 200 := by norm_num
  have hfl4 : (4.0 : ℝ) = 4 := by norm_num
  have hfl5 : (0.06 : ℝ) = 3 / 50 := by norm_num
  have hfl6 : (0.16 : ℝ) = 4 / 25 := by norm_num
  have hfl7 : (0.115 : ℝ) = 23 / 200 := by norm_num
  have hfl8 : (0.0 : ℝ) = 0 := by norm_num
  have hfl9 : (0.103 : ℝ) = 103 / 1000 := by norm_num
  simp only [hfl0, hfl1, hfl2, hfl3, hfl4, hfl5, hfl6, hfl7, hfl8, hfl9]
    at hy1 hy2 hy3 hy4 hy5 hy6 h82 ⊢
  by_cases hlin : (3 / 1000 : ℝ) ≤
      (53 / 200 : ℝ) * (y5 + y6 - 4) + (3 / 50 : ℝ) * (y4 - 63 / 25) +
      (4 / 25 : ℝ) * (y1 - 2) + (23 / 200 : ℝ) * (y2 + y3 - 4)
  · linarith
  · have hmem : (tBox corner6988_box).mem (vec6 y1 y2 y3 y4 y5 y6) := by
      intro i
      fin_cases i <;> (dsimp [corner6988_box, tBox, vec6]; simp only [qrToQ_def]; norm_num)
      · exact ⟨hy1.1, by linarith⟩
      · exact ⟨hy2.1, by linarith⟩
      · exact ⟨hy3.1, by linarith⟩
      · exact ⟨hy4.1, by linarith⟩
      · exact ⟨hy5.1, by linarith⟩
      · exact ⟨hy6.1, by linarith⟩
    have hbox : ∀ x, (tBox corner6988_box).mem x →
        (2 ≤ x 0 ∧ x 0 ≤ 323 / 160) ∧ (2 ≤ x 1 ∧ x 1 ≤ 233 / 115) ∧
        (2 ≤ x 2 ∧ x 2 ≤ 233 / 115) ∧ (63 / 25 ≤ x 3 ∧ x 3 ≤ 257 / 100) ∧
        (2 ≤ x 4 ∧ x 4 ≤ 533 / 265) ∧ (2 ≤ x 5 ∧ x 5 ≤ 533 / 265) := fun x hx => by
      have h0 := hx 0; have h1 := hx 1; have h2 := hx 2; have h3 := hx 3; have h4 := hx 4; have h5
        := hx 5
      dsimp [corner6988_box, tBox, vec6] at h0 h1 h2 h3 h4 h5
      simp only [qrToQ_def] at h0 h1 h2 h3 h4 h5
      norm_num at h0 h1 h2 h3 h4 h5
      exact ⟨h0, h1, h2, h3, h4, h5⟩
    have hp := eulerTaum0_pos_of_analytic ⟨(-103 : Int), 999⟩ (fun _ => ⟨(0 : Int), 0⟩) none
      corner6988_box
      (fun x hx => by obtain ⟨h0, h1, h2, _, _, _⟩ := hbox x hx; exact ⟨by linarith, by linarith, by
        linarith⟩)
      (fun x hx => by
        obtain ⟨h0, h1, _, _, _, h5⟩ := hbox x hx
        exact upsX_pos_tri (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
          (by linarith))
      (fun x hx => by
        obtain ⟨_, h1, h2, h3, _, _⟩ := hbox x hx
        exact upsX_pos_tri (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
          (by linarith))
      (fun x hx => by
        obtain ⟨h0, _, h2, _, h4, _⟩ := hbox x hx
        exact upsX_pos_tri (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
          (by linarith))
      (fun x hx => by
        obtain ⟨h0, h1, h2, h3, h4, h5⟩ := hbox x hx
        exact twoEulerAY_pos_wide ⟨h0.1, by linarith [h0.2]⟩ ⟨h1.1, by linarith [h1.2]⟩
          ⟨h2.1, by linarith [h2.2]⟩ ⟨by linarith [h3.1], by linarith [h3.2]⟩
          ⟨h4.1, by linarith [h4.2]⟩ ⟨h5.1, by linarith [h5.2]⟩)
      [] corner6988_tree corner6988_cert _ hmem (fun _ h => by cases h) trivial
    unfold eulerTaumTarget at hp
    simp only [Fin.sum_univ_six, vec6, qrToQ_def] at hp
    norm_num at hp
    linarith

end Kepler.Nli.LpCompact.CloseW1
