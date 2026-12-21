/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
module

public meta import Lean.Elab.Term
public import LeanPool.Kepler.Nli.Engines.LpCompact.BridgesL2Plus
public import LeanPool.Kepler.Nli.Engines.LpCompact.FlatCoreSound

/-!
# Flat56Bridge

Kepler.Nli.LpCompact.Flat56Bridge — Pure `FlatCore` (`flat56`) Bridge (`CheckLpTreeOK`) for
ALL Wave W1, W2, and W3 LP Compact Shards (373 / 373 pure `flat56`, 0 `CoreL2Plus` shards).

Zero modifications to landed engine files (`FlatCore`, `FlatCoreSound`, `BridgesL2Plus*`).
Trust: True Standard Three `[propext, Classical.choice, Quot.sound]`,
zero `sorry` / `admit` / `axiom` / `native_decide`.
-/

@[expose] public section

namespace Kepler.Nli.LpCompact

open OxI
open Kepler.Text
open Kepler.Nli.Engines.OxCompact (CBox6 tBox qrToQ FoldI vec6 mk2 mkc mks mk7)
open Kepler.Nli.Engines.LpCompact


/-- Pure `FlatCore` (`2^-56`) certificate witness satisfied by `decide +kernel` shards. -/
def CheckLpTreeOK (dags : List (Nat → List QR → List (NNode 6)))
    (guard : Option LpGuard) (sp : List (Fin 6 × Fin 6)) (b : CBox6) (t : LpTreeL2Plus) : Prop :=
  checkLpTreeFlat56 dags guard sp b t = true

/-- O(1) certificate wrapper elaborator (preserves downstream `lpCert` call sites). -/
elab "lpCert " e:term : term <= expectedType => do
  Lean.Elab.Term.elabTerm e (some expectedType)

theorem checkLpTreeOK_sound
    (mkDags : List (Nat → List QR → List (NNode 6)))
    (Fs : List ((Fin 6 → ℝ) → ℝ))
    (guard : Option LpGuard) (root : CBox6)
    (hlen : mkDags.length = Fs.length)
    (hspec : ∀ (idx : Nat) (mk : Nat → List QR → List (NNode 6)) (F : (Fin 6 → ℝ) → ℝ),
      mkDags[idx]? = some mk → Fs[idx]? = some F →
      (∀ tags sqrts nd, nd ∈ mk tags sqrts → nd.op ≤ 7 ∨ nd.op = 11) ∧
      (∀ tags sqrts, mk tags sqrts ≠ [] →
        ∃ ff fs, FoldI evalLpFunI (mk tags sqrts) [] = some (ff :: fs) ∧
          (∀ x, (tBox root).mem x → ff x = F x)))
    (tree : LpTreeL2Plus) (symPairs : List (Fin 6 × Fin 6)) (cur : CBox6)
    (hsub : ∀ x, (tBox cur).mem x → (tBox root).mem x)
    (hchk : CheckLpTreeOK mkDags guard symPairs cur tree) :
    ∀ x, (tBox cur).mem x → (∀ p ∈ symPairs, x p.1 ≤ x p.2) → guardActive guard x →
      ∃ F ∈ Fs, 0 < F x :=
  checkLpTreeFlat56_sound mkDags Fs guard root hlen hspec tree symPairs cur hsub hchk

theorem checkLpTreeOK_single_sound
    (mkNodes : Nat → List QR → List (NNode 6))
    (F : (Fin 6 → ℝ) → ℝ) (guard : Option LpGuard) (root : CBox6)
    (hvocab : ∀ tags sqrts nd, nd ∈ mkNodes tags sqrts → nd.op ≤ 7 ∨ nd.op = 11)
    (heval : ∀ tags sqrts, mkNodes tags sqrts ≠ [] →
      ∃ ff fs, FoldI evalLpFunI (mkNodes tags sqrts) [] = some (ff :: fs) ∧
        (∀ x, (tBox root).mem x → ff x = F x))
    (symPairs : List (Fin 6 × Fin 6)) (tree : LpTreeL2Plus)
    (hchk : CheckLpTreeOK [mkNodes] guard symPairs root tree) :
    ∀ x, (tBox root).mem x → (∀ p ∈ symPairs, x p.1 ≤ x p.2) → guardActive guard x → 0 < F x :=
  checkLpTreeFlat56_single_sound mkNodes F guard root hvocab heval symPairs tree hchk

/-! ## Single-DAG Engine-Agnostic Soundness Wrappers (All 12 LP Builders) -/

theorem cosElim_pos_of_treeOK (dihSlot : Fin 3) (negSign : Bool) (Lc0 : QR)
    (Ly : Fin 6 → QR) (remQ : QR)
    (guard : Option LpGuard) (root : CBox6) (symPairs : List (Fin 6 × Fin 6)) (tree : LpTreeL2Plus)
    (hchk : CheckLpTreeOK [mkCosElimAdapter dihSlot negSign Lc0 Ly remQ] guard symPairs root tree) :
    ∀ x, (tBox root).mem x → (∀ p ∈ symPairs, x p.1 ≤ x p.2) → guardActive guard x →
      0 < cosElimTarget dihSlot negSign (qrToQ Lc0 : ℝ) (fun i => (qrToQ (Ly i) : ℝ)) (qrToQ remQ :
        ℝ) x := by
  refine checkLpTreeOK_single_sound (mkCosElimAdapter dihSlot negSign Lc0 Ly remQ) _ guard root ?_
    ?_ symPairs tree hchk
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
          rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|hlast <;>
          first
          | simp
          | cases negSign <;> simp only [Bool.false_eq_true, ↓reduceIte] at hlast <;>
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
      _, _, _, _, _] |
      _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ => simp at h
  · intro _ sqrts hne
    match sqrts with
    | [u0, u1, u2, u3, v0, v1, v2, v3] =>
      obtain ⟨ff, fs, hf, hff⟩ := fold_mkCosElimNodes dihSlot negSign Lc0 Ly remQ u0 u1 u2 u3 v0 v1
        v2 v3
      exact ⟨ff, fs, hf, fun x _ => hff x⟩
    | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _] | [_, _, _, _, _, _] | [_, _,
      _, _, _, _, _] |
      _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ => simp [mkCosElimAdapter] at hne

theorem rhazimCos_pos_of_treeOK (rhSlot : Fin 3) (negSign : Bool) (Lc0 : QR)
    (Ly : Fin 6 → QR) (remQ : QR)
    (guard : Option LpGuard) (root : CBox6) (symPairs : List (Fin 6 × Fin 6)) (tree : LpTreeL2Plus)
    (hchk : CheckLpTreeOK [mkRhazimCosAdapter rhSlot negSign Lc0 Ly remQ] guard symPairs root tree)
      :
    ∀ x, (tBox root).mem x → (∀ p ∈ symPairs, x p.1 ≤ x p.2) → guardActive guard x →
      0 < rhazimCosTarget rhSlot negSign (qrToQ Lc0 : ℝ) (fun i => (qrToQ (Ly i) : ℝ)) (qrToQ remQ :
        ℝ) x := by
  refine checkLpTreeOK_single_sound (mkRhazimCosAdapter rhSlot negSign Lc0 Ly remQ) _ guard root ?_
    ?_ symPairs tree hchk
  · intro _ sqrts nd h; unfold mkRhazimCosAdapter at h
    match sqrts with
    | [u0, u1, u2, u3, v0, v1, v2, v3] =>
      unfold mkRhazimCosNodes at h
      repeat' (first | rcases List.mem_append.mp h with h | h)
      · exact vocab_lpPrelude nd h
      · simp only [mkc, List.mem_cons, List.not_mem_nil, or_false] at h; subst h; simp
      · exact vocab_appendAffine Ly 6 0 _ _ rfl nd h
      · exact vocab_rho _ _ nd h
      · simp only [mk2, List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl|rfl|rfl
        <;> simp
      · exact vocab_negSinPoly11Block _ _ nd h
      · simp only [mkc, mk2, List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | hlast
        · simp
        · cases negSign <;> simp only [Bool.false_eq_true, ↓reduceIte] at hlast <;>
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
      _, _, _, _, _] |
      _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ => simp at h
  · intro _ sqrts hne
    match sqrts with
    | [u0, u1, u2, u3, v0, v1, v2, v3] =>
      obtain ⟨ff, fs, hf, hff⟩ := fold_mkRhazimCosNodes rhSlot negSign Lc0 Ly remQ u0 u1 u2 u3 v0 v1
        v2 v3
      exact ⟨ff, fs, hf, fun x _ => hff x⟩
    | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _] | [_, _, _, _, _, _] | [_, _,
      _, _, _, _, _] |
      _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ => simp [mkRhazimCosAdapter] at hne

theorem solTan_pos_of_treeOK (negSign useSq : Bool) (uc0 : QR) (uy : Fin 6 → QR) (remQ : QR)
    (guard : Option LpGuard) (root : CBox6) (symPairs : List (Fin 6 × Fin 6)) (tree : LpTreeL2Plus)
    (hchk : CheckLpTreeOK [mkSolTanAdapter negSign useSq uc0 uy remQ] guard symPairs root tree) :
    ∀ x, (tBox root).mem x → (∀ p ∈ symPairs, x p.1 ≤ x p.2) → guardActive guard x →
      0 < solTanTarget negSign useSq (qrToQ uc0 : ℝ) (fun i => (qrToQ (uy i) : ℝ)) (qrToQ remQ : ℝ)
        x := by
  refine checkLpTreeOK_single_sound (mkSolTanAdapter negSign useSq uc0 uy remQ) _ guard root ?_ ?_
    symPairs tree hchk
  · have hvoc : ∀ s0 s1 s2 s3 nd, nd ∈ mkSolTanNodes negSign useSq uc0 uy remQ s0 s1 s2 s3 → nd.op ≤
    7 ∨ nd.op = 11 := by
      intro s0 s1 s2 s3 nd h; unfold mkSolTanNodes at h
      repeat' (first | rcases List.mem_append.mp h with h | h)
      · exact vocab_lpPrelude nd h
      · simp only [mkc, List.mem_cons, List.not_mem_nil, or_false] at h; subst h; simp
      · exact vocab_appendAffine uy 6 0 _ _ rfl nd h
      · exact vocab_cosSinPolyBlock _ _ nd h
      · simp only [mk2, List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with
        rfl|rfl|rfl|rfl|rfl|rfl <;> simp
      · exact vocab_deltaFromABlock _ _ _ _ _ _ _ nd h
      · simp only [mk2, mkc, List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp
      · cases useSq <;> cases negSign <;>
        · simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte, mk2, mks,
          List.mem_cons, List.not_mem_nil, or_false] at h
          rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp
    intro _ sqrts nd h; unfold mkSolTanAdapter at h
    cases useSq
    · match sqrts with
      | [s0, s1, s2, s3] => exact hvoc s0 s1 s2 s3 nd h
      | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ => simp at h
    · match sqrts with
      | [] => exact hvoc ⟨0, 0⟩ ⟨0, 0⟩ ⟨0, 0⟩ ⟨0, 0⟩ nd h
      | [_] | [_, _] | [_, _, _] | [_, _, _, _] | _ :: _ :: _ :: _ :: _ :: _ => simp at h
  · intro _ sqrts hne; unfold mkSolTanAdapter at hne ⊢
    cases useSq
    · match sqrts with
      | [s0, s1, s2, s3] =>
        obtain ⟨ff, fs, hf, hff⟩ := fold_mkSolTanNodes negSign false uc0 uy remQ s0 s1 s2 s3
        exact ⟨ff, fs, hf, fun x _ => hff x⟩
      | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ => simp at hne
    · match sqrts with
      | [] =>
        obtain ⟨ff, fs, hf, hff⟩ := fold_mkSolTanNodes negSign true uc0 uy remQ ⟨0, 0⟩ ⟨0, 0⟩ ⟨0, 0⟩
          ⟨0, 0⟩
        exact ⟨ff, fs, hf, fun x _ => hff x⟩
      | [_] | [_, _] | [_, _, _] | [_, _, _, _] | _ :: _ :: _ :: _ :: _ :: _ => simp at hne

theorem cleanDeriv_pos_of_treeOK (slot : Fin 3) (negate : Bool) (aDih : QR)
    (guard : Option LpGuard) (root : CBox6) (symPairs : List (Fin 6 × Fin 6)) (tree : LpTreeL2Plus)
    (hpos : ∀ x, (tBox root).mem x → ∀ i : Fin 6, 0 < x i)
    (hchk : CheckLpTreeOK [mkCleanDerivAdapter slot negate aDih] guard symPairs root tree) :
    ∀ x, (tBox root).mem x → (∀ p ∈ symPairs, x p.1 ≤ x p.2) → guardActive guard x →
      0 < cleanDerivTarget slot negate (qrToQ aDih : ℝ) x := by
  refine checkLpTreeOK_single_sound (mkCleanDerivAdapter slot negate aDih) _ guard root ?_ ?_
    symPairs tree hchk
  · intro _ _ nd h; unfold mkCleanDerivAdapter mkCleanDerivNodes at h
    repeat' (first | rcases List.mem_append.mp h with h | h)
    · exact vocab_lpPrelude nd h
    · exact vocab_xrr _ _ _ _ nd h
    · exact vocab_xrr _ _ _ _ nd h
    · exact vocab_xrr _ _ _ _ nd h
    · exact vocab_rho _ _ nd h
    · exact vocab_rho _ _ nd h
    · exact vocab_rho _ _ nd h
    · simp only [mkc, mk2, List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl
      <;> simp
    · simp only [mkc, mk2, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp
    · cases negate
      · simp at h
      · simp only [↓reduceIte, mk2, List.mem_cons, List.not_mem_nil, or_false] at h; subst h; simp
  · intro _ _ _
    obtain ⟨ff, fs, hf, hff⟩ := fold_mkCleanDerivNodes slot negate aDih
    exact ⟨ff, fs, hf, fun x hx => hff x (hpos x hx)⟩

theorem dirtyDeriv_pos_of_treeOK (kDirty : Fin 3) (negate : Bool) (aDih : QR)
    (guard : Option LpGuard) (root : CBox6) (symPairs : List (Fin 6 × Fin 6)) (tree : LpTreeL2Plus)
    (hcond : LpDeltaCond root)
    (hchk : CheckLpTreeOK [mkDirtyDerivAdapter kDirty negate aDih] guard symPairs root tree) :
    ∀ x, (tBox root).mem x → (∀ p ∈ symPairs, x p.1 ≤ x p.2) → guardActive guard x →
      0 < dirtyDerivTarget kDirty negate (qrToQ aDih : ℝ) x := by
  refine checkLpTreeOK_single_sound (mkDirtyDerivAdapter kDirty negate aDih) _ guard root ?_ ?_
    symPairs tree hchk
  · intro tag sqrts nd h; unfold mkDirtyDerivAdapter at h
    match sqrts with
    | [s0, s1, s2, s3] =>
      unfold mkDirtyDerivNodes at h
      repeat' (first | rcases List.mem_append.mp h with h | h)
      · exact vocab_lpPrelude nd h
      · exact vocab_lpDelta s0 s1 s2 s3 24 nd h
      · exact vocab_lpDih _ _ _ nd h
      · simp only [mk2, List.mem_cons, List.not_mem_nil, or_false] at h; subst h; simp
      · exact vocab_ups _ _ _ _ nd h
      · exact vocab_ups _ _ _ _ nd h
      · simp only [mk2, List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl|rfl <;>
        simp
      · exact vocab_d4 _ _ _ _ _ _ _ _ nd h
      · exact vocab_d4 _ _ _ _ _ _ _ _ nd h
      · exact vocab_d4 _ _ _ _ _ _ _ _ nd h
      · simp only [mk2, List.mem_cons, List.not_mem_nil, or_false] at h
        repeat' (rcases h with rfl | h; simp)
      · exact vocab_rho _ _ nd h
      · exact vocab_rho _ _ nd h
      · exact vocab_rho _ _ nd h
      · simp only [mkc, mk2, List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl|rfl
        <;> simp
      · simp only [mk2, List.mem_cons, List.not_mem_nil, or_false] at h
        repeat' (rcases h with rfl | h; simp)
      · cases negate
        · simp at h
        · simp only [↓reduceIte, mk2, List.mem_cons, List.not_mem_nil, or_false] at h; subst h; simp
    | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ => simp at h
  · intro tag sqrts hne
    match sqrts with
    | [s0, s1, s2, s3] =>
      exact fold_mkDirtyDerivNodes hcond kDirty negate aDih tag s0 s1 s2 s3
    | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ =>
      simp [mkDirtyDerivAdapter] at hne

theorem eulerTaum_pos_of_treeOK (aDih c0 : QR) (cy : Fin 6 → QR)
    (guard : Option LpGuard) (root : CBox6) (symPairs : List (Fin 6 × Fin 6)) (tree : LpTreeL2Plus)
    (hcond : LpDeltaCond root)
    (hu1 : ∀ x, (tBox root).mem x → 0 < upsX (x 0 * x 0) (x 1 * x 1) (x 5 * x 5))
    (hu2 : ∀ x, (tBox root).mem x → 0 < upsX (x 1 * x 1) (x 2 * x 2) (x 3 * x 3))
    (hu3 : ∀ x, (tBox root).mem x → 0 < upsX (x 0 * x 0) (x 2 * x 2) (x 4 * x 4))
    (hea : ∀ x, (tBox root).mem x → 0 < twoEulerAY (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))
    (hchk : CheckLpTreeOK [mkEulerTaumAdapter aDih c0 cy] guard symPairs root tree) :
    ∀ x, (tBox root).mem x → (∀ p ∈ symPairs, x p.1 ≤ x p.2) → guardActive guard x →
      0 < eulerTaumTarget (qrToQ aDih : ℝ) (qrToQ c0 : ℝ) (fun i => (qrToQ (cy i) : ℝ)) x := by
  refine checkLpTreeOK_single_sound (mkEulerTaumAdapter aDih c0 cy) _ guard root ?_ ?_ symPairs tree
    hchk
  · intro sig sqrts nd h; unfold mkEulerTaumAdapter at h
    match sqrts with
    | [s0, s1, s2, s3] =>
      unfold mkEulerTaumNodes at h
      repeat' (first | rcases List.mem_append.mp h with h | h)
      · exact vocab_lpPrelude nd h
      · exact vocab_lpDelta s0 s1 s2 s3 24 nd h
      · simp only [mk2, List.mem_cons, List.not_mem_nil, or_false] at h
        repeat' (rcases h with rfl | h; simp)
      · exact vocab_lpDih _ _ _ nd h
      · exact vocab_lpDih _ _ _ nd h
      · exact vocab_lpDih _ _ _ nd h
      · simp only [mkc, mk2, List.mem_cons, List.not_mem_nil, or_false] at h
        repeat' (rcases h with rfl | h; simp)
      · exact vocab_appendAffine cy 6 0 _ _ rfl nd h
    | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ => simp at h
  · intro sig sqrts hne
    match sqrts with
    | [s0, s1, s2, s3] =>
      exact fold_mkEulerTaumNodes hcond hu1 hu2 hu3 hea aDih c0 cy sig s0 s1 s2 s3
    | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ => simp [mkEulerTaumAdapter] at hne

theorem mOnly_pos_of_treeOK (slot : Fin 3)
    (guard : Option LpGuard) (root : CBox6) (symPairs : List (Fin 6 × Fin 6)) (tree : LpTreeL2Plus)
    (hchk : CheckLpTreeOK [mkMOnlyAdapter slot] guard symPairs root tree) :
    ∀ x, (tBox root).mem x → (∀ p ∈ symPairs, x p.1 ≤ x p.2) → guardActive guard x →
      0 < mOnlyTarget slot x := by
  refine checkLpTreeOK_single_sound (mkMOnlyAdapter slot) _ guard root ?_ ?_ symPairs tree hchk
  · intro _ _ nd h; unfold mkMOnlyAdapter mkMOnlyNodes at h
    repeat' (first | rcases List.mem_append.mp h with h | h)
    · exact vocab_lpPrelude nd h
    · simp only [mk2, List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with
      rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp
    · exact vocab_d4 _ _ _ _ _ _ _ _ nd h
    · exact vocab_d4 _ _ _ _ _ _ _ _ nd h
    · simp only [mk2, List.mem_cons, List.not_mem_nil, or_false] at h; subst h; simp
    · exact vocab_rho _ _ nd h
    · exact vocab_rho _ _ nd h
    · exact vocab_rho _ _ nd h
    · simp only [mk2, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp
  · intro _ _ _
    obtain ⟨ff, fs, hf, hff⟩ := fold_mkMOnlyNodes slot
    exact ⟨ff, fs, hf, fun x _ => hff x⟩

theorem mu_pos_of_treeOK (slot : Fin 3) (cLin : QR)
    (guard : Option LpGuard) (root : CBox6) (symPairs : List (Fin 6 × Fin 6)) (tree : LpTreeL2Plus)
    (hchk : CheckLpTreeOK [mkMuAdapter slot cLin] guard symPairs root tree) :
    ∀ x, (tBox root).mem x → (∀ p ∈ symPairs, x p.1 ≤ x p.2) → guardActive guard x →
      0 < muTarget slot (qrToQ cLin : ℝ) x := by
  refine checkLpTreeOK_single_sound (mkMuAdapter slot cLin) _ guard root ?_ ?_ symPairs tree hchk
  · have hvoc : ∀ s0 s1 s2 s3 nd, nd ∈ mkMuNodes slot cLin s0 s1 s2 s3 → nd.op ≤ 7 ∨ nd.op = 11 :=
    by
      intro s0 s1 s2 s3 nd h; unfold mkMuNodes at h; dsimp only at h
      split_ifs at h
      · simp only [List.mem_append] at h
        rcases h with ((h | h) | h)
        · exact vocab_lpPrelude nd h
        · exact vocab_mMpBlock slot ⟨0, 0⟩ nd h
        · simp only [mk2, List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl|rfl|rfl
          <;> simp
      · simp only [List.mem_append] at h
        rcases h with ((((((h | h) | h) | h) | h) | h) | h)
        · exact vocab_lpPrelude nd h
        · exact vocab_mMpBlock slot ⟨0, 0⟩ nd h
        · simp only [mk2, List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl|rfl|rfl
          <;> simp
        · exact vocab_deltaFromABlock _ _ _ _ _ _ _ nd h
        · simp only [mk2, mks, List.mem_cons, List.not_mem_nil, or_false] at h
          rcases h with
            rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|
            rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
            <;> simp
        · exact vocab_scaleBlock _ _ _ nd h
        · simp only [mk2, List.mem_cons, List.not_mem_nil, or_false] at h; subst h; simp
    intro _ sqrts nd h; unfold mkMuAdapter at h
    by_cases hz : (cLin.n == 0) = true
    · have hne0 : (cLin.n != 0) = false := by simp [bne, hz]
      simp only [hz, hne0, Bool.false_eq_true, ↓reduceIte] at h
      match sqrts with
      | [] => exact hvoc ⟨0, 0⟩ ⟨0, 0⟩ ⟨0, 0⟩ ⟨0, 0⟩ nd h
      | [_, _, _, _] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ => simp at h
    · have hnz : (cLin.n == 0) = false := Bool.eq_false_iff.mpr hz
      have hne0 : (cLin.n != 0) = true := by simp [bne, hnz]
      simp only [hnz, hne0, Bool.false_eq_true, ↓reduceIte] at h
      match sqrts with
      | [s0, s1, s2, s3] => exact hvoc s0 s1 s2 s3 nd h
      | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ => simp at h
  · intro _ sqrts hne; unfold mkMuAdapter at hne ⊢
    by_cases hz : (cLin.n == 0) = true
    · have hne0 : (cLin.n != 0) = false := by simp [bne, hz]
      simp only [hz, hne0, Bool.false_eq_true, ↓reduceIte] at hne ⊢
      match sqrts with
      | [] =>
        obtain ⟨ff, fs, hf, hff⟩ := fold_mkMuNodes slot cLin ⟨0, 0⟩ ⟨0, 0⟩ ⟨0, 0⟩ ⟨0, 0⟩
        exact ⟨ff, fs, hf, fun x _ => hff x⟩
      | [_, _, _, _] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ => simp at hne
    · have hnz : (cLin.n == 0) = false := Bool.eq_false_iff.mpr hz
      have hne0 : (cLin.n != 0) = true := by simp [bne, hnz]
      simp only [hnz, hne0, Bool.false_eq_true, ↓reduceIte] at hne ⊢
      match sqrts with
      | [s0, s1, s2, s3] =>
        obtain ⟨ff, fs, hf, hff⟩ := fold_mkMuNodes slot cLin s0 s1 s2 s3
        exact ⟨ff, fs, hf, fun x _ => hff x⟩
      | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ => simp at hne

theorem uy2_pos_of_treeOK (slot : Fin 3) (cLin : QR)
    (guard : Option LpGuard) (root : CBox6) (symPairs : List (Fin 6 × Fin 6)) (tree : LpTreeL2Plus)
    (hchk : CheckLpTreeOK [mkUy2Adapter slot cLin] guard symPairs root tree) :
    ∀ x, (tBox root).mem x → (∀ p ∈ symPairs, x p.1 ≤ x p.2) → guardActive guard x →
      0 < uy2Target slot (qrToQ cLin : ℝ) x := by
  refine checkLpTreeOK_single_sound (mkUy2Adapter slot cLin) _ guard root ?_ ?_ symPairs tree hchk
  · have hvoc : ∀ s0 s1 s2 s3 nd, nd ∈ mkUy2Nodes slot cLin s0 s1 s2 s3 → nd.op ≤ 7 ∨ nd.op = 11 :=
    by
      intro s0 s1 s2 s3 nd h; unfold mkUy2Nodes at h; dsimp only at h
      by_cases hz : (cLin.n == 0) = true
      · simp only [hz, ↓reduceIte, List.mem_append] at h
        rcases h with ((((h | h) | h) | h) | h)
        · exact vocab_lpPrelude nd h
        · exact vocab_mMpBlock slot ⟨0, 0⟩ nd h
        · exact vocab_deltaFromABlock _ _ _ _ _ _ _ nd h
        · exact vocab_d4 _ _ _ _ _ _ _ _ nd h
        · simp only [mk2, List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with
          rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp
      · have hnz : (cLin.n == 0) = false := Bool.eq_false_iff.mpr hz
        simp only [hnz, Bool.false_eq_true, ↓reduceIte, List.mem_append] at h
        rcases h with (((((((h | h) | h) | h) | h) | h) | h) | h)
        · exact vocab_lpPrelude nd h
        · exact vocab_mMpBlock slot ⟨0, 0⟩ nd h
        · exact vocab_deltaFromABlock _ _ _ _ _ _ _ nd h
        · exact vocab_d4 _ _ _ _ _ _ _ _ nd h
        · simp only [mk2, List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with
          rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp
        · simp only [mk2, mks, List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with
          rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp
        · exact vocab_scaleBlock _ _ _ nd h
        · simp only [mk2, List.mem_cons, List.not_mem_nil, or_false] at h; subst h; simp
    intro _ sqrts nd h; unfold mkUy2Adapter at h
    by_cases hz : (cLin.n == 0) = true
    · have hne0 : (cLin.n != 0) = false := by simp [bne, hz]
      simp only [hz, hne0, Bool.false_eq_true, ↓reduceIte] at h
      match sqrts with
      | [] => exact hvoc ⟨0, 0⟩ ⟨0, 0⟩ ⟨0, 0⟩ ⟨0, 0⟩ nd h
      | [_, _, _, _] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ => simp at h
    · have hnz : (cLin.n == 0) = false := Bool.eq_false_iff.mpr hz
      have hne0 : (cLin.n != 0) = true := by simp [bne, hnz]
      simp only [hnz, hne0, Bool.false_eq_true, ↓reduceIte] at h
      match sqrts with
      | [s0, s1, s2, s3] => exact hvoc s0 s1 s2 s3 nd h
      | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ => simp at h
  · intro _ sqrts hne; unfold mkUy2Adapter at hne ⊢
    by_cases hz : (cLin.n == 0) = true
    · have hne0 : (cLin.n != 0) = false := by simp [bne, hz]
      simp only [hz, hne0, Bool.false_eq_true, ↓reduceIte] at hne ⊢
      match sqrts with
      | [] =>
        obtain ⟨ff, fs, hf, hff⟩ := fold_mkUy2Nodes slot cLin ⟨0, 0⟩ ⟨0, 0⟩ ⟨0, 0⟩ ⟨0, 0⟩
        exact ⟨ff, fs, hf, fun x _ => hff x⟩
      | [_, _, _, _] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ => simp at hne
    · have hnz : (cLin.n == 0) = false := Bool.eq_false_iff.mpr hz
      have hne0 : (cLin.n != 0) = true := by simp [bne, hnz]
      simp only [hnz, hne0, Bool.false_eq_true, ↓reduceIte] at hne ⊢
      match sqrts with
      | [s0, s1, s2, s3] =>
        obtain ⟨ff, fs, hf, hff⟩ := fold_mkUy2Nodes slot cLin s0 s1 s2 s3
        exact ⟨ff, fs, hf, fun x _ => hff x⟩
      | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ => simp at hne

theorem cleanDerivLin_pos_of_treeOK (slot : Fin 3) (negate : Bool) (cLin aDih : QR)
    (hcne : cLin.n ≠ 0)
    (guard : Option LpGuard) (root : CBox6) (symPairs : List (Fin 6 × Fin 6)) (tree : LpTreeL2Plus)
    (hchk : CheckLpTreeOK [mkCleanDerivLinAdapter slot negate cLin aDih] guard symPairs root tree) :
    ∀ x, (tBox root).mem x → (∀ p ∈ symPairs, x p.1 ≤ x p.2) → guardActive guard x →
      0 < cleanDerivLinTarget slot negate (qrToQ cLin : ℝ) (qrToQ aDih : ℝ) x := by
  have hnz : (cLin.n == 0) = false := by simp [hcne]
  have hne0 : (cLin.n != 0) = true := by simp [bne, hcne]
  refine checkLpTreeOK_single_sound (mkCleanDerivLinAdapter slot negate cLin aDih) _ guard root ?_
    ?_ symPairs tree hchk
  · intro _ sqrts nd h; unfold mkCleanDerivLinAdapter at h
    match sqrts with
    | [] => simp [hnz] at h
    | [s0, s1, s2, s3] =>
      simp only [hne0, ↓reduceIte] at h
      unfold mkCleanDerivLinNodes at h; dsimp only at h
      simp only [hnz, Bool.false_eq_true, ↓reduceIte, List.mem_append] at h
      rcases h with ((((((h | h) | h) | h) | h) | h) | h)
      · exact vocab_lpPrelude nd h
      · exact vocab_mMpBlock slot aDih nd h
      · exact vocab_deltaFromABlock _ _ _ _ _ _ _ nd h
      · simp only [mk2, mks, List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with
        rfl|rfl|rfl|rfl|rfl <;> simp
      · exact vocab_scaleBlock _ _ _ nd h
      · simp only [mk2, List.mem_cons, List.not_mem_nil, or_false] at h; subst h; simp
      · cases negate
        · simp at h
        · simp only [↓reduceIte, mk2, List.mem_cons, List.not_mem_nil, or_false] at h; subst h; simp
    | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ => simp at h
  · intro _ sqrts hne; unfold mkCleanDerivLinAdapter at hne ⊢
    match sqrts with
    | [] => simp [hnz] at hne
    | [s0, s1, s2, s3] =>
      simp only [hne0, ↓reduceIte]
      obtain ⟨ff, fs, hf, hff⟩ := fold_mkCleanDerivLinNodes slot negate cLin aDih s0 s1 s2 s3 hcne
      exact ⟨ff, fs, hf, fun x _ => hff x⟩
    | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ => exact absurd rfl hne

theorem pureConc_pos_of_treeOK (slot : Fin 3)
    (guard : Option LpGuard) (root : CBox6) (symPairs : List (Fin 6 × Fin 6)) (tree : LpTreeL2Plus)
    (hchk : CheckLpTreeOK [mkPureConcAdapter slot] guard symPairs root tree) :
    ∀ x, (tBox root).mem x → (∀ p ∈ symPairs, x p.1 ≤ x p.2) → guardActive guard x →
      0 < pureConcTarget slot x := by
  refine checkLpTreeOK_single_sound (mkPureConcAdapter slot) _ guard root ?_ ?_ symPairs tree hchk
  · intro _ _ nd h; unfold mkPureConcAdapter mkPureConcNodes at h; dsimp only at h
    simp only [List.mem_append] at h
    rcases h with ((((h | h) | h) | h) | h)
    · exact vocab_lpPrelude nd h
    · exact vocab_mMpBlock slot ⟨0, 0⟩ nd h
    · exact vocab_deltaFromABlock _ _ _ _ _ _ _ nd h
    · exact vocab_d4 _ _ _ _ _ _ _ _ nd h
    · simp only [mk2, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp
  · intro _ _ _
    obtain ⟨ff, fs, hf, hff⟩ := fold_mkPureConcNodes slot
    exact ⟨ff, fs, hf, fun x _ => hff x⟩

theorem simplexConc_pos_of_treeOK
    (guard : Option LpGuard) (root : CBox6) (symPairs : List (Fin 6 × Fin 6)) (tree : LpTreeL2Plus)
    (hchk : CheckLpTreeOK [mkSimplexConcAdapter] guard symPairs root tree) :
    ∀ x, (tBox root).mem x → (∀ p ∈ symPairs, x p.1 ≤ x p.2) → guardActive guard x →
      0 < simplexConcTarget x := by
  refine checkLpTreeOK_single_sound mkSimplexConcAdapter _ guard root ?_ ?_ symPairs tree hchk
  · intro _ _ nd h; unfold mkSimplexConcAdapter mkSimplexConcNodes at h; dsimp only at h
    repeat' (first | rcases List.mem_append.mp h with h | h)
    · exact vocab_lpPrelude nd h
    · simp only [mkc, mk2, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp
    · exact vocab_deltaFromABlock _ _ _ _ _ _ _ nd h
    · simp only [mk2, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> simp
    · exact vocab_d4 _ _ _ _ _ _ _ _ nd h
    · exact vocab_d4 _ _ _ _ _ _ _ _ nd h
    · exact vocab_d4 _ _ _ _ _ _ _ _ nd h
    · exact vocab_rho _ _ nd h
    · exact vocab_rho _ _ nd h
    · exact vocab_rho _ _ nd h
    · simp only [mkc, mk2, List.mem_cons, List.not_mem_nil, or_false] at h
      repeat' (rcases h with rfl | h; simp)
    · simp only [mk2, List.mem_cons, List.not_mem_nil, or_false] at h
      repeat' (rcases h with rfl | h; simp)
  · intro _ _ _
    obtain ⟨ff, fs, hf, hff⟩ := fold_mkSimplexConcNodes
    exact ⟨ff, fs, hf, fun x _ => hff x⟩

end Kepler.Nli.LpCompact
